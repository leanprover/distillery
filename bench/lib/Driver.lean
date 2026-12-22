import Lean
import Distillery.Refinement
import Distillery.Tactic.Distill.Command
import Distillery.Spec.Basic

/-!
# The distill benchmark driver

The driver runs one synthesis problem per size. It elaborates a `Refinement` statement with a `?a`
hole for the abstract program, under the binders of the problem, and unseals the hole to a natural
metavariable. It unfolds the definitions of the concrete program by `Sym.simp`, hands the goal to a
solver, and measures each phase separately: the solve time, the number of verification conditions
and the time of the tactic that closes them, the golden `isDefEq` check of the synthesized program
against its expected image, the `sym_simp_synth` simplification of the synthesized program, and the
kernel check of the final proof after `shareCommon`. The last field is the wall time of all phases.
Each phase reports its wall time and the user-space instructions that the thread of the driver
retired, from the hardware counter of `ffi/instructions.c`. If the environment variable `BENCH_CSV`
names a file, the driver appends one row per size and phase to it, with the date and the commit that
`BENCH_DATE` and `BENCH_COMMIT` name.
-/

open Lean Meta Elab Sym

namespace DistillBench

/-- The user-space instructions that the calling thread retired, or 0 without a hardware counter. -/
@[extern "distill_bench_instructions"] opaque instructionsNow : IO UInt64

/-- The cost of a phase: wall time in milliseconds and retired instructions. -/
structure Sample where
  ms : Nat := 0
  instr : Nat := 0

instance : Add Sample := ⟨fun a b => ⟨a.ms + b.ms, a.instr + b.instr⟩⟩

/-- The cost between two readings `(nanoseconds, instructions)`. -/
def Sample.between (t0 t1 : Nat × UInt64) : Sample :=
  ⟨(t1.1 - t0.1) / 1000000, (t1.2 - t0.2).toNat⟩

def now : IO (Nat × UInt64) := return (← IO.monoNanosNow, ← instructionsNow)

def measure {m : Type → Type} [Monad m] [MonadLiftT IO m] {α : Type} (k : m α) : m (α × Sample) := do
  let t0 ← now
  let a ← k
  let t1 ← now
  return (a, .between t0 t1)

/-- `ms (instructions in G)`, the printed form of a sample. -/
def Sample.show (s : Sample) : String :=
  let g := s.instr / 10000000
  s!"{s.ms} ms ({g / 100}.{if g % 100 < 10 then "0" else ""}{g % 100} G)"

/-- Append the rows `date,commit,family,size,phase,instructions,ms` of `phases` to the file that
`BENCH_CSV` names. -/
def appendCsv (family : String) (size : Nat) (phases : List (String × Sample)) : IO Unit := do
  let some path ← IO.getEnv "BENCH_CSV" | return
  let date := (← IO.getEnv "BENCH_DATE").getD ""
  let commit := (← IO.getEnv "BENCH_COMMIT").getD ""
  let h ← IO.FS.Handle.mk path .append
  for (phase, s) in phases do
    h.putStrLn s!"{date},{commit},{family},{size},{phase},{s.instr},{s.ms}"

/-- Elaborate a synthesis statement: a `Refinement` proposition with a single `?a` hole for the
abstract program. Returns the goal type and the hole, unsealed to a natural metavariable so that
rule application can instantiate it. -/
def elabSynthGoal (stmt : Term) : TermElabM (Expr × MVarId) := do
  let ty ← Term.elabTerm stmt (some (mkSort .zero))
  Term.synthesizeSyntheticMVarsNoPostponing
  let ty ← instantiateMVars ty
  let mvars ← getMVars ty
  let #[aMVar] := mvars
    | throwError "expected exactly one hole in the synthesis statement, found {mvars.size}"
  aMVar.setKind .natural
  return (ty, aMVar)

/-- Run the tactic `tac` on `goal`, returning the remaining goals. -/
def solveUsingTactic (goal : MVarId) (tac : TSyntax `tactic) : MetaM (List MVarId) := do
  let (mvarIds, _) ← Lean.Elab.runTactic goal tac.raw {} {}
  return mvarIds

/-- The simplification of `sym_simp_synth v [ts]` on a goal `c = ?a`, applied to `c`: `Sym.simp`
with the variant `v` and the extra theorems `ts`. The anonymous name stands for the default
variant. -/
def symSimpSynth (c : Expr) (variant : Name) (extras : List Name) : TermElabM Expr := do
  let (e, _) ← Distillery.Tactic.Distill.symSimpWithVariant c variant extras.toArray
  instantiateMVars e

@[noinline] def shareCommonAt (e : Expr) (_ : Nat) : Expr := ShareCommon.shareCommon e

/-- One synthesis problem of a family. -/
structure Problem where
  /-- The binders of the statement, such as the parameters of the concrete program. -/
  binders : TSyntaxArray ``Lean.Parser.Term.bracketedBinder := #[]
  /-- The `Refinement` statement with its `?a` hole. -/
  stmt : Term
  /-- The expected abstract program, for the golden `isDefEq` check. -/
  expected? : Option Term := none

/--
Run one synthesis benchmark and print a measurement line.

* `unfold`: definitions to unfold in the goal by `Sym.simp`, the equations of the concrete program.
* `solve`: the solver under measurement, which returns the verification conditions.
* `discharge`: the tactic for the verification conditions, run only when there are any.
* `symSimp?`: the variant and the extra theorems of a `sym_simp_synth` step on the synthesized
  program.
-/
def driver (family : String) (size : Nat) (prob : Problem) (unfold : List Name)
    (solve : MVarId → MetaM (List MVarId)) (discharge : MetaM (TSyntax `tactic))
    (symSimp? : Option (Name × List Name) := none) (showSynth : Bool := false) :
    TermElabM Unit := do
  let label := s!"{family}({size})"
  let t0 ← now
  Term.elabBinders prob.binders fun xs => do
  let (ty, aMVar) ← elabSynthGoal prob.stmt
  let aTy ← inferType (mkMVar aMVar)
  let expectedE? ← prob.expected?.mapM fun e => Term.elabTermEnsuringType e aTy
  Term.synthesizeSyntheticMVarsNoPostponing
  let proof ← mkFreshExprSyntheticOpaqueMVar ty
  let (goal, unfoldS) ← measure <| SymM.run do
    let goal ← preprocessMVar proof.mvarId!
    if unfold.isEmpty then return goal
    let eqnss ← unfold.toArray.mapM fun n => getEqnsFor? n
    let thms := eqnss.flatMap (·.getD #[])
    match ← Sym.simpGoal goal (← Sym.mkMethods thms) with
    | .goal goal => return goal
    | .noProgress => throwError "no progress unfolding {unfold} in {goal}"
    | .closed => throwError "unfolding closed the goal"
  let (vcs, solveS) ← measure (solve goal)
  let dischargeS ← if vcs.isEmpty then pure {} else do
    let tac ← discharge
    Prod.snd <$> measure do
      for vc in vcs do
        let [] ← solveUsingTactic vc tac
          | throwError "discharge failed on {vc}"
  let (a, instAS) ← measure (instantiateMVars (mkMVar aMVar))
  if showSynth then
    logInfo m!"{label} synthesized:{indentExpr a}"
  let golden? ← expectedE?.mapM fun expectedE => measure (isDefEq a expectedE)
  let simp? ← symSimp?.mapM fun (variant, extras) => do
    let (b, simpS) ← measure (symSimpSynth a variant extras)
    if showSynth then
      logInfo m!"{label} simplified:{indentExpr b}"
    return simpS
  let (prf, instPS) ← measure do instantiateMVars (← mkLambdaFVars xs proof)
  let instS := instAS + instPS
  -- `shareCommon` is pure: its argument `s0` and the test on its result keep it between the two
  -- counter reads.
  let s0 ← now
  let prf := shareCommonAt prf s0.1
  let s1 ← if prf.approxDepth == 0 then pure s0 else now
  let shareS := Sample.between s0 s1
  let (_, kernelS) ← measure (checkWithKernel prf)
  let totalS := Sample.between t0 (← now)
  let pad := "".pushn ' ' (22 - min label.length 22)
  let mut msg := s!"{label}:{pad}unfold {unfoldS.show}, solve {solveS.show}, {vcs.length} VCs, \
    finish {dischargeS.show}"
  if let some (ok, goldenS) := golden? then
    msg := msg ++ s!", golden{if ok then "" else " FAILED"} {goldenS.show}"
  if let some simpS := simp? then
    msg := msg ++ s!", sym_simp_synth {simpS.show}"
  msg := msg ++ s!", instantiate {instS.show}, share {shareS.show}, kernel {kernelS.show}, \
    total {totalS.show}"
  IO.println msg
  appendCsv family size <| [("unfold", unfoldS), ("solve", solveS), ("finish", dischargeS)] ++
    (golden?.map fun (_, s) => [("golden", s)]).getD [] ++
    (simp?.map fun s => [("sym_simp_synth", s)]).getD [] ++
    [("instantiate", instS), ("share", shareS), ("kernel", kernelS), ("total", totalS)]

/-- Run a benchmark family over `sizes`. `mk` builds the problem of each size, and `solve` gets the
size for solvers that generate size-dependent proofs. -/
def runFamily (label : String) (mk : Nat → MetaM Problem) (unfold : List Name)
    (solve : Nat → MVarId → MetaM (List MVarId)) (discharge : MetaM (TSyntax `tactic))
    (sizes : List Nat) (symSimp? : Option (Name × List Name) := none)
    (showSynth : Bool := false) : MetaM Unit := do
  Distillery.Tactic.Distill.Profile.setClock (instructionsNow.catchExceptions fun _ => pure 0)
  for n in sizes do
    -- A fresh `Meta` state per size: sharing the metavariable context and caches across
    -- sizes lets earlier runs pollute later measurements.
    (Term.TermElabM.run' do
      driver label n (← mk n) unfold (solve n) discharge (symSimp? := symSimp?)
        (showSynth := showSynth) : MetaM Unit).run' {} {}

/-- `runFamily` for a solver that runs the tactic `tac`. -/
def runTactic (label : String) (mk : Nat → MetaM Problem) (unfold : List Name)
    (tac : MetaM (TSyntax `tactic)) (discharge : MetaM (TSyntax `tactic)) (sizes : List Nat)
    (symSimp? : Option (Name × List Name) := none) (showSynth : Bool := false) :
    MetaM Unit :=
  runFamily label mk unfold (fun _ goal => do solveUsingTactic goal (← tac)) discharge sizes
    (symSimp? := symSimp?) (showSynth := showSynth)

end DistillBench
