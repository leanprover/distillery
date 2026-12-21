import Distillery.FixLoop
import Lean.PrettyPrinter.Delaborator.Builtins

/-!
# Printing `FixLoop` loops in `do` notation

`FixLoop.mk.forIn init fun _ v => body`, and `ForIn.forIn` over `FixLoop.mk`, print as the
`repeat'` or `while'` statement that elaborates to it. The `do` elaborator encodes the mutable
variables `i` and `o` of a loop as the loop value `(i, o)`. The body and the continuation of the loop
start by reading the variables from the value `__s`, and an assignment is a `have` of the same name:

```
have i := 0;
have o := o;
do
  let __s ←
    forIn FixLoop.mk (i, o) fun _ __s =>
      have i := __s.fst;
      have o := __s.snd;
      have o := o.set! i (a[i]! + b[i]!);
      if ¬n = i + 1 then
        have i := i + 1;
        pure (ForInStep.yield (i, o))
      else pure (ForInStep.done (i, o))
  have i := __s.fst
  have o := __s.snd
  pure o
```

prints as

```
do
  let mut i := 0
  let mut o := o
  repeat'
    o := o.set! i (a[i]! + b[i]!)
    if ¬n = i + 1 then
      i := i + 1
    else
      break
  pure o
```

The value `(i, s, o)` of three variables nests to the right as `(i, (s, o))`, and the body reads it by
`have i := __s.fst; have __s := __s.snd; have s := __s.fst; have o := __s.snd`. The continuation
reads only the variables that it uses. A loop value without reads is one variable, named by the
binder `v`. The `have`s before the loop are optional: `forIn FixLoop.mk (0, o) …` prints the same
`let mut`s.

The body prints as a `do` sequence. A `have` with the name of a variable assigns the variable, if
the rest of the body reads only the new value. `pure (.yield (e₁, e₂))` assigns `e₁` to `i` and
`e₂` to `o`, then continues, and `pure (.done (e₁, e₂))` assigns them, then breaks. A component that
is the current variable gives no assignment. The assignments of one step read the values before the
step, so the assignment to `o` comes first if `e₁` reads `o`. If `e₁` reads `o` and `e₂` reads `i`,
the loop prints as a term. A bind is `let x ← …`, `ite` is `if … then … else …`, and a body
`if c then … else pure (.done (i, o))` is `while' c do …`. A `continue` at the end of the body is
left out. A loop over `PUnit` has no `let mut`. A loop without a continuation ends with
`pure (i, o)`. A loop with a continuation prints inside the enclosing block, and the rest of the
block reads the variables. A loop followed only by `pure ()` is the last statement of its block.

A variable keeps the name of its read. If the loop, its continuation or a later initial value
mentions another variable of that name, the variable gets the name with a suffix, such as `a_1`. A
loop whose body mentions `ForInStep` anywhere else prints as a term, and so does every loop under
`pp.explicit`.
-/

namespace Distillery.FixLoop

open Lean Lean.Meta Lean.Parser.Term Lean.PrettyPrinter Lean.PrettyPrinter.Delaborator Lean.PrettyPrinter.Delaborator.SubExpr

private def isUnitType (e : Expr) : Bool :=
  e.isConstOf ``Unit || e.isConstOf ``PUnit

private def mentionsForInStep (e : Expr) : Bool :=
  (e.find? fun e => e.isConstOf ``ForInStep.yield || e.isConstOf ``ForInStep.done).isSome

private def stepValue? (e : Expr) : Option (Name × Expr) :=
  if e.isAppOfArity ``Pure.pure 4 then
    let s := e.appArg!
    if s.isAppOfArity ``ForInStep.yield 2 then some (``ForInStep.yield, s.appArg!)
    else if s.isAppOfArity ``ForInStep.done 2 then some (``ForInStep.done, s.appArg!)
    else none
  else none

private def mkSeq (items : Array (TSyntax `doElem)) : DelabM (TSyntax ``Parser.Term.doSeq) := do
  let items := if items.size > 1 && items.back!.raw.isOfKind ``Parser.Term.doContinue then items.pop
    else items
  let items ← items.mapM fun i => `(doSeqItem| $i:doElem)
  `(doSeq| $items:doSeqItem*)

private def tupleComps? (k : Nat) (e : Expr) : Option (Array Expr) :=
  match k with
  | 0 => some #[]
  | 1 => some #[e]
  | k + 1 =>
    if e.isAppOfArity ``Prod.mk 4 then (tupleComps? k e.appArg!).map (#[e.appFn!.appArg!] ++ ·)
    else none

private def withTupleComp {α : Type} (k i : Nat) (x : DelabM α) : DelabM α :=
  match k, i with
  | 0, _ | 1, _ => x
  | _ + 1, 0 => withNaryArg 2 x
  | k + 1, i + 1 => withNaryArg 3 (withTupleComp k i x)

private def isProjOf (proj : Name) (w e : Expr) : Bool :=
  e.isAppOfArity proj 3 && e.appArg! == w

private partial def tupleVars (w b : Expr) : MetaM (Option (Array Name × Nat × Expr)) := do
  let .letE x tx v₁ b₁ nd₁ := b | return none
  unless isProjOf ``Prod.fst w v₁ do return none
  withLetDecl x tx v₁ (nondep := nd₁) fun fx => do
    let .letE y ty v₂ b₂ nd₂ := b₁.instantiate1 fx | return none
    unless isProjOf ``Prod.snd w v₂ do return none
    withLetDecl y ty v₂ (nondep := nd₂) fun fy => do
      let b₂ := b₂.instantiate1 fy
      if let some (ns, c, r) ← tupleVars fy b₂ then
        unless r.containsFVar fy.fvarId! do return some (#[x] ++ ns, c + 2, r)
      return some (#[x, y], 2, b₂)

private def tupleRoles (c : Nat) : Array (Option Nat) := Id.run do
  let mut roles := #[]
  let mut i := 0
  for j in [:c] do
    if j % 2 == 0 || j + 1 == c then
      roles := roles.push (some i)
      i := i + 1
    else
      roles := roles.push none
  return roles

private def loopVars (vn : Name) (vt b : Expr) : MetaM (Array Name × Array (Option Nat)) :=
  withLocalDeclD vn vt fun v => do
    let b := b.instantiate1 v
    if let some (ns, c, r) ← tupleVars v b then
      unless r.containsFVar v.fvarId! do return (ns, tupleRoles c)
    if let .letE x _ val r _ := b then
      if val == v && !r.containsFVar v.fvarId! then return (#[x], #[some 0])
    return (#[vn], #[])

private def readRole (k : Nat) (paths : Array (Expr × Nat)) (val : Expr) :
    Option (Option Nat × Nat) :=
  if let some (_, j) := paths.find? (·.1 == val) then
    if j + 1 == k then some (some j, j) else none
  else if val.isAppOfArity ``Prod.fst 3 || val.isAppOfArity ``Prod.snd 3 then
    match paths.find? (·.1 == val.appArg!) with
    | some (_, j) =>
      if val.isAppOfArity ``Prod.fst 3 then
        if j + 1 < k then some (some j, j) else none
      else if j + 2 == k then some (some (k - 1), j + 1)
      else if j + 2 < k then some (none, j + 1)
      else none
    | none => none
  else none

private partial def contReads (k : Nat) (paths : Array (Expr × Nat)) (b : Expr)
    (roles : Array (Option Nat)) : MetaM (Option (Array (Option Nat))) := do
  if let .letE y ty val rest nd := b then
    if let some (role, depth) := readRole k paths val then
      return ← withLetDecl y ty val (nondep := nd) fun fy =>
        contReads k (if role.isNone then paths.push (fy, depth) else paths) (rest.instantiate1 fy)
          (roles.push role)
  if paths.any fun (w, _) => b.containsFVar w.fvarId! then return none
  return some roles

private partial def enterReads {α : Type} (roles : Array (Option Nat)) (names : Array Name)
    (j : Nat) (cur : Array Expr) (x : Array Expr → DelabM α) : DelabM α := do
  if j == roles.size then return ← x cur
  let .letE n t val body nondep ← getExpr | failure
  let n ← match roles[j]! with
    | some i => pure names[i]!
    | none => mkFreshUserName n
  withLetDecl n t val (nondep := nondep) fun fv =>
    descend (body.instantiate1 fv) 2 <|
      enterReads roles names (j + 1) (if roles[j]!.isSome then cur.push fv else cur) x

private def usesName (lctx : LocalContext) (n : Name) (e : Expr) : Bool :=
  (e.find? fun
    | .fvar id => (lctx.find? id).any (·.userName == n)
    | _ => false).isSome

private def chooseNames (suggest : Array Name) (scope : Nat → Array Expr) :
    DelabM (Array Name) := do
  let lctx ← getLCtx
  let mut names := #[]
  for h : i in [:suggest.size] do
    let base := if suggest[i].isAnonymous then `a else suggest[i].eraseMacroScopes
    let mut n := base
    let mut j := 1
    while names.contains n || (scope i).any (usesName lctx n) do
      n := base.appendIndexAfter j
      j := j + 1
    names := names.push n
  return names

private structure Vars where
  idents : Array Ident
  suggest : Array Name
  cur : Array Expr

private def Vars.avoid (vs : Vars) : NameSet :=
  vs.idents.foldl (fun s i => s.insert i.getId) {}

private def assignOrder (cur comps : Array Expr) : Option (Array Nat) := Id.run do
  let mut pending := (List.range cur.size).filter fun i => comps[i]! != cur[i]!
  let mut order := #[]
  while !pending.isEmpty do
    let ready? := pending.find? fun i =>
      pending.all fun j => j == i || !comps[j]!.containsFVar cur[i]!.fvarId!
    let some i := ready? | return none
    order := order.push i
    pending := pending.erase i
  return some order

private partial def delabBody (vs : Vars) : DelabM (Array (TSyntax `doElem)) := do
  let e ← getExpr
  let k := vs.cur.size
  if let some (step, arg) := stepValue? e then
    let some comps := tupleComps? k arg | failure
    let some order := assignOrder vs.cur comps | failure
    let mut elems := #[]
    for i in order do
      let rhs ← withAppArg <| withAppArg <| withTupleComp k i delab
      elems := elems.push (← `(doElem| $(vs.idents[i]!):ident := $rhs))
    if step == ``ForInStep.yield then
      return elems.push (← `(doElem| continue))
    return elems.push (← `(doElem| break))
  if e.isAppOfArity ``Bind.bind 6 then
    let α := e.getArg! 2
    if mentionsForInStep (e.getArg! 4) then failure
    let ma ← withNaryArg 4 delab
    let .lam _ _ body _ := e.getArg! 5 | failure
    return ← withNaryArg 5 <| withBindingBodyUnusedName (avoid := vs.avoid) fun n => do
      let first ←
        if body.hasLooseBVars then `(doElem| let $(⟨n⟩):ident ← $ma:term)
        else if isUnitType α then `(doElem| $ma:term)
        else `(doElem| let _ ← $ma:term)
      return #[first] ++ (← delabBody vs)
  if let .letE n t val body nondep := e then
    if mentionsForInStep val then failure
    if let some i := vs.suggest.findIdx? (· == n) then
      if !body.containsFVar vs.cur[i]!.fvarId! then
        let rhs ← descend val 1 delab
        return ← withLetDecl vs.idents[i]!.getId t val (nondep := nondep) fun fv =>
          descend (body.instantiate1 fv) 2 do
            let assign ← `(doElem| $(vs.idents[i]!):ident := $rhs)
            return #[assign] ++ (← delabBody { vs with cur := vs.cur.set! i fv })
    let n ← getUnusedName n body (avoid := vs.avoid)
    let stxT ← descend t 0 delab
    let stxV ← descend val 1 delab
    let first ←
      if nondep then `(doElem| have $(mkIdent n) : $stxT := $stxV)
      else `(doElem| let $(mkIdent n) : $stxT := $stxV)
    return ← withLetDecl n t val (nondep := nondep) fun fvar =>
      descend (body.instantiate1 fvar) 2 do
        return #[first] ++ (← delabBody vs)
  if e.isAppOfArity ``ite 5 then
    let c ← withNaryArg 1 delab
    let t ← mkSeq (← withNaryArg 3 (delabBody vs))
    let f ← mkSeq (← withNaryArg 4 (delabBody vs))
    return #[← `(doElem| if $c:term then $t else $f)]
  if mentionsForInStep e then failure
  return #[← `(doElem| $(← delab):term)]

private def isPureUnit (e : Expr) : Bool :=
  e.isAppOfArity ``Pure.pure 4 && (e.appArg!.isConstOf ``PUnit.unit || e.appArg!.isConstOf ``Unit.unit)

private def loopArgs? (e : Expr) : Option (Nat × Nat × Nat) :=
  if e.isAppOfArity ``FixLoop.forIn 7 then some (3, 5, 6)
  else if e.isAppOfArity ``ForIn.forIn 8 && (e.getArg! 1).isConstOf ``FixLoop then some (4, 6, 7)
  else none

private def isDoneOf (cur : Array Expr) (v : Expr) (e : Expr) : Bool :=
  match stepValue? e with
  | some (k, arg) =>
    k == ``ForInStep.done && if cur.isEmpty then arg == v else tupleComps? cur.size arg == some cur
  | none => false

private def delabLoopElems (init? : Option (Array Expr × Array Term)) (cont? : Option Expr) :
    DelabM (Array (TSyntax `doElem) × Vars) := do
  let e ← getExpr
  let some (iβ, iInit, iF) := loopArgs? e | failure
  let .lam _ _ (.lam vn vt b _) _ := e.getArg! iF | failure
  let (suggest, roles) ← if isUnitType (e.getArg! iβ) then pure (#[], #[]) else loopVars vn vt b
  let k := suggest.size
  let (initEs, initStx) ← match init? with
    | some p => pure p
    | none => do
      let some comps := tupleComps? k (e.getArg! iInit) | failure
      pure (comps, ← (Array.range k).mapM fun i => withNaryArg iInit (withTupleComp k i delab))
  guard (initEs.size == k)
  let names ← chooseNames suggest fun i =>
    #[e.getArg! iF] ++ cont?.toArray ++ initEs.extract (i + 1) k
  let idents := names.map mkIdent
  let direct := roles.isEmpty && k == 1
  withNaryArg iF <| withBindingBodyUnusedName fun _ =>
    withBindingBody' (if direct then names[0]! else vn) pure fun v =>
      enterReads roles names 0 (if direct then #[v] else #[]) fun cur => do
        let vs : Vars := { idents, suggest, cur }
        let body ← getExpr
        let loop ←
          if body.isAppOfArity ``ite 5 && isDoneOf cur v (body.getArg! 4) then
            let c ← withNaryArg 1 delab
            let s ← mkSeq (← withNaryArg 3 (delabBody vs))
            `(doElem| while' $c do $s)
          else
            let s ← mkSeq (← delabBody vs)
            `(doElem| repeat' $s)
        let muts ← (Array.range k).mapM fun i =>
          `(doElem| let mut $(idents[i]!):ident := $(initStx[i]!))
        return (muts.push loop, vs)

private def loopResult (vs : Vars) : DelabM (Array (TSyntax `doElem)) := do
  let xs : Array Term := vs.idents.map (⟨·.raw⟩)
  match xs.size with
  | 0 => return #[]
  | 1 => return #[← `(doElem| $(mkIdent `pure):ident $(xs[0]!))]
  | _ => return #[← `(doElem| $(mkIdent `pure):ident ($(xs[0]!), $(xs.extract 1 xs.size),*))]

private def restElems : DelabM (Array (TSyntax `doElem)) := do
  if isPureUnit (← getExpr) then return #[]
  return (← delabDoElems).toArray.map (⟨·⟩)

private def delabLoopBind (init? : Option (Array Expr × Array Term)) :
    DelabM (Array (TSyntax `doElem)) := do
  let e ← getExpr
  guard <| e.isAppOfArity ``Bind.bind 6 && (loopArgs? (e.getArg! 4)).isSome
  let .lam cn ct body _ := e.getArg! 5 | failure
  let (loop, vs) ← withNaryArg 4 (delabLoopElems init? (some (e.getArg! 5)))
  if isPureUnit body then return loop
  let rest ← withNaryArg 5 do
    if !body.hasLooseBVars then
      withBindingBodyUnusedName fun _ => restElems
    else
      let k := vs.cur.size
      let names := vs.idents.map (·.getId)
      let roles? ← withLocalDeclD cn ct fun r => contReads k #[(r, 0)] (body.instantiate1 r) #[]
      match roles? with
      | some roles => withBindingBody cn (enterReads roles names 0 #[] fun _ => restElems)
      | none =>
        guard (k == 1)
        withBindingBody names[0]! restElems
  return loop ++ rest

private def toDo (elems : Array (TSyntax `doElem)) : DelabM Term := do
  let items ← elems.mapM fun i => `(doSeqItem| $i:doElem)
  `(do $items:doSeqItem*)

@[delab app.Distillery.FixLoop.forIn, delab app.ForIn.forIn]
def delabForIn : Delab := whenNotPPOption getPPExplicit do
  let (elems, vs) ← delabLoopElems none none
  toDo (elems ++ (← loopResult vs))

@[delab app.Bind.bind]
def delabBindForIn : Delab := whenNotPPOption getPPExplicit do
  toDo (← delabLoopBind none)

private def peelLets (e : Expr) (d : Nat := 0) : Nat × Expr :=
  match e with
  | .letE _ _ _ b _ => peelLets b (d + 1)
  | b => (d, b)

private def withoutInit (x : Expr) : Expr :=
  let setInit (l : Expr) : Expr := match loopArgs? l with
    | some (_, i, _) => mkAppN l.getAppFn (l.getAppArgs.set! i (mkConst ``Unit.unit))
    | none => l
  if x.isAppOfArity ``Bind.bind 6 then
    mkAppN x.getAppFn (x.getAppArgs.set! 4 (setInit (x.getArg! 4)))
  else setInit x

private partial def delabInitLets (d : Nat) (vals : Array Expr) (stxs : Array Term) :
    DelabM (Array (TSyntax `doElem)) := do
  if vals.size == d then
    let x ← getExpr
    if x.isAppOfArity ``Bind.bind 6 then return ← delabLoopBind (some (vals, stxs))
    let (elems, vs) ← delabLoopElems (some (vals, stxs)) none
    return elems ++ (← loopResult vs)
  let .letE n t v b nondep ← getExpr | failure
  guard !v.hasLooseBVars
  let stx ← descend v 1 delab
  withLetDecl (← mkFreshUserName n) t v (nondep := nondep) fun fv =>
    descend (b.instantiate1 fv) 2 (delabInitLets d (vals.push v) (stxs.push stx))

@[delab letE]
def delabLetForIn : Delab := whenNotPPOption getPPExplicit do
  let (d, x) := peelLets (← getExpr)
  let loop := if x.isAppOfArity ``Bind.bind 6 then x.getArg! 4 else x
  let some (_, iInit, _) := loopArgs? loop | failure
  let some comps := tupleComps? d (loop.getArg! iInit) | failure
  guard <| comps == (Array.range d).map fun j => mkBVar (d - 1 - j)
  guard !(withoutInit x).hasLooseBVars
  toDo (← delabInitLets d #[] #[])

end Distillery.FixLoop
