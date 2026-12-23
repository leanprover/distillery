import Demo.Instr

/-!
# Address computations, later branches and jumps between blocks

The rules of `lea`, of `mov` with a 32-bit immediate, and of a comparison that a later `jcc` reads,
and the jump rules for the exit relation `BlockExit`.
-/

open Std.WP Lean.Order Distillery Distillery.Kraken Distillery.Kraken.AInstr
open Distillery.Concretization (ofStateRepr ofStateRepr_pred)
open scoped Program.WP

/-! ## Address computations, 32-bit immediates, and comparisons that a later branch reads

`lea` writes an address without accessing memory. `mov r32, imm` zero-extends. A comparison that
a later `jcc` reads binds its two operands with `peek`; the branch reads the condition of the
flags as the comparison of the bound values (`abs_interp_ofSub`), so instructions that keep the
flags may run between the two. -/

namespace Distillery.Kraken.AInstr

section
variable [Host] [FunDecls] {Q : Unit → MachineData → Prop} {E : Int64 → MachineData → Prop}

theorem Spec.lea_reg_sib (rd b i : Reg64) (d : Int64) :
    ⦃ fun s => Q () { s with regs := s.regs.set64 rd (s.regs.get64 b + s.regs.get64 i * 8 + BitVec.ofInt 64 d.toInt) } ⦄
      (Directive.instr (.regular .W64 .W64 (.lea (.low rd .W64) ⟨some (.reg b), some ⟨i, .W64⟩, .int64 d⟩)))
    ⦃ Q; E ⦄ :=
  Program.WP.Spec.lea_reg_sib rd b i d

theorem Spec.lea_reg_base_disp (rd b : Reg64) (d : Int64) :
    ⦃ fun s => Q () { s with regs := s.regs.set64 rd (s.regs.get64 b + BitVec.ofInt 64 d.toInt) } ⦄
      (Directive.instr (.regular .W64 .W64 (.lea (.low rd .W64) ⟨some (.reg b), none, .int64 d⟩)))
    ⦃ Q; E ⦄ :=
  Program.WP.Spec.lea_reg_base_disp rd b d

theorem Spec.mov_reg32_imm (asz : Width) (r : Reg64) (i : Int64) :
    ⦃ fun s => Q () { s with regs := s.regs.set64 r ((i.toBitVec.setWidth 32).zeroExtend 64) } ⦄
      (Directive.instr (.regular asz .W32 (.mov (.reg (.low r .W32)) (.imm (.int64 i)))))
    ⦃ Q; E ⦄ :=
  Program.WP.Spec.mov_reg32_imm asz r i

end

section
variable [Host] [FunDecls] {Q : Unit → Unit → MachineData → Prop}
  {E : Int64 → Int64 → MachineData → Prop}

@[distill] theorem wrp_leaSib (rd b i : Reg64) (d : Int64) :
    (fun s => True → Q () () { s with regs := s.regs.set64 rd (s.regs.get64 b + s.regs.get64 i * 8 + BitVec.ofInt 64 d.toInt) })
      ⊑ wrp (ofStateRepr abs)
          (Directive.instr (.regular .W64 .W64 (.lea (.low rd .W64) ⟨some (.reg b), some ⟨i, .W64⟩, .int64 d⟩)))
          (modifyIf (fun _ => True) (setReg64 rd (sib 8 b i d))) Q E := by
  refine wrp_modifyIf (pre := fun _ => True) (g := fun _ => True)
    (fun Q E s _ hq => (Spec.lea_reg_sib (Q := Q) (E := E) rd b i d).le_wp s hq) ?_
  intro s _
  exact ⟨trivial, rfl⟩

@[distill] theorem wrp_leaBaseDisp (rd b : Reg64) (d : Int64) :
    (fun s => True → Q () () { s with regs := s.regs.set64 rd (s.regs.get64 b + BitVec.ofInt 64 d.toInt) })
      ⊑ wrp (ofStateRepr abs)
          (Directive.instr (.regular .W64 .W64 (.lea (.low rd .W64) ⟨some (.reg b), none, .int64 d⟩)))
          (modifyIf (fun _ => True) (setReg64 rd fun st => st.regs.get64 b + BitVec.ofInt 64 d.toInt)) Q E := by
  refine wrp_modifyIf (pre := fun _ => True) (g := fun _ => True)
    (fun Q E s _ hq => (Spec.lea_reg_base_disp (Q := Q) (E := E) rd b d).le_wp s hq) ?_
  intro s _
  exact ⟨trivial, rfl⟩

@[distill] theorem wrp_movReg32Imm (asz : Width) (r : Reg64) (i : Int64) :
    (fun s => True → Q () () { s with regs := s.regs.set64 r ((i.toBitVec.setWidth 32).zeroExtend 64) })
      ⊑ wrp (ofStateRepr abs)
          (Directive.instr (.regular asz .W32 (.mov (.reg (.low r .W32)) (.imm (.int64 i)))))
          (modifyIf (fun _ => True) (setReg64 r fun _ => (i.toBitVec.setWidth 32).zeroExtend 64)) Q E := by
  refine wrp_modifyIf (pre := fun _ => True) (g := fun _ => True)
    (fun Q E s _ hq => (Spec.mov_reg32_imm (Q := Q) (E := E) asz r i).le_wp s hq) ?_
  intro s _
  exact ⟨trivial, rfl⟩

@[distill] theorem wrp_cmpRegReg (asz : Width) (ra rb : Reg64)
    {Qp : Unit → BitVec 64 × BitVec 64 → MachineData → Prop} :
    (fun s => ∀ p, PureRefinement (s.regs.get64 ra, s.regs.get64 rb) p True Eq →
      Qp () p { s with status := StatusFlags.ofSub (s.regs.get64 ra) (s.regs.get64 rb) })
      ⊑ wrp (ofStateRepr abs)
          (Directive.instr (.regular asz .W64 (.cmp (.reg (.low ra .W64)) (.regOrMem (.reg (.low rb .W64))))))
          (peek fun (st : MachineData) => (st.regs.get64 ra, st.regs.get64 rb)) Qp E := by
  refine wrp_intro fun Qa Ea => ?_
  intro s hs
  simp only [meet_apply, meet_prop_eq_and, ofStateRepr_pred, wp_peek, abs_regs] at hs
  obtain ⟨hk, hw⟩ := hs
  refine (Program.WP.Spec.cmp_reg_reg asz ra rb).le_wp s ?_
  show (ofStateRepr abs).post Qp Qa () _
  rw [Concretization.post_pi]
  exact ⟨_, hk _ (PureRefinement.of_rel rfl), hw⟩

@[distill] theorem wrp_cmpRegImm (asz : Width) (r : Reg64) (i : Int64)
    {Qp : Unit → BitVec 64 × BitVec 64 → MachineData → Prop} :
    (fun s => ∀ p, PureRefinement (s.regs.get64 r, BitVec.setWidth 64 i.toBitVec) p True Eq →
      Qp () p { s with status := StatusFlags.ofSub (s.regs.get64 r) (BitVec.setWidth 64 i.toBitVec) })
      ⊑ wrp (ofStateRepr abs)
          (Directive.instr (.regular asz .W64 (.cmp (.reg (.low r .W64)) (.imm (.int64 i)))))
          (peek fun (st : MachineData) => (st.regs.get64 r, BitVec.setWidth 64 i.toBitVec)) Qp E := by
  refine wrp_intro fun Qa Ea => ?_
  intro s hs
  simp only [meet_apply, meet_prop_eq_and, ofStateRepr_pred, wp_peek, abs_regs] at hs
  obtain ⟨hk, hw⟩ := hs
  refine (Program.WP.Spec.cmp_reg_imm asz r i).le_wp s ?_
  show (ofStateRepr abs).post Qp Qa () _
  rw [Concretization.post_pi]
  exact ⟨_, hk _ (PureRefinement.of_rel rfl), hw⟩

end

@[distill_pure] theorem abs_interp_ofSub {cc : CondCode} {a b : BitVec 64} {p : BitVec 64 × BitVec 64}
    {P : Prop} (h : PureRefinement (a, b) p P Eq) :
    PureRefinement (cc.interp (StatusFlags.ofSub a b)) (cc.cmp p.1 p.2) P Eq :=
  fun hp => by rw [CondCode.interp_ofSub, ← h hp]

end Distillery.Kraken.AInstr


/-! ## Jumps under the block exit relation

The jump rules for `BlockExit p r₀ E`: a jump that stays in the frame goes to a label of `p`. -/

namespace Distillery.Kraken.AInstr

theorem blockExit_jump [Host] {p : Program} {r₀ : BitVec 64}
    {E : Int64 → Int64 → MachineData → Prop} {s : MachineData} {l : Label}
    (hst : stayIn r₀ s = true) (hl : l ∈ Program.labels p) : BlockExit p r₀ E (label l) (label l) s :=
  Or.inl ⟨hst, rfl, l, hl, rfl⟩

section
variable [Host] [FunDecls] {Q : Unit → Unit → MachineData → Prop}

@[distill] theorem wrp_jmp_blk {p : Program} {r₀ : BitVec 64} {E : Int64 → Int64 → MachineData → Prop} (asz osz : Width) (l : Label) :
    (fun s => l ∈ Program.labels p)
      ⊑ wrp (ofStateRepr abs)
          (Directive.instr (.regular asz osz (.jmp (.rel (.sub (.label l) .after_current_instruction)))))
          (branch (stayIn (r₀)) (fun _ => true) (label l)) Q (BlockExit p r₀ E) := by
  refine wrp_intro fun Qa Ea => ?_
  intro s hs
  simp only [meet_apply, meet_prop_eq_and, ofStateRepr_pred, wp_branch, ↓reduceIte] at hs
  obtain ⟨hmem, hw⟩ := hs
  refine (Program.WP.Spec.jmp_label asz osz l).le_wp s ?_
  show (ofStateRepr abs).post (BlockExit p r₀ E) Ea.1 (label l) s
  simp only [Concretization.post_pi, ofStateRepr_pred]
  exact ⟨label l, blockExit_jump hw.1 hmem, hw.2⟩

@[distill] theorem wrp_jcc_blk {p : Program} {r₀ : BitVec 64} {E : Int64 → Int64 → MachineData → Prop} (asz osz : Width) (cc : CondCode) (l : Label) (b : Bool) :
    (fun s => PureRefinement (cc.interp s.status) b True Eq ∧
      (b = true → l ∈ Program.labels p) ∧ (b = false → Q () () s))
      ⊑ wrp (ofStateRepr abs) (Directive.instr (.regular asz osz (.jcc cc l)))
          (branch (stayIn (r₀)) (fun _ => b) (label l)) Q (BlockExit p r₀ E) := by
  refine wrp_intro fun Qa Ea => ?_
  intro s hs
  simp only [meet_apply, meet_prop_eq_and, ofStateRepr_pred, wp_branch] at hs
  obtain ⟨⟨hb, hjmp, hfall⟩, hw⟩ := hs
  have hc : cc.interp s.status = b := hb trivial
  refine (Program.WP.Spec.jcc_label asz osz cc l).le_wp s ⟨fun h => ?_, fun h => ?_⟩
  · rw [hc] at h
    simp only [h, ↓reduceIte] at hw
    show (ofStateRepr abs).post (BlockExit p r₀ E) Ea.1 (label l) s
    simp only [Concretization.post_pi, ofStateRepr_pred]
    exact ⟨label l, blockExit_jump hw.1 (hjmp h), hw.2⟩
  · rw [hc] at h
    simp only [h, Bool.false_eq_true, ↓reduceIte] at hw
    show (ofStateRepr abs).post Q Qa () s
    simp only [Concretization.post_pi, ofStateRepr_pred]
    exact ⟨(), hfall h, hw⟩

@[distill default + 1] theorem wrp_cmpJcc_blk {p : Program} {r₀ : BitVec 64} {E : Int64 → Int64 → MachineData → Prop} (asz₁ asz₂ osz : Width) (ra rb : Reg64) (cc : CondCode)
    (l : Label) (p : Program) (k : Unit → BlockM MachineData Unit)
    (hN : Program.labels (Directive.instr (.regular asz₂ osz (.jcc cc l)) :: p) = []) :
    (fun s =>
      let s' := { s with status := StatusFlags.ofSub (s.regs.get64 ra) (s.regs.get64 rb) }
      (cc.cmp (s.regs.get64 ra) (s.regs.get64 rb) = true → l ∈ Program.labels p)
        ∧ (cc.cmp (s.regs.get64 ra) (s.regs.get64 rb) = false → wrp (ofStateRepr abs) p (k ()) Q (BlockExit p r₀ E) s'))
      ⊑ wrp (ofStateRepr abs)
          (Directive.instr (.regular asz₁ .W64
              (.cmp (.reg (.low ra .W64)) (.regOrMem (.reg (.low rb .W64)))))
            :: Directive.instr (.regular asz₂ osz (.jcc cc l)) :: p)
          (branch (stayIn (r₀)) (fun st => cc.cmp (st.regs.get64 ra) (st.regs.get64 rb)) (label l) >>= k) Q (BlockExit p r₀ E) := by
  refine wrp_intro fun Qa Ea => ?_
  intro s hs
  simp only [meet_apply, meet_prop_eq_and, ofStateRepr_pred, MonadicWP.wp_bind_eq,
    wp_branch, abs_regs] at hs
  obtain ⟨⟨hjmp, hfall⟩, hw⟩ := hs
  have h₂ : wp (Directive.instr (.regular asz₂ osz (.jcc cc l)))
      (fun _ => wp p ((ofStateRepr abs).post Q Qa) (EPostsConcretization.ePosts (ofStateRepr abs) (BlockExit p r₀ E) Qa Ea))
      (EPostsConcretization.ePosts (ofStateRepr abs) (BlockExit p r₀ E) Qa Ea)
      { s with status := StatusFlags.ofSub (s.regs.get64 ra) (s.regs.get64 rb) } := by
    refine (Program.WP.Spec.jcc_label asz₂ osz cc l).le_wp _ ⟨fun h => ?_, fun h => ?_⟩
    · rw [CondCode.interp_ofSub] at h
      simp only [h, ↓reduceIte] at hw
      show (ofStateRepr abs).post (BlockExit p r₀ E) Ea.1 (label l) _
      simp only [Concretization.post_pi, ofStateRepr_pred]
      exact ⟨label l, blockExit_jump hw.1 (hjmp h), hw.2⟩
    · rw [CondCode.interp_ofSub] at h
      simp only [h, Bool.false_eq_true, ↓reduceIte] at hw
      refine wrp_transport (P := wrp (ofStateRepr abs) p (k ()) Q (BlockExit p r₀ E)) PartialOrder.rel_refl Qa Ea _ ?_
      simp only [meet_apply, meet_prop_eq_and, ofStateRepr_pred]
      exact ⟨hfall h, hw⟩
  have h₁ : wp (Directive.instr (.regular asz₁ .W64
        (.cmp (.reg (.low ra .W64)) (.regOrMem (.reg (.low rb .W64))))))
      (fun _ => wp (Directive.instr (.regular asz₂ osz (.jcc cc l)) :: p)
        ((ofStateRepr abs).post Q Qa) (EPostsConcretization.ePosts (ofStateRepr abs) (BlockExit p r₀ E) Qa Ea))
      (EPostsConcretization.ePosts (ofStateRepr abs) (BlockExit p r₀ E) Qa Ea) s :=
    (Program.WP.Spec.cmp_reg_reg asz₁ ra rb).le_wp s (Program.wp_cons hN h₂)
  exact Program.wp_cons (by rw [Program.labels_cons_instr]; exact hN) h₁

@[distill default + 1] theorem wrp_testJcc_blk {p : Program} {r₀ : BitVec 64} {E : Int64 → Int64 → MachineData → Prop} (asz₁ asz₂ osz : Width) (ra rb : Reg64) (cc : CondCode)
    (l : Label) (p : Program) (k : Unit → BlockM MachineData Unit)
    (hN : Program.labels (Directive.instr (.regular asz₂ osz (.jcc cc l)) :: p) = []) :
    (fun s => ∀ af : Bool,
      let s' := { s with status := StatusFlags.ofLogic (s.regs.get64 ra &&& s.regs.get64 rb) af }
      (cc.cmp (s.regs.get64 ra &&& s.regs.get64 rb) 0 = true → l ∈ Program.labels p)
        ∧ (cc.cmp (s.regs.get64 ra &&& s.regs.get64 rb) 0 = false →
            wrp (ofStateRepr abs) p (k ()) Q (BlockExit p r₀ E) s'))
      ⊑ wrp (ofStateRepr abs)
          (Directive.instr (.regular asz₁ .W64
              (.test (.reg (.low ra .W64)) (.regOrMem (.reg (.low rb .W64)))))
            :: Directive.instr (.regular asz₂ osz (.jcc cc l)) :: p)
          (branch (stayIn (r₀)) (fun st => cc.cmp (st.regs.get64 ra &&& st.regs.get64 rb) 0) (label l) >>= k) Q (BlockExit p r₀ E) := by
  refine wrp_intro fun Qa Ea => ?_
  intro s hs
  simp only [meet_apply, meet_prop_eq_and, ofStateRepr_pred, MonadicWP.wp_bind_eq,
    wp_branch, abs_regs] at hs
  obtain ⟨hpre, hw⟩ := hs
  have h₂ : ∀ af : Bool, wp (Directive.instr (.regular asz₂ osz (.jcc cc l)))
      (fun _ => wp p ((ofStateRepr abs).post Q Qa) (EPostsConcretization.ePosts (ofStateRepr abs) (BlockExit p r₀ E) Qa Ea))
      (EPostsConcretization.ePosts (ofStateRepr abs) (BlockExit p r₀ E) Qa Ea)
      { s with status := StatusFlags.ofLogic (s.regs.get64 ra &&& s.regs.get64 rb) af } := by
    intro af
    obtain ⟨hjmp, hfall⟩ := hpre af
    refine (Program.WP.Spec.jcc_label asz₂ osz cc l).le_wp _ ⟨fun h => ?_, fun h => ?_⟩
    · rw [CondCode.interp_ofLogic] at h
      simp only [h, ↓reduceIte] at hw
      show (ofStateRepr abs).post (BlockExit p r₀ E) Ea.1 (label l) _
      simp only [Concretization.post_pi, ofStateRepr_pred]
      exact ⟨label l, blockExit_jump hw.1 (hjmp h), hw.2⟩
    · rw [CondCode.interp_ofLogic] at h
      simp only [h, Bool.false_eq_true, ↓reduceIte] at hw
      refine wrp_transport (P := wrp (ofStateRepr abs) p (k ()) Q (BlockExit p r₀ E)) PartialOrder.rel_refl Qa Ea _ ?_
      simp only [meet_apply, meet_prop_eq_and, ofStateRepr_pred]
      exact ⟨hfall h, hw⟩
  have h₁ : wp (Directive.instr (.regular asz₁ .W64
        (.test (.reg (.low ra .W64)) (.regOrMem (.reg (.low rb .W64))))))
      (fun _ => wp (Directive.instr (.regular asz₂ osz (.jcc cc l)) :: p)
        ((ofStateRepr abs).post Q Qa) (EPostsConcretization.ePosts (ofStateRepr abs) (BlockExit p r₀ E) Qa Ea))
      (EPostsConcretization.ePosts (ofStateRepr abs) (BlockExit p r₀ E) Qa Ea) s :=
    (Program.WP.Spec.test_reg_reg asz₁ ra rb).le_wp s fun af => Program.wp_cons hN (h₂ af)
  exact Program.wp_cons (by rw [Program.labels_cons_instr]; exact hN) h₁

@[distill default + 1] theorem wrp_subJcc_blk {p : Program} {r₀ : BitVec 64} {E : Int64 → Int64 → MachineData → Prop} (asz₁ asz₂ osz : Width) (rd rs : Reg64) (cc : CondCode)
    (l : Label) (p : Program) (k : Unit → BlockM MachineData Unit)
    (hN : Program.labels (Directive.instr (.regular asz₂ osz (.jcc cc l)) :: p) = []) :
    (fun s =>
      let s' := { s with regs := s.regs.set64 rd (s.regs.get64 rd - s.regs.get64 rs), status := StatusFlags.ofSub (s.regs.get64 rd) (s.regs.get64 rs) }
      (cc.cmp (s.regs.get64 rd) (s.regs.get64 rs) = true → l ∈ Program.labels p)
        ∧ (cc.cmp (s.regs.get64 rd) (s.regs.get64 rs) = false → wrp (ofStateRepr abs) p (k ()) Q (BlockExit p r₀ E) s'))
      ⊑ wrp (ofStateRepr abs)
          (Directive.instr (.regular asz₁ .W64
              (.sub (.reg (.low rd .W64)) (.regOrMem (.reg (.low rs .W64)))))
            :: Directive.instr (.regular asz₂ osz (.jcc cc l)) :: p)
          (peek (fun st => cc.cmp (st.regs.get64 rd) (st.regs.get64 rs)) >>= fun c =>
            modifyIf (fun _ => True) (setReg64 rd fun st => st.regs.get64 rd - st.regs.get64 rs) >>= fun _ =>
            branch (stayIn (r₀)) (fun _ => c) (label l) >>= k) Q (BlockExit p r₀ E) := by
  refine wrp_intro fun Qa Ea => ?_
  intro s hs
  simp only [meet_apply, meet_prop_eq_and, ofStateRepr_pred, MonadicWP.wp_bind_eq, wp_peek,
    wp_modifyIf, wp_branch, abs_regs] at hs
  obtain ⟨⟨hjmp, hfall⟩, -, hw⟩ := hs
  have h₂ : wp (Directive.instr (.regular asz₂ osz (.jcc cc l)))
      (fun _ => wp p ((ofStateRepr abs).post Q Qa) (EPostsConcretization.ePosts (ofStateRepr abs) (BlockExit p r₀ E) Qa Ea))
      (EPostsConcretization.ePosts (ofStateRepr abs) (BlockExit p r₀ E) Qa Ea)
      { s with regs := s.regs.set64 rd (s.regs.get64 rd - s.regs.get64 rs), status := StatusFlags.ofSub (s.regs.get64 rd) (s.regs.get64 rs) } := by
    refine (Program.WP.Spec.jcc_label asz₂ osz cc l).le_wp _ ⟨fun h => ?_, fun h => ?_⟩
    · rw [CondCode.interp_ofSub] at h
      simp only [h, ↓reduceIte] at hw
      show (ofStateRepr abs).post (BlockExit p r₀ E) Ea.1 (label l) _
      simp only [Concretization.post_pi, ofStateRepr_pred]
      exact ⟨label l, blockExit_jump hw.1 (hjmp h), hw.2⟩
    · rw [CondCode.interp_ofSub] at h
      simp only [h, Bool.false_eq_true, ↓reduceIte] at hw
      refine wrp_transport (P := wrp (ofStateRepr abs) p (k ()) Q (BlockExit p r₀ E)) PartialOrder.rel_refl Qa Ea _ ?_
      simp only [meet_apply, meet_prop_eq_and, ofStateRepr_pred]
      exact ⟨hfall h, hw⟩
  have h₁ : wp (Directive.instr (.regular asz₁ .W64
        (.sub (.reg (.low rd .W64)) (.regOrMem (.reg (.low rs .W64))))))
      (fun _ => wp (Directive.instr (.regular asz₂ osz (.jcc cc l)) :: p)
        ((ofStateRepr abs).post Q Qa) (EPostsConcretization.ePosts (ofStateRepr abs) (BlockExit p r₀ E) Qa Ea))
      (EPostsConcretization.ePosts (ofStateRepr abs) (BlockExit p r₀ E) Qa Ea) s :=
    (Spec.sub_reg_reg asz₁ rd rs).le_wp s (Program.wp_cons hN h₂)
  exact Program.wp_cons (by rw [Program.labels_cons_instr]; exact hN) h₁

@[distill default + 2] theorem wrp_cmpJccJcc_blk {p : Program} {r₀ : BitVec 64} {E : Int64 → Int64 → MachineData → Prop} (asz₁ asz₂ asz₃ osz₂ osz₃ : Width) (ra rb : Reg64)
    (c₁ c₂ : CondCode) (l₁ l₂ : Label) (p : Program) (k : Unit → BlockM MachineData Unit)
    (hN₂ : Program.labels (Directive.instr (.regular asz₂ osz₂ (.jcc c₁ l₁))
      :: Directive.instr (.regular asz₃ osz₃ (.jcc c₂ l₂)) :: p) = [])
    (hN₃ : Program.labels (Directive.instr (.regular asz₃ osz₃ (.jcc c₂ l₂)) :: p) = []) :
    (fun s =>
      let s' := { s with status := StatusFlags.ofSub (s.regs.get64 ra) (s.regs.get64 rb) }
      (c₁.cmp (s.regs.get64 ra) (s.regs.get64 rb) = true → l₁ ∈ Program.labels p)
        ∧ (c₁.cmp (s.regs.get64 ra) (s.regs.get64 rb) = false →
          (c₂.cmp (s.regs.get64 ra) (s.regs.get64 rb) = true → l₂ ∈ Program.labels p)
            ∧ (c₂.cmp (s.regs.get64 ra) (s.regs.get64 rb) = false →
              wrp (ofStateRepr abs) p (k ()) Q (BlockExit p r₀ E) s')))
      ⊑ wrp (ofStateRepr abs)
          (Directive.instr (.regular asz₁ .W64
              (.cmp (.reg (.low ra .W64)) (.regOrMem (.reg (.low rb .W64)))))
            :: Directive.instr (.regular asz₂ osz₂ (.jcc c₁ l₁))
            :: Directive.instr (.regular asz₃ osz₃ (.jcc c₂ l₂)) :: p)
          (branch (stayIn (r₀)) (fun st => c₁.cmp (st.regs.get64 ra) (st.regs.get64 rb)) (label l₁) >>= fun _ =>
            branch (stayIn (r₀)) (fun st => c₂.cmp (st.regs.get64 ra) (st.regs.get64 rb)) (label l₂) >>= k) Q (BlockExit p r₀ E) := by
  refine wrp_intro fun Qa Ea => ?_
  intro s hs
  simp only [meet_apply, meet_prop_eq_and, ofStateRepr_pred, MonadicWP.wp_bind_eq,
    wp_branch, abs_regs] at hs
  obtain ⟨⟨hjmp₁, hfall₁⟩, hw⟩ := hs
  let s' := { s with status := StatusFlags.ofSub (s.regs.get64 ra) (s.regs.get64 rb) }
  have hpost : ∀ (l : Label) (cl : Int64), (BlockExit p r₀ E) (label l) cl s' → Ea.1 cl (abs s) →
      (ofStateRepr abs).post (BlockExit p r₀ E) Ea.1 (label l) s' := by
    intro l cl he hea
    simp only [Concretization.post_pi, ofStateRepr_pred]
    exact ⟨cl, he, hea⟩
  have h₃ : wp (Directive.instr (.regular asz₃ osz₃ (.jcc c₂ l₂)))
      (fun _ => wp p ((ofStateRepr abs).post Q Qa) (EPostsConcretization.ePosts (ofStateRepr abs) (BlockExit p r₀ E) Qa Ea))
      (EPostsConcretization.ePosts (ofStateRepr abs) (BlockExit p r₀ E) Qa Ea) s' →
      wp (Directive.instr (.regular asz₃ osz₃ (.jcc c₂ l₂)) :: p) ((ofStateRepr abs).post Q Qa)
        (EPostsConcretization.ePosts (ofStateRepr abs) (BlockExit p r₀ E) Qa Ea) s' := Program.wp_cons hN₃
  have h₂ : wp (Directive.instr (.regular asz₂ osz₂ (.jcc c₁ l₁)))
      (fun _ => wp (Directive.instr (.regular asz₃ osz₃ (.jcc c₂ l₂)) :: p)
        ((ofStateRepr abs).post Q Qa) (EPostsConcretization.ePosts (ofStateRepr abs) (BlockExit p r₀ E) Qa Ea))
      (EPostsConcretization.ePosts (ofStateRepr abs) (BlockExit p r₀ E) Qa Ea) s' := by
    refine (Program.WP.Spec.jcc_label asz₂ osz₂ c₁ l₁).le_wp _ ⟨fun h => ?_, fun h => ?_⟩
    · rw [CondCode.interp_ofSub] at h
      simp only [h, ↓reduceIte] at hw
      exact hpost l₁ _ (blockExit_jump hw.1 (hjmp₁ h)) hw.2
    · rw [CondCode.interp_ofSub] at h
      simp only [h, Bool.false_eq_true, ↓reduceIte] at hw
      obtain ⟨hjmp₂, hfall₂⟩ := hfall₁ h
      refine h₃ ((Program.WP.Spec.jcc_label asz₃ osz₃ c₂ l₂).le_wp _ ⟨fun h' => ?_, fun h' => ?_⟩)
      · rw [CondCode.interp_ofSub] at h'
        simp only [h', ↓reduceIte] at hw
        exact hpost l₂ _ (blockExit_jump hw.1 (hjmp₂ h')) hw.2
      · rw [CondCode.interp_ofSub] at h'
        simp only [h', Bool.false_eq_true, ↓reduceIte] at hw
        refine wrp_transport (P := wrp (ofStateRepr abs) p (k ()) Q (BlockExit p r₀ E)) PartialOrder.rel_refl Qa Ea _ ?_
        simp only [meet_apply, meet_prop_eq_and, ofStateRepr_pred]
        exact ⟨hfall₂ h', hw⟩
  have h₁ : wp (Directive.instr (.regular asz₁ .W64
        (.cmp (.reg (.low ra .W64)) (.regOrMem (.reg (.low rb .W64))))))
      (fun _ => wp (Directive.instr (.regular asz₂ osz₂ (.jcc c₁ l₁))
          :: Directive.instr (.regular asz₃ osz₃ (.jcc c₂ l₂)) :: p)
        ((ofStateRepr abs).post Q Qa) (EPostsConcretization.ePosts (ofStateRepr abs) (BlockExit p r₀ E) Qa Ea))
      (EPostsConcretization.ePosts (ofStateRepr abs) (BlockExit p r₀ E) Qa Ea) s :=
    (Program.WP.Spec.cmp_reg_reg asz₁ ra rb).le_wp s (Program.wp_cons hN₂ h₂)
  exact Program.wp_cons (by rw [Program.labels_cons_instr]; exact hN₂) h₁

@[distill default + 1] theorem wrp_testJcc8_blk {p : Program} {r₀ : BitVec 64} {E : Int64 → Int64 → MachineData → Prop} (asz₁ asz₂ osz : Width) (ra rb : Reg64) (cc : CondCode)
    (l : Label) (p : Program) (k : Unit → BlockM MachineData Unit)
    (hN : Program.labels (Directive.instr (.regular asz₂ osz (.jcc cc l)) :: p) = []) :
    (fun s => ∀ af : Bool,
      let v := (s.regs.get64 ra).take 8 &&& (s.regs.get64 rb).take 8
      let s' := { s with status := StatusFlags.from_result v { cf := false, af := af, of := false } }
      (cc.interp (StatusFlags.from_result v { cf := false, af := false, of := false }) = true →
          l ∈ Program.labels p)
        ∧ (cc.interp (StatusFlags.from_result v { cf := false, af := false, of := false }) = false →
          wrp (ofStateRepr abs) p (k ()) Q (BlockExit p r₀ E) s'))
      ⊑ wrp (ofStateRepr abs)
          (Directive.instr (.regular asz₁ .W8
              (.test (.reg (.low ra .W8)) (.regOrMem (.reg (.low rb .W8)))))
            :: Directive.instr (.regular asz₂ osz (.jcc cc l)) :: p)
          (branch (stayIn (r₀)) (fun st => cc.interp (StatusFlags.from_result
              ((st.regs.get64 ra).take 8 &&& (st.regs.get64 rb).take 8)
              { cf := false, af := false, of := false })) (label l) >>= k) Q (BlockExit p r₀ E) := by
  refine wrp_intro fun Qa Ea => ?_
  intro s hs
  simp only [meet_apply, meet_prop_eq_and, ofStateRepr_pred, MonadicWP.wp_bind_eq,
    wp_branch, abs_regs] at hs
  obtain ⟨hpre, hw⟩ := hs
  have h₂ : ∀ af : Bool, wp (Directive.instr (.regular asz₂ osz (.jcc cc l)))
      (fun _ => wp p ((ofStateRepr abs).post Q Qa) (EPostsConcretization.ePosts (ofStateRepr abs) (BlockExit p r₀ E) Qa Ea))
      (EPostsConcretization.ePosts (ofStateRepr abs) (BlockExit p r₀ E) Qa Ea)
      { s with status := StatusFlags.from_result ((s.regs.get64 ra).take 8 &&& (s.regs.get64 rb).take 8) { cf := false, af := af, of := false } } := by
    intro af
    obtain ⟨hjmp, hfall⟩ := hpre af
    refine (Program.WP.Spec.jcc_label asz₂ osz cc l).le_wp _ ⟨fun h => ?_, fun h => ?_⟩
    · rw [CondCode.interp_from_result_af] at h
      simp only [h, ↓reduceIte] at hw
      show (ofStateRepr abs).post (BlockExit p r₀ E) Ea.1 (label l) _
      simp only [Concretization.post_pi, ofStateRepr_pred]
      exact ⟨label l, blockExit_jump hw.1 (hjmp h), hw.2⟩
    · rw [CondCode.interp_from_result_af] at h
      simp only [h, Bool.false_eq_true, ↓reduceIte] at hw
      refine wrp_transport (P := wrp (ofStateRepr abs) p (k ()) Q (BlockExit p r₀ E)) PartialOrder.rel_refl Qa Ea _ ?_
      simp only [meet_apply, meet_prop_eq_and, ofStateRepr_pred]
      exact ⟨hfall h, hw⟩
  have h₁ : wp (Directive.instr (.regular asz₁ .W8
        (.test (.reg (.low ra .W8)) (.regOrMem (.reg (.low rb .W8))))))
      (fun _ => wp (Directive.instr (.regular asz₂ osz (.jcc cc l)) :: p)
        ((ofStateRepr abs).post Q Qa) (EPostsConcretization.ePosts (ofStateRepr abs) (BlockExit p r₀ E) Qa Ea))
      (EPostsConcretization.ePosts (ofStateRepr abs) (BlockExit p r₀ E) Qa Ea) s :=
    (Spec.test_reg8_reg8 asz₁ ra rb).le_wp s fun af => Program.wp_cons hN (h₂ af)
  exact Program.wp_cons (by rw [Program.labels_cons_instr]; exact hN) h₁

end

end Distillery.Kraken.AInstr
