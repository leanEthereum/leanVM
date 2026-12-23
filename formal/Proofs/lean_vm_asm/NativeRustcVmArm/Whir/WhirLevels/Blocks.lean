module

public import NativeRustcVmArm.Whir.WhirLevels.Basic
public import NativeRustcVmArm.Whir.State

/-!
# `whir_levels`: blocks shared by the levels

Read-only blocks preserve the frame; a call setup writes only the outgoing stack slot.
Conditional failure goes to `b41`; both success and failure return through `b42`.
-/

namespace NativeRustcVmArm.Whir.WhirLevels

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmArm.Ring NativeRustcVm.Whir LeanVM.Parameters NativeRustcVmArm.Vm.WhirLevels

public section

theorem inf [Host] {k : Nat} (hp : Placed code k) {bl : List Directive} {j : Nat}
    (hb : bl.IsInfixAt code j) (hne : bl ≠ []) : bl.IsInfixAt Host.prog (k + j) :=
  hb.trans hp.1 hne

/-- The frame's environment. -/
abbrev frameEnv (m0 st : MachineData) : Env := Env.ofMachine st [(base m0 112, 112)]

section
variable [Labels] {a : NativeRustcVm.Region} {s0 : TState} {levels : List Whir.Level} {ba : BasisAddrs}
  {b : BasisW} {claim : EW} {m0 : MachineData} {rate : Nat}

theorem frame_region (c : Ctx a s0 levels ba b claim m0 rate) {st : MachineData} (hf : WFr m0 st) :
    NativeRustcVm.Mapped st.dmem (base m0 112) 112 ∧ NoWrap (base m0 112) 112 := by
  have hN := c.hN
  have hv := stack_val.1
  exact ⟨fun i hi ↦ hf.kept _ (frame_mapped c.stack (by omega) i hi), base_noWrap (by omega)⟩

theorem frame_wf (c : Ctx a s0 levels ba b claim m0 rate) {st : MachineData} (hf : WFr m0 st) :
    (frameEnv m0 st).WF :=
  Env.wf_of ⟨frame_region c hf, trivial⟩ (List.pairwise_singleton _ _)

theorem frame_match (c : Ctx a s0 levels ba b claim m0 rate) {st : MachineData} (hf : WFr m0 st) :
    Match (frameEnv m0 st) epiS st := by
  have hN := c.hN
  have hv := stack_val.1
  refine match_ofMachine ⟨rfl, fun _ ↦ ?_, trivial⟩ ?_ trivial trivial trivial trivial
  · have hb := base_toNat (m0 := m0) (F := 112) (by omega)
    have ha := c.stack.1
    show (base m0 112).toNat % 16 = 0
    omega
  · rw [hf.sp]; simp [Sym.eval]

theorem map_levels (c : Ctx a s0 levels ba b claim m0 rate) {st : MachineData} (hf : WFr m0 st)
    {n : Nat} (hn : n ≤ levelBytes * levels.length) :
    NativeRustcVm.Mapped st.dmem (lvA m0) n ∧ NoWrap (lvA m0) n :=
  ⟨fun i hi ↦ hf.kept _ (c.lin.1.1 i (by omega)), NativeRustcVm.NoWrap.mono c.lin.1.2 hn⟩

theorem map_state (c : Ctx a s0 levels ba b claim m0 rate) {st : MachineData} (hf : WFr m0 st) :
    NativeRustcVm.Mapped st.dmem (pA m0) 32 ∧ NoWrap (pA m0) 32 :=
  ⟨fun i hi ↦ hf.kept _ (c.pout.1.1 i (by unfold whirBytes; omega)),
    NativeRustcVm.NoWrap.mono c.pout.1.2.1 (by native_decide)⟩

omit [Labels] in
theorem pairwise_two {α : Type} {R : α → α → Prop} {x y : α} (h : R x y) :
    [x, y].Pairwise R := List.pairwise_cons.mpr ⟨by simpa using h, List.pairwise_singleton _ _⟩

theorem no_stack_write (c : Ctx a s0 levels ba b claim m0 rate) {st st' : MachineData}
    (hk : Kept st.dmem st'.dmem) (hs : SameOutside st.dmem st'.dmem (InRange (base m0 112) 112))
    {s : TState} {w : WhirStateW} (ht : TStateAt st.dmem (tA m0) a s)
    (hw : WhirStateAt st.dmem (pA m0) w) :
    TStateAt st'.dmem (tA m0) a s ∧ WhirStateAt st'.dmem (pA m0) w := by
  have hN := c.hN
  have hv := stack_val.1
  have hf : 112 ≤ whirLevelsStack := by omega
  have hn := base_noWrap hN
  have fp := ht.footprint
  refine ⟨ht.frame hk (fun q hq ↦ ⟨fun h ↦ c.outs_not_frame hf (Or.inr h) hq,
    fun h ↦ NativeRustcVm.Apart.not_inRange c.tok.2.1 fp.2.1.2 hn h (frame_sub hN hf hq)⟩) hs,
    hw.agree fun j hj _ ↦ hs _ fun hq ↦ c.outs_not_frame hf
      (Or.inl (NativeRustcVm.inRange_add (by unfold stateBytes at hj; unfold whirBytes; omega)
        (by have := c.pout.1.2.1; unfold NoWrap at this; omega))) hq⟩

omit [Labels] in
/-- The frame's changes are the contract's. -/
theorem changes_of {st : MachineData} (hf : WFr m0 st) : ChangesIn m0 st whirLevelsStack
    [⟨pA m0, whirBytes⟩, ⟨tA m0, tstateBytes⟩] :=
  NativeRustcVm.SameOutside.mono hf.same fun q hq ↦ by
    rcases hq with hq | hq | hq
    · exact Or.inr hq
    · exact Or.inl ⟨_, List.mem_cons_self, hq⟩
    · exact Or.inl ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hq⟩

end

section
variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {levels : List Whir.Level} {ba : BasisAddrs}
  {b : BasisW} {claim : EW} {m0 : MachineData} {rate : Nat} {k : Nat}

/-- **A block reading the `n` bytes at register `r`**, from a state of the frame: the frame and
the memory kept. -/
theorem readBlock {st : MachineState} (hf : WFr m0 st.data) {ds : List Directive} {j : Nat}
    {r : XReg} {n : Nat} {x0 : BitVec 64} {S' : SState} {x : Exit} {R : MachineState → Prop}
    (hk : ds.IsInfixAt Host.prog j) (hx : exec ds (init [(n, false)] .sp [(r, .ptr 0 0)]) =
      some (S', x)) (hpc : st.pc = Host.addrOf j) (hr : (st.data.regs.getXReg r).toBitVec = x0)
    (hmap : NativeRustcVm.Mapped st.data.dmem x0 n) (hnw : NoWrap x0 n)
    (hmem : S'.mem = []) (hsp : S'.sp = .sp)
    (hkeep : (init [(n, false)] .sp [(r, .ptr 0 0)]).reg .X29 = some (.reg .X29) ∧
      S'.reg .X29 = some (.reg .X29))
    (cont : ∀ st', WFr m0 st'.data → st'.data.dmem = st.data.dmem →
      Match (Env.ofMachine st.data [(x0, n)]) (init [(n, false)] .sp [(r, .ptr 0 0)]) st.data →
      Match (Env.ofMachine st.data [(x0, n)]) S' st'.data →
      PcOk (Env.ofMachine st.data [(x0, n)]) x (Host.addrOf (j + ds.length)) st' →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hwf : (Env.ofMachine st.data [(x0, n)]).WF :=
    Env.wf_of ⟨⟨hmap, hnw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match (Env.ofMachine st.data [(x0, n)]) (init [(n, false)] .sp [(r, .ptr 0 0)])
      st.data :=
    match_ofMachine ⟨rfl, fun h ↦ absurd h (by native_decide), trivial⟩ rfl
      ⟨by simp [Sym.eval, hr], trivial⟩ trivial trivial trivial
  refine exec_at hk hx hwf hpc hm fun st' hm' hpc' ↦
    cont st' ?_ (hm'.dmem_eq hwf hmem) hm hm' hpc'
  refine Fr.ofBlock hf hm hm' hwf rfl hmem (by rw [hsp]; rfl) fun r' hr' ↦ ?_
  simp only [keep, List.mem_cons, List.not_mem_nil, or_false] at hr'
  subst hr'
  exact ⟨_, hkeep.1, hkeep.2⟩

/-- **The `None` test** after a call: `b41` on `0`, the following block on `1`. -/
theorem cbz_step (hp : Placed code k) {j : Nat} (hj : b2.IsInfixAt code j) {st : MachineState}
    (hf : WFr m0 st.data) (hpc : st.pc = Host.addrOf (k + j)) {R : MachineState → Prop}
    (hx : st.data.regs.X0 = 0 ∨ st.data.regs.X0 = 1)
    (c0 : st.data.regs.X0 = 0 → ∀ st', st'.pc = Host.addrOf (k + b41Offset) → WFr m0 st'.data →
      st'.data.dmem = st.data.dmem →
      (∀ r, st'.data.regs.getXReg r = st.data.regs.getXReg r) → Eventually (step1 Host.exe) R st')
    (c1 : st.data.regs.X0 = 1 → ∀ st', st'.pc = Host.addrOf (k + (j + 1)) → WFr m0 st'.data →
      st'.data.dmem = st.data.dmem →
      (∀ r, st'.data.regs.getXReg r = st.data.regs.getXReg r) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  refine hf.regsBlock (inf hp hj (by simp [b2])) run_b2 hpc rfl rfl (by native_decide)
    fun st1 hf1 hd1 hm1 hpc1 ↦ ?_
  have hk1 : ∀ r' : XReg, st1.data.regs.getXReg r' = st.data.regs.getXReg r' := fun r' ↦
    reg_of hm1 (v := .reg r') (by cases r' <;> rfl) rfl
  simp only [PcOk] at hpc1
  rcases hx with hx | hx
  · have hc : (SBool.cmp CmpOp.eq RegWidth.W32 (Sym.reg XReg.X0) (Sym.lit 0)).eval
        (Env.ofMachine st.data []) = true := by
      simp only [SBool.eval, Sym.eval, Env.ofMachine_regs]
      rw [show st.data.regs.getXReg .X0 = st.data.regs.X0 from rfl, hx]
      rfl
    simp only [hc, ↓reduceIte] at hpc1
    rw [hp.label (j := b41Offset) label_29_at] at hpc1
    exact c0 hx st1 hpc1 hf1 hd1 hk1
  · have hc : (SBool.cmp CmpOp.eq RegWidth.W32 (Sym.reg XReg.X0) (Sym.lit 0)).eval
        (Env.ofMachine st.data []) = false := by
      simp only [SBool.eval, Sym.eval, Env.ofMachine_regs]
      rw [show st.data.regs.getXReg .X0 = st.data.regs.X0 from rfl, hx]
      rfl
    rw [hc] at hpc1
    simp only [Bool.false_eq_true, ↓reduceIte] at hpc1
    exact c1 hx st1 (by rw [hpc1]; simp [b2, Nat.add_assoc]) hf1 hd1 hk1

/-- Both exits restore the frame; the return value already carries the model verdict. -/
theorem exit (hp : Placed code k) (c : Ctx a s0 levels ba b claim m0 rate)
    {st : MachineState} (hf : WFr m0 st.data) (hpc : st.pc = Host.addrOf (k + b42Offset))
    (hval : st.data.regs.X0 = okWord (runAll s0 levels b claim m0).isSome)
    (hnext : NextAt st.data.dmem (tA m0) a (runAll s0 levels b claim m0)) :
    Eventually (step1 Host.exe) (Goal a s0 levels b claim m0) st := by
  have hwf := frame_wf c hf
  refine exec_at (inf hp b42_in_code (by simp [b42])) run_b42 hwf hpc (frame_match c hf)
    fun st' hm' hpc' ↦ .done _ ?_
  obtain ⟨hret, hsv⟩ := hf.exit hm' hwf (by native_decide)
  have hd : st'.data.dmem = st.data.dmem := hm'.dmem_eq hwf rfl
  have h0 : st'.data.regs.X0 = st.data.regs.X0 := reg_of hm' (r := .X0) rfl rfl
  simp only [PcOk] at hpc'
  refine ⟨hpc'.trans hret, h0.trans hval, hd.symm ▸ hnext, ?_, hsv⟩
  intro q hq
  rw [hd]
  exact changes_of hf q hq

/-- Reject, before restoring the saved registers. -/
theorem exit_none (hp : Placed code k) (c : Ctx a s0 levels ba b claim m0 rate)
    {st : MachineState} (hf : WFr m0 st.data) (hpc : st.pc = Host.addrOf (k + b41Offset))
    (hR : runAll s0 levels b claim m0 = none) :
    Eventually (step1 Host.exe) (Goal a s0 levels b claim m0) st := by
  refine hf.regsBlock (inf hp b41_in_code (by simp [b41])) run_b41 hpc rfl rfl (by native_decide)
    fun st' hf' _ hm' hpc' ↦ ?_
  refine exit hp c hf' (by rw [hpc', Nat.add_assoc, b41_next]) ?_ ?_
  · rw [hR]
    exact reg_of hm' (r := .X0) rfl rfl
  · rw [hR]; intro x s' h; cases h

end

end

end NativeRustcVmArm.Whir.WhirLevels
