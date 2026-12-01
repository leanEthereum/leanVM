module

public import X86.Pilot.ApplyHintWalks
public import X86.Pilot.MallocKit

/-!
# `cpu::execute::apply_hint`, the dispatch

`apply_hint(h, fp, m, g, advice)` (`crates/stable_prover/lean_vm_core/src/cpu/execute.rs`) matches on the `RHint`
at RDI: its `u32` tag `t` (`RHint`'s variants in declaration order, `FrameAddress` 0 to `Print` 15) selects arm `t`
through `.LJTI202_0`. The entry saves six registers, takes a 152-byte frame and moves the arguments (`h` R13, `fp`
R14, `m` RBP, `advice` R12; `g` stays in RCX) before the jump (`ArmAt`). Each arm's body is a hypothesis
(`BodyOk`): from its label to the return with the arm's postcondition `Q t`; `dispatch` joins them.
-/

namespace X86.Pilot.ApplyHint

open X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Alloc X86.AllocModel X86.Pilot.MallocKit

@[expose] public section

section
variable [Labels]

/-- The jump table's place. -/
def jtT : BitVec 64 := (Labels.label jtL).toBitVec

end

/-- The hint's tag, `u32` at RDI. -/
def tagOf (m : MachineData) : Nat := (wordN m.dmem (reg m .rdi) 4).toNat

variable [AllocModel]

/-- The caller's words in the frame `R 208 m`: the pushes and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(160, reg m .rbx), (168, reg m .r12), (176, reg m .r13), (184, reg m .r14), (192, reg m .r15), (200, reg m .rbp),
    (208, word m.dmem (rspOf m))]

/-- The precondition of the dispatch: the stack the frame and `fault` use (`Stk 224`); the tag, below 16, at RDI;
`.LJTI202_0`'s entries, the arms' labels; the frame, the tag and the table apart. -/
structure Pre [Labels] (m : MachineData) : Prop where
  stk : Stk 224 m
  hMap : Mapped m.dmem (reg m .rdi) 4
  hNw : NoWrap (reg m .rdi) 4
  tlt : tagOf m < 16
  tag : ∀ i < 4, m.dmem.get? (reg m .rdi + BitVec.ofNat 64 i) = some (Sym.byteOf (BitVec.ofNat 64 (tagOf m)) i)
  jMap : Mapped m.dmem jtT 128
  jNw : NoWrap jtT 128
  jt : ∀ t < 16, word m.dmem (jtT + BitVec.ofNat 64 (8 * t)) = (Labels.label (armLab t)).toBitVec
  fh : Apart (R 208 m) 216 (reg m .rdi) 4
  fj : Apart (R 208 m) 216 jtT 128
  hj : Apart (reg m .rdi) 4 jtT 128

section
variable [XHostV]

/-- **At arm `t`**: the machine at the arm's label, RSP 8 into the frame, the arguments moved, the other argument
registers and RBX, R15 as at the entry, the caller's words in the frame, memory outside the pushes unchanged. -/
structure ArmAt (k t : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + armAt t)
  rsp : rspOf st.data = R 208 m + BitVec.ofNat 64 8
  r13 : reg st.data .r13 = reg m .rdi
  r14 : reg st.data .r14 = UnOp.apply .trunc .W32 (reg m .rsi)
  rbp : reg st.data .rbp = reg m .rdx
  r12 : reg st.data .r12 = reg m .r8
  rdi : reg st.data .rdi = reg m .rdi
  kept : ∀ q ∈ keptE, reg st.data q = reg m q
  cf : CallFrame m (R 208 m) (ws m) st.data
  frame : SameOutside m.dmem st.data.dmem (InRange (R 208 m + BitVec.ofNat 64 160) 48)
  tag : tagOf m = t

/-- **Arm `t`'s body**: from `ArmAt`, under the dispatch's precondition and the arm's own `BP`, the machine returns
with `Q`. -/
def BodyOk (k t : Nat) (BP : MachineData → Prop) (Q : MachineData → MachineData → Prop) : Prop :=
  ∀ m, Pre m → BP m → ∀ st, ArmAt k t m st →
    Eventually (stepX) (fun st' => st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧ Q m st'.data) st

/-- The entry's environment: the frame, the tag, the table. -/
noncomputable abbrev EE (m : MachineData) : Env :=
  Env.ofMachine m [(R 208 m, 216), (reg m .rdi, 4), (jtT, 128)] (fun _ => 0) 0

theorem ee_wf {m : MachineData} (hpre : Pre m) : (EE m).WF := by
  have hs := hpre.stk
  obtain ⟨hW, -⟩ := hs.nat
  have h0 := hs.sp
  have w0 := hs.wNw
  unfold NoWrap at w0
  have hR : (R 208 m).toNat = (rspOf m).toNat - 208 := toNat_below (by omega)
  have hF := part_ok hs.wMap hs.wNw (Kept.refl _) (b := R 208 m) (n := 216) (by omega) (by omega)
  refine Env.wf_of ⟨hF, ⟨hpre.hMap, hpre.hNw⟩, ⟨hpre.jMap, hpre.jNw⟩, trivial⟩ ?_
  refine .cons (fun x hx => ?_) (.cons (fun x hx => ?_) (.cons (fun _ hx => absurd hx List.not_mem_nil) .nil))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hpre.fh
    · exact hpre.fj
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact hpre.hj

theorem ee_match {m : MachineData} (hpre : Pre m) : Match (EE m) (SE (tagOf m)) m := by
  have h0 : Match (EE m) (init [216, 4, 128] [(.rsp, .ptr 0 208), (.rdi, .ptr 1 0)] [(jtL, 2)]) m :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 208).trans (r_add 208 m)).symm,
      ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ ⟨rfl, trivial⟩ trivial trivial
  unfold SE
  refine (h0.withKnownBytes fun i hi => ?_).withKnownBytes fun i hi => ?_
  · rw [Env.base_eq (b := reg m .rdi) (n := 4) rfl, Nat.zero_add]
    exact hpre.tag i hi
  · have ht := hpre.tlt
    have hj8 : Mapped m.dmem (jtT + BitVec.ofNat 64 (8 * tagOf m)) 8 := hpre.jMap.shift (by omega)
    show m.dmem.get? _ = _
    rw [Env.base_eq (b := jtT) (n := 128) rfl, add_ofNat_add, get?_of_word hj8 hi, hpre.jt _ ht]
    rfl

/-- **The entry**: from the call, the machine reaches arm `tagOf m`. -/
theorem entry {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (stepX) (ArmAt k (tagOf m) m) ⟨m, Host.addrOf k⟩ := by
  have hwf := ee_wf hpre
  have hm := ee_match hpre
  have hs := hpre.stk
  have h0 := hs.sp
  have w0 := hs.wNw
  unfold NoWrap at w0
  obtain ⟨hW, -⟩ := hs.nat
  have hR : (R 208 m).toNat = (rspOf m).toNat - 208 := toNat_below (by omega)
  have hF := part_ok hs.wMap hs.wNw (Kept.refl _) (b := R 208 m) (n := 216) (by omega) (by omega)
  obtain ⟨lf, hfe, hE⟩ := fE_some hpre.tlt
  simp only [fELeaf, Bool.and_eq_true, beq_iff_eq] at hE
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hstop, hreg⟩, hsp⟩, h13⟩, hdi⟩, h14⟩, hbp⟩, h12⟩, hkp⟩, hpu⟩, hra⟩, hww⟩ := hE
  refine walk_cases hp hfe hwf (fun lf' hl => ?_) rfl hm fun lf' hl st ⟨hm', _, hpc⟩ => ?_
  · simp only [List.mem_singleton] at hl
    subst hl
    rw [hstop]
    trivial
  simp only [List.mem_singleton] at hl
  subst hl
  rw [hstop] at hpc
  have hW' : ∀ o, o + 8 ≤ 216 → word st.data.dmem (R 208 m + BitVec.ofNat 64 o) =
      (loadSym lf'.S.mem 0 o 8).eval (EE m) := fun o ho =>
    hm'.word hwf (r := 0) (sz := 216) (by rw [hreg]; rfl) rfl ho
  simp only [pushes, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hpu
  obtain ⟨p160, p168, p176, p184, p192, p200⟩ := hpu
  refine .done _ ⟨hpc, (hm'.regs .rsp _ hsp).trans (eval_ptr rfl 8),
    (hm'.regs .r13 _ h13).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)), (hm'.regs .r14 _ h14).trans rfl,
    (hm'.regs .rbp _ hbp).trans rfl, (hm'.regs .r12 _ h12).trans rfl,
    (hm'.regs .rdi _ hdi).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)),
    fun q hq => (hm'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))).trans rfl,
    ⟨fun p hp => ?_, hm'.df, hm'.kept hwf⟩,
    hm'.sameOutside_range hwf hww (r := 0) (sz := 216) (lo := 160) (hi := 208) rfl (hF.2.mono (by omega)) rfl, rfl⟩
  simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hW' 160 (by decide), p160]; rfl
  · rw [hW' 168 (by decide), p168]; rfl
  · rw [hW' 176 (by decide), p176]; rfl
  · rw [hW' 184 (by decide), p184]; rfl
  · rw [hW' 192 (by decide), p192]; rfl
  · rw [hW' 200 (by decide), p200]; rfl
  · rw [hW' 208 (by decide), hra]
    show (EE m).load 0 208 8 = _
    rw [load_eq (r := 0) rfl hF.1 (by decide), r_add]

/-- **The dispatch**: placed anywhere, `apply_hint` returns with arm `t`'s postcondition `Q t` at the hint's tag `t`,
given every arm's body (`BodyOk`) under its own precondition `BP t`, required only at the hint's tag. -/
theorem dispatch {k : Nat} (hp : Placed code k) {BP : Nat → MachineData → Prop}
    {Q : Nat → MachineData → MachineData → Prop} (hb : ∀ t < 16, BodyOk k t (BP t) (Q t)) :
    Spec (Host.addrOf k) (fun m => Pre m ∧ BP (tagOf m) m) (fun m m' => Q (tagOf m) m m') := fun m ⟨hpre, hbp⟩ =>
  Eventually.bind (entry hp hpre) fun st h => hb _ hpre.tlt m hpre hbp st h

end

end

end X86.Pilot.ApplyHint
