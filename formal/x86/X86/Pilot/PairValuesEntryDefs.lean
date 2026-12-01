module

public import X86.Pilot.PairValuesKit

/-!
# `keccak_gkr::table::pair_values` (`Table_pair_values`): the entry's cuts

The entry runs by five walks: the pushes (to 10, `At10`), the tag and `Table`'s checks (to `Witness`'s start at 36,
`At36`), `Witness`'s block arithmetic (to a written block's call at 53, `At53`, or a padding block at 245, `At245`).
The branch conditions as numbers (`gt_of`, `le_of`, `ult_eval`, `tag_eval`), read-only objects in a walk's
environment (`RO.f0`, `RO.part`).
-/

namespace X86.Pilot.PairValuesEntryDefs

open X86.Sym X86.Pilot.PairValuesModel X86.Pilot.PairValuesDefs X86.Pilot.PairValuesExit X86.Pilot.PairValuesKit

@[expose] public section

/-! ## Branch conditions -/

section
variable [Labels]

theorem gt_of {E : Env} {a b : Sym}
    (h : (SBool.and (.not (.cmp .ult .W64 a b)) (.not (.cmp .eq .W64 a b))).eval E = true) :
    (b.eval E).toNat < (a.eval E).toNat := by
  have h' : (!(CmpOp.apply .ult .W64 (a.eval E) (b.eval E)) && !(CmpOp.apply .eq .W64 (a.eval E) (b.eval E))) =
    true := h
  simp only [CmpOp.apply, low_W64, BitVec.ult, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    beq_eq_false_iff_ne] at h'
  obtain ⟨h1, h2⟩ := h'
  have h3 : (a.eval E).toNat ≠ (b.eval E).toNat := fun h => h2 (BitVec.eq_of_toNat_eq h)
  omega

theorem le_of {E : Env} {a b : Sym}
    (h : (SBool.and (.not (.cmp .ult .W64 a b)) (.not (.cmp .eq .W64 a b))).eval E = false) :
    (a.eval E).toNat ≤ (b.eval E).toNat := by
  have h' : (!(CmpOp.apply .ult .W64 (a.eval E) (b.eval E)) && !(CmpOp.apply .eq .W64 (a.eval E) (b.eval E))) =
    false := h
  simp only [CmpOp.apply, low_W64, BitVec.ult, Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq,
    beq_iff_eq] at h'
  rcases h' with h1 | h1
  · omega
  · rw [h1]
    omega

theorem ult_eval (E : Env) (a b : Sym) :
    (SBool.cmp .ult .W64 a b).eval E = decide ((a.eval E).toNat < (b.eval E).toNat) := by
  show CmpOp.apply .ult .W64 (a.eval E) (b.eval E) = _
  simp only [CmpOp.apply, low_W64, BitVec.ult]

theorem nult_eval (E : Env) (a b : Sym) :
    (SBool.not (.cmp .ult .W64 a b)).eval E = decide ((b.eval E).toNat ≤ (a.eval E).toNat) := by
  show (!CmpOp.apply .ult .W64 (a.eval E) (b.eval E)) = _
  simp only [CmpOp.apply, low_W64, BitVec.ult]
  by_cases h : (a.eval E).toNat < (b.eval E).toNat
  · simp [h, show ¬(b.eval E).toNat ≤ (a.eval E).toNat by omega]
  · simp [h, show (b.eval E).toNat ≤ (a.eval E).toNat by omega]

theorem neq_eval (E : Env) (a b : Sym) :
    (SBool.not (.cmp .eq .W64 a b)).eval E = !decide (a.eval E = b.eval E) := by
  show (!CmpOp.apply .eq .W64 (a.eval E) (b.eval E)) = _
  simp only [CmpOp.apply, low_W64]
  rfl

end

/-! ## Read-only objects in a walk's environment -/

section
variable [XHostV]

theorem _root_.X86.Pilot.PairValuesModel.RO.f0 {m : MachineData} (hpre : Pre m) {P : BitVec 64} {n n' : Nat}
    (h : RO m P n) (hn : n' ≤ n) :
    Apart (F0 m) 5664 P n' := by
  obtain ⟨g1, -, -, g4, -⟩ := geo hpre
  have := hpre.sp
  have hk := h.k
  unfold Apart at hk ⊢
  omega

omit [XHostV] in
theorem _root_.X86.Pilot.PairValuesModel.RO.part {m : MachineData} {P : BitVec 64} {n : Nat} (h : RO m P n)
    {d : DataMem} (hk : Kept m.dmem d)
    {o n' : Nat} (hn : o + n' ≤ n) (hn' : 0 < n') :
    Mapped d (P + BitVec.ofNat 64 o) n' ∧ NoWrap (P + BitVec.ofNat 64 o) n' :=
  ⟨(h.map.shift hn).of_kept hk, h.nw.shift hn hn'⟩

omit [XHostV] in
theorem _root_.X86.Pilot.PairValuesModel.RO.part0 {m : MachineData} {P : BitVec 64} {n : Nat} (h : RO m P n)
    {d : DataMem} (hk : Kept m.dmem d)
    {n' : Nat} (hn : n' ≤ n) (hn' : 0 < n') : Mapped d P n' ∧ NoWrap P n' := by
  have := h.part hk (o := 0) (n' := n') (by omega) hn'
  rwa [BitVec.add_zero] at this

/-- A read-only object's narrow load through the steps. -/
theorem _root_.X86.Pilot.PairValuesModel.RO.wordN {m : MachineData} (hpre : Pre m) {P : BitVec 64} {n : Nat}
    (h : RO m P n) {d : DataMem}
    (hfr : SameOutside m.dmem d (Wr m)) {a w : Nat} (ha : a + w ≤ n) :
    X86.wordN d (P + BitVec.ofNat 64 a) w = X86.wordN m.dmem (P + BitVec.ofNat 64 a) w :=
  hfr.wordN fun q hq hw => by
    have on := hpre.oNw
    have kn := hpre.kNw
    have rn := hpre.rNw
    have hnw := h.nw
    have ho := h.o
    have hk := h.k
    have hr := h.r
    unfold NoWrap at hnw on kn rn
    unfold Apart at ho hk hr
    have hP : (P + BitVec.ofNat 64 a + BitVec.ofNat 64 q).toNat = P.toNat + (a + q) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rcases hw with hw | hw | hw <;> unfold InRange at hw <;> rw [BitVec.toNat_sub, hP] at hw
    · omega
    · by_cases hz : 16 * rowsN m = 0
      · omega
      · omega
    · omega

/-- The tag test. -/
theorem tag_eval {m d : MachineData} (hpre : Pre m) {R : List (BitVec 64 × Nat)} (hR : R[1]? = some (srcP m, 48))
    (hk : Kept m.dmem d.dmem) (hfr : SameOutside m.dmem d.dmem (Wr m)) :
    (SBool.not (.cmp .eq .W32 (.load 1 0 4) (.lit 1))).eval (Env.ofMachine d R (fun _ => 0) 0) =
      !decide (IsTab m) := by
  have hmap := (hpre.src.part0 hk (n' := 48) (by decide) (by decide)).1
  have hw := hpre.src.wordN hpre hfr (a := 0) (w := 4) (by decide)
  rw [BitVec.add_zero] at hw
  show (!(low .W32 ((Env.ofMachine d R (fun _ => 0) 0).load 1 0 4) == low .W32 (BitVec.ofNat 64 1))) = _
  rw [load_eqN hR hmap (by decide), BitVec.add_zero, hw]
  rfl

/-! ## The cuts -/

/-- **After the pushes** (10): RSP 1600 into the frame, the pushes written, the arguments in place. -/
structure At10 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 10)
  rsp : rspOf st.data = F0 m + BitVec.ofNat 64 1600
  fix : Fix m st
  frame : SameOutside m.dmem st.data.dmem (InRange (SA m) 48)
  regs : ∀ r ∈ [Reg64.rdi, .rsi, .rdx, .rcx, .r8, .r9], st.data.regs.get64 r = m.regs.get64 r

/-- **`Source::Witness`** (36): R10 `Source`, R14 the result. -/
structure At36 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 36)
  base : Base m st
  tab : ¬IsTab m
  regs : ∀ r ∈ [Reg64.rsi, .rcx, .r9], st.data.regs.get64 r = m.regs.get64 r
  r10 : st.data.regs.get64 .r10 = srcP m
  r14 : st.data.regs.get64 .r14 = outP m

/-- **A written block** (53): RAX `g`, RDX the segment, RDI and R8 the layer and its words. -/
structure At53 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 53)
  base : Base m st
  ww : IsWW m
  rsi : st.data.regs.get64 .rsi = smP m
  r10 : st.data.regs.get64 .r10 = srcP m
  r14 : st.data.regs.get64 .r14 = outP m
  r8 : st.data.regs.get64 .r8 = layP m
  rdi : st.data.regs.get64 .rdi = l0 m
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 (gI m)
  rdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 (seg m)

/-- **A padding block** (245): RDX the segment. -/
structure At245 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 245)
  base : Base m st
  tab : ¬IsTab m
  lt : seg m < segs m
  ge : wrt m ≤ gI m
  r9 : st.data.regs.get64 .r9 = m.regs.get64 .r9
  r10 : st.data.regs.get64 .r10 = srcP m
  r14 : st.data.regs.get64 .r14 = outP m
  rdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 (seg m)

theorem rsp10 {m : MachineData} (hpre : Pre m) :
    ((SA m + BitVec.ofNat 64 0) &&& BitVec.ofNat 64 18446744073709551584) - BitVec.ofNat 64 4064 =
      F0 m + BitVec.ofNat 64 1600 := by
  obtain ⟨g1, -, g3, -, g5⟩ := geo hpre
  have := hpre.sp
  have ha := and_m32 (SA m + BitVec.ofNat 64 0)
  rw [BitVec.add_zero, g3] at ha
  rw [BitVec.add_zero]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, ha, BitVec.toNat_ofNat, toNat_add_ofNat _ _ (by omega)]
  omega

/-- The 48 bytes the pushes write are the contract's. -/
theorem sa_wr {m : MachineData} (hpre : Pre m) {p : BitVec 64} (h : InRange (SA m) 48 p) : Wr m p := by
  obtain ⟨-, -, g3, g4, g5⟩ := geo hpre
  have := hpre.sp
  refine .inr (.inr ?_)
  rw [inRange_iff (by omega)] at h
  rw [inRange_iff (by omega)]
  omega

end

end

end X86.Pilot.PairValuesEntryDefs
