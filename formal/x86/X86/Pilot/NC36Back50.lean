module

public import X86.Pilot.NC36Store

/-!
# The claim blocks task: the backward scan's test

`w50` tests the count `n` (RAX holds `-16 n`): at 0 every entry is zero, so `end = 0` (`lastE_zero`), slot `i` is
stored and the walk goes to the next claim's head or returns; otherwise it reaches the element read at 53. The store
and the exit are shared with `w53` (`toNext`, `toRet`).
-/

namespace X86.Pilot.NC36Model

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.New_call_260288c3 X86.Pilot.NC36Walks
open X86.Pilot.EqTableSerial (El eqT TblAt ofNatTo)

@[expose] public section

theorem negZ {n : Nat} (h : 16 * n < 2 ^ 64) : CmpOp.apply .eq .W64 (BinOp.apply .and .W64
    (-BitVec.ofNat 64 (16 * n)) (-BitVec.ofNat 64 (16 * n))) (BitVec.ofNat 64 0) = decide (n = 0) := by
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro he
    have e := congrArg BitVec.toNat he
    simp only [BitVec.toNat_neg, BitVec.toNat_ofNat] at e
    omega
  · intro hn
    subst hn
    rfl

section
variable [XHostV] [AllocModel]

/-- The store walks' output slot: data memory, not wrapping, apart from the frame. -/
theorem outS_ok {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) {i : Nat} (h1 : sOf m ≤ i)
    (h2 : i < eOf m) : Mapped d (outE m i) 40 ∧ NoWrap (outE m i) 40 ∧ Apart (R 80 m) 88 (outE m i) 40 := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  have hie : 40 * (i - sOf m) + 40 ≤ 40 * (eOf m - sOf m) := by
    have := Nat.mul_le_mul_left 40 (show i - sOf m + 1 ≤ eOf m - sOf m by omega)
    omega
  have eOi := outE_nat hpre h1 h2
  have hon := hpre.oNw
  have aOW := hpre.oW
  unfold NoWrap at hon
  unfold Apart at aOW
  rw [g1] at aOW
  refine ⟨?_, ?_, ?_⟩
  · rw [outE_s h1]
    exact (hpre.oMap.shift hie).of_kept hk
  · rw [outE_s h1]
    exact NoWrap.shift hpre.oNw hie (by decide)
  · unfold Apart
    rw [eOi, g2]
    omega_only [aOW, g0, hie]

omit [AllocModel] in
/-- The output slot's alias `r12 + 8 (r14 + 4 r14)`. -/
theorem outS_alias {m : MachineData} {i : Nat} {E : Env} (h12 : E.regs .r12 = outP m)
    (h14 : E.regs .r14 = BitVec.ofNat 64 i) :
    (Sym.bin .add .W64 (.reg .r12) (.bin .mul .W64 (.bin .add .W64 (.reg .r14) (.bin .mul .W64 (.reg .r14) (.lit 4)))
      (.lit 8))).eval E = outE m i := by
  show BinOp.apply .add .W64 (E.regs .r12) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (E.regs .r14)
    (BinOp.apply .mul .W64 (E.regs .r14) (BitVec.ofNat 64 4))) (BitVec.ofNat 64 8)) = _
  rw [h12, h14, mulN, addN, mulN]
  simp only [BinOp.apply, low_W64, ext_W64]
  unfold outE
  congr 2
  omega

/-- **On to the next claim** after the store. -/
theorem toNext {k : Nat} {m : MachineData} {i : Nat} {p : BitVec 64} {c : Nat} {d : MachineData}
    (st1 : MachineState) (hC : Cur m i p c d) (hbs : Bs m (i + 1) st1.data) (hpc : st1.pc = Host.addrOf (k + 18))
    (hne : i + 1 ≠ eOf m) (hsp : rspOf st1.data = rspOf d)
    (hcs : ∀ r, calleeSaved r = true → r ≠ .r14 → reg st1.data r = reg d r)
    (h14 : reg st1.data .r14 = BitVec.ofNat 64 (i + 1)) : H18 k m (i + 1) st1 :=
  ⟨hpc, by have := hC.si; omega, by have := hC.ie; omega, ⟨hsp.trans hC.rg.rsp,
    (hcs .rbx rfl (by decide)).trans hC.rg.rbx, (hcs .rbp rfl (by decide)).trans hC.rg.rbp,
    (hcs .r12 rfl (by decide)).trans hC.rg.r12, (hcs .r13 rfl (by decide)).trans hC.rg.r13, h14,
    (hcs .r15 rfl (by decide)).trans hC.rg.r15⟩, hbs⟩

omit [XHostV] in
/-- **The return** after the last store. -/
theorem toRet {m : MachineData} {i : Nat} (st1 : MachineState) (hbs : Bs m (i + 1) st1.data)
    (he : i + 1 = eOf m) (hpc : st1.pc = retOf m) (hsp : rspOf st1.data = rspOf m + 8#64)
    (hcs : ∀ r, calleeSaved r = true → st1.data.regs.get64 r = m.regs.get64 r) : Ret m st1 := by
  rw [he] at hbs
  exact ⟨hpc, hsp, hbs.done, hbs.fr, hbs.lv, hcs, hbs.cf.kept, hbs.cf.df⟩

omit [XHostV] [AllocModel] in
/-- The callee-saved registers a store-and-return walk pops, from the frame's words. -/
theorem popped {m d : MachineData} {E : Env} (hcf : CallFrame m (R 80 m) (ws m) d)
    (hl : ∀ o, o + 8 ≤ 88 → E.load 0 o 8 = word d.dmem (R 80 m + BitVec.ofNat 64 o)) {d1 : MachineData}
    (hbx : d1.regs.get64 .rbx = E.load 0 32 8) (hbp : d1.regs.get64 .rbp = E.load 0 72 8)
    (h12 : d1.regs.get64 .r12 = E.load 0 40 8) (h13 : d1.regs.get64 .r13 = E.load 0 48 8)
    (h14 : d1.regs.get64 .r14 = E.load 0 56 8) (h15 : d1.regs.get64 .r15 = E.load 0 64 8) :
    ∀ r, calleeSaved r = true → d1.regs.get64 r = m.regs.get64 r := by
  intro r hr
  have := calleeSaved_mem hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hbx.trans ((hl 32 (by decide)).trans (hcf.word_at (by simp [ws])))
  · exact hbp.trans ((hl 72 (by decide)).trans (hcf.word_at (by simp [ws])))
  · exact h12.trans ((hl 40 (by decide)).trans (hcf.word_at (by simp [ws])))
  · exact h13.trans ((hl 48 (by decide)).trans (hcf.word_at (by simp [ws])))
  · exact h14.trans ((hl 56 (by decide)).trans (hcf.word_at (by simp [ws])))
  · exact h15.trans ((hl 64 (by decide)).trans (hcf.word_at (by simp [ws])))

end

end

end X86.Pilot.NC36Model
