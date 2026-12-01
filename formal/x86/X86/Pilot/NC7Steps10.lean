module

public import X86.Pilot.NC7Steps9

/-!
# `New_call_7`: the committed inputs' row turn

137 (`K137`): instance `512 g + 64 w + i` past `count` stores a zero row; else its word `l n + 512 g + 64 w + i`
(below the words' length, else the trap) through 142; then the next turn or 145 (`K145`).
-/

namespace X86.Pilot.NC7Steps10

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_d2ffa4e2 X86.Pilot.NC7Walks X86.Pilot.NC7Model
  X86.Pilot.NC7Inv1 X86.Pilot.NC7Steps1 X86.Pilot.NC7Steps2 X86.Pilot.NC7Steps3 X86.Pilot.NC7Steps4
  X86.Pilot.NC7Steps5 X86.Pilot.NC7Steps7 X86.Pilot.NC7Steps8 X86.Pilot.NC7Steps9 X86.Pilot.NC7Facts1

@[expose] public section

variable [XHostV] [AllocModel]

omit [XHostV] [AllocModel] in
/-- A committed instance past `count` is zero. -/
theorem inp_zero {m : MachineData} (hc : inW m 0 ≠ 0) {i l : Nat} (hi : ¬i < (inW m 3).toNat) : inpOf m i l = 0 := by
  unfold inpOf committed
  simp only [ne_eq, hc, not_false_eq_true, ↓reduceIte, hi]

/-- A committed instance below `count`: its word, as the entry had it. -/
theorem inp_com {m : MachineData} (hpre : Pre m) (hc : inW m 0 ≠ 0) {g : Nat} (hg : g ≤ eOf m) {d : DataMem}
    (hf : SameOutside m.dmem d (XT m g)) {i l : Nat} (hi : i < (inW m 3).toNat)
    (hix : l * (inW m 2).toNat + i < (inW m 1).toNat) :
    word d (inW m 0 + BitVec.ofNat 64 (8 * (l * (inW m 2).toNat + i))) = inpOf m i l := by
  have hdp : dataP m = inW m 0 := by
    unfold dataP
    split
    · rfl
    · next h => exact absurd hc h
  have hdn : dataN m = 8 * (inW m 1).toNat := by
    unfold dataN
    split
    · rfl
    · next h => exact absurd hc h
  have hX := notXT hpre (hpre.xMap) hpre.xNw hpre.fX hpre.oX hpre.rX hg
  rw [hdp, hdn] at hX
  unfold inpOf committed
  simp only [ne_eq, hc, not_false_eq_true, ↓reduceIte, hi]
  refine hf.word fun j hj h => hX (8 * (l * (inW m 2).toNat + i) + j) (by omega) ?_
  rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at h

omit [XHostV] [AllocModel] in
theorem rdx_t [Labels] {E : Env} {i : Nat}
    (h : (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 8) (.reg .rdx)) (.lit 512)).eval E = true)
    (hr : E.regs .rdx = BitVec.ofNat 64 (8 * i)) (hi : i < 64) : i + 1 = 64 := by
  have h1 := congrArg BitVec.toNat (NC7Conds.eq_t h)
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hr, BitVec.toNat_add, BitVec.toNat_ofNat] at h1
  omega

omit [XHostV] [AllocModel] in
theorem rdx_f [Labels] {E : Env} {i : Nat}
    (h : (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 8) (.reg .rdx)) (.lit 512)).eval E = false)
    (hr : E.regs .rdx = BitVec.ofNat 64 (8 * i)) (hi : i < 64) : i + 1 < 64 := by
  have h1 := NC7Conds.toNat_ne (NC7Conds.eq_f h)
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hr, BitVec.toNat_add, BitVec.toNat_ofNat] at h1
  omega

end

end X86.Pilot.NC7Steps10
