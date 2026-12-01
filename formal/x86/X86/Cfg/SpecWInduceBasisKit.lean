module

public import X86.Pilot.InduceBasisSpec
public import X86.Cfg.SpecWNC15Kit

/-!
# `induce_basis`' pool task (`New_call_25`), every step's writes confined: the window and the walks' writes

`Wt m` is what `Post` frames, `Wr m (eOf m)`: the range's chunks and the stack below the return address. The prologue
writes the saves (`covSA`), the other walks the frame (`covG`), the add-in also task `i`'s chunk (`covO`); a callee's
window is frame bytes (`gWin`) or task `i`'s chunk (`oWin`). Each walk's writes by a fresh decision (`*_w`).
-/

namespace X86.Pilot.InduceBasisTask

open X86.Sym X86.Model X86.Code.F.New_call_def13893

@[expose] public section

theorem wE_w : allWithin (run code jumps [10] 0 SE) [(0, 0, 48)] = true := by decide +kernel
theorem wP_w : allWithin (run code jumps [30, 202] 10 SP) [(0, 0, 896)] = true := by decide +kernel
theorem wH_w : allWithin (run code jumps [] 30 SH) [(0, 0, 896)] = true := by decide +kernel
theorem wA_w : allWithin (run code jumps [30, 202, 61] 58 SF) [] = true := by decide +kernel
theorem wZ_w : allWithin (run code jumps [] 144 SZ) [(0, 0, 896)] = true := by decide +kernel
theorem wX_w : allWithin (run code jumps [] 202 SX) [] = true := by decide +kernel
theorem wC0_w : allWithin (run code jumps [85, 144] 61 SC0) [(0, 0, 896)] = true := by decide +kernel
theorem wM_w : allWithin (run code jumps [] 85 SM) [(0, 0, 896)] = true := by decide +kernel
theorem wT0_w : allWithin (run code jumps [85, 144] 115 SF) [(0, 0, 896)] = true := by decide +kernel
theorem wR_w : ∀ n < 8, allWithin (wR (n + 1)) [(0, 0, 896), (1, 0, 16 * (n + 1))] = true := by decide +kernel

section
variable [XHostV]

/-- What every step may write: the range's chunks, the stack below the return address. -/
abbrev Wt (m : MachineData) : BitVec 64 → Prop := Wr m (eOf m)

/-- The frame. -/
theorem covG {m : MachineData} (hpre : Pre m) :
    ∀ q : BitVec 64, (G m).toNat + 0 ≤ q.toNat → q.toNat < (G m).toNat + 896 → Wt m q := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  exact fun q h1 h2 => .inr (inRange_of_nat (by omega) (by omega) (by omega))

/-- The saves. -/
theorem covSA {m : MachineData} (hpre : Pre m) :
    ∀ q : BitVec 64, (SA m).toNat + 0 ≤ q.toNat → q.toNat < (SA m).toNat + 48 → Wt m q := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  exact fun q h1 h2 => .inr (inRange_of_nat (by omega) (by omega) (by omega))

/-- Frame bytes `[o, o + n)`. -/
theorem gWin {m : MachineData} (hpre : Pre m) {o n : Nat} (h : o + n ≤ 896) :
    ∀ p, InRange (G m + BitVec.ofNat 64 o) n p → Wt m p := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  intro p hp
  have e : (G m + BitVec.ofNat 64 o).toNat = (G m).toNat + o := toNat_add_ofNat _ _ (by omega)
  rw [inRange_iff (by omega), e] at hp
  exact covG hpre p (by omega) (by omega)

omit [XHostV] in
/-- Task `i`'s chunk. -/
theorem oWin {m : MachineData} {i : Nat} (h1 : sOf m ≤ i) (h2 : i < eOf m) :
    ∀ p, InRange (oB m i) (16 * oL m i) p → Wt m p := fun _ h => .inl ⟨i, h1, h2, h⟩

/-- Task `i`'s chunk, by addresses. -/
theorem covO {m : MachineData} (hpre : Pre m) {i : Nat} (h1 : sOf m ≤ i) (h2 : i < eOf m) :
    ∀ a : BitVec 64, (oB m i).toNat ≤ a.toNat → a.toNat < (oB m i).toNat + 16 * oL m i → Wt m a := by
  have hc := ch_le hpre h1 h2
  have ho := oB_nat hpre h1 h2
  have b0 := hpre.bNw
  unfold NoWrap at b0
  exact fun a g1 g2 => oWin h1 h2 a (inRange_of_nat (by rw [ho]; omega) g1 g2)

end

end

end X86.Pilot.InduceBasisTask
