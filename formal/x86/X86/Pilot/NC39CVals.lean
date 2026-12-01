module

public import X86.Pilot.NC39Defs

/-!
# `eq_sums`' fold block task: the slots' values from row to row

`hs` and `isv` one row and one fold index further (`hs_succ`, `isv_succ`); a row past its last column, to the next
row (`vt_next`) or the fold index's end (`vt_end`); slot `t` updated (`vt_succ`).
-/

namespace X86.Pilot.NC39CVals

open X86.Sym X86.Model X86.Pilot.NC39Model

@[expose] public section

variable [XHostV]

theorem term_hi {m : MachineData} {h t : Nat} (ht : nz m ≤ t) : term m h t = 0 := by
  unfold term
  simp only [show ¬(t < nz m ∧ z0 m h < clt m t) by omega, ↓reduceIte]

theorem ite_term (m : MachineData) (h t : Nat) : (if t < nz m then term m h t else 0) = term m h t := by
  by_cases ht : t < nz m
  · simp only [ht, ↓reduceIte]
  · simp only [ht, ↓reduceIte, term_hi (show nz m ≤ t by omega)]

theorem hs_succ {m : MachineData} {i h t : Nat} (hge : h0 m i ≤ h) :
    hs m i (h + 1) t = hs m i h t ^^^ term m h t := by
  unfold hs
  rw [show h + 1 - h0 m i = (h - h0 m i) + 1 by omega, xv, show h0 m i + (h - h0 m i) = h by omega]

theorem isv_succ {m : MachineData} {b i t : Nat} (hi : loB m b ≤ i) :
    isv m b (i + 1) t = isv m b i t ^^^ hs m i (h1 m i) t := by
  unfold isv
  rw [show i + 1 - loB m b = (i - loB m b) + 1 by omega, xv, show loB m b + (i - loB m b) = i by omega]

theorem hs_h0 (m : MachineData) (i t : Nat) : hs m i (h0 m i) t = 0 := by
  unfold hs; rw [Nat.sub_self]; rfl

/-- Past row `h`'s last column: the next row's head. -/
theorem vt_next {m : MachineData} {b i h : Nat} {p : BitVec 64} {d : DataMem} (hT : VT m b i h (nz m) p d)
    (hge : h0 m i ≤ h) : VT m b i (h + 1) 0 p d := fun t ht => by
  rw [hT t ht, ite_term, hs_succ hge, BitVec.xor_assoc]
  simp only [Nat.not_lt_zero, ↓reduceIte]
  exact BitVec.xor_zero.symm

/-- Past the last row's last column: the fold index's end. -/
theorem vt_end {m : MachineData} {b i h : Nat} {p : BitVec 64} {d : DataMem} (hT : VT m b i h (nz m) p d)
    (hge : h0 m i ≤ h) (he : h + 1 = h1 m i) (hi : loB m b ≤ i) : VI m b (i + 1) p d := fun t ht => by
  rw [hT t ht, ite_term, isv_succ hi, ← he, hs_succ hge, BitVec.xor_assoc]

end

end X86.Pilot.NC39CVals
