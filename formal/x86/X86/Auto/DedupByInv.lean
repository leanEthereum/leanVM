module

public import X86.Auto.DedupByDefs

/-!
# `dedup_by_key`: the loops' invariant

`Core m d R Wr`: `R` indices read, `Wr` kept: items `[0, Wr)` are the kept list `K`, items `[R, len)` the original
ones, only the frame's pushes and the block written, and the dedup the model's: `K ++ dedupFrom eq (last K)
(L.drop R) = out m` (`CovModel.dedupFrom` steps one index at a time). The last kept index is an original one below `R`.
-/

namespace X86.Auto.DedupBy

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.PushKit

@[expose] public section

section
variable [XHost] [AllocModel]

/-- Item `j` of the vector at `d`. -/
def cur (m d : MachineData) (j : Nat) : BitVec 64 := word d.dmem (vp m + BitVec.ofNat 64 (8 * j))
/-- The kept list at `d`. -/
def Kp (m d : MachineData) (w : Nat) : List Nat := (List.range w).map fun j => (cur m d j).toNat

/-- Only the pushes' slots and the block written. -/
def Wr (m : MachineData) (d : DataMem) : Prop :=
  SameOutside m.dmem d fun a => InRange (W m) 24 a ∨ InRange (vp m) (8 * vlen m) a

structure Core (m d : MachineData) (R w : Nat) : Prop where
  wr : Wr m d.dmem
  w1 : 1 ≤ w
  wR : w ≤ R
  Rl : R ≤ vlen m
  dd : Kp m d w ++ CovModel.dedupFrom (eqK m) (cur m d (w - 1)).toNat ((L m).drop R) = out m
  tl : ∀ j, R ≤ j → j < vlen m → cur m d j = cur m m j
  lq : ∃ q < R, cur m d (w - 1) = cur m m q

omit [XHost] [AllocModel] in
theorem idx_eq (m : MachineData) (j : Nat) : idx m j = (cur m m j).toNat := rfl

omit [XHost] [AllocModel] in
theorem L_drop (m : MachineData) {R : Nat} (h : R < vlen m) : (L m).drop R = idx m R :: (L m).drop (R + 1) := by
  unfold L
  rw [List.drop_eq_getElem_cons (by simp; omega)]
  simp

omit [XHost] [AllocModel] in
theorem L_length (m : MachineData) : (L m).length = vlen m := by simp [L]

omit [XHost] [AllocModel] in
theorem out_cons (m : MachineData) (h : 0 < vlen m) :
    out m = idx m 0 :: CovModel.dedupFrom (eqK m) (idx m 0) ((L m).drop 1) := by
  unfold out
  rw [show L m = idx m 0 :: (L m).drop 1 by rw [← L_drop m h]; rfl]
  rfl

omit [XHost] [AllocModel] in
theorem Kp_succ (m d : MachineData) (w : Nat) : Kp m d (w + 1) = Kp m d w ++ [(cur m d w).toNat] := by
  unfold Kp
  rw [List.range_succ, List.map_append]
  rfl

omit [XHost] [AllocModel] in
theorem Kp_length (m d : MachineData) (w : Nat) : (Kp m d w).length = w := by simp [Kp]

end

end

end X86.Auto.DedupBy
