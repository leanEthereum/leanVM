module

public import X86.Pilot.WhirCommitPDTJRun

/-!
# `self.twiddle` over the rows of `commit_words`

`twv_eq`: with `self`'s rows (`RowsAt`) and dimension `dim`, `self.twiddle(L, x)` (`TransformCache.twv`, the row's
words read from memory) is `twP dim L x`. `row_eq`: the row `twiddle` reads, at word `rowAt dim (dim - L - 1)` of the
rows.
-/

namespace X86.Pilot.WhirCommit

open X86

@[expose] public section

/-- `startAt`'s arithmetic for a dimension below 64. -/
theorem start_tab : ∀ dim < 64, ∀ L < dim,
    BitVec.ofNat 64 dim * (BitVec.ofNat 64 dim - BitVec.ofNat 64 L + 18446744073709551615#64) -
      ((BitVec.ofNat 64 dim - BitVec.ofNat 64 L) *
        (BitVec.ofNat 64 dim - BitVec.ofNat 64 L + 18446744073709551615#64)).ushiftRight 1 =
      BitVec.ofNat 64 (rowAt dim (dim - L - 1)) := by
  decide +kernel

theorem rowAt_lt64 : ∀ dim < 64, ∀ i ≤ dim, rowAt dim i < 2 ^ 11 := by decide +kernel

/-- **The row `twiddle(L, ·)` reads.** -/
theorem row_eq {d : DataMem} {self : BitVec 64} {dim L : Nat}
    (hd : word d (self + BitVec.ofNat 64 24) = BitVec.ofNat 64 dim) (h64 : dim < 64) (hL : L < dim) :
    TransformCache.rowAt d self L =
      word d (self + BitVec.ofNat 64 8) + BitVec.ofNat 64 (8 * rowAt dim (dim - L - 1)) := by
  unfold TransformCache.rowAt TransformCache.startAt
  rw [hd, start_tab dim h64 L hL]
  congr 1
  have := rowAt_lt64 dim h64 (dim - L - 1) (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

theorem acc_eq {d : DataMem} {Q x : BitVec 64} {L : Nat} (f : Nat → BitVec 64)
    (hw : ∀ j < L, word d (Q + BitVec.ofNat 64 (8 * j)) = f j) :
    ∀ n ≤ L, Twiddle.acc d Q x n = xsum n fun j => if x.getLsbD (j % 64) then f j else 0
  | 0, _ => rfl
  | n + 1, hn => by
    simp only [Twiddle.acc, xsum]
    rw [acc_eq f hw n (by omega), hw n (by omega)]

/-- **`self.twiddle(L, x)` is `twP dim L x`.** -/
theorem twv_eq {d : DataMem} {self : BitVec 64} {dim L : Nat}
    (hd : word d (self + BitVec.ofNat 64 24) = BitVec.ofNat 64 dim) (h64 : dim < 64) (hL : L < dim)
    (hr : RowsAt dim d (word d (self + BitVec.ofNat 64 8)) (dim - L - 1)) (x : BitVec 64) :
    TransformCache.twv d self L x = twP dim L x := by
  unfold TransformCache.twv twP
  rw [row_eq hd h64 hL]
  refine acc_eq _ (fun j hj => ?_) L (Nat.le_refl _)
  have := hr (dim - L + j) (by omega) (by omega)
  rw [show dim - L + j - (dim - L - 1) - 1 = j by omega] at this
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add]
  exact this

end

end X86.Pilot.WhirCommit
