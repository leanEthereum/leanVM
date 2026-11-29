module

public import X86.Pilot.Twiddle
public import X86.Pilot.NttButterfly

/-!
# `AdditiveNttF64::transform_in_cache`, the model

`transform_in_cache(block, num_ntts, layer, index)` (`crates/stable_prover/pcs/src/ntt.rs`): while the block is
longer than `num_ntts`, `butterfly` its halves under `twiddle(layer, index)`, then the same on each half at
`layer + 1`, indices `2 index` and `2 index + 1`. On a block of `num_ntts * 2^r` words (`tic`, by `r`), the words a
function of their index.
-/

namespace X86.Pilot.TransformCache

open X86.Pilot.NttButterfly (fwdU fwdV)

@[expose] public section

/-- `transform_in_cache` on the `nn * 2^r` words `f`, at `layer` and `index`, twiddles `tw layer index`. -/
def tic (tw : Nat → BitVec 64 → BitVec 64) (nn : Nat) : Nat → Nat → BitVec 64 → (Nat → BitVec 64) → Nat → BitVec 64
  | 0, _, _, f => f
  | r + 1, L, x, f => fun i =>
    if i < nn * 2 ^ r then tic tw nn r (L + 1) (x + x) (fun j => fwdU (f j) (f (j + nn * 2 ^ r)) (tw L x)) i
    else tic tw nn r (L + 1) (x + x + 1) (fun j => fwdV (f j) (f (j + nn * 2 ^ r)) (tw L x)) (i - nn * 2 ^ r)

theorem pow_succ_mul (nn r : Nat) : nn * 2 ^ (r + 1) = nn * 2 ^ r + nn * 2 ^ r := by
  rw [Nat.pow_succ, ← Nat.mul_assoc]; omega

/-- The words past the block are not read. -/
theorem tic_congr (tw : Nat → BitVec 64 → BitVec 64) (nn : Nat) :
    ∀ (r L : Nat) (x : BitVec 64) (f g : Nat → BitVec 64), (∀ i < nn * 2 ^ r, f i = g i) →
      ∀ i < nn * 2 ^ r, tic tw nn r L x f i = tic tw nn r L x g i
  | 0, _, _, _, _, h, i, hi => h i hi
  | r + 1, L, x, f, g, h, i, hi => by
    have e := pow_succ_mul nn r
    simp only [tic]
    split
    · refine tic_congr tw nn r _ _ _ _ (fun j hj => ?_) i (by omega)
      rw [h j (by omega), h (j + nn * 2 ^ r) (by omega)]
    · refine tic_congr tw nn r _ _ _ _ (fun j hj => ?_) (i - nn * 2 ^ r) (by omega)
      rw [h j (by omega), h (j + nn * 2 ^ r) (by omega)]

/-- Only the twiddles of layers `L..L + r` are read. -/
theorem tic_tw (tw tw' : Nat → BitVec 64 → BitVec 64) (nn : Nat) :
    ∀ (r L : Nat), (∀ j < r, ∀ x, tw (L + j) x = tw' (L + j) x) → ∀ (x : BitVec 64) (f : Nat → BitVec 64) (i : Nat),
      tic tw nn r L x f i = tic tw' nn r L x f i
  | 0, _, _, _, _, _ => rfl
  | r + 1, L, h, x, f, i => by
    have h' : ∀ j < r, ∀ x, tw (L + 1 + j) x = tw' (L + 1 + j) x := fun j hj x => by
      rw [Nat.add_assoc, Nat.add_comm 1 j]; exact h (j + 1) (by omega) x
    simp only [tic, show tw L x = tw' L x from h 0 (by omega) x]
    split
    · exact tic_tw tw tw' nn r (L + 1) h' _ _ _
    · exact tic_tw tw tw' nn r (L + 1) h' _ _ _

/-- Row `dim - L - 1`'s offset in `self`'s twiddles, as `twiddle` computes it. -/
def startAt (d : DataMem) (self : BitVec 64) (L : Nat) : BitVec 64 :=
  word d (self + BitVec.ofNat 64 24) * (word d (self + BitVec.ofNat 64 24) - BitVec.ofNat 64 L +
    18446744073709551615#64) - ((word d (self + BitVec.ofNat 64 24) - BitVec.ofNat 64 L) *
    (word d (self + BitVec.ofNat 64 24) - BitVec.ofNat 64 L + 18446744073709551615#64)).ushiftRight 1

/-- That row's address. -/
def rowAt (d : DataMem) (self : BitVec 64) (L : Nat) : BitVec 64 :=
  word d (self + BitVec.ofNat 64 8) + startAt d self L <<< 3

/-- `self.twiddle(L, x)`. -/
def twv (d : DataMem) (self : BitVec 64) (L : Nat) (x : BitVec 64) : BitVec 64 :=
  Twiddle.acc d (rowAt d self L) x L

theorem acc_congr {d d' : DataMem} {P : BitVec 64} (b : BitVec 64) :
    ∀ L, (∀ j < L, word d' (P + BitVec.ofNat 64 (8 * j)) = word d (P + BitVec.ofNat 64 (8 * j))) →
      Twiddle.acc d' P b L = Twiddle.acc d P b L
  | 0, _ => rfl
  | L + 1, h => by
    simp only [Twiddle.acc]
    rw [acc_congr b L fun j hj => h j (by omega), h L (by omega)]

theorem word_off {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X) {a : BitVec 64} {o n : Nat}
    (ho : o + 8 ≤ n) (ha : ∀ i < n, ¬X (a + BitVec.ofNat 64 i)) :
    word d' (a + BitVec.ofNat 64 o) = word d (a + BitVec.ofNat 64 o) :=
  hf.word fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact ha _ (by omega)

/-- `self`'s fields and the row kept: the twiddle kept. -/
theorem twv_congr {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X) {self : BitVec 64} {L : Nat}
    (hs : ∀ i < 32, ¬X (self + BitVec.ofNat 64 i)) (hr : ∀ i < 8 * L, ¬X (rowAt d self L + BitVec.ofNat 64 i))
    (x : BitVec 64) : twv d' self L x = twv d self L x := by
  have hrow : rowAt d' self L = rowAt d self L := by
    unfold rowAt startAt
    rw [word_off hf (o := 8) (by omega) hs, word_off hf (o := 24) (by omega) hs]
  unfold twv
  rw [hrow]
  exact acc_congr x L fun j hj => word_off hf (by omega) hr

end

end X86.Pilot.TransformCache
