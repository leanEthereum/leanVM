/-
  Rv64mc.Proof.Bytecode.StartsB

  What a counting sort's `starts` block holds, for the no-abort contracts of `counting_sort` (track B1d): the
  counts of the items' keys (`cnt`, `below`) and the block's words (`StartsAt`). The placing loop's bounds check
  `sorted[starts[k]]` passes because `starts[k]`, the items below `k` and the items of key `k` placed so far, is
  below the item count while an item of key `k` is still to be placed (`place_lt`).

  ## Main definitions

  * `cnt`, `below`, `StartsAt`

  ## Main results

  * `below_succ`, `below_le`, `cnt_lt`, `place_lt`, `StartsAt.store`, `StartsAt.store_ne`, `StartsAt.congr`
-/

import Rv64mc.Core.Repr

namespace Rv64mc.Proof.Bytecode.StartsB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV

/-- How many of the first `j` keys `f 0, ..., f (j - 1)` are `b`. -/
def cnt (f : Nat → Nat) (b : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => cnt f b j + if f j = b then 1 else 0

/-- How many of the first `j` keys are below `b`. -/
def below (f : Nat → Nat) (b : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => below f b j + if f j < b then 1 else 0

theorem below_zero (f : Nat → Nat) (j : Nat) : below f 0 j = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => simp [below, ih]

theorem below_succ (f : Nat → Nat) (b j : Nat) : below f (b + 1) j = below f b j + cnt f b j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [below, cnt, ih]
    by_cases h1 : f j < b
    · simp [h1, show f j < b + 1 by omega, show f j ≠ b by omega]; omega
    · by_cases h2 : f j = b
      · simp [h2]; omega
      · simp [h1, h2, show ¬ f j < b + 1 by omega]

theorem below_le (f : Nat → Nat) (b j : Nat) : below f b j ≤ j := by
  induction j with
  | zero => exact Nat.le_refl 0
  | succ j ih => simp only [below]; split <;> omega

theorem cnt_mono (f : Nat → Nat) (b : Nat) {j j' : Nat} (h : j ≤ j') : cnt f b j ≤ cnt f b j' := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => simp only [cnt]; omega

/-- Key `j` is `b` and `j < n`: more keys `b` among the first `n` than among the first `j`. -/
theorem cnt_lt (f : Nat → Nat) {j n : Nat} (hj : j < n) : cnt f (f j) j < cnt f (f j) n := by
  have := cnt_mono f (f j) hj
  simp only [cnt, ↓reduceIte] at this
  omega

/-- **The placing loop's index is below the item count**: the keys below `f j` and the keys `f j` before `j`. -/
theorem place_lt (f : Nat → Nat) {j n : Nat} (hj : j < n) : below f (f j) n + cnt f (f j) j < n := by
  have h1 := cnt_lt f hj
  have h2 := below_le f (f j + 1) n
  rw [below_succ] at h2
  omega

theorem cnt_succ_ne (f : Nat → Nat) {b j : Nat} (h : f j ≠ b) : cnt f b (j + 1) = cnt f b j := by
  simp [cnt, h]

theorem cnt_succ_eq (f : Nat → Nat) (j : Nat) : cnt f (f j) (j + 1) = cnt f (f j) j + 1 := by
  simp [cnt]

theorem cnt_le (f : Nat → Nat) (b j : Nat) : cnt f b j ≤ j := by
  induction j with
  | zero => exact Nat.le_refl 0
  | succ j ih => simp only [cnt]; split <;> omega

/-- **The block's words `0..=256`**, at `S`, hold `g`. -/
def StartsAt (M : MachineState) (S : Word) (g : Nat → Nat) : Prop :=
  ∀ b, b ≤ 256 → M.getMem (S + BitVec.ofNat 64 (8 * b)) = BitVec.ofNat 64 (g b)

variable {M : MachineState} {S : Word} {g : Nat → Nat}

theorem StartsAt.congr {g' : Nat → Nat} (h : StartsAt M S g) (he : ∀ b, b ≤ 256 → g b = g' b) :
    StartsAt M S g' := fun b hb => by rw [h b hb, he b hb]

theorem StartsAt.keep {M' : MachineState} (h : StartsAt M S g)
    (hk : ∀ b, b ≤ 256 → M'.getMem (S + BitVec.ofNat 64 (8 * b)) = M.getMem (S + BitVec.ofNat 64 (8 * b))) :
    StartsAt M' S g := fun b hb => (hk b hb).trans (h b hb)

theorem addr_toNat (hS : S.toNat + 2056 < 2 ^ 64) {b : Nat} (hb : b ≤ 256) :
    (S + BitVec.ofNat 64 (8 * b)).toNat = S.toNat + 8 * b := toNat_add_ofNat (by omega)

/-- A store outside the block keeps it. -/
theorem StartsAt.store_ne {a v : Word} (h : StartsAt M S g) (hS : S.toNat + 2056 < 2 ^ 64)
    (ha : a.toNat + 8 ≤ S.toNat ∨ S.toNat + 2056 ≤ a.toNat) : StartsAt (M.setMem a v) S g :=
  h.keep fun b hb => MachineState.getMem_setMem_ne fun e => by
    have := congrArg BitVec.toNat e
    rw [addr_toNat hS hb] at this
    omega

/-- A store of word `b` of the block. -/
theorem StartsAt.store {b v : Nat} (h : StartsAt M S g) (hS : S.toNat + 2056 < 2 ^ 64) (hb : b ≤ 256) :
    StartsAt (M.setMem (S + BitVec.ofNat 64 (8 * b)) (BitVec.ofNat 64 v)) S
      (fun c => if c = b then v else g c) := fun c hc => by
  by_cases e : c = b
  · subst e; simp only [MachineState.getMem_setMem_eq, ↓reduceIte]
  · rw [MachineState.getMem_setMem_ne fun he => e (by
      have := congrArg BitVec.toNat he
      rw [addr_toNat hS hc, addr_toNat hS hb] at this
      omega)]
    simp only [e, ↓reduceIte]
    exact h c hc

end Rv64mc.Proof.Bytecode.StartsB
