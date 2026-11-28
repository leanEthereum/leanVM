/-
  Rv64mc.Proof.Bytecode.StartsB

  What a counting sort's `starts` block holds, for the no-abort contracts of `counting_sort` (track B1d): the
  counts of the items' keys (`cnt`, `below`), the block after each loop's passes (`cntG`, `preG`, `plcG`) and its
  words `0..=K` (`StartsAt`). The placing loop's bounds check
  `sorted[starts[k]]` passes because `starts[k]`, the items below `k` and the items of key `k` placed so far, is
  below the item count while an item of key `k` is still to be placed (`place_lt`).

  ## Main definitions

  * `cnt`, `below`, `cntG`, `preG`, `plcG`, `StartsAt`

  ## Main results

  * `below_succ`, `below_le`, `cnt_lt`, `place_lt`, `cntG_step`, `preG_step`, `plcG_step`, `StartsAt.store`,
    `StartsAt.store_ne`, `StartsAt.frame`, `starts_zero`
-/

import Rv64mc.Core.Repr
import Rv64mc.Core.ReprBytes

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

/-- The block after the counting loop's first `j` items: word `b + 1` counts the keys `b`. -/
def cntG (f : Nat → Nat) (j b : Nat) : Nat := if b = 0 then 0 else cnt f (b - 1) j

/-- The block after the prefix sums' first `j` words: words up to `j` the keys below, the others the counts. -/
def preG (f : Nat → Nat) (n j b : Nat) : Nat := if b ≤ j then below f b n else cnt f (b - 1) n

/-- The block after the placing loop's first `j` items: the keys below `b` and the keys `b` placed. -/
def plcG (f : Nat → Nat) (n j b : Nat) : Nat := below f b n + cnt f b j

theorem cntG_step (f : Nat → Nat) (j c : Nat) :
    (if c = f j + 1 then cntG f j (f j + 1) + 1 else cntG f j c) = cntG f (j + 1) c := by
  unfold cntG
  by_cases h : c = f j + 1
  · subst h; simp [cnt_succ_eq]
  · simp only [h, ↓reduceIte]
    by_cases h0 : c = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]; rw [cnt_succ_ne f (by omega)]

theorem cntG_zero (f : Nat → Nat) (b : Nat) : cntG f 0 b = 0 := by simp [cntG, cnt]

theorem preG_zero (f : Nat → Nat) (n b : Nat) : cntG f n b = preG f n 0 b := by
  unfold cntG preG
  by_cases h : b = 0
  · simp [h, below_zero]
  · simp [h, show ¬ b ≤ 0 by omega]

theorem preG_step (f : Nat → Nat) (n j c : Nat) :
    (if c = j + 1 then preG f n j (j + 1) + preG f n j j else preG f n j c) = preG f n (j + 1) c := by
  unfold preG
  by_cases h : c = j + 1
  · subst h; simp [below_succ, show ¬ j + 1 ≤ j by omega]; omega
  · simp only [h, ↓reduceIte]
    by_cases h1 : c ≤ j
    · simp [h1, show c ≤ j + 1 by omega]
    · simp [h1, show ¬ c ≤ j + 1 by omega]

theorem plcG_zero (f : Nat → Nat) {n K b : Nat} (hb : b ≤ K) : preG f n K b = plcG f n 0 b := by
  simp [preG, plcG, hb, cnt]

theorem plcG_step (f : Nat → Nat) (n j c : Nat) :
    (if c = f j then plcG f n j (f j) + 1 else plcG f n j c) = plcG f n (j + 1) c := by
  unfold plcG
  by_cases h : c = f j
  · subst h; simp [cnt_succ_eq]; omega
  · simp only [h, ↓reduceIte]; rw [cnt_succ_ne f (Ne.symm h)]

theorem add_ofNat (a b : Nat) : BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [← Nat.add_mod]

/-- **The block's words `0..=K`**, at `S`, hold `g`. -/
def StartsAt (K : Nat) (M : MachineState) (S : Word) (g : Nat → Nat) : Prop :=
  ∀ b, b ≤ K → M.getMem (S + BitVec.ofNat 64 (8 * b)) = BitVec.ofNat 64 (g b)

variable {K : Nat} {M : MachineState} {S : Word} {g : Nat → Nat}

theorem StartsAt.congr {g' : Nat → Nat} (h : StartsAt K M S g) (he : ∀ b, b ≤ K → g b = g' b) :
    StartsAt K M S g' := fun b hb => by rw [h b hb, he b hb]

theorem StartsAt.keep {M' : MachineState} (h : StartsAt K M S g)
    (hk : ∀ b, b ≤ K → M'.getMem (S + BitVec.ofNat 64 (8 * b)) = M.getMem (S + BitVec.ofNat 64 (8 * b))) :
    StartsAt K M' S g := fun b hb => (hk b hb).trans (h b hb)

theorem addr_toNat (hS : S.toNat + 8 * (K + 1) < 2 ^ 64) {b : Nat} (hb : b ≤ K) :
    (S + BitVec.ofNat 64 (8 * b)).toNat = S.toNat + 8 * b := toNat_add_ofNat (by omega)

/-- A store outside the block keeps it. -/
theorem StartsAt.store_ne {a v : Word} (h : StartsAt K M S g) (hS : S.toNat + 8 * (K + 1) < 2 ^ 64)
    (ha : a.toNat + 8 ≤ S.toNat ∨ S.toNat + 8 * (K + 1) ≤ a.toNat) : StartsAt K (M.setMem a v) S g :=
  h.keep fun b hb => MachineState.getMem_setMem_ne fun e => by
    have := congrArg BitVec.toNat e
    rw [addr_toNat hS hb] at this
    omega

/-- A store of word `b` of the block. -/
theorem StartsAt.store {b v : Nat} (h : StartsAt K M S g) (hS : S.toNat + 8 * (K + 1) < 2 ^ 64) (hb : b ≤ K) :
    StartsAt K (M.setMem (S + BitVec.ofNat 64 (8 * b)) (BitVec.ofNat 64 v)) S
      (fun c => if c = b then v else g c) := fun c hc => by
  by_cases e : c = b
  · subst e; simp only [MachineState.getMem_setMem_eq, ↓reduceIte]
  · rw [MachineState.getMem_setMem_ne fun he => e (by
      have := congrArg BitVec.toNat he
      rw [addr_toNat hS hc, addr_toNat hS hb] at this
      omega)]
    simp only [e, ↓reduceIte]
    exact h c hc

/-- **A call keeps the block** when the block is below `NEXT` at the call and apart from what it may write. -/
theorem StartsAt.frame {env : Env} {M' : MachineState} {top' : Word} {out' : Word → Prop}
    (h : StartsAt K M S g) (hF : env.Frame top' out' M M') (hS1 : S.toNat + 8 * (K + 1) ≤ (env.next M).toNat)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) (hout : ∀ a, out' a → S.toNat + 8 * (K + 1) ≤ a.toNat) :
    StartsAt K M' S g :=
  h.keep fun b hb => hF.2.2 _ fun hw => by
    have hlay := env.layout
    have e := addr_toNat (S := S) (K := K) (by omega) hb
    rcases hw with ⟨h1, -⟩ | ⟨h1, -⟩ | h | h
    · rw [e] at h1; omega
    · rw [e] at h1; omega
    · have := congrArg BitVec.toNat h; rw [e] at this; omega
    · have := hout _ h; rw [e] at this; omega

/-- A block whose `8 (K + 1)` bytes are zero holds zeros. -/
theorem starts_zero (hS8 : S.toNat % 8 = 0) (hS : S.toNat + 8 * (K + 1) < 2 ^ 64)
    (hz : ∀ k, k < 8 * (K + 1) → M.getByte (S + BitVec.ofNat 64 k) = 0#8) : StartsAt K M S (fun _ => 0) := by
  intro b hb
  apply eq_of_forall_extractByte
  intro k hk
  have ha : (S + BitVec.ofNat 64 (8 * b)).toNat % 8 = 0 := by rw [addr_toNat hS hb]; omega
  rw [← getByte_aligned ha hk, BitVec.add_assoc, add_ofNat, hz _ (by omega)]
  simp [extractByte]

end Rv64mc.Proof.Bytecode.StartsB
