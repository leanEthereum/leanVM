module

public import X86.Pilot.FoldReduceDefs
public import X86.Pilot.GrindNDefs

/-!
# `grind_from`'s search: the predicate and the first hits

`first_nonce`'s test on the template (the state with `(0, 0)` absorbed, tag four; the nonce in lane `4 n - 4`, `n` the
count after) is `GrindN.passes` (`good_iff`). `find_first` over the blocks of `0..n` is the range's first hit
(`findFirst_eq`). A least element of a nonempty set of numbers (`exists_least`). `absorb` as `FsAbsorb` runs it
(`fsAbsorb_tAt`).
-/

namespace X86.Pilot.GFr

open X86 X86.Model.Keccak X86.Pilot.ProverTr X86.Pilot.GrindN
open X86.Pilot.FoldReduce (firstIn firstIn_cons firstIn_empty blocksFirst blocksFirst_succ blockAt)

@[expose] public section

/-- A least element. -/
theorem exists_least (P : Nat → Prop) : ∀ N n, n ≤ N → P n → ∃ k, P k ∧ ∀ j < k, ¬P j
  | 0, n, hn, hp => ⟨n, hp, fun j hj _ => by omega⟩
  | N + 1, n, hn, hp => by
    rcases Classical.em (∃ j < n, P j) with ⟨j, hj, hpj⟩ | hno
    · exact exists_least P N j (by omega) hpj
    · exact ⟨n, hp, fun j hj hpj => hno ⟨j, hj, hpj⟩⟩

/-! ## First hits -/

theorem firstIn_eq_some (p : Nat → Bool) {n : Nat} (hp : p n = true) :
    ∀ k lo hi, hi - lo = k → lo ≤ n → n < hi → (∀ j, lo ≤ j → j < n → p j = false) →
      firstIn p lo hi = some n
  | 0, _, _, hk, h1, h2, _ => absurd hk (by omega)
  | k + 1, lo, hi, hk, h1, h2, hf => by
    rw [firstIn_cons p (by omega)]
    by_cases hl : lo = n
    · subst hl
      rw [hp, ite_eq_left rfl]
    · rw [hf lo (Nat.le_refl _) (by omega), ite_eq_right (by decide)]
      exact firstIn_eq_some p hp k (lo + 1) hi (by omega) (by omega) h2 fun j hj1 hj2 => hf j (by omega) hj2

theorem firstIn_eq_none (p : Nat → Bool) :
    ∀ k lo hi, hi - lo = k → (∀ j, lo ≤ j → j < hi → p j = false) → firstIn p lo hi = none
  | 0, _, _, hk, _ => firstIn_empty p (by omega)
  | k + 1, lo, hi, hk, hf => by
    rw [firstIn_cons p (by omega), hf lo (Nat.le_refl _) (by omega), ite_eq_right (by decide)]
    exact firstIn_eq_none p k (lo + 1) hi (by omega) fun j hj1 hj2 => hf j (by omega) hj2

theorem firstIn_split (p : Nat → Bool) {a b c : Nat} (h1 : a ≤ b) (h2 : b ≤ c) :
    firstIn p a c = (firstIn p a b).or (firstIn p b c) := by
  unfold firstIn
  have := List.range'_append_1 (s := a) (m := b - a) (n := c - b)
  rw [show a + (b - a) = b by omega, show b - a + (c - b) = c - a by omega] at this
  rw [← this, List.find?_append]

theorem blocksFirst_eq (f : Nat → Bool) (c : Nat → Nat) (hc : ∀ b, c b ≤ c (b + 1)) :
    ∀ k, blocksFirst f c k = firstIn f (c 0) (c k)
  | 0 => (firstIn_empty f (Nat.le_refl _)).symm
  | k + 1 => by
    have hmono : ∀ j, c 0 ≤ c j := fun j => by
      induction j with
      | zero => exact Nat.le_refl _
      | succ j ih => exact Nat.le_trans ih (hc j)
    rw [blocksFirst_succ, blocksFirst_eq f c hc k, ← firstIn_split f (hmono k) (hc k)]

/-- **`find_first(n, f)`** over `nb > 0` blocks: the first `i < n` with `f i`. -/
theorem findFirst_eq (f : Nat → Bool) {n nb : Nat} (hnb : 0 < nb) :
    blocksFirst f (blockAt n nb) nb = firstIn f 0 n := by
  rw [blocksFirst_eq f (blockAt n nb) fun b => Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_succ b))]
  unfold blockAt
  rw [Nat.zero_mul, Nat.zero_div, Nat.mul_comm, Nat.mul_div_cancel _ hnb]

/-! ## The test -/

theorem mask_ofNat : ∀ b : Fin 64, ((1 : BitVec 64) <<< b.val - 1) = BitVec.ofNat 64 (2 ^ b.val - 1) := by
  decide +kernel

/-- The mask's test is the low bits' test. -/
theorem and_mask {b : Nat} (hb : b < 64) (x : BitVec 64) :
    x &&& ((1 : BitVec 64) <<< b - 1) = 0 ↔ x.toNat % 2 ^ b = 0 := by
  have hm := mask_ofNat ⟨b, hb⟩
  simp only at hm
  have hp : 2 ^ b - 1 < 2 ^ 64 := by
    have := Nat.pow_lt_pow_right (a := 2) (by decide) hb
    omega
  rw [hm]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp, Nat.and_two_pow_sub_one_eq_mod] at this
    exact this
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp, Nat.and_two_pow_sub_one_eq_mod, h]
    rfl

theorem lane_stT (t : T) {j : Nat} (hj : j < 25) : lane (stT t) j = UInt64.ofBitVec (t.ln j) := by
  simp [lane, stT, Array.getD, hj]

/-- The base absorbed: the state with `(0, 0)` absorbed, tag four. -/
def tA (t : T) : T := absorb t 0 0 4

/-- The nonce's lane, `4 n - 4` for the count `n` after. -/
def laneN (t : T) : Nat := 4 * (tA t).n - 4

theorem laneN_lt {t : T} (hn : t.n ≤ 4) : laneN t ≤ 16 := by
  unfold laneN tA absorb
  dsimp only
  split <;> omega

/-- The template with the nonce in its lane is the state with the nonce absorbed. -/
theorem setLane_absorb {t : T} (hn : t.n ≤ 4) (v : BitVec 64) :
    FirstNonce.setLane (stT (tA t)) (laneN t) (UInt64.ofBitVec v) = stT (absorb t v 0 4) := by
  unfold FirstNonce.setLane
  apply congrArg Vector.ofFn
  funext j
  rw [lane_stT _ j.isLt]
  unfold laneN tA absorb entry
  have hj := j.isLt
  by_cases h4 : t.n = 4
  · simp only [h4, ite_true, show 4 * 1 - 4 = 0 from rfl]
    rcases (by omega : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨ 4 ≤ j.val) with h | h | h | h | h
    · simp [h]
    · simp [h]
    · simp [h]
    · simp [h]
    · simp [show ¬j.val < 4 by omega, show j.val ≠ 0 by omega]
  · simp only [h4, ite_false, show 4 * (t.n + 1) - 4 = 4 * t.n by omega]
    rcases (by omega : j.val = 4 * t.n ∨ j.val = 4 * t.n + 1 ∨ j.val = 4 * t.n + 2 ∨ j.val = 4 * t.n + 3 ∨
      j.val < 4 * t.n ∨ 4 * t.n + 4 ≤ j.val) with h | h | h | h | h | h
    · simp [h]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_left_of_eq_true _ _ (eq_true (by omega)),
        ite_eq_left_of_eq_true _ _ (eq_true (by omega)), show j.val - 4 * t.n = 1 by omega]
      rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_left_of_eq_true _ _ (eq_true (by omega)),
        ite_eq_left_of_eq_true _ _ (eq_true (by omega)), show j.val - 4 * t.n = 2 by omega]
      rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_left_of_eq_true _ _ (eq_true (by omega)),
        ite_eq_left_of_eq_true _ _ (eq_true (by omega)), show j.val - 4 * t.n = 3 by omega]
      rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
        ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
        ite_eq_right_of_eq_false _ _ (eq_false (by omega))]

/-- **`first_nonce`'s test is `passes`.** -/
theorem good_iff {t : T} (hn : t.n ≤ 4) {bits : Nat} (hb : bits < 64) (g : Nat) :
    FirstNonce.good (stT (tA t)) (laneN t) ((1 : BitVec 64) <<< bits - 1) g ↔ passes t bits g := by
  unfold FirstNonce.good FirstNonce.lane2 passes permN
  rw [setLane_absorb hn]
  exact and_mask hb _

/-! ## `absorb` -/

/-- **`absorb` as `FsAbsorb` runs it**, the count at most four. -/
theorem fsAbsorb_tAt {m m' : MachineData} {t : T} (ht : TAt m.dmem (FsAbsorb.selfOf m) t) (hn : t.n ≤ 4)
    (hq : FsAbsorb.Post m m') :
    TAt m'.dmem (FsAbsorb.selfOf m) (absorb t (FsAbsorb.c0Of m) (FsAbsorb.c1Of m) (FsAbsorb.tagOf m)) := by
  have hN : FsAbsorb.nOf m = t.n := by
    unfold FsAbsorb.nOf
    rw [ht.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hst : FsAbsorb.stOf m = stT t := by
    unfold FsAbsorb.stOf KeccakF.lanesAt stT
    refine congrArg Vector.ofFn (funext fun j => congrArg UInt64.ofBitVec ?_)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact ht.1 j.val j.isLt
  have he : ∀ i, FsAbsorb.entryW m i = entry (FsAbsorb.c0Of m) (FsAbsorb.c1Of m) (FsAbsorb.tagOf m) i := fun _ => rfl
  refine ⟨fun j hj => (hq.1 j hj).trans ?_, hq.2.1.trans ?_⟩
  · unfold FsAbsorb.laneAfter absorb
    simp only [hN, hst, he]
    split
    · rfl
    · split
      · rfl
      · exact ht.1 j hj
  · unfold FsAbsorb.nAfter absorb
    simp only [hN]

end

end X86.Pilot.GFr
