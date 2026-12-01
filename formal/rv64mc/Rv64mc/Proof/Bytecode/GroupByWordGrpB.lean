/-
  Rv64mc.Proof.Bytecode.GroupByWordGrpB

  What `group_by_word`'s grouping loop keeps of its groups beyond `GroupByWordT.Grp`, for the proof with no abort
  (`GroupByWordB`): every group's positions' count at most the pairs consumed and its positions below the block's
  length `N`; the positions' buffers of all groups but the last below the last one's (so a position's store into the
  last group keeps every other group's positions); the last group's capacity at most `2 len + 8` (`GrpD`); and the
  heap's potential (`NextD`): `NEXT` and `62` times the last group's length at most the loop's entry's `NEXT` and
  `391 C + 62 cons + 257 n + 31 cap` (`C` the groups' capacity, at most `2 n + 8`), which pays each grow (whose heap
  use is linear in the old capacity, the capacity doubling) and each new group's `alloc(2)`.

  A halfword store keeps every other halfword (`half_keep2`, through `extract_replace_ne` within one doubleword).
  `GrpD` is kept by a memory that keeps the groups' words and positions (`grpD_of`), and changes at the last group
  (`grpD_last`) or by a new group (`grpD_snoc`).

  ## Main definitions

  * `capG`, `ptrG`, `lenG`, `GrpD`, `lastL`, `lastC`, `NextD`

  ## Main results

  * `extract_replace_ne`, `half_keep2`, `grpD_zero`, `grpD_of`, `grpD_last`, `grpD_snoc`
-/

import Rv64mc.Proof.Bytecode.GroupByWordT

namespace Rv64mc.Proof.Bytecode.GroupByWordB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV

/-- Group `j`'s positions' capacity, at `B + 32 j + 8`. -/
def capG (M : MachineState) (B : Word) (j : Nat) : Nat := (M.getMem (B + BitVec.ofNat 64 (32 * j) + 8#64)).toNat

/-- Group `j`'s positions' pointer, at `B + 32 j + 16`. -/
def ptrG (M : MachineState) (B : Word) (j : Nat) : Word := M.getMem (B + BitVec.ofNat 64 (32 * j) + 16#64)

/-- Group `j`'s positions' count, at `B + 32 j + 24`. -/
def lenG (M : MachineState) (B : Word) (j : Nat) : Nat := (M.getMem (B + BitVec.ofNat 64 (32 * j) + 24#64)).toNat

/-- **The `n` groups' positions**: each group's count at most `cons` and its positions below `N`; every group's
    buffer but the last's (unless empty) below the last's; the last's capacity at most `2 len + 8`; at most `cons`
    groups, each with a position. -/
def GrpD (M : MachineState) (B : Word) (n N cons : Nat) : Prop :=
  (∀ j, j < n → lenG M B j ≤ cons ∧
    ∀ t, t < lenG M B j → (M.getHalfword (ptrG M B j + BitVec.ofNat 64 (2 * t))).toNat < N) ∧
  (∀ j, j + 1 < n → capG M B j = 0 ∨ (ptrG M B j).toNat + 2 * capG M B j ≤ (ptrG M B (n - 1)).toNat) ∧
  (0 < n → capG M B (n - 1) ≤ 2 * lenG M B (n - 1) + 8) ∧
  (n ≤ cons ∧ ∀ j, j < n → 0 < lenG M B j)

/-- The last group's count, `0` with no group. -/
def lastL (M : MachineState) (B : Word) (n : Nat) : Nat := if n = 0 then 0 else lenG M B (n - 1)

/-- The last group's capacity, `0` with no group. -/
def lastC (M : MachineState) (B : Word) (n : Nat) : Nat := if n = 0 then 0 else capG M B (n - 1)

/-- **The heap's potential** in the grouping loop: `NEXT` from the loop's entry `M0`, the groups' capacity `C`. -/
def NextD (env : Env) (M0 M : MachineState) (C : Nat) (B : Word) (n cons : Nat) : Prop :=
  (env.next M).toNat + 62 * lastL M B n ≤
      (env.next M0).toNat + 391 * C + 62 * cons + 257 * n + 31 * lastC M B n ∧ C ≤ 2 * n + 8

theorem extract_replace_ne (w : Word) (h : BitVec 16) {p q : Nat} (hq : q < 4) (hne : p ≠ q) :
    extractHalfword (replaceHalfword w p h) q = extractHalfword w q := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [extractHalfword, replaceHalfword, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft]
  have hk : q * 16 + i < 64 := by omega
  rcases Nat.lt_or_ge (q * 16 + i) (p * 16) with h1 | h1
  · simp [hi, hk, h1]
  · have h2 : 16 ≤ q * 16 + i - p * 16 := by omega
    have e1 : (65535#64).getLsbD (q * 16 + i - p * 16) = false := by
      rw [BitVec.getLsbD_ofNat]
      simp only [Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le (by decide : 65535 < 2 ^ 16)
        (Nat.pow_le_pow_right (by decide) h2)), Bool.and_false]
    have e2 : h.getLsbD (q * 16 + i - p * 16) = false := BitVec.getLsbD_of_ge h _ h2
    simp [hi, hk, Nat.not_lt.mpr h1, e1, e2]

/-- **A halfword store keeps every other halfword**, both at even addresses. -/
theorem half_keep2 {M : MachineState} {a b : Word} {h : BitVec 16} (ha : a.toNat % 2 = 0) (hb : b.toNat % 2 = 0)
    (hne : a ≠ b) :
    (M.setMem (alignToDword a) (replaceHalfword (M.getMem (alignToDword a)) (byteOffset a / 2) h)).getHalfword b =
      M.getHalfword b := by
  simp only [MachineState.getHalfword]
  have ea := toNat_alignToDword a
  have eb := toNat_alignToDword b
  have oa := byteOffset_eq_toNat_mod a
  have ob := byteOffset_eq_toNat_mod b
  by_cases hab : alignToDword a = alignToDword b
  · rw [← hab, MachineState.getMem_setMem_eq]
    have hab' := congrArg BitVec.toNat hab
    refine extract_replace_ne _ h (by omega) fun e => hne (BitVec.eq_of_toNat_eq ?_)
    omega
  · rw [MachineState.getMem_setMem_ne (Ne.symm hab)]

theorem grpD_zero {M : MachineState} {B : Word} {N cons : Nat} : GrpD M B 0 N cons :=
  ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (by omega), fun h => absurd h (Nat.lt_irrefl _),
    Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _)⟩

/-- **`GrpD` kept** by a memory that keeps every group's three words and positions, with more pairs consumed. -/
theorem grpD_of {M X : MachineState} {B : Word} {n N cons cons' : Nat} (h : GrpD M B n N cons)
    (hc : cons ≤ cons')
    (hw : ∀ j, j < n → ptrG X B j = ptrG M B j ∧ capG X B j = capG M B j ∧ lenG X B j = lenG M B j)
    (hp : ∀ j, j < n → ∀ t, t < lenG M B j →
      X.getHalfword (ptrG M B j + BitVec.ofNat 64 (2 * t)) = M.getHalfword (ptrG M B j + BitVec.ofNat 64 (2 * t))) :
    GrpD X B n N cons' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun hn => ?_, by omega, fun j hj => by rw [(hw j hj).2.2]; exact h5 j hj⟩
  · obtain ⟨e1, -, e3⟩ := hw j hj
    obtain ⟨l1, l2⟩ := h1 j hj
    refine ⟨by omega, fun t ht => ?_⟩
    rw [e1, hp j hj t (by omega)]
    exact l2 t (by omega)
  · obtain ⟨e1, e2, -⟩ := hw j (by omega)
    obtain ⟨f1, -, -⟩ := hw (n - 1) (by omega)
    rw [e1, e2, f1]; exact h2 j hj
  · obtain ⟨-, e2, e3⟩ := hw (n - 1) (by omega)
    rw [e2, e3]; exact h3 hn

/-- **`GrpD` with the last group changed**: the others' words and positions kept, the last's count at most the
    pairs consumed, its positions below `N`, its buffer above the others', its capacity at most `2 len + 8`. -/
theorem grpD_last {M X : MachineState} {B : Word} {n N cons cons' : Nat} (h : GrpD M B n N cons) (hn : 0 < n)
    (hc : cons ≤ cons')
    (hw : ∀ j, j + 1 < n → ptrG X B j = ptrG M B j ∧ capG X B j = capG M B j ∧ lenG X B j = lenG M B j)
    (hp : ∀ j, j + 1 < n → ∀ t, t < lenG M B j →
      X.getHalfword (ptrG M B j + BitVec.ofNat 64 (2 * t)) = M.getHalfword (ptrG M B j + BitVec.ofNat 64 (2 * t)))
    (hl : lenG X B (n - 1) ≤ cons')
    (hlp : ∀ t, t < lenG X B (n - 1) → (X.getHalfword (ptrG X B (n - 1) + BitVec.ofNat 64 (2 * t))).toNat < N)
    (ho : ∀ j, j + 1 < n → capG M B j = 0 ∨ (ptrG M B j).toNat + 2 * capG M B j ≤ (ptrG X B (n - 1)).toNat)
    (hcap : capG X B (n - 1) ≤ 2 * lenG X B (n - 1) + 8) (hl0 : 0 < lenG X B (n - 1)) : GrpD X B n N cons' := by
  obtain ⟨h1, -, -, h4, h5⟩ := h
  have h5' : ∀ j, j < n → 0 < lenG X B j := fun j hj => by
    by_cases hjl : j + 1 < n
    · rw [(hw j hjl).2.2]; exact h5 j hj
    · have : j = n - 1 := by omega
      subst this; exact hl0
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun _ => hcap, by omega, h5'⟩
  · by_cases hjl : j + 1 < n
    · obtain ⟨e1, -, e3⟩ := hw j hjl
      obtain ⟨l1, l2⟩ := h1 j hj
      refine ⟨by omega, fun t ht => ?_⟩
      rw [e1, hp j hjl t (by omega)]
      exact l2 t (by omega)
    · have : j = n - 1 := by omega
      subst this
      exact ⟨hl, hlp⟩
  · obtain ⟨e1, e2, -⟩ := hw j hj
    rw [e1, e2]; exact ho j hj

/-- **`GrpD` with a new group** at index `n`: the others' words and positions kept, the new one's count `1` with its
    position below `N`, its capacity `1`, its buffer above the others'. -/
theorem grpD_snoc {M X : MachineState} {B : Word} {n N cons : Nat} (h : GrpD M B n N cons)
    (hw : ∀ j, j < n → ptrG X B j = ptrG M B j ∧ capG X B j = capG M B j ∧ lenG X B j = lenG M B j)
    (hp : ∀ j, j < n → ∀ t, t < lenG M B j →
      X.getHalfword (ptrG M B j + BitVec.ofNat 64 (2 * t)) = M.getHalfword (ptrG M B j + BitVec.ofNat 64 (2 * t)))
    (hl : lenG X B n = 1) (hcp : capG X B n = 1) (hlp : (X.getHalfword (ptrG X B n)).toNat < N)
    (ho : ∀ j, j < n → capG M B j = 0 ∨ (ptrG M B j).toNat + 2 * capG M B j ≤ (ptrG X B n).toNat) :
    GrpD X B (n + 1) N (cons + 1) := by
  obtain ⟨h1, -, -, h4, h5⟩ := h
  have h5' : ∀ j, j < n + 1 → 0 < lenG X B j := fun j hj => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · rw [(hw j hj).2.2]; exact h5 j hj
    · omega
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun _ => by simp only [Nat.add_sub_cancel]; omega, by omega, h5'⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · obtain ⟨e1, -, e3⟩ := hw j hj
      obtain ⟨l1, l2⟩ := h1 j hj
      refine ⟨by omega, fun t ht => ?_⟩
      rw [e1, hp j hj t (by omega)]
      exact l2 t (by omega)
    · refine ⟨by omega, fun t ht => ?_⟩
      have : t = 0 := by omega
      subst this
      simpa using hlp
  · obtain ⟨e1, e2, -⟩ := hw j (by omega)
    rw [e1, e2, Nat.add_sub_cancel]; exact ho j (by omega)

end Rv64mc.Proof.Bytecode.GroupByWordB
