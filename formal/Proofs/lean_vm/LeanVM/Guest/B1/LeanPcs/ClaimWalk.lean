/-
  LeanVM.Guest.B1.LeanPcs.ClaimWalk

  B1 for `lean_pcs_claim`: its body walked, the claim read and laid out in its cells.
-/

module

public import LeanVM.Guest.B1.LeanPcs.PairFns
public import LeanVM.Guest.B1.LeanPcs.HashShape
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.B1.Common.Vc
import LeanVM.Core.Vc
import LeanVM.Core.Lemmas
import LeanVM.Core.Value.Bits
import LeanVM.Core.Value.FieldBits

/-!
# `lean_pcs_claim`

`lean_pcs_claim(nsel, tabs, point, out)` reads a claim of `2^n` words, `nsel = g^(n - 16)`: it hints
the root's five lanes and the `n + 1` elements, the point's into `point` and at an odd size the
value after them, lays the claim's bytes out in the cells of a message buffer after the claim tag's
two, hashes them twice, and writes the claim's record. Its `match` on `nsel` has seventeen arms,
each followed by the rest of the body: an arm and what follows it is one statement at the arm's
eight words (`ClaimArm`, `claimRows`), so the seventeen are met by unfolding once
(`lean_pcs_claim_raw`).
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value
open LeanVM.Protocol LeanVM.Protocol.Verifier

@[expose] public section

/-! ## The arms of the `match` on the size -/

/-- **The rows of `lean_pcs_claim`'s `match` on `nsel`**: arm `i` sets these eight words, in the
order of `claimShape`. -/
def claimRows : List (List E) :=
  [
    [word 256 0, word 1 0, word 268435456 0, word 2 0, word 16384 0,
      word 2 0, word 4096 0, word 2031616 0],
    [word 512 0, word 0 0, word 536870912 0, word 2 0, word 32768 0,
      word 2 0, word 8192 0, word 0 2031616],
    [word 512 0, word 1 0, word 2147483648 0, word 2 0, word 131072 0,
      word 2 0, word 32768 0, word 2031616 0],
    [word 1024 0, word 0 0, word 4294967296 0, word 4 0, word 1 0,
      word 2 0, word 65536 0, word 0 2031616],
    [word 1024 0, word 1 0, word 17179869184 0, word 4 0, word 4 0,
      word 4 0, word 1 0, word 2031616 0],
    [word 2048 0, word 0 0, word 34359738368 0, word 4 0, word 8 0,
      word 4 0, word 2 0, word 0 2031616],
    [word 2048 0, word 1 0, word 137438953472 0, word 4 0, word 32 0,
      word 4 0, word 8 0, word 2031616 0],
    [word 4096 0, word 0 0, word 274877906944 0, word 4 0, word 64 0,
      word 4 0, word 16 0, word 0 2031616],
    [word 4096 0, word 1 0, word 1099511627776 0, word 4 0, word 256 0,
      word 4 0, word 64 0, word 2031616 0],
    [word 8192 0, word 0 0, word 2199023255552 0, word 4 0, word 1024 0,
      word 4 0, word 128 0, word 0 2031616],
    [word 8192 0, word 1 0, word 8796093022208 0, word 4 0, word 4096 0,
      word 4 0, word 1024 0, word 2031616 0],
    [word 16384 0, word 0 0, word 17592186044416 0, word 4 0, word 8192 0,
      word 4 0, word 2048 0, word 0 2031616],
    [word 16384 0, word 1 0, word 70368744177664 0, word 4 0, word 32768 0,
      word 4 0, word 8192 0, word 2031616 0],
    [word 32768 0, word 0 0, word 140737488355328 0, word 4 0, word 65536 0,
      word 4 0, word 16384 0, word 0 2031616],
    [word 32768 0, word 1 0, word 562949953421312 0, word 8 0, word 1 0,
      word 4 0, word 65536 0, word 2031616 0],
    [word 65536 0, word 0 0, word 1125899906842624 0, word 8 0, word 2 0,
      word 4 0, word 131072 0, word 0 2031616],
    [word 65536 0, word 1 0, word 4503599627370496 0, word 8 0, word 8 0,
      word 8 0, word 2 0, word 2031616 0]]

/-- **The arms' rows are `lean_pcs_claim_shape`'s words** at the sizes from `16`. -/
theorem claimRows_eq : claimRows = (List.range 17).map fun i ↦ claimShape (16 + i) := by
  decide +kernel

/-- Word `k` of arm `i`. -/
def rowAt (i k : ℕ) : E := (claimRows.getD i []).getD k 0

/-- A disjunction of `P j`, …, `P (j + k)`, nested to the right as a `match`'s condition is. -/
def disjFrom (P : ℕ → Prop) : ℕ → ℕ → Prop
  | j, 0 => P j
  | j, k + 1 => P j ∨ disjFrom P (j + 1) k

theorem disjFrom_iff (P : ℕ → Prop) : ∀ k j, disjFrom P j k ↔ ∃ i, j ≤ i ∧ i ≤ j + k ∧ P i
  | 0, j => ⟨fun h ↦ ⟨j, le_rfl, le_rfl, h⟩, fun ⟨i, h1, h2, h⟩ ↦ by
      rwa [show j = i by omega]⟩
  | k + 1, j => by
    rw [disjFrom, disjFrom_iff P k (j + 1)]
    constructor
    · rintro (h | ⟨i, h1, h2, h⟩)
      · exact ⟨j, le_rfl, by omega, h⟩
      · exact ⟨i, by omega, by omega, h⟩
    · rintro ⟨i, h1, h2, h⟩
      rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
      · exact Or.inl h
      · exact Or.inr ⟨i, hlt, by omega, h⟩

theorem disjFrom_zero_iff (P : ℕ → Prop) (k : ℕ) : disjFrom P 0 k ↔ ∃ i, i ≤ k ∧ P i := by
  rw [disjFrom_iff]
  simp only [Nat.zero_le, true_and, Nat.zero_add]

/-! ## The body, as `vc` computes it -/

/-- **`lean_pcs_claim` after its last cell**: the two hashes and the record's cells after the
value's. -/
def ClaimTail (rd : Reader) (out msg kp ks sp ss pad : E) (rets : List E) : Prop :=
  ∃ h01 h23 h45, coreProgram.Rel rd fn_idx% «lean_pcs_shake» [msg, kp, ks, pad] [h01, h23, h45] ∧
    ∃ s01 s23 s45, coreProgram.Rel rd fn_idx% «lean_pcs_shake» [msg * word 4 0, sp, ss, pad]
        [s01, s23, s45] ∧
      ∃ s4, IsInK s4 ∧ IsInK ((s45 + s4) * word 1 0 1) ∧ LoadHolds rd out 6 s01 ∧
        LoadHolds rd out 7 s23 ∧ LoadHolds rd out 8 s4 ∧
          ∃ h0, IsInK h0 ∧ IsInK ((h01 + h0) * word 1 0 1) ∧
            ∃ h2, IsInK h2 ∧ IsInK ((h23 + h2) * word 1 0 1) ∧
              ∃ h4, IsInK h4 ∧ IsInK ((h45 + h4) * word 1 0 1) ∧ LoadHolds rd out 9 h0 ∧
                LoadHolds rd out 10 ((h01 + h0) * word 1 0 1) ∧ LoadHolds rd out 11 h2 ∧
                  LoadHolds rd out 12 ((h23 + h2) * word 1 0 1) ∧ LoadHolds rd out 13 h4 ∧
                    [] = rets

/-- **An arm of `lean_pcs_claim` and what follows it**, at the arm's eight words: the range check of
the pairs' count, the loop of the pairs, which hints the elements into the point, the last cells
and the record's value by parity, then the tail. -/
def ClaimArm (rd : Reader) (tabs point out msg carry ng pairs odd endg kp ks sp ss pad : E)
    (rets : List E) : Prop :=
  ∃ y t1, LoadHolds rd pairs 0 t1 ∧ word 65536 0 = pairs * y ∧
    ∃ t2, LoadHolds rd y 0 t2 ∧ IsInK (word 1 0 + pairs) ∧
      (word 1 0 + pairs ≠ 0 → coreProgram.Rel rd fn_idx% «lean_pcs_claim_loop0»
          [word 1 0, pairs, tabs, point, msg * word 4 0, carry] []) ∧
        IsInK (odd + word 1 0) ∧
          (odd + word 1 0 = 0 → coreProgram.Rel rd fn_idx% «lean_pcs_odd_value»
              [tabs, out * word 32 0, carry * pairs, msg * endg] [] ∧
            ClaimTail rd out msg kp ks sp ss pad rets) ∧
          (odd + word 1 0 ≠ 0 → ∃ v, LoadHolds rd (carry * pairs) 0 v ∧
            LoadHolds rd (msg * endg) 2 v ∧
              ∃ xv, LoadHolds rd (point * ng) 0 xv ∧ LoadHolds rd out 5 xv ∧
                ClaimTail rd out msg kp ks sp ss pad rets)

/-- Arm `i`, at its row. -/
def ClaimArmRow (rd : Reader) (tabs point out msg carry ng : E) (rets : List E) (i : ℕ) : Prop :=
  ClaimArm rd tabs point out msg carry ng (rowAt i 0) (rowAt i 1) (rowAt i 2) (rowAt i 3)
    (rowAt i 4) (rowAt i 5) (rowAt i 6) (rowAt i 7) rets

/-- **`lean_pcs_claim`'s body before its `match`**, then `K` of what the rest reads of it: the tag's
cells at `msg`, the range check of `nsel`, the root's five lanes with their pieces, `n`'s byte,
the first two cells and the first carry. -/
def ClaimPre (rd : Reader) (nsel tabs out : E) (K : (msg carry : E) → Prop) : Prop :=
  ∃ msg, LoadHolds rd msg 0 claimTag0 ∧ LoadHolds rd msg 1 claimTag1 ∧
    ∃ y t1, LoadHolds rd nsel 0 t1 ∧ word 65536 0 = nsel * y ∧ ∃ t2, LoadHolds rd y 0 t2 ∧
    ∃ r0 a0 a1 a2, coreProgram.Rel rd fn_idx% «lean_pcs_lane» [tabs, r0] [a0, a1, a2] ∧
      LoadHolds rd out 0 a0 ∧
    ∃ r1 b0 b1 b2, coreProgram.Rel rd fn_idx% «lean_pcs_lane» [tabs, r1] [b0, b1, b2] ∧
      LoadHolds rd out 1 b0 ∧
    ∃ r2 d0 d1 d2, coreProgram.Rel rd fn_idx% «lean_pcs_lane» [tabs, r2] [d0, d1, d2] ∧
      LoadHolds rd out 2 d0 ∧
    ∃ r3 e0 e1 e2, coreProgram.Rel rd fn_idx% «lean_pcs_lane» [tabs, r3] [e0, e1, e2] ∧
      LoadHolds rd out 3 e0 ∧
    ∃ r4 f0 f1 f2, coreProgram.Rel rd fn_idx% «lean_pcs_lane» [tabs, r4] [f0, f1, f2] ∧
      LoadHolds rd out 4 f0 ∧
    ∃ nv, LoadHolds rd (tabs * (nsel * word 65536 0)) 0 nv ∧
      LoadHolds rd msg 2 (word 1 0 + nv * word 256 0 + a1 * word 65536 0 +
        word 0 1 * (a2 + b1 * word 65536 0)) ∧
      LoadHolds rd msg 3 (b2 + d1 * word 65536 0 + word 0 1 * (d2 + e1 * word 65536 0)) ∧
    ∃ carry, LoadHolds rd carry 0 (e2 + f1 * word 65536 0 + word 0 1 * f2) ∧ K msg carry

/-- What follows the body's start may be replaced by an equivalent. -/
theorem claimPre_congr {rd : Reader} {nsel tabs out : E} {K K' : (msg carry : E) → Prop}
    (h : ∀ msg carry, K msg carry ↔ K' msg carry) :
    ClaimPre rd nsel tabs out K ↔ ClaimPre rd nsel tabs out K' := by
  have e : K = K' := by
    funext msg carry
    exact propext (h msg carry)
  rw [e]

/-- What follows the body's start holds of some of its words. -/
theorem claimPre_elim {rd : Reader} {nsel tabs out : E} {K : (msg carry : E) → Prop} {P : Prop}
    (h : ClaimPre rd nsel tabs out K) (hK : ∀ msg carry, K msg carry → P) : P := by
  -- a lane a step: one long pattern is slow to take apart
  obtain ⟨msg, -, -, y, t1, -, -, t2, -, h⟩ := h
  obtain ⟨r0, a0, a1, a2, -, -, h⟩ := h
  obtain ⟨r1, b0, b1, b2, -, -, h⟩ := h
  obtain ⟨r2, d0, d1, d2, -, -, h⟩ := h
  obtain ⟨r3, e0, e1, e2, -, -, h⟩ := h
  obtain ⟨r4, f0, f1, f2, -, -, h⟩ := h
  obtain ⟨nv, -, -, -, carry, -, hk⟩ := h
  exact hK _ _ hk

/-- **`lean_pcs_claim`'s body, walked to its arm**: its start, then the arm of `nsel`. -/
def ClaimRaw (rd : Reader) (nsel tabs point out : E) (rets : List E) : Prop :=
  ClaimPre rd nsel tabs out fun msg carry ↦
    ∃ i, i ≤ 16 ∧ nsel = ofK (addressOfIndex i) ∧
      ClaimArmRow rd tabs point out msg carry (nsel * word 65536 0) rets i

/-- **`lean_pcs_claim`'s core IR, walked to its arm.** The arms' conditions are `ClaimArmRow` at
their rows by unfolding, one check for the seventeen. -/
theorem lean_pcs_claim_raw (rd : Reader) (nsel tabs point out : E) (rets : List E) :
    coreProgram.Rel rd fn_idx% «lean_pcs_claim» [nsel, tabs, point, out] rets ↔
      ClaimRaw rd nsel tabs point out rets := by
  rw [rel_iff_fnSem (find% «lean_pcs_claim»)]
  vc []
  refine claimPre_congr fun msg carry ↦ Iff.symm ?_
  exact (disjFrom_zero_iff _ 16).symm

/-! ## The arms' words -/

/-- Arm `i`'s words are `lean_pcs_claim_shape`'s at `16 + i`. -/
theorem rowAt_shape {i : ℕ} (hi : i ≤ 16) :
    [rowAt i 0, rowAt i 1, rowAt i 2, rowAt i 3, rowAt i 4, rowAt i 5, rowAt i 6, rowAt i 7] =
      claimShape (16 + i) := by
  have hrow : claimRows.getD i [] = claimShape (16 + i) := by
    rw [claimRows_eq, List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; omega),
      List.getElem_map, List.getElem_range]
  simp only [rowAt, hrow]
  rfl

/-- Arm `i`'s first three words: `g` to the pairs, the parity of the size plus one, `g` to the last
claim cell. -/
theorem rowAt_head {i : ℕ} (hi : i ≤ 16) :
    rowAt i 0 = gen ^ ((16 + i + 1) / 2) ∧ rowAt i 1 = word ((16 + i + 1) % 2) 0 ∧
      rowAt i 2 = gen ^ ((8 + 3 * (16 + i)) / 2) := by
  have h := congrArg (List.take 3) (rowAt_shape hi)
  rw [claimShape_head (by omega)] at h
  simpa only [List.take_succ_cons, List.take_zero, List.cons.injEq, and_true] using h

/-! ## Parity, a range check of a known power, the words at a pointer -/

theorem isInK_parity (n : ℕ) : IsInK (word (n % 2) 0 + 1) :=
  isInK_add (isInK_word _) (by rw [← pow_zero gen]; exact gen_pow_isInK 0)

/-- The parity word of `n + 1` plus one vanishes exactly at an even number. -/
theorem parity_succ_word (n : ℕ) : word ((n + 1) % 2) 0 + 1 = 0 ↔ n % 2 = 0 := by
  rcases Nat.mod_two_eq_zero_or_one (n + 1) with h | h <;> rw [h]
  · rw [word_zero, zero_add]
    exact ⟨fun h1 ↦ absurd h1 one_ne_zero, fun _ ↦ by omega⟩
  · rw [word_one, e_add_self]
    exact ⟨fun _ ↦ by omega, fun _ ↦ rfl⟩

/-- **A range check of `g^p`, `p` below the bound**, holds on a memory image. -/
theorem rangeCheck_gen_iff {rd : Reader} (hr : GrindImage rd) {K p : ℕ} (hK1 : 1 ≤ K)
    (hK : K ≤ 2 ^ 8) (hp : p < K) {b : E} (hb : b = gen ^ (K - 1)) (Q : Prop) :
    (∃ y t1, LoadHolds rd (gen ^ p) 0 t1 ∧ b = gen ^ p * y ∧ ∃ t2, LoadHolds rd y 0 t2 ∧ Q) ↔
      Q := by
  obtain ⟨κ, h8, h32, L, rfl⟩ := hr
  have hK' : K ≤ 2 ^ κ := le_trans hK (Nat.pow_le_pow_right (by norm_num) h8)
  constructor
  · rintro ⟨_, _, _, _, _, _, hq⟩
    exact hq
  · intro hq
    obtain ⟨y, t1, t2, h1, hk, h2⟩ :=
      (rangeCheck_iff h32 L (gen ^ p) hK1 hK').mpr ⟨p, hp, gen_pow_eq_ofK p⟩
    exact ⟨y, t1, h1, by rw [hb, gen_pow_eq_ofK]; exact hk, t2, h2, hq⟩

/-- The `n` words in memory from `p`, zero where there is none. -/
def wordsAt (rd : Reader) (p : E) (n : ℕ) : List E :=
  (List.range n).map fun j ↦ (rd (p.limb 0 * addressOfIndex j)).getD 0

@[simp] theorem length_wordsAt (rd : Reader) (p : E) (n : ℕ) : (wordsAt rd p n).length = n := by
  simp [wordsAt]

/-- Where every word is read, the words at a pointer lie there. -/
theorem readsAt_wordsAt {rd : Reader} {p : E} {n : ℕ} (h : ∀ j < n, ∃ v, LoadHolds rd p j v) :
    ReadsAt rd p (wordsAt rd p n) := by
  intro k hk
  obtain ⟨v, hv⟩ := h k (by simpa using hk)
  have e : (wordsAt rd p n)[k] = v := by
    simp only [wordsAt, List.getElem_map, List.getElem_range, hv.2, Option.getD_some]
  rw [e]
  exact hv

/-! ## The loops -/

/-- The body of the pairs' loop at `x`. -/
def PairsBody (rd : Reader) (tabs el cells carry x : E) : Prop :=
  coreProgram.Rel rd fn_idx% «lean_pcs_pair» [tabs, el * (x * x), cells * (x * x) * x, carry * x] []

/-- The pairs' loop, one step at depth `d + 1`. -/
theorem claim_loop0_sound (rd : Reader) (N tabs el cells carry : E) (d : ℕ) (x : E)
    (h : coreProgram.relN rd (d + 1) fn_idx% «lean_pcs_claim_loop0»
      (x :: [N, tabs, el, cells, carry]) []) :
    PairsBody rd tabs el cells carry x ∧ IsInK (x * gen + N) ∧
      (x * gen + N ≠ 0 → coreProgram.relN rd d fn_idx% «lean_pcs_claim_loop0»
        (x * gen :: [N, tabs, el, cells, carry]) []) := by
  revert h
  rw [relN_succ_iff_fnSem (find% «lean_pcs_claim_loop0»)]
  vc [word_gen]
  simp only [and_true]
  rintro ⟨hp, hK, hn⟩
  exact ⟨relN_le_rel _ d _ _ _ hp, hK, hn⟩

/-- The pairs' loop, one step back. -/
theorem claim_loop0_complete (rd : Reader) (N tabs el cells carry : E) (x : E)
    (hB : PairsBody rd tabs el cells carry x) (hK : IsInK (x * gen + N))
    (hnext : x * gen + N ≠ 0 → coreProgram.Rel rd fn_idx% «lean_pcs_claim_loop0»
      (x * gen :: [N, tabs, el, cells, carry]) []) :
    coreProgram.Rel rd fn_idx% «lean_pcs_claim_loop0» (x :: [N, tabs, el, cells, carry]) [] := by
  rw [rel_iff_fnSem (find% «lean_pcs_claim_loop0»)]
  vc [word_gen]
  simp only [and_true]
  exact ⟨hB, hK, hnext⟩

/-- **A pair's loads**, at the offsets of pair `j`. -/
theorem pairOut_shift (rd : Reader) (el cells carry : E) (j : ℕ) (x x' c : E) :
    PairOut rd (el * gen ^ (2 * j)) (cells * gen ^ (3 * j)) (carry * gen ^ j) x x' c ↔
      LoadHolds rd el (2 * j) x ∧ LoadHolds rd el (2 * j + 1) x' ∧ LoadHolds rd carry j c ∧
        LoadHolds rd cells (2 + 3 * j) (c + word 0 1 * word (2 ^ 16 * pNat x) 0) ∧
        LoadHolds rd cells (3 + 3 * j) (Sig.cellOf (qNat x) (rNat x)) ∧
        LoadHolds rd cells (4 + 3 * j) (Sig.cellOf (sNat x + 2 ^ 16 * pNat x') (qNat x')) ∧
        LoadHolds rd carry (j + 1) (Sig.cellOf (rNat x') (sNat x')) := by
  simp only [PairOut, loadHolds_mul_gen_pow, Nat.add_zero, Nat.add_comm (3 * j)]

/-- The pairs' loop's body at `g^j` lays out pair `j`. -/
theorem pairsBody_gen_pow {rd : Reader} (hr : GrindImage rd) {tabs : E} (ht : WinTabs rd tabs)
    (el cells carry : E) (j : ℕ) :
    PairsBody rd tabs el cells carry (gen ^ j) ↔
      ∃ x x' c,
          PairOut rd (el * gen ^ (2 * j)) (cells * gen ^ (3 * j)) (carry * gen ^ j) x x' c := by
  have e2 : gen ^ j * gen ^ j = gen ^ (2 * j) := by rw [← pow_add, two_mul]
  have e3 : cells * (gen ^ j * gen ^ j) * gen ^ j = cells * gen ^ (3 * j) := by
    rw [e2, mul_assoc, ← pow_add, show 2 * j + j = 3 * j by ring]
  rw [PairsBody, e3, e2, lean_pcs_pair_holds hr ht, MeaningLeanPcsPair]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨rfl, h⟩⟩

/-! ## The tail -/

/-- **The record's cells after the value's**: the seed's three cells and the hash's five lanes,
from the hashes' words. -/
def TailOut (rd : Reader) (out : E) (h01 h23 h45 s01 s23 s45 : E) : Prop :=
  LoadHolds rd out 6 s01 ∧ LoadHolds rd out 7 s23 ∧
    LoadHolds rd out 8 (ofK (s45.limb 0)) ∧ LoadHolds rd out 9 (ofK (h01.limb 0)) ∧
    LoadHolds rd out 10 (ofK (h01.limb 1)) ∧ LoadHolds rd out 11 (ofK (h23.limb 0)) ∧
    LoadHolds rd out 12 (ofK (h23.limb 1)) ∧ LoadHolds rd out 13 (ofK (h45.limb 0))

/-- **The tail of `lean_pcs_claim`**: the two hashes' relations, their words' top limbs zero and the
record's cells. -/
theorem claimTail_iff {rd : Reader} {out msg kp ks sp ss pad : E} {rets : List E} :
    ClaimTail rd out msg kp ks sp ss pad rets ↔
      rets = [] ∧ ∃ h01 h23 h45 s01 s23 s45,
        coreProgram.Rel rd fn_idx% «lean_pcs_shake» [msg, kp, ks, pad] [h01, h23, h45] ∧
        coreProgram.Rel rd fn_idx% «lean_pcs_shake» [msg * word 4 0, sp, ss, pad] [s01, s23, s45] ∧
        (h01.limb 2 = 0 ∧ h23.limb 2 = 0 ∧ h45.limb 2 = 0 ∧ s45.limb 2 = 0) ∧
        TailOut rd out h01 h23 h45 s01 s23 s45 := by
  simp only [ClaimTail, TailOut, word_y_inv]
  constructor
  · rintro ⟨h01, h23, h45, hk, s01, s23, s45, hs, s4, hs4, hs4', ho6, ho7, ho8, h0, hh0, hh0', h2,
      hh2, hh2', h4, hh4, hh4', ho9, ho10, ho11, ho12, ho13, rfl⟩
    obtain ⟨zs, rfl⟩ := (split_iff s45 s4).mp ⟨hs4, hs4'⟩
    obtain ⟨z0, rfl⟩ := (split_iff h01 h0).mp ⟨hh0, hh0'⟩
    obtain ⟨z2, rfl⟩ := (split_iff h23 h2).mp ⟨hh2, hh2'⟩
    obtain ⟨z4, rfl⟩ := (split_iff h45 h4).mp ⟨hh4, hh4'⟩
    rw [split_hi z0] at ho10
    rw [split_hi z2] at ho12
    exact ⟨rfl, h01, h23, h45, s01, s23, s45, hk, hs, ⟨z0, z2, z4, zs⟩,
      ⟨ho6, ho7, ho8, ho9, ho10, ho11, ho12, ho13⟩⟩
  · rintro ⟨rfl, h01, h23, h45, s01, s23, s45, hk, hs, ⟨z0, z2, z4, zs⟩,
      ⟨ho6, ho7, ho8, ho9, ho10, ho11, ho12, ho13⟩⟩
    have ks := (split_iff s45 _).mpr ⟨zs, rfl⟩
    have k0 := (split_iff h01 _).mpr ⟨z0, rfl⟩
    have k2 := (split_iff h23 _).mpr ⟨z2, rfl⟩
    have k4 := (split_iff h45 _).mpr ⟨z4, rfl⟩
    refine ⟨h01, h23, h45, hk, s01, s23, s45, hs, _, ks.1, ks.2, ho6, ho7, ho8, _, k0.1, k0.2, _,
      k2.1, k2.2, _, k4.1, k4.2, ho9, ?_, ho11, ?_, ho13, rfl⟩
    · rw [split_hi z0]
      exact ho10
    · rw [split_hi z2]
      exact ho12

/-- The tail returns nothing. -/
theorem claimTail_rets {rd : Reader} {out msg kp ks sp ss pad : E} {rets : List E}
    (h : ClaimTail rd out msg kp ks sp ss pad rets) : rets = [] := by
  obtain ⟨h01, h23, h45, -, s01, s23, s45, -, s4, -, -, -, -, -, h0, -, -, h2, -, -, h4, -, -, -,
    -, -, -, -, rfl⟩ := h
  rfl

/-! ## An arm -/

/-- The last element's loads, for an even number of variables, at their offsets. -/
theorem oddValueOut_shift (rd : Reader) (el carry msg : E) (a b c : ℕ) (x cc : E) :
    OddValueOut rd (el * gen ^ a) (carry * gen ^ b) (msg * gen ^ c) x cc ↔
      LoadHolds rd el a x ∧ LoadHolds rd carry b cc ∧
        LoadHolds rd msg c (cc + word 0 1 * word (2 ^ 16 * pNat x) 0) ∧
        LoadHolds rd msg (c + 1) (Sig.cellOf (qNat x) (rNat x)) ∧
        LoadHolds rd msg (c + 2) (word (sNat x) 0) := by
  simp only [OddValueOut, loadHolds_mul_gen_pow, Nat.add_zero]

/-- **Arm `i` of `lean_pcs_claim`**, at `ng = g^n`, `n = 16 + i`: the pairs laid out, their elements
at `point`, the last cells and the record's value by parity, and the tail. -/
theorem claimArm_iff {rd : Reader} (hr : GrindImage rd) {tabs : E} (ht : WinTabs rd tabs)
    {point out msg carry : E} {rets : List E} {i : ℕ} (hi : i ≤ 16) :
    ClaimArmRow rd tabs point out msg carry (gen ^ (16 + i)) rets i ↔
      (∀ j < (16 + i + 1) / 2, ∃ x x' c, PairOut rd (point * gen ^ (2 * j))
          (msg * gen ^ 2 * gen ^ (3 * j)) (carry * gen ^ j) x x' c) ∧
        ((16 + i) % 2 = 0 → ∃ x c, OddValueOut rd (out * gen ^ 5)
          (carry * gen ^ ((16 + i + 1) / 2)) (msg * gen ^ ((8 + 3 * (16 + i)) / 2)) x c) ∧
        ((16 + i) % 2 = 1 → ∃ v, LoadHolds rd carry ((16 + i + 1) / 2) v ∧
          LoadHolds rd msg ((8 + 3 * (16 + i)) / 2 + 2) v ∧
          ∃ xv, LoadHolds rd point (16 + i) xv ∧ LoadHolds rd out 5 xv) ∧
        ClaimTail rd out msg (rowAt i 3) (rowAt i 4) (rowAt i 5) (rowAt i 6) (rowAt i 7) rets := by
  obtain ⟨e0, e1, e2⟩ := rowAt_head hi
  have hn32 : 16 + i ≤ 32 := by omega
  generalize 16 + i = n at e0 e1 e2 hn32 ⊢
  have hp : (n + 1) / 2 < ordG := by
    unfold ordG
    omega
  have h4 : word 4 0 = gen ^ 2 := word_two_pow (a := 2) (by norm_num)
  have hloop := guarded_loop_rel_iff (B := PairsBody rd tabs point (msg * gen ^ 2) carry)
    (claim_loop0_sound rd (gen ^ ((n + 1) / 2)) tabs point (msg * gen ^ 2) carry)
    (claim_loop0_complete rd (gen ^ ((n + 1) / 2)) tabs point (msg * gen ^ 2) carry)
  have hbound : word 65536 0 = gen ^ (17 - 1) := word_two_pow (a := 16) (by norm_num)
  have h32 : word 32 0 = gen ^ 5 := word_two_pow (a := 5) (by norm_num)
  have hodd : coreProgram.Rel rd fn_idx% «lean_pcs_odd_value»
      [tabs, out * gen ^ 5, carry * gen ^ ((n + 1) / 2), msg * gen ^ ((8 + 3 * n) / 2)] [] ↔
      ∃ x c, OddValueOut rd (out * gen ^ 5) (carry * gen ^ ((n + 1) / 2))
        (msg * gen ^ ((8 + 3 * n) / 2)) x c := by
    rw [lean_pcs_odd_value_holds hr ht, MeaningLeanPcsOddValue]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨rfl, h⟩⟩
  rw [ClaimArmRow, ClaimArm, e0, e1, e2,
    rangeCheck_gen_iff hr (K := 17) (by norm_num) (by norm_num) (by omega) hbound]
  simp only [word_one, h4, h32, ne_eq, parity_succ_word, hodd, loadHolds_mul_gen_pow, Nat.add_zero]
  constructor
  · rintro ⟨hK, hrun, -, ho, he⟩
    obtain ⟨m, hm, hN, hall⟩ := hloop.mp ⟨hK, hrun⟩
    obtain rfl := gen_pow_inj hp hm hN
    refine ⟨fun j hj ↦ (pairsBody_gen_pow hr ht point _ carry j).mp (hall j hj),
      fun h0 ↦ (ho h0).1, fun h1 ↦ ?_, ?_⟩
    · obtain ⟨v, hv1, hv2, xv, hx1, hx2, -⟩ := he (by omega)
      exact ⟨v, hv1, hv2, xv, hx1, hx2⟩
    · rcases Nat.mod_two_eq_zero_or_one n with h | h
      · exact (ho h).2
      · obtain ⟨v, -, -, xv, -, -, hT⟩ := he (by omega)
        exact hT
  · rintro ⟨hpairs, ho, he, hT⟩
    obtain ⟨hK, hrun⟩ := hloop.mpr ⟨(n + 1) / 2, hp, rfl,
      fun j hj ↦ (pairsBody_gen_pow hr ht point _ carry j).mpr (hpairs j hj)⟩
    refine ⟨hK, hrun, isInK_parity (n + 1), fun h0 ↦ ⟨ho h0, hT⟩, fun h1 ↦ ?_⟩
    obtain ⟨v, hv1, hv2, xv, hx1, hx2⟩ := he (by omega)
    exact ⟨v, hv1, hv2, xv, hx1, hx2, hT⟩

/-- An arm and what follows it return nothing. -/
theorem claimArm_rets {rd : Reader} {tabs point out msg carry ng pairs odd endg kp ks sp ss pad : E}
    {rets : List E}
    (h : ClaimArm rd tabs point out msg carry ng pairs odd endg kp ks sp ss pad rets) :
    rets = [] := by
  obtain ⟨y, t1, -, -, t2, -, -, -, -, ho, he⟩ := h
  by_cases hz : odd + word 1 0 = 0
  · exact claimTail_rets (ho hz).2
  · obtain ⟨v, -, -, xv, -, -, hT⟩ := he hz
    exact claimTail_rets hT

/-- **`lean_pcs_claim` returns nothing.** -/
theorem claimRaw_rets {rd : Reader} {nsel tabs point out : E} {rets : List E}
    (h : ClaimRaw rd nsel tabs point out rets) : rets = [] :=
  claimPre_elim h fun _ _ ⟨_, _, _, harm⟩ ↦ claimArm_rets harm

/-! ## The layout: the pairs' loads are the claim's cells -/

/-- The cells of digits lie at a pointer exactly when each cell is loaded there. -/
theorem readsAt_cellsOfDigits {rd : Reader} {cells : E} {D : List ℕ} {len : ℕ} :
    ReadsAt rd cells (cellsOfDigits D len) ↔ ∀ c < len, LoadHolds rd cells c (cellAt D c) := by
  constructor
  · intro h c hc
    have := h c (by rw [length_cellsOfDigits]; exact hc)
    rw [getElem_cellsOfDigits'] at this
    exact this
  · intro h c hc
    rw [getElem_cellsOfDigits']
    exact h c (by rw [length_cellsOfDigits] at hc; exact hc)

/-- The carries lie at a pointer exactly when each is loaded there. -/
theorem readsAt_carryCells {rd : Reader} {carry : E} {D : List ℕ} {p : ℕ} :
    ReadsAt rd carry (carryCells D p) ↔ ∀ j ≤ p, LoadHolds rd carry j (carryCell D j) := by
  constructor
  · intro h j hj
    have := h j (by rw [length_carryCells]; omega)
    rw [getElem_carryCells] at this
    exact this
  · intro h j hj
    rw [getElem_carryCells]
    exact h j (by rw [length_carryCells] at hj; omega)

/-- A word of a list whose first `m` lie at a pointer, below `m`, is loaded there. -/
theorem loadHolds_of_take {rd : Reader} {p : E} {xs : List E} {m : ℕ}
    (h : ReadsAt rd p (xs.take m)) (k : ℕ) (hk : k < xs.length) (hm : k < m) :
    LoadHolds rd p k xs[k] := by
  have h' := h k (by rw [List.length_take]; omega)
  rw [List.getElem_take] at h'
  exact h'

section Layout

variable {rd : Reader} {r0 r1 r2 r3 r4 : ℕ} (h0 : r0 < 2 ^ 64) (h1 : r1 < 2 ^ 64)
  (h2 : r2 < 2 ^ 64) (h3 : r3 < 2 ^ 64) (h4 : r4 < 2 ^ 64) (n : ℕ) (xs : List E)
  {el cells carry : E} {p : ℕ}
  (hel : ∀ k (hk : k < xs.length), k < 2 * p → LoadHolds rd el k xs[k])

include h0 h1 h2 h3 h4 hel

/-- **The pairs' loads**, from the first carry, the pairs' `2 p` elements at `el`: every carry is
the claim's, and every pair's three cells are the claim's. -/
theorem pairs_layout (hlen : 2 * p ≤ xs.length) :
    (LoadHolds rd carry 0 (carryCell (claimDigits n [r0, r1, r2, r3, r4] xs) 0) ∧
      ∀ j < p, ∃ x x' c, PairOut rd (el * gen ^ (2 * j)) (cells * gen ^ (3 * j))
        (carry * gen ^ j) x x' c) ↔
      (∀ j ≤ p, LoadHolds rd carry j (carryCell (claimDigits n [r0, r1, r2, r3, r4] xs) j)) ∧
        ∀ j < p,
          LoadHolds rd cells (2 + 3 * j)
              (cellAt (claimDigits n [r0, r1, r2, r3, r4] xs) (2 + 3 * j)) ∧
          LoadHolds rd cells (3 + 3 * j)
              (cellAt (claimDigits n [r0, r1, r2, r3, r4] xs) (3 + 3 * j)) ∧
          LoadHolds rd cells (4 + 3 * j)
              (cellAt (claimDigits n [r0, r1, r2, r3, r4] xs) (4 + 3 * j)) := by
  constructor
  · rintro ⟨hc0, hpairs⟩
    -- a pair's loads, its elements named
    have hpair : ∀ j (hj : j < p), ∃ c, LoadHolds rd carry j c ∧
        LoadHolds rd cells (2 + 3 * j)
          (c + word 0 1 * word (2 ^ 16 * pNat (xs[2 * j]'(by omega))) 0) ∧
        LoadHolds rd cells (3 + 3 * j)
            (cellAt (claimDigits n [r0, r1, r2, r3, r4] xs) (3 + 3 * j)) ∧
        LoadHolds rd cells (4 + 3 * j)
            (cellAt (claimDigits n [r0, r1, r2, r3, r4] xs) (4 + 3 * j)) ∧
        LoadHolds rd carry (j + 1) (carryCell (claimDigits n [r0, r1, r2, r3, r4] xs) (j + 1)) := by
      intro j hj
      obtain ⟨x, x', c, hp⟩ := hpairs j hj
      obtain ⟨hx0, hx1, hcc, g2, g3, g4, g5⟩ := (pairOut_shift rd el cells carry j x x' c).mp hp
      obtain rfl := loadHolds_unique hx0 (hel (2 * j) (by omega) (by omega))
      obtain rfl := loadHolds_unique hx1 (hel (2 * j + 1) (by omega) (by omega))
      obtain ⟨-, p2, p3, p4⟩ := pair_cells h0 h1 h2 h3 h4 n xs (j := j) (by omega)
      rw [p2] at g3
      rw [p3] at g4
      rw [p4] at g5
      exact ⟨c, hcc, g2, g3, g4, g5⟩
    have hcar : ∀ j, j ≤ p →
        LoadHolds rd carry j (carryCell (claimDigits n [r0, r1, r2, r3, r4] xs) j) := by
      intro j
      induction j with
      | zero => exact fun _ ↦ hc0
      | succ j _ =>
        intro hj
        obtain ⟨_, _, _, _, _, g5⟩ := hpair j (by omega)
        exact g5
    refine ⟨hcar, fun j hj ↦ ?_⟩
    obtain ⟨c, hcc, g2, g3, g4, -⟩ := hpair j hj
    obtain rfl := loadHolds_unique hcc (hcar j (by omega))
    rw [(pair_cells h0 h1 h2 h3 h4 n xs (j := j) (by omega)).1] at g2
    exact ⟨g2, g3, g4⟩
  · rintro ⟨hcar, hcells⟩
    refine ⟨hcar 0 (Nat.zero_le _), fun j hj ↦ ?_⟩
    obtain ⟨p1, p2, p3, p4⟩ := pair_cells h0 h1 h2 h3 h4 n xs (j := j) (by omega)
    obtain ⟨g2, g3, g4⟩ := hcells j hj
    refine ⟨xs[2 * j]'(by omega), xs[2 * j + 1]'(by omega), _,
      (pairOut_shift rd el cells carry j _ _ _).mpr
        ⟨hel _ _ (by omega), hel _ _ (by omega), hcar j (by omega), ?_, ?_, ?_, ?_⟩⟩
    · rw [p1]
      exact g2
    · rw [p2]
      exact g3
    · rw [p3]
      exact g4
    · rw [p4]
      exact hcar (j + 1) hj

/-- **The layout of a claim of an odd number of variables**: the first two cells, the first
carry, the pairs and the last carry copied to the last cell are the claim's cells and carries. -/
theorem even_layout (hp : 2 * p = xs.length) (hpos : 0 < p) :
    (LoadHolds rd cells 0 (cellAt (claimDigits n [r0, r1, r2, r3, r4] xs) 0) ∧
      LoadHolds rd cells 1 (cellAt (claimDigits n [r0, r1, r2, r3, r4] xs) 1) ∧
      LoadHolds rd carry 0 (carryCell (claimDigits n [r0, r1, r2, r3, r4] xs) 0) ∧
      (∀ j < p, ∃ x x' c, PairOut rd (el * gen ^ (2 * j)) (cells * gen ^ (3 * j))
        (carry * gen ^ j) x x' c) ∧
      ∃ v, LoadHolds rd carry p v ∧ LoadHolds rd cells (2 + 3 * p) v) ↔
      ReadsAt rd cells (cellsOfDigits (claimDigits n [r0, r1, r2, r3, r4] xs) (3 + 3 * p)) ∧
        ReadsAt rd carry (carryCells (claimDigits n [r0, r1, r2, r3, r4] xs) p) := by
  have hpl := pairs_layout h0 h1 h2 h3 h4 n xs hel (cells := cells) (carry := carry) (p := p)
    (by omega)
  have hlast := even_cell h4 n xs (r0 := r0) (r1 := r1) (r2 := r2) (r3 := r3) hp hpos
  rw [readsAt_cellsOfDigits, readsAt_carryCells]
  constructor
  · rintro ⟨g0, g1, gc, gp, v, gv1, gv2⟩
    obtain ⟨hcar, hcells⟩ := hpl.mp ⟨gc, gp⟩
    obtain rfl := loadHolds_unique gv1 (hcar p le_rfl)
    rw [hlast] at gv2
    refine ⟨fun c hc ↦ ?_, hcar⟩
    obtain rfl | rfl | rfl | ⟨j, hj, rfl | rfl | rfl⟩ : c = 0 ∨ c = 1 ∨ c = 2 + 3 * p ∨
        ∃ j < p, c = 2 + 3 * j ∨ c = 3 + 3 * j ∨ c = 4 + 3 * j := by
      rcases Nat.lt_or_ge c 2 with h | h
      · omega
      · rcases Nat.lt_or_ge ((c - 2) / 3) p with hj | hj
        · exact Or.inr (Or.inr (Or.inr ⟨(c - 2) / 3, hj, by omega⟩))
        · omega
    · exact g0
    · exact g1
    · exact gv2
    · exact (hcells j hj).1
    · exact (hcells j hj).2.1
    · exact (hcells j hj).2.2
  · rintro ⟨hc, hcar⟩
    refine ⟨hc 0 (by omega), hc 1 (by omega), hcar 0 (Nat.zero_le _),
      (hpl.mpr ⟨hcar, fun j hj ↦ ⟨hc _ (by omega), hc _ (by omega), hc _ (by omega)⟩⟩).2,
      _, hcar p le_rfl, ?_⟩
    rw [hlast]
    exact hc _ (by omega)

/-- **The layout of a claim of an even number of variables**, its last element loaded at `dst`: the
first two cells, the first carry, the pairs and the last element's three cells are the claim's
cells and carries. -/
theorem odd_layout {dst : E} {d : ℕ} (hp : 2 * p + 1 = xs.length)
    (hv : LoadHolds rd dst d (xs.getD (2 * p) 0)) :
    (LoadHolds rd cells 0 (cellAt (claimDigits n [r0, r1, r2, r3, r4] xs) 0) ∧
      LoadHolds rd cells 1 (cellAt (claimDigits n [r0, r1, r2, r3, r4] xs) 1) ∧
      LoadHolds rd carry 0 (carryCell (claimDigits n [r0, r1, r2, r3, r4] xs) 0) ∧
      (∀ j < p, ∃ x x' c, PairOut rd (el * gen ^ (2 * j)) (cells * gen ^ (3 * j))
        (carry * gen ^ j) x x' c) ∧
      ∃ x c, LoadHolds rd dst d x ∧ LoadHolds rd carry p c ∧
        LoadHolds rd cells (2 + 3 * p) (c + word 0 1 * word (2 ^ 16 * pNat x) 0) ∧
        LoadHolds rd cells (3 + 3 * p) (Sig.cellOf (qNat x) (rNat x)) ∧
        LoadHolds rd cells (4 + 3 * p) (word (sNat x) 0)) ↔
      ReadsAt rd cells (cellsOfDigits (claimDigits n [r0, r1, r2, r3, r4] xs) (5 + 3 * p)) ∧
        ReadsAt rd carry (carryCells (claimDigits n [r0, r1, r2, r3, r4] xs) p) := by
  have hpl := pairs_layout h0 h1 h2 h3 h4 n xs hel (cells := cells) (carry := carry) (p := p)
    (by omega)
  obtain ⟨q1, q2, q3⟩ := odd_cells h0 h1 h2 h3 h4 n xs hp
  rw [List.getD_eq_getElem _ _ (by omega : 2 * p < xs.length)] at hv
  rw [readsAt_cellsOfDigits, readsAt_carryCells]
  constructor
  · rintro ⟨g0, g1, gc, gp, x, c, gx, gv, t0, t1, t2⟩
    obtain ⟨hcar, hcells⟩ := hpl.mp ⟨gc, gp⟩
    obtain rfl := loadHolds_unique gx hv
    obtain rfl := loadHolds_unique gv (hcar p le_rfl)
    rw [q1] at t0
    rw [q2] at t1
    rw [q3] at t2
    refine ⟨fun c hc ↦ ?_, hcar⟩
    obtain rfl | rfl | rfl | rfl | rfl | ⟨j, hj, rfl | rfl | rfl⟩ : c = 0 ∨ c = 1 ∨
        c = 2 + 3 * p ∨ c = 3 + 3 * p ∨ c = 4 + 3 * p ∨
        ∃ j < p, c = 2 + 3 * j ∨ c = 3 + 3 * j ∨ c = 4 + 3 * j := by
      rcases Nat.lt_or_ge c 2 with h | h
      · omega
      · rcases Nat.lt_or_ge ((c - 2) / 3) p with hj | hj
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(c - 2) / 3, hj, by omega⟩))))
        · omega
    · exact g0
    · exact g1
    · exact t0
    · exact t1
    · exact t2
    · exact (hcells j hj).1
    · exact (hcells j hj).2.1
    · exact (hcells j hj).2.2
  · rintro ⟨hc, hcar⟩
    refine ⟨hc 0 (by omega), hc 1 (by omega), hcar 0 (Nat.zero_le _),
      (hpl.mpr ⟨hcar, fun j hj ↦ ⟨hc _ (by omega), hc _ (by omega), hc _ (by omega)⟩⟩).2,
      xs[2 * p]'(by omega), _, hv, hcar p le_rfl, ?_, ?_, ?_⟩
    · rw [q1]
      exact hc _ (by omega)
    · rw [q2]
      exact hc _ (by omega)
    · rw [q3]
      exact hc _ (by omega)

end Layout

/-- **The layout of a claim of `n` variables**, the elements its pairs pop at `el` and, at an even
size, its value at the record's cell: the first two cells, the first carry, the pairs and the last
cells by parity are the claim's cells at `msg`'s third cell on, and its carries. -/
theorem layout_iff {rd : Reader} {r0 r1 r2 r3 r4 : ℕ} (h0 : r0 < 2 ^ 64) (h1 : r1 < 2 ^ 64)
    (h2 : r2 < 2 ^ 64) (h3 : r3 < 2 ^ 64) (h4 : r4 < 2 ^ 64) (n : ℕ) (xs : List E)
    (hxs : xs.length = n + 1) {el msg carry out : E}
    (hel : ReadsAt rd el (xs.take (2 * ((n + 1) / 2))))
    (hv : n % 2 = 0 → LoadHolds rd out 5 (xs.getD n 0)) :
    (LoadHolds rd msg 2 (cellAt (claimDigits n [r0, r1, r2, r3, r4] xs) 0) ∧
      LoadHolds rd msg 3 (cellAt (claimDigits n [r0, r1, r2, r3, r4] xs) 1) ∧
      LoadHolds rd carry 0 (carryCell (claimDigits n [r0, r1, r2, r3, r4] xs) 0) ∧
      (∀ j < (n + 1) / 2, ∃ x x' c, PairOut rd (el * gen ^ (2 * j))
        (msg * gen ^ 2 * gen ^ (3 * j)) (carry * gen ^ j) x x' c) ∧
      (n % 2 = 0 → ∃ x c, OddValueOut rd (out * gen ^ 5) (carry * gen ^ ((n + 1) / 2))
        (msg * gen ^ ((8 + 3 * n) / 2)) x c) ∧
      (n % 2 = 1 → ∃ v, LoadHolds rd carry ((n + 1) / 2) v ∧
        LoadHolds rd msg ((8 + 3 * n) / 2 + 2) v)) ↔
      ReadsAt rd (msg * gen ^ 2)
          (cellsOfDigits (claimDigits n [r0, r1, r2, r3, r4] xs) ((8 + 3 * n) / 2 + 1)) ∧
        ReadsAt rd carry (carryCells (claimDigits n [r0, r1, r2, r3, r4] xs) ((n + 1) / 2)) := by
  have hm : ∀ (k : ℕ) (v : E), LoadHolds rd (msg * gen ^ 2) k v ↔ LoadHolds rd msg (2 + k) v :=
    fun k v ↦ loadHolds_mul_gen_pow rd msg 2 k v
  have hel' : ∀ k (hk : k < xs.length), k < 2 * ((n + 1) / 2) → LoadHolds rd el k xs[k] :=
    loadHolds_of_take hel
  rcases Nat.mod_two_eq_zero_or_one n with hpar | hpar
  · -- an even number of variables: an odd number of elements
    have hlay := odd_layout h0 h1 h2 h3 h4 n xs hel' (cells := msg * gen ^ 2) (carry := carry)
      (dst := out) (d := 5) (by omega)
      (by rw [show 2 * ((n + 1) / 2) = n by omega]; exact hv hpar)
    rw [show 5 + 3 * ((n + 1) / 2) = (8 + 3 * n) / 2 + 1 by omega] at hlay
    rw [← hlay]
    simp only [hm]
    rw [show 2 + (2 + 3 * ((n + 1) / 2)) = (8 + 3 * n) / 2 by omega,
      show 2 + (3 + 3 * ((n + 1) / 2)) = (8 + 3 * n) / 2 + 1 by omega,
      show 2 + (4 + 3 * ((n + 1) / 2)) = (8 + 3 * n) / 2 + 2 by omega]
    simp only [oddValueOut_shift]
    constructor
    · rintro ⟨g0, g1, gc, gp, go, -⟩
      exact ⟨g0, g1, gc, gp, go hpar⟩
    · rintro ⟨g0, g1, gc, gp, go⟩
      exact ⟨g0, g1, gc, gp, fun _ ↦ go, fun h ↦ absurd h (by omega)⟩
  · -- an odd number of variables: an even number of elements
    have hlay := even_layout h0 h1 h2 h3 h4 n xs hel' (cells := msg * gen ^ 2) (carry := carry)
      (by omega) (by omega)
    rw [show 3 + 3 * ((n + 1) / 2) = (8 + 3 * n) / 2 + 1 by omega] at hlay
    rw [← hlay]
    simp only [hm]
    rw [show 2 + (2 + 3 * ((n + 1) / 2)) = (8 + 3 * n) / 2 + 2 by omega]
    constructor
    · rintro ⟨g0, g1, gc, gp, -, ge⟩
      exact ⟨g0, g1, gc, gp, ge hpar⟩
    · rintro ⟨g0, g1, gc, gp, ge⟩
      exact ⟨g0, g1, gc, gp, fun h ↦ absurd h (by omega), fun _ ↦ ge⟩

/-! ## The claim, walked -/

/-- **A claim record's cells** from the root's lanes, the value and the hashes' words: the root's
five lanes, the value, the seed's three cells and the hash's five lanes. -/
def claimOutCells (rs : List ℕ) (xv h01 h23 h45 s01 s23 s45 : E) : List E :=
  rs.map (word · 0) ++ [xv, s01, s23, ofK (s45.limb 0), ofK (h01.limb 0), ofK (h01.limb 1),
    ofK (h23.limb 0), ofK (h23.limb 1), ofK (h45.limb 0)]

/-- **What `lean_pcs_claim` establishes of a claim of `2^n` words**, before its hashes are read: the
root's lanes `rs`, the elements `xs`, the message cells at `msg`, the two hashes' relations on them,
the record at `out`, and at `point` the elements the pairs pop: the point, then the value at an odd
size. -/
structure ClaimWalk (rd : Reader) (n : ℕ) (point out : E) (rs : List ℕ) (xs : List E)
    (msg h01 h23 h45 s01 s23 s45 : E) : Prop where
  rs_length : rs.length = 5
  rs_lt : ∀ r ∈ rs, r < 2 ^ 64
  xs_length : xs.length = n + 1
  tag0 : LoadHolds rd msg 0 claimTag0
  tag1 : LoadHolds rd msg 1 claimTag1
  cells : ReadsAt rd (msg * gen ^ 2)
    (cellsOfDigits (claimDigits n rs xs) ((8 + 3 * n) / 2 + 1))
  carry : ∃ carry, ReadsAt rd carry (carryCells (claimDigits n rs xs) ((n + 1) / 2))
  hash : coreProgram.Rel rd fn_idx% «lean_pcs_shake»
    [msg, (claimShape n).getD 3 0, (claimShape n).getD 4 0, (claimShape n).getD 7 0]
    [h01, h23, h45]
  seed : coreProgram.Rel rd fn_idx% «lean_pcs_shake»
    [msg * gen ^ 2, (claimShape n).getD 5 0, (claimShape n).getD 6 0, (claimShape n).getD 7 0]
    [s01, s23, s45]
  top : h01.limb 2 = 0 ∧ h23.limb 2 = 0 ∧ h45.limb 2 = 0 ∧ s45.limb 2 = 0
  out : ReadsAt rd out (claimOutCells rs (xs.getD n 0) h01 h23 h45 s01 s23 s45)
  point : ReadsAt rd point (xs.take (2 * ((n + 1) / 2)))

/-- The record's fourteen cells lie at `out` exactly when each is loaded there. -/
theorem readsAt_claimOut {rd : Reader} {out : E} {R0 R1 R2 R3 R4 : ℕ}
    {xv h01 h23 h45 s01 s23 s45 : E} :
    ReadsAt rd out (claimOutCells [R0, R1, R2, R3, R4] xv h01 h23 h45 s01 s23 s45) ↔
      LoadHolds rd out 0 (word R0 0) ∧ LoadHolds rd out 1 (word R1 0) ∧
        LoadHolds rd out 2 (word R2 0) ∧ LoadHolds rd out 3 (word R3 0) ∧
        LoadHolds rd out 4 (word R4 0) ∧ LoadHolds rd out 5 xv ∧
        LoadHolds rd out 6 s01 ∧ LoadHolds rd out 7 s23 ∧ LoadHolds rd out 8 (ofK (s45.limb 0)) ∧
        LoadHolds rd out 9 (ofK (h01.limb 0)) ∧ LoadHolds rd out 10 (ofK (h01.limb 1)) ∧
        LoadHolds rd out 11 (ofK (h23.limb 0)) ∧ LoadHolds rd out 12 (ofK (h23.limb 1)) ∧
        LoadHolds rd out 13 (ofK (h45.limb 0)) := by
  have hl : (claimOutCells [R0, R1, R2, R3, R4] xv h01 h23 h45 s01 s23 s45).length = 14 := rfl
  constructor
  · intro h
    exact ⟨h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega),
      h 5 (by omega), h 6 (by omega), h 7 (by omega), h 8 (by omega), h 9 (by omega),
      h 10 (by omega), h 11 (by omega), h 12 (by omega), h 13 (by omega)⟩
  · rintro ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13⟩ k hk
    rw [hl] at hk
    interval_cases k
    exacts [g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13]

/-- Arm `i`'s word `k` is `lean_pcs_claim_shape`'s. -/
theorem rowAt_eq {i : ℕ} (hi : i ≤ 16) (k : ℕ) : rowAt i k = (claimShape (16 + i)).getD k 0 := by
  have hrow : claimRows.getD i [] = claimShape (16 + i) := by
    rw [claimRows_eq, List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; omega),
      List.getElem_map, List.getElem_range]
  rw [rowAt, hrow]

/-- **The walked body is the walked claim**, on a memory image and the window table. -/
theorem claimRaw_iff {rd : Reader} (hr : GrindImage rd) {tabs : E} (ht : WinTabs rd tabs)
    (nsel point out : E) (rets : List E) :
    ClaimRaw rd nsel tabs point out rets ↔
      rets = [] ∧ ∃ i, i ≤ 16 ∧ nsel = gen ^ i ∧ ∃ rs xs msg h01 h23 h45 s01 s23 s45,
        ClaimWalk rd (16 + i) point out rs xs msg h01 h23 h45 s01 s23 s45 := by
  have h16 : word 65536 0 = gen ^ 16 := word_two_pow (a := 16) (by norm_num)
  have h4 : word 4 0 = gen ^ 2 := word_two_pow (a := 2) (by norm_num)
  have hnv : ∀ {n : ℕ} (v : E), n ≤ 32 →
      (LoadHolds rd (tabs * gen ^ n) 0 v ↔ v = word n 0) := fun {n} v hn ↦ by
    rw [loadHolds_mul_gen_pow, Nat.add_zero, word_eOfNat]
    have ht' := ht n (lt_of_le_of_lt hn (by decide))
    exact ⟨fun h ↦ loadHolds_unique h ht', fun h ↦ h ▸ ht'⟩
  constructor
  · intro h
    obtain ⟨msg, hm0, hm1, -, -, -, -, -, -, h⟩ := h
    obtain ⟨r0, a0, a1, a2, hl0, ho0, h⟩ := h
    obtain ⟨r1, b0, b1, b2, hl1, ho1, h⟩ := h
    obtain ⟨r2, d0, d1, d2, hl2, ho2, h⟩ := h
    obtain ⟨r3, e0, e1, e2, hl3, ho3, h⟩ := h
    obtain ⟨r4, f0, f1, f2, hl4, ho4, h⟩ := h
    obtain ⟨nv, hv, hc0, hc1, carry, hca, i, hi, hn, harm⟩ := h
    rw [← gen_pow_eq_ofK] at hn
    subst hn
    rw [h16, ← pow_add, Nat.add_comm i 16] at hv harm
    obtain rfl := (hnv nv (by omega)).mp hv
    -- the root's lanes, as numbers
    obtain ⟨-, hp0⟩ := (lean_pcs_lane_holds hr ht r0 _).mp hl0
    obtain ⟨-, hp1⟩ := (lean_pcs_lane_holds hr ht r1 _).mp hl1
    obtain ⟨-, hp2⟩ := (lean_pcs_lane_holds hr ht r2 _).mp hl2
    obtain ⟨-, hp3⟩ := (lean_pcs_lane_holds hr ht r3 _).mp hl3
    obtain ⟨-, hp4⟩ := (lean_pcs_lane_holds hr ht r4 _).mp hl4
    have hb0 := kToNat_lt (r0.limb 0)
    have hb1 := kToNat_lt (r1.limb 0)
    have hb2 := kToNat_lt (r2.limb 0)
    have hb3 := kToNat_lt (r3.limb 0)
    have hb4 := kToNat_lt (r4.limb 0)
    generalize kToNat (r0.limb 0) = R0 at hp0 hb0
    generalize kToNat (r1.limb 0) = R1 at hp1 hb1
    generalize kToNat (r2.limb 0) = R2 at hp2 hb2
    generalize kToNat (r3.limb 0) = R3 at hp3 hb3
    generalize kToNat (r4.limb 0) = R4 at hp4 hb4
    simp only [lanePieces, List.cons.injEq, and_true] at hp0 hp1 hp2 hp3 hp4
    obtain ⟨rfl, rfl, rfl⟩ := hp0
    obtain ⟨rfl, rfl, rfl⟩ := hp1
    obtain ⟨rfl, rfl, rfl⟩ := hp2
    obtain ⟨rfl, rfl, rfl⟩ := hp3
    obtain ⟨rfl, rfl, rfl⟩ := hp4
    -- the arm and the tail
    obtain ⟨hpairs, hodd, hcopy, htail⟩ := (claimArm_iff hr ht hi).mp harm
    obtain ⟨rfl, h01, h23, h45, s01, s23, s45, hk, hs, htop,
        ⟨o6, o7, o8, o9, o10, o11, o12, o13⟩⟩ := claimTail_iff.mp htail
    rw [rowAt_eq hi, rowAt_eq hi, rowAt_eq hi] at hk
    rw [h4, rowAt_eq hi, rowAt_eq hi, rowAt_eq hi] at hs
    have hn32 : 16 + i ≤ 32 := by omega
    have hn16 : 16 ≤ 16 + i := by omega
    refine ⟨rfl, i, hi, rfl, ?_⟩
    generalize 16 + i = n at *
    -- the value, at the record's cell, and at an odd size after the pairs' elements
    obtain ⟨xv, o5, hxv⟩ : ∃ xv, LoadHolds rd out 5 xv ∧ (n % 2 = 1 → LoadHolds rd point n xv) := by
      rcases Nat.mod_two_eq_zero_or_one n with hpar | hpar
      · obtain ⟨x, c, ho⟩ := hodd hpar
        exact ⟨x, ((oddValueOut_shift rd out carry msg _ _ _ x c).mp ho).1,
          fun h ↦ absurd h (by omega)⟩
      · obtain ⟨v, -, -, xv, g1, g2⟩ := hcopy hpar
        exact ⟨xv, g2, fun _ ↦ g1⟩
    -- the elements
    have helx : ∀ e < n, ∃ v, LoadHolds rd point e v := by
      intro e he
      obtain ⟨x, x', c, hp⟩ := hpairs (e / 2) (by omega)
      obtain ⟨g0, g1, -⟩ := (pairOut_shift rd point _ carry (e / 2) x x' c).mp hp
      rcases Nat.mod_two_eq_zero_or_one e with hpar | hpar
      · exact ⟨x, (by omega : 2 * (e / 2) = e) ▸ g0⟩
      · exact ⟨x', (by omega : 2 * (e / 2) + 1 = e) ▸ g1⟩
    have hys := length_wordsAt rd point n
    have hel0 := readsAt_wordsAt helx
    generalize wordsAt rd point n = ys at hel0 hys
    have hxs : (ys ++ [xv]).length = n + 1 := by rw [List.length_append, hys]; rfl
    have hlast : (ys ++ [xv])[n]? = some xv := by
      rw [List.getElem?_append_right (by omega), show n - ys.length = 0 by omega]
      rfl
    have hvx : (ys ++ [xv]).getD n 0 = xv := by
      rw [List.getD_eq_getElem?_getD, hlast]
      rfl
    have hel : ReadsAt rd point ((ys ++ [xv]).take (2 * ((n + 1) / 2))) := by
      intro k hk
      rw [List.length_take] at hk
      rw [List.getElem_take]
      rcases Nat.lt_or_ge k n with h | h
      · rw [List.getElem_append_left (by omega)]
        exact hel0 k (by omega)
      · obtain rfl : k = n := by omega
        obtain ⟨_, e⟩ := List.getElem?_eq_some_iff.mp hlast
        rw [e]
        exact hxv (by omega)
    generalize ys ++ [xv] = xs at hxs hvx hel
    have o5' : LoadHolds rd out 5 (xs.getD n 0) := by
      rw [hvx]
      exact o5
    -- the cells
    obtain ⟨q0, q1, q2⟩ := head_cells hb0 hb1 hb2 hb3 hb4 (n := n) (by omega) xs (by omega)
    rw [q0] at hc0
    rw [q1] at hc1
    rw [q2] at hca
    obtain ⟨hcells, hcar⟩ := (layout_iff hb0 hb1 hb2 hb3 hb4 n xs hxs hel fun _ ↦ o5').mp
      ⟨hc0, hc1, hca, hpairs, hodd, fun h ↦
        let ⟨v, a, b, _⟩ := hcopy h
        ⟨v, a, b⟩⟩
    refine ⟨[R0, R1, R2, R3, R4], xs, msg, h01, h23, h45, s01, s23, s45, rfl, ?_, hxs, hm0, hm1,
      hcells, ⟨carry, hcar⟩, hk, hs, htop,
      readsAt_claimOut.mpr ⟨ho0, ho1, ho2, ho3, ho4, o5', o6, o7, o8, o9, o10, o11, o12, o13⟩,
      hel⟩
    intro r hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    exacts [hb0, hb1, hb2, hb3, hb4]
  · rintro ⟨rfl, i, hi, rfl, rs, xs, msg, h01, h23, h45, s01, s23, s45, hw⟩
    obtain ⟨hrl, hrlt, hxs, hm0, hm1, hcells, ⟨carry, hcar⟩, hk, hs, htop, hout, hel⟩ := hw
    obtain ⟨R0, R1, R2, R3, R4, rfl⟩ : ∃ R0 R1 R2 R3 R4, rs = [R0, R1, R2, R3, R4] := by
      match rs, hrl with
      | [a, b, c, d, e], _ => exact ⟨a, b, c, d, e, rfl⟩
    have hb0 : R0 < 2 ^ 64 := hrlt R0 (by simp)
    have hb1 : R1 < 2 ^ 64 := hrlt R1 (by simp)
    have hb2 : R2 < 2 ^ 64 := hrlt R2 (by simp)
    have hb3 : R3 < 2 ^ 64 := hrlt R3 (by simp)
    have hb4 : R4 < 2 ^ 64 := hrlt R4 (by simp)
    have hlane : ∀ {R : ℕ}, R < 2 ^ 64 →
        coreProgram.Rel rd fn_idx% «lean_pcs_lane» [tabs, word R 0] (lanePieces R) := fun {R} hR ↦
      (lean_pcs_lane_holds hr ht _ _).mpr ⟨isInK_word R, by rw [kToNat_word hR]⟩
    obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13⟩ := readsAt_claimOut.mp hout
    have harm := claimArm_iff hr ht hi (rd := rd) (tabs := tabs) (point := point) (out := out)
      (msg := msg) (carry := carry) (rets := [])
    have htail := claimTail_iff (rd := rd) (out := out) (msg := msg) (kp := rowAt i 3)
      (ks := rowAt i 4) (sp := rowAt i 5) (ss := rowAt i 6) (pad := rowAt i 7) (rets := [])
    rw [← rowAt_eq hi, ← rowAt_eq hi, ← rowAt_eq hi] at hk
    rw [← h4, ← rowAt_eq hi, ← rowAt_eq hi, ← rowAt_eq hi] at hs
    have hn32 : 16 + i ≤ 32 := by omega
    have hn16 : 16 ≤ 16 + i := by omega
    have hi17 : i < 17 := by omega
    have hsel : gen ^ i * word 65536 0 = gen ^ (16 + i) := by rw [h16, ← pow_add, Nat.add_comm]
    generalize 16 + i = n at *
    obtain ⟨q0, q1, q2⟩ := head_cells hb0 hb1 hb2 hb3 hb4 (n := n) (by omega) xs (by omega)
    have helk := loadHolds_of_take hel
    obtain ⟨hc0, hc1, hca, hpairs, hodd, hcopy⟩ :=
      (layout_iff hb0 hb1 hb2 hb3 hb4 n xs hxs hel fun _ ↦ o5).mpr ⟨hcells, hcar⟩
    rw [← q0] at hc0
    rw [← q1] at hc1
    rw [← q2] at hca
    refine ⟨msg, hm0, hm1, (rangeCheck_gen_iff hr (K := 17) (by norm_num) (by norm_num) hi17
      (show word 65536 0 = gen ^ (17 - 1) from h16) _).mpr ?_⟩
    refine ⟨word R0 0, _, _, _, hlane hb0, o0, word R1 0, _, _, _, hlane hb1, o1,
      word R2 0, _, _, _, hlane hb2, o2, word R3 0, _, _, _, hlane hb3, o3,
      word R4 0, _, _, _, hlane hb4, o4, word n 0, ?_, hc0, hc1, carry, hca, i, by omega,
      gen_pow_eq_ofK i, ?_⟩
    · rw [hsel]
      exact (hnv _ hn32).mpr rfl
    · rw [hsel]
      refine harm.mpr ⟨hpairs, hodd, fun h ↦ ?_, htail.mpr ⟨rfl, h01, h23, h45, s01, s23, s45,
        hk, hs, htop, ⟨o6, o7, o8, o9, o10, o11, o12, o13⟩⟩⟩
      obtain ⟨v, hv1, hv2⟩ := hcopy h
      refine ⟨v, hv1, hv2, _, helk n (by omega) (by omega), ?_⟩
      rw [← List.getD_eq_getElem xs 0 (by omega : n < xs.length)]
      exact o5

end
end LeanVM.Guest.B1.LeanPcs
