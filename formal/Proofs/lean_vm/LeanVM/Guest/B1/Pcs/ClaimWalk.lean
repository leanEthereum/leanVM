/-
  LeanVM.Guest.B1.Pcs.ClaimWalk

  B1 for `pcs_claim`: its body walked, the claim read and laid out in its cells.
-/

module

public import LeanVM.Guest.B1.Pcs.PairFns
public import LeanVM.Guest.B1.Pcs.HashShape
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.B1.Common.Vc
import LeanVM.Guest.Vc
import LeanVM.Guest.CoreLemmas
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.Value.FieldBits

/-!
# `pcs_claim`

`pcs_claim(nsel, tabs, point, oodp, out)` (`guests/lean_ethereum.py`) reads a claim of `2^n`
words, `nsel = g^(n - 16)`: it hints the root's five lanes and the `n + 2` elements, lays the
claim's bytes out in the cells of a message buffer after the claim tag's two, hashes them
(`pcs_keccak`, `pcs_shake`), writes the claim's record, the point and the out-of-domain point.

The body's condition (`vc`) is its start, then a `match` on `nsel` of seventeen arms, each
followed by the rest of the body. An arm and what follows it is one statement at the arm's ten
words (`ClaimArm`, `ClaimTail`), the arms' words one table (`claimRows`, `pcs_claim_shape`'s by
`claimRows_eq`), so the seventeen arms are met by unfolding, once (`pcs_claim_raw`).

* `claimArm_iff`, `claimTail_iff`: an arm and the tail, on the loops' bodies (`PairsBody`,
  `OodBody`) and the callees' meanings (`pcs_pair_holds`, `pcs_odd_value_holds`);
* `pairs_layout`, `even_layout`, `odd_layout`, `layout_iff`: the pairs' loads are the cells of the
  claim's digits (`cellsOfDigits`) and its carries, the elements the pairs pop at `el` and, at an
  odd size, the value where `pcs_odd_value` writes it, the record's cell;
* **`pcs_claim_holds`**: on a memory image and the window table, the relation is `ClaimWalk`, both
  ways: the root's lanes, the elements, the message cells, the record, the point, with
  `pcs_keccak`, `pcs_shake` and `pcs_ood_coordinate` kept as relations on those cells.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.Verifier

@[expose] public section

/-! ## The arms of the `match` on the size -/

/-- **The rows of `pcs_claim`'s `match` on `nsel`**: arm `i` sets these ten words, in the order of
`claimShape`. -/
def claimRows : List (List E) :=
  [
    [word 512 0, word 0 0, word 536870912 0, word 2 0, word 32768 0,
      word 2 0, word 8192 0, word 0 16777216, word 0 16842752, word 0 2031616],
    [word 512 0, word 1 0, word 2147483648 0, word 2 0, word 131072 0,
      word 2 0, word 32768 0, word 16777216 0, word 16842752 0, word 2031616 0],
    [word 1024 0, word 0 0, word 4294967296 0, word 4 0, word 1 0,
      word 2 0, word 65536 0, word 0 16777216, word 0 16842752, word 0 2031616],
    [word 1024 0, word 1 0, word 17179869184 0, word 4 0, word 4 0,
      word 4 0, word 1 0, word 16777216 0, word 16842752 0, word 2031616 0],
    [word 2048 0, word 0 0, word 34359738368 0, word 4 0, word 8 0,
      word 4 0, word 2 0, word 0 16777216, word 0 16842752, word 0 2031616],
    [word 2048 0, word 1 0, word 137438953472 0, word 4 0, word 32 0,
      word 4 0, word 8 0, word 16777216 0, word 16842752 0, word 2031616 0],
    [word 4096 0, word 0 0, word 274877906944 0, word 4 0, word 64 0,
      word 4 0, word 16 0, word 0 16777216, word 0 16842752, word 0 2031616],
    [word 4096 0, word 1 0, word 1099511627776 0, word 4 0, word 256 0,
      word 4 0, word 64 0, word 16777216 0, word 16842752 0, word 2031616 0],
    [word 8192 0, word 0 0, word 2199023255552 0, word 4 0, word 1024 0,
      word 4 0, word 128 0, word 0 16777216, word 0 16842752, word 0 2031616],
    [word 8192 0, word 1 0, word 8796093022208 0, word 4 0, word 4096 0,
      word 4 0, word 1024 0, word 16777216 0, word 16842752 0, word 2031616 0],
    [word 16384 0, word 0 0, word 17592186044416 0, word 4 0, word 8192 0,
      word 4 0, word 2048 0, word 0 16777216, word 0 16842752, word 0 2031616],
    [word 16384 0, word 1 0, word 70368744177664 0, word 4 0, word 32768 0,
      word 4 0, word 8192 0, word 16777216 0, word 16842752 0, word 2031616 0],
    [word 32768 0, word 0 0, word 140737488355328 0, word 4 0, word 65536 0,
      word 4 0, word 16384 0, word 0 16777216, word 0 16842752, word 0 2031616],
    [word 32768 0, word 1 0, word 562949953421312 0, word 8 0, word 1 0,
      word 4 0, word 65536 0, word 16777216 0, word 16842752 0, word 2031616 0],
    [word 65536 0, word 0 0, word 1125899906842624 0, word 8 0, word 2 0,
      word 4 0, word 131072 0, word 0 16777216, word 0 16842752, word 0 2031616],
    [word 65536 0, word 1 0, word 4503599627370496 0, word 8 0, word 8 0,
      word 8 0, word 2 0, word 16777216 0, word 16842752 0, word 2031616 0],
    [word 131072 0, word 0 0, word 9007199254740992 0, word 8 0, word 16 0,
      word 8 0, word 4 0, word 0 16777216, word 0 16842752, word 0 2031616]]

/-- **The arms' rows are `pcs_claim_shape`'s words** at the sizes from `16`. -/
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

/-- **`pcs_claim` after its last cell**: the two hashes, the record's cells from the fifth but the
value's, and the loop of the point and the out-of-domain point. -/
def ClaimTail (rd : Reader) (tabs point oodp out msg el ng c0 c1 c2 c3 kp ks pad0 pad1 sp ss
    spad : E) (rets : List E) : Prop :=
  ∃ h01 h23 h45, coreProgram.Rel rd fn_idx% «pcs_keccak» [msg, kp, ks, pad0, pad1]
      [h01, h23, h45] ∧
    ∃ s01 s23 s45, coreProgram.Rel rd fn_idx% «pcs_shake» [msg * word 4 0, sp, ss, spad]
        [s01, s23, s45] ∧
      ∃ x0, LoadHolds rd el 0 x0 ∧ LoadHolds rd out 5 x0 ∧
        ∃ s4, IsInK s4 ∧ IsInK ((s45 + s4) * word 1 0 1) ∧ LoadHolds rd out 7 s01 ∧
          LoadHolds rd out 8 s23 ∧ LoadHolds rd out 9 s4 ∧
            ∃ h0, IsInK h0 ∧ IsInK ((h01 + h0) * word 1 0 1) ∧
              ∃ h2, IsInK h2 ∧ IsInK ((h23 + h2) * word 1 0 1) ∧
                ∃ h4, IsInK h4 ∧ IsInK ((h45 + h4) * word 1 0 1) ∧ LoadHolds rd out 10 h0 ∧
                  LoadHolds rd out 11 ((h01 + h0) * word 1 0 1) ∧ LoadHolds rd out 12 h2 ∧
                    LoadHolds rd out 13 ((h23 + h2) * word 1 0 1) ∧ LoadHolds rd out 14 h4 ∧
                      IsInK (word 1 0 + ng) ∧
                        (word 1 0 + ng ≠ 0 → coreProgram.Rel rd fn_idx% «pcs_claim_loop1»
                          [word 1 0, ng, point, el, oodp, tabs, c0, c1, c2, c3] []) ∧
                          [] = rets

/-- **An arm of `pcs_claim` and what follows it**, at the arm's ten words: the range check of the
pairs' count, the loop of the pairs, the last cells and the record's value by parity (at an odd
size `pcs_odd_value` writes the value to the record, at an even one it is copied from the
elements), then the tail. -/
def ClaimArm (rd : Reader) (tabs point oodp out msg carry ng c0 c1 c2 c3 pairs odd endg kp ks sp ss
    pad0 pad1 spad : E) (rets : List E) : Prop :=
  ∃ y t1, LoadHolds rd pairs 0 t1 ∧ word 131072 0 = pairs * y ∧
    ∃ t2, LoadHolds rd y 0 t2 ∧ IsInK (word 1 0 + pairs) ∧
      ∃ el, (word 1 0 + pairs ≠ 0 → coreProgram.Rel rd fn_idx% «pcs_claim_loop0»
          [word 1 0, pairs, tabs, el, msg * word 4 0, carry] []) ∧
        IsInK (odd + word 1 0) ∧
          (odd + word 1 0 = 0 → coreProgram.Rel rd fn_idx% «pcs_odd_value»
              [tabs, out * word 64 0, carry * pairs, msg * endg] [] ∧
            ClaimTail rd tabs point oodp out msg el ng c0 c1 c2 c3 kp ks pad0 pad1 sp ss spad
              rets) ∧
          (odd + word 1 0 ≠ 0 → ∃ v, LoadHolds rd (carry * pairs) 0 v ∧
            LoadHolds rd (msg * endg) 2 v ∧
              ∃ xv, LoadHolds rd (el * ng) 1 xv ∧ LoadHolds rd out 6 xv ∧
                ClaimTail rd tabs point oodp out msg el ng c0 c1 c2 c3 kp ks pad0 pad1 sp ss spad
                  rets)

/-- Arm `i`, at its row. -/
def ClaimArmRow (rd : Reader) (tabs point oodp out msg carry ng c0 c1 c2 c3 : E) (rets : List E)
    (i : ℕ) : Prop :=
  ClaimArm rd tabs point oodp out msg carry ng c0 c1 c2 c3 (rowAt i 0) (rowAt i 1) (rowAt i 2)
    (rowAt i 3) (rowAt i 4) (rowAt i 5) (rowAt i 6) (rowAt i 7) (rowAt i 8) (rowAt i 9) rets

/-- **`pcs_claim`'s body before its `match`**, then `K` of what the rest reads of it: the tag's
cells at `msg`, the range check of `nsel`, the root's five lanes with their pieces, `n`'s byte,
the first two cells and the first carry. -/
def ClaimPre (rd : Reader) (nsel tabs out : E)
    (K : (msg carry nv a1 a2 b1 b2 d1 d2 e1 e2 f1 f2 : E) → Prop) : Prop :=
  ∃ msg, LoadHolds rd msg 0 (word 3266028167502062956 469919427683) ∧
    LoadHolds rd msg 1 (word 0 0) ∧
    ∃ y t1, LoadHolds rd nsel 0 t1 ∧ word 65536 0 = nsel * y ∧ ∃ t2, LoadHolds rd y 0 t2 ∧
    ∃ r0 a0 a1 a2 a3 a4, coreProgram.Rel rd fn_idx% «pcs_lane» [tabs, r0] [a0, a1, a2, a3, a4] ∧
      LoadHolds rd out 0 a0 ∧
    ∃ r1 b0 b1 b2 b3 b4, coreProgram.Rel rd fn_idx% «pcs_lane» [tabs, r1] [b0, b1, b2, b3, b4] ∧
      LoadHolds rd out 1 b0 ∧
    ∃ r2 d0 d1 d2 d3 d4, coreProgram.Rel rd fn_idx% «pcs_lane» [tabs, r2] [d0, d1, d2, d3, d4] ∧
      LoadHolds rd out 2 d0 ∧
    ∃ r3 e0 e1 e2 e3 e4, coreProgram.Rel rd fn_idx% «pcs_lane» [tabs, r3] [e0, e1, e2, e3, e4] ∧
      LoadHolds rd out 3 e0 ∧
    ∃ r4 f0 f1 f2 f3 f4, coreProgram.Rel rd fn_idx% «pcs_lane» [tabs, r4] [f0, f1, f2, f3, f4] ∧
      LoadHolds rd out 4 f0 ∧
    ∃ nv, LoadHolds rd (tabs * (nsel * word 65536 0)) 0 nv ∧
      LoadHolds rd msg 2 (word 1 0 + nv * word 256 0 + a3 * word 65536 0 +
        word 0 1 * (a4 + b3 * word 65536 0)) ∧
      LoadHolds rd msg 3 (b4 + d3 * word 65536 0 + word 0 1 * (d4 + e3 * word 65536 0)) ∧
    ∃ carry, LoadHolds rd carry 0 (e4 + f3 * word 65536 0 + word 0 1 * f4) ∧
      K msg carry nv a1 a2 b1 b2 d1 d2 e1 e2 f1 f2

/-- What follows the body's start may be replaced by an equivalent. -/
theorem claimPre_congr {rd : Reader} {nsel tabs out : E}
    {K K' : (msg carry nv a1 a2 b1 b2 d1 d2 e1 e2 f1 f2 : E) → Prop}
    (h : ∀ msg carry nv a1 a2 b1 b2 d1 d2 e1 e2 f1 f2,
      K msg carry nv a1 a2 b1 b2 d1 d2 e1 e2 f1 f2 ↔
          K' msg carry nv a1 a2 b1 b2 d1 d2 e1 e2 f1 f2) :
    ClaimPre rd nsel tabs out K ↔ ClaimPre rd nsel tabs out K' := by
  constructor
  · rintro ⟨msg, hm0, hm1, y, t1, hy1, hy2, t2, hy3, r0, a0, a1, a2, a3, a4, hl0, ho0, r1, b0, b1,
      b2, b3, b4, hl1, ho1, r2, d0, d1, d2, d3, d4, hl2, ho2, r3, e0, e1, e2, e3, e4, hl3, ho3, r4,
      f0, f1, f2, f3, f4, hl4, ho4, nv, hnv, hc0, hc1, carry, hca, hk⟩
    exact ⟨msg, hm0, hm1, y, t1, hy1, hy2, t2, hy3, r0, a0, a1, a2, a3, a4, hl0, ho0, r1, b0, b1,
      b2, b3, b4, hl1, ho1, r2, d0, d1, d2, d3, d4, hl2, ho2, r3, e0, e1, e2, e3, e4, hl3, ho3, r4,
      f0, f1, f2, f3, f4, hl4, ho4, nv, hnv, hc0, hc1, carry, hca,
      (h _ _ _ _ _ _ _ _ _ _ _ _ _).mp hk⟩
  · rintro ⟨msg, hm0, hm1, y, t1, hy1, hy2, t2, hy3, r0, a0, a1, a2, a3, a4, hl0, ho0, r1, b0, b1,
      b2, b3, b4, hl1, ho1, r2, d0, d1, d2, d3, d4, hl2, ho2, r3, e0, e1, e2, e3, e4, hl3, ho3, r4,
      f0, f1, f2, f3, f4, hl4, ho4, nv, hnv, hc0, hc1, carry, hca, hk⟩
    exact ⟨msg, hm0, hm1, y, t1, hy1, hy2, t2, hy3, r0, a0, a1, a2, a3, a4, hl0, ho0, r1, b0, b1,
      b2, b3, b4, hl1, ho1, r2, d0, d1, d2, d3, d4, hl2, ho2, r3, e0, e1, e2, e3, e4, hl3, ho3, r4,
      f0, f1, f2, f3, f4, hl4, ho4, nv, hnv, hc0, hc1, carry, hca,
      (h _ _ _ _ _ _ _ _ _ _ _ _ _).mpr hk⟩

/-- What follows the body's start holds of some of its words. -/
theorem claimPre_elim {rd : Reader} {nsel tabs out : E}
    {K : (msg carry nv a1 a2 b1 b2 d1 d2 e1 e2 f1 f2 : E) → Prop} {P : Prop}
    (h : ClaimPre rd nsel tabs out K)
    (hK : ∀ msg carry nv a1 a2 b1 b2 d1 d2 e1 e2 f1 f2,
      K msg carry nv a1 a2 b1 b2 d1 d2 e1 e2 f1 f2 → P) : P := by
  obtain ⟨msg, -, -, y, t1, -, -, t2, -, r0, a0, a1, a2, a3, a4, -, -, r1, b0, b1, b2, b3, b4, -,
    -, r2, d0, d1, d2, d3, d4, -, -, r3, e0, e1, e2, e3, e4, -, -, r4, f0, f1, f2, f3, f4, -, -,
    nv, -, -, -, carry, -, hk⟩ := h
  exact hK _ _ _ _ _ _ _ _ _ _ _ _ _ hk

/-- **`pcs_claim`'s body, walked to its arm**: its start, then the arm of `nsel`, the four words
of the out-of-domain hashes summed from `n`'s byte and the root's pieces. -/
def ClaimRaw (rd : Reader) (nsel tabs point oodp out : E) (rets : List E) : Prop :=
  ClaimPre rd nsel tabs out fun msg carry nv a1 a2 b1 b2 d1 d2 e1 e2 f1 f2 ↦
    ∃ i, i ≤ 16 ∧ nsel = ofK (addressOfIndex i) ∧
      ClaimArmRow rd tabs point oodp out msg carry (nsel * word 65536 0)
        (word 3266028167502062956 23359343 +
          word 0 1 * (nv * word 4294967296 0 + a1 * word 1099511627776 0))
        (a2 + b1 * word 1099511627776 0 + word 0 1 * (b2 + d1 * word 1099511627776 0))
        (d2 + e1 * word 1099511627776 0 + word 0 1 * (e2 + f1 * word 1099511627776 0)) f2 rets i

/-- **`pcs_claim`'s core IR, walked to its arm.** The arms' conditions are `ClaimArmRow` at their
rows by unfolding, one check for the seventeen. -/
theorem pcs_claim_raw (rd : Reader) (nsel tabs point oodp out : E) (rets : List E) :
    coreProgram.Rel rd fn_idx% «pcs_claim» [nsel, tabs, point, oodp, out] rets ↔
      ClaimRaw rd nsel tabs point oodp out rets := by
  rw [rel_iff_fnSem (find% «pcs_claim»)]
  vc []
  refine claimPre_congr fun msg carry nv a1 a2 b1 b2 d1 d2 e1 e2 f1 f2 ↦ Iff.symm ?_
  exact (disjFrom_zero_iff _ 16).symm

/-! ## The arms' words -/

/-- Arm `i`'s words are `pcs_claim_shape`'s at `16 + i`. -/
theorem rowAt_shape {i : ℕ} (hi : i ≤ 16) :
    [rowAt i 0, rowAt i 1, rowAt i 2, rowAt i 3, rowAt i 4, rowAt i 5, rowAt i 6, rowAt i 7,
      rowAt i 8, rowAt i 9] = claimShape (16 + i) := by
  have hrow : claimRows.getD i [] = claimShape (16 + i) := by
    rw [claimRows_eq, List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; omega),
      List.getElem_map, List.getElem_range]
  simp only [rowAt, hrow]
  rfl

/-- Arm `i`'s first three words: `g` to the pairs, the parity, `g` to the last claim cell. -/
theorem rowAt_head {i : ℕ} (hi : i ≤ 16) :
    rowAt i 0 = gen ^ ((16 + i) / 2 + 1) ∧ rowAt i 1 = word ((16 + i) % 2) 0 ∧
      rowAt i 2 = gen ^ ((11 + 3 * (16 + i)) / 2) := by
  have h := congrArg (List.take 3) (rowAt_shape hi)
  rw [claimShape_head (by omega)] at h
  simpa only [List.take_succ_cons, List.take_zero, List.cons.injEq, and_true] using h

/-! ## Parity, a range check of a known power, the words at a pointer -/

/-- The parity word plus one vanishes exactly at an odd number. -/
theorem parity_word (n : ℕ) : word (n % 2) 0 + 1 = 0 ↔ n % 2 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h]
  · rw [word_zero, zero_add]
    exact ⟨fun h1 ↦ absurd h1 one_ne_zero, fun h1 ↦ absurd h1 (by norm_num)⟩
  · rw [word_one, e_add_self]
    exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

theorem isInK_parity (n : ℕ) : IsInK (word (n % 2) 0 + 1) :=
  isInK_add (isInK_word _) (by rw [← pow_zero gen]; exact gen_pow_isInK 0)

/-- **A range check of `g^p`, `p` below the bound**, holds on a memory image. -/
theorem rangeCheck_gen_iff {rd : Reader} (hr : GrindImage rd) {K p : ℕ} (hK1 : 1 ≤ K)
    (hK : K ≤ 2 ^ 11) (hp : p < K) {b : E} (hb : b = gen ^ (K - 1)) (Q : Prop) :
    (∃ y t1, LoadHolds rd (gen ^ p) 0 t1 ∧ b = gen ^ p * y ∧ ∃ t2, LoadHolds rd y 0 t2 ∧ Q) ↔
      Q := by
  obtain ⟨κ, h11, h32, L, rfl⟩ := hr
  have hK' : K ≤ 2 ^ κ := le_trans hK (Nat.pow_le_pow_right (by norm_num) h11)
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
  coreProgram.Rel rd fn_idx% «pcs_pair» [tabs, el * (x * x), cells * (x * x) * x, carry * x] []

/-- The pairs' loop, one step at depth `d + 1`. -/
theorem claim_loop0_sound (rd : Reader) (N tabs el cells carry : E) (d : ℕ) (x : E)
    (h : coreProgram.relN rd (d + 1) fn_idx% «pcs_claim_loop0»
      (x :: [N, tabs, el, cells, carry]) []) :
    PairsBody rd tabs el cells carry x ∧ IsInK (x * gen + N) ∧
      (x * gen + N ≠ 0 → coreProgram.relN rd d fn_idx% «pcs_claim_loop0»
        (x * gen :: [N, tabs, el, cells, carry]) []) := by
  revert h
  rw [relN_succ_iff_fnSem (find% «pcs_claim_loop0»)]
  vc [word_gen]
  simp only [and_true]
  rintro ⟨hp, hK, hn⟩
  exact ⟨relN_le_rel _ d _ _ _ hp, hK, hn⟩

/-- The pairs' loop, one step back. -/
theorem claim_loop0_complete (rd : Reader) (N tabs el cells carry : E) (x : E)
    (hB : PairsBody rd tabs el cells carry x) (hK : IsInK (x * gen + N))
    (hnext : x * gen + N ≠ 0 → coreProgram.Rel rd fn_idx% «pcs_claim_loop0»
      (x * gen :: [N, tabs, el, cells, carry]) []) :
    coreProgram.Rel rd fn_idx% «pcs_claim_loop0» (x :: [N, tabs, el, cells, carry]) [] := by
  rw [rel_iff_fnSem (find% «pcs_claim_loop0»)]
  vc [word_gen]
  simp only [and_true]
  exact ⟨hB, hK, hnext⟩

/-- The body of the points' loop at `x`: a coordinate of the point copied from the elements, and
a coordinate of the out-of-domain point computed and stored. -/
def OodBody (rd : Reader) (point el oodp tabs c0 c1 c2 c3 x : E) : Prop :=
  ∃ v, LoadHolds rd (el * x) 1 v ∧ LoadHolds rd (point * x) 0 v ∧
    ∃ w, coreProgram.Rel rd fn_idx% «pcs_ood_coordinate» [tabs, c0, c1, c2, c3, x] [w] ∧
      LoadHolds rd (oodp * x) 0 w

/-- The points' loop, one step at depth `d + 1`. -/
theorem claim_loop1_sound (rd : Reader) (N point el oodp tabs c0 c1 c2 c3 : E) (d : ℕ) (x : E)
    (h : coreProgram.relN rd (d + 1) fn_idx% «pcs_claim_loop1»
      (x :: [N, point, el, oodp, tabs, c0, c1, c2, c3]) []) :
    OodBody rd point el oodp tabs c0 c1 c2 c3 x ∧ IsInK (x * gen + N) ∧
      (x * gen + N ≠ 0 → coreProgram.relN rd d fn_idx% «pcs_claim_loop1»
        (x * gen :: [N, point, el, oodp, tabs, c0, c1, c2, c3]) []) := by
  revert h
  rw [relN_succ_iff_fnSem (find% «pcs_claim_loop1»)]
  vc [word_gen]
  simp only [and_true]
  rintro ⟨v, h1, h2, w, hc, h3, hK, hn⟩
  exact ⟨⟨v, h1, h2, w, relN_le_rel _ d _ _ _ hc, h3⟩, hK, hn⟩

/-- The points' loop, one step back. -/
theorem claim_loop1_complete (rd : Reader) (N point el oodp tabs c0 c1 c2 c3 : E) (x : E)
    (hB : OodBody rd point el oodp tabs c0 c1 c2 c3 x) (hK : IsInK (x * gen + N))
    (hnext : x * gen + N ≠ 0 → coreProgram.Rel rd fn_idx% «pcs_claim_loop1»
      (x * gen :: [N, point, el, oodp, tabs, c0, c1, c2, c3]) []) :
    coreProgram.Rel rd fn_idx% «pcs_claim_loop1»
      (x :: [N, point, el, oodp, tabs, c0, c1, c2, c3]) [] := by
  rw [rel_iff_fnSem (find% «pcs_claim_loop1»)]
  vc [word_gen]
  simp only [and_true]
  obtain ⟨v, h1, h2, w, hc, h3⟩ := hB
  exact ⟨v, h1, h2, w, hc, h3, hK, hnext⟩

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
  rw [PairsBody, e3, e2, pcs_pair_holds hr ht, MeaningPcsPair]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨rfl, h⟩⟩

/-! ## The tail -/

/-- **The record's cells from the fifth but the value's**: the out-of-domain value copied from
the elements, the seed's three cells and the hash's five lanes, from the hashes' words. -/
def TailOut (rd : Reader) (out el : E) (h01 h23 h45 s01 s23 s45 : E) : Prop :=
  ∃ x0, LoadHolds rd el 0 x0 ∧ LoadHolds rd out 5 x0 ∧
    LoadHolds rd out 7 s01 ∧ LoadHolds rd out 8 s23 ∧
    LoadHolds rd out 9 (ofK (s45.limb 0)) ∧ LoadHolds rd out 10 (ofK (h01.limb 0)) ∧
    LoadHolds rd out 11 (ofK (h01.limb 1)) ∧ LoadHolds rd out 12 (ofK (h23.limb 0)) ∧
    LoadHolds rd out 13 (ofK (h23.limb 1)) ∧ LoadHolds rd out 14 (ofK (h45.limb 0))

/-- **The tail of `pcs_claim`**, at `ng = g^n`: the two hashes' relations, their words' top limbs
zero, the record's cells, and the body of the points' loop at every coordinate. -/
theorem claimTail_iff {rd : Reader} {tabs point oodp out msg el c0 c1 c2 c3 kp ks pad0 pad1 sp ss
    spad : E} {rets : List E} {n : ℕ} (hn : n < ordG) :
    ClaimTail rd tabs point oodp out msg el (gen ^ n) c0 c1 c2 c3 kp ks pad0 pad1 sp ss spad
        rets ↔
      rets = [] ∧ ∃ h01 h23 h45 s01 s23 s45,
        coreProgram.Rel rd fn_idx% «pcs_keccak» [msg, kp, ks, pad0, pad1] [h01, h23, h45] ∧
        coreProgram.Rel rd fn_idx% «pcs_shake» [msg * word 4 0, sp, ss, spad] [s01, s23, s45] ∧
        (h01.limb 2 = 0 ∧ h23.limb 2 = 0 ∧ h45.limb 2 = 0 ∧ s45.limb 2 = 0) ∧
        TailOut rd out el h01 h23 h45 s01 s23 s45 ∧
        ∀ b < n, OodBody rd point el oodp tabs c0 c1 c2 c3 (gen ^ b) := by
  have hloop := guarded_loop_rel_iff (B := OodBody rd point el oodp tabs c0 c1 c2 c3)
    (claim_loop1_sound rd (gen ^ n) point el oodp tabs c0 c1 c2 c3)
    (claim_loop1_complete rd (gen ^ n) point el oodp tabs c0 c1 c2 c3)
  simp only [ClaimTail, TailOut, word_one, word_y_inv]
  constructor
  · rintro ⟨h01, h23, h45, hk, s01, s23, s45, hs, x0, hx0, ho5, s4, hs4, hs4', ho7,
      ho8, ho9, h0, hh0, hh0', h2, hh2, hh2', h4, hh4, hh4', ho10, ho11, ho12, ho13, ho14, hK, hrun,
      rfl⟩
    obtain ⟨zs, rfl⟩ := (split_iff s45 s4).mp ⟨hs4, hs4'⟩
    obtain ⟨z0, rfl⟩ := (split_iff h01 h0).mp ⟨hh0, hh0'⟩
    obtain ⟨z2, rfl⟩ := (split_iff h23 h2).mp ⟨hh2, hh2'⟩
    obtain ⟨z4, rfl⟩ := (split_iff h45 h4).mp ⟨hh4, hh4'⟩
    rw [split_hi z0] at ho11
    rw [split_hi z2] at ho13
    obtain ⟨m, hm, hN, hall⟩ := hloop.mp ⟨hK, hrun⟩
    obtain rfl := gen_pow_inj hn hm hN
    exact ⟨rfl, h01, h23, h45, s01, s23, s45, hk, hs, ⟨z0, z2, z4, zs⟩,
      ⟨x0, hx0, ho5, ho7, ho8, ho9, ho10, ho11, ho12, ho13, ho14⟩, hall⟩
  · rintro ⟨rfl, h01, h23, h45, s01, s23, s45, hk, hs, ⟨z0, z2, z4, zs⟩,
      ⟨x0, hx0, ho5, ho7, ho8, ho9, ho10, ho11, ho12, ho13, ho14⟩, hall⟩
    obtain ⟨hK, hrun⟩ := hloop.mpr ⟨n, hn, rfl, hall⟩
    have ks := (split_iff s45 _).mpr ⟨zs, rfl⟩
    have k0 := (split_iff h01 _).mpr ⟨z0, rfl⟩
    have k2 := (split_iff h23 _).mpr ⟨z2, rfl⟩
    have k4 := (split_iff h45 _).mpr ⟨z4, rfl⟩
    refine ⟨h01, h23, h45, hk, s01, s23, s45, hs, x0, hx0, ho5, _, ks.1, ks.2, ho7,
      ho8, ho9, _, k0.1, k0.2, _, k2.1, k2.2, _, k4.1, k4.2, ho10, ?_, ho12, ?_, ho14, hK, hrun,
      rfl⟩
    · rw [split_hi z0]
      exact ho11
    · rw [split_hi z2]
      exact ho13

/-- The tail returns nothing. -/
theorem claimTail_rets {rd : Reader} {tabs point oodp out msg el ng c0 c1 c2 c3 kp ks pad0 pad1 sp
    ss spad : E} {rets : List E}
    (h : ClaimTail rd tabs point oodp out msg el ng c0 c1 c2 c3 kp ks pad0 pad1 sp ss spad rets) :
    rets = [] := by
  obtain ⟨h01, h23, h45, -, s01, s23, s45, -, x0, -, -, s4, -, -, -, -, -, h0, -, -, h2,
    -, -, h4, -, -, -, -, -, -, -, -, -, rfl⟩ := h
  rfl

/-! ## An arm -/

/-- The last element's loads, for an odd number of variables, at their offsets. -/
theorem oddValueOut_shift (rd : Reader) (el carry msg : E) (a b c : ℕ) (x cc : E) :
    OddValueOut rd (el * gen ^ a) (carry * gen ^ b) (msg * gen ^ c) x cc ↔
      LoadHolds rd el a x ∧ LoadHolds rd carry b cc ∧
        LoadHolds rd msg c (cc + word 0 1 * word (2 ^ 16 * pNat x) 0) ∧
        LoadHolds rd msg (c + 1) (Sig.cellOf (qNat x) (rNat x)) ∧
        LoadHolds rd msg (c + 2) (word (sNat x) 0) := by
  simp only [OddValueOut, loadHolds_mul_gen_pow, Nat.add_zero]

/-- **Arm `i` of `pcs_claim`**, at `ng = g^n`, `n = 16 + i`: the pairs laid out, the last cells
and the record's value by parity, and the tail. -/
theorem claimArm_iff {rd : Reader} (hr : GrindImage rd) {tabs : E} (ht : WinTabs rd tabs)
    {point oodp out msg carry c0 c1 c2 c3 : E} {rets : List E} {i : ℕ} (hi : i ≤ 16) :
    ClaimArmRow rd tabs point oodp out msg carry (gen ^ (16 + i)) c0 c1 c2 c3 rets i ↔
      ∃ el, (∀ j < (16 + i) / 2 + 1, ∃ x x' c, PairOut rd (el * gen ^ (2 * j))
          (msg * gen ^ 2 * gen ^ (3 * j)) (carry * gen ^ j) x x' c) ∧
        ((16 + i) % 2 = 1 → ∃ x c, OddValueOut rd (out * gen ^ 6)
          (carry * gen ^ ((16 + i) / 2 + 1)) (msg * gen ^ ((11 + 3 * (16 + i)) / 2)) x c) ∧
        ((16 + i) % 2 = 0 → ∃ v, LoadHolds rd carry ((16 + i) / 2 + 1) v ∧
          LoadHolds rd msg ((11 + 3 * (16 + i)) / 2 + 2) v ∧
          ∃ xv, LoadHolds rd el (16 + i + 1) xv ∧ LoadHolds rd out 6 xv) ∧
        ClaimTail rd tabs point oodp out msg el (gen ^ (16 + i)) c0 c1 c2 c3 (rowAt i 3)
          (rowAt i 4) (rowAt i 7) (rowAt i 8) (rowAt i 5) (rowAt i 6) (rowAt i 9) rets := by
  obtain ⟨e0, e1, e2⟩ := rowAt_head hi
  have hn32 : 16 + i ≤ 32 := by omega
  generalize 16 + i = n at e0 e1 e2 hn32 ⊢
  have hp : n / 2 + 1 < ordG := by
    unfold ordG
    omega
  have h4 : word 4 0 = gen ^ 2 := word_two_pow (a := 2) (by norm_num)
  have hloop := fun el ↦ guarded_loop_rel_iff (B := PairsBody rd tabs el (msg * gen ^ 2) carry)
    (claim_loop0_sound rd (gen ^ (n / 2 + 1)) tabs el (msg * gen ^ 2) carry)
    (claim_loop0_complete rd (gen ^ (n / 2 + 1)) tabs el (msg * gen ^ 2) carry)
  have hbound : word 131072 0 = gen ^ (18 - 1) := word_two_pow (a := 17) (by norm_num)
  have h64 : word 64 0 = gen ^ 6 := word_two_pow (a := 6) (by norm_num)
  have hodd : coreProgram.Rel rd fn_idx% «pcs_odd_value»
      [tabs, out * gen ^ 6, carry * gen ^ (n / 2 + 1), msg * gen ^ ((11 + 3 * n) / 2)] [] ↔
      ∃ x c, OddValueOut rd (out * gen ^ 6) (carry * gen ^ (n / 2 + 1))
        (msg * gen ^ ((11 + 3 * n) / 2)) x c := by
    rw [pcs_odd_value_holds hr ht, MeaningPcsOddValue]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨rfl, h⟩⟩
  rw [ClaimArmRow, ClaimArm, e0, e1, e2,
    rangeCheck_gen_iff hr (K := 18) (by norm_num) (by norm_num) (by omega) hbound]
  simp only [word_one, h4, h64, ne_eq, parity_word, hodd, loadHolds_mul_gen_pow, Nat.add_zero]
  constructor
  · rintro ⟨hK, el, hrun, -, ho, he⟩
    obtain ⟨m, hm, hN, hall⟩ := (hloop el).mp ⟨hK, hrun⟩
    obtain rfl := gen_pow_inj hp hm hN
    refine ⟨el, fun j hj ↦ (pairsBody_gen_pow hr ht el _ carry j).mp (hall j hj),
      fun h1 ↦ (ho h1).1, fun h0 ↦ ?_, ?_⟩
    · obtain ⟨v, hv1, hv2, xv, hx1, hx2, -⟩ := he (by omega)
      exact ⟨v, hv1, hv2, xv, hx1, hx2⟩
    · rcases Nat.mod_two_eq_zero_or_one n with h | h
      · obtain ⟨v, -, -, xv, -, -, hT⟩ := he (by omega)
        exact hT
      · exact (ho h).2
  · rintro ⟨el, hpairs, ho, he, hT⟩
    obtain ⟨hK, hrun⟩ := (hloop el).mpr ⟨n / 2 + 1, hp, rfl,
      fun j hj ↦ (pairsBody_gen_pow hr ht el _ carry j).mpr (hpairs j hj)⟩
    refine ⟨hK, el, hrun, isInK_parity n, fun h1 ↦ ⟨ho h1, hT⟩, fun h0 ↦ ?_⟩
    obtain ⟨v, hv1, hv2, xv, hx1, hx2⟩ := he (by omega)
    exact ⟨v, hv1, hv2, xv, hx1, hx2, hT⟩

/-- An arm and what follows it return nothing. -/
theorem claimArm_rets {rd : Reader} {tabs point oodp out msg carry ng c0 c1 c2 c3 pairs odd endg kp
    ks sp ss pad0 pad1 spad : E} {rets : List E}
    (h : ClaimArm rd tabs point oodp out msg carry ng c0 c1 c2 c3 pairs odd endg kp ks sp ss pad0
      pad1 spad rets) : rets = [] := by
  obtain ⟨y, t1, -, -, t2, -, -, el, -, -, ho, he⟩ := h
  by_cases hz : odd + word 1 0 = 0
  · exact claimTail_rets (ho hz).2
  · obtain ⟨v, -, -, xv, -, -, hT⟩ := he hz
    exact claimTail_rets hT

/-- **`pcs_claim` returns nothing.** -/
theorem claimRaw_rets {rd : Reader} {nsel tabs point oodp out : E} {rets : List E}
    (h : ClaimRaw rd nsel tabs point oodp out rets) : rets = [] :=
  claimPre_elim h fun _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨_, _, _, harm⟩ ↦ claimArm_rets harm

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

/-- **The layout of a claim of an even number of variables**: the first two cells, the first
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

/-- **The layout of a claim of an odd number of variables**, its last element loaded at `dst`: the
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

/-- **The layout of a claim of `n` variables**, the elements its pairs pop at `el` and, at an odd
size, its value at the record's cell: the first two cells, the first carry, the pairs and the last
cells by parity are the claim's cells at `msg`'s third cell on, and its carries. -/
theorem layout_iff {rd : Reader} {r0 r1 r2 r3 r4 : ℕ} (h0 : r0 < 2 ^ 64) (h1 : r1 < 2 ^ 64)
    (h2 : r2 < 2 ^ 64) (h3 : r3 < 2 ^ 64) (h4 : r4 < 2 ^ 64) (n : ℕ) (xs : List E)
    (hxs : xs.length = n + 2) {el msg carry out : E}
    (hel : ReadsAt rd el (xs.take (2 * (n / 2 + 1))))
    (hv : n % 2 = 1 → LoadHolds rd out 6 (xs.getD (n + 1) 0)) :
    (LoadHolds rd msg 2 (cellAt (claimDigits n [r0, r1, r2, r3, r4] xs) 0) ∧
      LoadHolds rd msg 3 (cellAt (claimDigits n [r0, r1, r2, r3, r4] xs) 1) ∧
      LoadHolds rd carry 0 (carryCell (claimDigits n [r0, r1, r2, r3, r4] xs) 0) ∧
      (∀ j < n / 2 + 1, ∃ x x' c, PairOut rd (el * gen ^ (2 * j))
        (msg * gen ^ 2 * gen ^ (3 * j)) (carry * gen ^ j) x x' c) ∧
      (n % 2 = 1 → ∃ x c, OddValueOut rd (out * gen ^ 6) (carry * gen ^ (n / 2 + 1))
        (msg * gen ^ ((11 + 3 * n) / 2)) x c) ∧
      (n % 2 = 0 → ∃ v, LoadHolds rd carry (n / 2 + 1) v ∧
        LoadHolds rd msg ((11 + 3 * n) / 2 + 2) v)) ↔
      ReadsAt rd (msg * gen ^ 2)
          (cellsOfDigits (claimDigits n [r0, r1, r2, r3, r4] xs) ((11 + 3 * n) / 2 + 1)) ∧
        ReadsAt rd carry (carryCells (claimDigits n [r0, r1, r2, r3, r4] xs) (n / 2 + 1)) := by
  have hm : ∀ (k : ℕ) (v : E), LoadHolds rd (msg * gen ^ 2) k v ↔ LoadHolds rd msg (2 + k) v :=
    fun k v ↦ loadHolds_mul_gen_pow rd msg 2 k v
  have hel' : ∀ k (hk : k < xs.length), k < 2 * (n / 2 + 1) → LoadHolds rd el k xs[k] :=
    loadHolds_of_take hel
  rcases Nat.mod_two_eq_zero_or_one n with hpar | hpar
  · -- an even number of variables
    have hlay := even_layout h0 h1 h2 h3 h4 n xs hel' (cells := msg * gen ^ 2) (carry := carry)
      (by omega) (by omega)
    rw [show 3 + 3 * (n / 2 + 1) = (11 + 3 * n) / 2 + 1 by omega] at hlay
    rw [← hlay]
    simp only [hm]
    rw [show 2 + (2 + 3 * (n / 2 + 1)) = (11 + 3 * n) / 2 + 2 by omega]
    constructor
    · rintro ⟨g0, g1, gc, gp, -, ge⟩
      exact ⟨g0, g1, gc, gp, ge hpar⟩
    · rintro ⟨g0, g1, gc, gp, ge⟩
      exact ⟨g0, g1, gc, gp, fun h ↦ absurd h (by omega), fun _ ↦ ge⟩
  · -- an odd number of variables
    have hlay := odd_layout h0 h1 h2 h3 h4 n xs hel' (cells := msg * gen ^ 2) (carry := carry)
      (dst := out) (d := 6) (by omega)
      (by rw [show 2 * (n / 2 + 1) = n + 1 by omega]; exact hv hpar)
    rw [show 5 + 3 * (n / 2 + 1) = (11 + 3 * n) / 2 + 1 by omega] at hlay
    rw [← hlay]
    simp only [hm]
    rw [show 2 + (2 + 3 * (n / 2 + 1)) = (11 + 3 * n) / 2 by omega,
      show 2 + (3 + 3 * (n / 2 + 1)) = (11 + 3 * n) / 2 + 1 by omega,
      show 2 + (4 + 3 * (n / 2 + 1)) = (11 + 3 * n) / 2 + 2 by omega]
    simp only [oddValueOut_shift]
    constructor
    · rintro ⟨g0, g1, gc, gp, go, -⟩
      exact ⟨g0, g1, gc, gp, go hpar⟩
    · rintro ⟨g0, g1, gc, gp, go⟩
      exact ⟨g0, g1, gc, gp, fun _ ↦ go, fun h ↦ absurd h (by omega)⟩

/-! ## The claim, walked -/

/-- **A claim record's cells** from the root's lanes, the two elements and the hashes' words: the
root's five lanes, the out-of-domain value, the value, the seed's three cells and the hash's five
lanes. -/
def claimOutCells (rs : List ℕ) (x0 xv h01 h23 h45 s01 s23 s45 : E) : List E :=
  rs.map (word · 0) ++ [x0, xv, s01, s23, ofK (s45.limb 0), ofK (h01.limb 0), ofK (h01.limb 1),
    ofK (h23.limb 0), ofK (h23.limb 1), ofK (h45.limb 0)]

/-- **What `pcs_claim` establishes of a claim of `2^n` words**, before its hashes are read: the
root's five lanes `rs` as numbers, the `n + 2` elements `xs`, the message cells at `msg` (the
tag's two, then the claim's bytes' cells), the elements its pairs pop in a buffer (all of them at
an even size, all but the value at an odd one), the two hashes' relations on those cells with
their words' top limbs zero, the record at `out`, the point at `point`, and each coordinate of the
out-of-domain point by its relation. -/
structure ClaimWalk (rd : Reader) (n : ℕ) (tabs point oodp out : E) (rs : List ℕ) (xs : List E)
    (msg h01 h23 h45 s01 s23 s45 : E) : Prop where
  rs_length : rs.length = 5
  rs_lt : ∀ r ∈ rs, r < 2 ^ 64
  xs_length : xs.length = n + 2
  tag0 : LoadHolds rd msg 0 (word 3266028167502062956 469919427683)
  tag1 : LoadHolds rd msg 1 (word 0 0)
  cells : ReadsAt rd (msg * gen ^ 2)
    (cellsOfDigits (claimDigits n rs xs) ((11 + 3 * n) / 2 + 1))
  work : ∃ el carry, ReadsAt rd el (xs.take (2 * (n / 2 + 1))) ∧
    ReadsAt rd carry (carryCells (claimDigits n rs xs) (n / 2 + 1))
  keccak : coreProgram.Rel rd fn_idx% «pcs_keccak»
    [msg, (claimShape n).getD 3 0, (claimShape n).getD 4 0, (claimShape n).getD 7 0,
      (claimShape n).getD 8 0] [h01, h23, h45]
  shake : coreProgram.Rel rd fn_idx% «pcs_shake»
    [msg * gen ^ 2, (claimShape n).getD 5 0, (claimShape n).getD 6 0, (claimShape n).getD 9 0]
    [s01, s23, s45]
  top : h01.limb 2 = 0 ∧ h23.limb 2 = 0 ∧ h45.limb 2 = 0 ∧ s45.limb 2 = 0
  out : ReadsAt rd out
    (claimOutCells rs (xs.getD 0 0) (xs.getD (n + 1) 0) h01 h23 h45 s01 s23 s45)
  point : ReadsAt rd point ((xs.drop 1).take n)
  ood : ∀ b < n, ∃ w, coreProgram.Rel rd fn_idx% «pcs_ood_coordinate»
    (tabs :: cellsOfDigits (oodDigits n rs) 4 ++ [gen ^ b]) [w] ∧ LoadHolds rd oodp b w


/-- The record's fifteen cells lie at `out` exactly when each is loaded there. -/
theorem readsAt_claimOut {rd : Reader} {out : E} {R0 R1 R2 R3 R4 : ℕ}
    {x0 xv h01 h23 h45 s01 s23 s45 : E} :
    ReadsAt rd out (claimOutCells [R0, R1, R2, R3, R4] x0 xv h01 h23 h45 s01 s23 s45) ↔
      LoadHolds rd out 0 (word R0 0) ∧ LoadHolds rd out 1 (word R1 0) ∧
        LoadHolds rd out 2 (word R2 0) ∧ LoadHolds rd out 3 (word R3 0) ∧
        LoadHolds rd out 4 (word R4 0) ∧ LoadHolds rd out 5 x0 ∧ LoadHolds rd out 6 xv ∧
        LoadHolds rd out 7 s01 ∧ LoadHolds rd out 8 s23 ∧ LoadHolds rd out 9 (ofK (s45.limb 0)) ∧
        LoadHolds rd out 10 (ofK (h01.limb 0)) ∧ LoadHolds rd out 11 (ofK (h01.limb 1)) ∧
        LoadHolds rd out 12 (ofK (h23.limb 0)) ∧ LoadHolds rd out 13 (ofK (h23.limb 1)) ∧
        LoadHolds rd out 14 (ofK (h45.limb 0)) := by
  have hl : (claimOutCells [R0, R1, R2, R3, R4] x0 xv h01 h23 h45 s01 s23 s45).length = 15 := rfl
  constructor
  · intro h
    exact ⟨h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega),
      h 5 (by omega), h 6 (by omega), h 7 (by omega), h 8 (by omega), h 9 (by omega),
      h 10 (by omega), h 11 (by omega), h 12 (by omega), h 13 (by omega), h 14 (by omega)⟩
  · rintro ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14⟩ k hk
    rw [hl] at hk
    interval_cases k
    exacts [g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14]

/-- Arm `i`'s word `k` is `pcs_claim_shape`'s. -/
theorem rowAt_eq {i : ℕ} (hi : i ≤ 16) (k : ℕ) : rowAt i k = (claimShape (16 + i)).getD k 0 := by
  have hrow : claimRows.getD i [] = claimShape (16 + i) := by
    rw [claimRows_eq, List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; omega),
      List.getElem_map, List.getElem_range]
  rw [rowAt, hrow]

/-- The points' loop's body at `g^b`: coordinate `b` of the point is element `b + 1`, and
coordinate `b` of the out-of-domain point is stored. -/
theorem oodBody_gen_pow (rd : Reader) (point el oodp tabs c0 c1 c2 c3 : E) (b : ℕ) :
    OodBody rd point el oodp tabs c0 c1 c2 c3 (gen ^ b) ↔
      ∃ v, LoadHolds rd el (b + 1) v ∧ LoadHolds rd point b v ∧
        ∃ w, coreProgram.Rel rd fn_idx% «pcs_ood_coordinate» [tabs, c0, c1, c2, c3, gen ^ b] [w] ∧
          LoadHolds rd oodp b w := by
  simp only [OodBody, loadHolds_mul_gen_pow, Nat.add_zero]

/-- **The walked body is the walked claim**, on a memory image and the window table. -/
theorem claimRaw_iff {rd : Reader} (hr : GrindImage rd) {tabs : E} (ht : WinTabs rd tabs)
    (nsel point oodp out : E) (rets : List E) :
    ClaimRaw rd nsel tabs point oodp out rets ↔
      rets = [] ∧ ∃ i, i ≤ 16 ∧ nsel = gen ^ i ∧ ∃ rs xs msg h01 h23 h45 s01 s23 s45,
        ClaimWalk rd (16 + i) tabs point oodp out rs xs msg h01 h23 h45 s01 s23 s45 := by
  have h16 : word 65536 0 = gen ^ 16 := word_two_pow (a := 16) (by norm_num)
  have h4 : word 4 0 = gen ^ 2 := word_two_pow (a := 2) (by norm_num)
  have hnv : ∀ {n : ℕ} (v : E), n ≤ 32 →
      (LoadHolds rd (tabs * gen ^ n) 0 v ↔ v = word n 0) := fun {n} v hn ↦ by
    rw [loadHolds_mul_gen_pow, Nat.add_zero, word_eOfNat]
    have ht' := ht n (lt_of_le_of_lt hn (by decide))
    exact ⟨fun h ↦ loadHolds_unique h ht', fun h ↦ h ▸ ht'⟩
  constructor
  · rintro ⟨msg, hm0, hm1, -, -, -, -, -, -, r0, a0, a1, a2, a3, a4, hl0, ho0, r1, b0, b1, b2, b3,
      b4, hl1, ho1, r2, d0, d1, d2, d3, d4, hl2, ho2, r3, e0, e1, e2, e3, e4, hl3, ho3, r4, f0, f1,
      f2, f3, f4, hl4, ho4, nv, hv, hc0, hc1, carry, hca, i, hi, hn, harm⟩
    rw [← gen_pow_eq_ofK] at hn
    subst hn
    rw [h16, ← pow_add, Nat.add_comm i 16] at hv harm
    obtain rfl := (hnv nv (by omega)).mp hv
    -- the root's lanes, as numbers
    obtain ⟨-, hp0⟩ := (pcs_lane_holds hr ht r0 _).mp hl0
    obtain ⟨-, hp1⟩ := (pcs_lane_holds hr ht r1 _).mp hl1
    obtain ⟨-, hp2⟩ := (pcs_lane_holds hr ht r2 _).mp hl2
    obtain ⟨-, hp3⟩ := (pcs_lane_holds hr ht r3 _).mp hl3
    obtain ⟨-, hp4⟩ := (pcs_lane_holds hr ht r4 _).mp hl4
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
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hp0
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hp1
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hp2
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hp3
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hp4
    -- the arm and the tail
    obtain ⟨el, hpairs, hodd, heven, htail⟩ := (claimArm_iff hr ht hi).mp harm
    obtain ⟨rfl, h01, h23, h45, s01, s23, s45, hk, hs, htop,
        ⟨x0, hx0, o5, o7, o8, o9, o10, o11, o12, o13, o14⟩, hood⟩ :=
      (claimTail_iff (n := 16 + i) (by unfold ordG; omega)).mp htail
    rw [rowAt_eq hi, rowAt_eq hi, rowAt_eq hi, rowAt_eq hi] at hk
    rw [h4, rowAt_eq hi, rowAt_eq hi, rowAt_eq hi] at hs
    have hn32 : 16 + i ≤ 32 := by omega
    have hn16 : 16 ≤ 16 + i := by omega
    refine ⟨rfl, i, hi, rfl, ?_⟩
    generalize 16 + i = n at *
    -- the value, at the record's cell, and at an even size after the pairs' elements
    obtain ⟨xv, o6, hxv⟩ : ∃ xv, LoadHolds rd out 6 xv ∧
        (n % 2 = 0 → LoadHolds rd el (n + 1) xv) := by
      rcases Nat.mod_two_eq_zero_or_one n with hpar | hpar
      · obtain ⟨v, -, -, xv, g1, g2⟩ := heven hpar
        exact ⟨xv, g2, fun _ ↦ g1⟩
      · obtain ⟨x, c, ho⟩ := hodd hpar
        exact ⟨x, ((oddValueOut_shift rd out carry msg _ _ _ x c).mp ho).1,
          fun h ↦ absurd h (by omega)⟩
    -- the elements
    have helx : ∀ e < n + 1, ∃ v, LoadHolds rd el e v := by
      intro e he
      obtain ⟨x, x', c, hp⟩ := hpairs (e / 2) (by omega)
      obtain ⟨g0, g1, -⟩ := (pairOut_shift rd el _ carry (e / 2) x x' c).mp hp
      rcases Nat.mod_two_eq_zero_or_one e with hpar | hpar
      · exact ⟨x, (by omega : 2 * (e / 2) = e) ▸ g0⟩
      · exact ⟨x', (by omega : 2 * (e / 2) + 1 = e) ▸ g1⟩
    have hys := length_wordsAt rd el (n + 1)
    have hel0 := readsAt_wordsAt helx
    generalize wordsAt rd el (n + 1) = ys at hel0 hys
    have hxs : (ys ++ [xv]).length = n + 2 := by rw [List.length_append, hys]; rfl
    have hlast : (ys ++ [xv])[n + 1]? = some xv := by
      rw [List.getElem?_append_right (by omega), show n + 1 - ys.length = 0 by omega]
      rfl
    have hvx : (ys ++ [xv]).getD (n + 1) 0 = xv := by
      rw [List.getD_eq_getElem?_getD, hlast]
      rfl
    have hel : ReadsAt rd el ((ys ++ [xv]).take (2 * (n / 2 + 1))) := by
      intro k hk
      rw [List.length_take] at hk
      rw [List.getElem_take]
      rcases Nat.lt_or_ge k (n + 1) with h | h
      · rw [List.getElem_append_left (by omega)]
        exact hel0 k (by omega)
      · obtain rfl : k = n + 1 := by omega
        obtain ⟨_, e⟩ := List.getElem?_eq_some_iff.mp hlast
        rw [e]
        exact hxv (by omega)
    generalize ys ++ [xv] = xs at hxs hvx hel
    have helk := loadHolds_of_take hel
    have o6' : LoadHolds rd out 6 (xs.getD (n + 1) 0) := by
      rw [hvx]
      exact o6
    -- the cells
    obtain ⟨q0, q1, q2⟩ := head_cells hb0 hb1 hb2 hb3 hb4 (n := n) (by omega) xs (by omega)
    rw [q0] at hc0
    rw [q1] at hc1
    rw [q2] at hca
    obtain ⟨hcells, hcar⟩ := (layout_iff hb0 hb1 hb2 hb3 hb4 n xs hxs hel fun _ ↦ o6').mp
      ⟨hc0, hc1, hca, hpairs, hodd, fun h ↦
        let ⟨v, a, b, _⟩ := heven h
        ⟨v, a, b⟩⟩
    obtain rfl : x0 = xs.getD 0 0 := by
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact loadHolds_unique hx0 (helk 0 (by omega) (by omega))
    have hoc := ood_cells hb0 hb1 hb2 hb3 hb4 (n := n) (by omega)
    refine ⟨[R0, R1, R2, R3, R4], xs, msg, h01, h23, h45, s01, s23, s45, rfl, ?_, hxs, hm0, hm1,
      hcells, ⟨el, carry, hel, hcar⟩, hk, hs, htop,
      readsAt_claimOut.mpr
        ⟨ho0, ho1, ho2, ho3, ho4, o5, o6', o7, o8, o9, o10, o11, o12, o13, o14⟩,
      fun k hk' ↦ ?_, fun b hb ↦ ?_⟩
    · intro r hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl
      exacts [hb0, hb1, hb2, hb3, hb4]
    · have hkn : k < n := by
        rw [List.length_take, List.length_drop] at hk'
        omega
      obtain ⟨v, g1, g2, -⟩ := (oodBody_gen_pow rd point el oodp tabs _ _ _ _ k).mp (hood k hkn)
      obtain rfl := loadHolds_unique g1 (helk (k + 1) (by omega) (by omega))
      have e : ((xs.drop 1).take n)[k] = xs[k + 1]'(by omega) := by
        rw [List.getElem_take, List.getElem_drop]
        congr 1
        exact Nat.add_comm 1 k
      rw [e]
      exact g2
    · obtain ⟨v, -, -, w, gw, g3⟩ :=
        (oodBody_gen_pow rd point el oodp tabs _ _ _ _ b).mp (hood b hb)
      refine ⟨w, ?_, g3⟩
      rw [hoc]
      exact gw
  · rintro ⟨rfl, i, hi, rfl, rs, xs, msg, h01, h23, h45, s01, s23, s45, hw⟩
    obtain ⟨hrl, hrlt, hxs, hm0, hm1, hcells, ⟨el, carry, hel, hcar⟩, hk, hs, htop, hout, hpoint,
      hood⟩ := hw
    obtain ⟨R0, R1, R2, R3, R4, rfl⟩ : ∃ R0 R1 R2 R3 R4, rs = [R0, R1, R2, R3, R4] := by
      match rs, hrl with
      | [a, b, c, d, e], _ => exact ⟨a, b, c, d, e, rfl⟩
    have hb0 : R0 < 2 ^ 64 := hrlt R0 (by simp)
    have hb1 : R1 < 2 ^ 64 := hrlt R1 (by simp)
    have hb2 : R2 < 2 ^ 64 := hrlt R2 (by simp)
    have hb3 : R3 < 2 ^ 64 := hrlt R3 (by simp)
    have hb4 : R4 < 2 ^ 64 := hrlt R4 (by simp)
    have hlane : ∀ {R : ℕ}, R < 2 ^ 64 →
        coreProgram.Rel rd fn_idx% «pcs_lane» [tabs, word R 0] (lanePieces R) := fun {R} hR ↦
      (pcs_lane_holds hr ht _ _).mpr ⟨isInK_word R, by rw [kToNat_word hR]⟩
    obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14⟩ :=
      readsAt_claimOut.mp hout
    have harm := fun c0 c1 c2 c3 ↦ claimArm_iff hr ht hi (rd := rd) (tabs := tabs)
      (point := point) (oodp := oodp) (out := out) (msg := msg) (carry := carry) (c0 := c0)
      (c1 := c1) (c2 := c2) (c3 := c3) (rets := [])
    have htail := fun el c0 c1 c2 c3 ↦ claimTail_iff (rd := rd) (tabs := tabs) (point := point)
      (oodp := oodp) (out := out) (msg := msg) (el := el) (c0 := c0) (c1 := c1) (c2 := c2)
      (c3 := c3) (kp := rowAt i 3) (ks := rowAt i 4) (pad0 := rowAt i 7) (pad1 := rowAt i 8)
      (sp := rowAt i 5) (ss := rowAt i 6) (spad := rowAt i 9) (rets := []) (n := 16 + i)
      (by unfold ordG; omega)
    rw [← rowAt_eq hi, ← rowAt_eq hi, ← rowAt_eq hi, ← rowAt_eq hi] at hk
    rw [← h4, ← rowAt_eq hi, ← rowAt_eq hi, ← rowAt_eq hi] at hs
    have hn32 : 16 + i ≤ 32 := by omega
    have hn16 : 16 ≤ 16 + i := by omega
    have hi17 : i < 17 := by omega
    have hsel : gen ^ i * word 65536 0 = gen ^ (16 + i) := by rw [h16, ← pow_add, Nat.add_comm]
    generalize 16 + i = n at *
    obtain ⟨q0, q1, q2⟩ := head_cells hb0 hb1 hb2 hb3 hb4 (n := n) (by omega) xs (by omega)
    have helk := loadHolds_of_take hel
    obtain ⟨hc0, hc1, hca, hpairs, hodd, heven⟩ :=
      (layout_iff hb0 hb1 hb2 hb3 hb4 n xs hxs hel fun _ ↦ o6).mpr ⟨hcells, hcar⟩
    have hoc := ood_cells hb0 hb1 hb2 hb3 hb4 (n := n) (by omega)
    rw [← q0] at hc0
    rw [← q1] at hc1
    rw [← q2] at hca
    refine ⟨msg, hm0, hm1, (rangeCheck_gen_iff hr (K := 17) (by norm_num) (by norm_num) hi17
      (show word 65536 0 = gen ^ (17 - 1) from h16) _).mpr ?_⟩
    refine ⟨word R0 0, _, _, _, _, _, hlane hb0, o0, word R1 0, _, _, _, _, _, hlane hb1, o1,
      word R2 0, _, _, _, _, _, hlane hb2, o2, word R3 0, _, _, _, _, _, hlane hb3, o3,
      word R4 0, _, _, _, _, _, hlane hb4, o4, word n 0, ?_, hc0, hc1, carry, hca, i, by omega,
      gen_pow_eq_ofK i, ?_⟩
    · rw [hsel]
      exact (hnv _ hn32).mpr rfl
    · rw [hsel]
      refine (harm _ _ _ _).mpr
          ⟨el, hpairs, hodd, fun h ↦ ?_, (htail el _ _ _ _).mpr ⟨rfl, h01, h23, h45, s01,
        s23, s45, hk, hs, htop, ⟨_, helk 0 (by omega) (by omega), ?_, o7, o8,
        o9, o10, o11, o12, o13, o14⟩, fun b hb ↦ ?_⟩⟩
      · obtain ⟨v, hv1, hv2⟩ := heven h
        refine ⟨v, hv1, hv2, _, helk (n + 1) (by omega) (by omega), ?_⟩
        rw [← List.getD_eq_getElem xs 0 (by omega : n + 1 < xs.length)]
        exact o6
      · rw [← List.getD_eq_getElem xs 0 (by omega : 0 < xs.length)]
        exact o5
      · obtain ⟨w, gw, g3⟩ := hood b hb
        rw [hoc] at gw
        refine (oodBody_gen_pow rd point el oodp tabs _ _ _ _ b).mpr
          ⟨xs[b + 1]'(by omega), helk (b + 1) (by omega) (by omega), ?_, w, gw, g3⟩
        have hp := hpoint b (by rw [List.length_take, List.length_drop]; omega)
        have e : ((xs.drop 1).take n)[b]'(by rw [List.length_take, List.length_drop]; omega) =
            xs[b + 1]'(by omega) := by
          rw [List.getElem_take, List.getElem_drop]
          congr 1
          exact Nat.add_comm 1 b
        rw [e] at hp
        exact hp

/-- **`pcs_claim`'s core IR is the walked claim**, on a memory image and the window table: it
returns nothing, `nsel` is `g^i` for a size `16 + i` of leanPCS, and the claim is read and laid
out (`ClaimWalk`). -/
theorem pcs_claim_holds {rd : Reader} (hr : GrindImage rd) {tabs : E} (ht : WinTabs rd tabs)
    (nsel point oodp out : E) (rets : List E) :
    coreProgram.Rel rd fn_idx% «pcs_claim» [nsel, tabs, point, oodp, out] rets ↔
      rets = [] ∧ ∃ i, i ≤ 16 ∧ nsel = gen ^ i ∧ ∃ rs xs msg h01 h23 h45 s01 s23 s45,
        ClaimWalk rd (16 + i) tabs point oodp out rs xs msg h01 h23 h45 s01 s23 s45 :=
  (pcs_claim_raw rd nsel tabs point oodp out rets).trans
      (claimRaw_iff hr ht nsel point oodp out rets)

end
end LeanVM.Guest.B1.Pcs
