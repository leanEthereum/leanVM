/-
  LeanVM.Semantics.KeccakCells

  The thirteen cells of a `KECCAK` instruction: the cells holding a state's lanes in a layout,
  the state they hold, and what `execute` checks of a `KECCAK` instruction.
-/

module

import LeanVM.Semantics.Lemmas
public import Statement.LeanIsa
public import Statement.Verifier.Layout
public import LeanVM.Facts.IsaWith
import LeanVM.KernelRfl
import LeanVM.Parameters.Field
import LeanVM.Guest.Value.FieldBits
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The cells of `KECCAK`

`KECCAK` reads thirteen cells holding a Keccak state, two lanes to a cell, in one of two layouts
(`cellLanes`), and writes the first one, two or thirteen of the thirteen cells of the
permutation, or windows of it (`Statement.LeanIsa`). This module names the cells holding given
lanes in a layout (`laneCells`: a limb holding no lane reads `free`), and proves the facts
the arithmetization needs:

* `stateOfCells_laneCells`: the state the cells hold is the lanes, whatever the free limb;
* `cellsOfState_eq_laneCells`: the cells `KECCAK` writes are `laneCells` of the output state,
  the free limb zero;
* `laneCells_eq_iff`: two such cell lists (free limb zero) are equal exactly when their lanes
  are, since every lane sits in exactly one limb;
* `windowCells_eq_pieceCells`: the windows are the output's pieces (`statePieces`, the output
  words past the lanes) at their bits, `x^(16m)` times a piece in limb `t` of a value's pair, with
  the padding byte where it falls (`pieceCells`, the forms `flushes_keccak` writes);

and `execute_keccak_eq_some_iff`, `execute` of a `KECCAK` as reads and the relation.
-/

namespace LeanVM.Semantics

open LeanVM.Parameters LeanVM.Protocol.Verifier

@[expose] public section

/-- The limb of a cell holding lane `l?` of the lanes `L`: `free` where the limb holds no lane. -/
def laneLimb (L : Fin 25 → K) (free : K) : Option ℕ → K
  | some l => if h : l < 25 then L ⟨l, h⟩ else 0
  | none => free

/-- The thirteen cells holding the lanes `L` in the layout `odd`: two lanes to a cell, one per
limb, the limb holding no lane `free`. -/
def laneCells (L : Fin 25 → K) (odd : Bool) (free : K) (c : Fin 13) : E :=
  E.ofLimbs (laneLimb L free (cellLanes odd c).1) (laneLimb L free (cellLanes odd c).2)

/-- The state of the lanes `L`, each as a 64-bit lane. -/
def laneState (L : Fin 25 → K) : KeccakState := Vector.ofFn fun l ↦ (L l).lane

/-- The lanes of a state, as `K` words. -/
def stateLanes (S : KeccakState) (l : Fin 25) : K := K.ofLane (Keccak.lane S l)

theorem laneState_stateLanes (S : KeccakState) : laneState (stateLanes S) = S := by
  apply Vector.ext
  intro i hi
  simp [laneState, stateLanes, Keccak.lane, Array.getD_eq_getD_getElem?]

theorem stateLanes_laneState (L : Fin 25 → K) : stateLanes (laneState L) = L := by
  funext l
  simp [laneState, stateLanes, Keccak.lane, Array.getD_eq_getD_getElem?]

/-! ## The three facts -/

/-- **The state the cells hold is the lanes**, whatever the limb holding no lane holds. -/
theorem stateOfCells_laneCells (L : Fin 25 → K) (odd : Bool) (free : K) :
    stateOfCells (laneCells L odd free) odd = laneState L := by
  -- both sides reduce to the same vector of lanes
  cases odd <;> kernel_rfl

/-- **The cells `KECCAK` writes** are the cells of the state's lanes, the free limb zero. -/
theorem cellsOfState_eq_laneCells (S : KeccakState) (odd : Bool) :
    cellsOfState S odd = laneCells (stateLanes S) odd 0 := by
  funext c
  cases odd <;> fin_cases c <;> simp [cellsOfState, laneCells, cellLanes, laneLimb, stateLanes]

/-- **Cells with the free limb zero are equal exactly when their lanes are**: every lane sits in
one limb of one cell, in either layout. -/
theorem laneCells_eq_iff {L L' : Fin 25 → K} {odd : Bool} :
    laneCells L odd 0 = laneCells L' odd 0 ↔ L = L' := by
  constructor
  · intro h
    have hs := congrArg (fun cells ↦ stateOfCells cells odd) h
    simp only [stateOfCells_laneCells] at hs
    rw [← stateLanes_laneState L, ← stateLanes_laneState L', hs]
  · rintro rfl
    rfl

/-- The limb of the cells that holds no lane in the layout `odd`: cell `8`'s high limb in the even
layout, cell `0`'s low limb in the odd one. -/
def freeLimb (cells : Fin 13 → E) (odd : Bool) : K :=
  if odd then (cells 0).limb 0 else (cells 8).limb 1

/-- **Cells are the cells of the lanes they hold**, the limb holding no lane theirs. -/
theorem laneCells_stateOfCells (cells : Fin 13 → E) (odd : Bool) :
    laneCells (stateLanes (stateOfCells cells odd)) odd (freeLimb cells odd) = cells := by
  funext c
  apply E.ext
  intro i
  -- each limb of each cell reduces to the limb it was read from
  cases odd <;> fin_cases c <;> fin_cases i <;> kernel_rfl

/-! ## Windows

The windows at byte `2k` (`windowCells`) hold the output's six values (`windowValue`), each its
nine pieces of sixteen bits (`keccakOutputWord`'s words past the lanes), from byte `2k` of the four
limbs of its pair on: limb `t` of value `v`'s pair is `Σ x^(16m)·piece_p` over the pieces
`p = 9v + 4t + m - k` it holds (`windowPieces`), and with the padding byte `x^b` where it falls
(`padBit`): the form `flushes_keccak` writes. -/

/-- The pieces of a state, the output words `25 + p` (`keccakOutputWord`), as `K` words. -/
def statePieces (S : KeccakState) (p : Fin 54) : K := K.ofBits (keccakOutputWord S (25 + p))

/-- Piece `p` of the pieces `P`, zero past them. -/
def pieceAt (P : Fin 54 → K) (p : ℕ) : K := if h : p < 54 then P ⟨p, h⟩ else 0

/-- The padding byte in limb `t` of a window at byte `2k`, with `pad`, where it falls: `x^b` at its
bit `b` (`padBit`), else zero. -/
def padTerm (pad : Bool) (t k : ℕ) : K :=
  if pad then ((padBit t k).map (g ^ ·)).getD 0 else 0

/-- Limb `t` of value `v`'s window at byte `2k` of the pieces `P`: each piece it holds at its bits
(`windowPieces`), and with `pad` the padding byte (`padTerm`). -/
def pieceLimb (P : Fin 54 → K) (pad : Bool) (v k t : ℕ) : K :=
  ((windowPieces v t k).map fun pm ↦ g ^ (16 * pm.2) * pieceAt P pm.1).sum + padTerm pad t k

/-- The cells of the windows `w` of the pieces `P`: each value's window in its pair
(`keccakValueOfCell`), `c8` at cell `8`, which is in no pair. -/
def pieceCells (P : Fin 54 → K) (w : KeccakWindow) (c8 : E) (c : Fin 13) : E :=
  match keccakValueOfCell c.val with
  | some (v, h) => E.ofLimbs (pieceLimb P w.pad v w.k (2 * h)) (pieceLimb P w.pad v w.k (2 * h + 1))
  | none => c8

/-- A sum of words with disjoint bits is their exclusive or. -/
theorem two_pow_mul_add_eq_xor {s a b : ℕ} (ha : a < 2 ^ s) :
    2 ^ s * b + a = 2 ^ s * b ^^^ a := by
  have h := Nat.two_pow_add_eq_or_of_lt ha b
  rw [h]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, Nat.testBit_xor]
  by_cases hj : j < s
  · rw [Nat.testBit_two_pow_mul, show decide (s ≤ j) = false by simp; omega]
    simp
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    simp

/-- `x^s · q` for `q` below `2^(64 - s)` is the shifted word. -/
private theorem ofBits_shift {s q : ℕ} (hq : 2 ^ s * q < 2 ^ 64) :
    K.ofBits (2 ^ s * q) = g ^ s * K.ofBits q := by
  have hs : s < 64 ∨ q = 0 := by
    rcases Nat.eq_zero_or_pos q with h | h
    · exact Or.inr h
    · left
      by_contra hs
      have : 2 ^ 64 ≤ 2 ^ s * q :=
        le_trans (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.le_mul_of_pos_right _ h)
      omega
  rcases hs with hs | rfl
  · rw [LeanVM.Guest.Value.g_pow_eq_ofBits hs, LeanVM.Guest.Value.ofBits_two_pow_mul hq]
  · simp [K.ofBits_zero]

/-- A word below `2^s` plus `x^s` times a word: their bits are disjoint. -/
theorem ofBits_add_two_pow_mul {s a b : ℕ} (ha : a < 2 ^ s) (hb : 2 ^ s * b < 2 ^ 64) :
    K.ofBits (a + 2 ^ s * b) = K.ofBits a + g ^ s * K.ofBits b := by
  rw [add_comm, two_pow_mul_add_eq_xor ha, K.ofBits_xor, ofBits_shift hb, add_comm]

/-- Four sixteen-bit words, as one word: `Σ x^(16m)·d_m`. -/
theorem ofBits_quad {d0 d1 d2 d3 : ℕ} (h0 : d0 < 2 ^ 16) (h1 : d1 < 2 ^ 16) (h2 : d2 < 2 ^ 16)
    (h3 : d3 < 2 ^ 16) :
    K.ofBits (d0 + 2 ^ 16 * d1 + 2 ^ 32 * d2 + 2 ^ 48 * d3) =
      K.ofBits d0 + g ^ 16 * K.ofBits d1 + g ^ 32 * K.ofBits d2 + g ^ 48 * K.ofBits d3 := by
  rw [ofBits_add_two_pow_mul (by omega) (by omega), ofBits_add_two_pow_mul (by omega) (by omega),
    ofBits_add_two_pow_mul (by omega) (by omega)]

/-- Piece `p` of the lanes `a0, a1, a2`, bits `16p … 16p + 15`, as a number. -/
private def pieceNat (a0 a1 a2 p : ℕ) : ℕ := [a0, a1, a2].getD (p / 4) 0 / 2 ^ (16 * (p % 4)) % 2 ^ 16

/-- The digit at bit `16m` of limb `t` of a window at byte `2k`: the value's piece
`4t + m - k` where there is one, the padding byte's `1` right after it with `pad`, else zero. -/
private def windowDigit (a0 a1 a2 : ℕ) (pad : Bool) (k t m : ℕ) : ℕ :=
  if k ≤ 4 * t + m ∧ 4 * t + m - k < 9 then pieceNat a0 a1 a2 (4 * t + m - k)
  else if pad ∧ 4 * t + m = k + 9 then 1 else 0

private theorem windowDigit_lt (a0 a1 a2 : ℕ) (pad : Bool) (k t m : ℕ) :
    windowDigit a0 a1 a2 pad k t m < 2 ^ 16 := by
  unfold windowDigit pieceNat; split
  · omega
  · split <;> omega

/-- The window's limb `t` at byte `2k` as numbers: `Σ 2^(16m)·d_m`, the bits `64t … 64t + 63` of the
window's value, with the padding byte. -/
private theorem windowLimb_nat (a0 a1 a2 : ℕ) (h0 : a0 < 2 ^ 64) (h1 : a1 < 2 ^ 64) (pad : Bool)
    (k t : ℕ) (hk : k < 8) (hpad : pad = true → k < 7) (ht : t < 4) :
    ((a0 + 2 ^ 64 * a1 + 2 ^ 128 * (a2 % 2 ^ 16)) * 2 ^ (16 * k) +
      pad.toNat * 2 ^ (8 * (2 * k + 18))) / 2 ^ (64 * t) % 2 ^ 64 =
      windowDigit a0 a1 a2 pad k t 0 + 2 ^ 16 * windowDigit a0 a1 a2 pad k t 1 +
        2 ^ 32 * windowDigit a0 a1 a2 pad k t 2 + 2 ^ 48 * windowDigit a0 a1 a2 pad k t 3 := by
  cases pad
  · interval_cases k <;> interval_cases t <;> simp [windowDigit, pieceNat] <;> omega
  · have hk7 := hpad rfl
    interval_cases k <;> interval_cases t <;> simp [windowDigit, pieceNat] <;> omega

/-- `windowPieces` of value `v` are value `0`'s, `9v` further on. -/
theorem windowPieces_eq (v t k : ℕ) :
    windowPieces v t k = (windowPieces 0 t k).map fun pm ↦ (9 * v + pm.1, pm.2) := by
  unfold windowPieces
  rw [List.map_filterMap]
  refine List.filterMap_congr fun m _ ↦ ?_
  by_cases h : k ≤ 4 * t + m ∧ 4 * t + m - k < 9 <;> simp [h, keccakValuePieces]

/-- **A window's limb is its pieces at their bits**, for any value: limb `t` of the window at byte
`2k` of the value whose lanes are `a0, a1, a2`, its pieces `Q q`. -/
private theorem windowLimb_eq (Q : ℕ → K) (a0 a1 a2 : ℕ) (h0 : a0 < 2 ^ 64) (h1 : a1 < 2 ^ 64)
    (hQ : ∀ q, q < 9 → Q q = K.ofBits (pieceNat a0 a1 a2 q)) (pad : Bool) (k t : ℕ) (hk : k < 8)
    (hpad : pad = true → k < 7) (ht : t < 4) :
    K.ofBits (((a0 + 2 ^ 64 * a1 + 2 ^ 128 * (a2 % 2 ^ 16)) * 2 ^ (16 * k) +
      pad.toNat * 2 ^ (8 * (2 * k + 18))) / 2 ^ (64 * t)) =
      ((windowPieces 0 t k).map fun pm ↦ g ^ (16 * pm.2) * Q pm.1).sum + padTerm pad t k := by
  rw [← K.ofBits_mod, windowLimb_nat _ _ _ h0 h1 _ _ _ hk hpad ht,
    ofBits_quad (windowDigit_lt ..) (windowDigit_lt ..) (windowDigit_lt ..) (windowDigit_lt ..)]
  cases pad
  · interval_cases k <;> interval_cases t <;>
      simp [windowPieces, windowDigit, hQ, padTerm, keccakValuePieces, K.ofBits_zero,
        List.range_succ] <;> ring
  · have hk7 := hpad rfl
    interval_cases k <;> interval_cases t <;>
      simp [windowPieces, windowDigit, hQ, padTerm, padBit, padWindows, keccakValuePieces,
        K.ofBits_zero, K.ofBits_one, List.range_succ] <;> ring

/-- The pieces of value `v` of a state are those of its lanes from `keccakValueOffsets[v] / 8`. -/
private theorem statePieces_value (S : KeccakState) (v : ℕ) (hv : v < 6) (q : ℕ) (hq : q < 9) :
    pieceAt (statePieces S) (9 * v + q) =
      K.ofBits (pieceNat (Keccak.lane S (keccakValueOffsets.getD v 0 / 8)).toNat
        (Keccak.lane S (keccakValueOffsets.getD v 0 / 8 + 1)).toNat
        (Keccak.lane S (keccakValueOffsets.getD v 0 / 8 + 2)).toNat q) := by
  interval_cases v <;> interval_cases q <;> rfl

/-- The value a cell's pair holds, as `keccakValueOfCell` reads it: a value below `6`, a place
below `2`; cell `8` is in none. -/
private theorem keccakValueOfCell_cases_b : ∀ c : Fin 13, (match keccakValueOfCell c.val with
    | some (v, h) => decide (v < 6 ∧ h < 2)
    | none => decide (c.val = 8)) = true := by
  decide

theorem keccakValueOfCell_cases (c : Fin 13) : match keccakValueOfCell c.val with
    | some (v, h) => v < 6 ∧ h < 2
    | none => c.val = 8 := by
  have := keccakValueOfCell_cases_b c
  split at this <;> simpa using this

/-- **The windows are their pieces at their bits**: limb `t` of value `v`'s window at byte `2k` of a
state is `pieceLimb` of its pieces, and cell `8` holds its lane `16` in the even layout. -/
theorem windowCells_eq_pieceCells (w : KeccakWindow) (S : KeccakState) :
    windowCells w S = pieceCells (statePieces S) w (cellsOfState S false 8) := by
  have hpad : w.pad = true → w.k.val < 7 := by
    cases w <;> simp [KeccakWindow.pad, KeccakWindow.k]
  have hlimb : ∀ v, v < 6 → ∀ t, t < 4 →
      K.ofBits ((windowValue S v * 2 ^ (16 * w.k.val) + w.pad.toNat * 2 ^ (8 * (2 * w.k.val + 18))) /
        2 ^ (64 * t)) = pieceLimb (statePieces S) w.pad v w.k t := by
    intro v hv t ht
    rw [pieceLimb, windowPieces_eq, List.map_map]
    exact windowLimb_eq (fun q ↦ pieceAt (statePieces S) (9 * v + q)) _ _ _ (UInt64.toNat_lt _)
      (UInt64.toNat_lt _) (statePieces_value S v hv) _ _ _ w.k.isLt hpad ht
  funext c
  have hc := keccakValueOfCell_cases c
  rcases he : keccakValueOfCell c.val with _ | ⟨v, h⟩ <;> rw [he] at hc <;> dsimp only at hc
  · obtain ⟨c, hc'⟩ := c
    simp only at hc
    subst hc
    simp only [windowCells, pieceCells, he]
    rfl
  · simp only [windowCells, pieceCells, he]
    rw [hlimb v hc.1 _ (by omega), hlimb v hc.1 _ (by omega)]

/-- A window's limb that holds no piece and no padding byte is zero: in the first pair, the last
for `k + pad < 4`, the first for `k ≥ 4`. -/
theorem pieceCells_free (P : Fin 54 → K) (w : KeccakWindow) (c8 : E) :
    if w.k.val + w.pad.toNat < 4 then (pieceCells P w c8 1).limb 1 = 0
    else if 4 ≤ w.k.val then (pieceCells P w c8 0).limb 0 = 0 else True := by
  rcases w with ⟨k, hk⟩ | ⟨k, hk⟩ <;> interval_cases k <;>
    simp [pieceCells, keccakValueOfCell, keccakValueCells, pieceLimb, padTerm, padBit, padWindows,
      windowPieces, keccakValuePieces, KeccakWindow.k, KeccakWindow.pad, limb_ofLimbs,
      List.range_succ]

/-- **The deployed check implies the reduction-blind one**: the cells Keccak-f writes have their
free limb zero, and so has a window its limb that holds no piece and no padding byte. -/
theorem freeLimbZero_of_keccakCells {input output : Fin 13 → E} {mode : KeccakMode}
    (h : KeccakCellsRelation input output mode) : FreeLimbZero output mode := by
  cases mode with
  | cells inOdd outOdd outCells =>
    have ho : ∀ c : Fin 13, c.val < outCells.cellCount →
        output c = laneCells (stateLanes (keccakF1600 (stateOfCells input inOdd))) outOdd 0 c := by
      intro c hc; rw [h c hc]; simp only [keccakWrittenCells]; rw [cellsOfState_eq_laneCells]
    have h0 : 0 < outCells.cellCount := by cases outCells <;> decide
    cases outOdd
    · intro h8
      rw [ho 8 h8]; simp [laneCells, cellLanes, laneLimb, limb_ofLimbs]
    · show (output 0).limb 0 = 0
      rw [ho 0 h0]; simp [laneCells, cellLanes, laneLimb, limb_ofLimbs]
  | window inOdd wide w =>
    have hw := pieceCells_free (statePieces (keccakF1600 (stateOfCells input inOdd))) w
      (cellsOfState (keccakF1600 (stateOfCells input inOdd)) false 8)
    simp only [FreeLimbZero]
    rw [h 0 (by cases wide <;> simp [KeccakMode.cellCount]),
      h 1 (by cases wide <;> simp [KeccakMode.cellCount])]
    simp only [keccakWrittenCells, windowCells_eq_pieceCells]
    exact hw
  | place wide w =>
    have hw := pieceCells_free (statePieces (stateOfCells input false)) w
      (cellsOfState (stateOfCells input false) false 8)
    simp only [FreeLimbZero]
    rw [h 0 (by cases wide <;> simp [KeccakMode.cellCount]),
      h 1 (by cases wide <;> simp [KeccakMode.cellCount])]
    simp only [keccakWrittenCells, windowCells_eq_pieceCells]
    exact hw

/-! ## Reading the cells -/

/-- The fold of `readFirstCells` over a list of cells: it succeeds with `f` exactly when every
cell of the list below `n` reads `f` of it, and `f` is zero at every other cell. -/
theorem readFirstCells_fold_eq_some_iff (read : K → Option E) (fp : K) (offset : Fin 13 → K)
    (n : ℕ) : ∀ (cs : List (Fin 13)) (f : Fin 13 → E),
      cs.foldr (fun c (acc : Option (Fin 13 → E)) ↦ if c.val < n then (do
          let v ← read (fp * offset c)
          let rest ← acc
          pure fun c' ↦ if c' = c then v else rest c' : Option (Fin 13 → E)) else acc)
          (some fun _ ↦ 0) = some f ↔
        (∀ c ∈ cs, c.val < n → read (fp * offset c) = some (f c)) ∧
          ∀ c, (c ∈ cs → n ≤ c.val) → f c = 0
  | [], f => by
    simp only [List.foldr_nil, Option.some.injEq, List.not_mem_nil, implies_true, true_and,
      IsEmpty.forall_iff, forall_const]
    constructor
    · rintro rfl c; rfl
    · intro h; funext c; exact (h c).symm
  | c :: cs, f => by
    rw [List.foldr_cons]
    by_cases hcn : c.val < n
    · simp only [hcn, ↓reduceIte]
      constructor
      · intro h
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at h
        obtain ⟨v, hv, g, hg, rfl⟩ := h
        obtain ⟨hg1, hg2⟩ := (readFirstCells_fold_eq_some_iff read fp offset n cs g).mp hg
        refine ⟨?_, ?_⟩
        · intro c' hc' hn'
          by_cases hcc : c' = c
          · subst hcc; simpa using hv
          · simp only [hcc, ↓reduceIte]
            exact hg1 c' ((List.mem_cons.mp hc').resolve_left hcc) hn'
        · intro c' hc'
          have hne : c' ≠ c := fun h ↦ absurd (hc' (h ▸ List.mem_cons_self)) (by omega)
          simp only [hne, ↓reduceIte]
          exact hg2 c' fun h ↦ hc' (List.mem_cons_of_mem _ h)
      · rintro ⟨h1, h2⟩
        have hv := h1 c List.mem_cons_self hcn
        let g : Fin 13 → E := fun c' ↦ if c' ∈ cs ∧ c'.val < n then f c' else 0
        have hg : cs.foldr (fun c (acc : Option (Fin 13 → E)) ↦ if c.val < n then (do
            let v ← read (fp * offset c)
            let rest ← acc
            pure fun c' ↦ if c' = c then v else rest c' : Option (Fin 13 → E)) else acc)
            (some fun _ ↦ 0) = some g := by
          refine (readFirstCells_fold_eq_some_iff read fp offset n cs g).mpr ⟨?_, ?_⟩
          · intro c' hc' hn'
            simp only [g, hc', hn', and_self, ↓reduceIte]
            exact h1 c' (List.mem_cons_of_mem _ hc') hn'
          · intro c' hc'
            simp only [g]
            split_ifs with hm
            · exact absurd (hc' hm.1) (by omega)
            · rfl
        simp only [Option.bind_eq_bind, Option.pure_def] at hg ⊢
        rw [hv, Option.bind_some, hg, Option.bind_some, Option.some.injEq]
        funext c'
        by_cases hcc : c' = c
        · subst hcc; simp
        · simp only [hcc, ↓reduceIte, g]
          split_ifs with hm
          · rfl
          · refine (h2 c' fun h ↦ ?_).symm
            rcases List.mem_cons.mp h with h | h
            · exact absurd h hcc
            · by_contra hlt; exact hm ⟨h, by omega⟩
    · simp only [hcn, ↓reduceIte]
      rw [readFirstCells_fold_eq_some_iff read fp offset n cs f]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun c' hc' hn' ↦ ?_, fun c' hc' ↦ h2 c' fun h ↦ hc' (List.mem_cons_of_mem _ h)⟩
        rcases List.mem_cons.mp hc' with rfl | h
        · exact absurd hn' hcn
        · exact h1 c' h hn'
      · rintro ⟨h1, h2⟩
        refine ⟨fun c' hc' hn' ↦ h1 c' (List.mem_cons_of_mem _ hc') hn', fun c' hc' ↦ h2 c' ?_⟩
        intro h
        rcases List.mem_cons.mp h with rfl | h
        · omega
        · exact hc' h

/-- `readFirstCells` succeeds with `f` exactly when every cell below `n` reads `f` of it and `f` is
zero at every cell from `n` on. -/
theorem readFirstCells_eq_some_iff (read : K → Option E) (fp : K) (offset : Fin 13 → K) (n : ℕ)
    (f : Fin 13 → E) :
    readFirstCells read fp offset n = some f ↔
      (∀ c : Fin 13, c.val < n → read (fp * offset c) = some (f c)) ∧
        ∀ c : Fin 13, n ≤ c.val → f c = 0 := by
  unfold readFirstCells
  rw [readFirstCells_fold_eq_some_iff]
  simp [List.mem_finRange]

/-- `readFirstCells` of all thirteen cells succeeds with `f` exactly when every cell reads `f` of
it. -/
theorem readAllCells_eq_some_iff (read : K → Option E) (fp : K) (offset : Fin 13 → K)
    (f : Fin 13 → E) :
    readFirstCells read fp offset 13 = some f ↔ ∀ c, read (fp * offset c) = some (f c) := by
  rw [readFirstCells_eq_some_iff]
  exact ⟨fun h c ↦ h.1 c c.isLt, fun h ↦ ⟨fun c _ ↦ h c, fun c hc ↦ absurd c.isLt (by omega)⟩⟩

/-- **`execute` of a `KECCAK`**: the thirteen cells read and the first `mode.cellCount` cells
written exist, and the relation holds of them; the successor is the next instruction. A cell past
them is not read. -/
theorem execute_keccak_eq_some_iff {κ : ℕ} (mem : MemoryImage κ) (r : Registers K) (om : Fin 4 → K)
    (otail ob8 ocap oout : K) (mode : KeccakMode) (next : Registers K) :
    execute mem r (.keccak om otail ob8 ocap oout mode) = some next ↔
      ∃ input output : Fin 13 → E,
        (∀ c, mem.read (r.fp * keccakInputCellOffset om otail ob8 ocap c) = some (input c)) ∧
        (∀ c : Fin 13, c.val < mode.cellCount →
          mem.read (r.fp * (g ^ c.val * oout)) = some (output c)) ∧
        KeccakCellsRelation input output mode ∧ next = r.next := by
  simp only [execute, executeWith, Option.bind_eq_bind, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨input, hin, output, hout, u, hu, hn⟩
    unfold guard at hu
    split_ifs at hu with hc
    simp only [Option.pure_def, Option.some.injEq] at hn
    exact ⟨input, output, (readAllCells_eq_some_iff _ _ _ _).mp hin,
      ((readFirstCells_eq_some_iff _ _ _ _ _).mp hout).1, hc, hn.symm⟩
  · rintro ⟨input, output, hin, hout, hc, rfl⟩
    let output' : Fin 13 → E := fun c ↦ if c.val < mode.cellCount then output c else 0
    have hc' : KeccakCellsRelation input output' mode :=
      fun c h ↦ by simp only [output', h, ↓reduceIte]; exact hc c h
    refine ⟨input, (readAllCells_eq_some_iff _ _ _ _).mpr hin, output',
      (readFirstCells_eq_some_iff _ _ _ _ _).mpr ⟨fun c h ↦ ?_, fun c h ↦ ?_⟩, (), ?_, rfl⟩
    · simp only [output', h, ↓reduceIte]; exact hout c h
    · simp only [output']; split_ifs <;> first | omega | rfl
    · simp [guard, hc']

end
end LeanVM.Semantics
