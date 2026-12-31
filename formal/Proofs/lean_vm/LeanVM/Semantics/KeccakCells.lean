/-
  LeanVM.Semantics.KeccakCells

  The words of a `KECCAK` as the table holds them: the thirteen words a row's input lanes give in an input layout, the
  input `keccakInput` forms from them, the words an output layout writes, and the columns whose sums are their limbs.
-/

module

import LeanVM.Semantics.Lemmas
public import LeanVM.Semantics.KeccakBytes
public import Spec.Verifier.Layout
import LeanVM.Core.Value.FieldBits
import LeanVM.Parameters.Field
import Common.Lanes
import Mathlib.Tactic.FinCases
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases

/-!
# The words of `KECCAK`

`KECCAK` reads the thirteen words of its input state, each a run of its bytes that the layout gives
(`KeccakInputLayout.range`), and writes runs of its output's bytes (`KeccakOutputLayout.ranges`). The table holds
the input's and the output's lanes and their runs of bytes (`runWords`, `outputWords`), and a limb is
the sum of one or two of these, each times a power of `x` (`limbColumns`). Nothing here goes layout
by layout but finite tables of byte ranges, which `decide` checks:

* `stateWord_limb`, `keccakWritten_limb`: a limb of a word read or written is the sum of its columns,
  and `stateWord_last`, `keccakWritten_last` the two lanes of words `9` to `12`;
* `readCells_eq_some_iff`: reading the thirteen words succeeds exactly when each reads.
-/

namespace LeanVM.Semantics

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash

@[expose] public section

/-- The state of the lanes `L`, each as a 64-bit lane. -/
def laneState (L : Fin 25 → K) : KeccakState := Vector.ofFn fun l ↦ (L l).lane

/-- The lanes of a state, as `K` words. -/
def stateLanes (S : KeccakState) (l : Fin 25) : K := K.ofLane (Keccak.lane S l)

theorem laneState_stateLanes (S : KeccakState) : laneState (stateLanes S) = S := by
  apply Vector.ext
  intro i hi
  simp [laneState, stateLanes, Keccak.lane, Array.getD_eq_getD_getElem?]

/-! ## Lanes and words -/

/-- Lane `l` of a state, as a `K` word. -/
def laneK (S : KeccakState) (l : ℕ) : K := K.ofLane (Keccak.lane S l)

/-- Two states with the same `25` lanes are equal. -/
theorem state_ext {a b : KeccakState} (h : ∀ l < 25, Keccak.lane a l = Keccak.lane b l) :
    a = b := by
  apply Vector.ext
  intro i hi
  have := h i hi
  simpa [Keccak.lane, Array.getD_eq_getD_getElem?, hi] using this

theorem lane_ofFn (F : Fin 25 → UInt64) {j : ℕ} (hj : j < 25) :
    Keccak.lane (Vector.ofFn F) j = F ⟨j, hj⟩ := by
  simp [Keccak.lane, Array.getD_eq_getD_getElem?, hj]

/-- Output word `w` of a state (`outputWords`), as a `K` word. -/
def outputWordK (S : KeccakState) (w : ℕ) : K := K.ofLane ((outputWords S).getD w 0)

/-- Run word `v` (`runWords`) of the lanes `L` and the flag word `F`. -/
def runWordK (L : KeccakState) (F : K) (v : ℕ) : K := K.ofLane ((runWords L F.lane).getD v 0)

theorem K.ext_lane {a b : K} (h : a.lane = b.lane) : a = b := by
  cases a; cases b; simp_all

theorem E.ext_limbs {x z : E} (h0 : x.limb 0 = z.limb 0) (h1 : x.limb 1 = z.limb 1)
    (h2 : x.limb 2 = z.limb 2) : x = z := by
  rw [← ofLimbs_limb x, ← ofLimbs_limb z, h0, h1, h2]

/-! ## Runs of bytes

A limb, a run word and an output word are each a run `[a, b)` of a state's bytes (`runLimb`). -/

/-- Lane `l` of a state is its bytes `[8l, 8l + 8)`. -/
theorem runLimb_lane (S : KeccakState) {l : ℕ} (hl : l < 25) :
    runLimb (stateBytes S) (8 * l) (8 * l + 8) = laneK S l := by
  apply K.ext_lane
  apply eq_of_bytes
  intro k hk
  rw [byteOf_runLimb _ _ _ hk, ite_eq_left (by omega), getD_stateBytes _ (by omega), laneK,
    K.lane_ofLane, show (8 * l + k) / 8 = l by omega, show (8 * l + k) % 8 = k by omega]

/-- The bytes of a window's bits, `n` of them from byte `t` of the word, bytes `f` on of the slot. -/
private theorem byteOf_window (w : UInt64) {f n t j : ℕ} (hn : 0 < n) (hfn : f + n ≤ 8)
    (htn : t + n ≤ 8) (hj : j < 8) :
    byteOf ((if 8 * n < 64 then (w >>> (8 * f).toUInt64) &&&
      (((1 : UInt64) <<< (8 * n).toUInt64) - 1) else w >>> (8 * f).toUInt64) <<< (8 * t).toUInt64) j =
      if t ≤ j ∧ j < t + n then byteOf w (f + (j - t)) else 0 := by
  rw [byteOf_shiftLeft _ (by omega) hj]
  by_cases ht : t ≤ j
  · simp only [ht, ↓reduceIte, true_and]
    by_cases h8 : n < 8
    · rw [ite_eq_left (by omega), byteOf_and, byteOf_lowMask h8 (by omega)]
      by_cases hjn : j < t + n
      · rw [ite_eq_left (show j - t < n by omega), ite_eq_left hjn, UInt8.and_ff,
          byteOf_shiftRight _ (by omega) (by omega), ite_eq_left (by omega), Nat.add_comm]
      · rw [ite_eq_right (show ¬ j - t < n by omega), ite_eq_right hjn]
        simp
    · rw [ite_eq_right (by omega), byteOf_shiftRight _ (by omega) (by omega),
        ite_eq_left (by omega), ite_eq_left (by omega), Nat.add_comm]
  · rw [ite_eq_right ht, ite_eq_right (by omega)]

/-- **The windows of a run of bytes** (`byteWindows`) give the run. -/
theorem wordOf_byteWindows (S : KeccakState) {a b : ℕ} (hab : a < b) (h8 : b ≤ a + 8)
    (hb : b ≤ 200) :
    K.ofLane (wordOf (byteWindows a b) (Keccak.lane S)) = runLimb (stateBytes S) a b := by
  apply K.ext_lane
  apply eq_of_bytes
  intro j hj
  rw [byteOf_runLimb _ _ _ hj, K.lane_ofLane, byteWindows]
  have first := byteOf_window (Keccak.lane S (a / 8)) (f := a % 8)
    (n := min ((a / 8 + 1) * 8) b - a) (t := 0) (by omega) (by omega) (by omega) hj
  simp only [Nat.mul_zero] at first
  by_cases hs : min ((a / 8 + 1) * 8) b < b
  · have second := byteOf_window (Keccak.lane S (min ((a / 8 + 1) * 8) b / 8)) (f := 0)
      (n := b - min ((a / 8 + 1) * 8) b) (t := min ((a / 8 + 1) * 8) b - a) (by omega) (by omega)
      (by omega) hj
    simp only [Nat.mul_zero] at second
    simp only [hs, ↓reduceIte, wordOf, List.foldl_cons, List.foldl_nil, byteOf_xor, byteOf_zero,
      UInt8.zero_xor]
    rw [first, second]
    by_cases hjb : a + j < b
    · rw [ite_eq_left hjb, getD_stateBytes _ (by omega)]
      by_cases h : j < min ((a / 8 + 1) * 8) b - a
      · rw [ite_eq_left (by omega), ite_eq_right (by omega), UInt8.xor_zero,
          show (a + j) / 8 = a / 8 by omega, show (a + j) % 8 = a % 8 + (j - 0) by omega]
      · rw [ite_eq_right (by omega), ite_eq_left (by omega), UInt8.zero_xor,
          show (a + j) / 8 = min ((a / 8 + 1) * 8) b / 8 by omega,
          show (a + j) % 8 = 0 + (j - (min ((a / 8 + 1) * 8) b - a)) by omega]
    · rw [ite_eq_right hjb, ite_eq_right (by omega), ite_eq_right (by omega), UInt8.xor_zero]
  · simp only [hs, ↓reduceIte, wordOf, List.foldl_cons, List.foldl_nil, byteOf_xor, byteOf_zero,
      UInt8.zero_xor]
    rw [first]
    by_cases hjb : a + j < b
    · rw [ite_eq_left hjb, getD_stateBytes _ (by omega), ite_eq_left (by omega),
        show (a + j) / 8 = a / 8 by omega, show (a + j) % 8 = a % 8 + (j - 0) by omega]
    · rw [ite_eq_right hjb, ite_eq_right (by omega)]

/-- `x^(8s)` times a word whose top `s` bytes are zero is the word moved up `s` bytes. -/
private theorem gpow_mul_ofLane {w : UInt64} {s : ℕ} (hs : s < 8)
    (hw : ∀ k < 8, 8 - s ≤ k → byteOf w k = 0) :
    g ^ (8 * s) * K.ofLane w = K.ofLane (w <<< (8 * s).toUInt64) := by
  have hlt : 2 ^ (8 * s) * w.toNat < 2 ^ 64 := by
    rcases Nat.eq_zero_or_pos s with rfl | h0
    · simpa using w.toNat_lt
    · have hz : w >>> (8 * (8 - s)).toUInt64 = 0 := eq_of_bytes fun k hk ↦ by
        rw [byteOf_shiftRight _ (by omega) hk, byteOf_zero]
        split_ifs with h
        · exact hw _ h (by omega)
        · rfl
      have := congrArg UInt64.toNat hz
      rw [UInt64.toNat_shiftRight, Nat.toUInt64_eq,
        UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega), Nat.mod_eq_of_lt (by omega),
        Nat.shiftRight_eq_div_pow, UInt64.toNat_zero,
        Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)] at this
      calc 2 ^ (8 * s) * w.toNat < 2 ^ (8 * s) * 2 ^ (8 * (8 - s)) :=
            Nat.mul_lt_mul_of_pos_left this (Nat.two_pow_pos _)
        _ = 2 ^ 64 := by rw [← pow_add]; congr 1; omega
  have he : K.ofLane w = K.ofBits w.toNat := K.ext_lane (by simp [K.ofBits])
  rw [Core.Value.g_pow_eq_ofBits (by omega), he, Core.Value.ofBits_two_pow_mul hlt]
  apply K.ext_lane
  apply UInt64.toNat_inj.mp
  rw [K.lane_ofLane, UInt64.toNat_shiftLeft, Nat.toUInt64_eq,
    UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega), Nat.mod_eq_of_lt (a := 8 * s) (by omega),
    Nat.shiftLeft_eq, Nat.mul_comm w.toNat, Nat.mod_eq_of_lt hlt]
  exact UInt64.toNat_ofNat_of_lt' hlt

/-- **A run cut in two**: `[a, b)` is `[a, m)` and `[m, b)` moved up `m − a` bytes. -/
theorem runLimb_split (bytes : List UInt8) {a m b : ℕ} (ham : a ≤ m) (hmb : m < b)
    (h8 : b ≤ a + 8) :
    runLimb bytes a b =
      runLimb bytes a m + g ^ (8 * (m - a)) * runLimb bytes m b := by
  have h : ∀ k < 8, 8 - (m - a) ≤ k → byteOf (runLimb bytes m b).lane k = 0 := fun k hk hk' ↦ by
    rw [byteOf_runLimb _ _ _ hk, ite_eq_right (by omega)]
  rw [← K.ofLane_lane (runLimb bytes m b), gpow_mul_ofLane (by omega) h]
  apply K.ext_lane
  apply eq_of_bytes
  intro k hk
  rw [K.lane_add, byteOf_xor, K.lane_ofLane, byteOf_shiftLeft _ (by omega) hk,
    byteOf_runLimb _ _ _ hk, byteOf_runLimb _ _ _ hk]
  by_cases hkm : m - a ≤ k
  · rw [ite_eq_right (show ¬ a + k < m by omega), ite_eq_left hkm, UInt8.zero_xor,
      byteOf_runLimb _ _ _ (by omega), show m + (k - (m - a)) = a + k by omega]
  · rw [ite_eq_left (show a + k < m by omega), ite_eq_right hkm, UInt8.xor_zero,
      ite_eq_left (by omega)]

/-! ## The table's words -/

private theorem inputRuns_le : ∀ r ∈ inputRuns, r.1 < r.2 ∧ r.2 ≤ r.1 + 8 ∧ r.2 ≤ 136 := by decide

private theorem outputRuns_le : ∀ r ∈ outputRuns, r.1 < r.2 ∧ r.2 ≤ r.1 + 8 ∧ r.2 ≤ 136 := by decide

/-- An output word is its windows' word over the lanes. -/
private theorem outputWordK_eq (S : KeccakState) {w : ℕ} (hw : w < keccakOutputWords) :
    outputWordK S w = K.ofLane (wordOf (outputWordWindows w) (Keccak.lane S)) := by
  unfold outputWordK outputWords
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hw]
  rfl

/-- The words of a slot whole. -/
private theorem wordOf_whole (slots : ℕ → UInt64) (s : ℕ) : wordOf [⟨s, 0, 64, 0⟩] slots = slots s := by
  simp [wordOf]

/-- An output's words `0…24` are its lanes. -/
theorem outputWordK_lane (S : KeccakState) {w : ℕ} (hw : w < 25) : outputWordK S w = laneK S w := by
  rw [outputWordK_eq S (by unfold keccakOutputWords; omega), outputWordWindows, ite_eq_left hw,
    wordOf_whole, laneK]

/-- An output's words from `25` on are its runs of bytes. -/
theorem outputWordK_run (S : KeccakState) {r : ℕ × ℕ} (hr : r ∈ outputRuns) :
    outputWordK S (25 + outputRuns.idxOf r) = runLimb (stateBytes S) r.1 r.2 := by
  have hi := List.idxOf_lt_length_of_mem hr
  obtain ⟨h1, h2, h3⟩ := outputRuns_le r hr
  rw [outputWordK_eq S (by unfold keccakOutputWords; omega), outputWordWindows,
    ite_eq_right (by omega), Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ hi,
    List.getElem_idxOf]
  exact wordOf_byteWindows S h1 h2 (by omega)

theorem flagSlot_eq : flagSlot = 52 := by decide

/-- A run word is its windows' word over the lanes and the flag word. -/
theorem runWordK_eq (L : KeccakState) (F : K) {v : ℕ} (hv : v < keccakRunWords) :
    runWordK L F v = K.ofLane (wordOf (inputWordWindows v) fun s ↦
      if s = flagSlot then F.lane else Keccak.lane L s) := by
  unfold runWordK runWords
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hv]
  rfl

/-- The run words past the flags are the input's runs of bytes. -/
theorem runWordK_run (L : KeccakState) (F : K) {r : ℕ × ℕ} (hr : r ∈ inputRuns) :
    runWordK L F (keccakFlagCount + inputRuns.idxOf r) = runLimb (stateBytes L) r.1 r.2 := by
  have hi := List.idxOf_lt_length_of_mem hr
  obtain ⟨h1, h2, h3⟩ := inputRuns_le r hr
  rw [runWordK_eq L F (by unfold keccakRunWords; omega), inputWordWindows,
    ite_eq_right (by omega), ite_eq_left (by unfold keccakRunWords; omega),
    Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ hi, List.getElem_idxOf]
  refine Eq.trans ?_ (wordOf_byteWindows L h1 h2 (by omega))
  have hs : ∀ w ∈ byteWindows r.1 r.2, w.slot < 25 := by
    intro w hw
    simp only [byteWindows] at hw
    split_ifs at hw <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    · rcases hw with rfl | rfl <;> dsimp only <;> omega
    · subst hw; dsimp only; omega
  congr 1
  unfold wordOf
  refine List.foldl_ext _ _ _ fun acc w hw ↦ ?_
  dsimp only
  rw [ite_eq_right (show ¬ w.slot = flagSlot by rw [flagSlot_eq]; have := hs w hw; omega)]

/-! ## A limb is a sum of columns -/

/-- Whether `limbColumns` finds the columns of `[a, b)`: it is empty, a lane, one of the runs, or two
of them. -/
private def Covered (runs : List (ℕ × ℕ)) (a b : ℕ) : Bool :=
  b ≤ a || (a % 8 = 0 && b = a + 8) ||
    match runs.find? fun run ↦ run.1 = a ∧ run.2 ≤ b with
    | none => false
    | some (_, m) => a ≤ m && (m = b || (m < b && runs.contains (m, b)))

/-- **A limb of a word that holds a run is the sum of its columns** (`limbColumns`), each times its
power of `x`. -/
private theorem limbColumns_sum (S : KeccakState) (col : ℕ → K) {lanesAt runsAt : ℕ}
    {runs : List (ℕ × ℕ)} (hl : ∀ l < 25, col (lanesAt + l) = laneK S l)
    (hr : ∀ r ∈ runs, col (runsAt + runs.idxOf r) = runLimb (stateBytes S) r.1 r.2)
    {range : ℕ × ℕ} (i : Fin 3) (hb : range.2 ≤ 200)
    (hc : Covered runs (range.1 + 8 * i) (min (range.1 + 8 * i + 8) range.2) = true) :
    ((limbColumns lanesAt runsAt runs range i).map fun c ↦ g ^ c.2 * col c.1).sum =
      (wordOfBytes (stateBytes S) range.1 range.2).limb i := by
  have hmin : (wordOfBytes (stateBytes S) range.1 range.2).limb i =
      runLimb (stateBytes S) (range.1 + 8 * i) (min (range.1 + 8 * i + 8) range.2) := by
    rw [limb_wordOfBytes]
    refine K.ext_lane (eq_of_bytes fun k hk ↦ ?_)
    rw [byteOf_runLimb _ _ _ hk, byteOf_runLimb _ _ _ hk]
    split_ifs <;> first | rfl | omega
  rw [hmin]
  unfold limbColumns
  dsimp only
  have h8 : min (range.1 + 8 * i.val + 8) range.2 ≤ range.1 + 8 * i.val + 8 := Nat.min_le_left _ _
  have hb' : min (range.1 + 8 * i.val + 8) range.2 ≤ 200 := (Nat.min_le_right _ _).trans hb
  generalize min (range.1 + 8 * i.val + 8) range.2 = b at *
  generalize range.1 + 8 * i.val = a at *
  split_ifs with h0 hlane
  · apply K.ext_lane
    apply eq_of_bytes
    intro k hk
    rw [byteOf_runLimb _ _ _ hk, ite_eq_right (by omega)]
    simp
  · obtain ⟨ha, rfl⟩ := hlane
    have := runLimb_lane S (l := a / 8) (by omega)
    rw [show 8 * (a / 8) = a by omega] at this
    simp [hl (a / 8) (by omega), this]
  · have hc' : (match runs.find? fun run ↦ run.1 = a ∧ run.2 ≤ b with
        | none => false
        | some (_, m) => a ≤ m && (m = b || (m < b && runs.contains (m, b)))) = true := by
      simpa [Covered, h0, hlane] using hc
    cases hf : runs.find? fun run ↦ run.1 = a ∧ run.2 ≤ b with
    | none => rw [hf] at hc'; cases hc'
    | some r =>
      obtain ⟨a', m⟩ := r
      have hmem := List.mem_of_find?_eq_some hf
      have hp := List.find?_some hf
      simp only [decide_eq_true_eq] at hp
      obtain ⟨rfl, -⟩ := hp
      simp only [hf, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
        List.contains_iff_mem] at hc'
      obtain ⟨ham, rfl | ⟨hmb, hmem'⟩⟩ := hc'
      · simp [hr _ hmem]
      · dsimp only
        rw [ite_eq_left hmb]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, pow_zero,
          one_mul]
        rw [hr _ hmem, hr _ hmem', runLimb_split _ ham hmb h8]

private theorem range_covered (l : KeccakInputLayout) : ∀ c < 9, ∀ i < 3,
    Covered inputRuns ((l.range c).1 + 8 * i) (min ((l.range c).1 + 8 * i + 8) (l.range c).2) =
      true := by
  revert l; decide +kernel

private theorem ranges_covered (m : KeccakOutputLayout) : ∀ k < 9, k < m.ranges.length →
    (m.ranges.getD k (0, 0)).2 ≤ 200 ∧ ∀ i < 3,
      Covered outputRuns ((m.ranges.getD k (0, 0)).1 + 8 * i)
        (min ((m.ranges.getD k (0, 0)).1 + 8 * i + 8) (m.ranges.getD k (0, 0)).2) = true := by
  revert m; decide +kernel

/-! ## The words read -/

/-- A limb of word `c < 9` of a row whose columns `col` are its input's words is the sum of its
columns. -/
theorem stateWord_limb (L : KeccakState) (col : ℕ → K)
    (hl : ∀ l < 25, col (keccakIn + l) = laneK L l)
    (hr : ∀ r ∈ inputRuns, col (keccakInw + keccakFlagCount + inputRuns.idxOf r) =
      runLimb (stateBytes L) r.1 r.2) (l : KeccakInputLayout) {c : ℕ} (hc : c < 9) (i : Fin 3) :
    ((limbColumns keccakIn (keccakInw + keccakFlagCount) inputRuns (l.range c) i).map
      fun x ↦ g ^ x.2 * col x.1).sum = (stateWord l L c).limb i :=
  limbColumns_sum L col hl hr i (l.range_le c (by omega)).2.2.1 (range_covered l c hc i i.isLt)

/-- The word that holds the bytes of word `c ≥ 9` of a state, limb by limb: its two lanes. -/
private theorem last_limb (S : KeccakState) {c : ℕ} (hc : 9 ≤ c) (hc' : c < 13) (i : Fin 3) :
    (wordOfBytes (stateBytes S) (16 * c - 8) (16 * c + 8)).limb i =
      if i.val = 0 then laneK S (17 + 2 * (c - 9))
      else if i.val = 1 then laneK S (18 + 2 * (c - 9)) else 0 := by
  refine K.ext_lane (eq_of_bytes fun k hk ↦ ?_)
  rw [limb_wordOfBytes, byteOf_runLimb _ _ _ hk]
  have hi := i.isLt
  split_ifs with h h0 h1 h0 h1
  · rw [laneK, K.lane_ofLane, getD_stateBytes _ (by omega),
      show (16 * c - 8 + 8 * i.val + k) / 8 = 17 + 2 * (c - 9) by omega,
      show (16 * c - 8 + 8 * i.val + k) % 8 = k by omega]
  · rw [laneK, K.lane_ofLane, getD_stateBytes _ (by omega),
      show (16 * c - 8 + 8 * i.val + k) / 8 = 18 + 2 * (c - 9) by omega,
      show (16 * c - 8 + 8 * i.val + k) % 8 = k by omega]
  · omega
  · omega
  · omega
  · simp

/-- A limb of word `c ≥ 9` of a row: its two lanes, then zero. -/
theorem stateWord_last (l : KeccakInputLayout) (L : KeccakState) {c : ℕ} (hc : 9 ≤ c) (hc' : c < 13)
    (i : Fin 3) : (stateWord l L c).limb i =
      if i.val = 0 then laneK L (17 + 2 * (c - 9))
      else if i.val = 1 then laneK L (18 + 2 * (c - 9)) else 0 := by
  rw [stateWord, l.range_last c hc' hc]
  exact last_limb L hc hc' i

/-! ## The words written -/

/-- The word an output layout writes at `g^k · o_out`: the bytes of the output its range gives. -/
theorem keccakWritten_getD (j : KeccakOutputLayout) (S : KeccakState) {k : ℕ}
    (hk : k < j.ranges.length) :
    (keccakWritten j S).getD k 0 = wordOfBytes (stateBytes S) (j.ranges.getD k (0, 0)).1
      (j.ranges.getD k (0, 0)).2 := by
  rw [keccakWritten, List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map,
    List.getD_eq_getElem _ _ hk]

/-- A limb of written word `k < 9`, of a row whose columns `col` are its output's words, is the sum of
its columns. -/
theorem keccakWritten_limb (S : KeccakState) (col : ℕ → K)
    (hl : ∀ l < 25, col (keccakOut + l) = laneK S l)
    (hr : ∀ r ∈ outputRuns, col (keccakOut + 25 + outputRuns.idxOf r) =
      runLimb (stateBytes S) r.1 r.2) (m : KeccakOutputLayout) {k : ℕ} (hk : k < 9)
    (hkm : k < m.ranges.length) (i : Fin 3) :
    ((limbColumns keccakOut (keccakOut + 25) outputRuns (m.ranges.getD k (0, 0)) i).map
      fun x ↦ g ^ x.2 * col x.1).sum = ((keccakWritten m S).getD k 0).limb i := by
  obtain ⟨h2, hc⟩ := ranges_covered m k hk hkm
  rw [keccakWritten_getD m S hkm]
  exact limbColumns_sum S col hl hr i h2 (hc i i.isLt)

/-- A limb of written word `k ≥ 9`: its two lanes, then zero. -/
theorem keccakWritten_last (m : KeccakOutputLayout) (S : KeccakState) {k : ℕ} (hk : 9 ≤ k)
    (hkm : k < m.ranges.length) (i : Fin 3) : ((keccakWritten m S).getD k 0).limb i =
      if i.val = 0 then laneK S (17 + 2 * (k - 9))
      else if i.val = 1 then laneK S (18 + 2 * (k - 9)) else 0 := by
  rw [keccakWritten_getD m S hkm]
  have hrange : ∀ m : KeccakOutputLayout, ∀ k < 13, 9 ≤ k → k < m.ranges.length →
      m.ranges.getD k (0, 0) = (16 * k - 8, 16 * k + 8) := by decide +kernel
  have h13 : ∀ m : KeccakOutputLayout, m.ranges.length ≤ 13 := by decide
  have hk' : k < 13 := hkm.trans_le (h13 m)
  rw [hrange m k hk' hk hkm]
  exact last_limb S hk hk' i

/-! ## Reading the words -/

/-- **Reading the thirteen words** at `fp · offset c` succeeds with `f` exactly when each word
reads its value. -/
theorem readCells_eq_some_iff (read : K → Option E) (fp : K) (offset : Fin 13 → K)
    (f : Fin 13 → E) :
    readCells read fp offset = some f ↔ ∀ c, read (fp * offset c) = some (f c) := by
  have key : ∀ (cs : List (Fin 13)) (f : Fin 13 → E),
      cs.foldr (fun c (acc : Option (Fin 13 → E)) ↦ (do
          let v ← read (fp * offset c)
          let rest ← acc
          pure fun c' ↦ if c' = c then v else rest c' : Option (Fin 13 → E)))
          (some fun _ ↦ 0) = some f ↔
        (∀ c ∈ cs, read (fp * offset c) = some (f c)) ∧ ∀ c, c ∉ cs → f c = 0 := by
    intro cs
    induction cs with
    | nil =>
      intro f
      simp only [List.foldr_nil, Option.some.injEq, List.not_mem_nil, IsEmpty.forall_iff,
        implies_true, true_and, not_false_eq_true, forall_const]
      constructor
      · rintro rfl c; rfl
      · intro h; funext c; exact (h c).symm
    | cons c cs ih =>
      intro f
      rw [List.foldr_cons]
      constructor
      · intro h
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at h
        obtain ⟨v, hv, g, hg, rfl⟩ := h
        obtain ⟨hg1, hg2⟩ := (ih g).mp hg
        refine ⟨fun c' hc' ↦ ?_, fun c' hc' ↦ ?_⟩
        · by_cases hcc : c' = c
          · subst hcc; simpa using hv
          · simp only [hcc, ↓reduceIte]
            exact hg1 c' ((List.mem_cons.mp hc').resolve_left hcc)
        · have hne : c' ≠ c := fun h ↦ hc' (h ▸ List.mem_cons_self)
          simp only [hne, ↓reduceIte]
          exact hg2 c' fun h ↦ hc' (List.mem_cons_of_mem _ h)
      · rintro ⟨h1, h2⟩
        have hv := h1 c List.mem_cons_self
        have hrest : cs.foldr (fun c (acc : Option (Fin 13 → E)) ↦ (do
            let v ← read (fp * offset c)
            let rest ← acc
            pure fun c' ↦ if c' = c then v else rest c' : Option (Fin 13 → E)))
            (some fun _ ↦ 0) = some (fun c' ↦ if c' ∈ cs then f c' else 0) := by
          refine (ih _).mpr ⟨fun c' hc' ↦ ?_, fun c' hc' ↦ ?_⟩
          · simp only [hc', ↓reduceIte]; exact h1 c' (List.mem_cons_of_mem _ hc')
          · simp [hc']
        simp only [Option.bind_eq_bind, Option.pure_def] at hrest ⊢
        rw [hv, Option.bind_some, hrest, Option.bind_some, Option.some.injEq]
        funext c'
        by_cases hcc : c' = c
        · subst hcc; simp
        · by_cases hm : c' ∈ cs
          · simp [hcc, hm]
          · simp only [hcc, hm, ↓reduceIte]
            exact (h2 c' (by simp [hcc, hm])).symm
  unfold readCells
  refine (key (List.finRange 13) f).trans ?_
  simp

/-! ## Segments of the permutation -/

/-- Segment `m` of Keccak-f[1600]: its rounds `12m` to `12m + 11` (the Keccak reduction's
`KECCAK_DEPTH = 12`, `crates/verifier/src/layout.rs`). -/
def keccakSegment (m : ℕ) (a : KeccakState) : KeccakState :=
  ((keccakRC.drop (12 * m)).take 12).foldl Keccak.round a

/-- **Keccak-f[1600] is its two segments.** -/
theorem keccakF_eq_segments (a : KeccakState) :
    keccakF1600 a = keccakSegment 1 (keccakSegment 0 a) := by
  unfold keccakF1600 keccakSegment
  rw [← List.foldl_append]
  rfl

end

end LeanVM.Semantics
