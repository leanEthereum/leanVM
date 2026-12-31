/-
  LeanVM.Semantics.KeccakCells

  The words of a `KECCAK` as the table holds them: the thirteen words a row's input lanes give in a read layout, the
  input `keccakInput` forms from them, the words a write mode writes, and the columns whose sums are their limbs.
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

`KECCAK` reads thirteen words: nine message words, whose limbs hold the rate's bytes in one of eight
layouts (`KeccakLayout.limb`), then four capacity words (`keccakInput`, `Spec.LeanIsa`). It writes
the words `keccakWritten` gives of its output. The table holds the input's and the output's lanes and
their runs of bytes (`runWords`, `outputWords`), and a limb is the sum of one or two of these, each
times a power of `x` (`limbColumns`). Nothing here goes layout by layout but finite tables of byte
ranges, which `decide` checks:

* `keccakInput_rowCells`: the input `keccakInput` forms from the words of the lanes `L` in a layout
  (`rowCells`) is `L`;
* `rowCells_of_keccakInput`: conversely, words that form an input are its `rowCells`;
* `keccakWritten_getD`: a written word is `writeCell`, limb by limb (`writtenLimb`);
* `inputLimb_sum`, `outputLimb_sum`: a limb is the sum of its columns;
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

A limb, a run word and an output word are each a run `[a, b)` of a state's bytes (`limbOfBytes`). -/

/-- Lane `l` of a state is its bytes `[8l, 8l + 8)`. -/
theorem limbOfBytes_lane (S : KeccakState) {l : ℕ} (hl : l < 25) :
    limbOfBytes (stateBytes S) (8 * l) (8 * l + 8) = laneK S l := by
  apply K.ext_lane
  apply eq_of_bytes
  intro k hk
  rw [byteOf_limbOfBytes _ _ _ hk, ite_eq_left (by omega), getD_stateBytes _ (by omega), laneK,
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
    K.ofLane (wordOf (byteWindows a b) (Keccak.lane S)) = limbOfBytes (stateBytes S) a b := by
  apply K.ext_lane
  apply eq_of_bytes
  intro j hj
  rw [byteOf_limbOfBytes _ _ _ hj, K.lane_ofLane, byteWindows]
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
theorem limbOfBytes_split (bytes : List UInt8) {a m b : ℕ} (ham : a ≤ m) (hmb : m < b)
    (h8 : b ≤ a + 8) :
    limbOfBytes bytes a b =
      limbOfBytes bytes a m + g ^ (8 * (m - a)) * limbOfBytes bytes m b := by
  have h : ∀ k < 8, 8 - (m - a) ≤ k → byteOf (limbOfBytes bytes m b).lane k = 0 := fun k hk hk' ↦ by
    rw [byteOf_limbOfBytes _ _ _ hk, ite_eq_right (by omega)]
  rw [← K.ofLane_lane (limbOfBytes bytes m b), gpow_mul_ofLane (by omega) h]
  apply K.ext_lane
  apply eq_of_bytes
  intro k hk
  rw [K.lane_add, byteOf_xor, K.lane_ofLane, byteOf_shiftLeft _ (by omega) hk,
    byteOf_limbOfBytes _ _ _ hk, byteOf_limbOfBytes _ _ _ hk]
  by_cases hkm : m - a ≤ k
  · rw [ite_eq_right (show ¬ a + k < m by omega), ite_eq_left hkm, UInt8.zero_xor,
      byteOf_limbOfBytes _ _ _ (by omega), show m + (k - (m - a)) = a + k by omega]
  · rw [ite_eq_left (show a + k < m by omega), ite_eq_right hkm, UInt8.xor_zero,
      ite_eq_left (by omega)]

/-- A limb holds at most eight bytes: a longer run's first limb is its first eight. -/
theorem limbOfBytes_min (bytes : List UInt8) (a b : ℕ) :
    limbOfBytes bytes (min a b) (min (a + 8) b) = limbOfBytes bytes a b := by
  apply K.ext_lane
  apply eq_of_bytes
  intro k hk
  rw [byteOf_limbOfBytes _ _ _ hk, byteOf_limbOfBytes _ _ _ hk]
  by_cases h : a + k < b
  · rw [ite_eq_left (by omega), ite_eq_left h, show min a b = a by omega]
  · rw [ite_eq_right (by omega), ite_eq_right h]

/-- The word that holds `[a, b)`, limb by limb. -/
private theorem wordOfBytes_eq (bytes : List UInt8) (a b : ℕ) :
    wordOfBytes bytes a b = E.ofLimbs (limbOfBytes bytes (min a b) (min (a + 8) b))
      (limbOfBytes bytes (min (a + 8) b) (min (a + 8 + 8) b))
      (limbOfBytes bytes (min (a + 16) b) (min (a + 16 + 8) b)) := by
  rw [limbOfBytes_min, limbOfBytes_min, limbOfBytes_min, wordOfBytes]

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
    outputWordK S (25 + outputRuns.idxOf r) = limbOfBytes (stateBytes S) r.1 r.2 := by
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
    runWordK L F (keccakFlagCount + inputRuns.idxOf r) = limbOfBytes (stateBytes L) r.1 r.2 := by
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

/-- **A limb is the sum of its columns** (`limbColumns`), each times its power of `x`. -/
private theorem limbColumns_sum (S : KeccakState) (col : ℕ → K) {lanesAt runsAt : ℕ}
    {runs : List (ℕ × ℕ)} (hl : ∀ l < 25, col (lanesAt + l) = laneK S l)
    (hr : ∀ r ∈ runs, col (runsAt + runs.idxOf r) = limbOfBytes (stateBytes S) r.1 r.2) {a b : ℕ}
    (hc : Covered runs a b = true) (h8 : b ≤ a + 8) (hb : b ≤ 200) :
    ((limbColumns lanesAt runsAt runs a b).map fun c ↦ g ^ c.2 * col c.1).sum =
      limbOfBytes (stateBytes S) a b := by
  unfold limbColumns
  dsimp only
  split_ifs with h0 hlane
  · apply K.ext_lane
    apply eq_of_bytes
    intro k hk
    rw [byteOf_limbOfBytes _ _ _ hk, ite_eq_right (by omega)]
    simp
  · obtain ⟨ha, rfl⟩ := hlane
    have := limbOfBytes_lane S (l := a / 8) (by omega)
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
        rw [hr _ hmem, hr _ hmem', limbOfBytes_split _ ham hmb h8]

/-- What a limb holding the run `run` of a state's bytes is, `fill` for a fill limb. -/
def runLimb (S : KeccakState) (fill : K) : Option (ℕ × ℕ) → K
  | some (a, b) => limbOfBytes (stateBytes S) a b
  | none => fill

private theorem limb_covered (l : KeccakLayout) : ∀ c < 9, ∀ i < 3, ∀ r ∈ l.limb c i,
    Covered inputRuns r.1 r.2 = true ∧ r.1 ≤ r.2 ∧ r.2 ≤ r.1 + 8 ∧ r.2 ≤ 136 := by
  cases l with
  | packed p => revert p; decide +kernel
  | _ => decide +kernel

private theorem writtenLimb_covered (m : KeccakWrite) : ∀ k < 9, k < m.words → ∀ i < 3,
    ∀ r ∈ writtenLimb m k i, Covered outputRuns r.1 r.2 = true ∧ r.2 ≤ r.1 + 8 ∧ r.2 ≤ 136 := by
  rcases m with (_ | _ | p) | _ | _ | p
  case state.packed => revert p; decide +kernel
  case cut => revert p; decide +kernel
  all_goals decide +kernel

/-- A limb read of a row whose columns `col` are its input's words and `fill` is the sum of its
columns (`inputLimb`). -/
theorem inputLimb_sum (L : KeccakState) (fill : K) (col : ℕ → K)
    (hl : ∀ l < 25, col (keccakIn + l) = laneK L l)
    (hr : ∀ r ∈ inputRuns, col (keccakInw + keccakFlagCount + inputRuns.idxOf r) =
      limbOfBytes (stateBytes L) r.1 r.2)
    (hf : col (keccakHeadAt + columnIndexByName keccakHead "fill") = fill) (l : KeccakLayout)
    {c i : ℕ} (hc : c < 9) (hi : i < 3) :
    ((inputLimb (l.limb c i)).map fun x ↦ g ^ x.2 * col x.1).sum = runLimb L fill (l.limb c i) := by
  have h := limb_covered l c hc i hi
  rcases hrun : l.limb c i with _ | ⟨a, b⟩
  · simp [inputLimb, runLimb, hf]
  · obtain ⟨h1, -, h2, h3⟩ := h _ hrun
    exact limbColumns_sum L col hl hr h1 h2 (by omega)

/-- A limb written of a row whose columns `col` are its output's words is the sum of its columns
(`outputLimb`), a fill limb zero. -/
theorem outputLimb_sum (S : KeccakState) (col : ℕ → K)
    (hl : ∀ l < 25, col (keccakOut + l) = laneK S l)
    (hr : ∀ r ∈ outputRuns, col (keccakOut + 25 + outputRuns.idxOf r) =
      limbOfBytes (stateBytes S) r.1 r.2) (m : KeccakWrite) {k i : ℕ} (hk : k < 9)
    (hkm : k < m.words) (hi : i < 3) :
    ((outputLimb (writtenLimb m k i)).map fun x ↦ g ^ x.2 * col x.1).sum =
      runLimb S 0 (writtenLimb m k i) := by
  have h := writtenLimb_covered m k hk hkm i hi
  rcases hrun : writtenLimb m k i with _ | ⟨a, b⟩
  · simp [outputLimb, runLimb]
  · obtain ⟨h1, h2, h3⟩ := h _ hrun
    exact limbColumns_sum S col hl hr h1 h2 (by omega)

/-! ## The words read -/

/-- **The thirteen words a row reads** in the layout `read`, of its input lanes `L` and its fill limb
`fill` (`flushesKeccak`): the nine message words, then the capacity words. -/
def rowCells (read : KeccakLayout) (L : KeccakState) (fill : K) (c : Fin 13) : E :=
  if c.val < 9 then E.ofLimbs (runLimb L fill (read.limb c 0)) (runLimb L fill (read.limb c 1))
    (runLimb L fill (read.limb c 2))
  else capacityWord L (c.val - 9)

/-- A limb of a message word of a row. -/
theorem rowCells_limb (read : KeccakLayout) (L : KeccakState) (fill : K) {c : Fin 13}
    (hc : c.val < 9) (i : Fin 3) :
    (rowCells read L fill c).limb i = runLimb L fill (read.limb c i) := by
  rw [rowCells, ite_eq_left hc]
  fin_cases i <;> simp

/-- The bytes that the message words hold, word by word and limb by limb: byte `j` of limb `i` of
word `c`. -/
private def heldBytes (l : KeccakLayout) : List (Fin 9 × Fin 3 × ℕ) :=
  (List.finRange 9).flatMap fun (c : Fin 9) ↦ (List.finRange 3).flatMap fun (i : Fin 3) ↦
    match l.limb c.val i.val with
    | some (a, b) => (List.range (b - a)).map (c, i, ·)
    | none => []

/-- The byte of the rate that a held byte is. -/
private def heldAt (l : KeccakLayout) (t : Fin 9 × Fin 3 × ℕ) : ℕ :=
  match l.limb t.1 t.2.1 with
  | some (a, _) => a + t.2.2
  | none => 0

/-- The held bytes are the rate's, each once and in order. -/
private theorem heldBytes_map (l : KeccakLayout) :
    (heldBytes l).map (heldAt l) = List.range 136 := by
  cases l with
  | packed p => revert p; decide +kernel
  | _ => decide +kernel

private theorem mem_heldBytes {l : KeccakLayout} {c : Fin 9} {i : Fin 3} {j a b : ℕ}
    (h : l.limb c i = some (a, b)) (hj : a + j < b) : (c, i, j) ∈ heldBytes l := by
  simp only [heldBytes, List.mem_flatMap, List.mem_finRange, true_and]
  refine ⟨c, i, ?_⟩
  rw [h]
  exact List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), rfl⟩

/-- A held byte is in the run its limb holds. -/
private theorem of_mem_heldBytes {l : KeccakLayout} {t : Fin 9 × Fin 3 × ℕ} (h : t ∈ heldBytes l) :
    ∃ a b, l.limb t.1 t.2.1 = some (a, b) ∧ a + t.2.2 < b := by
  simp only [heldBytes, List.mem_flatMap, List.mem_finRange, true_and] at h
  obtain ⟨c, i, h⟩ := h
  cases hl : l.limb c i with
  | none => simp [hl] at h
  | some r =>
    obtain ⟨a, b⟩ := r
    simp only [hl, List.mem_map, List.mem_range] at h
    obtain ⟨j, hj, rfl⟩ := h
    exact ⟨a, b, hl, by dsimp only; omega⟩

/-- The rate the message words hold, held byte by held byte. -/
private theorem rate_eq (l : KeccakLayout) (words : Fin 9 → E) :
    l.rate words = (heldBytes l).map fun t ↦ byteOf ((words t.1).limb t.2.1).lane t.2.2 := by
  simp only [KeccakLayout.rate, heldBytes, List.map_flatMap]
  refine List.flatMap_congr fun c _ ↦ List.flatMap_congr fun i _ ↦ ?_
  cases h : l.limb c i with
  | none => rfl
  | some r =>
    obtain ⟨a, b⟩ := r
    obtain ⟨-, -, h8, -⟩ := limb_covered l c c.isLt i i.isLt _ h
    dsimp only at h8
    simp only [List.map_map, K.toBytes, wordBytes_eq_map, ← List.map_take, List.take_range]
    rw [Nat.min_eq_left (by omega)]
    rfl

/-- **The rate's bytes**: byte `a + j` of the rate that the message words hold is byte `j` of the limb
that holds `[a, b)`. -/
private theorem rate_getD (l : KeccakLayout) (words : Fin 9 → E) {c : Fin 9} {i : Fin 3} {j a b : ℕ}
    (h : l.limb c i = some (a, b)) (hj : a + j < b) :
    (l.rate words).getD (a + j) 0 = byteOf ((words c).limb i).lane j := by
  obtain ⟨n, hn, he⟩ := List.getElem_of_mem (mem_heldBytes h hj)
  have hp := congrArg (·[n]?) (heldBytes_map l)
  simp only [List.getElem?_map, List.getElem?_eq_getElem hn, he, Option.map_some, heldAt, h] at hp
  have hn' : a + j = n := by
    have := (List.getElem?_eq_some_iff.mp hp.symm).2
    simpa using this.symm
  rw [rate_eq, hn', List.getD_eq_getElem _ _ (by simpa using hn), List.getElem_map, he]

/-- Every byte of the rate is held by a limb. -/
private theorem exists_held (l : KeccakLayout) {p : ℕ} (hp : p < 136) :
    ∃ (c : Fin 9) (i : Fin 3) (j a b : ℕ), l.limb c i = some (a, b) ∧ a + j < b ∧ p = a + j := by
  have hm : p ∈ (heldBytes l).map (heldAt l) := by rw [heldBytes_map]; exact List.mem_range.mpr hp
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hm
  obtain ⟨a, b, h, hj⟩ := of_mem_heldBytes ht
  exact ⟨t.1, t.2.1, t.2.2, a, b, h, hj, by simp [heldAt, h]⟩

/-- Message words are as a layout says when each limb is zero past the bytes it holds. -/
private theorem holds_iff (l : KeccakLayout) (words : Fin 9 → E) :
    l.holds words = true ↔ ∀ (c : Fin 9) (i : Fin 3) (a b : ℕ), l.limb c i = some (a, b) →
      ∀ k < 8, b ≤ a + k → byteOf ((words c).limb i).lane k = 0 := by
  simp only [KeccakLayout.holds, List.all_eq_true, List.mem_finRange, true_implies]
  refine forall_congr' fun c ↦ forall_congr' fun i ↦ ?_
  cases h : l.limb c i with
  | none => simp
  | some r =>
    obtain ⟨a, b⟩ := r
    simp only [Option.some.injEq, Prod.mk.injEq, and_imp, K.toBytes, wordBytes_eq_map]
    rw [← List.map_drop, List.all_map, List.all_eq_true]
    constructor
    · rintro hz _ _ rfl rfl k hk hb
      have := hz k (by
        rw [List.range_eq_range', List.drop_range', List.mem_range'_1]; omega)
      simpa using this
    · intro hz k hk
      rw [List.range_eq_range', List.drop_range', List.mem_range'_1] at hk
      simpa using hz _ _ rfl rfl k (by omega) (by omega)

/-- What `keccakInput` checks and forms. -/
private theorem keccakInput_eq_some_iff (read : KeccakLayout) (cells : Fin 13 → E)
    (input : KeccakState) :
    keccakInput read cells = some input ↔
      (read.holds (fun c ↦ cells (c.castLE (by decide))) = true ∧
        ∀ k : Fin 4, (cells (Fin.natAdd 9 k)).limb 2 = 0) ∧
      (∀ l < 17, Keccak.lane input l =
        littleEndianLane (read.rate fun c ↦ cells (c.castLE (by decide))) l) ∧
      ∀ k : Fin 4, Keccak.lane input (17 + 2 * k) = ((cells (Fin.natAdd 9 k)).limb 0).lane ∧
        Keccak.lane input (18 + 2 * k) = ((cells (Fin.natAdd 9 k)).limb 1).lane := by
  unfold keccakInput
  simp only [Option.bind_eq_bind, Option.pure_def]
  rw [show ∀ (p : Prop) [Decidable p] (f : Unit → Option KeccakState),
    ((guard p : Option Unit).bind f = some input ↔ p ∧ f () = some input) from
      fun p _ f ↦ by by_cases h : p <;> simp [h]]
  refine and_congr_right fun _ ↦ ?_
  rw [Option.some.injEq]
  constructor
  · rintro rfl
    refine ⟨fun l hl ↦ by rw [lane_ofFn _ (by omega), ite_eq_left hl], fun k ↦ ?_⟩
    rw [lane_ofFn _ (show 17 + 2 * k.val < 25 by omega),
      lane_ofFn _ (show 18 + 2 * k.val < 25 by omega)]
    fin_cases k <;> exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    refine state_ext fun l hl ↦ ?_
    rw [lane_ofFn _ hl]
    by_cases h : l < 17
    · rw [ite_eq_left h]
      exact (h1 l h).symm
    · rw [ite_eq_right h]
      dsimp only
      obtain ⟨h0, h1⟩ := h2 (Fin.ofNat 4 ((l - 17) / 2))
      have hk : (Fin.ofNat 4 ((l - 17) / 2)).val = (l - 17) / 2 := Nat.mod_eq_of_lt (by omega)
      rw [hk] at h0 h1
      split_ifs with hodd
      · rw [← h0]
        congr 1
        omega
      · rw [← h1]
        congr 1
        omega

/-- **The input a row's words form is its lanes**: `keccakInput` of the words a row with lanes `L`
reads in a layout (`rowCells`) is `L`. -/
theorem keccakInput_rowCells (read : KeccakLayout) (L : KeccakState) (fill : K) :
    keccakInput read (rowCells read L fill) = some L := by
  have hlimb : ∀ (c : Fin 9) (i : Fin 3) {a b : ℕ}, read.limb c i = some (a, b) →
      (rowCells read L fill (c.castLE (by decide))).limb i = limbOfBytes (stateBytes L) a b :=
    fun c i a b h ↦ by
      rw [rowCells_limb read L fill (by simp [c.isLt]) i]
      simp [h, runLimb]
  have hcap : ∀ k : Fin 4, rowCells read L fill (Fin.natAdd 9 k) = capacityWord L k := fun k ↦ by
    simp [rowCells]
  refine (keccakInput_eq_some_iff _ _ _).mpr ⟨⟨(holds_iff _ _).mpr fun c i a b h k hk hb ↦ ?_,
    fun k ↦ by simp [hcap, capacityWord]⟩, fun l hl ↦ eq_of_bytes fun k hk ↦ ?_,
    fun k ↦ by simp [hcap, capacityWord]⟩
  · rw [hlimb c i h, byteOf_limbOfBytes _ _ _ hk, ite_eq_right (by omega)]
  · obtain ⟨c, i, j, a, b, h, hj, hp⟩ := exists_held read (p := 8 * l + k) (by omega)
    obtain ⟨-, -, h8, hb⟩ := limb_covered read c c.isLt i i.isLt _ h
    dsimp only at h8 hb
    rw [byteOf_littleEndianLane_at _ _ hk, hp, rate_getD read _ h hj, hlimb c i h,
      byteOf_limbOfBytes _ _ _ (by omega), ite_eq_left hj, ← hp, getD_stateBytes _ (by omega),
      show (8 * l + k) / 8 = l by omega, show (8 * l + k) % 8 = k by omega]

/-- **Words that form an input are its row's words**: when `keccakInput` forms `input` from the words
`cells`, each is `rowCells` of `input`, with `fill` the fill limb, if the layout has one. -/
theorem rowCells_of_keccakInput {read : KeccakLayout} {cells : Fin 13 → E} {input : KeccakState}
    {fill : K} (hfill : ∀ (c : Fin 9) (i : Fin 3), read.limb c i = none →
      (cells (c.castLE (by decide))).limb i = fill)
    (hin : keccakInput read cells = some input) : cells = rowCells read input fill := by
  obtain ⟨⟨hz, h2⟩, hrate, hcap⟩ := (keccakInput_eq_some_iff _ _ _).mp hin
  rw [holds_iff] at hz
  have hmsg : ∀ (c : Fin 9) (i : Fin 3), (cells (c.castLE (by decide))).limb i =
      (rowCells read input fill (c.castLE (by decide))).limb i := fun c i ↦ by
    rw [rowCells_limb read input fill (by simp [c.isLt]) i]
    simp only [Fin.val_castLE]
    cases h : read.limb c i with
    | none => exact hfill c i h
    | some r =>
      obtain ⟨a, b⟩ := r
      obtain ⟨-, -, -, hb⟩ := limb_covered read c c.isLt i i.isLt _ h
      dsimp only at hb
      refine K.ext_lane (eq_of_bytes fun k hk ↦ ?_)
      rw [runLimb, byteOf_limbOfBytes _ _ _ hk]
      split_ifs with hk'
      · rw [getD_stateBytes _ (by omega), hrate _ (by omega),
          byteOf_littleEndianLane_at _ _ (by omega), Nat.div_add_mod, rate_getD read _ h hk']
      · exact hz c i a b h k hk (by omega)
  funext c
  rcases Nat.lt_or_ge c.val 9 with hc | hc
  · have := hmsg ⟨c.val, hc⟩
    exact E.ext_limbs (this 0) (this 1) (this 2)
  · obtain ⟨k, rfl⟩ : ∃ k : Fin 4, c = Fin.natAdd 9 k :=
      ⟨⟨c.val - 9, by omega⟩, Fin.ext (by simp; omega)⟩
    obtain ⟨h0, h1⟩ := hcap k
    have : rowCells read input fill (Fin.natAdd 9 k) = capacityWord input k := by simp [rowCells]
    rw [this]
    refine E.ext_limbs (K.ext_lane ?_) (K.ext_lane ?_) ?_
    · simp [capacityWord, h0]
    · simp [capacityWord, h1]
    · simp [capacityWord, h2 k]

/-! ## The words written -/

/-- **The word a row writes at `g^k · o_out`** under the write mode `write`, of its output `S`
(`flushesKeccak`): the output's bytes `writtenLimb` gives, a fill limb zero, or a capacity word. -/
def writeCell (write : KeccakWrite) (S : KeccakState) (k : ℕ) : E :=
  if k < 9 then E.ofLimbs (runLimb S 0 (writtenLimb write k 0)) (runLimb S 0 (writtenLimb write k 1))
    (runLimb S 0 (writtenLimb write k 2))
  else capacityWord S (k - 9)

/-- **The words a row writes are the instruction's** (`keccakWritten`). -/
theorem keccakWritten_getD (write : KeccakWrite) (S : KeccakState) {k : ℕ} (hk : k < write.words) :
    (keccakWritten write S).getD k 0 = writeCell write S k := by
  rcases write with out | _ | _ | p
  · simp only [KeccakWrite.words] at hk
    simp only [keccakWritten, writeCell, writtenLimb]
    split_ifs with h
    · rw [List.getD_append _ _ _ _ (by simpa using h), List.getD_eq_getElem _ _ (by simpa using h),
        List.getElem_map, List.getElem_range, KeccakLayout.word]
      dsimp only
      congr 1
    · rw [List.getD_append_right _ _ _ _ (by simp; omega),
        List.getD_eq_getElem _ _ (by simp; omega)]
      simp
  all_goals
    simp only [KeccakWrite.words] at hk
    interval_cases k <;> exact wordOfBytes_eq _ _ _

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
