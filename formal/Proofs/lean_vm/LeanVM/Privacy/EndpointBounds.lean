module

public import LeanVM.Privacy.RankBudget

/-!
# Rank intervals for the single-disclosure count

This is the arithmetic for the 376-pair variant of `doc/zk/recursion/cut.md`.
The endpoint rank bounds are inputs to the comparison. The entries below use
the minima for a fixed combined support in `doc/zk/recursion/compressed.py` with
the cut parameters. Bounds on the number of choices use at most one bit for
each possible location and 192 bits for each active coefficient.
-/

@[expose] public section

namespace LeanVM.Privacy

noncomputable section

/-- Endpoints 0 through 15 pair both sides of one split. At the last split use
separate tests 16 and 17 for the left and right endpoints respectively. -/
def endpointWidth (k : ℕ) : ℕ := if k < 16 then 24 else 12

/-- Required binary rank for support sizes starting at one. For a paired test
the entry for size `n` is the minimum of the sums of the two individual bounds
over the decompositions of `n` into supports of at most twelve on each side. -/
def endpointBounds : ℕ → List ℕ
  | 0 | 1 | 2 | 3 | 4 =>
    [47870, 95740, 204412, 243070, 288254, 306430, 306046, 305662, 305278, 318206,
      336510, 336126, 383996, 492668, 579580, 579196, 610940, 610556, 623484, 636412,
      641404, 654332, 672636, 672252]
  | 5 =>
    [34558, 69116, 191100, 243070, 277628, 306430, 306046, 305662, 305278, 318206,
      336510, 336126, 370684, 492668, 579580, 579196, 610940, 610556, 623484, 636412,
      641404, 654332, 672636, 672252]
  | 6 =>
    [15102, 30204, 118908, 199676, 246396, 303356, 306046, 305662, 305278, 318206,
      333308, 336126, 351228, 439932, 520700, 567420, 610940, 610556, 623484, 636412,
      641404, 654332, 672636, 672252]
  | 7 =>
    [6910, 13820, 57980, 102140, 148860, 195580, 232444, 255612, 278780, 301948,
      325116, 336126, 343036, 387196, 433916, 480636, 527356, 561660, 584828, 607996,
      631164, 654332, 672636, 672252]
  | 8 =>
    [10239, 20478, 34941, 49404, 72572, 95740, 118908, 142076, 165244, 188412,
      211580, 234748, 254461, 268924, 292092, 315260, 338428, 361596, 384764, 407932,
      431100, 454268, 477052, 488444]
  | 9 =>
    [27840, 30879, 48127, 55615, 63135, 68607, 74047, 79870, 91262, 102654,
      114046, 125438, 142654, 148094, 153917, 159740, 171132, 182524, 193916, 205308,
      216700, 228092, 239484, 250876]
  | 10 =>
    [33472, 37856, 63040, 68832, 76096, 81728, 81280, 83936, 83504, 87391,
      89919, 92463, 125935, 130319, 155503, 161295, 167440, 167008, 170895, 173423,
      175967, 179838, 182382, 184926]
  | 11 =>
    [44544, 65520, 75296, 86976, 90992, 92192, 93672, 93824, 94928, 97088,
      102088, 102192, 146736, 167712, 177488, 187648, 188752, 189856, 192016, 194176,
      197120, 199280, 204280, 204384]
  | 12 =>
    [64192, 84920, 105648, 126720, 131832, 131440, 131044, 130656, 130268, 129880,
      129488, 130520, 194712, 215440, 236168, 257240, 260924, 260532, 260144, 259756,
      259368, 258976, 260008, 261040]
  | 13 =>
    [95536, 108940, 130920, 153808, 167836, 176696, 176880, 176492, 176106, 175718,
      175330, 174944, 270480, 283884, 305864, 328752, 342780, 351640, 351822, 351436,
      351048, 350660, 350274, 349888]
  | 14 =>
    [109632, 117878, 148708, 163312, 190262, 207820, 210440, 216694, 218339, 217953,
      219454, 219068, 328700, 336946, 367776, 382380, 409330, 426888, 429508, 435762,
      437407, 437021, 438522, 438136]
  | 15 =>
    [79852, 86427, 111850, 120024, 143855, 155350, 158580, 168067, 170033, 171424,
      171230, 171181, 251033, 257608, 283031, 291205, 315036, 326531, 329761, 339248,
      341214, 342460, 342411, 342362]
  | 16 =>
    [130852, 191259, 212650, 239256, 287063, 309142, 332564, 359443, 359762, 367984,
      376806, 382861]
  | 17 =>
    [4416, 15552, 26688, 37824, 48960, 60096, 71232, 82368, 93504, 104640,
      115776, 126912]
  | _ => []

/-- The table has an entry for each possible nonzero support. -/
theorem endpointBounds_length {k : ℕ} (hk : k < 18) :
    (endpointBounds k).length = endpointWidth k := by
  exact (by decide +kernel : ∀ i : Fin 18,
    (endpointBounds i).length = endpointWidth i) ⟨k, hk⟩

/-- Required binary rank for one test, including the zero support. -/
def endpointRank (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => (endpointBounds k)[n]?.getD 0

/-- Scan the rank list from position `i + 1`, remembering the last position whose
rank did not exceed `r`. The entries need not be monotone. -/
def scanRanks (r : ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], _, best => best
  | b :: bs, i, best => scanRanks r bs (i + 1) (if b ≤ r then i + 1 else best)

/-- Scanning cannot lower the largest index seen so far. -/
private theorem scanRanks_ge (r : ℕ) (bs : List ℕ) (i best : ℕ) (h : best ≤ i) :
    best ≤ scanRanks r bs i best := by
  induction bs generalizing i best with
  | nil => exact le_rfl
  | cons b bs ih =>
    rw [scanRanks]
    split
    · exact (Nat.le_succ_of_le h).trans (ih _ _ le_rfl)
    · exact ih _ _ (Nat.le_succ_of_le h)

/-- A support passing its rank test is covered by the scan. -/
private theorem scanRanks_index (r : ℕ) (bs : List ℕ) (i best n : ℕ) (h : best ≤ i)
    (hn : n < bs.length) (hr : bs[n]?.getD 0 ≤ r) : i + (n + 1) ≤ scanRanks r bs i best := by
  induction bs generalizing i best n with
  | nil => simp at hn
  | cons b bs ih =>
    rw [scanRanks]
    cases n with
    | zero =>
      change b ≤ r at hr
      rw [ite_eq_left hr]
      exact scanRanks_ge _ _ _ _ le_rfl
    | succ n =>
      rw [show i + (n + 1 + 1) = i + 1 + (n + 1) by omega]
      apply ih _ _ _ (by split <;> omega) (Nat.lt_of_succ_lt_succ hn)
      exact hr

/-- Largest possible number of active labels at the upper end of an interval. -/
def maxLabels (hi : ℕ) : ℕ := min 12 (hi / 1536)

/-- Use twice the shifted threshold at the right endpoint and twice the interval
maximum at every other endpoint. -/
def endpointLimit (hi k : ℕ) : ℕ :=
  let u := if k = 17 then hi + 1536 * maxLabels hi else hi
  scanRanks (2 * u) (endpointBounds k) 0 0

/-- The rank test bounds the number of nonzero entries in a coefficient vector. -/
theorem endpointLimit_ge {hi k n s v : ℕ} (hk : k < 18) (hn : n ≤ endpointWidth k)
    (hs : s ≤ 12) (hv : 1536 * s ≤ v) (hhi : v ≤ hi)
    (hr : endpointRank k n ≤ 2 * (if k = 17 then v + 1536 * s else v)) :
    n ≤ endpointLimit hi k := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    have hs' : s ≤ maxLabels hi := by unfold maxLabels; omega
    have hn' : n < (endpointBounds k).length := by rwa [endpointBounds_length hk]
    rw [endpointRank] at hr
    unfold endpointLimit
    rw [← Nat.zero_add (n + 1)]
    refine scanRanks_index _ _ _ _ _ le_rfl hn' (hr.trans ?_)
    split <;> omega

/-- Pay for a choice of support and at most `endpointLimit hi k` field elements.
When no active position is possible the coefficient vector is uniquely zero. -/
def endpointBits (hi k : ℕ) : ℕ :=
  if endpointLimit hi k = 0 then 0 else endpointWidth k + 192 * endpointLimit hi k

/-- Total cost of the tests numbered below `k`. -/
def endpointTotal (hi : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => endpointTotal hi k + endpointBits hi k

/-- A closed interval of shifted rank thresholds and a common bit budget. -/
structure RankBand where
  /-- Inclusive lower threshold. -/
  lo : ℕ
  /-- Inclusive upper threshold. -/
  hi : ℕ
  /-- Bits for the endpoint coefficients, support and remaining label charge. -/
  bits : ℕ

/-- Intervals covering all thresholds through the cutoff for the tail. -/
def rankBands : List RankBand :=
  [⟨0, 767, 12⟩,
    ⟨768, 1535, 12⟩,
    ⟨1536, 3071, 792⟩,
    ⟨3072, 6143, 2568⟩,
    ⟨6144, 10238, 5088⟩,
    ⟨10239, 13823, 6624⟩,
    ⟨13824, 15359, 7608⟩,
    ⟨15360, 16735, 8568⟩,
    ⟨16736, 18431, 9768⟩,
    ⟨18432, 23934, 11136⟩,
    ⟨23935, 27342, 12600⟩,
    ⟨27343, 31374, 13176⟩,
    ⟨31375, 34557, 14544⟩,
    ⟨34558, 43695, 17448⟩,
    ⟨43696, 55630, 22296⟩,
    ⟨55631, 74610, 27492⟩,
    ⟨74611, 96530, 35556⟩,
    ⟨96531, 117522, 41124⟩,
    ⟨117523, 125516, 43236⟩,
    ⟨125517, 152638, 48804⟩,
    ⟨152639, 177858, 63396⟩]

/-- The interval budget pays for all endpoints, twelve support bits and 576 bits
per active label. The uncharged product is allowed only at `v ≥ 768`. -/
def RankBand.Valid (b : RankBand) : Prop :=
  12 + 576 * maxLabels b.hi + endpointTotal b.hi 18 ≤ b.bits ∧
  (b.hi < 768 ∨ b.bits + 470 ≤ b.lo) ∧ (768 ≤ b.lo ∨ b.bits ≤ 12)

/-- Check the arithmetic and the absence of gaps in one pass over the list. -/
private def checkBands : List RankBand → ℕ → Bool
  | [], lo => decide (cutBits + 450 < lo)
  | b :: bs, lo => decide (b.lo = lo ∧ b.lo ≤ b.hi ∧
      12 + 576 * maxLabels b.hi + endpointTotal b.hi 18 ≤ b.bits ∧
      (b.hi < 768 ∨ b.bits + 470 ≤ b.lo) ∧ (768 ≤ b.lo ∨ b.bits ≤ 12)) &&
    checkBands bs (b.hi + 1)

/-- The interval checker covers every requested threshold by a valid band. -/
private theorem checkBands_spec (bs : List RankBand) (lo v : ℕ)
    (hc : checkBands bs lo = true) (hv : lo ≤ v) (he : v ≤ cutBits + 450) :
    ∃ b ∈ bs, b.lo ≤ v ∧ v ≤ b.hi ∧ b.Valid := by
  induction bs generalizing lo with
  | nil =>
    rw [checkBands, decide_eq_true_eq] at hc
    omega
  | cons b bs ih =>
    rw [checkBands, Bool.and_eq_true, decide_eq_true_eq] at hc
    by_cases h : v ≤ b.hi
    · exact ⟨b, List.mem_cons_self, hc.1.1.trans_le hv, h, hc.1.2.2⟩
    obtain ⟨a, ha, h'⟩ := ih _ hc.2 (by omega)
    exact ⟨a, List.mem_cons_of_mem _ ha, h'⟩

/-- Every shifted threshold falls in an interval with the asserted costs. -/
theorem rankBand_exists (v : ℕ) (he : v ≤ cutBits + 450) :
    ∃ b ∈ rankBands, b.lo ≤ v ∧ v ≤ b.hi ∧ b.Valid :=
  checkBands_spec rankBands 0 v (by decide +kernel) (Nat.zero_le _) he

/-- At thresholds below 768 every admissible endpoint support is empty. -/
theorem RankBand.Valid.empty {b : RankBand} (hb : b.Valid) {k v : ℕ} (hk : k < 18)
    (hlo : b.lo ≤ v) (hv : v < 768) : endpointLimit b.hi k = 0 := by
  have hm : Monotone (endpointTotal b.hi) :=
    monotone_nat_of_le_succ fun n ↦ by rw [endpointTotal]; exact Nat.le_add_right _ _
  have h := hm (show k + 1 ≤ 18 from hk)
  rw [endpointTotal] at h
  have hh := hb.1
  have hp := hb.2.2
  unfold endpointBits at h
  split at h <;> omega

/-- The price index `j` denotes total `j + 1` in the graph count of
`doc/zk/recursion/shared.md`. There are twelve labels and at most 96 units per
label. Allow five bits for the counting method and seven bits for each index. -/
def productPrice (j : Fin 1152) : ℕ := 64 * (j.val + 1) + 12 * (5 + 7)

/-- Additional saving required above the class price. In each interval either
the price fits without using the rank estimate or the Markov estimate must
cover the interval's upper end, 576 correction bits and 410 bits of margin. -/
def productSaving (j : Fin 1152) : ℕ := by
  classical
  exact rankBands.toFinset.sup fun b ↦
    if b.bits + productPrice j + 410 ≤ b.lo then 0 else b.bits + b.hi + 576 + 410

/-- At each threshold use either the class cardinality or its inverse rank mean. -/
theorem productSaving_spec {b : RankBand} (hb : b ∈ rankBands) {v : ℕ}
    (hlo : b.lo ≤ v) (hhi : v ≤ b.hi) (j : Fin 1152) :
    b.bits + productPrice j + 410 ≤ v ∨ b.bits + v + 576 + 410 ≤ productSaving j := by
  classical
  by_cases h : b.bits + productPrice j + 410 ≤ b.lo
  · exact Or.inl (h.trans hlo)
  right
  unfold productSaving
  refine le_trans ?_ (Finset.le_sup (f := fun a : RankBand ↦
    if a.bits + productPrice j + 410 ≤ a.lo then 0 else a.bits + a.hi + 576 + 410)
    (List.mem_toFinset.mpr hb))
  rw [ite_eq_right h]
  omega

end

end LeanVM.Privacy
