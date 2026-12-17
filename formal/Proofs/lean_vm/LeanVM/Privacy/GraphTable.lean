module

public import LeanVM.Privacy.EndpointBounds

/-!
# Integer bounds for the product moments

The two restrictions in `doc/zk/recursion/shared.md` use either the whole set
of packs or two equal halves. Both cases can be expressed with two mean factors
of denominator `2 ^ 24`, raised together to the power `65536`. The table below
specifies the required sign weights. The integer checks prove that these weights
suffice for the product count in every rank interval.
-/

@[expose] public section

namespace LeanVM.Privacy

noncomputable section

/-- Required weights over an interval of positive price totals. For totals up
to 431 the two weights are twice the corresponding bounds at length `2 ^ 15`.
Above that the two weights coincide and give the bound at length `2 ^ 16`. -/
structure GraphRow where
  /-- First price total covered by this row. -/
  lo : ℕ
  /-- Last price total covered by this row. -/
  hi : ℕ
  /-- Lower bound for the first normalized sign weight. -/
  first : ℕ
  /-- Lower bound for the second normalized sign weight. -/
  second : ℕ
  /-- Inverse rank moment saving in bits, including the price of the class. -/
  saving : ℕ

/-- Sufficient sign weights obtained from the price ranges in
`doc/zk/recursion/shared.py` for the 376-pair comparison. -/
def graphRows : List GraphRow :=
  [⟨1, 7, 0, 3540, 10289⟩,
    ⟨8, 27, 0, 5752, 18184⟩,
    ⟨28, 48, 0, 7552, 24649⟩,
    ⟨49, 73, 0, 7964, 26249⟩,
    ⟨74, 88, 0, 8842, 27209⟩,
    ⟨89, 97, 0, 9264, 30305⟩,
    ⟨98, 105, 0, 11548, 36049⟩,
    ⟨106, 125, 0, 12274, 44200⟩,
    ⟨126, 168, 0, 12862, 46952⟩,
    ⟨169, 192, 0, 14162, 53360⟩,
    ⟨193, 212, 0, 14986, 54640⟩,
    ⟨213, 228, 0, 15482, 60272⟩,
    ⟨229, 229, 0, 15488, 60336⟩,
    ⟨230, 254, 0, 15872, 61936⟩,
    ⟨255, 258, 3540, 16336, 66743⟩,
    ⟨259, 271, 4692, 16336, 79617⟩,
    ⟨272, 325, 7552, 16716, 83073⟩,
    ⟨326, 327, 9384, 16868, 99984⟩,
    ⟨328, 367, 10012, 16868, 102544⟩,
    ⟨368, 431, 11328, 16934, 106640⟩,
    ⟨432, 443, 16464, 16464, 131584⟩,
    ⟨444, 444, 16467, 16467, 131648⟩,
    ⟨445, 601, 17352, 17352, 141696⟩,
    ⟨602, 623, 19691, 19691, 173088⟩,
    ⟨624, 624, 19692, 19692, 173152⟩,
    ⟨625, 725, 20135, 20135, 179616⟩,
    ⟨726, 857, 21614, 21614, 188064⟩,
    ⟨858, 890, 22398, 22398, 216736⟩,
    ⟨891, 968, 22670, 22670, 221728⟩,
    ⟨969, 1021, 22849, 22849, 225120⟩,
    ⟨1022, 1069, 23012, 23012, 228192⟩,
    ⟨1070, 1146, 23263, 23263, 233120⟩,
    ⟨1147, 1152, 23283, 23283, 233504⟩]

/-- Numerator of a mean factor at denominator `2 ^ 24`. The field coefficient
is nonzero with probability at least `511 / 512` after a hit. -/
def signNumerator (a : ℕ) : ℕ := 2 ^ 24 - 511 * a

/-- Largest price in the interval. -/
def GraphRow.price (g : GraphRow) : ℕ := 64 * g.hi + 144

/-- The inverse rank saving pays for a rank interval unless the price alone fits. -/
def GraphRow.covers (g : GraphRow) (b : RankBand) : Bool :=
  decide (b.bits + g.price + 410 ≤ b.lo ∨
    g.price + (b.bits + b.hi + 576 + 410) ≤ g.saving)

/-- Check the sign numerators, the saving on 4096 positions and the intervening
rank intervals. Sixteen copies of the checked power give the desired moment. -/
def GraphRow.check (g : GraphRow) : Bool :=
  decide (511 * g.first ≤ 2 ^ 24 ∧ 511 * g.second ≤ 2 ^ 24 ∧
    (signNumerator g.first * signNumerator g.second) ^ 4096 *
      2 ^ ((g.saving + 15) / 16) ≤ 2 ^ (48 * 4096) ∧ g.price ≤ g.saving) &&
    rankBands.all g.covers

/-- Check for gaps in the price intervals and validate each row. -/
private def checkGraph : List GraphRow → ℕ → Bool
  | [], lo => decide (1152 < lo)
  | g :: gs, lo => decide (g.lo = lo ∧ g.lo ≤ g.hi) && g.check && checkGraph gs (g.hi + 1)

/-- All the numerical checks, including the integer powers, hold. -/
private theorem graph_checked : checkGraph graphRows 1 = true := by decide +kernel

/-- Every requested price is covered by a checked row. -/
private theorem checkGraph_spec (gs : List GraphRow) (lo t : ℕ)
    (hc : checkGraph gs lo = true) (ht : lo ≤ t) (he : t ≤ 1152) :
    ∃ g ∈ gs, g.lo ≤ t ∧ t ≤ g.hi ∧ g.check = true := by
  induction gs generalizing lo with
  | nil =>
    rw [checkGraph, decide_eq_true_eq] at hc
    omega
  | cons g gs ih =>
    rw [checkGraph, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
    by_cases h : t ≤ g.hi
    · exact ⟨g, List.mem_cons_self, hc.1.1.1.trans_le ht, h, hc.1.2⟩
    obtain ⟨a, ha, h'⟩ := ih _ hc.2 (by omega)
    exact ⟨a, List.mem_cons_of_mem _ ha, h'⟩

/-- A checked row for a product price index. -/
theorem graphRow_exists (j : Fin 1152) :
    ∃ g ∈ graphRows, g.lo ≤ j.val + 1 ∧ j.val + 1 ≤ g.hi ∧ g.check = true :=
  checkGraph_spec graphRows 1 _ graph_checked (Nat.succ_pos _) j.isLt

/-- The required saving of the product count follows from the price interval's
largest price and the tests against all rank intervals. -/
theorem GraphRow.saving_ge {g : GraphRow} (hc : g.check = true) {j : Fin 1152}
    (hj : j.val + 1 ≤ g.hi) : productPrice j + productSaving j ≤ g.saving := by
  classical
  rw [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  have hp : productPrice j ≤ g.price := Nat.add_le_add_right (Nat.mul_le_mul_left 64 hj) _
  have h := hp.trans hc.1.2.2.2
  rw [Nat.add_comm, ← Nat.le_sub_iff_add_le h, productSaving]
  apply Finset.sup_le
  intro b hb
  have hb' := hc.2 b (List.mem_toFinset.mp hb)
  rw [covers, decide_eq_true_eq] at hb'
  split
  · exact Nat.zero_le _
  rename_i hn
  have hs := hb'.resolve_left fun h' ↦
    hn ((Nat.add_le_add_right (Nat.add_le_add_left hp b.bits) _).trans h')
  rw [Nat.le_sub_iff_add_le h, Nat.add_comm]
  exact (Nat.add_le_add_right hp _).trans hs

end

end LeanVM.Privacy
