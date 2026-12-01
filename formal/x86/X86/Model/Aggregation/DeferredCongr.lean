module

public import X86.Model.Aggregation.Deferred

/-!
# `ADModel.run` reads its input only in range

`run_congr`: two inputs that agree on what the batching reads (the table's words below `nW`, the public inputs' two
elements below `npi`, the claims below `nc = 2 npi`, the sums, the count, the label's four lanes) have the same
transcript before the grind (`f1`) and the same run. The binary's contract reads its input from memory
(`ADDefs.inOf m`), the model from the argument values (`Deferred.inOf`); this equates the two.
-/

namespace X86.Model.Aggregation.Deferred

open X86 X86.Model X86.Pilot.ADModel X86.Pilot.ADCallees

@[expose] public section

theorem foldl_congr {α β : Type} {f g : α → β → α} :
    ∀ {l : List β} (a : α), (∀ x ∈ l, ∀ a, f a x = g a x) → l.foldl f a = l.foldl g a
  | [], _, _ => rfl
  | x :: l, a, h => by
    rw [List.foldl_cons, List.foldl_cons, h x (by simp) a]
    exact foldl_congr _ fun y hy => h y (by simp [hy])

theorem flatMap_congr {α β : Type} {f g : α → List β} : ∀ {l : List α}, (∀ x ∈ l, f x = g x) →
    l.flatMap f = l.flatMap g
  | [], _ => rfl
  | x :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h x (by simp), flatMap_congr fun y hy => h y (by simp [hy])]

theorem dotC_congr (w : Nat → V) {row row' : Nat → BitVec 64} (c : Nat) :
    ∀ n, (∀ k < n, row k = row' k) → dotC w row c n = dotC w row' c n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [dotC]
    rw [dotC_congr w c n fun k hk => h k (by omega), h n (by omega)]

theorem dotV_congr (w : Nat → V) {row row' : Nat → BitVec 64} (n : Nat) (h : ∀ k < n, row k = row' k) :
    dotV w row n = dotV w row' n := by
  unfold dotV
  rw [dotC_congr w 0 n h, dotC_congr w 1 n h]

/-- **What the batching reads of its input.** -/
structure Agree (I J : In) : Prop where
  nW : I.nW = J.nW
  tw : ∀ j < I.nW, I.tw j = J.tw j
  npi : I.npi = J.npi
  pi : ∀ i < I.npi, I.pi i 0 = J.pi i 0 ∧ I.pi i 1 = J.pi i 1
  nc : I.nc = J.nc
  nc2 : I.nc = 2 * I.npi
  pt : ∀ i < I.nc, I.pt i = J.pt i
  val : ∀ i < I.nc, I.val i = J.val i
  sums : I.sums = J.sums
  cnt : I.cnt = J.cnt
  h : ∀ j < 4, I.h j = J.h j

variable {I J : In}

theorem cells_congr (A : Agree I J) : cells I = cells J := by
  unfold cells
  rw [A.cnt, ← A.npi]
  congr 1
  apply flatMap_congr
  intro i hi
  have hi' : i < I.npi := List.mem_range.mp hi
  rw [(A.pi i hi').1, (A.pi i hi').2, A.pt (2 * i) (by rw [A.nc2]; omega), A.pt (2 * i + 1) (by rw [A.nc2]; omega),
    A.val (2 * i) (by rw [A.nc2]; omega), A.val (2 * i + 1) (by rw [A.nc2]; omega)]

theorem f1_congr (A : Agree I J) : f1 I = f1 J := by
  have hs : seedW I.h (fun _ => 0) = seedW J.h (fun _ => 0) := by
    unfold seedW
    congr 1
    funext j
    by_cases hj : j.val < 4
    · simp only [hj, ↓reduceIte, A.h j.val hj]
    · simp only [hj, ↓reduceIte]
  unfold f1 fsNew
  rw [cells_congr A, hs]

theorem lowW_congr (A : Agree I J) (g lam : V) : lowW g I lam = lowW g J lam := by
  unfold lowW
  rw [← A.sums]
  apply List.map_congr_left
  intro j _
  by_cases hj : j / blk < I.nc
  · have hj' : j / blk < J.nc := A.nc ▸ hj
    rw [ite_eq_left_of_eq_true _ _ (eq_true hj), ite_eq_left_of_eq_true _ _ (eq_true hj'), A.pt _ hj]
  · have hj' : ¬j / blk < J.nc := A.nc ▸ hj
    rw [ite_eq_right_of_eq_false _ _ (eq_false hj), ite_eq_right_of_eq_false _ _ (eq_false hj')]

theorem rowsV_congr (A : Agree I J) (L : List V) : rowsV I L = rowsV J L := by
  unfold rowsV rowsLo rowsHi
  rw [← A.nW]
  apply List.map_congr_left
  intro r hr
  have hr' : r < I.nW / blk := List.mem_range.mp hr
  by_cases hc : 3 * (I.nW / 2 ^ 14) ≤ r ∧ r < 16 * (I.nW / 2 ^ 14)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true hc)]
    refine dotV_congr _ _ fun k hk => A.tw _ ?_
    have : blk * r + blk ≤ I.nW := by
      have := Nat.div_mul_le_self I.nW blk
      have : blk * (r + 1) ≤ blk * (I.nW / blk) := Nat.mul_le_mul_left _ hr'
      rw [Nat.mul_comm blk (I.nW / blk)] at this
      rw [Nat.mul_succ] at this
      omega
    omega
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc), ite_eq_right_of_eq_false _ _ (eq_false hc)]

theorem weights_congr (A : Agree I J) (g : V) (lw : List V) : weights g I lw = weights g J lw := by
  unfold weights
  rw [← A.nc, ← A.nW]
  refine foldl_congr _ fun i hi w => ?_
  rw [A.pt i (List.mem_range.mp hi)]

/-- **The run reads its input only in range.** -/
theorem run_congr (A : Agree I J) (g : V) (n : Nat) : run g I n = run g J n := by
  unfold run
  simp only [f1_congr A, lowW_congr A, rowsV_congr A, weights_congr A, A.sums, A.nW]

/-- **The model's guard reads its input only in range.** -/
theorem dims_congr (A : Agree I J) (hD : Dims I) : Dims J := by
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ := hD
  refine ⟨by rw [← A.nc, ← A.npi]; exact d1, by rw [← A.sums, ← A.nc]; exact d2, by rw [← A.nc]; exact d3,
    by rw [← A.npi]; exact d4, by rw [← A.nW]; exact d5, by rw [← A.nW]; exact d6, by rw [← A.nW]; exact d7,
    fun i hi => ?_⟩
  rw [← A.nc] at hi
  rw [← A.pt i hi, ← A.nW]
  exact d8 i hi

theorem Agree.symm (A : Agree I J) : Agree J I where
  nW := A.nW.symm
  tw j hj := (A.tw j (A.nW ▸ hj)).symm
  npi := A.npi.symm
  pi i hi := ⟨(A.pi i (A.npi ▸ hi)).1.symm, (A.pi i (A.npi ▸ hi)).2.symm⟩
  nc := A.nc.symm
  nc2 := by rw [← A.nc, ← A.npi]; exact A.nc2
  pt i hi := (A.pt i (A.nc ▸ hi)).symm
  val i hi := (A.val i (A.nc ▸ hi)).symm
  sums := A.sums.symm
  cnt := A.cnt.symm
  h j hj := (A.h j hj).symm

/-- **The model at the binary's input**: where `I` (the contract's input, read from memory) agrees with the
arguments' values, the model is the run on `I`. -/
theorem agg_of_agree {count : Nat → V} {tw : List (BitVec 64)} {pis : List (List V)} {claims : List (List V × V)}
    {sums : List V} (A : Agree I (inOf count tw pis claims sums)) :
    aggregateDeferredClaims count tw pis claims sums = if Dims I then
      (nonce (f1 I) lamBits).map (fun n => (hPush (hPush [] msgsName (run X86.Pilot.ADCallees.gS I n).msgs) starName
        [(run X86.Pilot.ADCallees.gS I n).value], ((run X86.Pilot.ADCallees.gS I n).chs,
          (run X86.Pilot.ADCallees.gS I n).value)))
      else none := by
  unfold aggregateDeferredClaims
  simp only
  by_cases hD : Dims I
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hD), ite_eq_left_of_eq_true _ _ (eq_true (dims_congr A hD)),
      ← f1_congr A]
    simp only [run_congr A]
  · have hD' : ¬Dims (inOf count tw pis claims sums) := fun h => hD (dims_congr A.symm h)
    rw [ite_eq_right_of_eq_false _ _ (eq_false hD), ite_eq_right_of_eq_false _ _ (eq_false hD')]

end

end X86.Model.Aggregation.Deferred
