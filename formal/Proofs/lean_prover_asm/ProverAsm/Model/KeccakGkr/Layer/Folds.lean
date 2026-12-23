module

public import ProverAsm.Model.KeccakGkr.Layer.Table

/-!
# Folds of the pack rows

The rounds on the table bind challenges `cs` by folding rows, the statement by repeated `packFold`
and the model by `foldPass`. Both give the rows `foldRows cs T`: row `z` is
`Σ_b eq(cs, b)·T(2^|cs|·z + b)`.

* `foldl_packFold_get`, `foldl_packFold_rest`: `cs.foldl packFold st` is `st`'s rows folded;
* `sumcheckBy_bind_congr`, `sumcheckBy_state`, `sumcheckBy_length`: a sumcheck's result is its
  challenges, as many as its rounds, and the state folded at them;
* `foldPass_eq`, `foldWrite_get`, `foldPass_write`: the rows `foldPass` writes are the folded rows,
  and its padding rows stand for the folded padding.
-/

namespace ProverAsm.Model.KeccakGkr.Layer

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Prover.KeccakGkr

@[expose] public section

/-- The rows of `T` folded at `cs`: row `z` is `Σ_b eq(cs, b)·T(2^|cs|·z + b)`. -/
def foldRows (cs : List E) (T : ℕ → ℕ → E) (z j : ℕ) : E :=
  ∑ b ∈ Finset.range (2 ^ cs.length), (eqTable cs).getD b 0 * T (2 ^ cs.length * z + b) j

/-! ## The statement's folds -/

theorem foldl_packFold_rest (cs : List E) (st : PackState) :
    (cs.foldl packFold st).rest = st.rest.drop cs.length := by
  induction cs generalizing st with
  | nil => rfl
  | cons c cs ih =>
    rw [List.foldl_cons, ih, show (packFold st c).rest = st.rest.tail from rfl, List.length_cons,
      List.drop_add_one_eq_tail_drop, List.drop_tail]
    rw [List.tail_drop]

/-- **Repeated `packFold` folds the rows at the equality weights of the challenges.** -/
theorem foldl_packFold_get (st : PackState) (cs : List E) {z j : ℕ}
    (hcs : cs.length ≤ st.rest.length) (hz : z < 2 ^ (st.rest.length - cs.length)) (hj : j < 1600) :
    (cs.foldl packFold st).get z j =
      ∑ b ∈ Finset.range (2 ^ cs.length), (eqTable cs).getD b 0 * st.get (2 ^ cs.length * z + b) j := by
  induction cs generalizing st z with
  | nil => simp [eqTable]
  | cons c cs ih =>
    rw [List.length_cons] at hcs hz ⊢
    have hrest : (packFold st c).rest.length = st.rest.length - 1 := by
      rw [show (packFold st c).rest = st.rest.tail from rfl, List.length_tail]
    rw [List.foldl_cons, ih (packFold st c) (by rw [hrest]; omega)
      (by rw [hrest, show st.rest.length - 1 - cs.length = st.rest.length - (cs.length + 1) by omega];
          exact hz)]
    rw [pow_succ, Nat.mul_comm (2 ^ cs.length) 2, sum_range_two_mul]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hb := Finset.mem_range.1 hb
    have hlt : 2 ^ cs.length * z + b < 2 ^ (st.rest.length - 1) := by
      have h1 : 2 ^ cs.length * (z + 1) ≤ 2 ^ cs.length * 2 ^ (st.rest.length - (cs.length + 1)) :=
        Nat.mul_le_mul_left _ hz
      rw [← pow_add, show cs.length + (st.rest.length - (cs.length + 1)) = st.rest.length - 1 by
        omega] at h1
      rw [Nat.mul_add, Nat.mul_one] at h1
      omega
    rw [packFold_get st c hlt hj, getD_eqTable_cons, getD_eqTable_cons]
    simp only [Nat.mul_mod_right, show (2 * b + 1) % 2 = 1 by omega, ite_true,
      show (1 : ℕ) ≠ 0 by decide, ite_false, Nat.mul_div_right _ (show 0 < 2 by decide),
      show (2 * b + 1) / 2 = b by omega]
    rw [show 2 * 2 ^ cs.length * z + 2 * b = 2 * (2 ^ cs.length * z + b) by ring,
      show 2 * 2 ^ cs.length * z + (2 * b + 1) = 2 * (2 ^ cs.length * z + b) + 1 by ring]
    ring2

/-- `foldl_packFold_get` as `foldRows`. -/
theorem foldl_packFold_get' (st : PackState) (cs : List E) {z j : ℕ}
    (hcs : cs.length ≤ st.rest.length) (hz : z < 2 ^ (st.rest.length - cs.length)) (hj : j < 1600) :
    (cs.foldl packFold st).get z j = foldRows cs st.get z j :=
  foldl_packFold_get st cs hcs hz hj

/-! ## Sumchecks' results -/

/-- **A sumcheck's continuation reads its result where the result is the challenges, as many as
the rounds, and the state folded at them.** -/
theorem sumcheckBy_bind_congr {σ β : Type} (round : σ → List E) (fold : σ → E → σ) :
    ∀ (modes : List (Option E)) (st : σ) (K K' : List E × σ → Script β),
      (∀ r : List E × σ, r.1.length = modes.length → r.2 = r.1.foldl fold st → K r = K' r) →
      (sumcheckBy round fold modes st).bind K = (sumcheckBy round fold modes st).bind K'
  | [], st, K, K', h => h ([], st) rfl rfl
  | mode :: modes, st, K, K', h => by
    simp only [sumcheckBy, Script.bind_assoc]
    refine Script.bind_congr fun _ _ ↦ ?_
    simp only [Script.sampleE, Script.bind]
    congr 1
    funext c
    refine sumcheckBy_bind_congr round fold modes (fold st c) _ _ fun r h1 h2 ↦ ?_
    exact h (c :: r.1, r.2) (by simp [h1]) (by rw [List.foldl_cons]; exact h2)

/-- **A sumcheck returns the state folded at its challenges.** -/
theorem sumcheckBy_state {σ β : Type} (round : σ → List E) (fold : σ → E → σ)
    (modes : List (Option E)) (st : σ) (K : List E × σ → Script β) :
    (sumcheckBy round fold modes st).bind K =
      (sumcheckBy round fold modes st).bind fun r ↦ K (r.1, r.1.foldl fold st) :=
  sumcheckBy_bind_congr round fold modes st _ _ fun r _ h ↦ by rw [← h]

/-- **A sumcheck returns one challenge per round.** -/
theorem sumcheckBy_length {σ β : Type} (round : σ → List E) (fold : σ → E → σ)
    (modes : List (Option E)) (st : σ) (K K' : List E × σ → Script β)
    (h : ∀ r : List E × σ, r.1.length = modes.length → K r = K' r) :
    (sumcheckBy round fold modes st).bind K = (sumcheckBy round fold modes st).bind K' :=
  sumcheckBy_bind_congr round fold modes st _ _ fun r h1 _ ↦ h r h1

/-! ## The model's folds -/

/-- `foldPass`'s rows: row `r` of `segment` of the layout after binding `challenges`, at position
`j`, is the rows of `src` it folds from at the weights `eq(challenges)`, the first row plus the
others' differences from it. -/
def foldWrite (src : Array Row) (from_ : Rows) (pads : Array Row) (challenges : List E)
    (segment r : ℕ) : Row :=
  let dst := challenges.foldl (fun layout _ ↦ layout.next) from_
  let eq := eqTable challenges
  let v := dst.m * segment + r
  let row (b : Nat) : Row :=
    let u := eq.size * v + b
    from_.row src pads (u / from_.m) (u % from_.m)
  let lo := row 0
  Array.ofFn (n := keccakBits) fun j ↦
    lo.getD j.val 0 + sumRange (eq.size - 1) fun b ↦
      eq.getD (b + 1) 0 * (lo.getD j.val 0 + (row (b + 1)).getD j.val 0)

theorem foldPass_eq (rd : RoundData) (src : Array Row) (from_ : Rows) (pads : Array Row)
    (cs point : List E) :
    foldPass rd src from_ pads cs point =
      ((pass rd (cs.foldl (fun l _ ↦ l.next) from_) pads point (foldWrite src from_ pads cs)).1,
        (pass rd (cs.foldl (fun l _ ↦ l.next) from_) pads point (foldWrite src from_ pads cs)).2,
        cs.foldl (fun l _ ↦ l.next) from_) := rfl

/-- The first row plus the weighted differences is the weighted sum, the weights summing to one. -/
theorem first_add_diffs (e x : ℕ → E) (N : ℕ) (he : ∑ b ∈ Finset.range (N + 1), e b = 1) :
    x 0 + ∑ b ∈ Finset.range N, e (b + 1) * (x 0 + x (b + 1)) =
      ∑ b ∈ Finset.range (N + 1), e b * x b := by
  rw [Finset.sum_range_succ'] at he ⊢
  have he0 : e 0 = 1 + ∑ b ∈ Finset.range N, e (b + 1) := by
    rw [← he]
    ring2
  rw [he0]
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  ring2

/-- **A written row is the folded rows**, where the rows it reads stand for `T`. -/
theorem foldWrite_get {T : ℕ → ℕ → E} {src pads : Array Row} {from_ : Rows}
    (hT : TableRepr T from_ src pads) (hm : 0 < from_.m) (cs : List E) (seg r : ℕ)
    (hseg : ∀ b < 2 ^ cs.length,
      (2 ^ cs.length * ((cs.foldl (fun l _ ↦ l.next) from_).m * seg + r) + b) / from_.m <
        from_.segments)
    {j : ℕ} (hj : j < 1600) :
    (foldWrite src from_ pads cs seg r).getD j 0 =
      foldRows cs T ((cs.foldl (fun l _ ↦ l.next) from_).m * seg + r) j := by
  set dst := cs.foldl (fun l _ ↦ l.next) from_
  have hrow (b : ℕ) (hb : b < 2 ^ cs.length) :
      (from_.row src pads ((2 ^ cs.length * (dst.m * seg + r) + b) / from_.m)
        ((2 ^ cs.length * (dst.m * seg + r) + b) % from_.m)).getD j 0 =
        T (2 ^ cs.length * (dst.m * seg + r) + b) j := by
    rw [hT.get _ (hseg b hb) _ (Nat.mod_lt _ hm) j hj, Nat.mod_add_div]
  unfold foldWrite
  simp only [size_eqTable]
  rw [getD_ofFn_lt _ (show j < keccakBits from hj)]
  simp only
  rw [sumRange_eq, hrow 0 (Nat.two_pow_pos _), foldRows]
  simp only [Nat.add_zero]
  have hN : 2 ^ cs.length = 2 ^ cs.length - 1 + 1 := by have := Nat.two_pow_pos cs.length; omega
  have he := sum_eqTable cs
  rw [hN] at he
  have := first_add_diffs (fun b ↦ (eqTable cs).getD b 0)
    (fun b ↦ T (2 ^ cs.length * (dst.m * seg + r) + b) j) _ he
  simp only [Nat.add_zero] at this
  rw [hN]
  rw [← hN] at this ⊢
  rw [← this]
  congr 1
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  rw [hrow (b + 1) (by have := Finset.mem_range.1 hb; omega)]

/-- **A padding row stands for the folded rows**, where every row they fold from is the padding
row of the same segment. -/
theorem foldRows_pad {T : ℕ → ℕ → E} {src pads : Array Row} {from_ : Rows}
    (hT : TableRepr T from_ src pads) (hm : 0 < from_.m) (cs : List E) (seg z : ℕ)
    (hpad : ∀ b < 2 ^ cs.length, (2 ^ cs.length * z + b) / from_.m = seg ∧
      from_.live ≤ (2 ^ cs.length * z + b) % from_.m)
    (hseg : seg < from_.segments) {j : ℕ} (hj : j < 1600) :
    (pads.getD seg #[]).getD j 0 = foldRows cs T z j := by
  have hrow (b : ℕ) (hb : b < 2 ^ cs.length) :
      T (2 ^ cs.length * z + b) j = (pads.getD seg #[]).getD j 0 := by
    obtain ⟨h1, h2⟩ := hpad b hb
    have := hT.get seg hseg _ (Nat.mod_lt (2 ^ cs.length * z + b) hm) j hj
    rw [← h1, Nat.mod_add_div, h1] at this
    rw [← this, Rows.row, ite_eq_right (by omega)]
  rw [foldRows, Finset.sum_congr rfl fun b hb ↦ by rw [hrow b (Finset.mem_range.1 hb)],
    ← Finset.sum_mul, sum_eqTable, one_mul]

/-! ## `foldPass`'s rows -/

/-- What `pass_table` and `passSums_eq` ask of the layout, the written and the padding rows, for
the rows `foldRows cs T` laid out as `dst`. -/
def FoldHyps (T : ℕ → ℕ → E) (src pads : Array Row) (from_ dst : Rows) (cs : List E) : Prop :=
  dst.live ≤ dst.m ∧
  (∀ seg < dst.segments, ∀ r < dst.live, ∀ j < 1600,
    (foldWrite src from_ pads cs seg r).getD j 0 = foldRows cs T (r + dst.m * seg) j) ∧
  (∀ seg < dst.segments, ∀ r, dst.live ≤ r → r < dst.m → ∀ j < 1600,
    (pads.getD seg #[]).getD j 0 = foldRows cs T (r + dst.m * seg) j)

/-- Row `P·(m·seg + r) + b` of a layout of `P·m` rows a segment is row `P·r + b` of segment `seg`. -/
private theorem block_div_mod {P m M seg r b : ℕ} (hPm : P * m = M) (hM : 0 < M) (hr : r < m)
    (hb : b < P) :
    (P * (m * seg + r) + b) / M = seg ∧ (P * (m * seg + r) + b) % M = P * r + b := by
  have hlt : P * r + b < M := by
    have := Nat.mul_le_mul_left P (show r + 1 ≤ m by omega)
    rw [Nat.mul_add, Nat.mul_one] at this
    omega
  have he : P * (m * seg + r) + b = M * seg + (P * r + b) := by
    rw [← hPm, Nat.mul_add, Nat.mul_assoc]; omega
  rw [he, Nat.mul_add_div hM, Nat.div_eq_of_lt hlt, Nat.add_zero, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hlt]
  exact ⟨rfl, rfl⟩

/-- The hypotheses when each segment's rows fold within the segment: `2^|cs|·dst.m = from.m`. -/
theorem foldHyps_within {T : ℕ → ℕ → E} {src pads : Array Row} {from_ dst : Rows}
    (hT : TableRepr T from_ src pads) (cs : List E) (hdst : cs.foldl (fun l _ ↦ l.next) from_ = dst)
    (hPm : 2 ^ cs.length * dst.m = from_.m) (hM : 0 < from_.m) (hS : dst.segments = from_.segments)
    (hlive : dst.live ≤ dst.m) (hL : from_.live ≤ 2 ^ cs.length * dst.live) :
    FoldHyps T src pads from_ dst cs := by
  subst hdst
  refine ⟨hlive, fun seg hseg r hr j hj ↦ ?_, fun seg hseg r hr1 hr2 j hj ↦ ?_⟩
  · rw [foldWrite_get hT hM cs seg r (fun b hb ↦ by
      rw [(block_div_mod hPm hM (by omega) hb).1]; omega) hj, Nat.add_comm]
  · refine foldRows_pad hT hM cs seg _ (fun b hb ↦ ?_) (by omega) hj
    rw [Nat.add_comm r]
    obtain ⟨h1, h2⟩ := block_div_mod hPm hM hr2 hb
    refine ⟨h1, ?_⟩
    rw [h2]
    have := Nat.mul_le_mul_left (2 ^ cs.length) hr1
    omega

/-- The hypotheses when the segments merge into one, every row written: `dst.live = dst.m`. -/
theorem foldHyps_merge {T : ℕ → ℕ → E} {src pads : Array Row} {from_ dst : Rows}
    (hT : TableRepr T from_ src pads) (cs : List E) (hdst : cs.foldl (fun l _ ↦ l.next) from_ = dst)
    (hM : 0 < from_.m) (hone : dst.segments = 1) (hlive : dst.live = dst.m)
    (hle : 2 ^ cs.length * dst.m ≤ from_.m * from_.segments) :
    FoldHyps T src pads from_ dst cs := by
  subst hdst
  refine ⟨hlive.le, fun seg hseg r hr j hj ↦ ?_, fun seg hseg r hr1 hr2 j hj ↦ by omega⟩
  obtain rfl : seg = 0 := by omega
  rw [foldWrite_get hT hM cs 0 r (fun b hb ↦ ?_) hj, Nat.add_comm]
  rw [Nat.div_lt_iff_lt_mul hM, Nat.mul_comm (from_.segments)]
  rw [hlive] at hr
  have := Nat.mul_le_mul_left (2 ^ cs.length) (Nat.succ_le_of_lt hr)
  rw [Nat.mul_succ] at this
  simp only [Nat.mul_zero, Nat.zero_add]
  omega

/-- **`foldPass` writes the folded rows, and its padding rows stand for the folded padding**, for
one or two challenges on a layout of `2^a ≥ 2` rows a segment, the second challenge past the segment
only when two segments merge. -/
theorem foldPass_write {T : ℕ → ℕ → E} {src pads : Array Row} {from_ : Rows}
    (hT : TableRepr T from_ src pads) (cs : List E) (hcs : cs.length = 1 ∨ cs.length = 2) {a : ℕ}
    (hm : from_.m = 2 ^ a) (ha : 1 ≤ a)
    (hk : cs.length ≤ a + if from_.segments = 2 then 1 else 0) :
    FoldHyps T src pads from_ (cs.foldl (fun l _ ↦ l.next) from_) cs := by
  have hL := hT.live_le
  have hM : 0 < from_.m := by rw [hm]; exact Nat.two_pow_pos a
  obtain ⟨M, L, S⟩ := from_
  simp only at hm hL hM hk
  rcases hcs with hc | hc
  · obtain ⟨c, rfl⟩ : ∃ c, cs = [c] := List.length_eq_one_iff.1 hc
    simp only [List.length_singleton] at hk
    simp only [List.foldl_cons, List.foldl_nil, Rows.next]
    rcases (show a = 1 ∨ 2 ≤ a by omega) with rfl | ha
    · simp only [pow_one] at hm
      subst hm
      simp only [ite_true]
      exact foldHyps_merge hT [c] (by simp [Rows.next]) hM rfl rfl (by simp)
    · have h4 : M % 4 = 0 := by
        rw [hm, show a = 2 + (a - 2) by omega, pow_add]; simp [Nat.mul_mod_right]
      have h2 : M ≠ 2 := by omega
      simp only [h2, ite_false]
      exact foldHyps_within hT [c] (by simp [Rows.next, h2]) (by simp; omega) hM rfl
        (by simp only; omega) (by simp; omega)
  · obtain ⟨c1, c2, rfl⟩ : ∃ c1 c2, cs = [c1, c2] := by
      match cs, hc with
      | [c1, c2], _ => exact ⟨c1, c2, rfl⟩
    simp only [List.length_cons, List.length_nil] at hk
    simp only [List.foldl_cons, List.foldl_nil, Rows.next]
    rcases (show a = 1 ∨ a = 2 ∨ 3 ≤ a by omega) with rfl | rfl | ha
    · simp only [pow_one] at hm
      subst hm
      have hS : S = 2 := by by_contra h; simp [h] at hk
      subst hS
      simp only [ite_true]
      exact foldHyps_merge hT [c1, c2] (by simp [Rows.next]) hM rfl rfl (by simp)
    · simp only [show 2 ^ 2 = 4 from rfl] at hm
      subst hm
      simp only [show (4 : ℕ) ≠ 2 by decide, ite_false, show (4 : ℕ) / 2 = 2 from rfl, ite_true]
      exact foldHyps_merge hT [c1, c2] (by simp [Rows.next]) hM rfl rfl
        (by simp only [List.length_cons, List.length_nil]; omega)
    · have h8 : M % 8 = 0 := by
        rw [hm, show a = 3 + (a - 3) by omega, pow_add]; simp [Nat.mul_mod_right]
      have h2 : M ≠ 2 := by omega
      have h2' : M / 2 ≠ 2 := by omega
      simp only [h2, h2', ite_false]
      exact foldHyps_within hT [c1, c2] (by simp [Rows.next, h2, h2']) (by simp; omega) hM rfl
        (by simp only; omega) (by simp; omega)

end

end ProverAsm.Model.KeccakGkr.Layer
