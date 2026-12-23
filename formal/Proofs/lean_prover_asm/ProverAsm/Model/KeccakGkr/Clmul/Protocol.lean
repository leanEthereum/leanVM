module

public import ProverAsm.Model.KeccakGkr.Clmul.Basis
public import ProverAsm.FieldE.Equiv
public import ProverAsm.Mle.Eq

/-!
# The claims' weights: `protocol.rs`

- `muAt`, the Rust's `mu_at` (`protocol.rs:34`): each instance's weight, its embedding at `s`. It
  is the statement's `keccakInstanceWeights` (`muAt_eq`).
- `chiWeights`, the Rust's `chi_weights` (`protocol.rs:48`): the layer's three column weights
  batched by `β`, a scatter over positions. On an equality table it is the statement's
  `batchWeights`, a gather (`chiWeights_eqTable`).
- `firstClaim`, the Rust's `first_claim` (`protocol.rs:59`).
-/

namespace ProverAsm.Model.KeccakGkr.Clmul

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Prover.KeccakGkr

@[expose] public section

/-! ## `mu_at` -/

/-- **`protocol::mu_at`** (`protocol.rs:34`): instance `i`'s weight, the powers `s^b`, `b < 24`,
at the set bits of its embedding `RMFE.emb[i]` (`rmfeEmbed`), summed from zero. -/
def muAt (s : E) (i : ℕ) : E :=
  let powers := powers s 24
  ((List.range 24).filter fun b ↦ (rmfeEmbed.getD i 0 >>> b) &&& 1 == 1).foldl
    (fun acc b ↦ acc + powers.getD b 0) 0

/-- A filter, then a map, is a `filterMap`. -/
theorem foldl_filter_map {α : Type} (p : α → Bool) (f : α → E) (l : List α) (acc : E) :
    (l.filter p).foldl (fun acc b ↦ acc + f b) acc =
      (l.filterMap fun b ↦ if p b then some (f b) else none).foldl (· + ·) acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons x l ih =>
    by_cases h : p x
    · simp only [List.filter_cons, h, ite_true, List.foldl_cons, List.filterMap_cons]; exact ih _
    · simp only [List.filter_cons, h, Bool.false_eq_true, ite_false, List.filterMap_cons]
      exact ih _

theorem shiftRight_and_one (e b : ℕ) : ((e >>> b) &&& 1 == 1) = e.testBit b := by
  have h := Nat.mod_two_eq_zero_or_one (e >>> b)
  rw [Nat.testBit, Nat.and_comm 1, Nat.and_one_is_mod]
  rcases h with h | h <;> simp [h]

/-- **`mu_at` is the statement's `keccakInstanceWeights`.** -/
theorem muAt_eq (s : E) {i : ℕ} (hi : i < 16) :
    muAt s i = (keccakInstanceWeights s).getD i 0 := by
  have hlen : i < rmfeEmbed.length := by simp [rmfeEmbed]; omega
  rw [keccakInstanceWeights, muAt]
  conv_rhs => rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlen,
    Option.map_some, Option.getD_some]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some,
    foldl_filter_map]
  simp only [shiftRight_and_one]
  rfl

/-! ## `chi_weights` -/

/-- **`protocol::chi_weights`** (`protocol.rs:48`): for each position `j`, `eq[j]` added at `j`,
`β·eq[j]` one column along and `β²·eq[j]` two along, `betaSq` the value of `beta.square()`. -/
def chiWeights (eq : ℕ → E) (beta betaSq : E) : ℕ → E :=
  (List.range 1600).foldl (fun out j ↦
    let out := Function.update out j (out j + eq j)
    let out := Function.update out (keccakAlong j 1) (out (keccakAlong j 1) + beta * eq j)
    Function.update out (keccakAlong j 2) (out (keccakAlong j 2) + betaSq * eq j))
    fun _ ↦ 0

/-- One column along, back by four. -/
theorem keccakAlong_eq_iff {j j' k : ℕ} (hj : j < 1600) (hj' : j' < 1600) (hk : k < 5) :
    keccakAlong j' k = j ↔ j' = keccakAlong j (5 - k) := by
  simp only [keccakAlong]; omega

theorem keccakAlong_lt {j : ℕ} (k : ℕ) (hj : j < 1600) : keccakAlong j k < 1600 := by
  simp only [keccakAlong]; omega

/-- One step of `chi_weights` at position `j'`, read at `j`. -/
theorem chiWeights_step (eq : ℕ → E) (beta betaSq : E) (f : ℕ → E) (j' j : ℕ) :
    (let out := Function.update f j' (f j' + eq j')
     let out := Function.update out (keccakAlong j' 1) (out (keccakAlong j' 1) + beta * eq j')
     Function.update out (keccakAlong j' 2) (out (keccakAlong j' 2) + betaSq * eq j')) j =
      f j + (((if j' = j then eq j' else 0) +
        if keccakAlong j' 1 = j then beta * eq j' else 0) +
        if keccakAlong j' 2 = j then betaSq * eq j' else 0) := by
  have d1 : keccakAlong j' 1 ≠ j' := by simp only [keccakAlong]; omega
  have d2 : keccakAlong j' 2 ≠ j' := by simp only [keccakAlong]; omega
  have d3 : keccakAlong j' 2 ≠ keccakAlong j' 1 := by simp only [keccakAlong]; omega
  have e1 := d1.symm
  have e2 := d2.symm
  have e3 := d3.symm
  dsimp only
  simp only [Function.update_apply, d1, d2, d3, ite_false]
  by_cases h2 : j = keccakAlong j' 2
  · subst h2; simp [*]
  · have g2 := Ne.symm h2
    by_cases h1 : j = keccakAlong j' 1
    · subst h1; simp [*]
    · have g1 := Ne.symm h1
      by_cases h0 : j = j'
      · subst h0; simp [*]
      · have g0 := Ne.symm h0
        simp [*]

/-- The sum of the weights scattered to `j` from `k` columns back. -/
theorem sum_along (g : ℕ → E) {j k : ℕ} (hj : j < 1600) (hk : k < 5) :
    ∑ j' ∈ Finset.range 1600, (if keccakAlong j' k = j then g j' else 0) =
      g (keccakAlong j (5 - k)) := by
  rw [Finset.sum_eq_single (keccakAlong j (5 - k))]
  · simp only [(keccakAlong_eq_iff hj (keccakAlong_lt (5 - k) hj) hk).2 rfl, ite_true]
  · intro j' hj' hne
    simp only [show ¬ keccakAlong j' k = j from fun h ↦
      hne ((keccakAlong_eq_iff hj (Finset.mem_range.1 hj') hk).1 h), ite_false]
  · intro h; exact absurd (Finset.mem_range.2 (keccakAlong_lt (5 - k) hj)) h

/-- **`chi_weights`' entry `j`**: `eq[j] + β·(eq[j - 1 column] + β·eq[j - 2 columns])`. -/
theorem chiWeights_apply (eq : ℕ → E) (beta betaSq : E) {j : ℕ} (hj : j < 1600) :
    chiWeights eq beta betaSq j =
      eq j + beta * eq (keccakAlong j 4) + betaSq * eq (keccakAlong j 3) := by
  have h := (foldl_range_sum (fun f : ℕ → E ↦ f j) (fun out j ↦
    let out := Function.update out j (out j + eq j)
    let out := Function.update out (keccakAlong j 1) (out (keccakAlong j 1) + beta * eq j)
    Function.update out (keccakAlong j 2) (out (keccakAlong j 2) + betaSq * eq j))
    (fun _ ↦ True) _ 1600 (fun f j' _ _ ↦ ⟨trivial, chiWeights_step eq beta betaSq f j' j⟩) 1600 le_rfl
    (fun _ ↦ 0) trivial).2
  rw [chiWeights, h, zero_add, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq' (Finset.range 1600) j eq, sum_along (fun j' ↦ beta * eq j') hj (by norm_num),
    sum_along (fun j' ↦ betaSq * eq j') hj (by norm_num)]
  simp only [Finset.mem_range, hj, ite_true, Nat.reduceSub]

/-- **On an equality table, `chi_weights` is the statement's `batchWeights`**, with
`betaSq = β·β`. -/
theorem chiWeights_eqTable (p : List E) (beta : E) {j : ℕ} (hj : j < 1600) :
    chiWeights (fun j ↦ (eqTable p).getD j 0) beta (beta * beta) j =
      (batchWeights p beta).getD j 0 := by
  rw [chiWeights_apply _ _ _ hj, batchWeights, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (by simpa [keccakBits] using hj)]
  simp only [Option.map_some, Option.getD_some]
  ring

open ProverAsm.FieldE in
/-- **`chi_weights` on the prover's `F192`**: `beta.square()` (`FieldE.square`, `toE_square`),
on `eq_table`'s output (`Mle.eqTableM`, `eqTableM_eq`), is `batchWeights`. -/
theorem chiWeights_F192 (threads : ℕ) (p : List E) (beta : F192) {j : ℕ} (hj : j < 1600) :
    chiWeights (fun j ↦ (Mle.eqTableM threads p).getD j 0) beta.toE (square beta).toE j =
      (batchWeights p beta.toE).getD j 0 := by
  rw [Mle.eqTableM_eq, toE_square, chiWeights_eqTable p _ hj]

/-! ## `first_claim` -/

/-- **`protocol::first_claim`** (`protocol.rs:59`): the claim valued at zero, its instance weights
`eq_table(r_low)` (`Mle.eqTableM` on `threads` workers). -/
def firstClaim (threads : ℕ) (rLow point weights : List E) : KeccakClaim :=
  ⟨0, (Mle.eqTableM threads rLow).toList, point, weights⟩

/-- `first_claim`'s instance weights are the statement's `eqTable`. -/
theorem firstClaim_mu (threads : ℕ) (rLow point weights : List E) :
    (firstClaim threads rLow point weights).mu = (eqTable rLow).toList := by
  rw [firstClaim, Mle.eqTableM_eq]

end

end ProverAsm.Model.KeccakGkr.Clmul
