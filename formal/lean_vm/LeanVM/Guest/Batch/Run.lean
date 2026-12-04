/-
  LeanVM.Guest.Batch.Run

  `batch` run on the duplex sponge: the transcript, the lambdas and the sumcheck as explicit
  functions of the sponge.
-/

module

public import LeanVM.Protocol.Compile.Prover
public import LeanVM.Guest.Batch.Cube
public import Statement.LeanVmGuest
public import LeanVM.Guest.Batch.Def
public import LeanXmss.Scheme
public import Statement.LeanSphincs
public import LeanDa.Scheme
public import LeanVM.Facts.Verifier

/-!
# The batching, run

`batchCore` is `batch`'s transcript, its checks aside (`batch_eq_some_iff`), a `StateT Sponge Id`
program. `batch_eq` unfolds it: the sponge after the label's seed absorbs the count and the
children's words, each padded to a whole rate (`cellsBeforeChallenge`), the lambdas are the powers
of one squeeze (`sqL`) after the proof of work on the hinted nonce (`powB`), and the sumcheck's
rounds absorb the round's two values and squeeze its challenge (`rsRun`); the deferred claim is the
challenges and the hinted value, if the final claim is the hinted value times the batched weight at
the challenges.
-/

/-!
## The bytecode's batching

`batch` combines the children's claims on the bytecode with the lambdas `lB`, one pair per child
(its proof's claim, its statement's), and runs a sumcheck of `bytecodePoly`: the bytecode's
multilinear extension times the weight `batchedBytecodeWeight`, the lambdas' combination of the claims'
equality weights. Its cube sum is the lambdas' combination of the bytecode's true values at the
claims' points (`bytecode_cubeSum`), and it is quadratic along each coordinate
(`bytecode_quadraticIn`).
-/

namespace LeanVM.Guest.Batch

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Node

@[expose] public section

/-- **The polynomial the bytecode's batching sums**: the bytecode's multilinear extension times
the batched weight. -/
def bytecodePoly (bytecode : List K) (cs : List ChildClaims) (lB : List (E × E)) (y : List E) : E :=
  multilinearEval (bytecode.map ofK) y * batchedBytecodeWeight cs lB y

/-- The lambdas' combination of the bytecode's true values at the claims' points. -/
def bytecodeTrue (bytecode : List K) (cs : List ChildClaims) (lB : List (E × E)) : E :=
  sumE (List.zipWith (fun c l ↦
    l.1 * multilinearEval (bytecode.map ofK) c.freshClaim.bytecodePoint +
      l.2 * multilinearEval (bytecode.map ofK) c.carriedClaim.bytecodePoint) cs lB)

/-- Against the equality weight of a point of `n` coordinates, the cube sum of the extension of
a table of `2^n` entries is its value at the point. -/
theorem sum_cube_mul_eqEval {n : ℕ} {t : List E} (ht : t.length = 2 ^ n) {p : List E}
    (hp : p.length = n) :
    ∑ y ∈ Finset.range (2 ^ n),
        multilinearEval t (EndToEnd.boolPoint n y) * eqEval p (EndToEnd.boolPoint n y) =
      multilinearEval t p := by
  rw [Whir.Complete.multilinearEval_eq_sum n t p ht hp]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  rw [EndToEnd.Complete.multilinearEval_boolPoint_getD n t y ht (Finset.mem_range.mp hy),
    Whir.Complete.eqEval_comm]

/-- The bytecode's batched weight is multilinear. -/
theorem multilinear_bytecodeWeight {n : ℕ} {cs : List ChildClaims} (hp : ∀ c ∈ cs,
      c.freshClaim.bytecodePoint.length = n ∧ c.carriedClaim.bytecodePoint.length = n)
    (lB : List (E × E)) : Multilinear n (batchedBytecodeWeight cs lB) := by
  unfold batchedBytecodeWeight
  simp only [← List.map_uncurry_zip_eq_zipWith]
  refine multilinear_sumE _ fun a ha ↦ ?_
  obtain ⟨c, l⟩ := a
  have hc := hp c (List.of_mem_zip ha).1
  exact (Multilinear.const_mul _ (multilinear_eqEval hc.1)).add
    (Multilinear.const_mul _ (multilinear_eqEval hc.2))

/-- **The cube sum is the true values' combination**, for a bytecode of `2^n` words and points
of `n` coordinates. -/
theorem bytecode_cubeSum {n : ℕ} {bytecode : List K} (hb : bytecode.length = 2 ^ n)
    {cs : List ChildClaims} (hp : ∀ c ∈ cs,
      c.freshClaim.bytecodePoint.length = n ∧ c.carriedClaim.bytecodePoint.length = n)
    (lB : List (E × E)) :
    cubeSum n (bytecodePoly bytecode cs lB) [] = bytecodeTrue bytecode cs lB := by
  have hL : (bytecode.map ofK).length = 2 ^ n := by rw [List.length_map, hb]
  simp only [cubeSum, List.length_nil, Nat.sub_zero, List.nil_append]
  induction cs generalizing lB with
  | nil => simp [bytecodePoly, batchedBytecodeWeight, bytecodeTrue, sumE]
  | cons c cs ih =>
    cases lB with
    | nil => simp [bytecodePoly, batchedBytecodeWeight, bytecodeTrue, sumE]
    | cons l lB =>
      have ih' := ih (fun c' hc' ↦ hp c' (List.mem_cons_of_mem _ hc')) lB
      have hc := hp c List.mem_cons_self
      simp only [bytecodePoly, batchedBytecodeWeight, bytecodeTrue, List.zipWith_cons_cons,
        Whir.Complete.sumE_eq, List.sum_cons] at ih' ⊢
      rw [← ih', ← sum_cube_mul_eqEval hL hc.1, ← sum_cube_mul_eqEval hL hc.2, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      ring

/-- The bytecode's batched polynomial is quadratic along each coordinate. -/
theorem bytecode_quadraticIn {n : ℕ} {bytecode : List K} (hb : bytecode.length = 2 ^ n)
    {cs : List ChildClaims} (hp : ∀ c ∈ cs,
      c.freshClaim.bytecodePoint.length = n ∧ c.carriedClaim.bytecodePoint.length = n)
    (lB : List (E × E)) :
    QuadraticIn n (bytecodePoly bytecode cs lB) :=
  quadraticIn_mul (multilinear_multilinearEval (by rw [List.length_map, hb]))
    (multilinear_bytecodeWeight hp lB)

end
end LeanVM.Guest.Batch

namespace LeanVM.Guest.Batch

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Node

@[expose] public section

/-! ## The sponge, in `Id` -/

/-- Absorb a scalar the prover sent (tag `1`). -/
abbrev obs (sp : Sponge) (x : E) : Sponge := absorbI keccakF1600 sp x dsObserve

/-- Absorb scalars, in order. -/
def obsAll (sp : Sponge) (xs : List E) : Sponge := xs.foldl obs sp

/-- Squeeze a challenge: the challenge and the sponge after it. -/
abbrev sq (sp : Sponge) : E × Sponge := squeezeI keccakF1600 sp

theorem obsAll_append (sp : Sponge) (xs ys : List E) :
    obsAll sp (xs ++ ys) = obsAll (obsAll sp xs) ys := List.foldl_append ..

theorem sq_fst {sp : Sponge} (hg : sp.ground = none) : (sq sp).1 = challengeOf (sq sp).2.state := by
  obtain ⟨st, pe, g⟩ := sp
  cases hg
  rfl

theorem obs_ground' (sp : Sponge) (x : E) : (obs sp x).ground = sp.ground := absorbI_ground _ _ _ _

/-! ## The transcript -/

/-- The sponge after the batching's absorptions. -/
def batchSponge (cs : List ChildClaims) : Sponge := obsAll ⟨batchSeed, [], none⟩ (cellsBeforeChallenge cs)

/-- One squeeze, its powers the lambdas of `n` children (`lambdaPowers`): the lambdas and the
sponge after the squeeze. -/
def sqL (n : ℕ) (sp : Sponge) : List (E × E) × Sponge := (lambdaPowers (sq sp).1 n, (sq sp).2)

theorem length_lambdaPowers (lam : E) (n : ℕ) : (lambdaPowers lam n).length = n := by
  simp [lambdaPowers]

theorem length_sqL (n : ℕ) (sp : Sponge) : (sqL n sp).1.length = n := length_lambdaPowers _ _

/-! ## The rounds -/

/-- One round: absorb its message, squeeze the challenge, fold the claim. -/
def rsStep (st : E × Sponge) (g : E × E) : E × Sponge :=
  let sp := (sq (obsAll st.2 [g.1, g.2])).2
  (sumcheckRoundPolynomial st.1 g (challengeOf sp.state), sp)

/-- The rounds from `claim` at `sp`: the challenges, the final claim, the sponge after them. -/
def rsRun : List (E × E) → E → Sponge → (List E × E) × Sponge
  | [], claim, sp => (([], claim), sp)
  | g :: rest, claim, sp =>
    let st := rsStep (claim, sp) g
    let res := rsRun rest st.1 st.2
    ((challengeOf st.2.state :: res.1.1, res.1.2), res.2)

/-- The claim and the sponge before round `j`. -/
def rsSt (rounds : List (E × E)) (claim : E) (sp : Sponge) : ℕ → E × Sponge
  | 0 => (claim, sp)
  | j + 1 => rsStep (rsSt rounds claim sp j) (rounds.getD j (0, 0))

theorem rsSt_cons (g : E × E) (rest : List (E × E)) (claim : E) (sp : Sponge) :
    ∀ j, rsSt (g :: rest) claim sp (j + 1) =
      rsSt rest (rsStep (claim, sp) g).1 (rsStep (claim, sp) g).2 j
  | 0 => rfl
  | j + 1 => by
    rw [rsSt, rsSt_cons g rest claim sp j, List.getD_cons_succ]
    rfl

theorem rsRun_eq (rounds : List (E × E)) (claim : E) (sp : Sponge) :
    rsRun rounds claim sp =
      (((List.range rounds.length).map fun j ↦ challengeOf (rsSt rounds claim sp (j + 1)).2.state,
        (rsSt rounds claim sp rounds.length).1), (rsSt rounds claim sp rounds.length).2) := by
  induction rounds generalizing claim sp with
  | nil => rfl
  | cons g rest ih =>
    rw [rsRun, ih, List.length_cons, List.range_succ_eq_map, rsSt_cons]
    simp only [List.map_cons, List.map_map, Function.comp_def, rsSt_cons]
    rfl

theorem length_rsRun (rounds : List (E × E)) (claim : E) (sp : Sponge) :
    (rsRun rounds claim sp).1.1.length = rounds.length := by
  rw [rsRun_eq]; simp

/-! ## `batch`, unfolded -/

theorem sample_run (sp : Sponge) : (sample (m := Id) keccakF1600).run sp = sq sp := rfl

theorem grind_run (bits : ℕ) (n : E) (sp : Sponge) :
    (grind (m := Id) keccakF1600 bits n).run sp = (powOk bits (powStep keccakF1600 sp n).1, (powStep keccakF1600 sp n).2) := rfl

theorem batchRounds_run (rounds : List (E × E)) (claim : E) {sp : Sponge} (hg : sp.ground = none) :
    (batchRounds (m := Id) keccakF1600 claim rounds).run sp = rsRun rounds claim sp := by
  induction rounds generalizing claim sp with
  | nil => rfl
  | cons g rest ih =>
    obtain ⟨g1, gInf⟩ := g
    show (fun q ↦ (((sq (obs (obs sp g1) gInf)).1 :: q.1.1, q.1.2), q.2))
      (StateT.run (batchRounds (m := Id) keccakF1600 (sumcheckRoundPolynomial claim (g1, gInf) (sq (obs (obs sp g1) gInf)).1) rest)
        (sq (obs (obs sp g1) gInf)).2) = _
    rw [ih _ (squeezeI_ground _ _),
      sq_fst (((obs_ground' _ _).trans (obs_ground' _ _)).trans hg)]
    rfl

theorem id_bind {α β : Type} (x : Id α) (f : α → Id β) : x >>= f = f x := rfl

theorem id_map {α β : Type} (x : Id α) (f : α → β) : f <$> x = f x := rfl

theorem ite_run {α : Type} (c : Prop) [Decidable c] (p q : StateT Sponge Id α) (sp : Sponge) :
    StateT.run (if c then p else q) sp = if c then p.run sp else q.run sp := by
  split <;> rfl

theorem forIn_observe_run (xs : List E) (sp : Sponge) :
    (forIn xs PUnit.unit (fun x _ ↦ do
        observe (m := Id) keccakF1600 x
        pure (ForInStep.yield PUnit.unit)) : StateT Sponge Id PUnit).run sp = ((), obsAll sp xs) := by
  induction xs generalizing sp with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.forIn_cons]
    exact ih (obs sp x)

theorem forIn_children_run (cs : List ChildClaims) (sp : Sponge) :
    (forIn cs PUnit.unit (fun c _ ↦ do
        forIn (padToRate c.toWords) PUnit.unit fun x _ ↦ do
          observe (m := Id) keccakF1600 x
          pure (ForInStep.yield PUnit.unit)
        pure (ForInStep.yield PUnit.unit)) : StateT Sponge Id PUnit).run sp =
      ((), obsAll sp (cs.flatMap childCells)) := by
  induction cs generalizing sp with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.forIn_cons, StateT.run_bind, forIn_observe_run, List.flatMap_cons,
      obsAll_append]
    exact ih _

/-- The proof of work on the hinted nonce at the batching's sponge: its third lane and the sponge
after it, whose ground challenge is `λ`. -/
def powB (cs : List ChildClaims) (h : BatchingHints) : UInt64 × Sponge :=
  powStep keccakF1600 (batchSponge cs) h.lambdaGrindNonce

/-- **`batch` on the sponge.** -/
theorem batch_eq (cs : List ChildClaims) (h : BatchingHints) :
    batchCore cs h =
      if powOk batchLambdaGrindBits (powB cs h).1 then
        let L := sqL cs.length (powB cs h).2
        let R := rsRun h.sumcheckMessages (batchedClaim cs L.1) L.2
        if R.1.2 = h.finalBytecodeValue * batchedBytecodeWeight cs L.1 R.1.1 then
          some ⟨R.1.1, h.finalBytecodeValue⟩
        else none
      else none := by
  have hs : obsAll (obsAll ⟨batchSeed, [], none⟩ (childCountCells cs.length)) (cs.flatMap childCells) =
      batchSponge cs := (obsAll_append _ _ _).symm
  show (batchWith.go (m := Id) keccakF1600 cs h).run' ⟨batchSeed, [], none⟩ = _
  rw [batchWith.go, StateT.run'_eq, StateT.run_bind, forIn_observe_run, id_bind, StateT.run_bind,
    forIn_children_run, id_bind, StateT.run_bind, grind_run, id_bind]
  rw [show padToRate [gpow cs.length] = childCountCells cs.length from rfl, hs,
    show powStep keccakF1600 (batchSponge cs) h.lambdaGrindNonce = powB cs h from rfl, ite_run]
  by_cases hp : powOk batchLambdaGrindBits (powB cs h).1 = true
  · simp only [hp, ↓reduceIte, StateT.run_bind, sample_run, batchRounds_run _ _ (squeezeI_ground _ _),
      id_bind, id_map, ite_run, StateT.run_pure, apply_ite Prod.fst]
    rfl
  · simp only [hp, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, id_map]
    rfl

end
end LeanVM.Guest.Batch
