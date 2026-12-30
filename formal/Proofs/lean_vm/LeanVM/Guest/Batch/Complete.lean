/-
  LeanVM.Guest.Batch.Complete

  The batching's completeness: the honest prover's hints (`Guest.Batch.prove`,
  `Spec/Aggregate/Prover.lean`) on children whose claims hold pass `batch`, and the claim it defers holds.
-/

module

public import LeanVM.Guest.Batch.Run
public import Spec.Aggregate.Prover
import LeanVM.Protocol.Verifier.EqKernel
import LeanVM.Protocol.Whir.Complete.Tables
import LeanVM.Protocol.EndToEnd.Complete.BusFramework

/-!
# The batching is complete

`batch` (`Spec/Guest/Batching.lean`) checks only its guard and the final claim: each round's `g(0)`
is implied by the claim before it (`sumcheckRoundPolynomial`). The honest prover (`proveWith`,
`Spec/Aggregate/Prover.lean`) absorbs what `batch` absorbs, so both draw the same challenges, and its round
message on the tables `u` and `w` makes the implied round polynomial the true one: at any `r` it is
`Σ` of the tables folded at `r` (`sumcheckRoundPolynomial_roundMessage`). So the claim before each
round is the folded tables' `dot` (`rsRun_proveRounds`), and the final claim is the bytecode's value
at the challenges times the weight's, the batched weight there (`multilinearEval_honestWeight`). At
the start the claim is the batched claim (`dot_honestWeight`), where the children's claims hold.
-/

namespace LeanVM.Guest.Batch

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Node
open LeanVM.Protocol.Whir.Complete LeanVM.Protocol.EndToEnd.Complete

public section

/-! ## The round -/

/-- `sumcheckRoundPolynomial_roundMessage` with the accumulator of `roundMessage.go` generalized. -/
private theorem sumcheckRoundPolynomial_go (r : E) : ∀ (u w : List E) (c g1 gInf : E),
    u.length = w.length → Even u.length →
    sumcheckRoundPolynomial (c + dot u w) (roundMessage.go u w (g1, gInf)) r =
      sumcheckRoundPolynomial c (g1, gInf) r + dot (foldPairs r u) (foldPairs r w)
  | [], [], c, g1, gInf, _, _ => by simp [roundMessage.go, foldPairs]
  | [_], _, _, _, _, _, he => by simp at he
  | u0 :: u1 :: us, w0 :: w1 :: ws, c, g1, gInf, hl, he => by
    have ih := sumcheckRoundPolynomial_go r us ws (c + u0 * w0 + u1 * w1) (g1 + u1 * w1)
      (gInf + (u0 + u1) * (w0 + w1)) (by simpa using hl) (by simpa [Nat.even_add_one] using he)
    have hc : c + dot (u0 :: u1 :: us) (w0 :: w1 :: ws) = c + u0 * w0 + u1 * w1 + dot us ws := by
      simp only [dot_cons]; ring
    rw [hc, roundMessage.go, ih]
    simp only [sumcheckRoundPolynomial, dot_cons, foldPairs]
    linear_combination (u1 * w1 * (2 * r + 1)) * two_eq_zero_E
  | [], _ :: _, _, _, _, hl, _ => by simp at hl
  | _ :: _ :: _, [], _, _, _, hl, _ => by simp at hl
  | _ :: _ :: _, [_], _, _, _, hl, _ => by simp at hl

/-- **The honest round message makes the implied round polynomial the true one**: from the claim
`dot u w`, the round polynomial of `roundMessage u w` at `r` is the `dot` of the tables folded at
`r`. -/
private theorem sumcheckRoundPolynomial_roundMessage (r : E) (u w : List E) (hl : u.length = w.length)
    (he : Even u.length) :
    sumcheckRoundPolynomial (dot u w) (roundMessage u w) r = dot (foldPairs r u) (foldPairs r w) := by
  have h := sumcheckRoundPolynomial_go r u w 0 0 0 hl he
  rw [zero_add] at h
  rw [roundMessage, h]
  simp [sumcheckRoundPolynomial]

/-! ## The rounds -/

/-- **The prover's rounds, replayed by the verifier**: on tables of `2^n` entries from a sponge
without a waiting challenge, the verifier's rounds (`rsRun`) on the prover's messages from the
claim `dot u w` draw the prover's challenges and end at the prover's value times `w`'s extension at
them; the value is `u`'s extension there, and there are `n` messages. -/
private theorem rsRun_proveRounds : ∀ (n : ℕ) (u w : List E) (sp : Sponge), sp.ground = none →
    u.length = 2 ^ n → w.length = 2 ^ n →
    let P := ((proveRounds (m := Id) keccakF1600 n u w).run sp).1
    (rsRun P.1 (dot u w) sp).1 = (P.2.1, P.2.2 * multilinearEval w P.2.1) ∧
      P.2.2 = multilinearEval u P.2.1 ∧ P.1.length = n := by
  intro n
  induction n with
  | zero =>
    intro u w sp _ hu hw
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp (by simpa using hu)
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp (by simpa using hw)
    have hd : dot [a] [b] = a * b := by simp [dot]
    rw [hd]
    exact ⟨rfl, rfl, rfl⟩
  | succ n ih =>
    intro u w sp hg hu hw
    have hl : u.length = w.length := hu.trans hw.symm
    have he : Even u.length := by rw [hu, pow_succ]; exact ⟨2 ^ n, by ring⟩
    have hso : (obs (obs sp (roundMessage u w).1) (roundMessage u w).2).ground = none :=
      ((obs_ground' _ _).trans (obs_ground' _ _)).trans hg
    have hrun : (proveRounds (m := Id) keccakF1600 (n + 1) u w).run sp =
        (fun q ↦ ((roundMessage u w :: q.1.1,
            (sq (obs (obs sp (roundMessage u w).1) (roundMessage u w).2)).1 :: q.1.2.1, q.1.2.2),
          q.2))
          ((proveRounds (m := Id) keccakF1600 n
            (foldPairs (sq (obs (obs sp (roundMessage u w).1) (roundMessage u w).2)).1 u)
            (foldPairs (sq (obs (obs sp (roundMessage u w).1) (roundMessage u w).2)).1 w)).run
            (sq (obs (obs sp (roundMessage u w).1) (roundMessage u w).2)).2) := rfl
    have hr := sq_fst hso
    have hg1 : (sq (obs (obs sp (roundMessage u w).1) (roundMessage u w).2)).2.ground = none :=
      squeezeI_ground _ _
    have hfold := sumcheckRoundPolynomial_roundMessage
      (sq (obs (obs sp (roundMessage u w).1) (roundMessage u w).2)).1 u w hl he
    simp only [hrun, rsRun, rsStep, obsAll, List.foldl_cons, List.foldl_nil]
    generalize sq (obs (obs sp (roundMessage u w).1) (roundMessage u w).2) = q at hr hg1 hfold ⊢
    obtain ⟨r, sp1⟩ := q
    have hu1 : (foldPairs r u).length = 2 ^ n := by
      rw [length_foldPairs, hu, pow_succ]; omega
    have hw1 : (foldPairs r w).length = 2 ^ n := by
      rw [length_foldPairs, hw, pow_succ]; omega
    obtain ⟨h1, h2, h3⟩ := ih (foldPairs r u) (foldPairs r w) sp1 hg1 hu1 hw1
    simp only at hr hg1 hfold
    rw [← hr, hfold]
    refine ⟨?_, h2, by simp [h3]⟩
    obtain ⟨h1a, h1b⟩ := Prod.ext_iff.mp h1
    dsimp only
    rw [h1a, h1b]
    rfl

/-! ## The weight -/

/-- The weight the honest prover sums the bytecode against (`proveWith`'s `weight`): the lambdas'
combination of the claims' equality kernels. -/
private def honestWeight (vars : ℕ) (cs : List ChildClaims) (lambdas : List (E × E)) : List E :=
  (List.zipWith (fun c l ↦ List.zipWith (· + ·) ((eqKernel c.freshClaim.bytecodePoint).map (l.1 * ·))
      ((eqKernel c.carriedClaim.bytecodePoint).map (l.2 * ·))) cs lambdas).foldl
    (List.zipWith (· + ·)) (List.replicate (2 ^ vars) 0)

private theorem length_term {vars : ℕ} {c : ChildClaims}
    (hc : c.freshClaim.bytecodePoint.length = vars ∧ c.carriedClaim.bytecodePoint.length = vars)
    (l : E × E) :
    (List.zipWith (· + ·) ((eqKernel c.freshClaim.bytecodePoint).map (l.1 * ·))
      ((eqKernel c.carriedClaim.bytecodePoint).map (l.2 * ·))).length = 2 ^ vars := by
  simp [eqKernel_length, hc.1, hc.2]

private theorem length_foldl_honestWeight {vars : ℕ} : ∀ (cs : List ChildClaims) (lambdas : List (E × E))
    (acc : List E), acc.length = 2 ^ vars →
    (∀ c ∈ cs, c.freshClaim.bytecodePoint.length = vars ∧ c.carriedClaim.bytecodePoint.length = vars) →
    ((List.zipWith (fun c l ↦ List.zipWith (· + ·) ((eqKernel c.freshClaim.bytecodePoint).map (l.1 * ·))
      ((eqKernel c.carriedClaim.bytecodePoint).map (l.2 * ·))) cs lambdas).foldl
        (List.zipWith (· + ·)) acc).length = 2 ^ vars
  | [], _, acc, ha, _ => by simpa using ha
  | _ :: _, [], acc, ha, _ => by simpa using ha
  | c :: cs, l :: lambdas, acc, ha, hp => by
    rw [List.zipWith_cons_cons, List.foldl_cons]
    refine length_foldl_honestWeight cs lambdas _ ?_ fun c' hc' ↦ hp c' (List.mem_cons_of_mem _ hc')
    rw [List.length_zipWith, length_term (hp c List.mem_cons_self), ha, Nat.min_self]

private theorem length_honestWeight {vars : ℕ} {cs : List ChildClaims} (hp : ∀ c ∈ cs,
      c.freshClaim.bytecodePoint.length = vars ∧ c.carriedClaim.bytecodePoint.length = vars)
    (lambdas : List (E × E)) : (honestWeight vars cs lambdas).length = 2 ^ vars :=
  length_foldl_honestWeight cs lambdas _ (by simp) hp

/-- A linear functional of the weight is the lambdas' combination of its values on the kernels:
the weight is a `foldl` of sums of tables of `2^vars` entries. -/
private theorem apply_honestWeight {vars : ℕ} (Φ ev : List E → E)
    (hadd : ∀ a b : List E, a.length = 2 ^ vars → b.length = 2 ^ vars →
      Φ (List.zipWith (· + ·) a b) = Φ a + Φ b)
    (hmul : ∀ (s : E) (a : List E), Φ (a.map (s * ·)) = s * Φ a)
    (hzero : Φ (List.replicate (2 ^ vars) 0) = 0)
    (hk : ∀ p : List E, p.length = vars → Φ (eqKernel p) = ev p)
    {cs : List ChildClaims} (hp : ∀ c ∈ cs,
      c.freshClaim.bytecodePoint.length = vars ∧ c.carriedClaim.bytecodePoint.length = vars)
    (lambdas : List (E × E)) :
    Φ (honestWeight vars cs lambdas) = sumE (List.zipWith (fun c l ↦
      l.1 * ev c.freshClaim.bytecodePoint + l.2 * ev c.carriedClaim.bytecodePoint) cs lambdas) := by
  have key : ∀ (cs : List ChildClaims) (lambdas : List (E × E)) (acc : List E),
      acc.length = 2 ^ vars →
      (∀ c ∈ cs, c.freshClaim.bytecodePoint.length = vars ∧
        c.carriedClaim.bytecodePoint.length = vars) →
      Φ ((List.zipWith (fun c l ↦ List.zipWith (· + ·)
          ((eqKernel c.freshClaim.bytecodePoint).map (l.1 * ·))
          ((eqKernel c.carriedClaim.bytecodePoint).map (l.2 * ·))) cs lambdas).foldl
            (List.zipWith (· + ·)) acc) =
        Φ acc + (List.zipWith (fun c l ↦ l.1 * ev c.freshClaim.bytecodePoint +
          l.2 * ev c.carriedClaim.bytecodePoint) cs lambdas).sum := by
    intro cs
    induction cs with
    | nil => simp
    | cons c cs ih =>
      intro lambdas acc ha hp
      cases lambdas with
      | nil => simp
      | cons l lambdas =>
        have hc := hp c List.mem_cons_self
        have hk1 := hk _ hc.1
        have hk2 := hk _ hc.2
        have hlen1 : ((eqKernel c.freshClaim.bytecodePoint).map (l.1 * ·)).length = 2 ^ vars := by
          simp [eqKernel_length, hc.1]
        have hlen2 : ((eqKernel c.carriedClaim.bytecodePoint).map (l.2 * ·)).length = 2 ^ vars := by
          simp [eqKernel_length, hc.2]
        have hterm := length_term hc l
        rw [List.zipWith_cons_cons, List.foldl_cons,
          ih lambdas _ (by rw [List.length_zipWith, ha, hterm, Nat.min_self])
            fun c' hc' ↦ hp c' (List.mem_cons_of_mem _ hc'),
          hadd _ _ ha hterm, hadd _ _ hlen1 hlen2, hmul, hmul, hk1, hk2, List.zipWith_cons_cons,
          List.sum_cons]
        ring
  rw [sumE_eq, honestWeight, key cs lambdas _ (by simp) hp, hzero, zero_add]

/-- `zipWith (· + ·)` adds the `dot`s. -/
private theorem dot_zipWith_add : ∀ (B a b : List E), a.length = b.length →
    dot B (List.zipWith (· + ·) a b) = dot B a + dot B b
  | [], _, _, _ => by simp [dot]
  | _ :: _, [], [], _ => by simp
  | _ :: _, [], _ :: _, h => by simp at h
  | _ :: _, _ :: _, [], h => by simp at h
  | x :: B, a :: a', b :: b', h => by
    rw [List.zipWith_cons_cons, dot_cons, dot_cons, dot_cons,
      dot_zipWith_add B a' b' (by simpa using h)]
    ring

private theorem dot_map_mul (s : E) : ∀ (B a : List E), dot B (a.map (s * ·)) = s * dot B a
  | [], _ => by simp [dot]
  | _ :: _, [] => by simp
  | x :: B, a :: a' => by
    rw [List.map_cons, dot_cons, dot_cons, dot_map_mul s B a']
    ring

private theorem dot_replicate_zero : ∀ (B : List E) (k : ℕ), dot B (List.replicate k 0) = 0
  | [], _ => by simp [dot]
  | _ :: _, 0 => by simp
  | x :: B, k + 1 => by
    rw [List.replicate_succ, dot_cons, dot_replicate_zero B k]
    ring

/-- The bytecode against a point's kernel is its extension at the point. -/
private theorem dot_eqKernel {B : List E} {p : List E} (hB : B.length = 2 ^ p.length) :
    dot B (eqKernel p) = multilinearEval B p := by
  rw [dot_eq_sum B _ (by rw [eqKernel_length, hB]), multilinearEval_eq_sum p.length B p hB rfl, hB]
  exact Finset.sum_congr rfl fun i hi ↦ by
    rw [getD_eqKernel p i (Finset.mem_range.mp hi)]

/-- The extension of a point's kernel is the equality kernel's value. -/
private theorem multilinearEval_eqKernel {p r : List E} (hr : r.length = p.length) :
    multilinearEval (eqKernel p) r = eqEval p r := by
  have hk : eqKernel p = tableOf p.length (eqEval p) := by
    refine List.ext_getElem (by simp [eqKernel_length]) fun i h1 h2 ↦ ?_
    have hi : i < 2 ^ p.length := by simpa [eqKernel_length] using h1
    rw [← List.getD_eq_getElem _ 0 h1, ← List.getD_eq_getElem _ 0 h2, getD_eqKernel p i hi,
      getD_tableOf _ _ _ hi, eqEval_comm]
  rw [hk, multilinearEval_tableOf (isMultilinearFn_eqEval p) r hr]

/-- Against the bytecode, the weight gives the lambdas' combination of the bytecode's true values
at the claims' points. -/
private theorem dot_honestWeight {vars : ℕ} {bytecode : List K} (hb : bytecode.length = 2 ^ vars)
    {cs : List ChildClaims} (hp : ∀ c ∈ cs,
      c.freshClaim.bytecodePoint.length = vars ∧ c.carriedClaim.bytecodePoint.length = vars)
    (lambdas : List (E × E)) :
    dot (bytecode.map ofK) (honestWeight vars cs lambdas) = bytecodeTrue bytecode cs lambdas := by
  have hB : (bytecode.map ofK).length = 2 ^ vars := by rw [List.length_map, hb]
  exact apply_honestWeight (dot (bytecode.map ofK)) (multilinearEval (bytecode.map ofK))
    (fun a b ha hb' ↦ dot_zipWith_add _ _ _ (ha.trans hb'.symm)) (fun s a ↦ dot_map_mul s _ a)
    (dot_replicate_zero _ _) (fun p hpl ↦ dot_eqKernel (by rw [hB, hpl])) hp lambdas

/-- The weight's extension is the batched weight. -/
private theorem multilinearEval_honestWeight {vars : ℕ} {cs : List ChildClaims} (hp : ∀ c ∈ cs,
      c.freshClaim.bytecodePoint.length = vars ∧ c.carriedClaim.bytecodePoint.length = vars)
    (lambdas : List (E × E)) {r : List E} (hr : r.length = vars) :
    multilinearEval (honestWeight vars cs lambdas) r = batchedBytecodeWeight cs lambdas r := by
  have hadd : ∀ a b : List E, a.length = 2 ^ vars → b.length = 2 ^ vars →
      multilinearEval (List.zipWith (· + ·) a b) r = multilinearEval a r + multilinearEval b r := by
    intro a b ha hb
    have h := multilinearEval_axpy 1 r a b (ha.trans hb.symm)
    simpa [axpy] using h
  exact apply_honestWeight (multilinearEval · r) (eqEval · r) hadd
    (fun s a ↦ multilinearEval_map_mul s r a)
    (by
      have h := multilinearEval_map_mul 0 r (List.replicate (2 ^ vars) 0)
      simpa using h)
    (fun p hpl ↦ multilinearEval_eqKernel (hr.trans hpl.symm)) hp lambdas

/-! ## The prover on the sponge -/

/-- **`prove` on the sponge**: the lambdas of `batch`'s squeeze (`sqL`, after `batchSponge`), then
the rounds on the bytecode and the honest weight. -/
private theorem prove_eq (vars : ℕ) (bytecode : List E) (cs : List ChildClaims) :
    prove vars bytecode cs =
      let L := sqL cs.length (batchSponge cs)
      let P := ((proveRounds (m := Id) keccakF1600 vars bytecode (honestWeight vars cs L.1)).run L.2).1
      (⟨P.1, P.2.2⟩, ⟨P.2.1, P.2.2⟩) := by
  have hs : obsAll (obsAll ⟨batchSeed, [], none⟩ (childCountCells cs.length)) (cs.flatMap childCells) =
      batchSponge cs := (obsAll_append _ _ _).symm
  show (proveWith.go (m := Id) keccakF1600 vars bytecode cs).run' ⟨batchSeed, [], none⟩ = _
  rw [proveWith.go, StateT.run'_eq, StateT.run_bind, forIn_observe_run, id_bind, StateT.run_bind,
    forIn_children_run, id_bind]
  rw [show padToRate [gpow cs.length] = childCountCells cs.length from rfl, hs]
  simp only [StateT.run_bind, sample_run, id_bind, id_map, StateT.run_pure]
  rfl

/-! ## The batching's completeness -/

/-- **The batching is complete**: on at most `maxRecursions` children whose claims hold of a
bytecode of `2^n` words, `batch` accepts the honest prover's hints and defers its claim, which
holds. -/
theorem batch_prove {n : ℕ} {bytecode : List K} (hb : bytecode.length = 2 ^ n)
    {cs : List ChildClaims} (hlen : cs.length ≤ maxRecursions)
    (hold : ChildBytecodeClaimsHold bytecode cs) :
    batch n cs (prove n (bytecode.map ofK) cs).1 = some (prove n (bytecode.map ofK) cs).2 ∧
      (prove n (bytecode.map ofK) cs).2.Holds bytecode := by
  have hB : (bytecode.map ofK).length = 2 ^ n := by rw [List.length_map, hb]
  have hp : ∀ c ∈ cs,
      c.freshClaim.bytecodePoint.length = n ∧ c.carriedClaim.bytecodePoint.length = n :=
    fun c hc ↦ ⟨Nat.pow_right_injective le_rfl ((hold c hc).1.1.trans hb),
      Nat.pow_right_injective le_rfl ((hold c hc).2.1.trans hb)⟩
  -- Where the claims hold, the bytecode's true values are the claimed ones.
  have hclaim (lambdas : List (E × E)) : bytecodeTrue bytecode cs lambdas = batchedClaim cs lambdas := by
    unfold bytecodeTrue batchedClaim
    simp only [← List.map_uncurry_zip_eq_zipWith]
    refine congrArg sumE (List.map_congr_left fun ⟨c, l⟩ h ↦ ?_)
    have hc := hold c (List.of_mem_zip h).1
    simp only [Function.uncurry_apply_pair, hc.1.2, hc.2.2]
  set L := sqL cs.length (batchSponge cs)
  set P := ((proveRounds (m := Id) keccakF1600 n (bytecode.map ofK)
    (honestWeight n cs L.1)).run L.2).1
  obtain ⟨hR, hv, hn⟩ := rsRun_proveRounds n (bytecode.map ofK) (honestWeight n cs L.1) L.2
    (squeezeI_ground _ _) hB (length_honestWeight hp L.1)
  have hrs : P.2.1.length = n := by
    rw [← congrArg Prod.fst hR, length_rsRun, hn]
  have hprove : prove n (bytecode.map ofK) cs = (⟨P.1, P.2.2⟩, ⟨P.2.1, P.2.2⟩) := prove_eq n _ cs
  rw [hprove, batch_eq_some_iff]
  refine ⟨⟨⟨hlen, hn, hp⟩, ?_⟩, by rw [hrs, hb], hv.symm⟩
  rw [batch_eq]
  dsimp only
  rw [← hclaim, ← dot_honestWeight hb hp, hR, multilinearEval_honestWeight hp L.1 hrs]
  exact ite_eq_left rfl

end
end LeanVM.Guest.Batch
