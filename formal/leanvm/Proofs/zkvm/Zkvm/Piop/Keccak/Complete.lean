module

public import Zkvm.Piop.Keccak.Layer
public import Zkvm.Piop.Keccak.Gkr
public import Isa.Semantics.Lemmas
public import Theory.Pcs.Scheme
public import Zkvm.EndToEnd.Claims
public import Zkvm.FiatShamir.RunWithHash

/-!
# The honest Keccak prover

In order:

* an honest layer, which follows `verifyKeccakLayer` and returns a true claim (`follows_layer`);
* the honest prover of the whole reduction (`hKeccak`, `follows_keccak`).
-/

namespace LeanVM.Protocol.KeccakGkr

open Iop.Prover (Script)

open LeanVM.Parameters LeanVM.Protocol.Compile Iop LeanVM.Protocol.Verifier Common.Grinding
  Common.Parameters Common
open Snark.SumcheckComplete Finset
open Iop.Prover (Commits Follows)

@[expose] public section

/-!
## An honest layer

On a claim that holds of the states after the round, the honest prover sends (`hLayer`)

* the coefficients of the product polynomial `G` (`gList (Gpoly …)`);
* per pack and segment round, the round polynomial `x ↦ FP(acc ++ [x])` without its
  constant coefficient (`hPack`, equality mode);
* the position rounds' polynomials (`hSumcheck` on the family `FX`);
* `T_0, T_1, T_2` at the position point.

`follows_layer`: this script follows `verifyKeccakLayer` (both checks pass, by the identities
the soundness proof reads backwards: `claimSum_round` and the final check), and the claim it
returns holds of the states before the round (`batch_eq`).
-/

/-! ### The pack and segment rounds -/

/-- The honest normalized equality-mode rounds of `keccakPackRounds` for the family `F`: each round sends `F(acc ++ [x])` without its constant coefficient, grinds, and returns the challenges. -/
noncomputable def hPack (F : List E → E) : List E → List E → Script (List E)
  | [], _ => Script.ret []
  | rk :: rs, acc =>
    ((Script.sendList (wire (some rk) (coeffsOf 2 fun x ↦ F (acc ++ [x])))).bind fun _ ↦
      Script.grindBits (roundBits 3 (some rk))).bind fun _ ↦
      Script.sampleE.bind fun c ↦
        (hPack F rs (acc ++ [c])).bind fun r ↦ Script.ret (c :: r)

/-- **The honest pack rounds follow the program's.** -/
theorem follows_pack (F : List E → E) (r : List E) (hF : EqFamily (fun (_ : Unit) acc ↦ F acc) r 2)
    (cs : Commits) : ∀ (rs acc : List E) (value : E), rs = r.drop acc.length →
      value = F acc →
      Follows (fun cs' a b ↦ cs' = cs ∧ b.2 = a ∧ b.2.length = rs.length ∧
          b.1 = F (acc ++ b.2))
        (hPack F rs acc) (keccakPackRounds rs value) cs
  | [], acc, value, _, hv => by
    simp [hPack, keccakPackRounds, Follows, hv]
  | rk :: rs, acc, value, hrs, hv => by
    have hlt : acc.length < r.length := by
      by_contra h
      rw [List.drop_eq_nil_of_le (by omega)] at hrs
      exact List.cons_ne_nil _ _ hrs
    have hrk : r[acc.length] = rk := by
      have := congrArg List.head? hrs
      rw [List.head?_drop, List.getElem?_eq_getElem hlt] at this
      simpa using this.symm
    obtain ⟨hdeg, hsplit⟩ := hF () acc hlt
    simp only at hdeg hsplit
    have hround := follows_sumcheckRoundPoly 3 value (some rk)
      (coeffsOf 2 fun x ↦ F (acc ++ [x])) (by rw [length_coeffsOf]) (by norm_num) (by
        rw [RoundSplit, polyEval_coeffsOf hdeg, polyEval_coeffsOf hdeg, hv, hsplit, hrk]) cs
    simp only [hPack, keccakPackRounds, VerifierProgram.bind_eq]
    refine Follows.bind (fun cs₁ _ msg h₁ ↦ ?_) _ _ _ hround
    obtain ⟨rfl, rfl⟩ := h₁
    refine Follows.bind (fun cs₂ c c' h₂ ↦ ?_) _ _ _ (Follows.sampleE_sampleE cs₁)
    obtain ⟨rfl, rfl⟩ := h₂
    have hrs' : rs = r.drop (acc ++ [c]).length := by
      rw [List.length_append, List.length_singleton, ← List.drop_drop, ← hrs]
      rfl
    have ih := follows_pack F r hF cs₂ rs (acc ++ [c])
      (polyEval (coeffsOf 2 fun x ↦ F (acc ++ [x])) c)
      hrs' (polyEval_coeffsOf hdeg c)
    refine Follows.bind (fun cs₃ a b h₃ ↦ ?_) _ _ _ ih
    obtain ⟨rfl, h1, h2, h3⟩ := h₃
    obtain ⟨v, pt⟩ := b
    dsimp only at h1 h2 h3
    show _ = _ ∧ c :: pt = c :: a ∧ (c :: pt).length = (rk :: rs).length ∧
      v = F (acc ++ c :: pt)
    refine ⟨rfl, by rw [← h1], by simp [h2], ?_⟩
    rw [h3]
    simp

/-! ### A layer -/

/-- **The honest layer.** -/
noncomputable def hLayer (T : States) (P : ℕ) (claim : KeccakClaim) : Script KeccakClaim :=
  Script.sendList (gList (Gpoly T P claim.point claim.weights)) >>= fun _ ↦
  Script.ret () >>= fun _ ↦
  Script.grindSample (grindingBits (productBits - 1)) >>= fun s ↦
  hPack (FP T P s claim.weights claim.point) claim.point [] >>= fun pk ↦
  hSumcheck 4 (FX T P s claim.weights pk) (List.replicate keccakLocalBits none) [] >>=
    fun ps ↦
  Script.sendList [Tk T P s pk 0 ps.1, Tk T P s pk 1 ps.1, Tk T P s pk 2 ps.1] >>= fun _ ↦
  Script.ret () >>= fun _ ↦
  Script.grindBits (grindingBits 2) >>= fun _ ↦
  Script.sampleE >>= fun b ↦
  Script.ret ⟨Tk T P s pk 0 ps.1 + b * (Tk T P s pk 1 ps.1 + b * Tk T P s pk 2 ps.1),
    keccakInstanceWeights s, pk, keccakLinearTranspose (batchW ps.1 b)⟩

/-- **The honest layer follows `verifyKeccakLayer`**: both checks pass for every challenge, and
the claim returned holds of the states before the round. -/
theorem follows_layer (T : States) (step P : ℕ) (claim : KeccakClaim) (hshape : ClaimShape P claim)
    (htrue : ClaimTrue (afterRound T step) P claim) (cs : Commits) :
    Follows (fun cs' a c ↦ cs' = cs ∧ a = c ∧ ClaimShape P c ∧ ClaimTrue T P c)
      (hLayer T P claim) (verifyKeccakLayer (P + 4) step claim) cs := by
  let G := Gpoly T P claim.point claim.weights
  rw [verifyKeccakLayer_eq, layerProg, show productBits = (gList G).length from
    (gList_length G).symm]
  unfold hLayer
  refine Follows.bind_of (Follows.sendList_readN cs (gList G)) fun cs₁ _ product h₁ ↦ ?_
  obtain ⟨rfl, rfl⟩ := h₁
  -- the product check passes
  have hcheck : projectedOf claim (gList G) + iotaOf P step claim * sumE claim.mu = claim.value := by
    rw [htrue, claimSum_round T step P _ _ _ hshape.2.1, projectedOf,
      projected_eq claim.mu _ hshape.1 _ (fun c hc ↦ gList_getD G hc), iotaOf,
      iota_eq step P _ _ hshape.2.1, sumE_mu hshape.1]
  refine Follows.bind_of (Follows.ret_require (R := fun cs' _ _ ↦ cs' = cs₁) hcheck rfl)
    fun cs₂ _ _ h₂ ↦ ?_
  subst h₂
  rw [gList_length G]
  refine Follows.grindSample_grindP _ cs₂ fun s ↦ ?_
  -- the pack rounds
  have hpack := follows_pack (FP T P s claim.weights claim.point) claim.point
    (fun _ acc hacc ↦ FP_eqFamily P s claim.weights (fun _ : Unit ↦ T) claim.point hshape.2.1 ()
      acc hacc) cs₂ claim.point [] (polyEval (gList G) s) rfl
    (by rw [FP_nil, polyEval_gList (natDegree_Gpoly _ _ _ _)])
  refine Follows.bind_of hpack fun cs₄ pk res h₄ ↦ ?_
  obtain ⟨rfl, hpt, hlen, hval⟩ := h₄
  rw [List.nil_append, FP_full _ _ _ _ _ _ hshape.2.1 (by rw [hlen, hshape.2.1])] at hval
  -- the position rounds
  have hplain := FX_plainFamily P s claim.weights (fun _ : Unit ↦ T) res.2
  have hsum := follows_sumcheck 4 (by norm_num) (FX T P s claim.weights pk)
    (List.replicate keccakLocalBits none) [] cs₄
    (fun ext hext ↦ by
      have := (hplain () ext (by simpa [keccakLocalBits] using hext)).1
      rw [← hpt]; simpa using this)
    (fun ext hext ↦ by
      have := (hplain () ext (by simpa [keccakLocalBits] using hext)).2
      simp only [List.getElem_replicate, RoundSplit, List.nil_append]
      rw [← hpt]; exact this.symm)
  have hv0 : res.1 = FX T P s claim.weights pk [] := by
    rw [hval, FX_nil, hpt]
  rw [hv0]
  refine Follows.bind_of hsum fun cs₅ ps res2 h₅ ↦ ?_
  obtain ⟨rfl, rfl, hl5, hf5⟩ := h₅
  rw [List.nil_append] at hf5
  -- `t` and the final check
  unfold layerTail
  have ht := Follows.sendList_readN cs₅
    [Tk T P s pk 0 ps.1, Tk T P s pk 1 ps.1, Tk T P s pk 2 ps.1]
  refine Follows.bind_of ht fun cs₆ _ t h₆ ↦ ?_
  obtain ⟨rfl, rfl⟩ := h₆
  have hl11 : ps.1.length = 11 := by simpa [keccakLocalBits] using hl5
  have hfinal : dot ((eqKernel ps.1).take keccakBits) claim.weights *
      (sumE (keccakInstanceWeights s) * Tk T P s pk 0 ps.1 +
        (sumE (keccakInstanceWeights s) + Tk T P s pk 1 ps.1) * Tk T P s pk 2 ps.1) = ps.2 := by
    rw [hf5, FX_full _ _ _ _ _ _ hl11, dot_weights _ _ hl11 hshape.2.2, kappa_eq, phi]
  refine Follows.bind_of (Follows.ret_require (R := fun cs' _ _ ↦ cs' = cs₆) ?_ rfl)
    fun cs₇ _ _ h₇ ↦ ?_
  · simp only [List.getD_cons_zero, List.getD_cons_succ]
    exact hfinal
  subst h₇
  refine Follows.bind_of (Follows.grindBits_grindP _ cs₇) fun cs₇' _ _ h₇' ↦ ?_
  subst h₇'
  refine Follows.bind_of (Follows.sampleE_sampleE _) fun cs₈ b b' h₈ ↦ ?_
  obtain ⟨rfl, rfl⟩ := h₈
  simp only [Follows, List.getD_cons_zero, List.getD_cons_succ]
  refine ⟨trivial, by rw [hpt], ⟨keccakInstanceWeights_length s, ?_,
    keccakLinearTranspose_length _⟩, ?_⟩
  · show res.2.length = P + 1
    rw [hlen, hshape.2.1]
  · show _ = claimSum T P res.2 (keccakInstanceWeights s) (keccakLinearTranspose (batchW ps.1 b))
    rw [hpt]
    exact batch_eq T P s pk ps.1 hl11 b

/-!
## The honest Keccak prover

For a column `col` whose output's claim holds (`OutTrue`), whose middle state agrees with the first
segment's output under the output's weights (`MidTrue`) and whose input words' claim holds
(`InTrue`), all at `inst`, the honest prover `hKeccak` passes the grinds and sends

* `committed`, the middle state's share of the first claim (`committedOf`);
* the twelve layers' messages (`hLayers`, `hLayer`);
* the opening's rounds (`hSumcheck` on `openF`) and the `64` slices (`slicesOf`).

`follows_keccak`: it follows `verifyKeccak`, and the verifier's result is `64` true slice claims
(`Follows`, `Iop.Prover.Script`).
-/

section

variable (P : ℕ)

/-! ### The layers -/

/-- The honest layers from depth `d`, on the column `col`. -/
noncomputable def hLayers (col : ℕ → K) : List ℕ → KeccakClaim → Script KeccakClaim
  | [], claim => Script.ret claim
  | d :: ds, claim => hLayer (statesAt (P + 4) col (d + 1)) P claim >>= fun c ↦ hLayers col ds c

theorem follows_layers (col : ℕ → K) (cs : Commits) :
    ∀ (n d : ℕ), d + n = 12 → ∀ claim, ClaimShape P claim →
      ClaimTrue (statesAt (P + 4) col d) P claim →
      Follows (fun cs' a c ↦ cs' = cs ∧ a = c ∧ ClaimShape P c ∧
          ClaimTrue (statesAt (P + 4) col 12) P c)
        (hLayers P col (List.range' d n) claim) (keccakLayers (P + 4) (List.range' d n) claim) cs
  | 0, d, hd, claim, hs, ht => by
    rw [show d = 12 by omega] at ht
    exact ⟨rfl, rfl, hs, ht⟩
  | n + 1, d, hd, claim, hs, ht => by
    show Follows _ (hLayer (statesAt (P + 4) col (d + 1)) P claim >>= fun c ↦
      hLayers P col (List.range' (d + 1) n) c)
      (verifyKeccakLayer (P + 4) d claim >>= fun c ↦ keccakLayers (P + 4) (List.range' (d + 1) n) c)
      cs
    refine Follows.bind_of (follows_layer _ d P claim hs
      ((claimTrue_round (P + 4) col (by omega) P claim).1 ht) cs) fun cs₁ a c h₁ ↦ ?_
    obtain ⟨rfl, rfl, hs', ht'⟩ := h₁
    exact follows_layers col cs₁ n (d + 1) (by omega) a hs' ht'

/-! ### The first claim -/

/-- The honest `committed`: the middle state's share of the first claim. -/
noncomputable def committedOf (col : ℕ → K) (inst segment W : List E) : E :=
  eqAt segment 0 * wSum (P + 4) inst W (inState (P + 4) col 1)

/-- **The honest first claim holds.** -/
theorem first_true (col : ℕ → K) {inst segment : List E} {output : List E × E}
    (hi : inst.length = P + 4) (hs : segment.length = 1)
    (hout : OutTrue (P + 4) col inst output) (hmid : MidTrue (P + 4) col inst output.1) :
    ClaimTrue (statesAt (P + 4) col 0) P
      (keccakFirstClaim inst segment output (committedOf P col inst segment output.1)) := by
  rw [ClaimTrue, firstClaim_sum (P + 4) P rfl col hi]
  have hseg : (eqKernel segment).getD (keccakSegments - 1) 0 = eqAt segment 1 := by
    rw [eqKernel_getD, hs]; rfl
  change committedOf P col inst segment output.1 +
      (eqKernel segment).getD (keccakSegments - 1) 0 * output.2 = _
  rw [hseg, committedOf, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, hmid, hout]

/-! ### The opening -/

/-- The honest slices: slice `z` of the column at `pt`. -/
@[irreducible] noncomputable def slicesOf (col : ℕ → K) (pt : List E) : List E :=
  (List.range 64).map fun z ↦ ∑ n ∈ range (2 ^ (P + 4 + 6)), eqAt pt n * qBit col z n

theorem slicesOf_length (col : ℕ → K) (pt : List E) : (slicesOf P col pt).length = 64 := by
  unfold slicesOf; simp

theorem slicesOf_getD (col : ℕ → K) (pt : List E) {z : ℕ} (hz : z < 64) :
    (slicesOf P col pt).getD z 0 =
      ∑ n ∈ range (2 ^ (P + 4 + 6)), eqAt pt n * bitE ((col n).toBitVec.getLsbD z) := by
  unfold slicesOf; simp [List.getD_eq_getElem?_getD, hz, qBit]

/-! ### The whole reduction -/

/-- **The honest Keccak prover**, returning what the verifier returns. -/
noncomputable def hKeccak (col : ℕ → K) (inst : List E) (output inputs : List E × E) :
    Script (List E × List E) :=
  Script.grindBits (grindingBits keccakSegmentBits) >>= fun _ ↦
  Script.sampleN keccakSegmentBits >>= fun segment ↦
  Script.sendE (committedOf P col inst segment output.1) >>= fun _ ↦
  hLayers P col (List.range' 0 12)
    (keccakFirstClaim inst segment output (committedOf P col inst segment output.1))
    >>= fun claim ↦
  Script.grindBits (grindingBits 2) >>= fun _ ↦
  Script.sampleE >>= fun gamma ↦
  hSumcheck 3 (openF P col claim
      (keccakFirstClaim inst segment output (committedOf P col inst segment output.1)) inst
      inputs.1 gamma) (List.replicate (P + 4 + qkeccakSlotBits) none) [] >>= fun r ↦
  Script.sendList (slicesOf P col r.1) >>= fun _ ↦
  Script.ret () >>= fun _ ↦
  Script.ret (r.1, slicesOf P col r.1)

/-- **Completeness of the Keccak reduction.** For a column whose output's claim, middle state and
input words' claim hold at `inst`, the honest prover follows `verifyKeccak` (every check passes,
for every challenge), and the verifier returns `64` true slice claims. -/
theorem follows_keccak (col : ℕ → K) {inst : List E} {output inputs : List E × E}
    (hi : inst.length = P + 4) (hw : output.1.length = 1600)
    (hout : OutTrue (P + 4) col inst output) (hmid : MidTrue (P + 4) col inst output.1)
    (hin : InTrue (P + 4) col inst inputs) (cs : Commits) :
    Follows (fun cs' a res ↦ cs' = cs ∧ a = res ∧ slicesTrue (P + 4) col res.1 res.2)
      (hKeccak P col inst output inputs) (verifyKeccak (P + 4) inst output inputs) cs := by
  rw [verifyKeccak_split]
  unfold hKeccak
  refine Follows.bind_of (Follows.grindBits_grindP _ _) fun cs₀ _ _ h₀ ↦ ?_
  subst h₀
  refine Follows.bind_of (Follows.sampleN_sampleN _ keccakSegmentBits) fun cs₁ seg seg' h₁ ↦ ?_
  obtain ⟨rfl, rfl, hs⟩ := h₁
  rw [keccakSegmentBits_eq] at hs
  refine Follows.bind_of (Follows.sendE_readE _ _) fun cs₂ _ c h₂ ↦ ?_
  obtain ⟨rfl, rfl⟩ := h₂
  rw [show List.range keccakDepth = List.range' 0 12 from List.range_eq_range']
  refine Follows.bind_of (follows_layers P col _ 12 0 rfl _ (firstClaim_shape _ hi hs hw)
    (first_true P col hi hs hout hmid)) fun cs₃ claim claim' h₃ ↦ ?_
  obtain ⟨rfl, rfl, hshape, htrue⟩ := h₃
  refine Follows.bind_of (Follows.grindBits_grindP _ _) fun cs₄ _ _ h₄ ↦ ?_
  subst h₄
  refine Follows.bind_of (Follows.sampleE_sampleE _) fun cs₅ g g' h₅ ↦ ?_
  obtain ⟨rfl, rfl⟩ := h₅
  unfold openTail
  have hv : claim.value + g * (committedOf P col inst seg output.1 + g * inputs.2) =
      openF P col claim (keccakFirstClaim inst seg output (committedOf P col inst seg output.1))
        inst inputs.1 g [] := by
    rw [InTrue, InComb] at hin
    rw [openF_nil, openW_sum P col claim _ hshape (firstClaim_drop hi seg output _) hs, ← htrue,
      hin]
    rfl
  rw [hv]
  have hfam := openF_plainFamily P (fun _ : Unit ↦ col) claim
    (keccakFirstClaim inst seg output (committedOf P col inst seg output.1)) inst inputs.1 g
  refine Follows.bind_of (follows_sumcheck 3 (by norm_num) _
    (List.replicate (P + 4 + qkeccakSlotBits) none) [] _
    (fun ext hext ↦ by simpa using (hfam () ext (by simpa [qkeccakSlotBits_eq] using hext)).1)
    (fun ext hext ↦ by
      simp only [List.getElem_replicate, RoundSplit, List.nil_append]
      exact (hfam () ext (by simpa [qkeccakSlotBits_eq] using hext)).2.symm))
    fun cs₆ r r' h₆ ↦ ?_
  obtain ⟨rfl, rfl, hl, hval⟩ := h₆
  rw [List.nil_append] at hval
  have hl' : r.1.length = P + 4 + 6 := by simpa [qkeccakSlotBits_eq] using hl
  have hst : slicesTrue (P + 4) col r.1 (slicesOf P col r.1) :=
    ⟨hl', slicesOf_length P col _, fun i hi' ↦ slicesOf_getD P col _ hi'⟩
  rw [show kBits = (slicesOf P col r.1).length from (slicesOf_length P col _).symm]
  refine Follows.bind_of (Follows.sendList_readN _ _) fun cs₇ _ sl h₇ ↦ ?_
  obtain ⟨rfl, rfl⟩ := h₇
  refine Follows.bind_of (Follows.ret_require (R := fun cs' _ _ ↦ cs' = cs₇) (by
    rw [hval]
    exact final_open P col claim _ hshape hi inputs.1 g hst rfl) rfl) fun cs₈ _ _ h₈ ↦ ?_
  subst h₈
  exact ⟨rfl, rfl, hst⟩

end

end

end LeanVM.Protocol.KeccakGkr
