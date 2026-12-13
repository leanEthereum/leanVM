/-
  Guest.Functions.KeccakGkr.VkCK

  `verify_keccak`'s fifteen callees complete with their demands, by exact trees, within `D.Bs`.
-/

module

public import Guest.Functions.KeccakGkr.VkCL
import Iop.Verifier.EqKernel
import Zkvm.Piop.Keccak.Rmfe
import Guest.Functions.KeccakGkr.LocalRounds
import Guest.Functions.KeccakGkr.LayerW
import Guest.Functions.KeccakGkr.VkFirst
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases

/-!
# The callees, complete

`kidsDemO_of_getElem`: callees complete one by one are `KidsDemO`. `CL_ok`: claim `k`'s record
and buffers hold what `ClaimLay.Ok` asks (the first from the instance and the output words, a
later one from the layer before's next claim). `kids_dem`: the fifteen callees of `D.kids` are
complete with their demands within `D.Bs`, by trees exact at every node: the layers
(`layer_completeAtDem`), the plain rounds (`plain_completeAtDem`), the opening's loop
(`openLoop_completeAtDem`).
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Guest.Memory
open LeanVM.Protocol Common.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Iop

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **Callees complete one by one** are `KidsDemO`. -/
theorem kidsDemO_of_getElem {κ : ℕ} {T : Reader → Tree → Prop} :
    ∀ (ks : List KidO) (Bs : List ℕ), (∀ i (hi : i < ks.length), ks[i].taken = true → ∀ ps os ds,
      CompleteAtDem fs cert κ ks[i].f (fun p => ks[i].Lin (ps ++ [p]) os ds) (ks[i].args ps)
        (fun p => ks[i].Out (ps ++ [p])) T (Bs.getD i 0)) → KidsDemO fs cert κ T ks Bs
  | [], _, _ => trivial
  | k :: ks, Bs, h => ⟨fun ht ps os ds => by
      have := h 0 (by simp) ht ps os ds
      cases Bs <;> simpa using this,
    kidsDemO_of_getElem ks Bs.tail fun i hi ht ps os ds => by
      have := h (i + 1) (by simpa using hi) ht ps os ds
      cases Bs <;> simpa using this⟩

namespace VkData

variable {D : VkData}

theorem layer_zero_c : (D.layer 0).c = D.c0 := rfl

theorem inst4 (h : D.Ok) : (D.inst.take 4).length = 4 := by
  have := h.2.2.1; have := h.1
  simp [inst]; omega

theorem c0_mu (h : D.Ok) : D.c0.mu.length = 16 := by
  simp only [c0, keccakFirstClaim, eqKernel_length, inst4 h]; rfl

theorem locPt_length (h : D.Ok) {k : ℕ} (hk : k < 12) :
    ((D.layer k).locPt (firstOf k)).length = 11 := by
  rw [LayerData.locPt, LayerData.loc, layerLocal, localRunF_length, (D.layer_ok h hk).local_len]

/-- **Claim `k`'s record and buffers hold what `ClaimLay.Ok` asks.** -/
theorem CL_ok (h : D.Ok) (fp rhoE wtsE : ℕ) (pre : List ℕ) {k : ℕ} (hk : k ≤ 12) :
    (D.CL fs fp rhoE wtsE pre k).Ok (firstOf k) (D.layer k).c (D.layer k).y := by
  rcases k with _ | k
  · have hmu := c0_mu h
    simp only [CL, ClaimLay.Ok, layer_zero_c, firstOf, ↓reduceIte, cw0]
    refine ⟨by rw [List.length_append, hmu]; rfl, hmu, rfl, rfl, rfl, rfl, rfl,
      fun i hi ↦ by simp [show 6 + i = i + 1 + 1 + 1 + 1 + 1 + 1 by omega], h.2.2.2.1,
      by simp only [c0, keccakFirstClaim, output, firstWeights]⟩
  · have hk : k < 12 := by omega
    have hc : (D.layer (k + 1)).c = (D.layer k).next (firstOf k) := by
      show (D.chain (k + 1)).1 = _
      rw [D.layer_succ h hk]
    have hlocL := locPt_length h hk
    have hmu : ((D.layer k).next (firstOf k)).mu.length = 16 := LeanVM.Protocol.KeccakGkr.keccakInstanceWeights_length _
    have hf : firstOf (k + 1) = 0 := rfl
    simp only [CL, ClaimLay.Ok, hf, hc, outWs, LayerData.outW]
    refine ⟨by simp [hmu], hmu, ?_, by simp, by simp, by simp, by simp,
      fun i hi ↦ by simp [show 6 + i = i + 1 + 1 + 1 + 1 + 1 + 1 by omega], ?_⟩
    · simp only [LayerData.y, hc]
    · simp only [show (0 : ℕ) = 1 ↔ False by decide, ↓reduceIte]
      refine ⟨lanesOut_length _ _, by simp, by simp, hlocL, ?_⟩
      simp only [LayerData.next, layerClaim]
      rw [laterWeights]
      exact congrArg keccakLinearTranspose (batch_factor _ hlocL _)

theorem firstOf_lt (k : ℕ) : firstOf k < 2 := by unfold firstOf; split <;> omega

theorem Bs_layer (KP KR : ℕ) {k : ℕ} (hk : k < 12) :
    (D.Bs fs KP KR).getD k 0 = layerWords fs (firstOf k) D.ny KP KR := by
  interval_cases k <;> rfl

theorem kids_length (curE rhoE wtsE zvE tbE : ℕ) (st : E) (fp : ℕ) :
    (D.kids fs cert curE rhoE wtsE zvE tbE st fp).length = 15 := by
  simp [kids]

theorem kids_layer (curE rhoE wtsE zvE tbE : ℕ) (st : E) (fp : ℕ) {k : ℕ} (hk : k < 12)
    (hl : k < (D.kids fs cert curE rhoE wtsE zvE tbE st fp).length) :
    (D.kids fs cert curE rhoE wtsE zvE tbE st fp)[k] = D.layKid fs cert fp curE rhoE wtsE tbE st k := by
  simp [kids, List.getElem_append_left (by simpa using hk : k < ((List.range 12).map _).length)]

theorem kids_12 {curE rhoE wtsE zvE tbE : ℕ} {st : E} {fp : ℕ}
    (hl : 12 < (D.kids fs cert curE rhoE wtsE zvE tbE st fp).length) :
    (D.kids fs cert curE rhoE wtsE zvE tbE st fp)[12] = D.kid4 cert fp curE zvE tbE := by
  simp [kids]

theorem kids_13 {curE rhoE wtsE zvE tbE : ℕ} {st : E} {fp : ℕ}
    (hl : 13 < (D.kids fs cert curE rhoE wtsE zvE tbE st fp).length) :
    (D.kids fs cert curE rhoE wtsE zvE tbE st fp)[13] = D.kidL fs cert fp curE rhoE zvE tbE := by
  simp [kids]

theorem kids_14 {curE rhoE wtsE zvE tbE : ℕ} {st : E} {fp : ℕ}
    (hl : 14 < (D.kids fs cert curE rhoE wtsE zvE tbE st fp).length) :
    (D.kids fs cert curE rhoE wtsE zvE tbE st fp)[14] = D.kid6 fs cert curE zvE tbE := by
  simp [kids]

/-- **The fifteen callees, complete with their demands within `D.Bs`**, by exact trees. -/
theorem kids_dem (h : D.Ok) (hfit : Lift.RunsFit fs cert)
    (hri : ∀ f fn, coreProgram.find? f = some fn → ∀ p r rs p' r' rs',
      Atom.frameAddr p (r :: rs) ∈ Lift.blockAtoms fn.body →
      Atom.frameAddr p' (r' :: rs') ∈ Lift.blockAtoms fn.body →
      ∀ (k : ℕ) (hk : k < (r :: rs).length) (k' : ℕ) (hk' : k' < (r' :: rs').length),
        cert f r + k = cert f r' + k' → (r :: rs)[k] = (r' :: rs')[k'])
    {κ : ℕ} (hκ : 11 ≤ κ) {KP KR : ℕ} (hKP : ∀ first < 2, fs (packLoopName first) ≤ KP)
    (hKR : ∀ first < 2, fs (remLoopName first) ≤ KR) (htk : ∀ f, fs (tailKey f) ≤ fs f)
    (curE rhoE wtsE zvE tbE : ℕ) (st : E) (fp : ℕ) :
    KidsDemO fs cert κ exT (D.kids fs cert curE rhoE wtsE zvE tbE st fp) (D.Bs fs KP KR) := by
  have hτ1 := h.1
  have hτ2 := h.2.1
  have hms := h.2.2.2.2.2.2.1
  have hq6 : qkeccakSlotBits = 6 := by decide
  refine kidsDemO_of_getElem _ _ fun i hi _ ps os ds ↦ ?_
  rw [kids_length] at hi
  by_cases hil : i < 12
  · rw [kids_layer curE rhoE wtsE zvE tbE st fp hil, Bs_layer KP KR hil,
      show D.ny = (D.layer i).y from (D.layer_y h (by omega)).symm]
    simp only [layKid, List.dropLast_concat, lastFp_concat]
    exact layer_completeAtDem (firstOf_lt i) hκ (D.layer i) _ _ _ _ tbE hfit hri
      (hKP _ (firstOf_lt i)) (hKR _ (firstOf_lt i)) (D.layer_ok h hil) (CL_ok h fp rhoE wtsE ps (by omega))
      htk
  · obtain rfl | rfl | rfl : i = 12 ∨ i = 13 ∨ i = 14 := by omega
    · rw [kids_12]
      simp only [kid4]
      exact plain_completeAtDem (n := 4) hfit κ (by simp) D.S4 D.ms4 (by simp [ms4, hms]; omega) D.v4 (ptr tbE)
        _ _ zvE
    · rw [kids_13]
      change CompleteAtDem fs cert κ _ _ _ _ exT ((D.nm + 1) * fs fn_idx% «verify_keccak_loop0»)
      have hr : D.rounds.length = D.nm := by simp [rounds, nm, hms]; omega
      have hlps : D.nm ≤ D.lps.length := by
        rw [lps, LayerData.chs, LayerData.pack, layerPack, packRunF_chs_length _ _ _ _
          (D.layer_ok h (by norm_num)).pack_len]
        change D.nm ≤ (D.layer 11).y
        rw [D.layer_y h (by norm_num)]
        simp only [nm]; omega
      have hpts : D.nm ≤ D.pts.length := by
        have := h.2.2.1
        simp [pts, inst, q, Fs.squeezeN, nm]; omega
      simp only [kidL, List.dropLast_concat, lastFp_concat]
      rw [← hr]
      exact openLoop_completeAtDem hfit κ (by rw [hr]; simp [nm]; omega) (by rw [hr]; simp [nm]; omega)
        D.P4.2.1 D.e0 (lps := D.lps) (pts := D.pts) (by rwa [hr]) (by rwa [hr]) (ptr tbE) _ _ _ _ _ _ (htk _)
    · rw [kids_14]
      simp only [kid6, List.dropLast_concat]
      exact plain_completeAtDem (n := 6) hfit κ (by simp) D.S14 D.ms6 (by simp [ms6, hms, nm, hq6]; omega)
        D.P13.2.1 (ptr tbE) _ _ (zvE + D.τ)

end VkData

end
end LeanVM.Guest.Functions.VerifySub
