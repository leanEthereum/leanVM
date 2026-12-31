module

public import NativeVm.Equiv.KeccakPure
public import NativeVm.Equiv.Transcript
import NativeVm.Equiv.KeccakGkr.LayerWeights
import NativeVm.Math.Tables.Model
public import Spec.Verifier.Lib

/-!
# `KECCAK`'s validity: the model simulates `keccakPhase`

Each transcript-reading function of `NativeVm/Model/KeccakGkr.lean` simulates the corresponding
steps of `Spec/Verifier/Keccak.lean` and `Spec/Verifier/Lib.lean`. The pure steps are
related by `NativeVm/Equiv/KeccakPure.lean`. The claims are read through `KeccakClaimW.toSpec`,
and `KeccakRel` reads the opening point and slices through `EW.toE`.
-/

public section

namespace NativeVm.Equiv.Keccak

open NativeVm.Model LeanVM.Parameters LeanVM.Protocol

/-- The point and the slices of the `q_keccak` opening, through `EW.toE`. -/
@[expose] def KeccakRel (a : Array EW × Array EW) (b : List E × List E) : Prop :=
  a.1.toList.map EW.toE = b.1 ∧ a.2.toList.map EW.toE = b.2

theorem replicate_none_map (n : ℕ) :
    (Array.replicate n (none : Option EW)).toList.map (Option.map EW.toE) =
      List.replicate n none := by
  simp

private def wordClaimToSpec (c : Array EW × EW) : List E × E :=
  (c.1.toList.map EW.toE, c.2.toE)

private theorem sim_keccakClaims (out input : Array EW) :
    Sim (Model.keccakClaims out input)
      (Verifier.keccakClaims (out.toList.map EW.toE) (input.toList.map EW.toE))
      (fun a b ↦ wordClaimToSpec a.1 = b.1 ∧ wordClaimToSpec a.2 = b.2) := by
  unfold Model.keccakClaims Verifier.keccakClaims
  refine Sim.bind Sim.sampleChallenge fun rWord rWord' hword ↦ ?_
  subst hword
  refine Sim.pure ?_
  have hinput : ((Verifier.powers rWord.toE
      (Verifier.keccakOutputWords + Verifier.keccakInputWords)).drop
        Verifier.keccakOutputWords).take Verifier.keccakInputWords =
      (Verifier.powers rWord.toE (Verifier.keccakOutputWords + Verifier.keccakInputWords)).drop
        Verifier.keccakOutputWords :=
    List.take_of_length_le (by
      rw [← toList_map_powers, List.length_drop, List.length_map, Array.length_toList,
        Math.Tables.powers_size]
      omega)
  simp only [wordClaimToSpec, keccakOutputWeights_eq, toE_dot, Array.toList_extract,
    List.extract_eq_take_drop, List.map_take, List.map_drop, List.drop_zero, Nat.sub_zero,
    Nat.add_sub_cancel_left, toList_map_powers, hinput, and_self]

theorem sim_verifyKeccakLayer (logSteps step : ℕ) (claim : KeccakClaimW) :
    Sim (Model.verifyKeccakLayer logSteps step claim)
      (Verifier.verifyKeccakLayer logSteps step claim.toSpec) (fun a b ↦ a.toSpec = b) := by
  unfold Model.verifyKeccakLayer Verifier.verifyKeccakLayer Model.sumcheckPlain
  dsimp only [KeccakClaimW.toSpec]
  refine Sim.bind (Sim.readScalars _) fun product product' hp ↦ ?_
  obtain ⟨rfl, -⟩ := hp
  refine Sim.bind (Sim.require ?_) fun _ _ _ ↦ ?_
  · rw [EW.beq_iff_toE, EW.toE_add, EW.toE_mul, projected_eq, eqKernel_drop, iota_eq, toE_sumE]
  refine Sim.bind Sim.sampleChallenge fun s s' hs ↦ ?_
  subst hs
  refine Sim.bind (Sim.sumcheck (by rw [toE_polyEval, keccakLayerPoint_eq]) _ (by simp))
    fun a b h ↦ ?_
  obtain ⟨point, v⟩ := a
  obtain ⟨point', v'⟩ := b
  obtain ⟨hpoint, hv⟩ := h
  dsimp only at hpoint hv ⊢
  refine Sim.bind (Sim.sumcheck hv _ (replicate_none_map _)) fun a b h ↦ ?_
  obtain ⟨localPoint, v⟩ := a
  obtain ⟨localPoint', v'⟩ := b
  obtain ⟨hlocal, hv⟩ := h
  dsimp only at hlocal hv ⊢
  subst hlocal hv
  refine Sim.bind (Sim.readScalars _) fun t t' ht ↦ ?_
  obtain ⟨rfl, -⟩ := ht
  refine Sim.bind (Sim.require ?_) fun _ _ _ ↦ ?_
  · simp only [EW.beq_iff_toE, EW.toE_add, EW.toE_mul, keccakLocalDot_eq,
      toE_sumE, keccakInstanceWeights_eq, keccakLayerPoint_eq, toE_getD]
  refine Sim.bind Sim.sampleChallenge fun beta beta' hbeta ↦ ?_
  subst hbeta
  refine Sim.pure ?_
  simp only [Verifier.KeccakClaim.mk.injEq]
  refine ⟨?_, (keccakInstanceWeights_eq _).trans (congrArg _ (keccakLayerPoint_eq _)), hpoint, ?_⟩
  · simp only [EW.toE_add, EW.toE_mul, toE_getD]
  · rw [keccakLinearTranspose_eq, keccakChiWeights_eq]

theorem sim_keccakLayers (logSteps : ℕ) : ∀ (steps : List ℕ) (claim : KeccakClaimW),
    Sim (steps.foldlM (fun claim step ↦ Model.verifyKeccakLayer logSteps step claim) claim)
      (Verifier.keccakLayers logSteps steps claim.toSpec) (fun a b ↦ a.toSpec = b)
  | [], _ => Sim.pure rfl
  | step :: steps, claim => by
    rw [List.foldlM_cons, Verifier.keccakLayers]
    refine Sim.bind (sim_verifyKeccakLayer _ _ _) fun a b h ↦ ?_
    subst h
    exact sim_keccakLayers logSteps steps a

theorem sim_verifyKeccak (logSteps : ℕ) (inst : Array EW) (output inputs : Array EW × EW) :
    Sim (Model.verifyKeccak logSteps inst output inputs)
      (Verifier.verifyKeccak logSteps (inst.toList.map EW.toE)
        (output.1.toList.map EW.toE, output.2.toE) (inputs.1.toList.map EW.toE, inputs.2.toE))
      KeccakRel := by
  unfold Model.verifyKeccak Verifier.verifyKeccak Model.keccakLayers
  refine Sim.bind (Sim.sampleChallenges _) fun segment segment' hs ↦ ?_
  obtain ⟨rfl, -⟩ := hs
  refine Sim.bind Sim.readScalar fun committed committed' hc ↦ ?_
  subst hc
  rw [← keccakFirstClaim_eq]
  refine Sim.bind (sim_keccakLayers _ _ _) fun claim claim' hclaim ↦ ?_
  subst hclaim
  unfold Model.keccakOpen
  refine Sim.bind Sim.sampleChallenge fun gamma gamma' hgamma ↦ ?_
  subst hgamma
  refine Sim.bind (Sim.sumcheckPlain ?_ 3 _) fun (point, value) (point', value') hp ↦ ?_
  · simp only [EW.toE_add, EW.toE_mul, KeccakClaimW.toSpec]
  obtain ⟨hpoint, hv⟩ := hp
  dsimp only at hpoint hv ⊢
  subst hpoint hv
  refine Sim.bind (Sim.readScalars _) fun slices slices' hsl ↦ ?_
  obtain ⟨rfl, -⟩ := hsl
  refine Sim.bind (Sim.require ?_) fun _ _ _ ↦ Sim.pure ⟨rfl, rfl⟩
  simp only [EW.beq_iff_toE, toE_dot, Array.toList_map, Array.toList_range, List.map_map,
    Function.comp_def, EW.toE_add, EW.toE_mul, toE_getD, keccakSlotRow_eq,
    keccakInputSliceWeights_eq, toE_multilinearEval, toE_eqEval, toList_extract_zero, List.map_take,
    toList_extract_size, List.map_drop, toList_map_eqKernel, KeccakClaimW.toSpec]

/-- **`KECCAK`'s validity**: the model's `keccakPhase` simulates the statement's, the layout read by
`LayoutW.toSpec` and the tables' evaluations through `EW.toE`. -/
theorem sim_keccakPhase (layout : LayoutW) (bytecode : List LeanVM.Parameters.K)
    (evaluations : Array (Array EW × Array EW))
    (evaluations' : List (List E × List E))
    (hev : evaluations.toList.map (fun (p, v) ↦ (p.toList.map EW.toE, v.toList.map EW.toE)) =
      evaluations') :
    Sim (Model.keccakPhase layout evaluations)
      (Verifier.keccakPhase (layout.toSpec bytecode) evaluations')
      KeccakRel := by
  unfold Model.keccakPhase Verifier.keccakPhase
  have hget : evaluations'.getD Verifier.opKeccak ([], []) =
      (fun (pv : Array EW × Array EW) ↦ (pv.1.toList.map EW.toE, pv.2.toList.map EW.toE))
        (evaluations.getD Verifier.opKeccak (#[], #[])) := by
    subst hev
    simp only [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, List.getElem?_map,
      Array.getElem?_toList]
    cases evaluations[Verifier.opKeccak]? <;> rfl
  have hlog : (layout.toSpec bytecode).tableLogHeights.getD Verifier.opKeccak 0 =
      layout.tableLogHeights.getD Verifier.opKeccak 0 := by
    simp [LayoutW.toSpec, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  rw [hget, hlog]
  obtain ⟨p, v⟩ := evaluations.getD Verifier.opKeccak (#[], #[])
  dsimp only
  have hwords (base count : ℕ) :
      (List.range count).map (fun i ↦ (v.toList.map EW.toE).getD (base + i) 0) =
        ((Array.range count).map fun i ↦ v.getD (base + i) 0).toList.map EW.toE := by
    simp only [Array.toList_map, Array.toList_range, List.map_map, Function.comp_def, toE_getD]
  rw [hwords, hwords]
  refine Sim.bind (sim_keccakClaims _ _) fun (output, inputs) (output', inputs') h ↦ ?_
  obtain ⟨houtput, hinputs⟩ := h
  dsimp only [wordClaimToSpec] at houtput hinputs
  subst output' inputs'
  exact sim_verifyKeccak _ _ _ _

end NativeVm.Equiv.Keccak
