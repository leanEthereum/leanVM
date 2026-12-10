module

public import NativeVm.Equiv.Gkr
public import NativeVm.Equiv.BusPure
public import NativeVm.Math.Layout
import Mathlib.Algebra.Order.BigOperators.Group.List
public import Statement.Verifier.Lib

/-!
# Phase 3: the bus simulates the statement's

`verifyBusBalance` (`NativeVm/Model/Bus.lean`) against the statement's on the layout's
`LayoutW.toSpec`, the result related through `BusResultW.toSpec` (the bytecode's point and the value
claimed there included; the verifier checks it last). The transcript's steps compose their
simulations, the GKR walk is `Sim.verifyGkrGrandProducts`, the bytecode's share
`Sim.bytecodeShare`; the leaf decomposition is pure (`NativeVm/Equiv/BusPure.lean`).
-/

@[expose] public section

namespace NativeVm.Equiv

open NativeVm.Model LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile

/-- `log2Ceil N` is at least `k` once `2 ^ k ≤ N`. -/
theorem le_log2Ceil_of_two_pow_le {k N : ℕ} (h : 2 ^ k ≤ N) : k ≤ LeanVM.log2Ceil N := by
  rcases k with _ | k
  · exact Nat.zero_le _
  · have hk : 2 ^ k ≤ N - 1 := by rw [pow_succ] at h; have := Nat.one_le_two_pow (n := k); omega
    have hN : N - 1 ≠ 0 := by have := Nat.one_le_two_pow (n := k); omega
    unfold LeanVM.log2Ceil LeanVM.bitLength
    simp only [hN, ↓reduceIte]
    exact Nat.succ_le_succ ((Nat.le_log2 hN).mpr hk)

/-- The push side's GKR depth is at least the bytecode's log-size. -/
theorem busLayout_depth_ge (logMemory logBytecode : ℕ) (blocks : Array BusBlockW) :
    logBytecode ≤ (busLayout #[0, logMemory, logBytecode] blocks).depth := by
  have h := (Math.Layout.stackOffsets_spec (#[0, logMemory, logBytecode] ++
    blocks.map (·.logRows))).1
  simp only [busLayout]
  rw [h]
  apply le_log2Ceil_of_two_pow_le
  refine List.le_sum_of_mem (List.mem_map.mpr ⟨2, List.mem_range.mpr ?_, ?_⟩)
  · simp only [Array.size_append, Array.size_map, List.size_toArray, List.length_cons,
      List.length_nil]
    omega
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_append_left (by simp)]
    rfl

theorem Sim.bytecodeShare (ws bl : Array EW) :
    Sim (Model.bytecodeShare ws bl)
      (Verifier.bytecodeShare (ws.toList.map EW.toE) (bl.toList.map EW.toE))
      fun a b ↦ (a.1.toE = b.1 ∧ a.2.1.toList.map EW.toE = b.2.1 ∧ a.2.2.toE = b.2.2) ∧
        a.2.1.size = bl.size + Verifier.busBits := by
  unfold Model.bytecodeShare Verifier.bytecodeShare Model.sumcheckPlain
  refine Sim.bind Sim.readScalar fun sh sh' hsh ↦ ?_
  refine Sim.bind (Sim.sumcheckSized hsh _ (by simp)) ?_
  rintro ⟨x, cl⟩ ⟨x', cl'⟩ ⟨⟨hx, hcl⟩, hxs⟩
  refine Sim.bind Sim.readScalar fun v v' hv ↦ ?_
  refine Sim.bind (Sim.require ?_) fun _ _ _ ↦
    Sim.pure ⟨⟨hsh, by simp [hx], hv⟩, by simp only at hxs; simp [hxs, Verifier.busBits]⟩
  rw [EW.beq_iff_toE, EW.toE_mul, toE_dot, toList_map_eqKernel]
  simp only at hx hcl ⊢
  rw [hx, hcl, hv]

/-- **Phase 3** (`verifyBusBalance`); the bytecode's point has the bytecode's log-length. -/
theorem Sim.verifyBusBalance (layout : LayoutW) (bytecode : List K) :
    Sim (Model.verifyBusBalance layout) (Verifier.verifyBusBalance (layout.toSpec bytecode))
      fun a b ↦ a.toSpec = b ∧ a.bytecodePoint.size = layout.logBytecode + Verifier.busBits := by
  have hdepth := busLayout_depth_ge layout.logMemory layout.logBytecode layout.push
  have hpush := busLayout_toSpec #[0, layout.logMemory, layout.logBytecode] layout.push
  have hpull := busLayout_toSpec #[0, layout.logMemory, layout.logBytecode] layout.pull
  have hcount := busLayout_toSpec #[] layout.count
  unfold Model.verifyBusBalance Verifier.verifyBusBalance
  simp only [LayoutW.toSpec, ← hpush, ← hpull, ← hcount]
  refine Sim.bind (Sim.require decide_eq_true_iff) fun _ _ _ ↦ ?_
  refine Sim.bind (Sim.grind _) fun _ _ _ ↦ ?_
  refine Sim.bind (Sim.sampleChallenges _) fun w w' ⟨hw, _⟩ ↦ ?_
  refine Sim.bind Sim.sampleChallenge fun b b' hb ↦ ?_
  refine Sim.bind (Sim.verifyGkrGrandProducts _) ?_
  rintro ⟨cr, pt, tv⟩ ⟨cr', pt', tv'⟩ ⟨hcr, hpt, htv, hpts⟩
  simp only at hcr hpt htv hpts ⊢
  subst hw hb hcr hpt htv
  refine Sim.bind (Sim.require ?_) fun _ _ _ ↦ ?_
  · rw [bne_iff_ne, ne_eq, ne_eq, ← EW.toE_zero, EW.toE_inj]
  refine Sim.bind (Sim.readScalars 2) fun m m' ⟨hm, hml⟩ ↦ ?_
  refine Sim.bind Sim.readScalar fun mf mf' hmf ↦ ?_
  refine Sim.bind Sim.readScalar fun bf bf' hbf ↦ ?_
  subst hm hmf hbf
  have hlow : ∀ n, List.take n (pt.toList.map EW.toE) = (pt.extract 0 n).toList.map EW.toE := by
    intro n; simp [Array.toList_extract, List.extract_eq_take_drop, List.map_take]
  simp only [hlow]
  refine Sim.bind (Sim.bytecodeShare _ _) ?_
  rintro ⟨sh, bp, v⟩ ⟨sh', bp', v'⟩ ⟨⟨hsh, hbp, hv⟩, hbps⟩
  simp only at hsh hbp hv hbps ⊢
  subst hsh hbp hv
  refine Sim.pure ⟨?_, ?_⟩
  swap
  · rw [hbps, Array.size_extract]
    omega
  have hf0 : formsToSpec (tablesW.map fun _ ↦ #[#[], #[], #[]]) =
      Verifier.tables.map fun _ ↦ [{}, {}, {}] := by
    simp [formsToSpec, tablesW, Function.comp_def]
    exact Or.inr rfl
  have hfp0 := fingerprints_toSpec w m (pt.extract 0 layout.logMemory)
    (pt.extract 0 layout.logBytecode) sh (Model.gpow 0) 1 1
  have hfp1 := fingerprints_toSpec w m (pt.extract 0 layout.logMemory)
    (pt.extract 0 layout.logBytecode) sh (Model.gpow (2 ^ layout.logBytecode - 1)) mf bf
  simp only [toE_gpow, EW.toE_one] at hfp0 hfp1
  rw [accumulateSide_eq hf0 rfl rfl hfp0 rfl rfl rfl (getD_toE tv 0).symm,
    accumulateSide_eq rfl rfl rfl hfp1 rfl rfl rfl (getD_toE tv 1).symm,
    accumulateSide_eq (ffp := #[]) (ffp' := []) (ws := #[1]) (ws' := [1]) rfl rfl rfl rfl
      (by simp) EW.toE_zero rfl (getD_toE tv 2).symm]
  obtain ⟨_ | ⟨m0, _ | ⟨m1, _ | ⟨_, _⟩⟩⟩⟩ := m <;> simp at hml
  simp [BusResultW.toSpec, ColumnClaimW.toSpec]

end NativeVm.Equiv
