/-
  Guest.Functions.KeccakGkr.VkCWE

  `verify_keccak` complete, placed, within its bound, by a tree exact at every node (`VkCompleteAtBKE`).
-/

module

public import Guest.Functions.KeccakGkr.VkCW
public import Guest.Functions.KeccakGkr.VkCV
import Guest.Functions.KeccakGkr.VkBody
import Guest.Functions.KeccakGkr.VkHoldsOf
public import Guest.Functions.KeccakGkr.FlatGBE
import Mathlib.Tactic.IntervalCases

/-!
# `verify_keccak`, exact

`verify_keccak_completeAtBE_fs`: `VkCompleteAtBKE` at `BytecodeLevel.fs`, `BytecodeLevel.cert` and `vkBound`. An
accepting run is a `VkData`'s (`vkData_of_run`); `vk_completeAtDem` places `verify_keccak` on it,
returning the slices' last run (`D.Lret`) and its callees' layouts, which it keeps as its own words;
its node is exact (`vk_node_exT`: its paths are, `vk_pathExact`, and its callees' trees are); its
words are within `vkBound` (`vkWords_le`).
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
open LeanVM.Guest.Count LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  Common.Parameters
open LeanVM.Protocol.KeccakGkr

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- `RelAtInT` with the same caller's region, a smaller returned region and a weaker tree
predicate on valid trees. -/
theorem relAtInT_conv {rd : Reader} {R R' D D' : ℕ → Prop} {fp n : ℕ} {f : FnId} {args rets : List E}
    {T T' : Tree → Prop} (h : RelAtInT coreProgram fs cert rd R D fp n f args rets T) (hR : R = R')
    (hD : ∀ i, D' i → D i) (hT : ∀ t, t.Valid coreProgram rd args rets → T t → T' t) :
    RelAtInT coreProgram fs cert rd R' D' fp n f args rets T' := by
  subst hR
  obtain ⟨t, ⟨h1, h2, h3, h4, h5, h6, h7⟩, hT'⟩ := h
  exact ⟨t, ⟨h1, h2, h3, h4, h5, h6, fun i hi => h7 i (hD i hi)⟩, hT t h2 hT'⟩

/-- **`verify_keccak`'s node is exact** when its callees' trees are. -/
theorem vk_node_exT {rd : Reader} {args rets : List E} {D : VkData} {A : VkAt} {t : Tree}
    (hv : t.Valid coreProgram rd args rets)
    (hT : ∃ (fp : ℕ) (_ : List ℕ) (σ : Val) (ks : List Tree),
      t = .node fn_idx% «verify_keccak» σ D.vkSizes ks ∧ True ∧
        KidsT (flatCalls vkPre σ) ((D.kidsA fs cert A fp).map fun _ => exT rd) ks) :
    exT rd t := by
  obtain ⟨fp, -, σ, ks, rfl, -, hK⟩ := hT
  have hw : walk σ (fn% «verify_keccak»).body = .ret (vkPre.flatMap (flEvs σ)) vkVs := by
    rw [vk_body, vkT_pre]; exact walk_flat σ vkVs vkPre vkPre_flat.1 (vkPre_disp σ)
  have hc : calls (vkPre.flatMap (flEvs σ)) = flatCalls vkPre σ := (flat_parts σ vkPre vkPre_flat.1).2.2.2.1
  obtain ⟨fn', hf', -, es, vs, hw', -, hes, -⟩ := id hv
  rw [find_vk, Option.some.injEq] at hf'
  subst hf'
  rw [hw, Out.ret.injEq] at hw'
  obtain ⟨rfl, rfl⟩ := hw'
  refine every_node_of_exact (Ts := (D.kidsA fs cert A fp).map fun _ => exT rd) find_vk hw
    (vk_pathExact rd σ _ _ hw hes) hv ?_ (fun T hT t hTt => ?_) (hc ▸ hK)
  · rw [hc, List.length_map, flatCalls, List.length_map, vkPre_callSF, VkData.kidsA, VkData.kids_length]
    decide
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hT
    exact hTt

/-- The plain rounds' frames: over the pack at most `139`, over the slot at most `195`. -/
theorem plain_fs : LeanVM.Guest.BytecodeLevel.fs (plainName 4) ≤ 139 ∧ LeanVM.Guest.BytecodeLevel.fs (plainName 6) ≤ 195 := by
  show LeanVM.Guest.BytecodeLevel.fs fn_idx% «keccak_plain_rounds__L4» ≤ 139 ∧
    LeanVM.Guest.BytecodeLevel.fs fn_idx% «keccak_plain_rounds__L6» ≤ 195
  rw [fs_idx (j := idx% «keccak_plain_rounds__L4») (by decide +kernel),
    fs_idx (j := idx% «keccak_plain_rounds__L6») (by decide +kernel)]
  decide +kernel

/-- **`verify_keccak` is complete, placed, within `vkBound` words at `BytecodeLevel.fs`, by a tree exact at
every node**, given the deployed certificates' facts: the frame runs fit their frames
(`BytecodeLevel.runsFit`), hold one value per cell (`BytecodeLevel.runsInj`), and a tail's frame is at most its
function's (`BytecodeLevel.fs_tailKey_le`). -/
theorem verify_keccak_completeAtBE_fs {κ : ℕ} (hκ : 11 ≤ κ)
    (hfit : Lift.RunsFit LeanVM.Guest.BytecodeLevel.fs LeanVM.Guest.BytecodeLevel.cert)
    (hri : ∀ f fn, coreProgram.find? f = some fn → ∀ p r rs p' r' rs',
      Atom.frameAddr p (r :: rs) ∈ Lift.blockAtoms fn.body →
      Atom.frameAddr p' (r' :: rs') ∈ Lift.blockAtoms fn.body →
      ∀ (k : ℕ) (hk : k < (r :: rs).length) (k' : ℕ) (hk' : k' < (r' :: rs').length),
        LeanVM.Guest.BytecodeLevel.cert f r + k = LeanVM.Guest.BytecodeLevel.cert f r' + k' → (r :: rs)[k] = (r' :: rs')[k'])
    (htk : ∀ f, LeanVM.Guest.BytecodeLevel.fs (tailKey f) ≤ LeanVM.Guest.BytecodeLevel.fs f) :
    VkCompleteAtBKE LeanVM.Guest.BytecodeLevel.fs LeanVM.Guest.BytecodeLevel.cert κ vkBound := by
  intro τ S chis cs es xs pt slices outv inv stream s' fsE curE rhoE wtsE zvE slE tbE hτ1 hτ2 hch hcs hes _
    hrun
  obtain ⟨D, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h, rfl, rfl, hsim⟩ :=
    vkData_of_run hτ1 hτ2 hch hcs hes hrun
  have hKP : ∀ first < 2, LeanVM.Guest.BytecodeLevel.fs (packLoopName first) ≤ 287 := fun first hf ↦ by
    interval_cases first
    · exact (packLoop_totalLeOn_fs _ (by simp [packLoopName])).2
    · exact (packLoop_totalLeOn_fs _ (by simp [packLoopName])).2
  have hKR : ∀ first < 2, LeanVM.Guest.BytecodeLevel.fs (remLoopName first) ≤ 67 := fun first hf ↦ by
    interval_cases first
    · exact (remLoop_totalLeOn_fs _ (by simp [remLoopName])).2
    · exact (remLoop_totalLeOn_fs _ (by simp [remLoopName])).2
  let A : VkAt := ⟨fsE, curE, rhoE, wtsE, zvE, slE, tbE, stream⟩
  have H := VkData.vk_completeAtDem h hfit hri hκ hKP hKR htk A
  have hB : LeanVM.Guest.BytecodeLevel.fs fn_idx% «verify_keccak» + D.vkSizes.sum +
      (D.Bs LeanVM.Guest.BytecodeLevel.fs 287 67).sum ≤ vkBound := by
    have hw := vkWords_le hτ1 hτ2
    unfold vkBufW vkKidsW vkLayerW at hw
    have hl0 := Nat.mul_le_mul_left (D.nm + 1) vkLoop_fs
    obtain ⟨hL1, hL0⟩ := layer_fs
    obtain ⟨hp4, hp6⟩ := plain_fs
    have hP0 := hKP 0 (by norm_num)
    have hP1 := hKP 1 (by norm_num)
    have hR0 := hKR 0 (by norm_num)
    have hR1 := hKR 1 (by norm_num)
    have hBs : (D.Bs LeanVM.Guest.BytecodeLevel.fs 287 67).sum = layerWords LeanVM.Guest.BytecodeLevel.fs 1 D.ny 287 67 +
        11 * layerWords LeanVM.Guest.BytecodeLevel.fs 0 D.ny 287 67 + (LeanVM.Guest.BytecodeLevel.fs (plainName 4) +
        ((D.nm + 1) * LeanVM.Guest.BytecodeLevel.fs fn_idx% «verify_keccak_loop0» + LeanVM.Guest.BytecodeLevel.fs (plainName 6))) := by
      simp only [VkData.Bs, List.cons_append, List.sum_cons, List.sum_append, List.sum_replicate,
        List.sum_nil, smul_eq_mul]
      ring
    have hS : D.vkSizes.sum = 5 * D.ny + 316 := by
      simp only [VkData.vkSizes, List.sum_cons, List.sum_nil]; omega
    rw [hBs, hS]
    unfold layerWords vkBound
    simp only [layerName, packLoopName, remLoopName] at hP0 hP1 hR0 hR1 ⊢
    generalize (D.nm + 1) * LeanVM.Guest.BytecodeLevel.fs fn_idx% «verify_keccak_loop0» = X at hl0 ⊢
    have hny : D.ny = D.τ - 3 := rfl
    have hnm : D.nm = D.τ - 4 := rfl
    rw [hny]
    rw [hnm] at hl0
    omega
  intro fp
  obtain ⟨n, Lown, rets, Lout, Ldem, hn, ⟨⟨L₂, rfl⟩, rfl, rfl⟩, hw, hd, hr⟩ := H fp
  refine ⟨n, L₂ ++ Lown, _, D.Lret LeanVM.Guest.BytecodeLevel.cert fp, hn.trans hB, ⟨_, rfl, ?_⟩,
    by simpa only [List.append_assoc] using hw, by simpa only [List.append_assoc] using hd,
    fun rd hl hm ↦ relAtInT_conv (hr rd hl (by simpa only [List.append_assoc, List.append_nil, VkData.linA] using hm)) ?_
      (fun i hi ↦ regionL_left hi) (fun t hv hT ↦ vk_node_exT hv hT)⟩
  · simp [VkData.Lret, hsim.perm]
  · funext i
    simp only [Main.RegionL, VkData.linA, List.not_mem_nil, false_and, exists_false, or_false, eq_iff_iff]
    exact Iff.rfl

end
end LeanVM.Guest.Functions.VerifySub
