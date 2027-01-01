/-
  LeanVM.Guest.B1.KeccakGkr.VkCWE

  `verify_keccak` complete, placed, within its bound, by a tree exact at every node (`VkCompleteAtBKE`).
-/

module

public import LeanVM.Guest.B1.KeccakGkr.VkCW
public import LeanVM.Guest.B1.KeccakGkr.VkCV
import LeanVM.Guest.B1.KeccakGkr.VkBody
import LeanVM.Guest.B1.KeccakGkr.VkHoldsOf
public import LeanVM.Guest.B1.KeccakGkr.FlatGBE
import Mathlib.Tactic.IntervalCases
public import LeanVM.Core.Memory.Atoms
import LeanVM.Guest.ValRef
import LeanVM.Guest.LitRef
import LeanVM.Guest.Data.ValNames.«verify_keccak»

/-!
# `verify_keccak`, exact

`verify_keccak_completeAtBE_fs`: `VkCompleteAtBKE` at `Deployed.fs`, any cells `cert` and `vkBound`. An
accepting run is a `VkData`'s (`vkData_of_run`); `vk_completeAtDem` places `verify_keccak` on it,
returning the slices' last run (`D.Lret`) and its callees' layouts, which it keeps as its own words;
its node is exact (`vk_node_exT`: its paths are, `vk_pathExact`, given `committed`'s top limb, and its callees' trees
are); its words are within `vkBound` (`vkWords_le`).
-/

namespace LeanVM.Guest.B1.VerifySub

set_option guest.valFn "verify_keccak"

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.Count
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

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
      t = .node fn_idx% «verify_keccak» σ D.vkSizes ks ∧ vkTopA.Exact rd σ ∧
        KidsT (flatCalls vkPre σ) ((D.kidsA fs cert A fp).map fun _ => exT rd) ks) :
    exT rd t := by
  obtain ⟨fp, -, σ, ks, rfl, htop, hK⟩ := hT
  have hw : walk σ (fn% «verify_keccak»).body = .ret (vkPre.flatMap (flEvs σ)) vkVs := by
    rw [vk_body, vkT_pre]; exact walk_flat σ vkVs vkPre vkPre_flat.1 (vkPre_disp σ)
  have hc : calls (vkPre.flatMap (flEvs σ)) = flatCalls vkPre σ := (flat_parts σ vkPre vkPre_flat.1).2.2.2.1
  obtain ⟨fn', hf', -, es, vs, hw', -, hes, -⟩ := id hv
  rw [find_vk, Option.some.injEq] at hf'
  subst hf'
  rw [hw, Out.ret.injEq] at hw'
  obtain ⟨rfl, rfl⟩ := hw'
  refine every_node_of_exact (Ts := (D.kidsA fs cert A fp).map fun _ => exT rd) find_vk hw
    (vk_pathExact rd σ _ _ hw hes htop) hv ?_ (fun T hT t hTt => ?_) (hc ▸ hK)
  · rw [hc, List.length_map, flatCalls, List.length_map, vkPre_callSF, VkData.kidsA, VkData.kids_length]
    decide
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hT
    exact hTt

/-- The plain rounds' frames, over the pack and over the slot. -/
theorem plain_fs : LeanVM.Guest.Deployed.fs (plainName 4) ≤ lit% vkPlain4W ∧
    LeanVM.Guest.Deployed.fs (plainName 6) ≤ lit% vkPlain6W := by
  show LeanVM.Guest.Deployed.fs fn_idx% «keccak_plain_rounds__L4» ≤ lit% vkPlain4W ∧
    LeanVM.Guest.Deployed.fs fn_idx% «keccak_plain_rounds__L6» ≤ lit% vkPlain6W
  rw [fs_idx (j := idx% «keccak_plain_rounds__L4») (by decide +kernel),
    fs_idx (j := idx% «keccak_plain_rounds__L6») (by decide +kernel)]
  decide +kernel

/-- **`verify_keccak` is complete, placed, within `vkBound` words at `Deployed.fs`, by a tree exact at
every node**, given the cells' facts: the frame runs fit their frames
(`Lift.RunsFit`), hold one value per cell (`RunsInj`), and a tail's frame is at most its
function's (`Deployed.fs_tailKey_le`). -/
theorem verify_keccak_completeAtBE_fs {κ : ℕ}
    (hfit : Lift.RunsFit LeanVM.Guest.Deployed.fs cert)
    (hri : ∀ f fn, coreProgram.find? f = some fn → ∀ p r rs p' r' rs',
      Atom.frameAddr p (r :: rs) ∈ blockAtoms fn.body →
      Atom.frameAddr p' (r' :: rs') ∈ blockAtoms fn.body →
      ∀ (k : ℕ) (hk : k < (r :: rs).length) (k' : ℕ) (hk' : k' < (r' :: rs').length),
        cert f r + k = cert f r' + k' → (r :: rs)[k] = (r' :: rs')[k'])
    (htk : ∀ f, LeanVM.Guest.Deployed.fs (tailKey f) ≤ LeanVM.Guest.Deployed.fs f) :
    VkCompleteAtBKE LeanVM.Guest.Deployed.fs cert κ vkBound := by
  intro τ S chis cs es xs pt slices outv inv stream s' fsE curE rhoE wtsE zvE slE hτ1 hτ2 hch hcs hes _
    hrun
  obtain ⟨D, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h, rfl, rfl, hsim⟩ :=
    vkData_of_run hτ1 hτ2 hch hcs hes hrun
  have hKP : ∀ first < 2, LeanVM.Guest.Deployed.fs (packLoopName first) ≤ lit% vkPackW := fun first hf ↦ by
    interval_cases first
    · exact (packLoop_totalLeOn_fs _ (by simp [packLoopName])).2
    · exact (packLoop_totalLeOn_fs _ (by simp [packLoopName])).2
  have hKR : ∀ first < 2, LeanVM.Guest.Deployed.fs (remLoopName first) ≤ lit% vkRemW := fun first hf ↦ by
    interval_cases first
    · exact (remLoop_totalLeOn_fs _ (by simp [remLoopName])).2
    · exact (remLoop_totalLeOn_fs _ (by simp [remLoopName])).2
  let A : VkAt := ⟨fsE, curE, rhoE, wtsE, zvE, slE, stream⟩
  have H := VkData.vk_completeAtDem (κ := κ) h hfit hri hKP hKR htk A
  have hB : LeanVM.Guest.Deployed.fs fn_idx% «verify_keccak» + D.vkSizes.sum +
      (D.Bs LeanVM.Guest.Deployed.fs (lit% vkPackW) (lit% vkRemW)).sum ≤ vkBound := by
    have hw := vkWords_le hτ1 hτ2
    unfold vkBufW vkKidsW vkLayerW at hw
    have hl0 := Nat.mul_le_mul_left (D.nm + 1) vkLoop_fs
    obtain ⟨hL1, hL0⟩ := layer_fs
    obtain ⟨hp4, hp6⟩ := plain_fs
    have hP0 := hKP 0 (by norm_num)
    have hP1 := hKP 1 (by norm_num)
    have hR0 := hKR 0 (by norm_num)
    have hR1 := hKR 1 (by norm_num)
    have hBs : (D.Bs LeanVM.Guest.Deployed.fs (lit% vkPackW) (lit% vkRemW)).sum =
        layerWords LeanVM.Guest.Deployed.fs 1 D.ny (lit% vkPackW) (lit% vkRemW) +
        11 * layerWords LeanVM.Guest.Deployed.fs 0 D.ny (lit% vkPackW) (lit% vkRemW) + (LeanVM.Guest.Deployed.fs (plainName 4) +
        ((D.nm + 1) * LeanVM.Guest.Deployed.fs fn_idx% «verify_keccak_loop0» + LeanVM.Guest.Deployed.fs
            (plainName 6))) := by
      simp only [VkData.Bs, List.cons_append, List.sum_cons, List.sum_append, List.sum_replicate,
        List.sum_nil, smul_eq_mul]
      ring
    have hS : D.vkSizes.sum = 5 * D.ny + 316 := by
      simp only [VkData.vkSizes, List.sum_cons, List.sum_nil]; omega
    rw [hBs, hS]
    unfold layerWords vkBound
    simp only [layerName, packLoopName, remLoopName] at hP0 hP1 hR0 hR1 ⊢
    generalize (D.nm + 1) * LeanVM.Guest.Deployed.fs fn_idx% «verify_keccak_loop0» = X at hl0 ⊢
    have hny : D.ny = D.τ - 3 := rfl
    have hnm : D.nm = D.τ - 4 := rfl
    rw [hny]
    rw [hnm] at hl0
    omega
  intro fp
  obtain ⟨n, Lown, rets, Lout, Ldem, hn, ⟨⟨L₂, rfl⟩, rfl, rfl⟩, hw, hd, hr⟩ := H fp
  refine ⟨n, L₂ ++ Lown, _, D.Lret cert fp, hn.trans hB, ⟨fp + cert fn_idx% «verify_keccak» (.n (slP v% "slice" 15)),
      by rw [← hsim.squeeze], ?_⟩, ?_, ?_, ?_⟩
  · simp [VkData.Lret, hsim.perm, Fs.squeeze]
  · simpa only [List.append_assoc] using hw
  · simpa only [List.append_assoc] using hd
  refine fun rd hl hm ↦ relAtInT_conv
    (hr rd hl (by simpa only [List.append_assoc, List.append_nil, VkData.linA] using hm)) ?_
    (fun i hi ↦ regionL_left hi) (fun t hv hT ↦ vk_node_exT hv hT)
  · funext i
    simp only [Main.RegionL, VkData.linA, List.not_mem_nil, false_and, exists_false, or_false, eq_iff_iff]
    exact Iff.rfl

end
end LeanVM.Guest.B1.VerifySub
