/-
  LeanVM.Guest.B1.KeccakGkr.VkHolds

  `verify_keccak`'s core IR computes its meaning: the sections of `vkT`, composed by `vk_runsTo`.
-/

module

import LeanVM.Guest.B1.KeccakGkr.VkChecks
import LeanVM.Guest.B1.KeccakGkr.VkIn
import LeanVM.Guest.B1.KeccakGkr.VkBody
import LeanVM.Guest.B1.KeccakGkr.VkChain
import LeanVM.Guest.B1.KeccakGkr.VkFirst
import LeanVM.Guest.B1.KeccakGkr.VkHead
import LeanVM.Guest.B1.KeccakGkr.VkSpec
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_keccak
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.B1.KeccakGkr.VkT
public import LeanVM.Guest.B1.KeccakGkr.Interface
import LeanVM.Guest.B1.KeccakGkr.LayerHolds
import LeanVM.Guest.B1.KeccakGkr.Lib
import LeanVM.Guest.B1.KeccakGkr.PackChain
import LeanVM.Guest.B1.Common.Find
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.IntervalCases

/-!
# `verify_keccak`, assembled

The body is `vkT` (`vk_body`); its sections (`vkHeadT_holds`, `vkWordT_holds`, `vkFirstT_holds`,
`vkStepsT_holds`, `vkTail_holds`) give the sponge runs, the reads and the input opening's check,
and `vk_runsTo` composes them into `verifyKeccak`'s run.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr

@[expose] public section

theorem find_vk : coreProgram.find? fn_idx% «verify_keccak» = some fn% «verify_keccak» :=
  coreProgram_find?_at (j := idx% «verify_keccak») rfl

/-- The first claim's weights on lane `0`: its word table's lane `0` and piece. -/
theorem keccakFirstClaim_weights (inst wp outs : List E) {z : ℕ} (hz : z < 64) :
    (keccakFirstClaim inst wp outs).weights.getD z 0 =
      (eqKernel wp).getD 0 0 * eOfNat (2 ^ z) +
        (eqKernel wp).getD (25 + z / 16) 0 * eOfNat (2 ^ (z % 16)) := by
  have hp : 16 * keccakPieces = 144 := rfl
  simp only [keccakFirstClaim]
  rw [List.getD_eq_getElem _ _ (by simp [keccakBits]; omega), List.getElem_map, List.getElem_range,
    Nat.div_eq_of_lt hz, Nat.mod_eq_of_lt hz, hp]
  simp only [show z < 144 by omega, ↓reduceIte]

/-- **`verify_keccak`** on a reader where `keccak_layer` has its meaning. -/
theorem verify_keccak_holds_of (rd : Reader) (hK : keccak_layer_Spec rd) :
    verify_keccak_Spec rd := by
  intro args rets hrel
  obtain ⟨σ, hpar, hb⟩ := (rel_iff_sem find_vk args rets).mp hrel
  rw [show (fn% «verify_keccak»).params = [.n (val% «verify_keccak» "fs0@1"),
      .n (val% «verify_keccak» "fs1@1"), .n (val% «verify_keccak» "fs2@1"),
      .n (val% «verify_keccak» "fs3@1"), .n (val% «verify_keccak» "fs4@1"),
      .n (val% «verify_keccak» "cursor@1"), .n (val% «verify_keccak» "tau_g"),
      .n (val% «verify_keccak» "chi"), .n (val% «verify_keccak» "output_words"),
      .n (val% «verify_keccak» "in_point"), .n (val% «verify_keccak» "slices"),
      .n (val% «verify_keccak» "tabs"), .n (val% «verify_keccak» "stream")] from rfl] at hpar
  simp only [List.map_cons, List.map_nil] at hpar
  subst hpar
  simp only [MeaningVerifyKeccak]
  intro htabs τ chis outs hτ1 hτ2 htg hchiL hchi houtsL hol
  rw [show Fn.body fn% «verify_keccak» = vkT from vk_body, vkT] at hb
  simp only [List.append_assoc] at hb
  rw [holdsList_append, holdsList_append, holdsList_append, holdsList_append] at hb
  -- the head and the output word's coordinates
  obtain ⟨hcap0, h17, h33, h47, hb⟩ := vkHeadT_holds hτ1 hτ2 htg hb
  obtain ⟨wp, hwpL, hwpR, hsq, hb⟩ := vkWordT_holds hb
  -- the first claim
  obtain ⟨hcr1, hw62, hb⟩ := vkFirstT_holds hτ1 hchiL hchi hwpL hwpR houtsL hol hb
  -- the layers
  obtain ⟨xsL, c', hxsL, hrunL, hcr', hcur25, hb⟩ := vkStepsT_holds hτ1 hτ2 h17 h33 h47 hcr1
    (L := fun w ↦ (eqKernel wp).getD w 0) (fun w hw v hv ↦ loadHolds_unique hv (hw62 w hw))
    (fun z hz ↦ keccakFirstClaim_weights _ _ _ hz) hK htabs hb
  -- the inputs and their check
  obtain ⟨mI, mS, low, slot, slices, valL, valI, s5, s6, hmIL, hmSL, hslL, hI, hS, hfin, hR, hIP,
    hSL, hpend, hret⟩ := vkTail_holds hτ1 hτ2 htg h17 hcr' hb
  have h1 : (⟨[σ (.n 0), σ (.n 1), σ (.n 2), σ (.n 3), σ (.n 4)], []⟩ : Fs).squeezeN
      keccakOutputWordBits = (wp, ⟨(cap5 (val% «verify_keccak» "nxt[8]@6")).map σ, []⟩) := by
    rw [← hcap0]; exact hsq
  have hrun := vk_runsTo (chis.take τ) outs h1 hrunL hmIL hI hmSL hS hslL hfin
  have hlowL : low.length = 4 := by
    have := plainRun_length mI c'.value ⟨(cap5 (val% «verify_keccak» "fs0@25")).map σ, []⟩
    rw [hI, hmIL] at this; exact this
  have hslotL : slot.length = keccakLaneBits := by
    have := plainRun_length mS valL s5
    rw [hS, hmSL] at this; exact this
  have hlen : (xsL ++ mI.flatMap (fun m ↦ [m.1, m.2]) ++ mS.flatMap (fun m ↦ [m.1, m.2]) ++
      slices).length = xsL.length + (8 + 10 + 64) := by
    simp only [List.length_append, flatMap_pairs_length, hmIL, hmSL, hslL, keccakLaneBits]
  refine ⟨_, _, slices, _, ?_, hrun, hpend, hIP, hSL, ?_, hslL, ?_⟩
  · rw [List.append_assoc, List.append_assoc, readsAt_append]
    refine ⟨hxsL, ?_⟩
    rw [← hcur25]
    simpa only [List.append_assoc] using hR
  · simp only [List.length_append, hlowL, hcr'.2.1, hslotL, keccakLaneBits]
    omega
  · rw [hlen, pow_add, ← mul_assoc, ← hcur25]
    exact hret.symm

/-- **`verify_keccak`**: its core IR computes its meaning on a memory image. -/
theorem verify_keccak_holds {κ : ℕ} (hκ : κ ≤ 32) (hκ' : winTabBits ≤ κ) (L : MemoryImage κ) :
    verify_keccak_Spec L.read :=
  verify_keccak_holds_of L.read (keccak_layer_holds hκ hκ' L)

end
end LeanVM.Guest.B1.VerifySub
