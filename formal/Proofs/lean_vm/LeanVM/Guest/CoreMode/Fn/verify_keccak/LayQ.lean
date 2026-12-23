/-
  LeanVM.Guest.CoreMode.Fn.verify_keccak.LayQ

  `keccak_layer`'s cursor in the proof stream (`LayQ`) at every honest instance, from `verify_keccak`'s (`VkQ`).
-/

module

public import LeanVM.Guest.CoreMode.Fn.keccak_layer.ResStL
import LeanVM.Guest.CoreMode.Fn.keccak_layer.ResStP
import LeanVM.Guest.B2C.Cells
public import LeanVM.Guest.CoreMode.Fn.verify_keccak.ResSt
import LeanVM.Guest.CoreMode.Fn.verify_keccak.Sound
import LeanVM.Guest.CoreMode.Gen.TermCallers
import LeanVM.Guest.CoreMode.Fam.MonoChain
import LeanVM.Guest.CoreMode.Fam.RefAll
import LeanVM.Guest.B1.KeccakGkr.LayerCLift1
import LeanVM.Guest.EndExecW
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.keccak_layer__L
import LeanVM.Guest.Data.ValNames.verify_keccak
import Mathlib.Tactic.IntervalCases

/-!
# The layers' cursors

`layQ_step`: a layer's only caller is `verify_keccak` (`Res.termCallers_all`), which calls a layer only at one of its
twelve steps' sites (`vk_layer_sites`): step `s` passes the cursor `p + 1 + s·(83 + 2y)` words into its stream, its
stream and its pack rounds' words `g^(y / 8)`, `g^(y % 8)`, `y = τ - 3 < 32` (`vk_layer_cur`), with room for the layer's
`83 + 2y` words (`VkQ`). `layQAll_of`: `LayQ` at every honest instance, given `VkQAll`.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.B1
open LeanVM.Guest.B1.VerifySub
open LeanVM.Protocol.Verifier (gen)

public section

/-- **`verify_keccak` calls a layer only at its steps' sites.** -/
theorem vk_layer_sites : Res.sitesB (fun g args _ ↦ (g != fn_idx% «keccak_layer__L0» && g != fn_idx% «keccak_layer__L1») ||
    (List.range 12).any fun s ↦ args == (vkLayerArgs.getD s ([], 0)).1) (coreOf fn_idx% «verify_keccak»).body = true := by
  native_decide

/-- Each step's arguments: its cursor, the pack rounds' words, its stream. -/
theorem vkLayerArgs_facts : (List.range 12).all (fun s ↦
    let a := (vkLayerArgs.getD s ([], 0)).1
    (a[3]? == some (.n (vkLayer.getD s (0, 0, 0, 0)).2.2.1)) && (a[5]? == some (.n 27)) && (a[6]? == some (.n 41)) &&
      (a[10]? == some (.n (val% «verify_keccak» "stream")))) = true := by native_decide

variable {r : Ref}

/-- **A layer's cursor passes down from `verify_keccak`.** -/
theorem layQ_step (hr : r.Ok) (hQ : VkQAll) :
    Res.KidStep coreProgram r.img.read B2C.H (honestInsts coreProgram B2C.fs B2C.H r.hdr r.T) LayQ := by
  intro I hI fI σI bufsI kidsI hIt fnI hfI es vs hw hh i c J hci hJS hk _ _ hname hval hph _
    f σ bufs kids hJt first hfirst hfL
  have hct : c.taken = true := by
    cases h : c.taken
    · obtain ⟨g', σ', h'⟩ := hph h
      rw [hJt] at h'; cases h'
    · rfl
  have hJv := hval hct
  rw [hJt] at hJv
  obtain ⟨fn, hfn, hpar, -⟩ := hJv
  have hcf : c.f = f := by rw [← hname, hJt]; rfl
  have hc : c ∈ calls es := List.mem_of_getElem? hci
  obtain ⟨fL, hfL', -, hpL⟩ := layer_fn hfirst
  rw [hfL] at hfn
  obtain rfl : fn = fL := Option.some.inj (hfn.symm.trans hfL')
  rw [hpL] at hpar
  have hfl : f = fn_idx% «keccak_layer__L0» ∨ f = fn_idx% «keccak_layer__L1» := by
    rw [hfL]; interval_cases first
    · exact .inl rfl
    · exact .inr rfl
  -- the caller is `verify_keccak`
  have hmem : (f, fn_idx% «verify_keccak») ∈ Res.termCallers := by rcases hfl with rfl | rfl <;> native_decide
  have hcal := List.all_eq_true.mp (Res.calls_sites (Res.termCallers_all fnI (List.mem_of_find?_eq_some hfI)) hw c hc)
    _ hmem
  have hnI := Program.id_of_find? hfI
  rw [hcf] at hcal
  simp only [bne_self_eq_false, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcal
  have hvk : fI = fn_idx% «verify_keccak» := by
    rcases hcal with h | ⟨h, hl⟩
    · rw [← hnI, h]
    · exfalso
      have hff : fI = f := hnI.symm.trans h
      rw [hff, hfL] at hfI
      obtain ⟨_, _, _, _, hfi2, hci2, _⟩ := B2C.fn_of_idx (layIdx_eq hfirst)
      have e : fnI = coreOf (layIdx first) := by rw [hci2]; exact Option.some.inj (hfI.symm.trans hfi2)
      rw [e, (layIdx_facts hfirst).2.2] at hl
      exact absurd hl (by native_decide)
  subst hvk
  obtain ⟨i', hji, hi', -, hfi, hci', -⟩ := B2C.fn_of_idx vk_idx
  obtain rfl : fnI = coreOf fn_idx% «verify_keccak» := by rw [hci']; exact Option.some.inj (hfI.symm.trans hfi)
  -- its site: step `s`
  have hs := Res.calls_sites vk_layer_sites hw c hc
  rw [hcf] at hs
  have hnot : (f != fn_idx% «keccak_layer__L0» && f != fn_idx% «keccak_layer__L1») = false := by
    rcases hfl with rfl | rfl <;> native_decide
  rw [hnot, Bool.false_or, List.any_eq_true] at hs
  obtain ⟨s, hs12, hargs⟩ := hs
  rw [List.mem_range] at hs12
  rw [beq_iff_eq] at hargs
  have hf := List.all_eq_true.mp vkLayerArgs_facts s (List.mem_range.mpr hs12)
  simp only [Bool.and_eq_true, beq_iff_eq] at hf
  obtain ⟨⟨⟨a3, a5⟩, a6⟩, a10⟩ := hf
  rw [hargs] at hpar
  have g3 := params_get hpar (k := 3) (by native_decide) (by rw [List.getElem?_map, a3]; rfl)
  have g5 := params_get hpar (k := 5) (by native_decide) (by rw [List.getElem?_map, a5]; rfl)
  have g6 := params_get hpar (k := 6) (by native_decide) (by rw [List.getElem?_map, a6]; rfl)
  have g10 := params_get hpar (k := 10) (by native_decide) (by rw [List.getElem?_map, a10]; rfl)
  -- `verify_keccak`'s layers' cursors
  obtain ⟨p, τ, h9, h28, hroom, e28, e42, hcur⟩ := vk_layer_cur hQ hr hI hIt
  have hk8 : krStep = 8 := rfl
  refine ⟨p + 1 + s * (83 + 2 * (τ - 3)), τ - 3, ?_, by omega, by rw [g5, e28, hk8], by rw [g6, e42, hk8], ?_⟩
  · show σ (.n 3) = σ (.n 10) * _
    rw [g3, g10, hcur s hs12]
  · simp only [vkWords, CoreMode.vkTail] at hroom
    interval_cases s <;> omega

/-- **`LayQ` at every honest instance**, given `VkQ` at `verify_keccak`'s. -/
theorem layQAll_of (hQ : VkQAll) : LayQAll := by
  intro r hr
  refine insts_all hr (layQ_step hr hQ) fun J hm ↦ ?_
  intro f σ bufs kids hJt first hfirst hfL
  have hn := hm _ _ _ _ hJt
  subst hn
  interval_cases first <;> exact absurd hfL (by native_decide)

end

end LeanVM.Guest.EndExec
