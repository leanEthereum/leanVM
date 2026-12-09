/-
  LeanVM.Guest.CoreMode.Fn.verify_sub.Calls

  What `verify_sub` hands its callees `verify_tables`, `verify_shift` and `verify_keccak`, carried to
  their honest instances (`VtQAll`, `VtPQAll`, `VshQAll`, `VkQAll`).
-/

module

public import LeanVM.Guest.CoreMode.Fn.verify_sub.ResVs
public import LeanVM.Guest.CoreMode.Fn.verify_tables.ExpQv
public import LeanVM.Guest.CoreMode.Fn.verify_shift.ResSt
import LeanVM.Guest.CoreMode.Fam.MonoChain
import LeanVM.Guest.CoreMode.Fam.RefAll
import LeanVM.Guest.CoreMode.Gen.TermCallers
import LeanVM.Guest.B1.Shift.Placed
import LeanVM.Guest.B1.KeccakGkr.VkHoldsOf
import LeanVM.Guest.B1.VerifySub.NodePops
import LeanVM.Guest.B1.VerifySub.Body
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_sub
import LeanVM.Guest.Data.ValNames.verify_shift
import LeanVM.Guest.Data.ValNames.verify_keccak
import LeanVM.Guest.Data.ValNames.verify_tables
import LeanVM.Guest.EndExecW
import Clean.Circuit.Basic

/-!
# `verify_sub`'s callees' instances

Each callee's only caller is `verify_sub` (`Res.termCallers_all`), at one site (`vs_vt_sites`,
`vs_vsh_sites`, `vs_vk_sites`), and `verify_sub`'s values at its honest instance (`vs_valsI`) give
what the callee's instance needs of its arguments: `verify_tables`' cursor `cursor@2` with room for
its reads and its table sumcheck's depth, returned by it (`VtQ`), and its precondition (`VtPQ`);
`verify_shift`'s and `verify_keccak`'s `tau_keccak_g` (`VshQ`, `VkQ`), and `verify_keccak`'s
cursor `cursor@4` with room for its reads (`VkQ`).
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.B1
open LeanVM.Protocol.Verifier (gen)

public section

/-- **`verify_sub` calls `verify_tables` at one site.** -/
theorem vs_vt_sites :
    Res.sitesB (fun f args rets ↦ f != fn_idx% «verify_tables» ||
      (args == [341, 342, 0, 1, 193, 192, 49, 14, 4, 290, 336, 6, 344, 345, 343, 382, 380, 13].map V.n &&
        rets == [383, 384, 385, 386, 387, 388].map V.n)) VerifySub.vsT = true := by
  decide +kernel

/-- **`verify_sub` calls `verify_shift` at one site.** -/
theorem vs_vsh_sites :
    Res.sitesB (fun f args _ ↦ f != fn_idx% «verify_shift» ||
      args == [383, 384, 389, 344, 395, 392, 393, 397].map V.n) VerifySub.vsT = true := by
  decide +kernel

/-- **`verify_sub` calls `verify_keccak` at one site.** -/
theorem vs_vk_sites :
    Res.sitesB (fun f args _ ↦ f != fn_idx% «verify_keccak» ||
      args == [398, 399, 389, 392, 393, 400, 401, 390, 391, 403, 13].map V.n) VerifySub.vsT = true := by
  decide +kernel

theorem vk_params' : (fn% «verify_keccak»).params = (List.range 11).map V.n := by decide +kernel

theorem vsh_params' : (fn% «verify_shift»).params = (List.range 8).map V.n := by decide +kernel

theorem vt_loop_false : (fn% «verify_tables»).loop = false := by decide +kernel

theorem vsh_loop_false : (fn% «verify_shift»).loop = false := by decide +kernel

theorem vk_loop_false : (fn% «verify_keccak»).loop = false := by decide +kernel

/-! ## `verify_tables` -/

variable {r : Ref}

/-- **`verify_tables`' cursor and depth pass down from `verify_sub`.** -/
theorem vtQ_step (hr : r.Ok) :
    Res.KidStep coreProgram r.rdT B2C.H (honestInsts coreProgram B2C.fs B2C.H r.hdr r.T) VtQ := by
  intro I hI fI σI bufsI kidsI hIt fnI hfI es vs hw hh i c J hci hJS hk _ _ hname hval hph _
    σ bufs kids hJt
  have hct : c.taken = true := by
    cases h : c.taken
    · obtain ⟨g', σ', h'⟩ := hph h
      rw [hJt] at h'; cases h'
    · rfl
  have hJv := hval hct
  rw [hJt] at hJv
  have hcf : c.f = fn_idx% «verify_tables» := by rw [← hname, hJt]; rfl
  have hc : c ∈ calls es := List.mem_of_getElem? hci
  have hfs : ∀ f', 1 ≤ B2C.fs f' := Res.fs_pos
  -- the callee's body
  obtain ⟨hpar, hbJ⟩ := Res.holds_of_valid hfs hJv VerifySub.find_vt
  obtain ⟨hJ, hrJ⟩ := vt_holds (fun _ _ _ h ↦ Res.KidRel.rel h) VerifySub.find_vt hbJ
  -- the caller is `verify_sub`
  have hcal := List.all_eq_true.mp (Res.calls_sites (Res.termCallers_all fnI (List.mem_of_find?_eq_some hfI))
    hw c hc) (fn_idx% «verify_tables», fn_idx% «verify_sub») (by decide)
  have hnI := Program.id_of_find? hfI
  rw [hcf] at hcal
  simp only [bne_self_eq_false, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcal
  have hvs : fI = fn_idx% «verify_sub» := by
    rcases hcal with h | ⟨h, hl⟩
    · rw [← hnI, h]
    · exfalso
      rw [hnI] at h
      subst h
      obtain rfl : fnI = fn% «verify_tables» := Option.some.inj (hfI.symm.trans VerifySub.find_vt)
      rw [vt_loop_false] at hl; cases hl
  subst hvs
  obtain rfl : fnI = fn% «verify_sub» := Option.some.inj (hfI.symm.trans VerifySub.find_vs)
  -- its call of `verify_tables`
  have hs := Res.calls_sites (show Res.sitesB _ (fn% «verify_sub»).body = true by
    rw [VerifySub.vs_body]; exact vs_vt_sites) hw c hc
  rw [hcf] at hs
  simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hs
  obtain ⟨ha, hrt⟩ := hs
  rw [ha, vt_params] at hpar
  have e1 := params_get hpar (k := 1) (by decide) rfl
  have e17 := params_get hpar (k := 17) (by decide) rfl
  rw [hrt] at hrJ
  have e2 : σ (.n (val% «verify_tables» "s86#0[2]")) = σI (.n 385) := by
    have := congrArg (·[2]?) hrJ
    simpa [Tables.vtRets] using this
  have hz := hJ.atomAt 4966 (.copy (.n (val% «verify_tables» "s86#0[2]")) (.n (val% «verify_tables» "g_zc_n")))
    (by decide +kernel)
  simp only [Atom.Holds] at hz
  -- `verify_sub`'s values
  obtain ⟨W⟩ := vs_valsI hr hI hIt
  have := W.hnd
  have := W.hd34
  refine ⟨W.gG, W.n, ?_, ?_, by omega, W.hroomT⟩
  · rw [e1, e17]; exact W.hc2
  · rw [← hz, e2]; exact W.hzc

/-- **`verify_tables`' cursor and depth at every honest instance.** -/
theorem vtQ_all : VtQAll := fun _ hr ↦ by
  refine hr.instsAllT (vtQ_step hr) fun J hm ↦ ?_
  intro σ bufs kids hJt
  have hn := hm _ _ _ _ hJt
  exact absurd hn (by decide)

/-- **`verify_tables`' precondition passes down from `verify_sub`.** -/
theorem vtPQ_step (hr : r.Ok) :
    Res.KidStep coreProgram r.rdT B2C.H (honestInsts coreProgram B2C.fs B2C.H r.hdr r.T) (VtPQ r) := by
  intro I hI fI σI bufsI kidsI hIt fnI hfI es vs hw hh i c J hci hJS hk _ _ hname hval hph _
    σ bufs kids hJt
  obtain ⟨fn, hfn, hpar⟩ := kid_fn hJt hval hph
  have hcf : c.f = fn_idx% «verify_tables» := by rw [← hname, hJt]; rfl
  have hc : c ∈ calls es := List.mem_of_getElem? hci
  have hcal := List.all_eq_true.mp (Res.calls_sites (Res.termCallers_all fnI (List.mem_of_find?_eq_some hfI))
    hw c hc) (fn_idx% «verify_tables», fn_idx% «verify_sub») (by decide)
  have hnI := Program.id_of_find? hfI
  rw [hcf] at hcal
  simp only [bne_self_eq_false, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcal
  have hvs : fI = fn_idx% «verify_sub» := by
    rcases hcal with h | ⟨h, hl⟩
    · rw [← hnI, h]
    · exfalso
      rw [hnI] at h
      subst h
      obtain rfl : fnI = fn% «verify_tables» := Option.some.inj (hfI.symm.trans VerifySub.find_vt)
      rw [vt_loop_false] at hl; cases hl
  subst hvs
  obtain rfl : fnI = fn% «verify_sub» := Option.some.inj (hfI.symm.trans VerifySub.find_vs)
  obtain rfl : fn = fn% «verify_tables» := Option.some.inj (hfn.symm.trans VerifySub.find_vt)
  have hs := Res.calls_sites (show Res.sitesB _ (fn% «verify_sub»).body = true by
    rw [VerifySub.vs_body]; exact vs_vt_sites) hw c hc
  rw [hcf] at hs
  simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hs
  rw [hs.1, vt_params, List.map_map, List.map_map] at hpar
  obtain ⟨W⟩ := vs_valsI hr hI hIt
  obtain ⟨pi, lm, w, p, v, h⟩ := W.hTP
  refine ⟨pi, lm, w, p, v, ?_⟩
  have e : (List.range 18).map (fun k ↦ σ (.n k)) =
      [341, 342, 0, 1, 193, 192, 49, 14, 4, 290, 336, 6, 344, 345, 343, 382, 380, 13].map fun i ↦ σI (.n i) := by
    simpa [Function.comp_def] using hpar
  rw [e]
  exact h

/-- **`verify_tables`' precondition at every honest instance.** -/
theorem vtPQ_all : VtPQAll := fun _ hr ↦ by
  refine hr.instsAllT (vtPQ_step hr) fun J hm ↦ ?_
  intro σ bufs kids hJt
  have hn := hm _ _ _ _ hJt
  exact absurd hn (by decide)

/-! ## `verify_shift` -/

/-- **`verify_shift`'s table height passes down from `verify_sub`.** -/
theorem vshQ_step (hr : r.Ok) :
    Res.KidStep coreProgram r.rdT B2C.H (honestInsts coreProgram B2C.fs B2C.H r.hdr r.T) VshQ := by
  intro I hI fI σI bufsI kidsI hIt fnI hfI es vs hw hh i c J hci hJS hk _ _ hname hval hph _
    σ bufs kids hJt
  obtain ⟨fn, hfn, hpar⟩ := kid_fn hJt hval hph
  have hcf : c.f = fn_idx% «verify_shift» := by rw [← hname, hJt]; rfl
  have hc : c ∈ calls es := List.mem_of_getElem? hci
  have hcal := List.all_eq_true.mp (Res.calls_sites (Res.termCallers_all fnI (List.mem_of_find?_eq_some hfI))
    hw c hc) (fn_idx% «verify_shift», fn_idx% «verify_sub») (by decide)
  have hnI := Program.id_of_find? hfI
  rw [hcf] at hcal
  simp only [bne_self_eq_false, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcal
  have hvs : fI = fn_idx% «verify_sub» := by
    rcases hcal with h | ⟨h, hl⟩
    · rw [← hnI, h]
    · exfalso
      rw [hnI] at h
      subst h
      obtain rfl : fnI = fn% «verify_shift» := Option.some.inj (hfI.symm.trans vsh_find)
      rw [vsh_loop_false] at hl; cases hl
  subst hvs
  obtain rfl : fnI = fn% «verify_sub» := Option.some.inj (hfI.symm.trans VerifySub.find_vs)
  obtain rfl : fn = fn% «verify_shift» := Option.some.inj (hfn.symm.trans vsh_find)
  have hs := Res.calls_sites (show Res.sitesB _ (fn% «verify_sub»).body = true by
    rw [VerifySub.vs_body]; exact vs_vsh_sites) hw c hc
  rw [hcf] at hs
  simp only [bne_self_eq_false, Bool.false_or, beq_iff_eq] at hs
  rw [hs, vsh_params'] at hpar
  have e2 := params_get hpar (k := 2) (by decide) rfl
  obtain ⟨W⟩ := vs_valsI hr hI hIt
  have := W.hτ9
  have := W.hτ24
  exact ⟨W.hs.getD 5 0, by rw [e2]; exact W.hτg, by omega, by show _ ≤ 28; omega⟩

/-- **`verify_shift`'s table height at every honest instance.** -/
theorem vshQ_all : VshQAll := fun hr ↦ by
  refine hr.instsAllT (vshQ_step hr) fun J hm ↦ ?_
  intro σ bufs kids hJt
  have hn := hm _ _ _ _ hJt
  exact absurd hn (by decide)

/-! ## `verify_keccak` -/

/-- **`verify_keccak`'s cursor and table height pass down from `verify_sub`.** -/
theorem vkQ_step (hr : r.Ok) :
    Res.KidStep coreProgram r.rdT B2C.H (honestInsts coreProgram B2C.fs B2C.H r.hdr r.T) VkQ := by
  intro I hI fI σI bufsI kidsI hIt fnI hfI es vs hw hh i c J hci hJS hk _ _ hname hval hph _
    σ bufs kids hJt
  obtain ⟨fn, hfn, hpar⟩ := kid_fn hJt hval hph
  have hcf : c.f = fn_idx% «verify_keccak» := by rw [← hname, hJt]; rfl
  have hc : c ∈ calls es := List.mem_of_getElem? hci
  have hcal := List.all_eq_true.mp (Res.calls_sites (Res.termCallers_all fnI (List.mem_of_find?_eq_some hfI))
    hw c hc) (fn_idx% «verify_keccak», fn_idx% «verify_sub») (by decide)
  have hnI := Program.id_of_find? hfI
  rw [hcf] at hcal
  simp only [bne_self_eq_false, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcal
  have hvs : fI = fn_idx% «verify_sub» := by
    rcases hcal with h | ⟨h, hl⟩
    · rw [← hnI, h]
    · exfalso
      rw [hnI] at h
      subst h
      obtain rfl : fnI = fn% «verify_keccak» := Option.some.inj (hfI.symm.trans VerifySub.find_vk)
      rw [vk_loop_false] at hl; cases hl
  subst hvs
  obtain rfl : fnI = fn% «verify_sub» := Option.some.inj (hfI.symm.trans VerifySub.find_vs)
  obtain rfl : fn = fn% «verify_keccak» := Option.some.inj (hfn.symm.trans VerifySub.find_vk)
  have hs := Res.calls_sites (show Res.sitesB _ (fn% «verify_sub»).body = true by
    rw [VerifySub.vs_body]; exact vs_vk_sites) hw c hc
  rw [hcf] at hs
  simp only [bne_self_eq_false, Bool.false_or, beq_iff_eq] at hs
  rw [hs, vk_params'] at hpar
  have e1 := params_get hpar (k := 1) (by decide) rfl
  have e2 := params_get hpar (k := 2) (by decide) rfl
  have e10 := params_get hpar (k := 10) (by decide) rfl
  obtain ⟨W⟩ := vs_valsI hr hI hIt
  have := W.hτ9
  have := W.hτ24
  refine ⟨W.gS, W.hs.getD 5 0, ?_, ?_, W.hτ9, by show _ ≤ 28; omega, W.hroomK⟩
  · rw [e1, e10]; exact W.hc4
  · rw [e2]; exact W.hτg

/-- **`verify_keccak`'s cursor and table height at every honest instance.** -/
theorem vkQ_all : VkQAll := fun _ hr ↦ by
  refine hr.instsAllT (vkQ_step hr) fun J hm ↦ ?_
  intro σ bufs kids hJt
  have hn := hm _ _ _ _ hJt
  exact absurd hn (by decide)

end

end LeanVM.Guest.EndExec
