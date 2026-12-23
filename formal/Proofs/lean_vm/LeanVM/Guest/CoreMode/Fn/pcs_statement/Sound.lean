/-
  LeanVM.Guest.CoreMode.Fn.pcs_statement.Sound

  `pcs_statement`'s own routing facts, sound (`CoreMode/FnReg.lean`): its semantic obligations and
  its family at the honest instances.
-/

module

public import LeanVM.Guest.CoreMode.Fn.pcs_statement.Data
public import LeanVM.Guest.CoreMode.Fn.pcs_statement.Fam
public import LeanVM.Guest.EndExecCoreFn
import LeanVM.Guest.CoreMode.Fn.pcs_statement.Sem
import LeanVM.Guest.CoreMode.Fn.pcs_keccak.Sound
import LeanVM.Guest.CoreMode.Fn.pcs_pack.Sem
import LeanVM.Guest.CoreMode.Fam.SemReg
import LeanVM.Guest.CoreMode.Fam.RefAll
import LeanVM.Guest.CoreMode.Fam.ResF
import LeanVM.Guest.CoreMode.Route
import LeanVM.Guest.EndExecDefs
import LeanVM.Guest.B1.Common.Find
import Clean.Circuit.Explicit

/-!
# `pcs_statement`'s registry entries, sound

`statement_semF` at an honest instance: `ksel` is a power of `g` below `PCS_MAX_CLAIMS` by its
top-level range check (`sn_rc`); `pcs_keccak`'s and `pcs_pack`'s contracts are the registry's,
`pcs_statement` has none (`noSem`); its strands are its heap signature's and `pcs_pack`'s run is its
static contract's, which the registry's `semReqs` and `semPosts` entries have the kernel check.
`fams_ok`: the read of the last lane at an honest instance (`lane_holds`).
-/

namespace LeanVM.Guest.CoreMode.Own.pcs_statement

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
    LeanVM.Guest.EndExec
open LeanVM.Guest.B1.Pcs (pcsMaxClaims)

public section

/-- `pcs_statement` has no semantic contract. -/
theorem noSem : FnReg.semOf fn_idx% «pcs_statement» = none := by
  have h : semsBits.testBit fn_idx% «pcs_statement» = false := by decide +kernel
  have h2 := semOf_isNone fn_idx% «pcs_statement»
  rw [h] at h2
  exact Option.isNone_iff_eq_none.mp h2

/-- Its entry of the registry's `semReqs`: the five strands. -/
theorem semReq_strands : ∀ d < 5, stmtStrand d ∈ FnReg.semReqOf fn_idx% «pcs_statement» := by
  decide +kernel

/-- Its entry of the registry's `semPosts`. -/
theorem semPost_pack : (fn_idx% «pcs_pack», ([] : List CCell), [packRun], [], []) ∈
    FnReg.semPostOf fn_idx% «pcs_statement» := by
  decide +kernel

/-- **Its semantic obligations hold** (`statement_semF`). -/
theorem semFns_ok : ∀ c ∈ semFns, SemFnOk c := by
  simp only [semFns, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
  intro r hr I hI σ bufs kids hIt Cf hfind hsm hxpre hxpost _ hreq hposts σ' _ _ hB
  have hκ : r.κ ≤ 32 := le_trans (logMemorySize_le_28 (e := r.exec) hr.size) (by norm_num)
  have hfn : Cf.fn = fn% «pcs_statement» :=
      Option.some.inj (hfind.symm.trans (find% «pcs_statement»))
  have hid : Cf.fn.id = fn_idx% «pcs_statement» := Program.id_of_find? hfind
  obtain ⟨es0, vs0, -, hw0, -⟩ := hB.path
  have hksel : ∃ r' < pcsMaxClaims, σ' vKsel = LeanVM.Protocol.Verifier.gen ^ r' :=
    rcBound_sound hκ r.img (fun a ha ↦ hB.holds _ _ hw0 _
      (EndExec.topAtoms_on_path (by rw [hfn] at hw0; exact hw0) ha)) sn_rc
  exact statement_semF hfn (by rw [hsm]; exact pcs_keccak.sem_keccak)
      (by rw [hsm]; exact pcs_pack.sem_pack)
    (by rw [hsm, hid]; exact noSem)
    (List.eq_nil_iff_forall_not_mem.mpr fun q hq ↦ Bool.false_ne_true (hxpre q hq))
    (List.eq_nil_iff_forall_not_mem.mpr fun q hq ↦ Bool.false_ne_true (hxpost q hq))
    (fun d hd ↦ hreq _ (semReq_strands d hd)) ((hposts _ semPost_pack).2.1 _ List.mem_cons_self)
        hksel hB.holds

/-- **Its family holds** at every honest instance (`lane_holds`): `ksel` is a power of `g` below
`PCS_MAX_CLAIMS` by its top-level range check. -/
theorem fams_ok : ∀ c ∈ fams, OwnOk c := by
  simp only [fams, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
  intro r hr I hI σ bufs kids ht fn hf x hx
  have hκ : r.κ ≤ 32 := le_trans (logMemorySize_le_28 (e := r.exec) hr.size) (by norm_num)
  obtain rfl : fn = fn% «pcs_statement» := Option.some.inj (hf.symm.trans (find% «pcs_statement»))
  obtain ⟨args, rets, hval⟩ := hr.instValid hI ht
  obtain ⟨fn', hf', -, es, vs, hw, -, hes, -⟩ := hval
  obtain rfl : fn% «pcs_statement» = fn' := Option.some.inj ((find% «pcs_statement»).symm.trans hf')
  have hksel : ∃ r' < pcsMaxClaims, σ vKsel = LeanVM.Protocol.Verifier.gen ^ r' :=
    rcBound_sound hκ r.img (fun a ha ↦ hes _ (EndExec.topAtoms_on_path hw ha)) sn_rc
  exact laneFam_holds hx (lane_holds hksel hw hes)

end

end LeanVM.Guest.CoreMode.Own.pcs_statement
