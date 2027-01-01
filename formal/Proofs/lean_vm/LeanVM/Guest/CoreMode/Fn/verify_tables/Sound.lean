/-
  LeanVM.Guest.CoreMode.Fn.verify_tables.Sound

  `verify_tables`'s own routing facts and families, sound (`CoreMode/FnReg.lean`), given its cursor and its
  precondition at its instances (`EndExec.VtQAll`, `EndExec.VtPQAll`, from `verify_sub`): its exponent facts, its rounds
  loop's cursor, its divisors, its families.
-/

module

import LeanVM.Guest.EndExecCoreSt
import LeanVM.Guest.CoreMode.Fn.verify_tables.EndExecCoreVt
import LeanVM.Guest.CoreMode.Fn.verify_tables.ResVtL
public import LeanVM.Guest.CoreMode.Fn.verify_tables.ResVtG
public import LeanVM.Guest.CoreMode.Fn.verify_tables.Data
public import LeanVM.Guest.CoreMode.Fn.verify_tables.Fam
import LeanVM.Guest.ValRef
import LeanVM.Guest.Program.InnerProofVerification
import LeanVM.Guest.Data.ValNames.verify_tables
import LeanVM.Guest.Data.ValNames.verify_tables_loop0
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.EndExecCoreFn
import LeanVM.Guest.CoreMode.Fam.MonoChain
import LeanVM.Guest.CoreMode.Fam.ResF
import LeanVM.Guest.CoreMode.Fam.RefAll
import LeanVM.Guest.CoreMode.Fn.verify_sub.Calls
import LeanVM.Guest.B1.Tables.Vt.Pads
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import LeanVM.Guest.LitRef

namespace LeanVM.Guest.EndExec

set_option guest.valFn "verify_tables"

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.CoreMode (CFun CRes CIdx ResF LtF rep_of capE resFam idxC baseC vw)

public section

/-- **`verify_tables`' reads past its table sumcheck** (`vtStC`) at an honest instance, given its cursor (`VtQAll`):
the last record's cursor `σ cursor@2` is `6 + 3n` words past the frame's cursor (`vt_cur5`), which `VtQ` puts `p`
words into the stream with room for the reads. -/
theorem vtStC_inst_of (hQ : VtQAll) {r : PRef} (hr : r.Ok) {I : Inst}
    (hI : I ∈ honestInsts coreProgram r.fs r.H r.hdr r.T)
    {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree} (ht : I.t = .node f σ bufs kids) {fn : Fn}
    (hf : coreProgram.find? f = some fn) {x : CRes} (h : CoreMode.vtStC fn x = true) : x.Holds σ := by
  match x, h with
  | .sub c q, h =>
    simp only [CoreMode.vtStC, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hn, hcb⟩, hco⟩, rfl⟩ := h
    have hf' : f = fn_idx% «verify_tables» := by rw [← Program.id_of_find? hf, hn]
    subst hf'
    obtain rfl : fn = fn% «verify_tables» := Option.some.inj (hf.symm.trans vt_find)
    obtain ⟨p, n, e5, hgn, hn34, hroom⟩ := hQ r hr I hI σ bufs kids ht
    obtain ⟨args, rets, hv⟩ := inst_valid' hr hI ht
    obtain ⟨-, hb⟩ := Res.holds_of_valid hr.fs_pos hv hf
    obtain ⟨hH, -⟩ := vt_holds (fun _ _ _ h ↦ Res.KidRel.rel h) hf hb
    have hcur : σ (.n v% "cursor@2") =
        σ (.n v% "stream") * Protocol.Verifier.gen ^ (p + 6 + 3 * n) := by
      rw [vt_cur5 hH hn34 hgn, e5]; ring
    have hcE : B1.Tables.nColEvals = lit% B1.Tables.nColEvals := rfl
    have hcap : (4096 : ℕ) < CoreMode.capE := by rw [CoreMode.capE_eq]; norm_num
    refine ⟨0, 4096, p + 6 + 3 * n + c.off, CoreMode.rep_const (by rw [CoreMode.capE_eq]; norm_num),
      CoreMode.rep_const hcap, Nat.zero_le _, by rw [hcE] at hroom; omega, ?_⟩
    obtain ⟨cb, co⟩ := c
    simp only at hcb
    subst hcb
    simp only [CoreMode.CCell.addrW, CoreMode.CCell.valW, CoreMode.prodW, vw, pow_one, mul_one, one_mul, hcur,
      ← Value.gen_pow_eq_ofK, addressOfIndex]
    rw [mul_assoc, ← pow_add]
    ring_nf
  | .lt _ _, h | .nz _, h | .subR _ _, h | .subP _ _, h | .under _ _, h => simp [CoreMode.vtStC] at h

end

end LeanVM.Guest.EndExec

namespace LeanVM.Guest.EndExec

set_option guest.valFn "verify_tables"

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.B1 (loadHolds_unique)
open LeanVM.Guest.Res (topAtoms)
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Prover.Exec
open LeanVM.Compiler (argBase)

public section

/-- The rounds loop's atoms, on its core function: the record `rounds·x^3` and its cursor's load. -/
theorem l10_atoms_fn :
    let as := topAtoms (fn% «verify_tables_loop0»).body
    as.contains (.mul (.n (val% «verify_tables_loop0» "rd~0")) (.n (val% «verify_tables_loop0» "xk"))
        (.n (val% «verify_tables_loop0» "xk"))) = true ∧
      as.contains (.mul (.n (val% «verify_tables_loop0» "rd~1")) (.n (val% «verify_tables_loop0» "rd~0"))
          (.n (val% «verify_tables_loop0» "xk"))) = true ∧
      as.contains (.mul (.n (val% «verify_tables_loop0» "rd")) (.n (val% «verify_tables_loop0» "zc_rounds"))
          (.n (val% «verify_tables_loop0» "rd~1"))) = true ∧
      as.contains (.load (.n (val% «verify_tables_loop0» "s1#0")) (.n (val% «verify_tables_loop0» "rd")) 1) = true := by
  decide +kernel

/-- **`verify_tables`' rounds loop's cursor** in the stream, given `verify_tables`' (`VtQAll`): `VtLQ` and the
iteration's record and load. -/
theorem st_vt_of (hQ : VtQAll) {r : PRef} (hr : r.Ok) {I : Inst}
    (hI : I ∈ honestInsts coreProgram r.fs r.H r.hdr r.T)
    {σ : Val} {bufs : List ℕ} {kids : List Tree} (ht : I.t = .node fn_idx% «verify_tables_loop0» σ bufs kids) :
    ∃ a q, I.hdr.2 = ofK (addressOfIndex a) ∧ a + (argBase + v% "stream") < maxCells ∧
      σ (.n (val% «verify_tables_loop0» "s1#0")) =
        refMem r.img (a + (argBase + v% "stream")) * gen ^ q ∧
      q + 3 ≤ 4096 := by
  obtain ⟨a, jj, n, q, hhd, haLt, -, -, hjn, -, hld, hroom⟩ := vtLQ_all_of hQ hr I hI σ bufs kids ht
  obtain ⟨args, rets, fn', hf', -, es0, vs, hw, -, hh, -⟩ := inst_valid' hr hI ht
  obtain rfl : fn' = fn% «verify_tables_loop0» := Option.some.inj (hf'.symm.trans find_l10)
  obtain ⟨t6, t7, t8, tl⟩ := l10_atoms_fn
  have m6 : σ (.n (val% «verify_tables_loop0» "rd~0")) = σ (.n (val% «verify_tables_loop0» "xk")) *
      σ (.n (val% «verify_tables_loop0» "xk")) := hh _ (topAtoms_on_path hw (List.contains_iff_mem.mp t6))
  have m7 : σ (.n (val% «verify_tables_loop0» "rd~1")) = σ (.n (val% «verify_tables_loop0» "rd~0")) *
      σ (.n (val% «verify_tables_loop0» "xk")) := hh _ (topAtoms_on_path hw (List.contains_iff_mem.mp t7))
  have m8 : σ (.n (val% «verify_tables_loop0» "rd")) = σ (.n (val% «verify_tables_loop0» "zc_rounds")) *
      σ (.n (val% «verify_tables_loop0» "rd~1")) := hh _ (topAtoms_on_path hw (List.contains_iff_mem.mp t8))
  have l11 : LoadHolds r.img.read (σ (.n (val% «verify_tables_loop0» "rd"))) 1
      (σ (.n (val% «verify_tables_loop0» "s1#0"))) :=
    hh _ (topAtoms_on_path hw (List.contains_iff_mem.mp tl))
  have e10 : σ (.n (val% «verify_tables_loop0» "rd")) = σ (.n (val% «verify_tables_loop0» "zc_rounds")) *
      σ (.n (val% «verify_tables_loop0» "xk")) ^ 3 := by rw [m8, m7, m6]; ring
  rw [e10] at l11
  exact ⟨a, q, hhd, haLt, loadHolds_unique l11 hld, room_of hjn hroom⟩

end

end LeanVM.Guest.EndExec

namespace LeanVM.Guest.CoreMode.Own.verify_tables

set_option guest.valFn "verify_tables"

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Core.Memory LeanVM.Guest.Memory
    LeanVM.Guest.EndExec
open LeanVM.Protocol.Verifier (gen)

public section

/-- **Its exponent facts** at its honest instances, given its precondition (`VtPQAll`): `g_bus_mu` and `dims_g`'s
first word by its precondition, the tables' log-heights by its body (`B1.Tables.vt_pads`). -/
theorem expFacts_ok_of (hP : VtPQAll) : ∀ c ∈ expFacts, ExpOk c := by
  intro c hc r hr J hJ σ bufs kids hJt fn hf v hv
  simp only [expFacts, List.mem_append, List.mem_cons, List.mem_map, List.mem_range, List.not_mem_nil,
    or_false] at hc
  rcases hc with (rfl | rfl) | ⟨k, hk, rfl⟩
  all_goals
    dsimp only at hJt hf hv ⊢
    obtain rfl : fn = fn% «verify_tables» := Option.some.inj (hf.symm.trans vt_find)
    rw [vt_params] at hv
    simp only [List.getElem?_map, List.getElem?_range (by decide : v% "g_bus_mu" < 16),
      List.getElem?_range (by decide : v% "dims_g" < 16), Option.map_some, Option.some.injEq] at hv
    subst hv
    obtain ⟨pi, lm, w, pt, vals, hPre⟩ := hP r hr J hJ σ bufs kids hJt
    rw [vt_args] at hPre
    obtain ⟨-, -, hgmu, hlen, -, hlm, ⟨ds, -, hds⟩, -⟩ := hPre
  · exact ⟨pt.length, hlen, hgmu⟩
  · exact ⟨lm, show lm < 33 by omega, hds 0 (by simp)⟩
  · -- `dims_g`'s other words: the tables' log-heights, below `31`, by its body (`vt_pads`)
    obtain ⟨args, rets, hJv⟩ := inst_valid' hr hJ hJt
    obtain ⟨-, hbJ⟩ := Res.holds_of_valid hr.fs_pos hJv vt_find
    obtain ⟨hVt, -⟩ := vt_holds (fun _ _ _ h ↦ Res.KidRel.rel h) vt_find hbJ
    have hκ : r.κ ≤ 28 := hr.log28
    obtain ⟨τ, -, -, h1, h2, -⟩ := B1.Tables.vt_pads (by omega) r.img rfl σ hVt k (by simpa using hk)
    exact ⟨τ, h1, h2⟩

/-- **Its word `g_zc_n = g^n`, `n < 34`**, given its precondition (`vt_exps_of`). -/
theorem expVals_ok_of (hP : VtPQAll) : ∀ c ∈ expVals, ExpValOk c := by
  intro c hc r hr J hJ σ bufs kids hJt
  simp only [expVals, List.mem_cons, List.not_mem_nil, or_false] at hc
  subst hc
  obtain ⟨μ, lm, n, τ, hE⟩ := vt_exps_of hP hr hJ hJt
  exact ⟨n, show n < 34 by have := hE.nμ; have := hE.mu33; omega, hE.zc⟩

/-- **Its rounds loop's cursor** (`st_vt_of`), given its cursor (`VtQAll`). -/
theorem stLoops_ok_of (hQ : VtQAll) : ∀ c ∈ stLoops, StLoopOk c := by
  intro c hc
  simp only [stLoops, List.mem_cons, List.not_mem_nil, or_false] at hc
  subst hc
  exact ⟨by unfold CoreMode.GB; decide, fun hr I hI σ bufs kids ht _ _ ↦ st_vt_of hQ hr hI ht⟩

/-- **Its word `g_bus_mu = g^|point|` is nonzero**, given its precondition (`expFacts_ok_of`). -/
theorem nzVal_vtGmu (hP : VtPQAll) : NzVal fn_idx% «verify_tables» (.n v% "g_bus_mu") := by
  intro r hr J hJ σ bufs kids hJt
  obtain ⟨e, -, he⟩ := expFacts_ok_of hP (fn_idx% «verify_tables», param% verify_tables "g_bus_mu", none, 33)
    (by simp [expFacts]) hr J hJ σ bufs kids hJt _ vt_find _ (by rw [vt_params]; rfl)
  rw [he]
  exact Value.gen_pow_ne_zero e

/-- **Its divisors, nonzero**, given its precondition (`VtPQAll`): its ranks' keys, the tables' `kb[2 + t]`,
`g_bus_mu`. -/
theorem nzs_ok_of (hP : VtPQAll) : ∀ c ∈ nzs, NzOk c := by
  simp only [nzs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨nzVal_vtKey_of hP (.inl ⟨1, by decide, by decide⟩), nzVal_vtKey_of hP (.inr ⟨1, by decide, by decide⟩),
    nzVal_vtKb (t := 0) (by decide), nzVal_vtKb (t := 1) (by decide), nzVal_vtKb (t := 2) (by decide),
    nzVal_vtKb (t := 3) (by decide), nzVal_vtKb (t := 4) (by decide), nzVal_vtKb (t := 5) (by decide),
    nzVal_vtGmu hP⟩

/-- **Its families**, given its cursor and precondition (`VtQAll`, `VtPQAll`). -/
theorem fams_ok_of (hQ : VtQAll) (hP : VtPQAll) : ∀ c ∈ fams, OwnOk c := by
  simp only [fams, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨fun hr I hI σ bufs kids ht fn hf x h ↦ vtStC_inst_of hQ hr hI ht hf h,
    fun hr I hI σ bufs kids ht fn hf x h ↦ vtPerm_inst_of hP hr hI ht hf h⟩

/-- **Its exponent family**, given its precondition (`VtPQAll`). -/
theorem gwFams_ok_of (hP : VtPQAll) : ∀ c ∈ gwFams, GwFamOk c := by
  simp only [gwFams, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
  exact fun hr I hI σ bufs kids ht fn hf σ' hag hng G hgw x h ↦ vtExp_inst_of hP hr hI ht hf hag hng hgw h

/-- **Its exponent facts**, its precondition from `verify_sub` (`vtPQ_all`). -/
theorem expFacts_ok : ∀ c ∈ expFacts, ExpOk c := expFacts_ok_of vtPQ_all

/-- **Its exponent values**, from `verify_sub` (`vtPQ_all`). -/
theorem expVals_ok : ∀ c ∈ expVals, ExpValOk c := expVals_ok_of vtPQ_all

/-- **Its loops' cursors**, from `verify_sub`'s (`vtQ_all`). -/
theorem stLoops_ok : ∀ c ∈ stLoops, StLoopOk c := stLoops_ok_of vtQ_all

/-- **Its non-zero values**, from `verify_sub` (`vtPQ_all`). -/
theorem nzs_ok : ∀ c ∈ nzs, NzOk c := nzs_ok_of vtPQ_all

/-- **Its families**, from `verify_sub` (`vtQ_all`, `vtPQ_all`). -/
theorem fams_ok : ∀ c ∈ fams, OwnOk c := fams_ok_of vtQ_all vtPQ_all

/-- **Its group families**, from `verify_sub` (`vtPQ_all`). -/
theorem gwFams_ok : ∀ c ∈ gwFams, GwFamOk c := gwFams_ok_of vtPQ_all

end

end LeanVM.Guest.CoreMode.Own.verify_tables
