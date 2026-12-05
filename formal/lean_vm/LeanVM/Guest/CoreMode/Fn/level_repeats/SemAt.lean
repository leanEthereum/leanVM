/-
  LeanVM.Guest.CoreMode.Fn.level_repeats.SemAt

  `level_repeats`' semantic contracts' obligations at its honest instances, from the level's marks there (`LmQ`).
-/

module

public import LeanVM.Guest.CoreMode.Fn.level_repeats.Sem
public import LeanVM.Guest.CoreMode.Fn.level_repeats.LmQDefs
public import LeanVM.Guest.CoreMode.CoreRes
public import LeanVM.Guest.EndExecDefs
public import LeanVM.Guest.B1.Whir.Facts
public import LeanVM.Guest.B1.Da.AtBase
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.level_repeats_loop0

/-!
# `level_repeats` and its loop at their honest instances

`lrp_semAt`, `lrpLoop_semAt`: the obligations (`lrp_semF`, `lrpLoop_semF`) at an honest instance with the level's
marks (`EndExec.LmQ`), for core data of the deployed function: its body is the template (`B1.Whir.lrp_fn`), its
contracts the registry's, its exempt runs those the registry's entry allows; at a valuation agreeing with the
instance's below `GB`, the loop's ghost word its hinted opener's slot.
-/

namespace LeanVM.Guest.CoreMode.Own.level_repeats

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Guest.B1.Whir

public section

/-- **`level_repeats`' obligations at an honest instance.** -/
theorem lrp_semAt {r : Ref} {I : Inst} (hLm : LmQ r I) {σ : Val} {bufs : List ℕ} {kids : List Tree}
    (hIt : I.t = .node (fn_idx% «level_repeats») σ bufs kids) {Cf : CFun}
    (hfind : coreProgram.find? (fn_idx% «level_repeats») = some Cf.fn)
    (hsm : Cf.sm (fn_idx% «level_repeats») = some lrpSem)
    (hsml : Cf.sm (fn_idx% «level_repeats_loop0») = some lrpLoopSem)
    (hxpre : ∀ q ∈ Cf.xpre, false = true) (hxpost : ∀ q ∈ Cf.xpost, (q == lrpXpost) = true) {σ' : Val}
    (hag : ∀ v : V, v.idx < GB → σ' v = σ v)
    (hholds : ∀ es vs, walk σ' Cf.fn.body = .ret es vs → ∀ e ∈ es, e.Holds r.img.read σ') :
    SemF Cf r.img.read σ' := by
  obtain ⟨fn, hf, hps, hb⟩ := lrp_fn.1
  obtain rfl : fn = Cf.fn := Option.some.inj (hf.symm.trans hfind)
  have hid : Cf.fn.id = fn_idx% «level_repeats» := Program.id_of_find? hfind
  obtain ⟨n, R, hn1, hn11, hRn, e1, e2, hM⟩ := hLm.1 σ bufs kids hIt
  refine lrp_semF (n := n) (R := R) hb hps (by rw [hid]; decide) (by rw [hid]; exact hsm) hsml
    (List.eq_nil_iff_forall_not_mem.mpr fun q hq ↦ Bool.false_ne_true (hxpre q hq))
    (fun q hq ↦ beq_iff_eq.mp (hxpost q hq)) hholds hn1 (by omega) (by omega)
    ((hag _ (by decide)).trans e1) ((hag _ (by decide)).trans e2) ?_
  rw [hag (.n 0) (by decide)]
  exact hM

/-- **Its loop's obligations at an honest instance.** -/
theorem lrpLoop_semAt {r : Ref} (hr : r.Ok) {I : Inst} (hLm : LmQ r I) {σ : Val} {bufs : List ℕ}
    {kids : List Tree} (hIt : I.t = .node (fn_idx% «level_repeats_loop0») σ bufs kids) {Cf : CFun}
    (hfind : coreProgram.find? (fn_idx% «level_repeats_loop0») = some Cf.fn)
    (hsm : Cf.sm (fn_idx% «level_repeats_loop0») = some lrpLoopSem)
    (hvk : vgK Cf.fn = some [val% «level_repeats_loop0» "pair[1]"])
    (hxpre : ∀ q ∈ Cf.xpre, (q == lrpLoopXpre) = true) (hxpost : ∀ q ∈ Cf.xpost, false = true) {σ' : Val}
    (hag : ∀ v : V, v.idx < GB → σ' v = σ v)
    (hvg : ∀ vs, vgK Cf.fn = some vs → Cf.H.sig.ghosts = vs.length ∧
      ∀ j v, vs[j]? = some v → σ' (.n (GB + j)) = σ (.n v))
    (hholds : ∀ es vs, walk σ' Cf.fn.body = .ret es vs → ∀ e ∈ es, e.Holds r.img.read σ') :
    SemF Cf r.img.read σ' := by
  obtain ⟨fn, hf, hps, hb⟩ := lrp_fn.2
  obtain rfl : fn = Cf.fn := Option.some.inj (hf.symm.trans hfind)
  have hid : Cf.fn.id = fn_idx% «level_repeats_loop0» := Program.id_of_find? hfind
  obtain ⟨n, R, d, hn1, hn11, hd, hRn, e0, e1, e2, hM⟩ := hLm.2 σ bufs kids hIt
  have hκ : r.κ ≤ 28 := logMemorySize_le_28 (e := r.exec) hr.size
  have h23 : 23 ≤ r.κ := twentyThree_le_logMem _
  have hnκ : n ≤ 2 ^ r.κ := le_trans hn11 (Nat.pow_le_pow_right (by norm_num) (by omega))
  obtain ⟨hgh, hσg⟩ := hvg _ hvk
  refine lrpLoop_semF (n := n) (R := R) (d := d) (by omega) r.img (by rw [hid]; exact hb) hps
    (by rw [hid]; exact hsm) (fun q hq ↦ beq_iff_eq.mp (hxpre q hq))
    (List.eq_nil_iff_forall_not_mem.mpr fun q hq ↦ Bool.false_ne_true (hxpost q hq)) hgh
    ((hσg 0 _ rfl).trans (hag (.n 5) (by decide)).symm) hholds hn1 hnκ (by omega) hd (by omega)
    ((hag _ (by decide)).trans e0) ((hag _ (by decide)).trans e1) ((hag _ (by decide)).trans e2) ?_
  rw [hag (.n 3) (by decide)]
  exact hM

end

end LeanVM.Guest.CoreMode.Own.level_repeats
