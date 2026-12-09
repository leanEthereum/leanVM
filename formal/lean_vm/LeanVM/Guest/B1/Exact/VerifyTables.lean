/-
  LeanVM.Guest.B1.Exact.VerifyTables

  `verify_tables` on an honest child by a tree exact at every node, given its own computed hints exact at its honest
  valuation (`VtOwnExact`): its callees are exact on every valid tree.
-/

module

public import LeanVM.Guest.B1.VerifySub.CompletePops
import LeanVM.Guest.B1.Exact.Padding
import LeanVM.Guest.B1.Exact.SharedTables
import LeanVM.Guest.B1.Exact.VtOwn
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.Exact.Ok
public import LeanVM.Guest.B1.VerifySub.BoundsB
public import LeanVM.Guest.B1.VerifySub.H.Slots
public import LeanVM.Guest.B1.Tables.VtLoopKeccakT
public import LeanVM.Guest.B1.VerifySub.H.Vt
import LeanVM.Guest.B1.VerifySub.H.Runs
import LeanVM.Guest.B1.VerifySub.H.TermCtx
import LeanVM.Guest.B1.Placement.Kappas
import LeanVM.Facts.Layout

/-!
# `verify_tables`, every node exact

Every callee of `verify_tables` is in `ExactOk`: its 31 `padding_weight`s (`pw_exactOk`), `shared_selector_tables`
(`sst_exactOk`), the others exact for free (`vt_callees_ok`). So a valid `verify_tables` node is exact at every node
once its own events are (`everyKids_of_callees_ok`). `VtOwnExact`: its own computed hints (96 digit runs, three bit runs,
the limbs and the inverses) exact at its honest valuation (`vtQn`) on a memory holding its caller's buffers, proved as
`vtOwnExact` (`Tables.vt_own_exact`). `CompleteAtDTBR.monoVM`: `monoV` given the memory's low words and input
buffers. `ChildSegs.H_shape`, `ChildSegs.H_dims`: the honest child's `verify_tables` data fits the deployed shapes and its
words interface's ranges. `ChildSegs.vt_kidBWPE`: `verify_tables` at its slot of `verify_sub` on the honest child, for
every earlier result, within `vtMax`, by a tree within its weights popping its group order and round count, exact,
given it.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Guest.Memory

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **The callees of a valid node whose function's callees are in `ExactOk` are exact.** -/
theorem everyKids_of_callees_ok {rd : Reader} {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    (hc : ∀ g ∈ Stmt.blockCallees fn.body, ExactOk g) {σ : Val} {bufs : List ℕ} {ks : List Tree}
    {args rets : List E} (hv : (Memory.Tree.node f σ bufs ks).Valid coreProgram rd args rets) :
    Tree.EveryKids (ExactAt coreProgram rd) ks := by
  obtain ⟨fn', hf', -, es, vs, hw, -, -, hkv⟩ := hv
  rw [hf] at hf'
  cases hf'
  exact everyKids_of_everyIn (coreProgram_exactOkIn rd) ks σ (calls es) hkv fun c hc' =>
    hc c.f (walk_callees (σ := σ) fn.body (by rw [hw]; exact hc'))

/-- `verify_tables`' callees: its `padding_weight`s, `shared_selector_tables`, or exact for free. -/
noncomputable def vtCalleeOk (g : FnId) : Bool :=
  exactCallee idx% «verify_tables» g || g == fn_idx% «shared_selector_tables» ||
    (List.range 31).any fun τ => g == Tables.lName paddingWeightS τ

theorem vt_callees_check : (Stmt.blockCallees (fn% «verify_tables»).body).all vtCalleeOk = true := by
  decide +kernel

/-- **Every callee of `verify_tables` is in `ExactOk`.** -/
theorem vt_callees_ok : ∀ g ∈ Stmt.blockCallees (fn% «verify_tables»).body, ExactOk g := by
  intro g hg
  have h := List.all_eq_true.mp vt_callees_check g hg
  simp only [vtCalleeOk, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, List.mem_range] at h
  rcases h with (h | rfl) | ⟨τ, hτ, rfl⟩
  · exact .free (exactFreeG_of_callee h)
  · exact sst_exactOk
  · exact Tables.pw_exactOk hτ

/-- **`verify_tables`' own computed hints are exact at its honest valuation**, on every valid node of it on a memory
holding its caller's buffers. -/
def VtOwnExact : Prop :=
  ∀ (H : Tables.VtHonest) (B : Tables.VtBases) (rd : Reader) (σ : Val) (bufs : List ℕ) (ks : List Tree)
    (args rets : List E), H.Ok → Tables.VtShape H → Tables.vtQn H B rd σ → LowDef 14 rd → Main.MemL rd (H.linL B) →
    (Memory.Tree.node fn_idx% «verify_tables» σ bufs ks).Valid coreProgram rd args rets → ExactAt coreProgram rd fn_idx% «verify_tables» σ

theorem vtOwnExact : VtOwnExact := fun _ B _ _ _ _ _ _ _ hs hq hlow hlin hv => Tables.vt_own_exact hs B hq hlow hlin hv

/-- `CompleteAtDTBR.monoV` given also the memory's low words and its input buffers. -/
theorem CompleteAtDTBR.monoVM {k : ℕ} {f : FnId} {Lin : Main.Layout} {args : List E}
    {Out : List E → Main.Layout → Prop}
    {T T' : Reader → Tree → Prop} {B B' : ℕ} (h : CompleteAtDTBR fs cert k f Lin args Out T B) (hB : B ≤ B')
    (hT : ∀ rd t rets, LowDef k rd → Main.MemL rd Lin → t.Valid coreProgram rd args rets → T rd t → T' rd t) :
    CompleteAtDTBR fs cert k f Lin args Out T' B' := fun fp =>
  let ⟨n, Lown, rets, Lout, hn, ho, hw, hd, hr⟩ := h fp
  ⟨n, Lown, rets, Lout, hn.trans hB, ho, hw, hd, fun rd hl hm =>
    let ⟨t, ht, hT'⟩ := hr rd hl hm
    ⟨t, ht, hT rd t rets hl (Main.memL_append.mp hm).2 ht.2.1 hT'⟩⟩

namespace ChildSegs

variable {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)

/-- **`verify_tables`' honest data fits the deployed shapes.** -/
theorem H_shape (hbl : bytecode.length = 2 ^ 23) : Tables.VtShape S.H := by
  obtain ⟨-, -, hpl, hvl⟩ := S.gkr_inv hbl
  have hd := S.d_bounds hbl
  have hdE := S.d_eq hbl
  have hh := heights_length6 S.rowsN S.hrowsL
  have hpT : S.pushT = pushTot S.logMem (Tables.tableHeightsOf S.rowsN) := rfl
  have hpl' : S.H.point.length = log2Ceil (pushTot S.logMem (Tables.tableHeightsOf S.rowsN)) := by
    show S.rG.2.1.length = _
    rw [hpl, hdE, hpT]
  have h29 := (S.hs_bounds hbl).1
  have hht : ∀ t < 6, Tables.vtHt S.rowsN t ∈ S.hs := fun t ht ↦ by
    show (Tables.tableHeightsOf S.rowsN).getD t 0 ∈ Tables.tableHeightsOf S.rowsN
    rw [List.getD_eq_getElem _ _ (by rw [hh]; exact ht)]
    exact List.getElem_mem _
  have hfit : pushTot S.logMem (Tables.tableHeightsOf S.rowsN) ≤ 2 ^ S.H.point.length := by
    rw [hpl']; exact le_two_pow_log2Ceil _
  refine ⟨(S.h30.trans (by norm_num)), ?_, ?_, ?_, S.hrowsL, fun t ht ↦ h29 _ (hht t ht), fun t ht ↦ ?_,
    S.wb_length hbl, hvl, ?_, ?_, hbl⟩
  · rw [hpl']
    refine Tables.tb_le_log2Ceil_of_two_pow_le ?_
    have := pushTot_ge S.logMem hh
    show 2 ^ S.logMem ≤ _
    omega
  · show 19 ≤ S.rG.2.1.length
    omega
  · show S.rG.2.1.length < 33
    omega
  · rw [hpl']
    exact height_le_depth S.logMem hh ht
  · show ((Tables.vtSizesP S.logMem (Tables.vtHt S.rowsN)).map (2 ^ ·)).sum ≤ _
    rw [vtSizesP_sum _ _ S.hrowsL]
    exact hfit
  · exact (vtSizesC_sum S.logMem _ S.hrowsL).trans hfit

/-- `verify_tables`' bus depth and largest height on an honest child, within its words interface's ranges. -/
theorem H_dims (hbl : bytecode.length = 2 ^ 23) : S.H.μ < 32 ∧ S.H.n < 31 := by
  have hd := S.d_bounds hbl
  obtain ⟨-, -, hpl, -⟩ := S.gkr_inv hbl
  exact ⟨by show S.rG.2.1.length < 32; omega, by have := S.nT_le hbl; show S.nT < 31; omega⟩

/-- **`verify_tables` at its slot on the honest child, for every earlier result, within `vtMax` by a tree within
its weights popping its group order and its round count, exact at every node**, given its own computed hints
exact. -/
theorem vt_kidBWPE (hbl : bytecode.length = 2 ^ 23) {κ : ℕ} (hκ : 14 ≤ κ) (W : VsWordsOs fs) (hE : VtOwnExact)
    (bs : List ℕ) (sqE : ℕ) (tk : ℕ → E) (pv : List (List E × Main.Layout)) :
    CompleteAtDTBR fs cert κ fn_idx% «verify_tables» ((S.honQ bs sqE tk).vt pv).Lin
      ((S.honQ bs sqE tk).vt pv).args ((S.honQ bs sqE tk).vt pv).Out
      (fun rd t ↦ ((∀ op, Budget.WeighsLe coreProgram (W.ωv op) (vtWB W.toVsWords op) t) ∧
        vsPvt S.logMem S.rowsN S.H.n rd t) ∧ t.Every (ExactAt coreProgram rd)) (Tables.vtMax fs W.vt) :=
  CompleteAtDTBR.monoVM (Tables.verify_tables_completeAtWWR hκ (S.H_run hbl).1 (S.H_shape hbl) (S.H_dims hbl).1
    (S.H_dims hbl).2 (S.vtB bs sqE pv) W.vt W.vtW) le_rfl
    fun rd t _ hlow hlin hv ⟨hw, σ, ks, e, hq⟩ ↦ by
      subst e
      exact ⟨⟨hw, vt_honest_vsPvt rfl rfl rfl hq hv⟩, Tree.every_node.mpr
        ⟨hE _ _ _ _ _ _ _ _ (S.H_run hbl).1 (S.H_shape hbl) hq (hlow.mono hκ) hlin hv,
          everyKids_of_callees_ok find_vt vt_callees_ok hv⟩⟩

/-- **`vt_kidBWPE` with `verify_tables`' and its table sumcheck's `KECCAK`s exact given their tokens**
(`VtHonest.VtTok`, `VtHonest.LTok`). -/
theorem vt_kidBWPEK (hbl : bytecode.length = 2 ^ 23) {κ : ℕ} (hκ : 14 ≤ κ) (W : VsWordsOs fs) (hE : VtOwnExact)
    (bs : List ℕ) (sqE : ℕ) (tk : ℕ → E) (pv : List (List E × Main.Layout)) :
    CompleteAtDTBR fs cert κ fn_idx% «verify_tables» ((S.honQ bs sqE tk).vt pv).Lin
      ((S.honQ bs sqE tk).vt pv).args ((S.honQ bs sqE tk).vt pv).Out
      (fun rd t ↦ ((∀ op, Budget.WeighsLe coreProgram (W.ωv op) (vtWB W.toVsWords op) t) ∧
        vsPvt S.logMem S.rowsN S.H.n rd t ∧ KeccakTokFn S.H.VtTok t fn_idx% «verify_tables» ∧
        KeccakTokFn S.H.LTok t fn_idx% «verify_tables_loop0») ∧
        t.Every (ExactAt coreProgram rd)) (Tables.vtMax fs W.vt) :=
  CompleteAtDTBR.monoVM (Tables.verify_tables_completeAtWWRK hκ (S.H_run hbl).1 (S.H_shape hbl) (S.H_dims hbl).1
    (S.H_dims hbl).2 (S.vtB bs sqE pv) W.vt W.vtW) le_rfl
    fun rd t _ hlow hlin hv ⟨⟨hw, σ, ks, e, hq⟩, hK, hL⟩ ↦ by
      subst e
      exact ⟨⟨hw, vt_honest_vsPvt rfl rfl rfl hq hv, hK, hL⟩, Tree.every_node.mpr
        ⟨hE _ _ _ _ _ _ _ _ (S.H_run hbl).1 (S.H_shape hbl) hq (hlow.mono hκ) hlin hv,
          everyKids_of_callees_ok find_vt vt_callees_ok hv⟩⟩

end ChildSegs

end
end LeanVM.Guest.B1.VerifySub
