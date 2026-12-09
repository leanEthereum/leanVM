/-
  LeanVM.Guest.B1.Exact.VerifyTablesKS

  `verify_tables` at its slot on the honest child, its tree decorated on its token accesses, owning them.
-/

module

public import LeanVM.Guest.B1.Exact.VerifyTables
public import LeanVM.Guest.B1.Tables.VtKSpecC

/-!
# `verify_tables` at `verify_sub`'s slot, decorated

`vt_kidBWPEKS`: `vt_kidBWPEK` by trees re-chosen at the tail rounds too (`Tables.vtU`), decorated over every heap
holding given states at the cells they access as tokens (`Tree.KSpecOnIO`), their token parameter of the state
`S.H.S`, their returned token of the state `S.H.S'`, owning those accesses (`Tree.TokOwn`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Guest.Memory LeanVM.Guest.EndExec

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

namespace ChildSegs

variable {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)

/-- **`vt_kidBWPEK` by trees decorated on their token accesses, owning them, reading off their token cells.** -/
theorem vt_kidBWPEKS (hbl : bytecode.length = 2 ^ 23) {κ : ℕ} (hκ : 14 ≤ κ) (W : VsWordsOs fs) (hE : VtOwnExact)
    (bs : List ℕ) (sqE : ℕ) (tk : ℕ → E) (pv : List (List E × Main.Layout)) :
    CompleteAtDTBR fs cert κ fn_idx% «verify_tables» ((S.honQ bs sqE tk).vt pv).Lin
      ((S.honQ bs sqE tk).vt pv).args ((S.honQ bs sqE tk).vt pv).Out
      (fun rd t ↦ (((∀ op, Budget.WeighsLe coreProgram (W.ωv op) (vtWB W.toVsWords op) t) ∧
        vsPvt S.logMem S.rowsN S.H.n rd t ∧ KeccakTokFn S.H.VtTok t fn_idx% «verify_tables» ∧
        KeccakTokFn S.H.LTok t fn_idx% «verify_tables_loop0») ∧
        t.Every (ExactAt coreProgram rd)) ∧
        t.KSpecOnIO coreProgram guestTk (fun A ↦ ∃ b, (b, A) ∈ t.accs coreProgram guestTk)
          (fun ins outs ↦ ins 0 = S.H.S ∧ outs 0 = S.H.S') ∧ t.TokOwn coreProgram guestTk ∧
        t.PlainIn coreProgram guestTk (Main.RegionL ((S.honQ bs sqE tk).vt pv).Lin))
      (Tables.vtMax fs W.vt) :=
  CompleteAtDTBR.monoVM (Tables.verify_tables_completeAtWWRKS hκ (S.H_run hbl).1 (S.H_shape hbl) (S.H_dims hbl).1
    (S.H_dims hbl).2 (S.vtB bs sqE pv) W.vt W.vtW) le_rfl
    fun rd t _ hlow hlin hv ⟨⟨⟨hw, σ, ks, e, hq⟩, hK, hL⟩, hKS, hTO, hPI⟩ ↦ by
      subst e
      exact ⟨⟨⟨hw, vt_honest_vsPvt rfl rfl rfl hq hv, hK, hL⟩, Tree.every_node.mpr
        ⟨hE _ _ _ _ _ _ _ _ (S.H_run hbl).1 (S.H_shape hbl) hq (hlow.mono hκ) hlin hv,
          everyKids_of_callees_ok find_vt vt_callees_ok hv⟩⟩, hKS, hTO, hPI⟩

end ChildSegs

end
end LeanVM.Guest.B1.VerifySub
