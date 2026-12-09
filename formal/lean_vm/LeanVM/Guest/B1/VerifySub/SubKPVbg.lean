/-
  LeanVM.Guest.B1.VerifySub.SubKPVbg

  `verify_sub`'s `verify_bus_gkr` callee at the deployed frame sizes, decorated at its states, reading, but by its
  token loads, only in its words or off its token cells, its leaves' buffer off them.
-/

module

public import LeanVM.Guest.B1.VerifySub.SubKOKids
public import LeanVM.Guest.B1.VerifySub.SubKP
public import LeanVM.Guest.B1.Gkr.VbgPlain

/-!
# `verify_bus_gkr` in `verify_sub`, its plain reads

`ChildSegs.vbg_kidKP`, `vsKidKP_vbg_fs`: `ChildSegs.vbg_kidK`, `vsKidK_vbg_fs` with each tree also reading, but by its
token loads, only in the callee's words or in its own buffers off its token cells (`Tree.PlainIn`), its leaves'
buffer, its third result, holding no token cell of it (`Tables.VbgRetsOff`), by
`verify_bus_gkr_completeAtTBKSOP`.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Guest.Memory LeanVM.Guest.EndExec

@[expose] public section

namespace ChildSegs

variable {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)

variable {cert : FnId → V → ℕ}

/-- **`verify_bus_gkr` on the honest child, exact, decorated and reading off its token cells**, from the bus
challenges' end to the tables' start. -/
theorem vbg_kidKP (hbl : bytecode.length = 2 ^ 23) {fs : FnId → ℕ} {κ : ℕ} (hκ : 6 ≤ κ) (W : VsWordsOs fs)
    (bs : List ℕ) (sqE : ℕ) (tk : ℕ → E) (Q : VsKidSlots) (pv : List (List E × Main.Layout)) :
    CompleteAtDTBR fs cert κ fn_idx% «verify_bus_gkr» ((S.kids bs sqE tk Q).getD 8 noKid pv).Lin
      ((S.kids bs sqE tk Q).getD 8 noKid pv).args ((S.kids bs sqE tk Q).getD 8 noKid pv).Out
      (fun rd t => (t.Every (ExactAt coreProgram rd) ∧ KSlot (S.vsIO.getD 8 fun _ _ => True) t) ∧
        t.PlainIn coreProgram guestTk (Main.RegionL ((S.kids bs sqE tk Q).getD 8 noKid pv).Lin) ∧
        Tables.VbgRetsOff rd t)
      (Tables.vbgMax fs W.vbg) := by
  have hd := S.d_bounds hbl
  have hrun : RunsTo (Tables.gkrPhase S.d) ⟨S.s3.state, []⟩ S.xsG S.rG S.s4 := by
    rw [← fs_eta (S.s3_pend hbl)]; exact S.runG
  exact (Tables.verify_bus_gkr_completeAtTBKSOP (by omega) (by omega) hκ hrun (tk 1) (ptr sqE * gen ^ winTabAt)
    (ptr (vb bs 1)) (cG bs) (vb bs 5) (fun _ ↦ tk 2) (fun _ ↦ 0) W.vbg.hL W.vbg.h8).monoV
    (Tables.vbgBound_le_vbgMax W.vbg (by have : guest_const% COUNT_BITS = 33 := rfl; omega))
    fun _ _ _ hv ht => ⟨⟨ht.1.1, LeanVM.Guest.B1.Tree.KSpecOnIO.toAccs hv ht.1.2.1, tokCover_of_tokOwn ht.1.2.2⟩,
      ht.2⟩

end ChildSegs

/-- **`verify_bus_gkr` in `verify_sub` at the deployed instance**, decorated at its states, reading in its words or
off its token cells, its leaves' buffer off them. -/
theorem vsKidKP_vbg_fs : VsKidKP LeanVM.Guest.B2C.fs LeanVM.Guest.B2C.cert 16 8 fn_idx% «verify_bus_gkr»
    (Tables.vbgMax LeanVM.Guest.B2C.fs LeanVM.Guest.Count.vsWordsOs.vbg) (fun rd t => RetsOff rd [2] 3 t) :=
  fun {_} hbl {_ _} S bs sqE tk Q pv =>
    (S.vbg_kidKP hbl (by norm_num) LeanVM.Guest.Count.vsWordsOs bs sqE tk Q pv).monoV le_rfl
      fun _ _ _ _ ht => ⟨ht.1, ht.2.1, fun args rets hv j hj => by
        rw [List.mem_singleton.mp hj]
        exact ht.2.2 args rets hv⟩

end
end LeanVM.Guest.B1.VerifySub
