module

public import X86.Pilot.WdcLvSpec
public import X86.Pilot.WdcApExit

/-!
# `verifier::whir::derive_config`: the contract with the registry kept and the configuration's blocks apart

`WdcLv.specLv`'s composition with `entryAp` and `stepQAp`; the error path (`AtE`) holds `ApX` vacuously.
-/

namespace X86.Pilot.WdcAp

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Cfg X86.Code.F.Whir_derive_config_72b21fcd
open X86.Pilot.WdcModel X86.Pilot.WdcEntryKit X86.Pilot.WdcGrow X86.Pilot.WdcExit X86.Pilot.WdcLv

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- **The contract with the configuration's blocks apart**: `WdcLv.specLv`'s, and on `Ok` the rates' block and the
folds' block apart (`ApX`). -/
theorem specAp {k : Nat} (hp : Placed code k)
    (hmal : Spec (Labels.label "malloc") MallocPre (NonNull MallocPost))
    (hfree : Spec (Labels.label "free") FreePre FreePost)
    (hgrow : Spec (Labels.label gL) (GrowOne.PreNN 8 8) (GrowOne.Post 8 8)) :
    Spec (Host.addrOf k) Pre (fun m m' => PostLv m m' ∧ ApX m m') := by
  intro m hpre
  have toRet : ∀ st, RetAp m st →
      st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ (PostLv m st.data ∧ ApX m st.data) :=
    fun _ h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩
  refine Eventually.mono ?_ toRet
  refine Eventually.bind (entryAp hp hpre) fun st h => ?_
  rcases h with hR | ⟨hT, hi⟩
  · exact .done _ hR
  refine Eventually.bind (stepTLv hp hmal hpre hT hi) fun st h => ?_
  refine Eventually.bind (stepALv hp hmal hpre h.1 h.2) fun st ⟨pF, h, hi⟩ => ?_
  refine Eventually.bind (stepBLv hp hpre h hi) fun st h => ?_
  exact Sym.loop (Q := RetAp m) (fun n s => ∃ L, n = rounds (nOf m) - L ∧ AtH k m L s ∧ LvI m s.data.dmem)
    (fun _ s ⟨L, hn, hH, hi⟩ => Eventually.bind (stepHLv hp hgrow hpre hH hi) fun s1 ⟨h1, i1⟩ =>
      Eventually.bind (h1.elim (fun hG => stepGLv hp hpre hG i1) (fun hP => .done _ ⟨hP, i1⟩)) fun s2 h2 =>
        Eventually.bind (stepPLv hp hgrow hpre h2.1 h2.2) fun s3 h3 =>
          Eventually.bind (stepQAp hp hpre h3.1 h3.2) fun s4 h4 => by
            rcases h4 with h4 | ⟨hL, h4, i4⟩ | ⟨h4, i4⟩
            · exact .done _ (.inl h4)
            · exact .done _ (.inr ⟨rounds (nOf m) - (L + 1), by omega, L + 1, rfl, h4, i4⟩)
            · exact Eventually.mono (stepELv hp hfree hpre h4 i4) fun _ h => .inl ⟨h, fun _ hq => absurd hq h4.ql⟩)
      ⟨1, rfl, h.1, h.2⟩

end

end

end X86.Pilot.WdcAp
