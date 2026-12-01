module

public import X86.Pilot.WdcRgExit

/-!
# `verifier::whir::derive_config`: the contract keeping the registry's invariant

`WdcLv.specLv`'s composition over the steps that carry `RgI`: `PostLv`, and `Alloc.RegInv` kept (`PostRg`), so a
caller holding it (hence `Reg0`) across the call still holds it.
-/

namespace X86.Pilot.WdcRg

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Cfg X86.Code.F.Whir_derive_config_72b21fcd
open X86.Pilot.WdcModel X86.Pilot.WdcEntryKit X86.Pilot.WdcGrow X86.Pilot.WdcLv

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- **The contract keeping the registry's invariant**: placed anywhere, `derive_config(log_n, log_inv_rate)` returns as
the Rust does, every entry of the registry at a byte of the entry's data memory as it was, `RegInv` kept (`PostRg`),
libc's allocator and `grow_one` succeeding. -/
theorem specRg {k : Nat} (hp : Placed code k)
    (hmal : Spec (Labels.label "malloc") MallocPre (NonNull MallocPost))
    (hfree : Spec (Labels.label "free") FreePre FreePost)
    (hgrow : Spec (Labels.label gL) (GrowOne.PreNN 8 8) (GrowOne.Post 8 8)) :
    Spec (Host.addrOf k) Pre PostRg := by
  intro m hpre
  have toRet : ∀ st, RetRg m st → st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ PostRg m st.data :=
    fun _ h => h
  refine Eventually.mono ?_ toRet
  refine Eventually.bind (entryRg hp hpre) fun st h => ?_
  rcases h with hR | ⟨hT, hi⟩
  · exact .done _ hR
  refine Eventually.bind (stepTRg hp hmal hpre hT hi) fun st h => ?_
  refine Eventually.bind (stepARg hp hmal hpre h.1 h.2) fun st ⟨pF, h, hi⟩ => ?_
  refine Eventually.bind (stepBRg hp hpre h hi) fun st h => ?_
  exact Sym.loop (Q := RetRg m) (fun n s => ∃ L, n = rounds (nOf m) - L ∧ AtH k m L s ∧ RgI m s.data.dmem)
    (fun _ s ⟨L, hn, hH, hi⟩ => Eventually.bind (stepHRg hp hgrow hpre hH hi) fun s1 ⟨h1, i1⟩ =>
      Eventually.bind (h1.elim (fun hG => stepGRg hp hpre hG i1) (fun hP => .done _ ⟨hP, i1⟩)) fun s2 h2 =>
        Eventually.bind (stepPRg hp hgrow hpre h2.1 h2.2) fun s3 h3 =>
          Eventually.bind (stepQRg hp hpre h3.1 h3.2) fun s4 h4 => by
            rcases h4 with h4 | ⟨hL, h4, i4⟩ | ⟨h4, i4⟩
            · exact .done _ (.inl h4)
            · exact .done _ (.inr ⟨rounds (nOf m) - (L + 1), by omega, L + 1, rfl, h4, i4⟩)
            · exact Eventually.mono (stepERg hp hfree hpre h4 i4) fun _ h => .inl h) ⟨1, rfl, h.1, h.2⟩

end

end

end X86.Pilot.WdcRg
