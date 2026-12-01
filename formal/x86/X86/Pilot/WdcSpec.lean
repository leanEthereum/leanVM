module

public import X86.Pilot.WdcEntry
public import X86.Pilot.WdcAlloc2
public import X86.Pilot.WdcExit2

/-!
# `verifier::whir::derive_config`: the contract

The entry and its `Err(WhirShape)`, the table's read and the two `malloc`s, then the loop by `Sym.loop` on
`rounds - L`: each turn pushes a rate (`grow_one` when full) and a fold, and the last turn's exit returns
`Err(QueryCountLadder)` (both vectors freed) or `Ok`.
-/

namespace X86.Pilot.WdcSpec

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Cfg X86.Code.F.Whir_derive_config_72b21fcd
open X86.Pilot.WdcModel X86.Pilot.WdcEntryKit X86.Pilot.WdcEntry X86.Pilot.WdcAlloc X86.Pilot.WdcAlloc2
open X86.Pilot.WdcGrow X86.Pilot.WdcLoop X86.Pilot.WdcLoop2 X86.Pilot.WdcExit X86.Pilot.WdcExit2

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- **The contract**: placed anywhere, `derive_config(log_n, log_inv_rate)` returns as the Rust does (`Post`),
libc's allocator and `grow_one` succeeding. -/
theorem spec {k : Nat} (hp : Placed code k)
    (hmal : Spec (Labels.label "malloc") MallocPre (NonNull MallocPost))
    (hfree : Spec (Labels.label "free") FreePre FreePost)
    (hgrow : Spec (Labels.label gL) (GrowOne.PreNN 8 8) (GrowOne.Post 8 8)) :
    Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  have toRet : ∀ st, Ret m st → st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data :=
    fun _ h => h
  refine Eventually.mono ?_ toRet
  refine Eventually.bind (entry hp hpre) fun st h => ?_
  rcases h with hR | hT
  · exact .done _ hR
  refine Eventually.bind (stepT hp hmal hpre hT) fun st h => ?_
  refine Eventually.bind (WdcAlloc2.stepA hp hmal hpre h) fun st ⟨pF, h⟩ => ?_
  refine Eventually.bind (stepB hp hpre h) fun st h => ?_
  exact Sym.loop (Q := Ret m) (fun n s => ∃ L, n = rounds (nOf m) - L ∧ AtH k m L s)
    (fun _ s ⟨L, hn, hH⟩ => Eventually.bind (stepH hp hgrow hpre hH) fun s1 h1 =>
      Eventually.bind (h1.elim (fun hG => stepG hp hpre hG) (fun hP => .done _ hP)) fun s2 h2 =>
        Eventually.bind (stepP hp hgrow hpre h2) fun s3 h3 =>
          Eventually.bind (stepQ hp hpre h3) fun s4 h4 => by
            rcases h4 with h4 | ⟨hL, h4⟩ | h4
            · exact .done _ (.inl h4)
            · exact .done _ (.inr ⟨rounds (nOf m) - (L + 1), by omega, L + 1, rfl, h4⟩)
            · exact Eventually.mono (stepE hp hfree hpre h4) fun _ h => .inl h) ⟨1, rfl, h⟩

end

end

end X86.Pilot.WdcSpec
