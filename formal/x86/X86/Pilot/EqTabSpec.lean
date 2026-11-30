module

public import X86.Pilot.EqTabExit3
public import X86.Pilot.EqTabCalloc

/-!
# `multilinear::eq_table`: the contract

By recursion on `n` (`Spec.rec_placed`): the entry, then below 16 variables the tail jump to `eq_table_serial`, else
`low` inline, the recursive call over `r[10..]`, `malloc`, `dispatch` over `New_call_38`, both frees, the return.
-/

namespace X86.Pilot.EqTab

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.EqTabWalks
open X86.Code.F.Multilinear_eq_table
open X86.Pilot.EqTableSerial (nOf)

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **`eq_table`'s contract**, given `eq_table_serial`'s, the allocator's, `dispatch`'s and the task's. -/
theorem spec {D k : Nat} (hp : Placed code k)
    (hser : Spec (Labels.label serialL) EqTableSerial.Pre EqTableSerial.Post)
    (hcal : Spec (Labels.label "calloc") CallocPre (NonNull CallocPost))
    (hmal : Spec (Labels.label "malloc") MallocPre (NonNull MallocPost))
    (hfree : Spec (Labels.label "free") FreePre FreePost) (hd : DispatchKit.DispatchSpec D)
    (h38 : Spec (Labels.label taskL) NC38.Pre NC38.Post) : Spec (Host.addrOf k) (Pre D) (Post D) :=
  Spec.rec_placed hp entry_at nOf fun n hself m ⟨hpre, hn⟩ =>
    Eventually.bind (entry hp hpre hser hcal) fun st h1 => by
      rcases h1 with hr | ⟨h16, q, hB⟩
      · exact .done _ hr
      · exact Eventually.bind (toRec hp hpre h16 st hB) fun st2 hR =>
          Eventually.bind (recStep hself hpre hn h16 st2 hR) fun st3 ⟨_, h85⟩ =>
          Eventually.bind (mallocStep hp hmal hpre h16 st3 h85) fun st4 ⟨_, h102⟩ =>
          Eventually.bind (dispStep hp hd h38 hpre h16 st4 h102) fun st5 h116 =>
          Eventually.bind (freeH hp hfree hpre h16 st5 h116) fun st6 h121 =>
          Eventually.bind (freeL hp hfree hpre h16 st6 h121) fun st7 h126 =>
          exitR hp hpre st7 h126

end

end

end X86.Pilot.EqTab
