/-
  LeanVM.Guest.CoreMode.Fn.child_claim_list_mono.MonoDefs

  The checks behind the gap walk's table reads, at each entry size: `child_claim_list_mono`'s
  parameters and call sites, its callees' callers, and the residual a read of the walk leaves.
-/

module

public import LeanVM.Guest.CoreMode.Fam.LinkDefs
public import LeanVM.Guest.B1.Digest.ListFns
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«child_claim_list_mono__L»
public import LeanVM.Guest.Data.NameStrings

/-!
# The gap walk's table reads

The guest compiles the gap walk at each entry size (`W : ListFns`, `B1.Digest.listFnsAll`), the
bodies of `child_claim_list_mono` alike but for their callees. `W.mono` holds `entries`, `region`,
`limit` in its parameters `0`, `1`, `3` (its frame's cells `2`, `3`, `5`), and calls its frame loops
and its last claims at fixed arguments (`monoOriginB`): the big frames' loop (`W.monoLoop0`) on
`chain`, the groups' (`W.monoLoop1`) on `mid`, and the last claims (`W.monoLast`) on `last`
(`monoMlArgs`). Its callees are called only by it or, a loop, by itself, and it only by
`W.childDigest` (`monoCallersOf`, the callers' check `callersG` of `monoCallers`, every size's).
-/

namespace LeanVM.Guest.Res

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.B1.Digest (ListFns listFnsAll)

@[expose] public section

/-- The gap walk's frame loops. -/
def monoLoops (W : ListFns) : List FnId := [W.monoLoop0, W.monoLoop1]

/-- **A gap walk's callees and their callers**: the frame loops and the last claims called by
`W.mono`, it by `W.childDigest`. -/
def monoCallersOf (W : ListFns) : List (FnId × FnId) :=
  (monoLoops W ++ W.monoLast).map (·, W.mono) ++ [(W.mono, W.childDigest)]

/-- **The gap walks' callees and their callers**, at every entry size. -/
noncomputable def monoCallers : List (FnId × FnId) := listFnsAll.flatMap monoCallersOf

theorem monoCallersOf_mem {W : ListFns} (hW : W ∈ listFnsAll) {p : FnId × FnId}
    (hp : p ∈ monoCallersOf W) :
    p ∈ monoCallers :=
  List.mem_flatMap.mpr ⟨W, hW, hp⟩

/-- The last claims' arguments: the last record, the region, the mark, the bound. -/
noncomputable def monoMlArgs : List V :=
  [.n (valf% «child_claim_list_mono» "last"), .n (valf% «child_claim_list_mono» "region"),
    .n (valf% «child_claim_list_mono» "base"), .n (valf% «child_claim_list_mono» "limit_g")]

/-- A call site of `W.mono`'s callees: the frame loops and the last claims at their arguments. -/
noncomputable def monoSiteB (W : ListFns) (f : FnId) (args _rets : List V) : Bool :=
  (f != W.monoLoop0 ||
    args == [.n (valf% «child_claim_list_mono» "s4#2"), .n (valf% «child_claim_list_mono» "bigs"),
      .n (valf% «child_claim_list_mono» "chain"), .n (valf% «child_claim_list_mono» "base")]) &&
  (f != W.monoLoop1 ||
    args == [.n (valf% «child_claim_list_mono» "s6#2"), .n (valf% «child_claim_list_mono» "groups"),
      .n (valf% «child_claim_list_mono» "mid"), .n (valf% «child_claim_list_mono» "base")]) &&
  (!W.monoLast.contains f || args == monoMlArgs)

/-- **`W.mono`'s check**: no loop, its parameters, its call sites. -/
noncomputable def monoOriginB (W : ListFns) : Bool :=
  !(coreOf W.mono).loop &&
  decide ((coreOf W.mono).params = [.n (valf% «child_claim_list_mono» "entries_ptr"),
    .n (valf% «child_claim_list_mono» "region"), .n (valf% «child_claim_list_mono» "base"),
    .n (valf% «child_claim_list_mono» "limit_g"), .n (valf% «child_claim_list_mono» "bigs"),
    .n (valf% «child_claim_list_mono» "groups"), .n (valf% «child_claim_list_mono» "rest")]) &&
  sitesB (monoSiteB W) (coreOf W.mono).body

/-- A frame loop's check: no call of itself before its tail. -/
noncomputable def monoLoopB (f : FnId) : Bool :=
  match coreProgram.find? f with
  | some fn => !(Stmt.blockCallees (loopBody fn)).contains f
  | none => false

/-- The last claims are no loops. -/
noncomputable def monoMlB (W : ListFns) : Bool :=
  W.monoLast.all fun f => match coreProgram.find? f with
    | some fn => !fn.loop
    | none => true

end

end LeanVM.Guest.Res
