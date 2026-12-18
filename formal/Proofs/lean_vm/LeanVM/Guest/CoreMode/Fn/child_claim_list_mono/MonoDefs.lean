/-
  LeanVM.Guest.CoreMode.Fn.child_claim_list_mono.MonoDefs

  The checks behind the gap walk's table reads: `child_claim_list_mono`'s cells and call sites,
  its callees' callers, and the residual a read of the walk leaves.
-/

module

public import LeanVM.Guest.CoreMode.Fam.LinkDefs
public import LeanVM.Guest.B1.Digest.MonoDefs
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«child_claim_list_mono»
public import LeanVM.Guest.Data.NameStrings

/-!
# The gap walk's table reads

`child_claim_list_mono` holds `entries`, `region`, `limit` in its parameters `0`, `1`, `3` (its
frame's cells `2`, `3`, `5`), and calls its frame loops and its last claims at fixed arguments
(`monoOriginB`): the big frames' loop (`_loop0`) on `chain`, the groups' (`_loop1`) on `mid`, and the
last claims on `last` (`monoMlArgs`). Its callees are called only by it or, a loop, by itself, and it
only by `child_claim_list_digest` (`monoCallers`, the callers' check `callersG`).
-/

namespace LeanVM.Guest.Res

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.B1.Digest (mlNames)

@[expose] public section

/-- **The gap walk's callees and their callers**: the frame loops and the last claims called by
`child_claim_list_mono`, it by `child_claim_list_digest`. -/
noncomputable def monoCallers : List (FnId × FnId) :=
  ([fn_idx% «child_claim_list_mono_loop0», fn_idx% «child_claim_list_mono_loop1»] ++ mlNames).map
      (·, fn_idx% «child_claim_list_mono») ++
    [(fn_idx% «child_claim_list_mono», fn_idx% «child_claim_list_digest»)]

/-- The last claims' arguments: the last record, the region, the mark, the bound. -/
noncomputable def monoMlArgs : List V :=
  [.n (val% «child_claim_list_mono» "last"), .n (val% «child_claim_list_mono» "region"),
    .n (val% «child_claim_list_mono» "base"), .n (val% «child_claim_list_mono» "limit_g")]

/-- A call site of `child_claim_list_mono`'s callees: the frame loops and the last claims at their
arguments. -/
noncomputable def monoSiteB (f : FnId) (args _rets : List V) : Bool :=
  (f != fn_idx% «child_claim_list_mono_loop0» ||
    args == [.n (val% «child_claim_list_mono» "s4#2"), .n (val% «child_claim_list_mono» "bigs"),
      .n (val% «child_claim_list_mono» "chain"), .n (val% «child_claim_list_mono» "base")]) &&
  (f != fn_idx% «child_claim_list_mono_loop1» ||
    args == [.n (val% «child_claim_list_mono» "s6#2"), .n (val% «child_claim_list_mono» "groups"),
      .n (val% «child_claim_list_mono» "mid"), .n (val% «child_claim_list_mono» "base")]) &&
  (!mlNames.contains f || args == monoMlArgs)

/-- **`child_claim_list_mono`'s check**: no loop, its parameters, its call sites. -/
noncomputable def monoOriginB : Bool :=
  !(fn% «child_claim_list_mono»).loop &&
  decide ((fn% «child_claim_list_mono»).params = [.n (val% «child_claim_list_mono» "entries_ptr"),
    .n (val% «child_claim_list_mono» "region"), .n (val% «child_claim_list_mono» "base"),
    .n (val% «child_claim_list_mono» "limit_g"), .n (val% «child_claim_list_mono» "bigs"),
    .n (val% «child_claim_list_mono» "groups"), .n (val% «child_claim_list_mono» "rest")]) &&
  sitesB monoSiteB (fn% «child_claim_list_mono»).body

/-- A frame loop's check: no call of itself before its tail. -/
noncomputable def monoLoopB (f : FnId) : Bool :=
  match coreProgram.find? f with
  | some fn => !(Stmt.blockCallees (loopBody fn)).contains f
  | none => false

/-- The last claims are no loops. -/
noncomputable def monoMlB : Bool :=
  mlNames.all fun f => match coreProgram.find? f with
    | some fn => !fn.loop
    | none => true

end

end LeanVM.Guest.Res
