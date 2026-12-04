/-
  LeanVM.Guest.Bridge.ChkLit

  `bridge_chk%`: the kernel's checks `scripts/bridge-cert/alloc.py` writes for each function,
  written once here so that the generated modules state them in one line.
-/

module

public meta import Lean.Elab.Command

/-!
# A function's bridge checks in one line

`bridge_chk% «k» [«c₀», …] extra fast?` is `Fn.«k».bridge`: `k` passes its allocation, witness and computed
hints' checks (`Bridge.FnChk`, its callees `c₀, …` by index, its hint-only cells `extra`), from their kernel
forms decided at once (`Bridge.fnChk_of_K`, the computed hints' by a trie when `fast`). Unhygienic: names
resolve where the macro is written (in `namespace LeanVM.Guest`).
-/

public section

namespace LeanVM.Guest.ChkLit

open Lean

/-- `Fn.«k».s`. -/
meta def fnDot (k : TSyntax `ident) (s : Name) : TSyntax `ident := mkIdent (`Fn ++ k.getId ++ s)

set_option hygiene false in
/-- `bridge_chk% «k» [«c₀», …] extra fast?`: `k`'s allocation, witness and computed hints pass their checks. -/
macro "bridge_chk% " k:ident "[" cs:ident,* "]" ex:term:max fast:("fast")? : command => do
  let idx := cs.getElems.map (fnDot · `idx)
  let b ← if fast.isSome then `(true) else `(false)
  `(theorem $(fnDot k `bridge) :
        Bridge.FnChk alignCtx fs core plumb code.code $(fnDot k `advice) [$idx,*] $ex cert.locs :=
      Bridge.fnChk_of_K (fast := $b) (c := $(fnDot k `idx)) rfl (by rw [← Bridge.fnChkK.kc_eq]; decide +kernel))

end LeanVM.Guest.ChkLit

end
