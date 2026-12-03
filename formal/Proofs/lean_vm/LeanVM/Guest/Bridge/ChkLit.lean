/-
  LeanVM.Guest.Bridge.ChkLit

  `alloc_chk%`: the kernel's checks `scripts/bridge-cert/alloc.py` writes for each function,
  written once here so that the generated modules state them in one line.
-/

module

public meta import Lean.Elab.Command

/-!
# A function's bridge checks in one line

`alloc_chk% «k» [«c₀», …]` is `k`'s four allocation checks (`allocShapeOk`, `allocOk`, `curBodyOk`, `frOk`
with its callees `c₀, …` by index), each `… = true` by the kernel. Unhygienic: names resolve where the macro is
written (in `namespace LeanVM.Guest`). Each decides a kernel form (`Bridge/AllocFast.lean`, and `Bridge.frChkT`
over the callees' rows by index) and concludes through `Bridge.allocShape_of_K`, `Bridge.allocRest_of_K`,
`Bridge.curBody_of_K` (its count of allocation atoms from the other two) and `Bridge.frChk_of_rows`, `allocOk`
reading the loop flag by index (`Bridge.loop_of_idx`).
-/

public section

namespace LeanVM.Guest.ChkLit

open Lean

/-- `Fn.«k».s`. -/
meta def fnDot (k : TSyntax `ident) (s : Name) : TSyntax `ident := mkIdent (`Fn ++ k.getId ++ s)

set_option hygiene false in
/-- `alloc_chk% «k» [«c₀», …]`: `k`'s allocation hints pass the check. -/
macro "alloc_chk% " k:ident "[" cs:ident,* "]" : command => do
  let idx := cs.getElems.map (fnDot · `idx)
  let adv := fnDot k `advice
  `(theorem $(fnDot k `allocShapeOk) : Bridge.allocShape core.body = true :=
      Bridge.allocShape_of_K (by decide +kernel)
    theorem $(fnDot k `allocOk) :
        Bridge.allocRest alignCtx fs core.loop plumb core.body code.code $adv = true := by
      rw [Bridge.loop_of_idx (c := $(fnDot k `idx)) (f := core) rfl (by decide +kernel)]
      exact Bridge.allocRest_of_K (by decide +kernel)
    theorem $(fnDot k `curBodyOk) : Bridge.curBody alignCtx plumb core.body code.code $adv = true :=
      Bridge.curBody_of_K $(fnDot k `allocShapeOk) $(fnDot k `allocOk) (by decide +kernel)
    theorem $(fnDot k `frOk) : Bridge.frChk alignCtx fs [$idx,*] core.params core.body $adv = true :=
      Bridge.frChk_of_rows (by decide +kernel))

end LeanVM.Guest.ChkLit

end
