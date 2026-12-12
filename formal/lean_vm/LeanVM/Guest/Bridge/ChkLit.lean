/-
  LeanVM.Guest.Bridge.ChkLit

  `bridge_chk%`: the kernel's checks `scripts/bridge-cert/alloc.py` writes for each function,
  written once here so that the generated modules state them in one line.
-/

module

public meta import Lean.Elab.Command

/-!
# A function's bridge checks in one line

`bridge_chk% «k» [«c₀», …] extra fast?` is `Fn.«k».chk`: `k` passes its allocation, witness and computed hints'
checks (`Bridge.FnChk`, its callees `c₀, …` by index, its hint-only cells `extra`), and its data the jump cells'
(`Bridge.jcDataD`), from their kernel forms decided at once (`Bridge.fnChkJc_of_K`, the computed hints' by a trie when
`fast`; `fnChkJcK` itself, not its copy `fnChkJcK.kc`, whose terms over a long body nest past the kernel's depth); with
`lit`, over its context with its tables written out (`Fn.«k».alignLit`, `Bridge.fnChkJc_of_L`). Unhygienic: names resolve where the macro is written (in
`namespace LeanVM.Guest`).
-/

public section

namespace LeanVM.Guest.ChkLit

open Lean

/-- `Fn.«k».s`. -/
meta def fnDot (k : TSyntax `ident) (s : Name) : TSyntax `ident := mkIdent (`Fn ++ k.getId ++ s)

set_option hygiene false in
/-- `bridge_chk% «k» [«c₀», …] extra fast?`: `k`'s allocation, witness and computed hints pass their checks, and its
data the jump cells', from one kernel decision (`Fn.«k».chk`); `lit`: over `Fn.«k».alignLit`. -/
macro "bridge_chk% " k:ident "[" cs:ident,* "]" ex:term:max fast:("fast")? lit:(&"lit")? :
    command => do
  let idx := cs.getElems.map (fnDot · `idx)
  let b ← if fast.isSome then `(true) else `(false)
  let pf ← if lit.isSome then
      `(Bridge.fnChkJc_of_L $(fnDot k `alignLit_eq) (c := $(fnDot k `idx)) rfl
        (by rw [← Bridge.fnChkJcL.kc_eq]; decide +kernel))
    else
      `(Bridge.fnChkJc_of_K (fast := $b) (c := $(fnDot k `idx)) rfl (by decide +kernel))
  `(theorem $(fnDot k `chk) :
        Bridge.FnChk alignCtx fs core plumb code.code $(fnDot k `advice) [$idx,*] $ex cert.locs ∧
          Bridge.jcDataD plumb fs (cert.withPows Data.powTree) $ex core code.code ($(fnDot k `idx) == 1) = true :=
      $pf)

end LeanVM.Guest.ChkLit

end
