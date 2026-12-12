/-
  LeanVM.Guest.CoreMode.FrameLit

  `frame_fn%`: the declarations `scripts/core-mode/frame_gen.py` writes for each function on the core
  route checked whole, written once here so that the generated modules state them in a line or two.
-/

module

public meta import Lean.Elab.Command
public meta import Lean.Elab.Term

/-!
# A routed function's frame walk in one line

`frame_fn% «k» n [«m₀», …]` followed by optional clauses is

* `noncomputable def Fn.«k».envC : Mode.Env := CoreMode.envOf [Fn.«m₀».csig, …]`, its callees;
* `noncomputable def Fn.«k».funC : Mode.Fun := ⟨Fn.«k».entry, n, Fn.«k».csig, .nil, fnz, .nil, main, .nil⟩`;
* `noncomputable def Fn.«k».frameFun : CoreMode.FFun`, its frame walk's data: facts
  `{ env := env, fpOne := fpOne, pows := fpows, scaled := scaled }`, entry, length `n`, signature,
  the callees' signatures `sigs` (the callees' by default, `.nil` for none), the halting pc, the
  hints `advice.2.2`, `nzr`, `tidx`, `arms`, `calls`, the pairing's oracle `pairO` (and its list, which
  the walk reads as bits) and stores `pairS`, no cut (stride `1`, no entries), its fresh cells (`0`, none, by
  default);
* `noncomputable def Fn.«k».frameSl : List ℕ`, the stores' list (`offs_list%`);
* `theorem Fn.«k».frameOk : CoreMode.frameOk frameFun code.chunks.flatten = true`, from the kernel's
  check of the walk written for it (`CoreMode.FK.frameOkK`, `FrameKEq.lean`), decided on its copy
  (`FrameFast.lean`); or, with `whole`, `theorem Fn.«k».frameSO`, the stores and the oracle the tries of
  their lists, the core route deciding the walk with its own checks of the walk's states in one
  evaluation (`CoreMode.frameCoreK`, `FaRetK.lean`).

The clauses, each when it is not the default: `sigs [«m₀», …]`, `env e`, `fpOne`, `scaled l`,
`nzr t`, `tidx t`, `arms t`, `calls t`, `fnz t` (`.nil` by default), `main` (`false`), `whole`, `fresh b`.
Unhygienic: it expands to the text the generator wrote before, its names resolved where it is written (in
`namespace LeanVM.Guest`), so its elaboration is the same.
-/

public section

namespace LeanVM.Guest.FrameLit

open Lean

/-- `offs_list% c`: the list `l` of a definition `c := CoreMode.offsT l` (the pairing's oracle and
stores), the same term, so that `c = CoreMode.offsT (offs_list% c)` holds by `rfl`. -/
syntax (name := offsList) "offs_list% " ident : term

open Lean Elab Term in
@[term_elab offsList] meta def elabOffsList : TermElab := fun stx _ ↦ do
  let n ← realizeGlobalConstNoOverloadWithInfo stx[1]
  let some v := ((← getEnv).find? n).bind (·.value?) | throwError "offs_list%: {n} has no value"
  match v.getAppFnArgs with
  | (`LeanVM.Guest.CoreMode.offsT, #[l]) => return l
  | _ => throwError "offs_list%: {n} is not `CoreMode.offsT l`"

/-- `Fn.«k».s`. -/
meta def fnDot (k : TSyntax `ident) (s : Name) : TSyntax `ident := mkIdent (`Fn ++ k.getId ++ s)

/-- `frame_fn% «k» n [«m₀», …] clauses`: `k`'s frame interface, frame walk data and the kernel's
check of its walk. -/
syntax (name := frameFn) "frame_fn% " ident num "[" ident,* "]" (&" sigs" "[" ident,* "]")?
  (&" env" term:max)? (&" fpOne")? (&" scaled" term:max)? (&" nzr" term:max)? (&" tidx" term:max)?
  (&" arms" term:max)? (&" calls" term:max)? (&" fnz" term:max)? (&" main")? (&" whole")? (&" fresh" term:max)? :
  command

set_option hygiene false in
macro_rules
  | `(frame_fn% $k $n [$ms,*] $[sigs [$ss,*]]? $[env $e]? $[fpOne%$fp]? $[scaled $sc]? $[nzr $nz]? $[tidx $ti]?
      $[arms $ar]? $[calls $ca]? $[fnz $fz]? $[main%$mn]? $[whole%$wh]? $[fresh $fr]?) => do
    let csig (m : TSyntax `ident) := fnDot m `csig
    let ms := ms.getElems
    let ss := (ss.map (·.getElems)).getD ms
    let sigsT ← if ss.isEmpty then `(.nil) else `((CoreMode.sigTrie [$(ss.map csig),*]))
    let nil ← `(.nil)
    let e ← e.getDM `([])
    let sc ← sc.getDM `([])
    let fr ← fr.getDM `(0)
    let fpT ← if fp.isSome then `(true) else `(false)
    let mainT ← if mn.isSome then `(true) else `(false)
    let chk ← if wh.isSome then
        `(set_option maxRecDepth 100000 in
          theorem $(fnDot k `frameSO) : frameFun.S = CoreMode.offsT frameSl ∧ frameFun.O = CoreMode.offsT frameFun.Ol :=
            ⟨rfl, rfl⟩)
      else
        `(set_option maxRecDepth 100000 in
          theorem $(fnDot k `frameOk) : CoreMode.frameOk frameFun code.chunks.flatten = true :=
            CoreMode.FK.frameOk_of_K (Sl := frameSl) rfl rfl (by rw [← CoreMode.FK.frameOkK.kc_eq]; decide +kernel))
    `(noncomputable def $(fnDot k `envC) : Mode.Env := CoreMode.envOf [$(ms.map csig),*]
      noncomputable def $(fnDot k `funC) : Mode.Fun :=
        ⟨$(fnDot k `entry), $n, $(fnDot k `csig), .nil, $(fz.getD nil), .nil, $mainT, .nil⟩
      noncomputable def $(fnDot k `frameFun) : CoreMode.FFun :=
        ⟨{ env := $e, fpOne := $fpT, pows := fpows, scaled := $sc }, $(fnDot k `entry), $n, $(fnDot k `csig),
          $sigsT, CoreMode.haltPc, advice.2.2, $(nz.getD nil), $(ti.getD nil), $(ar.getD nil), $(ca.getD nil),
          $(fnDot k `pairO), (offs_list% $(fnDot k `pairO)), $(fnDot k `pairS),
          1, .nil, $fr⟩
      noncomputable def $(fnDot k `frameSl) : List Nat := offs_list% $(fnDot k `pairS)
      $chk:command)

end LeanVM.Guest.FrameLit

end
