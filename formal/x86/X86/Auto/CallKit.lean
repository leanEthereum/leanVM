module

public import X86.Auto.VcL
public import X86.Auto.RulesCallW
public import X86.Auto.CalleesV
public import X86.Auto.EvArith
public import X86.Auto.ViewFn
public meta import Lean.Elab.Tactic
public meta import X86.Auto.VcL
public meta import X86.Auto.EvArith

/-!
# A call site's bookkeeping, generic

- `auto_callW hA hspec hok P' (pre (tac))?`: a call leaf by `At2H.callStackW`, its three obligations as goals `pre`
  (`st1 hm hk hdf hal`), `foot` and `post` (`st1 st2 hm hq`), the continuation closed by `auto_closeL`; `tac` runs
  after `intro st1 hl` (facts from the leaf's conditions `hl`).
- `auto_args hA hm [r, …] (with b)?`: each register at a leaf (`hm : Match env S d`) as a value, named by the
  register (`hdi`, `hsi`, `hdx`, `hcx`, `h8`, `h9`, `hsp`, …): a frame pointer `fb m0 fsz + o`, a pointer into
  another region its base plus `o` (an entry register as the entry's value), a named value `g j` (the entry's value
  below 16), else the walk's term evaluated (`reg_of`); the frame's base written `b` if given (the function's name
  for it).
- `fr_word hA hm o (: t)? as h`: the frame word at `o` at a leaf, `h : word d (fb m0 fsz + o) = v`: the leaf's store if
  it wrote one, else the cut's template if it knows it (the leaf missing it, decided); a frame pointer evaluated, `t`
  given (a named term its own lemma evaluates) kept as `t.eval env`; `with b` as in `auto_args`.
-/

namespace X86.Auto

open X86.Sym X86.Cfg

@[expose] public section

section
variable [XHostV] {k : Nat} {m0 : MachineData} {fsz : Nat} {O : List (BitVec 64 × Nat)} {A : Cut2H}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState} {S : SState}

/-- A frame pointer's value. -/
theorem At2H.evFr (hA : At2H k m0 fsz O A P g st) {sz : Nat} (hr : A.rs[0]? = some (17, sz)) (o : Nat) :
    (Sym.ptr 0 (o : Int)).eval (A.envAt k g st.data) = V.fb m0 fsz + BitVec.ofNat 64 o := by
  rw [eval_ptr (by show (A.regions g)[0]? = _; rw [Cut.regions_get, hr]; rfl) o, At2H.frameBase hA]

/-- **A frame word a leaf stored** (`loadSym`, decided). -/
theorem At2H.frWord (hA : At2H k m0 fsz O A P g st) (hm : Match (A.envAt k g st.data) S st'.data) {sz : Nat}
    (hr : A.rs[0]? = some (17, sz)) {o : Nat} (hle : o + 8 ≤ sz) {t : Sym} (ht : loadSym S.mem 0 o 8 = t) :
    word st'.data.dmem (V.fb m0 fsz + BitVec.ofNat 64 o) = t.eval (A.envAt k g st.data) := by
  rw [show V.fb m0 fsz = g 17 from (At2H.frameBase hA).symm]
  exact V.At2H.leafWord hA hm hr hle ht

/-- **A frame word the cut's template knows and the leaf misses** (`avoid`, decided). -/
theorem At2H.frKnown (hA : At2H k m0 fsz O A P g st) (hm : Match (A.envAt k g st.data) S st'.data) {sz : Nat}
    (hr : A.rs[0]? = some (17, sz)) {o : Nat} {t : Sym} (hw : (⟨0, o, 8, t⟩ : Write) ∈ A.words) (ho : o + 8 ≤ sz)
    (hav : avoid A.toCut 0 o (o + 8) (limOf S) = true) :
    word st'.data.dmem (V.fb m0 fsz + BitVec.ofNat 64 o) = t.eval (A.envAt k g st.data) := by
  have hk := At2H.leafKeep hA hm hr ho hav
  rw [show V.fb m0 fsz = g 17 from (At2H.frameBase hA).symm, ← V.At2H.knownW hA hw hr rfl]
  exact word_congr fun i hi => hk _ (by rw [show o + 8 - o = 8 by omega]; exact V.in_off _ hi)

/-- A register holding a pointer into region `r` at a leaf, its base a value `v`. -/
theorem At2H.argPV (hm : Match (A.envAt k g st.data) S st'.data) {r j sz : Nat} (hr : A.rs[r]? = some (j, sz))
    (q : Reg64) (o : Nat) (h : S.reg q = some (.ptr r (o : Nat))) {v : BitVec 64} (hv : g j = v) :
    st'.data.regs.get64 q = v + BitVec.ofNat 64 o := by
  rw [← hv]
  exact V.At2H.argP hm hr q o h

/-- A register holding a named value at a leaf, the value `v`. -/
theorem At2H.argVV (hm : Match (A.envAt k g st.data) S st'.data) (q : Reg64) (j : Nat)
    (h : S.reg q = some (.var j)) {v : BitVec 64} (hv : g j = v) : st'.data.regs.get64 q = v :=
  (hm.regs q _ h).trans hv

end

end

open Lean Meta Elab Tactic

/-- The hypothesis name for a register's value. -/
meta def regHyp (n : Name) : String :=
  match n.getString! with
  | "rax" => "hax" | "rbx" => "hbx" | "rcx" => "hcx" | "rdx" => "hdx" | "rsi" => "hsi" | "rdi" => "hdi"
  | "rsp" => "hsp" | "rbp" => "hbp" | s => "h" ++ s.drop 1

/-- The `Fixed` lemma naming ghost `j < 16` as an entry register. -/
meta def fixedLemma : Nat → Option Name
  | 0 => ``Fixed.rax | 1 => ``Fixed.rbx | 2 => ``Fixed.rcx | 3 => ``Fixed.rdx | 4 => ``Fixed.rsi
  | 5 => ``Fixed.rdi | 6 => ``Fixed.rsp | 7 => ``Fixed.rbp | 8 => ``Fixed.r8 | 9 => ``Fixed.r9
  | 10 => ``Fixed.r10 | 11 => ``Fixed.r11 | 12 => ``Fixed.r12 | 13 => ``Fixed.r13 | 14 => ``Fixed.r14
  | 15 => ``Fixed.r15 | _ => none

/-- A natural-number literal of a normal form, or none. -/
meta partial def natLit? (e : Expr) : Option Nat :=
  match e with
  | .lit (.natVal n) => some n
  | _ => if e.isAppOfArity ``OfNat.ofNat 3 then natLit? e.appFn!.appArg! else none

/-- An integer literal `Int.ofNat n` of a normal form, or none. -/
meta def intNat? (e : Expr) : Option Nat :=
  if e.isAppOfArity ``Int.ofNat 1 then natLit? e.appArg! else none

/-- `(j, sz)` with `A.rs[r]? = some (j, sz)`, by the kernel. -/
meta def regionOf (A : Expr) (r : Nat) : MetaM (Nat × Nat) := do
  let q ← mkAppM ``GetElem?.getElem? #[← mkAppM ``Cut.rs #[← mkAppM ``Cut2.toCut #[← mkAppM ``Cut2H.toCut2 #[A]]],
    mkNatLit r]
  let t ← kernNorm q
  unless t.isAppOf ``Option.some do throwError "auto_args: no region {r}{indentExpr t}"
  let p := t.appArg!
  match natLit? p.appFn!.appArg!, natLit? p.appArg! with
  | some j, some sz => return (j, sz)
  | _, _ => throwError "auto_args: region {r} not a literal{indentExpr p}"

/-- The `At2H` hypothesis' cut and `Match` hypothesis' state. -/
meta def cutAndState (hA hm : Expr) : MetaM (Expr × Expr) := do
  let tA ← whnfR (← instantiateMVars (← inferType hA))
  unless tA.isAppOfArity ``At2H 9 do throwError "not an At2H{indentExpr tA}"
  let tm ← whnfR (← instantiateMVars (← inferType hm))
  unless tm.isAppOfArity ``Match 4 do throwError "not a Match{indentExpr tm}"
  return (tA.getAppArgs[5]!, tm.getAppArgs[2]!)

/-- `auto_args hA hm [r, …]`: each register's value at a leaf, named by the register. -/
syntax (name := autoArgs) "auto_args " term:max term:max " [" term,* "]" (" with " term:max)? : tactic

elab_rules : tactic
  | `(tactic| auto_args $hA $hm [$rs,*] $[with $base]?) => withMainContext do
    let (A, S) ← cutAndState (← elabTerm hA none) (← elabTerm hm none)
    for r in rs.getElems do
      let rE ← elabTerm r (mkConst ``Reg64)
      let some rn := (← whnf rE).constName? | throwError "auto_args: not a register{indentExpr rE}"
      let h := mkIdent (Name.mkSimple (regHyp rn))
      let t ← kernNorm (mkApp2 (mkConst ``SState.reg) S rE)
      unless t.isAppOf ``Option.some do throwError "auto_args: no term in {rn}"
      let v := t.appArg!
      if v.isAppOfArity ``Sym.ptr 2 then
        let some ri := natLit? v.appFn!.appArg! | throwError "auto_args: region not a literal"
        let some o := intNat? v.appArg! | throwError "auto_args: offset not a literal{indentExpr v}"
        let (j, sz) ← regionOf A ri
        let oS := Syntax.mkNumLit (toString o)
        if ri == 0 && j == 17 then
          let pf ← `(V.At2H.argFr $hA $hm (sz := $(Syntax.mkNumLit (toString sz))) rfl $r $oS (by decide +kernel))
          match base with
          | some b => evalTactic (← `(tactic| have $h:ident : _ = $b + BitVec.ofNat 64 $oS := $pf))
          | none => evalTactic (← `(tactic| have $h:ident := $pf))
        else
          let riS := Syntax.mkNumLit (toString ri)
          let jS := Syntax.mkNumLit (toString j)
          let szS := Syntax.mkNumLit (toString sz)
          match fixedLemma j with
          | some f =>
            evalTactic (← `(tactic| have $h:ident := At2H.argPV $hm (r := $riS) (j := $jS) (sz := $szS) rfl $r $oS
              (by decide +kernel) ($(mkIdent f) (At2H.fixed $hA))))
          | none =>
            evalTactic (← `(tactic| have $h:ident := At2H.argPV $hm (r := $riS) (j := $jS) (sz := $szS) rfl $r $oS
              (by decide +kernel) rfl))
          if o == 0 then evalTactic (← `(tactic| try rw [BitVec.add_zero] at $h:ident))
      else if v.isAppOfArity ``Sym.var 1 then
        let some j := natLit? v.appArg! | throwError "auto_args: not a literal ghost"
        let jS := Syntax.mkNumLit (toString j)
        match fixedLemma j with
        | some f => evalTactic (← `(tactic| have $h:ident := At2H.argVV $hm $r $jS (by decide +kernel)
            ($(mkIdent f) (At2H.fixed $hA))))
        | none => evalTactic (← `(tactic| have $h:ident := At2H.argVV $hm $r $jS (by decide +kernel) rfl))
      else
        evalTactic (← `(tactic| reg_of $hm $r as $h:ident))
      evalTactic (← `(tactic| try dsimp only [reg] at $h:ident))

/-- A term as syntax: a pointer `ptr r o` written with `o` a cast literal (`At2H.evFr`'s form), else the term. -/
meta def symSyntax (t : Expr) : TermElabM Term := do
  if t.isAppOfArity ``Sym.ptr 2 then
    if let (some r, some o) := (natLit? t.appFn!.appArg!, intNat? t.appArg!) then
      return ← `(Sym.ptr $(Syntax.mkNumLit (toString r)) (($(Syntax.mkNumLit (toString o)) : Nat) : Int))
  Term.exprToSyntax t

/-- `fr_word hA hm o (: t)? as h`: the frame word at `o` at a leaf, `h : word d (fb m0 fsz + o) = v` (`v` the term
`t`, checked, evaluated by its own lemma, if given). -/
syntax (name := frWordTac) "fr_word " term:max term:max num (" : " term:max)? " as " ident (" with " term:max)? :
  tactic

elab_rules : tactic
  | `(tactic| fr_word $hA $hm $o $[: $tG]? as $h $[with $base]?) => withMainContext do
    let hAE ← elabTerm hA none
    let (A, S) ← cutAndState hAE (← elabTerm hm none)
    let (j, sz) ← regionOf A 0
    unless j == 17 do throwError "fr_word: region 0 is not the frame"
    let szS := Syntax.mkNumLit (toString sz)
    let ld ← kernNorm (mkAppN (mkConst ``loadSym) #[← mkAppM ``SState.mem #[S], mkNatLit 0, mkNatLit o.getNat,
      mkNatLit 8])
    let isLoad := ld.isAppOfArity ``Sym.load 3
    if isLoad then
      let ws ← kernNorm (← mkAppM ``Cut.words #[← mkAppM ``Cut2.toCut #[← mkAppM ``Cut2H.toCut2 #[A]]])
      let some w := ((ws.listLit?.map (·.2)).getD []).find? fun w =>
          w.isAppOfArity ``Write.mk 4 && natLit? w.getAppArgs[0]! == some 0 &&
            natLit? w.getAppArgs[1]! == some o.getNat && natLit? w.getAppArgs[2]! == some 8
        | throwError "fr_word: the leaf misses frame word {o.getNat} and the template does not know it"
      let tS ← match tG with
        | some t => pure t
        | none => symSyntax w.getAppArgs[3]!
      evalTactic (← `(tactic| have $h:ident := At2H.frKnown $hA $hm (sz := $szS) rfl (o := $o) (t := $tS)
        (by decide +kernel) (by decide) (by decide +kernel)))
    else
      match tG with
      | some t => evalTactic (← `(tactic| have $h:ident := At2H.frWord $hA $hm (sz := $szS) rfl (o := $o) (t := $t)
          (by decide) (by decide +kernel)))
      | none =>
        let tS ← symSyntax ld
        evalTactic (← `(tactic| have $h:ident := At2H.frWord $hA $hm (sz := $szS) rfl (o := $o) (t := $tS)
          (by decide) (by decide +kernel)))
    unless tG.isSome do
      evalTactic (← `(tactic| first
        | rw [At2H.evFr $hA (sz := $szS) rfl] at $h:ident
        | simp only [ev_var, vars_envAt] at $h:ident
        | ev_arith at $h:ident
        | skip))
    if let some b := base then
      evalTactic (← `(tactic| rw [show V.fb _ _ = $b from rfl] at $h:ident))

/-- `auto_callW hA hspec hok P' (pre (tac))?`: a call leaf by `At2H.callStackW`, goals `pre`, `foot`, `post`. -/
syntax "auto_callW " term:max term:max term:max term:max (&" pre " "(" tacticSeq ")")? : tactic

macro_rules
  | `(tactic| auto_callW $hA $hs $hok $P $[pre ($t)]?) => do
    let t ← match t with
      | some t => pure t
      | none => `(Lean.Parser.Tactic.tacticSeq| skip)
    let (st1, hl, hm, hk, hdf, hal, st2, hq, h) := (mkIdent `st1, mkIdent `hl, mkIdent `hm, mkIdent `hk,
      mkIdent `hdf, mkIdent `hal, mkIdent `st2, mkIdent `hq, mkIdent `h)
    `(tactic| (
      intro $st1 $hl
      ($t)
      refine (At2H.callStackW $hA $hs $hok rfl (P' := $P) (fun $st1 $hm $hk $hdf _ _ $hal => ?pre)
        (fun $st1 $st2 $hm $hq => ?foot) (fun $st1 $st2 $hm $hq _ => ?post) $st1 $hl).mono fun _ $h => ?close
      case' close => auto_closeL $h []))

end X86.Auto
