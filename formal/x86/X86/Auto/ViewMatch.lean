module

public import X86.Auto.ViewVec
public import X86.Auto.ViewCall
public import X86.Auto.ViewSpec
public meta import Lean.Elab.Tactic
public meta import X86.Sym

/-!
# Matching and arguments without index lists

`sep_sub h [s…] using [c…]`: a callee's `Sep d own' ro'` from the caller's `h : Sep d own ro`. Each callee cell is
matched to the first caller cell that contains it (owned cells to owned cells, read-only cells anywhere), the index
lists are found by the search. A cell is inside its container by `wi_refl` (reducible), a closer `c` of the list, or
either after `simp only [s…]` (register facts, accessors to unfold).

`pre_v h [s…] using [c…]`: a view-native precondition (`Sep` first, then pure facts), each field by `h`, `sep_sub`,
`assumption`, `omega` (also after `simp only [s…]`) or a closer; fields none of them prove are left, in order.

`leaf_regs hA hm [h := .rdi, …] [s…]`: at a leaf `hm : Match env S d`, `h : reg d .rdi = …` read off the walk's state
(a ghost, a ghost plus a literal, a region pointer, a literal; checked by the kernel), rewritten by `s…`; RSP as
`rspOf d`.

`facts h`: every field of the structure `h` that is a `≤`, `<` or `=` between naturals, as a hypothesis (the bounds
`omega` needs).

`in_lim0 hA [s…]`: `At2H.callV`'s `hG` (each cell the callee writes besides its window in the call's dirty ranges):
each cell, after `simp only [s…]`, a frame piece `fb + o` of `l` bytes, by `At2H.inLim0` with `lo = o`, `hi = o + l`.

`call_b hV hq [s…] using [c…] as hV' hk`: the views after a callee's view-native postcondition (`PostB`: `Views.callB`
with its block, `PostN`: `Views.callN`), the index list of its written cells found as `sep_sub` finds one.
-/

namespace X86.Auto.V

open Lean Elab Tactic Meta

/-- The simp arguments of a list of terms. -/
meta def simpArgs (hs : Syntax.TSepArray `term ",") : MacroM (Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) :=
  hs.getElems.mapM fun h => `(Lean.Parser.Tactic.simpLemma| $h:term)

/-- `wi_close [s…] using [c…]`: a `Wi c' c` goal by `wi_refl` or a hypothesis `c`, at reducible transparency, before
or after `simp only [s…]`. -/
syntax "wi_close" " [" term,* "]" " using " "[" term,* "]" : tactic

macro_rules
  | `(tactic| wi_close [$hs,*] using [$cs,*]) => do
    let mut t ← `(tactic| with_reducible exact wi_refl _)
    for c in cs.getElems.reverse do
      t ← `(tactic| first | with_reducible exact $c | $t:tactic)
    let ss ← simpArgs hs
    `(tactic| first | $t:tactic | (simp only [$ss,*]; $t:tactic))

/-- `match_known [s…] using [c…]`: an `All2 (WIn L) I L'` with `I` known, each cell by `wi_close`. -/
syntax "match_known" " [" term,* "]" " using " "[" term,* "]" : tactic

macro_rules
  | `(tactic| match_known [$hs,*] using [$cs,*]) =>
    `(tactic| repeat' (first | exact All2.nil | refine All2.cons ⟨_, rfl, ?_⟩ ?_ | wi_close [$hs,*] using [$cs,*]))

@[expose] public section
variable [AllocModel] {d : DataMem} {own ro : List Rng}

/-- `Sep.sub` with the matchings first. -/
theorem Sep.sub2 (h : Sep d own ro) {own' ro' : List Rng} (I J : List Nat) (ho : All2 (WIn own) I own')
    (hr : All2 (WIn (own ++ ro)) J ro') (hI : I.Nodup) (hJ : ∀ j ∈ J, j ∉ I) : Sep d own' ro' :=
  h.sub hI ho hr hJ

end

/-- Each closer as a hypothesis normalized by `simp only [s…]`. -/
meta def closerHyps (ss : Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) (cs : Array Term) : TacticM (Array Term) :=
  cs.mapM fun c => do
    let n := mkIdent (← mkFreshUserName `hw)
    evalTactic (← `(tactic| have $n := $c))
    if ss.size > 0 then evalTactic (← `(tactic| try simp only [$ss,*] at $n:ident))
    return n

/-- A list literal's elements (up to `whnf`). -/
meta partial def listElems (e : Expr) : MetaM (Array Expr) := do
  let e ← whnf e
  match e.getAppFnArgs with
  | (``List.cons, #[_, a, t]) => return #[a] ++ (← listElems t)
  | (``List.nil, _) => return #[]
  | _ => throwError "match: not a list literal: {e}"

/-- Whether `tac` proves `Wi c' c` (state restored). -/
meta def wiOk (cp c : Expr) (tac : TSyntax `tactic) : TacticM Bool := do
  let s ← saveState
  try
    let g ← mkFreshExprMVar (mkApp2 (mkConst ``X86.Auto.V.Wi) cp c)
    setGoals [g.mvarId!]
    evalTactic tac
    let ok := (← getUnsolvedGoals).isEmpty
    s.restore
    return ok
  catch _ =>
    s.restore
    return false

/-- The index lists of a matching: each callee cell's first container among `cand`, owned ones injectively. -/
meta def findIdx (own' : Array Expr) (L : Array Expr) (cand : Array Nat) (avoid : Array Nat) (inj : Bool)
    (tac : TSyntax `tactic) : TacticM (Array Nat) := do
  let mut used := avoid
  let mut out := #[]
  for c' in own' do
    let mut found := none
    for i in cand do
      if used.contains i then continue
      if ← wiOk c' L[i]! tac then
        found := some i
        break
    let some i := found | throwError "match: no container for {c'}"
    out := out.push i
    if inj then used := used.push i
  return out

/-- `match_cells [s…] using [c…]` on `All2 (WIn L) I L'` (`I` known), the closers normalized like the goals. -/
syntax "match_cells" (" [" term,* "]")? (" using " "[" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| match_cells $[[$hs?,*]]? $[using [$cs?,*]]?) => withMainContext do
    let hs : Syntax.TSepArray `term "," := hs?.getD {}
    let ids ← closerHyps (← liftMacroM (simpArgs hs)) ((cs?.map (·.getElems)).getD #[])
    evalTactic (← `(tactic| match_known [$hs,*] using [$ids,*]))

/-- `sep_sub h [s…] using [c…]`: `Sep d own' ro'` from `h : Sep d own ro`, the index lists found. Each closer `c` (a
`Wi` fact) is normalized by `simp only [s…]` first, like the goals, then matched at reducible transparency. -/
syntax "sep_sub " term:max (" [" term,* "]")? (" using " "[" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| sep_sub $h $[[$hs?,*]]? $[using [$cs?,*]]?) => do
    let hs : Syntax.TSepArray `term "," := hs?.getD {}
    let ids ← withMainContext <| closerHyps (← liftMacroM (simpArgs hs)) ((cs?.map (·.getElems)).getD #[])
    withMainContext do
      let goal ← whnfR (← instantiateMVars (← getMainTarget))
      unless goal.isAppOf ``X86.Auto.V.Sep do throwError "sep_sub: not a Sep goal"
      let hT ← whnfR (← instantiateMVars (← inferType (← elabTerm h none)))
      let ga := goal.getAppArgs
      let ha := hT.getAppArgs
      let own' ← listElems ga[ga.size - 2]!
      let ro' ← listElems ga[ga.size - 1]!
      let own ← listElems ha[ha.size - 2]!
      let ro ← listElems ha[ha.size - 1]!
      let tac ← `(tactic| wi_close [$hs,*] using [$ids,*])
      let I ← findIdx own' own (Array.range own.size) #[] true tac
      let rest := (Array.range own.size).filter (!I.contains ·)
      let J ← findIdx ro' (own ++ ro) ((Array.range ro.size).map (· + own.size) ++ rest) I false tac
      let lit (xs : Array Nat) : TermElabM Term := do
        let ns := xs.map fun i => Syntax.mkNumLit (toString i)
        `([$ns,*])
      evalTactic (← `(tactic| exact Sep.sub2 $h $(← lit I) $(← lit J) (by match_known [$hs,*] using [$ids,*])
        (by match_known [$hs,*] using [$ids,*]) (by decide) (by decide)))

/-- `pre_v h [s…] using [c…]`: a view-native precondition's fields; those left are the goals, in order. -/
syntax "pre_v " term:max (" [" term,* "]")? (" using " "[" term,* "]")? : tactic

macro_rules
  | `(tactic| pre_v $h $[[$hs?,*]]? $[using [$cs?,*]]?) => do
    let hs : Syntax.TSepArray `term "," := hs?.getD {}
    let cs : Syntax.TSepArray `term "," := cs?.getD {}
    let ss ← simpArgs hs
    let mut t ← `(tactic| skip)
    for c in cs.getElems.reverse do
      t ← `(tactic| first | exact $c | $t:tactic)
    `(tactic| (constructor <;> first
      | exact $h
      | sep_sub $h [$hs,*]
      | assumption
      | omega
      | (simp only [$ss,*] at *; omega)
      | (simp only [$ss,*]; $t:tactic; done)
      | $t:tactic))

/-- The `Sym` a register holds in a walk's state (an abbreviation's literal), head-normalized. -/
meta def regSym (S r : Expr) : MetaM (Option Expr) := do
  let v ← whnf (mkApp2 (mkConst ``X86.Sym.SState.reg) S r)
  match v.getAppFnArgs with
  | (``Option.some, #[_, x]) => return some (← whnf x)
  | _ => return none

meta def natOf (e : Expr) : MetaM Nat := do
  match ← evalNat (← whnf e) with
  | some n => return n
  | none => throwError "leaf_regs: not a literal: {e}"

meta def intOf (e : Expr) : MetaM Nat := do
  let e ← whnf e
  match e.getAppFnArgs with
  | (``Int.ofNat, #[n]) => natOf n
  | _ => throwError "leaf_regs: not a nonnegative offset: {e}"

/-- `leaf_regs hA hm [h := r, …] [s…]`: each register's value at the leaf, by the shape the walk's state gives it. -/
syntax "leaf_regs " term:max term:max " [" (ident " := " term),* "]" (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| leaf_regs $hA $hm [$[$ns := $rs],*] $[[$ss?,*]]?) => withMainContext do
    let hmT ← whnfR (← instantiateMVars (← inferType (← elabTerm hm none)))
    let some S := (hmT.getAppArgs)[hmT.getAppNumArgs - 2]? | throwError "leaf_regs: not a Match"
    for (n, r) in ns.zip rs do
      let rE ← elabTerm (← `(($r : Reg64))) none
      let some x ← regSym S rE | throwError "leaf_regs: {r} unknown at the leaf"
      let lit (k : Nat) : TSyntax `num := Syntax.mkNumLit (toString k)
      let pf ← match x.getAppFnArgs with
        | (``X86.Sym.var, #[j]) =>
          `(At2H.argV $hm $r $(lit (← natOf j)) (by decide +kernel))
        | (``X86.Sym.bin, #[_, _, a, b]) => do
          let a ← whnf a
          let b ← whnf b
          match a.getAppFnArgs, b.getAppFnArgs with
          | (``X86.Sym.var, #[j]), (``X86.Sym.lit, #[c]) | (``X86.Sym.lit, #[c]), (``X86.Sym.var, #[j]) =>
            `(At2H.argA $hm $r $(lit (← natOf j)) $(lit (← natOf c)) (by decide +kernel))
          | _, _ => throwError "leaf_regs: {r} holds {x}"
        | (``X86.Sym.ptr, #[ri, o]) => do
          let ri ← natOf ri
          let o ← intOf o
          if ri == 0 then `(At2H.reg0 $hA rfl $hm (r := $r) $(lit o) (by decide +kernel))
          else `(At2H.argP $hm (r := $(lit ri)) rfl $r $(lit o) (by decide +kernel))
        | (``X86.Sym.lit, #[c]) =>
          `(($hm).regs $r (.lit $(lit (← natOf c))) (by decide +kernel) |>.trans (ev_lit _ _))
        | _ => throwError "leaf_regs: {r} holds {x}"
      if r.raw.isOfKind ``Lean.Parser.Term.dotIdent && r.raw[1].getId == `rsp then
        evalTactic (← `(tactic| have $n : X86.rspOf _ = _ := $pf))
      else
        evalTactic (← `(tactic| have $n := $pf))
      if let some ss := ss? then
        if ss.getElems.size > 0 then
          let ss ← ss.getElems.mapM fun h => `(Lean.Parser.Tactic.simpLemma| $h:term)
          evalTactic (← `(tactic| try simp only [$ss,*] at $(mkIdent n.raw.getId):ident))

/-- `facts h`: each `Nat` comparison among the fields of `h`'s structure as a hypothesis. -/
syntax "facts " term:max : tactic

elab_rules : tactic
  | `(tactic| facts $h) => withMainContext do
    let t ← whnfR (← instantiateMVars (← inferType (← elabTerm h none)))
    let some n := t.getAppFn.constName? | throwError "facts: not a structure"
    let some _ := getStructureInfo? (← getEnv) n | throwError "facts: {n} is not a structure"
    for f in getStructureFields (← getEnv) n do
      let e ← elabTerm (← `(($h).$(mkIdent f):ident)) none
      let ty ← instantiateMVars (← inferType e)
      let nat (i : Nat) := ty.getAppArgs[i]?.any (·.isConstOf ``Nat)
      if ty.isAppOfArity ``LE.le 4 && nat 0 || ty.isAppOfArity ``LT.lt 4 && nat 0 ||
          ty.isAppOfArity ``Eq 3 && nat 0 then
        evalTactic (← `(tactic| have := ($h).$(mkIdent f):ident))

/-- A frame piece's offset and length: `x + BitVec.ofNat 64 o` (else offset 0) and a literal length. -/
meta def pieceOf (x l : Expr) : MetaM (Nat × Nat) := do
  let some l ← evalNat (← whnf l) | throwError "in_lim0: not a literal length: {l}"
  let o ← match (← whnfR x).getAppFnArgs with
    | (``HAdd.hAdd, #[_, _, _, _, _, b]) => match b.getAppFnArgs with
      | (``BitVec.ofNat, #[_, o]) => pure ((← evalNat (← whnf o)).getD 0)
      | _ => pure 0
    | _ => pure 0
  return (o, l)

syntax "in_lim0 " term:max (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| in_lim0 $hA $[[$hs?,*]]?) => do
    let ss ← liftMacroM (simpArgs (hs?.getD {}))
    evalTactic (← `(tactic| simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]))
    evalTactic (← `(tactic| repeat' apply And.intro))
    for g in ← getGoals do
      setGoals [g]
      let a ← mkFreshUserName `a
      let ha ← mkFreshUserName `ha
      evalTactic (← `(tactic| intro $(mkIdent a):ident $(mkIdent ha):ident))
      if ss.size > 0 then evalTactic (← `(tactic| try simp only [$ss,*] at $(mkIdent ha):ident))
      let (o, l) ← withMainContext do
        let t ← instantiateMVars (← inferType (← getLocalDeclFromUserName ha).toExpr)
        match t.getAppFnArgs with
        | (``X86.Auto.V.In, #[c, _]) => match (← whnfR c).getAppFnArgs with
          | (``Prod.mk, #[_, _, x, l]) => pieceOf x l
          | _ => throwError "in_lim0: not a cell: {c}"
        | (``X86.InRange, #[x, l, _]) => pieceOf x l
        | _ => throwError "in_lim0: {t}"
      let lo := Syntax.mkNumLit (toString o)
      let hi := Syntax.mkNumLit (toString (o + l))
      evalTactic (← `(tactic| first
        | exact At2H.inLim0 $hA rfl (lo := $lo) (hi := $hi) (by decide) (by decide) $(mkIdent ha)
        | exact At2H.inLim0 $hA rfl (lo := $lo) (hi := $hi) (by decide) (by decide)
            (by simpa only [BitVec.add_zero, BitVec.ofNat_eq_ofNat, Nat.sub_zero] using $(mkIdent ha))))

/-- `call_b hV hq [s…] using [c…] as hV' hk`: `Views.callB`/`callN` with the written cells' containers found. -/
syntax "call_b " term:max term:max (" [" term,* "]")? (" using " "[" term,* "]")? " as " ident ident : tactic

elab_rules : tactic
  | `(tactic| call_b $hV $hq $[[$hs?,*]]? $[using [$cs?,*]]? as $v $k) => do
    let hs : Syntax.TSepArray `term "," := hs?.getD {}
    let ids ← withMainContext <| closerHyps (← liftMacroM (simpArgs hs)) ((cs?.map (·.getElems)).getD #[])
    withMainContext do
      let qT ← whnfR (← instantiateMVars (← inferType (← elabTerm hq none)))
      let vT ← whnfR (← instantiateMVars (← inferType (← elabTerm hV none)))
      let blk := qT.isAppOf ``X86.Auto.V.PostB
      unless blk || qT.isAppOf ``X86.Auto.V.PostN do throwError "call_b: not a PostB/PostN: {qT}"
      let qa := qT.getAppArgs
      let F ← listElems qa[if blk then qa.size - 3 else qa.size - 1]!
      let va := vT.getAppArgs
      let L ← listElems (← mkAppM ``HAppend.hAppend #[va[va.size - 3]!, va[va.size - 1]!])
      let tac ← `(tactic| wi_close [$hs,*] using [$ids,*])
      let I ← findIdx F L (Array.range L.size) #[] true tac
      let ns := I.map fun i => Syntax.mkNumLit (toString i)
      let lit ← `([$ns,*])
      let m ← `(by match_known [$hs,*] using [$ids,*])
      if blk then
        evalTactic (← `(tactic| obtain ⟨$v, $k⟩ := Views.callB $hV $hq (I := $lit) $m (by
          first | decide | omega | exact Nat.mul_pos (by decide) (Nat.two_pow_pos _))))
      else
        evalTactic (← `(tactic| obtain ⟨$v, $k⟩ := Views.callN $hV $hq (I := $lit) $m))

end X86.Auto.V
