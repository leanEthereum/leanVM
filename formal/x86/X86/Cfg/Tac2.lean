module

public import X86.Cfg.Tac
public meta import Lean.Elab.Tactic

/-!
# Step tactics, phase 2: a minimal context for every `omega`

`X86.Cfg.Tac`'s tactics run `omega` (and `omega` dischargers) over the whole context. In a large step lemma that is
slow when it succeeds, slower when it fails (every walk leaf that is not refuted, every rejected register candidate),
and broken by one fact `omega` cannot digest (`b + (w + c) ≤ 2 ^ 64` hits its recursion limit). The tactics here
take their arithmetic facts as an explicit list and run `omega` on those alone:

- `omega_only [h₁, …]`: clears every other proposition, normalizes `2 ^ k` literals and sums to the left, `omega`.
- `env_with [p₁, …, pₙ] [facts] (using [defs])?`: an environment's `WF` from its regions' `Mapped ∧ NoWrap` facts in
  order (no search), each pair apart by `omega_only [facts]`; `defs` unfold a named region list.
- `walk_open hp w hwf hpc hm (stops [s₁, …])? [rws] [facts] (as st hm hc hpc)?`: `walk_then`, the return addresses
  from the stop facts `sᵢ : l.stop = …` (a leaf of a family need not be literal), each leaf opened (`hpc'` kept a
  `Stop.Ok`, so `CallFrame.step` and call lemmas infer the environment), the leaves whose conditions (rewritten by
  `rws`) contradict `facts` closed.
- `leaf_only hc [rws] [facts]`: a leaf's arithmetic goal (or `False`) from its conditions and `facts`, sums and
  differences of numbers kept as numbers (`addN`, `mulN`, `subN`) and `% 2 ^ 64` dropped where the facts bound the
  number (`omega` alone often fails on the modulus: it has no dark shadow).
- `val_fast [rws] [facts]`, `reg_fast [rws] [facts]`: `val_auto`, `reg_auto` with `omega_only [facts]`.
- `frame_only [h₁, …] [facts] (using [defs])?`, `keep_only [h₁, …] [facts] (using [defs])?`: `frame_auto`, `keep_auto`
  with `omega_only [facts]` (also as the discharger).
- `match_with using [defs] [rws] [facts]`: `match_auto`, closing what it can by `val_fast` and alignments by
  `omega_only`, leaving the rest in order (never failing on an alias it cannot see).
-/

namespace X86.Cfg

open X86.Sym

@[expose] public section

/-- A 64-bit subtraction of numbers that does not wrap. -/
theorem subN {a b : Nat} (h : b ≤ a) :
    BinOp.apply .sub .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a - b) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits, Nat.reducePow]
  omega

end

section
open Lean Elab Tactic Meta

/-- Clears every proposition of the main goal's context except `keep` (and what cannot be cleared). -/
meta def clearPropsExcept (keep : Array FVarId) : TacticM Unit := withMainContext do
  let mut drop := #[]
  for d in (← getLCtx) do
    if d.isImplementationDetail || keep.contains d.fvarId then continue
    if ← isProp d.type then drop := drop.push d.fvarId
  let g ← (← getMainGoal).tryClearMany drop
  replaceMainGoal [g]

/-- `omega_only [h₁, …]`: `omega` over the given facts alone (terms or hypotheses), after clearing every other
proposition and normalizing `2 ^ k` literals and sums (`a + (b + c)` as `a + b + c`). -/
elab "omega_only" " [" ts:term,* "]" : tactic => withMainContext do
  let mut keep := #[]
  for t in ts.getElems do
    let e ← elabTerm t none
    if e.isFVar then
      keep := keep.push e.fvarId!
    else
      let (fv, g) ← (← getMainGoal).note `h_only e
      replaceMainGoal [g]
      keep := keep.push fv
  clearPropsExcept keep
  evalTactic (← `(tactic| try simp -failIfUnchanged only [Nat.reducePow, ← Nat.add_assoc] at *))
  -- `first` turns error recovery off, so an unprovable goal fails the tactic instead of being admitted.
  evalTactic (← `(tactic| all_goals (first | omega | fail "omega_only: omega failed")))

end

/-- `leaf_only hc [rws] [facts]`: an arithmetic goal (or `False`) from the leaf's conditions `hc` as numbers
(rewritten by `rws`: registers, loads) and `facts`, by `omega_only`. -/
macro "leaf_only " h:term:max " [" ts:Lean.Parser.Tactic.simpLemma,* "]" " [" fs:term,* "]" : tactic => `(tactic| (
  have hc' := $h
  simp -failIfUnchanged only [CondsOk, AllOf, SBool.eval, Sym.eval, eqN, ultN, andZ, rsp_fold, and_true, $ts,*] at hc'
  all_goals simp +zetaDelta -failIfUnchanged only [Env.ofMachine_regs, rsp_fold, $ts,*] at hc'
  all_goals simp -failIfUnchanged (disch := omega_only [$fs,*]) only [addN, mulN, subN] at hc'
  all_goals simp -failIfUnchanged only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.ult, Bool.and_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, beq_eq_false_iff_ne, decide_eq_true_eq,
    decide_eq_false_iff_not, ne_eq, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul,
    Width.bits, Nat.reducePow, ← BitVec.toNat_inj] at hc'
  all_goals simp -failIfUnchanged (disch := omega_only [$fs,*]) only [Nat.mod_eq_of_lt] at hc'
  all_goals omega_only [hc', $fs,*]))

/-- `env_with [p₁, …, pₙ] [facts] (using [defs])?`: `(Env.ofMachine d R vars ret).WF` from `pᵢ : Mapped d bᵢ nᵢ ∧
NoWrap bᵢ nᵢ` for the regions of `R` in order, each pair apart by `omega_only [facts]` (the places as numbers). -/
syntax "env_with" " [" term,* "]" " [" term,* "]" (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| env_with [$ps,*] [$fs,*] $[using [$ds,*]]?) => do
    let mut all ← `(tactic| exact trivial)
    for p in ps.getElems.reverse do
      all ← `(tactic| (refine ⟨?_, ?_⟩; exact $p; $all:tactic))
    let ds : Array (Lean.TSyntax `Lean.Parser.Tactic.simpLemma) := match ds with
      | some ds => ds.getElems
      | none => #[]
    `(tactic| (
      simp +zetaDelta -failIfUnchanged only [$ds,*]
      refine Env.wf_of ?_ ?_
      · simp only [Env.ofMachine_regions, Env.ofMachine_mem0, AllOf]
        $all:tactic
      simp only [Env.ofMachine_regions, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true, List.forall_mem_cons]
      repeat' apply And.intro
      all_goals first | exact trivial | (simp only [Apart]; omega_only [$fs,*])))

/-- `walk_open hp w hwf hpc hm (stops [s₁, …])? [rws] [facts] (as st hm hc hpc)?`: `walk_then` over `w`, the calls'
return addresses by the stop facts, each leaf opened (`st'`, `hm'`, `hc`, `hpc'` or the names given, the stop
rewritten in `hpc'`, still a `Stop.Ok`), the leaves `leaf_only hc [rws] [facts]` refutes closed. -/
syntax "walk_open " term:max term:max term:max term:max term:max (&" stops " "[" Lean.Parser.Tactic.simpLemma,* "]")?
  " [" Lean.Parser.Tactic.simpLemma,* "]" " [" term,* "]" (" as " ident ident ident ident)? : tactic

macro_rules
  | `(tactic| walk_open $hp $w $hwf $hpc $hm $[stops [$ss,*]]? [$ts,*] [$fs,*] $[as $a $b $c $d]?) => do
    let st := a.getD (Lean.mkIdent `st')
    let hm' := b.getD (Lean.mkIdent `hm')
    let hc := c.getD (Lean.mkIdent `hc)
    let hpc' := d.getD (Lean.mkIdent `hpc')
    let ss : Array (Lean.TSyntax `Lean.Parser.Tactic.simpLemma) := match ss with
      | some ss => ss.getElems
      | none => #[]
    `(tactic| (
      refine walk_then $hp $w $hwf ?_ $hpc $hm ?_
      · simp +zetaDelta -failIfUnchanged only [AllOf, Stop.RetOk, Env.ofMachine_ret, and_true, true_and, $ss,*]
        all_goals first | exact trivial | with_reducible rfl | rfl
      simp only [AllOf, and_true]
      repeat' apply And.intro
      all_goals
        intro $st:ident hl
        have $hm':ident := hl.1
        have $hc:ident := hl.2.1
        have $hpc':ident := hl.2.2
        clear hl
        dsimp -failIfUnchanged only at $hm':ident $hc:ident $hpc':ident
        simp -failIfUnchanged only [$ss,*] at $hpc':ident
      all_goals try (exfalso; leaf_only $hc [$ts,*] [$fs,*])))

/-- `val_fast [rws] [facts]`: `val_auto` with `omega_only [facts]`. -/
macro "val_fast" " [" ts:Lean.Parser.Tactic.simpLemma,* "]" " [" fs:term,* "]" : tactic => `(tactic| (
  val_norm [$ts,*]
  all_goals first
  | done
  | with_reducible rfl
  | with_reducible assumption
  | (apply BitVec.eq_of_toNat_eq
     simp -failIfUnchanged only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits, Nat.reducePow,
       $ts,*]
     omega_only [$fs,*])))

section
open Lean Elab Tactic Meta

/-- The rewrites of `d.regs.get64 q` that `Match` hypotheses and their walks' decided facts give (as `regCands`). -/
meta def regCands2 (d q : Expr) : TacticM (Array (TSyntax `term)) := do
  let mut exact := #[]
  let mut lists := #[]
  let lctx ← getLCtx
  for hm in lctx do
    if hm.isImplementationDetail then continue
    let t ← instantiateMVars hm.type
    unless t.getAppFn.constName? == some ``X86.Sym.Match do continue
    let args := t.getAppArgs
    unless args.size ≥ 3 && args.back! == d do continue
    let S := args[args.size - 2]!
    let hmS ← Term.exprToSyntax hm.toExpr
    let qS ← Term.exprToSyntax q
    for h in lctx do
      if h.isImplementationDetail then continue
      let ht ← instantiateMVars h.type
      let hS ← Term.exprToSyntax h.toExpr
      let some (_, l0, _) := ht.eq? | continue
      let l ← if l0.isAppOf ``List.all || l0.isAppOf ``X86.Sym.SState.reg || l0.isAppOf ``X86.Sym.csOk then pure l0
        else pure ((← unfoldDefinition? l0).getD l0)
      if l.getAppFn.constName? == some ``X86.Sym.SState.reg && l.getAppArgs.size == 2 &&
          l.getAppArgs[0]! == S && l.getAppArgs[1]! == q then
        exact := exact.push (← `(reg_of $hmS $hS))
      else if l.getAppFn.constName? == some ``X86.Sym.csOk && l.getAppArgs[0]! == S then
        if ← isDefEq (← whnf (mkApp (mkConst ``X86.calleeSaved) q)) (mkConst ``Bool.true) then
          lists := lists.push (← `(reg_cs $hmS $hS (q := $qS) rfl))
      else if l.getAppFn.constName? == some ``List.all && l.getAppArgs.size == 3 &&
          (l.find? (· == S)).isSome then
        let qs := l.getAppArgs[1]!
        let qsv ← if qs.isConst then pure ((← unfoldDefinition? qs).getD qs) else pure qs
        let some (_, elems) := (← instantiateMVars qsv).listLit? | continue
        unless elems.contains q do continue
        if let some c := qs.constName? then
          lists := lists.push (← `(reg_all $hmS $hS (q := $qS) (by simp [$(mkIdent c):ident])))
        else
          lists := lists.push (← `(reg_all $hmS $hS (q := $qS) (by simp)))
  return exact ++ lists

/-- `reg_fast [rws] [facts]`: `reg_auto` with `val_fast [rws] [facts]`; a walk fact may be a definition unfolding to a
kept list (`kp S qs`); else, through a callee, a hypothesis `∀ r, calleeSaved r = true → d.regs.get64 r = …` rewrites
the register to the caller's and `reg_fast` goes on there. -/
syntax "reg_fast" " [" Lean.Parser.Tactic.simpLemma,* "]" " [" term,* "]" : tactic

elab_rules : tactic
  | `(tactic| reg_fast [$ts,*] [$fs,*]) => withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  let some (_, lhs, _) := tgt.eq? | throwError "reg_fast: the goal is not an equation"
  let (d, q) ← if lhs.isAppOfArity ``X86.rspOf 1 then
      pure (lhs.appArg!, mkConst ``Reg64.rsp)
    else
      let args := lhs.getAppArgs
      unless args.size ≥ 2 do throwError "reg_fast: the left side is not a register read"
      pure (args[args.size - 2]!.appArg!, args.back!)
  evalTactic (← `(tactic| try unfold rspOf))
  withMainContext do
  let cs ← regCands2 d q
  let mut err := m!""
  for c in cs do
    let s ← saveState
    try
      focus <| withoutRecover do
        evalTactic (← `(tactic| rewrite [$c:term]))
        unless (← getGoals).isEmpty do evalTactic (← `(tactic| val_fast [$ts,*] [$fs,*]))
      return
    catch e =>
      err := err ++ m!"\n[{c}]: " ++ e.toMessageData
      s.restore
  for h in (← getLCtx) do
    if h.isImplementationDetail then continue
    let .forallE _ ty _ _ := (← instantiateMVars h.type) | continue
    unless ty.isConstOf ``Reg64 do continue
    let s ← saveState
    try
      focus <| withoutRecover do
        let hS ← Term.exprToSyntax h.toExpr
        let qS ← Term.exprToSyntax q
        evalTactic (← `(tactic| rewrite [$hS $qS rfl]))
        evalTactic (← `(tactic| reg_fast [$ts,*] [$fs,*]))
      return
    catch e =>
      err := err ++ m!"\n[{h.userName}]: " ++ e.toMessageData
      s.restore
  throwError "reg_fast: no walk fact closes the register's goal ({cs.size} tried; {d}, {q}): {err}"

end

/-- `frame_only [h₁, …] [facts] (using [defs])?`: `frame_auto` over `omega_only [facts]`. -/
syntax "frame_only" " [" term,+ "]" " [" term,* "]" (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| frame_only [$ts,*] [$fs,*] $[using [$ds,*]]?) => do
    let ts := ts.getElems
    let mut chain := ts[0]!
    for t in ts[1:] do
      chain ← `(SameOutside.trans $chain $t)
    let ds : Array (Lean.TSyntax `Lean.Parser.Tactic.simpLemma) := match ds with
      | some ds => ds.getElems
      | none => #[]
    `(tactic| (
      refine SameOutside.mono $chain fun p hp => ?_
      simp -failIfUnchanged only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, or_and_right,
        exists_or, exists_eq_left, Env.ofMachine_regions, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq, exists_and_left, exists_and_right, exists_eq_left', and_assoc, $ds,*]
        at hp ⊢
      all_goals revert hp
      all_goals simp -failIfUnchanged (disch := omega_only [$fs,*]) only [← add_ofNat_add, inRange_add_iff,
        inRange_iff, toNat_add_ofNat, Apart, NoWrap]
      all_goals intro hp
      all_goals omega_only [hp, $fs,*]))

/-- `keep_only [h₁, …] [facts] (using [defs])?`: `keep_auto` over `omega_only [facts]`. -/
syntax "keep_only" " [" term,+ "]" " [" term,* "]" (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| keep_only [$ts,*] [$fs,*] $[using [$ds,*]]?) => do
    let ts := ts.getElems
    let mut chain := ts[0]!
    for t in ts[1:] do
      chain ← `(SameOutside.trans $chain $t)
    let ds : Array (Lean.TSyntax `Lean.Parser.Tactic.simpLemma) := match ds with
      | some ds => ds.getElems
      | none => #[]
    `(tactic| (
      refine SameOutside.word $chain fun i hi hp => ?_
      simp -failIfUnchanged only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, or_and_right,
        exists_or, exists_eq_left, Env.ofMachine_regions, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq, exists_and_left, exists_and_right, exists_eq_left', and_assoc, $ds,*]
        at hp
      all_goals revert hp
      all_goals simp -failIfUnchanged (disch := omega_only [hi, $fs,*]) only [← add_ofNat_add, inRange_add_iff,
        inRange_iff, toNat_add_ofNat]
      all_goals intro hp
      all_goals omega_only [hi, hp, $fs,*]))

/-- `match_with using [defs] [rws] [facts]`: `Match (Env.ofMachine d R vars ret) S d` from `init` with aliases,
alignments and bounds (`S` after `defs` unfold, appends of known registers flattened): the regions by `rfl`, the
known registers and aliases by `val_fast`, an alignment by `omega_only` on the base as a number; what remains stays,
in order. -/
syntax "match_with" (" using " "[" ident,* "]")? " [" Lean.Parser.Tactic.simpLemma,* "]" " [" term,* "]" : tactic

macro_rules
  | `(tactic| match_with $[using [$ds,*]]? [$ts,*] [$fs,*]) => do
    let unf ← match ds with
      | some ds => if ds.getElems.isEmpty then `(tactic| skip) else `(tactic| delta $(ds.getElems)*)
      | none => `(tactic| skip)
    `(tactic| (
      $unf:tactic
      simp -failIfUnchanged only [List.cons_append, List.nil_append]
      repeat (first | refine Match.withAlias ?_ ?_ | refine Match.withAlign ?_ ?_ | refine Match.withBound ?_ ?_)
      refine match_ofMachine ?_ ?_ ?_ ?_ ?_
      all_goals try first
        | exact trivial
        | (show RegionsOk _ _; repeat (first | exact trivial | refine ⟨rfl, ?_⟩))
        | (apply align_nat rfl; omega_only [$fs,*])
        | (simp only [AllOf, and_true]
           repeat' apply And.intro
           all_goals try val_fast [$ts,*] [$fs,*])
        | val_fast [$ts,*] [$fs,*]))

end X86.Cfg
