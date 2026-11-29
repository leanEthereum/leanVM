module

public import X86.Cfg.TacKit
public meta import Lean.Elab.Tactic

/-!
# Step tactics for the walk style

Tactics for the mechanical parts of a step lemma (a walk from an invariant to the next point), each closing ordinary
goals with the kit's lemmas, so the kernel checks plain proofs:

- `env_auto`: an environment's `WF` from `Mapped` facts in context and `omega` (as `env_wf`, never unfolding a
  region's base).
- `val_auto [facts]`: a value over `Env.ofMachine` (registers, region pointers, `BinOp` sums) against the facts, by
  rewriting, else as numbers by `omega`.
- `reg_auto [facts]`: `d.regs.get64 q = v` (or `rspOf d = v`) after a walk, from the leaf's `Match` and the decided
  register fact (`S.reg q = some s`, a kept list, `csOk`) in context, then `val_auto`.
- `frame_auto [h₁, …] using [defs]`: a `SameOutside` goal from frames composed in order, the inclusion by `omega` on
  addresses as numbers (decided `lim`s, `InRange` of offsets, the given definitions unfolded).
- `keep_auto [h₁, …]`: a word kept through frames, its bytes outside them by `omega`.
- `cf_walk hcf hm hwf hww`: a `CallFrame` through a walk (`CallFrame.walk1`, else `CallFrame.walk` with the other
  regions' apartness by `omega`).
- `match_auto using [defs] [facts]`: a walk's starting `Match` from `init` with aliases, alignments and bounds.
- `leaf_nat hc [facts]`: an arithmetic goal from the leaf's branch conditions as numbers, by `omega`; `leaf_omega`
  closes a leaf whose conditions contradict the facts (a trap or an impossible side).
- `walk_leaves hp w hwf hpc hm [facts] (as st hm hc hpc)?`: runs the walk, opens each leaf as `st'`, `hm'`, `hc`, `hpc'`
  (or the names given) and closes the leaves `leaf_omega` refutes; the others remain, in the walk's order.
- `pre_facts h (with apart)?`: the `NoWrap` (and `Apart`) fields of a structure `h` as numbers, for `omega`.
- `mapped_auto hk`: `Mapped d b n` from a `Mapped` range in context that contains it, kept by `hk`.
- `pre_auto hk [facts]`: a callee's precondition, field by field: assumptions, `mapped_auto`, address facts by `omega`;
  the rest remain.
-/

namespace X86.Cfg

open X86.Sym

@[expose] public section

theorem rsp_fold (d : MachineData) : d.regs.get64 .rsp = rspOf d := rfl

/-- `CallFrame.walk`'s apartness, one fact per range of `lim`. -/
theorem CallFrame.walkA [Labels] {m0 d : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64}
    {ret : BitVec 64} {S : SState} {st : MachineState} {B : BitVec 64} {ws : List (Nat × BitVec 64)}
    (h : CallFrame m0 B ws d) (hm : Match (Env.ofMachine d R vars ret) S st.data)
    (hwf : (Env.ofMachine d R vars ret).WF) {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true)
    {r sz : Nat} (hr : R[r]? = some (B, sz)) (hav : wordsAvoid ws r sz lim = true)
    (hap : AllOf (fun q : Nat × Nat × Nat => q.1 = r ∨ Apart ((R[q.1]?.map (·.1)).getD 0) q.2.2 B sz) lim) :
    CallFrame m0 B ws st.data :=
  h.walk hm hwf hw hr hav fun q hq hne b sz' hb => by
    rcases mem_of_allOf hap hq with h | h
    · exact absurd h hne
    · rw [hb] at h
      exact h

end

/-- Values over `Env.ofMachine`: registers, region bases, literal offsets, `BinOp` sums, and the given facts. -/
macro "val_norm" " [" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp -failIfUnchanged only [rsp_fold, Sym.eval, ofInt_natLit, add_ofNat_zero, $ts,*]
  all_goals simp +zetaDelta -failIfUnchanged only [rsp_fold, Sym.eval, Env.ofMachine_regs, Env.base_ofMachine_eq,
    Env.ofMachine_regions, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.map_some, Option.getD_some,
    ofInt_natLit, add_ofNat_zero, BinOp.apply, low_W64, ext_W64, $ts,*]))

/-- `env_auto`: an environment's `WF` (`env_wf` without its unification-heavy steps): each region mapped by a fact in
context (syntactically), its no-wrap and the pairwise apartness by `omega` on the places as numbers in context. -/
macro "env_auto" : tactic => `(tactic| (
  simp +zetaDelta -failIfUnchanged only []
  refine Env.wf_of ?_ ?_
  · simp only [Env.ofMachine_regions, Env.ofMachine_mem0, AllOf, and_true]
    repeat' apply And.intro
    all_goals first | with_reducible assumption | (rw [NoWrap]; omega)
  · simp only [Env.ofMachine_regions, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true, List.forall_mem_cons]
    repeat' apply And.intro
    all_goals first | exact trivial | (rw [Apart]; omega)))

/-- Closes a value's equation: `val_norm`, then `rfl`, an assumption, or the sides as numbers by `omega`. -/
macro "val_auto" " [" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  val_norm [$ts,*]
  all_goals first
  | done
  | with_reducible rfl
  | assumption
  | (apply BitVec.eq_of_toNat_eq
     simp -failIfUnchanged only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits, Nat.reducePow,
       $ts,*]
     omega)))

section
open Lean Elab Tactic Meta

/-- The `Match` hypotheses on machine `d`, and the walk facts on their states, as rewrites of `d.regs.get64 q`. -/
meta def regCands (d q : Expr) : TacticM (Array (TSyntax `term)) := do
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
      let some (_, l, _) := ht.eq? | continue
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

/-- `reg_auto [facts]`: closes `d.regs.get64 q = v` or `rspOf d = v` from a `Match _ S d` and a decided fact on
`S.reg q` in context, then `val_auto [facts]`. -/
elab "reg_auto" " [" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  let some (_, lhs, _) := tgt.eq? | throwError "reg_auto: the goal is not an equation"
  let (d, q) ← if lhs.isAppOfArity ``X86.rspOf 1 then
      pure (lhs.appArg!, mkConst ``Reg64.rsp)
    else
      let args := lhs.getAppArgs
      unless args.size ≥ 2 do throwError "reg_auto: the left side is not a register read"
      pure (args[args.size - 2]!.appArg!, args.back!)
  evalTactic (← `(tactic| try unfold rspOf))
  withMainContext do
  let cs ← regCands d q
  let mut err := m!""
  for c in cs do
    let s ← saveState
    try
      focus <| withoutRecover do
        evalTactic (← `(tactic| rewrite [$c:term]))
        unless (← getGoals).isEmpty do evalTactic (← `(tactic| val_auto [$ts,*]))
      return
    catch e =>
      err := err ++ m!"\n[{c}]: " ++ e.toMessageData
      s.restore
  throwError "reg_auto: no walk fact closes the register's goal ({cs.size} tried; {d}, {q}): {err}"

end

/-- `frame_auto [h₁, …, hₙ] using [defs]`: `SameOutside d₀ dₙ X` from frames `hᵢ : SameOutside dᵢ₋₁ dᵢ Xᵢ`, the
inclusion of the `Xᵢ` in `X` by `omega` on addresses (`lim` ranges, `InRange` of offsets, `defs` unfolded). -/
syntax "frame_auto" " [" term,+ "]" (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| frame_auto [$ts,*] $[using [$ds,*]]?) => do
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
      all_goals simp -failIfUnchanged (disch := omega) only [← add_ofNat_add, inRange_add_iff, inRange_iff,
        toNat_add_ofNat, Apart, NoWrap]
      all_goals omega))

/-- `keep_auto [h₁, …, hₙ]`: `word dₙ a = word d₀ a` through the frames `hᵢ` (composed in order), the word's bytes
outside them by `omega` on addresses, as in `frame_auto`. -/
syntax "keep_auto" " [" term,+ "]" (" using " "[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| keep_auto [$ts,*] $[using [$ds,*]]?) => do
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
      all_goals simp -failIfUnchanged (disch := omega) only [← add_ofNat_add, inRange_add_iff, inRange_iff,
        toNat_add_ofNat]
      all_goals omega))

/-- `cf_walk hcf hm hwf hww (at r)?`: the `CallFrame` through a walk whose environment has the frame as region `r`
(default `0`); writes in other regions need them apart from the frame (an assumption, or `omega`). -/
syntax "cf_walk " term:max term:max term:max term:max (" at " num)? : tactic

macro_rules
  | `(tactic| cf_walk $hcf $hm $hwf $hww $[at $r]?) => do
    let r := r.getD (Lean.quote 0)
    `(tactic| first
  | exact CallFrame.walk1 $hcf $hm $hwf $hww (r := $r) rfl rfl rfl
  | (refine CallFrame.walkA $hcf $hm $hwf $hww (r := $r) rfl rfl ?_
     simp only [AllOf, and_true, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.map_some, Option.getD_some]
     repeat' apply And.intro
     all_goals first
       | exact .inl rfl
       | exact .inr ‹_›
       | exact .inr (Apart.symm ‹_›)
       | (right; rw [Apart]; range_omega)))

/-- `match_auto using [defs] [facts]`: `Match (Env.ofMachine d R vars ret) S d`, `S` (after `defs` unfold) `init`
with aliases, alignments and bounds: the known registers by `val_auto`, an alias or alignment by `val_auto`
or `omega` on the base as a number. -/
syntax "match_auto" (" using " "[" ident,* "]")? " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic

macro_rules
  | `(tactic| match_auto $[using [$ds,*]]? [$ts,*]) => do
    let unf ← match ds with
      | some ds => if ds.getElems.isEmpty then `(tactic| skip) else `(tactic| delta $(ds.getElems)*)
      | none => `(tactic| skip)
    `(tactic| (
      $unf:tactic
      repeat (first | refine Match.withAlias ?_ ?_ | refine Match.withAlign ?_ ?_ | refine Match.withBound ?_ ?_)
      refine match_ofMachine ?_ ?_ ?_ ?_ ?_
      all_goals first
        | exact trivial
        | (show RegionsOk _ _; repeat (first | exact trivial | refine ⟨rfl, ?_⟩))
        | (simp only [AllOf, and_true]
           repeat' apply And.intro
           all_goals val_auto [$ts,*])
        | val_auto [$ts,*]
        | (val_norm [$ts,*]; omega)))

/-- `leaf_nat hc [facts]`: closes an arithmetic goal (or `False`) by `omega` from the leaf's conditions `hc` as facts on
numbers (comparisons, `TEST`, registers, loads and the given facts). -/
macro "leaf_nat " h:term:max " [" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  have hc' := $h
  simp -failIfUnchanged only [CondsOk, AllOf, SBool.eval, Sym.eval, eqN, ultN, andZ, rsp_fold, and_true, $ts,*] at hc'
  all_goals simp +zetaDelta -failIfUnchanged only [Env.ofMachine_regs, rsp_fold, $ts,*] at hc'
  all_goals simp -failIfUnchanged only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.ult, Bool.and_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, beq_eq_false_iff_ne, decide_eq_true_eq,
    decide_eq_false_iff_not, ne_eq, BitVec.toNat_ofNat, Width.bits, Nat.reducePow, ← BitVec.toNat_inj] at hc'
  all_goals omega))

/-- `leaf_omega hc [facts]`: closes a leaf whose conditions contradict the facts (`leaf_nat` on `False`). -/
macro "leaf_omega " h:term:max " [" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  exfalso
  leaf_nat $h [$ts,*]))

/-- `walk_leaves hp w hwf hpc hm [facts]`: `walk_then` over the walk `w`, each leaf opened (`st'`, `hm'`, `hc`,
`hpc'`, its pc as an address), the leaves whose conditions `leaf_omega` refutes closed. -/
syntax "walk_leaves " term:max term:max term:max term:max term:max " [" Lean.Parser.Tactic.simpLemma,* "]"
  (" as " ident ident ident ident)? : tactic

macro_rules
  | `(tactic| walk_leaves $hp $w $hwf $hpc $hm [$ts,*] $[as $a $b $c $d]?) => do
    let st := a.getD (Lean.mkIdent `st')
    let hm' := b.getD (Lean.mkIdent `hm')
    let hc := c.getD (Lean.mkIdent `hc)
    let hpc' := d.getD (Lean.mkIdent `hpc')
    `(tactic| (
      refine walk_then $hp $w $hwf (by walk_ret) $hpc $hm ?_
      simp only [AllOf, and_true]
      repeat' apply And.intro
      all_goals
        intro $st:ident hl
        have $hm':ident := hl.1
        have $hc:ident := hl.2.1
        have $hpc':ident := hl.2.2
        clear hl
        dsimp only at $hm':ident $hc:ident $hpc':ident
        simp only [Stop.Ok] at $hpc':ident
      all_goals try leaf_omega $hc [$ts,*]))

section
open Lean Elab Tactic Meta

/-- `pre_facts h`: each `NoWrap` field of the structure `h` as `h_field` on numbers, for `omega`; `with apart` also its
`Apart` fields (disjunctions, each doubling `omega`'s cases: only for a small structure). -/
syntax "pre_facts " ident (" with " &"apart")? : tactic

elab_rules : tactic
  | `(tactic| pre_facts $h:ident $[with apart%$a]?) => withMainContext do
  let withApart := a.isSome
  let e ← elabTerm h none
  let ty ← whnf (← inferType e)
  let some sn := ty.getAppFn.constName? | throwError "pre_facts: not a structure"
  let env ← getEnv
  let some info := getStructureInfo? env sn | throwError "pre_facts: {sn} is not a structure"
  for f in info.fieldNames do
    let fe? ← try pure (some (← elabTerm (mkIdent (h.getId ++ f)) none)) catch _ => pure none
    let some fe := fe? | continue
    let ft ← instantiateMVars (← inferType fe)
    let nm := mkIdent (h.getId.appendAfter s!"_{f}")
    let fS := mkIdent (h.getId ++ f)
    if ft.isAppOf ``X86.NoWrap then
      evalTactic (← `(tactic| have $nm := $fS:ident; rw [NoWrap] at $nm:ident))
    else if withApart && ft.isAppOf ``X86.Apart then
      evalTactic (← `(tactic| have $nm := $fS:ident; rw [Apart] at $nm:ident))

/-- `mapped_auto hk`: `Mapped d b n` (or with its `NoWrap`) from some `Mapped d₀ B N` in context containing it,
carried to `d` by `hk : Kept d₀ d`, the containment by `omega`. -/
elab "mapped_auto " hk:term:max : tactic => withMainContext do
  let lctx ← getLCtx
  for h in lctx do
    if h.isImplementationDetail then continue
    let ht ← instantiateMVars h.type
    unless ht.isAppOf ``X86.Mapped do continue
    let hS ← Term.exprToSyntax h.toExpr
    let s ← saveState
    try
      evalTactic (← `(tactic| first
        | exact (mapped_sub $hS (by rw [NoWrap] at *; omega) (by range_omega) (by range_omega)).of_kept $hk
        | exact ⟨(mapped_sub $hS (by rw [NoWrap] at *; omega) (by range_omega) (by range_omega)).of_kept $hk,
            by rw [NoWrap]; range_omega⟩))
      return
    catch _ => s.restore
  throwError "mapped_auto: no Mapped range in context contains the goal's"

end

/-- `pre_auto hk [facts]`: a callee's precondition (a structure, or a conjunction written out) field by field, after
rewriting with the facts: an assumption, a `Mapped` part (`mapped_auto hk`), a `NoWrap`, `Apart` or address fact by
`omega`; the rest remain. -/
macro "pre_auto " hk:term:max " [" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  first | constructor | skip
  repeat' with_reducible apply And.intro
  all_goals simp -failIfUnchanged only [$ts,*]
  all_goals try first
    | with_reducible assumption
    | mapped_auto $hk
    | (rw [NoWrap]; range_omega)
    | (rw [Apart]; range_omega)
    | range_omega))

end X86.Cfg
