module

public import X86.Auto.Tac
public import X86.Auto.Flags
public meta import Lean.Elab.Tactic
public meta import X86.Auto.Tac
public meta import X86.Auto.Flags

/-!
# `auto_vc`: a step's verification condition over the named values

What a leaf rule leaves (the target cut's invariant over the ghosts an edge gives, the leaf's branch conditions as
hypotheses) is closed the same way in every function: the conditions split (`CondsOk`), the named values rewritten
to their transfer terms (`auto_ghosts`), the caller's registers and the frame's base as the entry's (`auto_fixed`,
from every `At2H`/`Fixed` hypothesis), the contract's definitions unfolded, the goal's conjunctions split, and each
conjunct closed by a hypothesis, `rfl`, `omega` or `bv_omega` where one does. What is left is the semantic part.

- `leafNo`: an infeasible leaf (`ud2`, a panic, a path the contract excludes) refuted from its conditions.
-/

namespace X86.Auto

open Lean Meta Elab Tactic X86.Sym X86.Cfg

@[expose] public section

/-- The ghosts every cut fixes: the caller's registers, its return address, the frame's base. -/
theorem Fixed.all {m0 : MachineData} {fsz : Nat} {g : Nat → BitVec 64} (h : Fixed m0 fsz g) :
    g 0 = m0.regs.get64 .rax ∧ g 1 = m0.regs.get64 .rbx ∧ g 2 = m0.regs.get64 .rcx ∧ g 3 = m0.regs.get64 .rdx ∧
    g 4 = m0.regs.get64 .rsi ∧ g 5 = m0.regs.get64 .rdi ∧ g 6 = m0.regs.get64 .rsp ∧ g 7 = m0.regs.get64 .rbp ∧
    g 8 = m0.regs.get64 .r8 ∧ g 9 = m0.regs.get64 .r9 ∧ g 10 = m0.regs.get64 .r10 ∧
    g 11 = m0.regs.get64 .r11 ∧ g 12 = m0.regs.get64 .r12 ∧ g 13 = m0.regs.get64 .r13 ∧
    g 14 = m0.regs.get64 .r14 ∧ g 15 = m0.regs.get64 .r15 ∧ g 16 = word m0.dmem (rspOf m0) ∧
    g 17 = rspOf m0 - BitVec.ofNat 64 fsz :=
  ⟨Fixed.rax h, Fixed.rbx h, Fixed.rcx h, Fixed.rdx h, Fixed.rsi h, Fixed.rdi h, Fixed.rsp h, Fixed.rbp h,
    Fixed.r8 h, Fixed.r9 h, Fixed.r10 h, Fixed.r11 h, Fixed.r12 h, Fixed.r13 h, Fixed.r14 h, Fixed.r15 h, h.ret,
    Fixed.frame h⟩

/-- **An infeasible leaf** (a trap, a path the contract excludes), refuted from its conditions. -/
theorem leafNo [XHostV] {env : Env} {k : Nat} {cs : List (SBool × Bool)} {S : SState} {s : Stop}
    {Q : MachineState → Prop} (h : CondsOk env cs → False) :
    ∀ st', Leaf.Holds env k ⟨cs, S, s⟩ st' → Eventually (stepX) Q st' := fun _ ⟨_, hc, _⟩ => (h hc).elim

end

/-- Rewrites with `Fixed.all` of every `At2H` and `Fixed` hypothesis; false if there is none. -/
meta def autoFixed : TacticM Bool := withMainContext do
  let mut pfs : Array Expr := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    try
      if t.isAppOf ``At2H then pfs := pfs.push (← mkAppM ``Fixed.all #[← mkAppM ``At2H.fixed #[d.toExpr]])
      else if t.isAppOf ``Fixed then pfs := pfs.push (← mkAppM ``Fixed.all #[d.toExpr])
    catch _ => pure ()
  if pfs.isEmpty then return false
  let mut g ← getMainGoal
  let mut ids : Array Ident := #[]
  for pf in pfs do
    let n ← mkFreshUserName `fixed
    let (_, g') ← (← g.assert n (← inferType pf) pf).intro1P
    g := g'
    ids := ids.push (mkIdent n)
  replaceMainGoal [g]
  let lems ← ids.mapM fun i => `(Lean.Parser.Tactic.simpLemma| $i:ident)
  evalTactic (← `(tactic| try simp only [$lems,*] at *))
  evalTactic (← `(tactic| try clear $ids*))
  return true

/-- `auto_fixed`: the caller's registers and the frame's base as the entry's, in the goal and the hypotheses. -/
syntax (name := autoFixedTac) "auto_fixed" : tactic

elab_rules : tactic
  | `(tactic| auto_fixed) => do discard autoFixed

/-- The goal's conjunctions (`And` up to reducible unfolding) as goals. -/
meta partial def splitAnds (g : MVarId) : MetaM (List MVarId) := do
  let t ← whnfR (← instantiateMVars (← g.getType))
  if t.isAppOfArity ``And 2 then
    match ← g.apply (mkConst ``And.intro) with
    | [a, b] => return (← splitAnds a) ++ (← splitAnds b)
    | gs => return gs
  else return [g]

/-- `split_ands`: the goal's conjunctions as goals, a definition whose body is one left whole. -/
syntax (name := splitAndsTac) "split_ands" : tactic

elab_rules : tactic
  | `(tactic| split_ands) => do replaceMainGoal (← splitAnds (← getMainGoal))

/-- `bv_omega` with the widths `Width.bits` gives evaluated (`BitVec (Width.W64.bits)` from the executor's terms). -/
macro "auto_bv" : tactic => `(tactic| ((try simp only [bitvec_to_nat, Width.bits, Nat.reduceMod, Nat.reducePow,
  Nat.reduceMul, Nat.reduceAdd] at *) <;> omega))

/-- Closes a goal `∀ x, x ∈ l → …` with `l` empty up to unfolding. -/
macro "auto_nil" : tactic => `(tactic| (intros; rename_i h; exact absurd h List.not_mem_nil))

/-- `auto_vc [l₁, …]`: the conditions split, the named values as their transfer terms, the caller's registers as the
entry's, `lᵢ` unfolded (contract definitions; a local hypothesis among them rewrites the goal only), the goal's
conjunctions split, each closed by a hypothesis, `rfl`, `omega`, `auto_bv`, as vacuous or an empty view where one
does; the rest left, in order. -/
syntax (name := autoVc) "auto_vc" (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| auto_vc $[[$ls,*]]?) => withMainContext do
    let ls := (ls.map (·.getElems)).getD #[]
    let lctx ← getLCtx
    let isLocal (t : Term) : Bool := t.raw.isIdent && (lctx.findFromUserName? t.raw.getId).isSome
    let defs ← (ls.filter (!isLocal ·)).mapM fun t => `(Lean.Parser.Tactic.simpLemma| $t:term)
    let facts ← (ls.filter isLocal).mapM fun t => `(Lean.Parser.Tactic.simpLemma| $t:term)
    evalTactic (← `(tactic| focus
      try simp only [CondsOk, AllOf, and_true] at *
      try simp only [$defs,*] at *
      try auto_ghosts
      try auto_fixed
      try simp only [$defs,*] at *
      try simp only [Width.bits] at *
      try auto_ev
      try auto_flags
      try simp only [$facts,*]
      try split_ands
      all_goals try first | assumption | rfl | auto_nil | exact Elems.nil | omega | auto_bv))

end X86.Auto
