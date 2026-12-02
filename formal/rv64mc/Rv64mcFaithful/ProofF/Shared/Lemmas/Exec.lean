/-
  Rv64mcFaithful.ProofF.Shared.Lemmas.Exec

  Workarounds for the executor (`rv_symTH`) that more than one proof needs.

  * `hide`: facts packed as `True → P` while the executor runs, out of its `omega`, which reads every fact of the
    context in each of its side goals.
  * `body_at`: an instruction of a template's body found as the executor finds it, the kernel walking the body's
    literal once, so that the elaborator never unfolds `fd.body[pc]?` (which needs `maxRecDepth` past a few hundred
    instructions).
  * `slot_store`, `slot_load`: a store and a doubleword load into the callee's stack, stepped by hand where the
    executor's closers are slow on the address (an `or` of the stack pointer) or on a memory they know nothing of.

  ## Main results

  * `slot_store`, `slot_load`
  * the tactics `hide` and `body_at`
-/

import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Shared

open Lean in
/-- `hide hG := [h₁, …, hₙ]`: the facts as `hG : True → h₁ ∧ … ∧ hₙ`, out of the executor's `omega` (every fact of the
context it reads slows each of its side goals); `obtain ⟨h₁, …, hₙ⟩ := hG trivial` gives them back. -/
scoped macro "hide " g:ident " := " "[" hs:ident,+ "]" : tactic => do
  let hs := hs.getElems
  let mut t : Term ← `($(hs.back!))
  for h in hs.pop.reverse do t ← `(And.intro $h $t)
  `(tactic| (have $g := fun (_ : True) => $t; clear $hs*))

open Lean Meta Elab Tactic in
/-- `body_at` closes `fd.body[pc]? = some ins`, `fd` a template and `pc` a literal, `ins` possibly holding
metavariables, which it assigns: the instruction is read off the body's literal (`Tactic.Sym.bodyOf`) and the proof is
the executor's (`Tactic.drop_get` of an `Eq.refl` the kernel checks). -/
elab "body_at" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let some (_, lhs, rhs) := ty.consumeMData.eq? | throwError "body_at: {ty} is not an equation"
    let args := lhs.getAppArgs
    unless args.size ≥ 2 do throwError "body_at: {lhs} is not a lookup"
    let xs := args[args.size - 2]!
    let some pc ← (Meta.evalNat args[args.size - 1]!).run | throwError "body_at: the index of {lhs} is not a literal"
    let xs' := xs.consumeMData
    unless xs'.isAppOf ``Lprog.Lfundef.body do throwError "body_at: {xs} is not a body"
    let body ← Rv64mc.Tactic.Sym.bodyOf xs'.appArg!
    let some ins := body[pc]? | throwError "body_at: the body has no instruction {pc}"
    let α ← inferType ins
    let mut rest := mkApp (mkConst ``List.nil [0]) α
    for k' in [0:body.size - pc - 1] do
      rest := mkApp3 (mkConst ``List.cons [0]) α body[body.size - 1 - k']! rest
    let suffix := mkApp3 (mkConst ``List.cons [0]) α ins rest
    let hdrop ← mkExpectedTypeHint (← mkEqRefl suffix) (← mkEq (← mkAppM ``List.drop #[mkNatLit pc, xs]) suffix)
    unless ← isDefEq rhs (← mkAppM ``Option.some #[ins]) do
      throwError "body_at: the instruction {pc} is {ins}, not {rhs}"
    let pf := mkAppN (mkConst ``Rv64mc.Tactic.drop_get) #[α, xs, rest, mkNatLit pc, ins, hdrop]
    g.assign (← mkExpectedTypeHint pf ty)

open RiscvZkvm.Rv64 Lprog Lprog.RiscV

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {m M : MachineState}

/-- **A store into the callee's stack**, stepped by hand: the executor's closers are slow to give up on an address
that is an `or` of the stack pointer, so such a store is stepped by this lemma, its address rewritten first to a
number. A caller finds the instruction by `body_at`. -/
theorem slot_store {w : Width} {a e : Lprog.Expr Reg} {fd : Lfundef (Op Reg) Reg} {pc : Nat} {R : Reg → Word}
    (X v : Word) (hf : p[i]? = some fd) (hi : fd.body[pc]? = some (.Lopn (.store w a e))) (ha : a.eval R = X)
    (hv : e.eval R = v) (hW : WindowsH env top m) (hc : M.code = m.code) (hlo : env.stackLimit.toNat ≤ X.toNat)
    (hhi : X.toNat + w.bytes ≤ top.toNat) (hal : X.toNat % w.bytes = 0)
    (h : rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, pc + 1, ret, top⟩ :: rest, R, Tactic.storeMem w M X v⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, pc, ret, top⟩ :: rest, R, M⟩ :=
  have hw := hW.stack hlo hhi
  Tactic.stepT_storew X v hf hi ha hv hw hal
    (hW.noCodeAt_of_code hc hw (by cases w <;> decide)) h

/-- **A doubleword load from the callee's stack**, stepped by hand: the executor is slow over such a load from a
memory it knows nothing of. A caller finds the instruction by `body_at`. -/
theorem slot_load {d : Reg} {a : Lprog.Expr Reg} {fd : Lfundef (Op Reg) Reg} {pc : Nat} {R : Reg → Word} (X : Word)
    (hf : p[i]? = some fd) (hi : fd.body[pc]? = some (.Lopn (.load d .b8 false a))) (ha : a.eval R = X)
    (hW : WindowsH env top m) (hlo : env.stackLimit.toNat ≤ X.toNat) (hhi : X.toNat + 8 ≤ top.toNat)
    (hal : X.toNat % 8 = 0)
    (h : rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, pc + 1, ret, top⟩ :: rest, updReg R d (M.getMem X), M⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, pc, ret, top⟩ :: rest, R, M⟩ := by
  subst ha
  exact TotalRv.ld8 hf hi (hW.stack hlo hhi) hal h

end Rv64mc.ProofF.Shared
