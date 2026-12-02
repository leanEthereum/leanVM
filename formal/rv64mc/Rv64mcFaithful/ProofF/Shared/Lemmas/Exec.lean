/-
  Rv64mcFaithful.ProofF.Shared.Lemmas.Exec

  **Helpers for the executor** (`rv_symTH`) that more than one proof needs.

  From wave F1's `clmul` probe, for straight-line arithmetic:

  * `getMem_data`: a word of `env.data` read through any memory where `env.Static` holds (the executor reads constant
    tables only through the legacy `DataRef.Words`, so over `EnvH` a table's load is left as `M.getMem a`);
  * `total_upd`: a register of a mid-run state given a value proved equal to the one it holds. Stopping the
    executor at a program counter (`rv_symTH hp stop [pc]`) and naming a register's value by its Model form (a bit
    reversal as `reverse`, a product as `Model.clmulLow`) keeps the rest of the run's terms small: an O3 schedule that
    reuses a value many times otherwise leaves a goal whose tree is exponentially larger than its graph.
  * `keepAboveOut`, `keepAbove`: a contract writing its stack (and an `Out` below `sp`), its post given the words at
    and above its entry `sp` kept, in the form the executor reads loads through (`∀ a, lo ≤ a → m'.getMem a =
    m.getMem a`, `Sym.lean`'s `keepAt`): the caller's saved registers are then read back through the call.
  * `stackW_mono`, `stackW_sub`: a callee's stack, below the caller's, inside the caller's write set. (A callee's
    frame, which the executor leaves unfolded as `∀ a, ¬ W a → …`, is folded back for `rv_frameTH` by
    `have f : FrameW _ _ _ := h`.)

  From wave T1:

  * `hide`: facts packed as `True → P` while the executor runs, out of its `omega`, which reads every fact of the
    context in each of its side goals.
  * `body_at`: an instruction of a template's body found as the executor finds it, the kernel walking the body's
    literal once, so that the elaborator never unfolds `fd.body[pc]?` (which needs `maxRecDepth` past a few hundred
    instructions).
  * `slot_store`, `slot_load`: a store and a doubleword load into the callee's stack, stepped by hand where the
    executor's closers are slow on the address (an `or` of the stack pointer) or on a memory they know nothing of.

  ## Main results

  * `getMem_data`, `total_upd`, `keepAboveOut`, `keepAbove`, `stackW_mono`, `stackW_sub`
  * `slot_store`, `slot_load`
  * the tactics `hide` and `body_at`
-/

import Rv64mc.CoreH.HoldsT
import Rv64mc.TacticH.SymTH
namespace Rv64mc.ProofF.Shared

open RiscvZkvm.Rv64 Lprog Lprog.RiscV

/-- **A word of `env.data`** where `env.Static` holds. -/
theorem getMem_data {env : EnvH} {a v : Word} (hq : (a, v) ∈ env.data) {M : MachineState} (hs : env.Static M) :
    M.getMem a = v :=
  env.static_data M hs _ hq

/-- **A register named by an equal value**: a run from `R` is one from `R` with `r` written its value. -/
theorem total_upd {p : Lprog (Op Reg) Reg} {Q : State rvIsa → Prop} {fr : Frame} {rest : List Frame}
    {R : Reg → Word} {M : MachineState} (r : Reg) {v : Word} (h : R r = v)
    (hk : rvIsa.Total p stmtCtx (WinOk p) Q ⟨fr :: rest, updReg R r v, M⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨fr :: rest, R, M⟩ := by
  have e : updReg R r v = R := funext fun r' => by
    by_cases hr : r' = r
    · subst hr; simp [updReg_apply, h]
    · simp [updReg_apply, hr]
  rwa [e] at hk

/-- **A callee writing its stack and `Out` keeps every word at and above its entry `sp`** that `Out` misses, as a
conjunct of its post: here `Out` lies below `sp` wherever `Pre` holds. -/
theorem keepAboveOut {env : EnvH} {p : Lprog (Op Reg) Reg} {f need : Nat} {Pre : (Reg → Word) → MachineState → Prop}
    {Post : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}
    {Out : (Reg → Word) → MachineState → Word → Prop}
    {Stop : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}
    (h : HoldsTH env p f need Pre Post (fun regs m a => StackW env (regs .x2) (Out regs m) a) Stop)
    (hO : ∀ regs m a, Pre regs m → Out regs m a → a.toNat < (regs .x2).toNat) :
    HoldsTH env p f need Pre
      (fun regs m r' m' => Post regs m r' m' ∧ ∀ a : Word, regs .x2 ≤ a → m'.getMem a = m.getMem a)
      (fun regs m a => StackW env (regs .x2) (Out regs m) a) Stop :=
  Isa.TContract.mono h (fun _ _ _ _ hp => hp)
    (fun _ _ regs m _ _ hpre ⟨⟨ha, hf, hs, hq⟩, hc⟩ => ⟨⟨ha, hf, hs, hq, fun a hle => hf a fun hw => by
      rw [BitVec.le_def] at hle
      rcases hw with ⟨-, hlt⟩ | hw
      · omega
      · have := hO regs m a hpre.1.2.2.2.1 hw; omega⟩, hc⟩)
    fun _ _ _ _ _ _ _ hst => hst

/-- **`keepAboveOut` with `Out` empty**: a callee writing only its stack. -/
theorem keepAbove {env : EnvH} {p : Lprog (Op Reg) Reg} {f need : Nat} {Pre : (Reg → Word) → MachineState → Prop}
    {Post : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}
    {Stop : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}
    (h : HoldsTH env p f need Pre Post (fun regs _ a => StackW env (regs .x2) (fun _ => False) a) Stop) :
    HoldsTH env p f need Pre
      (fun regs m r' m' => Post regs m r' m' ∧ ∀ a : Word, regs .x2 ≤ a → m'.getMem a = m.getMem a)
      (fun regs _ a => StackW env (regs .x2) (fun _ => False) a) Stop :=
  keepAboveOut (Out := fun _ _ _ => False) h fun _ _ _ _ h => h.elim

/-- **A callee's stack is in the caller's write set**, its entry `sp` below the caller's. -/
theorem stackW_mono {env : EnvH} {t t' : Word} {out : Word → Prop} (h : t'.toNat ≤ t.toNat) :
    ∀ a, StackW env t' out a → StackW env t out a := by
  rintro a (⟨h1, h2⟩ | h1)
  · exact .inl ⟨h1, by omega⟩
  · exact .inr h1

/-- **A callee's stack at `t - k` is in the caller's write set**, `c` the word `-k` (its `toNat` checked by `rfl`,
never by `simp` on the literal). -/
theorem stackW_sub {env : EnvH} {t c : Word} {out : Word → Prop} (k : Nat) (hc : c.toNat + k = 2 ^ 64)
    (hk : k ≤ t.toNat) : ∀ a, StackW env (t + c) out a → StackW env t out a :=
  stackW_mono (by rw [BitVec.toNat_add]; omega)


section Slots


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

end Slots

end Rv64mc.ProofF.Shared

/-- info: 'Rv64mc.ProofF.Shared.getMem_data' does not depend on any axioms -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Shared.getMem_data

/-- info: 'Rv64mc.ProofF.Shared.total_upd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Shared.total_upd

/-- info: 'Rv64mc.ProofF.Shared.keepAboveOut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Shared.keepAboveOut

/-- info: 'Rv64mc.ProofF.Shared.keepAbove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Shared.keepAbove

/-- info: 'Rv64mc.ProofF.Shared.stackW_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Shared.stackW_sub
