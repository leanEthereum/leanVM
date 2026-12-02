/-
  Rv64mcFaithful.ProofF.Shared.Lemmas.Exec

  **Helpers for straight-line arithmetic under the executor** (`rv_symTH`), found by wave F1's `clmul` probe.

  * `getMem_data`: a word of `env.data` read through any memory where `env.Static` holds (the executor reads constant
    tables only through the legacy `DataRef.Words`, so over `EnvH` a table's load is left as `M.getMem a`);
  * `total_upd`: a register of a mid-run state given a value proved equal to the one it holds. Stopping the
    executor
    at a program counter (`rv_symTH hp stop [pc]`) and naming a register's value by its Model form (a bit reversal as
    `reverse`, a product as `Model.clmulLow`) keeps the rest of the run's terms small: an O3 schedule that reuses a
    value many times otherwise leaves a goal whose tree is exponentially larger than its graph.

  * `keepAboveOut`, `keepAbove`: a contract writing its stack (and an `Out` below `sp`), its post given the words at
    and above its entry `sp` kept, in the form the executor reads loads through (`∀ a, lo ≤ a → m'.getMem a =
    m.getMem a`, `Sym.lean`'s `keepAt`): the caller's saved registers are then read back through the call.

  * `stackW_mono`, `stackW_sub`: a callee's stack, below the caller's, inside the caller's write set. (A callee's
    frame, which the executor leaves unfolded as `∀ a, ¬ W a → …`, is folded back for `rv_frameTH` by
    `have f : FrameW _ _ _ := h`.)

  ## Main results

  * `getMem_data`, `total_upd`, `keepAboveOut`, `keepAbove`, `stackW_mono`, `stackW_sub`
-/

import Rv64mc.CoreH.HoldsT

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
