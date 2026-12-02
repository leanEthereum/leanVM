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

  * `keepAbove`: a contract writing only its stack, its post given the words at and above its entry `sp` kept, in the
    form the executor reads loads through (`∀ a, lo ≤ a → m'.getMem a = m.getMem a`, `Sym.lean`'s `keepAt`): the
    caller's saved registers are then read back through the call.

  * `frameW_of`, `stackW_mono`, `stackW_sub`: a callee's frame, as the executor leaves it unfolded
    (`∀ a, ¬ W a → …`), folded back into `FrameW` for `rv_frameTH`; and a callee's stack, below the caller's, inside
    the caller's write set.

  ## Main results

  * `getMem_data`, `total_upd`, `keepAbove`, `frameW_of`, `stackW_mono`, `stackW_sub`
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

/-- **A callee writing only its stack keeps every word at and above its entry `sp`**, as a conjunct of its post. -/
theorem keepAbove {env : EnvH} {p : Lprog (Op Reg) Reg} {f need : Nat} {Pre : (Reg → Word) → MachineState → Prop}
    {Post : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}
    {Stop : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}
    (h : HoldsTH env p f need Pre Post (fun regs _ a => StackW env (regs .x2) (fun _ => False) a) Stop) :
    HoldsTH env p f need Pre
      (fun regs m r' m' => Post regs m r' m' ∧ ∀ a : Word, regs .x2 ≤ a → m'.getMem a = m.getMem a)
      (fun regs _ a => StackW env (regs .x2) (fun _ => False) a) Stop :=
  Isa.TContract.mono h (fun _ _ _ _ hp => hp)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hs, hq⟩, hc⟩ => ⟨⟨ha, hf, hs, hq, fun a hle => hf a fun hw => by
      rcases hw with ⟨-, hlt⟩ | hw
      · exact absurd hle (by rw [BitVec.le_def]; omega)
      · exact hw⟩, hc⟩)
    fun _ _ _ _ _ _ _ hst => hst

/-- **A frame as the executor leaves it**, folded. -/
theorem frameW_of {W : Word → Prop} {m m' : MachineState} (h : ∀ a, ¬ W a → m'.getMem a = m.getMem a) :
    FrameW W m m' := h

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
