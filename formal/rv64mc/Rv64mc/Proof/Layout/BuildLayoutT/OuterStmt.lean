/-
  Rv64mc.Proof.Layout.BuildLayoutT.OuterStmt

  What `build_layout`'s `total` asks of its outer loop (pc 424 to 630): `OuterT`, from the loop's head with `OI 0` to
  the continuation at its exit (`MS`). `OuterTn` is the statement the outer loop's proof gives: `OuterT` with two more
  hypotheses, `PreT` at the entry (the announced rows readable, which the loop reads) and `NEXT` at the entry at most
  `NEXT` at `tables`' return (`OIn`, which the writes into the vectors' buffers need for `build_layout`'s frame).

  ## Main definitions

  * `OuterT`, `OuterTn`
-/

import Rv64mc.Proof.Layout.BuildLayoutT.OuterA

namespace Rv64mc.Proof.Layout.BuildLayoutT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV

/-- **The outer loop's statement** as `build_layout`'s `total` takes it. -/
def OuterT (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (need : Nat) : Prop :=
  ∀ (Q : State rvIsa → Prop) (ret top : Word) (rest : List Frame) (regs : Reg → Word) (m : MachineState),
    (∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩) →
    env.stackLimit.toNat + need ≤ top.toNat → Windows env top m → top.toNat % 16 = 0 →
    (∀ R M, MS env top ret regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 630, ret, top⟩ :: rest, R, M⟩) →
    ∀ R M, OI env top ret regs m 0 R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 424, ret, top⟩ :: rest, R, M⟩

/-- **The outer loop's statement as proved**: `OuterT` given `PreT` at the entry, from `OIn 0`. -/
def OuterTn (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (need : Nat) : Prop :=
  ∀ (Q : State rvIsa → Prop) (ret top : Word) (rest : List Frame) (regs : Reg → Word) (m : MachineState),
    (∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩) →
    env.stackLimit.toNat + need ≤ top.toNat → Windows env top m → top.toNat % 16 = 0 → PreT env regs m →
    (∀ R M, MS env top ret regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 630, ret, top⟩ :: rest, R, M⟩) →
    ∀ R M, OIn env top ret regs m 0 R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 424, ret, top⟩ :: rest, R, M⟩

end Rv64mc.Proof.Layout.BuildLayoutT
