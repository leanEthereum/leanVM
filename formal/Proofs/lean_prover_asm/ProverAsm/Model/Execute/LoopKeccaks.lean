module

public import Spec.Prover.Execute

/-!
# The `KECCAK` steps of the statement's loop

The statement's state does not count its steps by opcode, so the count is a function of its loop:
`loopKeccaks`, and `execKeccaks` from the state `Exec.execute` starts it in. They read the
specification alone, so that a module discharging a hypothesis on them from `lean_vm` need not load
the executor's model (`Proofs/prover_end`).
-/

namespace ProverAsm.Model.Execute

open LeanVM LeanVM.Semantics LeanVM.Prover

@[expose] public section

/-- Whether a statement's instruction is a `KECCAK`. -/
def execIsKeccak : Exec.Op → Bool
  | .keccak .. => true
  | _ => false

/-- **The `KECCAK` steps of the statement's loop** `Exec.loop C n s`: the steps it takes whose
instruction is a `KECCAK`, up to its halt or its first failure. -/
def loopKeccaks (C : Exec.Ctx) : Nat → Exec.St → Nat
  | n, s =>
    if s.pc = C.ops.size - 1 ∧ s.fp = 0 then 0
    else if C.ops.size - 1 < s.pc then 0
    else match n with
      | 0 => 0
      | n + 1 =>
        match Exec.step C s with
        | .ok s' => (if execIsKeccak (C.ops[s.pc]?.getD default) then 1 else 0) + loopKeccaks C n s'
        | .error _ => 0

/-- **The `KECCAK` steps of `Exec.execute prog pi adv`**: its loop's (`loopKeccaks`), from the state
`Exec.execute` starts it in. -/
def execKeccaks (prog : LeanIsaProgram) (pi : PublicInput) (adv : Exec.Advice) : Nat :=
  match Exec.Ctx.of prog adv with
  | .error _ => 0
  | .ok C =>
    match (Exec.Mem.put ⟨#[], #[], #[], #[], max adv.mainFrame 2⟩ 0 pi.word0).bind
        (·.put 1 pi.word1) with
    | .error _ => 0
    | .ok mem => loopKeccaks C Exec.maxSteps
        ⟨mem, Exec.Dlog.empty.grow (max (C.ops.size + 2) adv.mainFrame), 0, 0, adv.mainFrame, ∅, 0⟩

end

end ProverAsm.Model.Execute
