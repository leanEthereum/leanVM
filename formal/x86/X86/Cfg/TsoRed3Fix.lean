module

public import X86.Cfg.TsoRed3Cases

/-!
# The reduction's correction: external calls leave running threads

`ExecInStepCase` (`TsoRed3Cases`) is false as stated: it asks every arm of `texec` of a thread that does not lag, also
its locked and external arms when its buffer holds owned entries; those arms run on memory without them, a move the
scheduler cannot make (`enabled` requires the buffer empty) and whose outcomes need not couple. Its external arm also
needs every nonempty buffer to belong to a running thread (`BufRun`), else `TState.ext` drops buffered own stores that
SC memory holds. `TsoRed3Final` proves the simulation's step with both.

`KeepsRunning`: an external call leaves every other running thread as it was. Without it `TsoReduction3` is false:
`LocalCall3` compares threads up to their carried memory, so an oracle may move another running thread whose state,
up to that memory, is a given one. A lagging thread whose replay is a loop has the same state at the SC state and on
TSO, so the call moves it on both sides, and the TSO state has no coupling afterwards (the moved thread cannot
replay its buffered store), while every SC schedule reaches the goal. Concretely: thread `i` runs `cmp eax,eax;
mov r,1; lock xchg [F],r` then loops `A: mov [S],1; inc [C]; cmp eax,eax; jmp A` (`S`, `F` shared, `C` its own);
thread `j` reads `F` with a few locked reads and, once it is `1`, calls `f`, which may move `i` to `H: inc [C]` three
times then a spin, when `S = 0` and `i` is in its state at `A`; the goal is `(C ≥ 3 ∧ S = 0) ∨ C ≥ 10`. In SC `S = 0`
at `j`'s call means `i` is at `A` for the first time, so `LocalCall3` holds and every schedule reaches the goal. On
TSO `i` runs one loop (buffering `S = 1`), `j` calls `f`, which moves `i`, and `i` spins forever with `S = 1`
buffered: no coupling reaches the goal.
-/

namespace X86.Conc

open Std

@[expose] public section

/-- **An external call leaves every other running thread as it was.** -/
def KeepsRunning (O : Oracle) : Prop :=
  ∀ a i σ σ', O.call a i σ σ' → ∀ k, k ≠ i → ∀ t, σ.threads k = some t → t.status = .run → σ'.threads k = some t

end

end X86.Conc
