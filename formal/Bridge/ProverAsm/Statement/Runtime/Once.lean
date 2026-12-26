module

public import Bridge.ProverAsm.Statement.Runtime.Basic

/-!
# `std`'s `Once::call`

A `OnceLock`'s reader calls `OnceLock::initialize` when the `Once` word is not `0` (complete), which
calls std's `sys::sync::once::futex::Once::call(&once, data, vtable)` (RDI, RSI, RDX) with the
initializing closure as a `&mut dyn FnMut(&OnceState)`. From the word `3` (incomplete) it sets the
word to `1` (running, or'ed with `QUEUED`, `4`, if it was set), calls the closure's `call_mut` (the
vtable's word at `32`) with RDI the closure's data and RSI a `OnceState` in its own frame, and when
the closure returns swaps the word to `0` (complete) and, if `QUEUED` was set, wakes the waiters by
a futex wake. A caller that finds the word `1` (another thread's initializer running) sets
`QUEUED` and parks on the futex until the word changes, then reads it again: `0`, it returns. A closure that panics never returns (a stop entry), and
neither does the call.

`OnceCallSpec` is that run, for a closure meeting its own contract: higher-order, as `DrainSpec`
takes the trampoline's `JobSpec`. The closure is the prover's code, whose proofs give its contract;
`Once::call` is std's, so its contract is the runtime's.

**Concurrency.** `OnceCallSpec` is the sequential view: one thread runs, so a call starts with the word `3` (it initializes) or
`0` (it returns at once, changing nothing but its stack). The pool's machine does not take an initializing call as one step: it
begins, the closure runs as the claim's own code with other workers between its segments, and it publishes (`OnceBeginIn`,
`OnceEndIn`, `OnceDoneIn` in `Runtime/Pool.lean`, which take `OnceCallback`, `OnceReturn` and `OncePost` apart). A caller that
finds the word RUNNING (`1`, or `5` with a waiter) has no move until the word is another one. A vector read of the word after its
final value `0` (as `bounded_dlog`'s `vmovdqu` of the giant step, which covers it) is allowed (`TCB-runtime.md`). It assumes that from the
call's start to its return no other thread writes a byte that the call or its closure reads or writes, but the runtime's memory and
the word's bit `QUEUED` (`4`), which a waiting caller sets.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

/-- The label of `std::sys::sync::once::futex::Once::call` in the pinned prover. -/
def onceCallLabel : Label := "_RNvMs0_NtNtNtNtCs8ZKwes1zzDd_3std3sys4sync4once5futexNtB5_4Once4call"

/-- The most stack `Once::call` uses above the closure's: std's six pushes, 56 bytes of locals,
and the return slot of its call of the closure. -/
def onceFrame : Nat := 112

/-- `Once::call`'s frame, from its entry `m`: the `onceFrame` bytes below the entry's RSP. -/
def onceFrameAt (m : MachineData) (p : BitVec 64) : Prop :=
  InRange (rspOf m - BitVec.ofNat 64 onceFrame) onceFrame p

/-- **Where `Once::call` calls the closure**, from its entry `m`, with the runtime at `σ` and `S`
bytes of stack for the closure: RSP at most `onceFrame` below the entry's and `8` modulo `16`, RDI
the closure's data (the entry's RSI), the direction flag clear, memory as at the entry but in the
frame and the `Once` word (at the entry's RDI; std's code holds `1` there, which the closure does
not read), and the runtime's precondition. -/
def OnceCallback [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m m1 : MachineData) :
    Prop :=
  (∃ j, j ≤ onceFrame ∧ rspOf m1 = rspOf m - BitVec.ofNat 64 j) ∧
    (rspOf m1).toNat % 16 = 8 ∧ reg m1 .rdi = reg m .rsi ∧ m1.df = false ∧ Kept m.dmem m1.dmem ∧
    SameOutside m.dmem m1.dmem (fun p ↦ onceFrameAt m p ∨ InRange (reg m .rdi) 4 p) ∧
    RtPre rt S σ m1

/-- The closure's return, from `m1` to `m2`, with the runtime at `σ` at its entry, as `Once::call` needs
it: the callee-saved registers kept, no byte unmapped but the runtime's memory (`SavedOff σ.own`), the direction flag clear, neither `Once::call`'s stack (from the closure's return address to
the entry's return address, that one included: std's code returns by it) nor the `Once` word written, and the hole left alone (`HoleKept`: the closure is
the prover's code, whose contract gives it). -/
def OnceReturn (σ : RtState) (m m1 m2 : MachineData) : Prop :=
  SavedOff σ.own m1 m2 ∧ m2.df = false ∧
    (∀ p, InRange (rspOf m1) ((rspOf m - rspOf m1).toNat + 8) p ∨ InRange (reg m .rdi) 4 p →
      m2.dmem.get? p = m1.dmem.get? p) ∧ HoleKept m1 m2

/-- **The GOT slot of `__errno_location`**, which the pinned `Once::call` loads in its prologue
(`movq __errno_location@GOTPCREL(%rip), %r15`), for a call with `S` bytes of stack: 8 bytes of data
memory that do not wrap around, none of them on the stack or the return address (`scratchRet m S`), which
the pushes write before the load. Its value is not stated: the code calls through it (`callq *%r15`) only
after a futex wait fails, and it waits only from the word `1`, which no call starts from in the
sequential view (module doc); from `3` or `0` the run never reaches the call. A load from bytes that
are not data memory stops the machine, so the slot must be mapped all the same. `__errno_location` has no
contract and is not one of `runtimeSyms`, so `RtPre` does not give this: a caller of `Once::call` carries
it from the loaded image, whose GOT holds the slot. On the pool's machine a waiting caller
reaches the call; there the slot is one of `threadSyms`. -/
def OnceErrnoSlot [Kraken.Labels] (S : Nat) (m : MachineData) : Prop :=
  Mapped m.dmem (gotAddr "__errno_location") 8 ∧ NoWrap (gotAddr "__errno_location") 8 ∧
    ∀ i < 8, ¬ scratchRet m S (gotAddr "__errno_location" + BitVec.ofNat 64 i)
/-- **`Once::call`'s entry**, apart from its closure's, with the runtime at `σ`, `S` bytes of stack
for the closure and the closure at `f`: RSP `8` modulo `16` (System V), the `Once` word `3` or `0`
(the sequential view, module doc), data memory the runtime does not own, apart from the stack and
from the runtime's GOT slots, and the vtable's `call_mut` word `f`, not wrapping around, off
`Once::call`'s stack (its frame and its return address) and off the `Once` word. The pinned code
pushes its frame and sets the word to `1` before it loads `call_mut` (`callq *32(%rax)`), so a
`call_mut` word in the frame or on the word would be overwritten first; every pinned call site
passes a static `.data.rel.ro` vtable. The prologue also loads the GOT slot of `__errno_location`, which
must be data memory off the stack (`OnceErrnoSlot`) and apart from the `Once` word.
`OnceCallSpec` and `OnceCallIn` (`Runtime/Pool.lean`) share it. -/
def OncePre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (f : Int64) (m : MachineData) :
    Prop :=
  RtPre rt (S + onceFrame) σ m ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧
    (WordAt m.dmem (reg m .rdi) 4 3 ∨ WordAt m.dmem (reg m .rdi) 4 0) ∧
    NoWrap (reg m .rdi) 4 ∧
    (∀ p, InRange (reg m .rdi) 4 p → ¬ σ.own p ∧ ¬ scratchRet m (S + onceFrame) p) ∧
    GotApart (reg m .rdi) 4 ∧ WordAt m.dmem (reg m .rdx + 32#64) 8 f.toBitVec.toNat ∧
    NoWrap (reg m .rdx + 32#64) 8 ∧
    (∀ p, InRange (reg m .rdx + 32#64) 8 p → ¬ scratchRet m (S + onceFrame) p ∧ ¬ InRange (reg m .rdi) 4 p) ∧
    OnceErrnoSlot (S + onceFrame) m ∧ Apart (reg m .rdi) 4 (gotAddr "__errno_location") 8

/-- **`Once::call`'s return**, from its entry `m` to `m'`, with the runtime at `σ`, `S` bytes of
stack for the closure and the closure's own post `Q`: the callee-saved registers kept, the direction
flag clear, and:

- from `3`: the closure's run in between (`OnceCallback`, `OnceReturn`, `Q`), then the word `0` and
  nothing else changed but the stack below the frame;
- from `0`: nothing changed but the scratch stack;
- either way the hole is left alone (`HoleKept`). The one trusted fact this adds: `Once::call`'s own
  code maps and unmaps no memory. Its waiting is futex wait and wake, so the hole is changed only by
  the closure, whose contract keeps it (`OnceReturn`).

`OnceCallSpec` and `OnceCallIn` (`Runtime/Pool.lean`) share it. -/
def OncePost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState)
    (Q : MachineData → MachineData → MachineData → Prop) (m m' : MachineData) : Prop :=
  SavedOff σ.own m m' ∧ m'.df = false ∧
    (WordAt m.dmem (reg m .rdi) 4 3 → ∃ m1 m2, OnceCallback rt S σ m m1 ∧
      OnceReturn σ m m1 m2 ∧ Q m m1 m2 ∧ Kept m2.dmem m'.dmem ∧
      WordAt m'.dmem (reg m .rdi) 4 0 ∧
      SameOutside m2.dmem m'.dmem
        (fun p ↦ InRange (reg m .rdi) 4 p ∨ scratch m (S + onceFrame) p)) ∧
    (WordAt m.dmem (reg m .rdi) 4 0 → Kept m.dmem m'.dmem ∧
      SameOutside m.dmem m'.dmem (scratch m (S + onceFrame))) ∧ HoleKept m m'

/-- **`Once::call`'s contract**, with the runtime at `σ` and `S` bytes of stack for the closure,
for a closure at `f` that from each entry `m` meeting `P` returns as `OnceReturn` says, with
`Q m`, or stops in `Stp`: from an entry `m` meeting `P` and `OncePre`, the call either stops in `Stp`
or returns as `OncePost` says. So the call stops only where its closure does. Trusted: `Once::call`'s own
code reaches no stop entry. Its calls are the closure's, the `futex` wait and wake, whose failures it
ignores, and `__errno_location`; its landing pad (`_Unwind_Resume`) is entered only when the closure
unwinds, which is past a stop entry.

`OncePre` excludes a word that is poisoned (`2`) at the entry. A closure that calls `Once::call` on the same
word would wait there for ever; the premise on the closure excludes it, as it says that the closure's run
ends, in its return or a stop. -/
def OnceCallSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ (Stp : MachineState → Prop) (σ : RtState) (f : Int64) (P : MachineData → Prop)
    (Q : MachineData → MachineData → MachineData → Prop),
    (∀ m, P m → SpecOrStopIn Stp f (OnceCallback rt S σ m)
      (fun m1 m2 ↦ OnceReturn σ m m1 m2 ∧ Q m m1 m2)) →
    SpecOrStopIn Stp (Kraken.label! onceCallLabel)
      (fun m ↦ P m ∧ OncePre rt S σ f m) (OncePost rt S σ Q)

end

end ProverAsm.Runtime
