module

public import Bridge.ProverAsm.Statement.Runtime.Basic

/-!
# `std`'s `Once::call`

A `OnceLock`'s first reader calls `OnceLock::initialize`, which calls std's
`sys::sync::once::futex::Once::call(&once, data, vtable)` (RDI, RSI, RDX) with the initializing
closure as a `&mut dyn FnMut(&OnceState)`. From the `Once` word `3` (incomplete, no waiter) it sets
the word to `1` (running), calls the closure's `call_mut` (the vtable's word at `32`) with RDI the
closure's data and RSI a `OnceState` in its own frame, and when the closure returns sets the word to
`0` (complete) and wakes the waiters, if any, by a futex wake. A closure that panics never returns
(a stop entry), and neither does the call.

`OnceCallSpec` is that run, for a closure meeting its own contract: higher-order, as `DrainSpec`
takes the trampoline's `JobSpec`. The closure is the prover's code, whose proofs give its contract;
`Once::call` is std's, so its contract is the runtime's. It is stated for one thread: no other
thread runs or waits on the same `Once` during the call (the word is `3` at the entry).
-/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

/-- The label of `std::sys::sync::once::futex::Once::call` in the pinned prover. -/
def onceCallLabel : Label := "_RNvMs0_NtNtNtNtCs8ZKwes1zzDd_3std3sys4sync4once5futexNtB5_4Once4call"

/-- `Once::call`'s frame: six pushes, 56 bytes of locals, and the return slot of its call of the
closure. -/
def onceFrame : Nat := 112

/-- `Once::call`'s frame, from its entry `m`: the `onceFrame` bytes below the entry's RSP. -/
def onceFrameAt (m : MachineData) (p : BitVec 64) : Prop :=
  InRange (rspOf m - BitVec.ofNat 64 onceFrame) onceFrame p

/-- **Where `Once::call` calls the closure**, from its entry `m`, with the runtime at `σ` and `S`
bytes of stack for the closure: RSP `onceFrame` below the entry's, RDI the closure's data (the
entry's RSI), the `Once` word (at the entry's RDI) `1`, memory as at the entry but in the frame
and the word, the direction flag clear, and the runtime's precondition. -/
def OnceCallback [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m m1 : MachineData) :
    Prop :=
  rspOf m1 = rspOf m - BitVec.ofNat 64 onceFrame ∧ reg m1 .rdi = reg m .rsi ∧ m1.df = false ∧
    WordAt m1.dmem (reg m .rdi) 4 1 ∧ Kept m.dmem m1.dmem ∧
    SameOutside m.dmem m1.dmem (fun p ↦ onceFrameAt m p ∨ InRange (reg m .rdi) 4 p) ∧
    RtPre rt S σ m1

/-- The closure's return, from `m1` to `m2`, as `Once::call` needs it: the callee-saved
registers kept, the direction flag clear, and neither `Once::call`'s frame nor the `Once` word
written. -/
def OnceReturn (m m1 m2 : MachineData) : Prop :=
  Saved m1 m2 ∧ m2.df = false ∧
    ∀ p, onceFrameAt m p ∨ InRange (reg m .rdi) 4 p → m2.dmem.get? p = m1.dmem.get? p

/-- **`Once::call`'s contract**, with the runtime at `σ` and `S` bytes of stack for the closure,
for a closure at `f` that from each entry `m` meeting `P` returns as `OnceReturn` says, with
`Q m`, or stops: from an entry `m` meeting `P`, with the `Once` word `3`, data memory the runtime
does not own, apart from the stack and from the runtime's GOT slots, and the vtable's `call_mut`
word `f`, the call either stops or returns with the closure's run in between (`OnceCallback`,
`OnceReturn`, `Q`), then the word `0` and nothing else changed but the stack below the frame (the
futex wake's). -/
def OnceCallSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ (σ : RtState) (f : Int64) (P : MachineData → Prop)
    (Q : MachineData → MachineData → MachineData → Prop),
    (∀ m, P m → SpecOrStop f (OnceCallback rt S σ m) (fun m1 m2 ↦ OnceReturn m m1 m2 ∧ Q m m1 m2)) →
    SpecOrStop (Kraken.label! onceCallLabel)
      (fun m ↦ P m ∧ RtPre rt (S + onceFrame) σ m ∧ m.df = false ∧
        WordAt m.dmem (reg m .rdi) 4 3 ∧ NoWrap (reg m .rdi) 4 ∧
        (∀ p, InRange (reg m .rdi) 4 p → ¬ σ.own p ∧ ¬ scratchRet m (S + onceFrame) p) ∧
        GotApart (reg m .rdi) 4 ∧ WordAt m.dmem (reg m .rdx + 32#64) 8 f.toBitVec.toNat)
      (fun m m' ↦ ∃ m1 m2, OnceCallback rt S σ m m1 ∧ OnceReturn m m1 m2 ∧ Q m m1 m2 ∧
        Saved m m' ∧ m'.df = false ∧ Kept m2.dmem m'.dmem ∧ WordAt m'.dmem (reg m .rdi) 4 0 ∧
        SameOutside m2.dmem m'.dmem
          (fun p ↦ InRange (reg m .rdi) 4 p ∨ scratch m (S + onceFrame) p))

end

end ProverAsm.Runtime
