module

public import Bridge.ProverAsm.Statement.Runtime.Once

/-!
# `Once::call` with a closure that sets the `OnceState`

`Once::call` hands the closure a `&OnceState` in its own frame (RSI, the entry's RSP minus `72`), whose
first word is the value the `Once` word takes when the closure returns: `0` (complete) as the call leaves
it, `2` (poisoned) if the closure poisons it. `call_once_force`'s closure of `OnceLock::initialize` poisons
it when the initializer returns an error, as `getrandom::DEVICE`'s does when `/dev/urandom` does not open.
That return is not one of `OnceReturn` (no byte of `Once::call`'s frame written), so `OnceCallSpec` does not
apply to such a closure. `OnceCallStateSpec` is the contract that does: the closure may write the state's
word, and the `Once` word ends as that word. `OnceCallSpec` is its case of a closure that leaves the word.

`OnceCallStateSpec` is about the pinned `Once::call` (`Isa.OnceCall.code`). It is
no conjunct of `Contracts`. `OnceWalk.onceCallState_spec` (`Runtime/X64/OnceCall.lean`) proves it where that code is placed.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

/-- `SpecOrStop` with any set `Stp` of states where the run may end in place of `AtStop`. -/
def SpecOr [Host] (Stp : MachineState → Prop) (entry : Int64) (P : MachineData → Prop)
    (Q : MachineData → MachineData → Prop) : Prop :=
  ∀ m, P m → Eventually (step1 Host.exe)
    (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ∨ Stp st)
    ⟨m, entry⟩

/-- The address of the `OnceState` that `Once::call` hands its closure, from its entry `m`. -/
def onceStateAt (m : MachineData) : BitVec 64 := rspOf m - 72#64

/-- **Where `Once::call` calls the closure**, with the state it hands over: `OnceCallback`, RSI the
`OnceState`, its word `0` (complete), and RSP `112` below the entry's, as the pinned code has it. -/
def OnceStateCallback [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m m1 : MachineData) : Prop :=
  OnceCallback rt S σ m m1 ∧ reg m1 .rsi = onceStateAt m ∧ WordAt m1.dmem (onceStateAt m) 4 0 ∧
    rspOf m1 = rspOf m - 112#64

/-- **The closure's return with `w` in the `OnceState`**: `OnceReturn`, but for the state's word, which
holds `w`; `Once::call`'s return address, at the entry's RSP, is kept too. -/
def OnceStateReturn (σ : RtState) (w : Nat) (m m1 m2 : MachineData) : Prop :=
  SavedOff σ.own m1 m2 ∧ m2.df = false ∧
    (∀ p, (InRange (rspOf m1) ((rspOf m - rspOf m1).toNat + 8) p ∧ ¬ InRange (onceStateAt m) 4 p) ∨
      InRange (reg m .rdi) 4 p → m2.dmem.get? p = m1.dmem.get? p) ∧
    WordAt m2.dmem (onceStateAt m) 4 w ∧ HoleKept m1 m2

/-- **`Once::call`'s return**: `OncePost`, the `Once` word ending as the state's word `w`. -/
def OnceStatePost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState)
    (Q : MachineData → MachineData → MachineData → Prop) (m m' : MachineData) : Prop :=
  SavedOff σ.own m m' ∧ m'.df = false ∧
    (WordAt m.dmem (reg m .rdi) 4 3 → ∃ m1 m2 w, OnceStateCallback rt S σ m m1 ∧
      OnceStateReturn σ w m m1 m2 ∧ Q m m1 m2 ∧ Kept m2.dmem m'.dmem ∧
      WordAt m'.dmem (reg m .rdi) 4 w ∧
      SameOutside m2.dmem m'.dmem
        (fun p ↦ InRange (reg m .rdi) 4 p ∨ scratch m (S + onceFrame) p)) ∧
    (WordAt m.dmem (reg m .rdi) 4 0 → Kept m.dmem m'.dmem ∧
      SameOutside m.dmem m'.dmem (scratch m (S + onceFrame))) ∧ HoleKept m m'

/-- **`Once::call`'s contract for a closure that may set the `OnceState`** (`OnceCallSpec`'s, with
`OnceStateCallback`, `OnceStateReturn` and `OnceStatePost`), for any set `Stp` of states where the closure's run
may end: `Once::call` adds none of its own from the words `3` and `0`. -/
def OnceCallStateSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ (Stp : MachineState → Prop) (σ : RtState) (f : Int64) (P : MachineData → Prop)
    (Q : MachineData → MachineData → MachineData → Prop),
    (∀ m, P m → SpecOr Stp f (OnceStateCallback rt S σ m)
      (fun m1 m2 ↦ (∃ w, OnceStateReturn σ w m m1 m2) ∧ Q m m1 m2)) →
    SpecOr Stp (Kraken.label! onceCallLabel)
      (fun m ↦ P m ∧ OncePre rt S σ f m) (OnceStatePost rt S σ Q)

end

end ProverAsm.Runtime
