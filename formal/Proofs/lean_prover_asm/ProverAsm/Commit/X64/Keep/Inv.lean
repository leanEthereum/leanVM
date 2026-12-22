module

public import ProverAsm.Commit.X64.Keep.Start
public import ProverAsm.Contract.Commit.Merkle
public import ProverAsm.Runtime.Fragment

/-!
# What `commit_keeping`'s cut proofs carry

The fragment runs from `m0` (`CommitPre`) as a function entered with `fsz = 8` (`Keep.Start`). Its outer memory
(`OutK`) is what code that dispatches may write from `m0` (`DispatchMem`, `CommitPost`'s frame) but the cuts'
regions (`keepRegions`): the runtime's memory, the stack below the frame, the pool's memory and the workers'
scratches. The runtime along the fragment is at some `σ` (`RtK`): its invariant, its live blocks apart and
mapped, its GOT slots, owning only what it owned at `m0` or what was not data memory then, and keeping every
live block of `m0` but the scratches' lines. A block a callee hands out is `FreshK`: live, new, and taken from
the runtime's memory at `m0` or from what was not data memory then.

The contracts' clauses this proof needs and that are not yet in them, each a named hypothesis to be replaced by
the statement once it lands (the approved fixes):

- `FrameGotApart`: the frame is apart from every runtime GOT slot (`FragmentFrame`'s `GotApart`, a-dispost);
- `NewPostK`: `NewPost` with the runtime owning nothing new of the gift (`∀ p, σ'.own p → σ.own p ∨ unmapped`,
  a-merkle-int).
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle

@[expose] public section

section
variable [Kraken.Labels]

/-- The fragment's outer memory: what code that dispatches may write from `m0`, but the cuts' regions. -/
def OutK (S : Nat) (σ0 : RtState) (pool wp : BitVec 64) (T : Nat) (sc : Scratches) (m0 : MachineData)
    (a : BitVec 64) : Prop :=
  DispatchMem S σ0 pool wp T sc m0 a ∧ ¬ InRegions (keepRegions m0) a

/-- **The runtime along the fragment** at `σ` in `d`: its invariant, its live blocks apart and mapped, its GOT
slots; it owns only what it owned at `m0` or what was not data memory then, and keeps every live block of `m0`
but the `T` workers' scratches' lines. -/
def RtK (rt : Runtime) (σ0 : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (σ : RtState)
    (d : MachineData) : Prop :=
  rt.Inv σ d.dmem ∧ LiveApart σ d.dmem ∧ GotSlots σ d.dmem ∧ (∀ a, σ.own a → σ0.own a ∨ Unm m0 a) ∧
    ∀ b ∈ σ0.live, b ∉ sc.blocks T → b ∈ σ.live

/-- **A block handed out along the fragment**: live at `σ`, not at `m0`, mapped and not wrapping in `d`, each
byte the runtime's at `m0` or not data memory then. -/
def FreshK (σ0 σ : RtState) (m0 : MachineData) (b : BitVec 64 × Nat) (d : MachineData) : Prop :=
  b ∈ σ.live ∧ b ∉ σ0.live ∧ Mapped d.dmem b.1 b.2 ∧ NoWrap b.1 b.2 ∧
    ∀ i < b.2, σ0.own (b.1 + BitVec.ofNat 64 i) ∨ Unm m0 (b.1 + BitVec.ofNat 64 i)

/-- The frame (with the callees' return slot) is apart from every GOT slot of the runtime. -/
def FrameGotApart (m0 : MachineData) : Prop := GotApart (Fragment.fragBase m0) 2896

/-- `NewPost` with the runtime owning, after the call, only what it owned or what was unmapped. -/
def NewPostK (rt : Runtime) (S : Nat) (σ : RtState) (lanes numLeaves rowWords dataWords leafWords : Nat)
    (m m' : MachineData) : Prop :=
  let st := Builder.new numLeaves rowWords dataWords leafWords lanes
  ∃ σ' np up ups, RtPost rt S σ σ' (InRange (reg m .rdi) builderBytes) m m' ∧ KeepsLive σ σ' ∧
    BuilderAt m'.dmem (reg m .rdi) lanes st np up ups none ∧
    (∀ r ∈ (builderRegions (reg m .rdi) np up ups none st).tail, 0 < r.2 → Fresh S σ σ' m m' r.1 r.2) ∧
    ∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone

end

end

end ProverAsm.Commit.X64.Keep
