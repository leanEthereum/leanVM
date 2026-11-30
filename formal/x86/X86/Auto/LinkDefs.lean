module

public import X86.Pilot.ExecScalarsLinkSpec

/-!
# `Mem::link` (`Link_365d34c1`): the contract

`Mem::link(&mut self = RDI, a = ESI, b = EDX)` (`crates/stable_prover/lean_vm_core/src/cpu/execute.rs:396`): both
directions, `link1 a b` then `link1 b a` (`MemW.link`), in the terms the other `Mem` callees' contracts use
(`ExecScalarsMemSpec`): at the entry the `Mem` at `M` as `MemCallAt` states it but with the stack of `link` and its
callees (`LinkAt`: `Mem::at`, `get_or_insert` and `grow_one` run `fsz + 8` bytes below the entry, with
`MemCallAt`'s window); after it the model's `Mem` (`MemEff`, writing also within the window) and the callee-saved
registers. The `u32` arguments are their low halves (the binary reads `ESI`, `EDX`). `Pre` asks what `link1Ok` asks
of both directions: no `u32` wraps and no index out of range (the Rust's bounds checks).
-/

namespace X86.Auto.Link

open X86 X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsCuts
open X86.Pilot.ExecScalarsMemSpec

@[expose] public section

/-- The frame: six pushes and 40 bytes below the return address. -/
def fsz : Nat := 88

/-- The stack below the return address `link` needs: its frame and its callees' (`MemCallAt`'s `cStk - 8`). -/
def lStk : Nat := cStk + fsz

variable [AllocModel]

/-- **The `Mem` at `M` at `link`'s entry**: `MemCallAt` with the stack `lStk`. -/
structure LinkAt (m : MachineData) (M : BitVec 64) : Prop where
  stk : Stk lStk m
  inv : MemInv m.dmem M
  hMap : Mapped m.dmem M 144
  hNw : NoWrap M 144
  hW : Apart M 144 (W lStk m) (stack + lStk + 8)
  hG : Apart M 144 base size
  win : ∀ b ∈ memBlocks m.dmem M, b.2 ≠ 0 → Apart b.1 b.2 (W lStk m) (stack + lStk + 8)
  hdr : ∀ b ∈ memBlocks m.dmem M, b.2 ≠ 0 → Apart b.1 b.2 M 144
  al : (rspOf m).toNat % 16 = 8

/-- `link`'s window: its callees' stack, its frame, the return address. -/
def Win (m : MachineData) (q : BitVec 64) : Prop := InRange (W lStk m) (stack + lStk + 8) q

def aOf (m : MachineData) : Nat := (reg m .rsi).toNat % 2 ^ 32
def bOf (m : MachineData) : Nat := (reg m .rdx).toNat % 2 ^ 32

/-- The decoded `Mem` at the entry. -/
def mwOf (m : MachineData) : MemW := memOf m.dmem (reg m .rdi)

/-- **The precondition.** -/
def Pre (m : MachineData) : Prop :=
  LinkAt m (reg m .rdi) ∧ (mwOf m).link1Ok (aOf m) ∧ ((mwOf m).link1 (aOf m) (bOf m)).link1Ok (bOf m)

/-- **The postcondition**: the model's `link`, the callee-saved registers and DF. -/
def Post (m m' : MachineData) : Prop :=
  MemEff m.dmem m'.dmem (reg m .rdi) (Win m) ((mwOf m).link (aOf m) (bOf m)) ∧ Regs m m'

end

end X86.Auto.Link
