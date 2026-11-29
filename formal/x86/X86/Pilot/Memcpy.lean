module

public import X86.Spec.Frame

/-!
# `memcpy`'s contract

`memcpy(dst, src, n)` (compiler_builtins, the program's own): the `n` bytes at RSI copied to RDI, which it returns in
RAX, for buffers apart. It writes nothing else but up to 32 bytes of the red zone, at RSP - 40; it reads the
return address at RSP. A caller applies the contract at its `call memcpy`, the program's proof of it supplying the
`Spec` (`X86.Pilot.KeccakF.spec` takes it as a hypothesis).
-/

namespace X86.Pilot.Memcpy

@[expose] public section

/-- The destination, the source and the length. -/
def dst (m : MachineData) : BitVec 64 := reg m .rdi
def src (m : MachineData) : BitVec 64 := reg m .rsi
def len (m : MachineData) : Nat := (reg m .rdx).toNat

/-- The red zone and the return address: the 48 bytes from RSP - 40. -/
def zone (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 40

/-- The precondition: both buffers data memory, apart, not wrapping; the red zone and the return address too, apart
from both. -/
structure Pre (m : MachineData) : Prop where
  dMap : Mapped m.dmem (dst m) (len m)
  dNw : NoWrap (dst m) (len m)
  sMap : Mapped m.dmem (src m) (len m)
  sNw : NoWrap (src m) (len m)
  ds : Apart (dst m) (len m) (src m) (len m)
  zMap : Mapped m.dmem (zone m) 48
  zNw : NoWrap (zone m) 48
  dz : Apart (dst m) (len m) (zone m) 48
  sz : Apart (src m) (len m) (zone m) 48

/-- The postcondition: the destination holds the source's bytes; RAX the destination; every other byte as it was but
the red zone's 40 bytes below the return address; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  bytesOf m'.dmem (dst m) (len m) = bytesOf m.dmem (src m) (len m) ∧ reg m' .rax = dst m ∧
    SameOutside m.dmem m'.dmem (fun p => InRange (dst m) (len m) p ∨ InRange (zone m) 40 p) ∧ Saved m m'

end

end X86.Pilot.Memcpy
