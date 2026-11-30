module

public import X86.Pilot.HashManyCall
public import X86.Pilot.HashBytesModel
public import X86.Pilot.FromElemU8
public import X86.Cfg.Tac2

/-!
# `LeafHasher::hash`: the contract

`hash(self, rows, out)` (`crates/stable_prover/pcs/src/merkle.rs`): `n = out.len()` leaves of `row_bytes` bytes each,
leaf `i` hashed from the shared state `self.state` (200 bytes at 0) over its image, `image - row_bytes` zeros then row
`i`, into digest `i`. The binary: `vec![0u8; n * image]` (`from_elem_global`), a `memcpy` of each row behind its
zeros, `hash_many_from_state_uninit`, then `free` of the images (a tail jump) unless empty. `row_bytes` at 200 in
`self`, `image` at 208; RSI and RDX the rows and their length in words, RCX and R8 `out` and its length in digests.

The contract is stated over the arguments as values (`PreV`, `PostV`), so a caller that computes them (the closures
that load `self`) restates it.
-/

namespace X86.Pilot.LeafHash

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.HashManyCall X86.Pilot.HashBytesModel
open X86.Pilot.KeccakF (lanesAt)

@[expose] public section

/-- `row_bytes` and `image` of `self` at `s`. -/
def rbOf (d : DataMem) (s : BitVec 64) : Nat := (word d (s + BitVec.ofNat 64 200)).toNat
def imOf (d : DataMem) (s : BitVec 64) : Nat := (word d (s + BitVec.ofNat 64 208)).toNat

/-- Leaf `i`'s image: `image - row_bytes` zeros, then row `i` of the rows at `r`. -/
def leafL (d : DataMem) (s r : BitVec 64) (i : Nat) : List UInt8 :=
  List.replicate (imOf d s - rbOf d s) 0 ++ bytesOf d (r + BitVec.ofNat 64 (rbOf d s * i)) (rbOf d s)

/-- Digest `i`'s state: Keccak-256 from `self.state` over leaf `i`'s image. -/
def leafH (d : DataMem) (s r : BitVec 64) (i : Nat) : X86.Model.Keccak.KeccakState :=
  digestL (lanesAt d s) (leafL d s r i)

section
variable [AllocModel] [XHost]

/-- The stack: `hash_many`'s frame below this one, the allocator's below `from_elem`'s, and the return address. -/
def KOf (sp : BitVec 64) : BitVec 64 := sp - BitVec.ofNat 64 (stack + 3152)

/-- The precondition over the arguments: `self` (`s`), the rows (`r`, `w` words), `out` (`o`, `n` digests), RSP
(`sp`), memory, DF. The stack `KOf sp` (the return address included) data memory, not wrapping, apart from the
registry, aligned as at a call; DF clear; the registry at the top of the address space (a ghost region no allocation
reaches, so the images' end is an address); `self`'s 216 bytes, the rows and `out` data memory, not wrapping, apart
from the stack and the registry, the state apart from `out`; the rows `n` leaves of
`row_bytes` bytes (else the asserts panic), `0 < row_bytes ≤ image` (else `chunks_exact` panics), the images and
`out` below `2^63` bytes (else the allocation fails); the tables `hash_many` reads, apart from the stack, `out` and
the registry. -/
structure PreV (s r w o n sp : BitVec 64) (d : DataMem) (df : Bool) : Prop where
  kLo : stack + 3160 ≤ sp.toNat
  al : sp.toNat % 16 = 8
  kMap : Mapped d (KOf sp) (stack + 3160)
  kNw : NoWrap (KOf sp) (stack + 3160)
  kG : Apart (KOf sp) (stack + 3160) base size
  df : df = false
  top : InRange base size (BitVec.allOnes 64)
  sMap : Mapped d s 216
  sNw : NoWrap s 216
  sK : Apart s 216 (KOf sp) (stack + 3160)
  sG : Apart s 216 base size
  rMap : Mapped d r (8 * w.toNat)
  rNw : NoWrap r (8 * w.toNat)
  rK : Apart r (8 * w.toNat) (KOf sp) (stack + 3160)
  rG : Apart r (8 * w.toNat) base size
  oMap : Mapped d o (32 * n.toNat)
  oNw : NoWrap o (32 * n.toNat)
  oK : Apart o (32 * n.toNat) (KOf sp) (stack + 3160)
  oG : Apart o (32 * n.toNat) base size
  sO : Apart s 200 o (32 * n.toNat)
  eq : 8 * w.toNat = rbOf d s * n.toNat
  rb0 : 0 < rbOf d s
  rbI : rbOf d s ≤ imOf d s
  l63 : imOf d s * n.toNat < 2 ^ 63
  o63 : 32 * n.toNat < 2 ^ 63
  tabs : Tabs d
  tK : TabsAp (KOf sp) (stack + 3160)
  tO : TabsAp o (32 * n.toNat)
  tG : TabsAp base size

/-- The postcondition over the arguments, from memory `d` to `m'`: digest `i` the first four lanes of `leafH`; every
byte as it was but `out`, the stack below the return address and the registry; the registry as it was but at one
address whose `n * image` bytes were not data memory (the images' block). -/
def PostV (s r o n sp : BitVec 64) (d : DataMem) (m' : MachineData) : Prop :=
  (∀ i < n.toNat, ∀ j < 4, word m'.dmem (o + BitVec.ofNat 64 (32 * i + 8 * j)) =
    (X86.Model.Keccak.lane (leafH d s r i) j).toBitVec) ∧
  SameOutside d m'.dmem (fun q => InRange o (32 * n.toNat) q ∨ InRange (KOf sp) (stack + 3152) q ∨
    InRange base size q) ∧
  (∃ p, (∀ i < imOf d s * n.toNat, d.get? (p + BitVec.ofNat 64 i) = none) ∧
    ∀ q, q ≠ p → live m'.dmem q = live d q)

/-- The arguments of `m`. -/
def sfOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
def rwOf (m : MachineData) : BitVec 64 := m.regs.get64 .rsi
def nwOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdx
def otOf (m : MachineData) : BitVec 64 := m.regs.get64 .rcx
def nOf (m : MachineData) : BitVec 64 := m.regs.get64 .r8

def Pre (m : MachineData) : Prop := PreV (sfOf m) (rwOf m) (nwOf m) (otOf m) (nOf m) (rspOf m) m.dmem m.df

def Post (m m' : MachineData) : Prop :=
  PostV (sfOf m) (rwOf m) (otOf m) (nOf m) (rspOf m) m.dmem m' ∧ Saved m m'

end

end

end X86.Pilot.LeafHash
