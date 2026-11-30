module

public import X86.Pilot.SpecExtendDefs
public import X86.Pilot.ToBytesModel

/-!
# `verifier::wire::write_phase` (`Wire_write_phase_ae44136f`): the contract

`write_phase(out: &mut Vec<u8> = RDI, paths: &[MerklePath] = (RSI, RDX))` (`crates/verifier/src/wire.rs:75`): `out`
extended by the phase's pruned encoding, `ToBytes.phaseBytes` of the paths as `ToBytes.pathAt` reads them (a
`MerklePath` is 56 bytes: the leaf's pointer at 8 and length at 16, the siblings' at 32 and 40, `leaf_index` at 48).
`phaseBytes` transcribes `formal/lean_vm/LeanVM/Wire/Encoding.lean`'s `phaseToBytes`, which the bridge's
`Wire.proof_enc_eq` consumes.

`Pre` excludes every panic: between 1 and 256 paths, the first path's height at most 32 and leaf width at most 64 (the
asserts), every path's siblings at least that height (`siblings[level]`), every position a `u32` (`write_u32`), the
encoding's growth of `out` below `isize::MAX`. The paths, their leaves and siblings are only read: data memory, not
wrapping, apart from the window, the registry, `out`'s header and buffer. The window is the stack below the return
address the function and its callees use (`wS` bytes), as `SpecExtend.Pre` states its own.

`Post`: `out` as `spec_extend` leaves it (`SpecExtend.Post`'s form, for `|phaseBytes|` bytes): room, the new length,
the phase's bytes after the old ones; every byte outside the header, the old and new buffers, the registry, the window
and the bytes that were not data memory (the scratch vectors `distinct` and `nodes`) as it was.
-/

namespace X86.Auto.WP

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ToBytes

@[expose] public section

def outOf (m : MachineData) : BitVec 64 := reg m .rdi
def psOf (m : MachineData) : BitVec 64 := reg m .rsi
def nOf (m : MachineData) : Nat := (reg m .rdx).toNat
/-- Path `i`'s address. -/
def pAt (m : MachineData) (i : Nat) : BitVec 64 := psOf m + BitVec.ofNat 64 (56 * i)
def pathI (m : MachineData) (i : Nat) : Path := pathAt m.dmem (pAt m i)
/-- **The paths** the slice holds. -/
def pathsOf (m : MachineData) : List Path := (List.range (nOf m)).map (pathI m)
/-- **The phase's bytes.** -/
def encOf (m : MachineData) : List UInt8 := phaseBytes (pathsOf m)

def lenOf (m : MachineData) : Nat := lenW m.dmem (outOf m)
def capOf (m : MachineData) : Nat := capW m.dmem (outOf m)
def ptrOf (m : MachineData) : BitVec 64 := ptrW m.dmem (outOf m)
/-- `out`'s old buffer. -/
def Old (m : MachineData) : BitVec 64 → Prop := InRange (ptrOf m) (oszW 1 m.dmem (outOf m))

section
variable [AllocModel]

/-- The stack below the return address: the frame (six pushes, 168 bytes, a callee's return address) and the
callees' (at most `spec_extend`'s `stack + 248` and its return address). -/
def wS : Nat := stack + 480

/-- The window's base. -/
def WS (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 wS

/-- Bytes the function only reads. -/
structure Src (m : MachineData) (a : BitVec 64) (n : Nat) : Prop where
  map : Mapped m.dmem a n
  nw : NoWrap a n
  win : n ≠ 0 → Apart a n (WS m) (wS + 8)
  reg : n ≠ 0 → Apart a n base size
  hdr : n ≠ 0 → Apart a n (outOf m) 24
  buf : n ≠ 0 → capOf m ≠ 0 → Apart a n (ptrOf m) (capOf m)

/-- Path `i`: its 56 bytes, its leaf's words and its siblings' bytes readable; its position a `u32`, its siblings at
least the first path's. -/
structure PathOk (m : MachineData) (i : Nat) : Prop where
  src : Src m (pAt m i) 56
  leaf : Src m (word m.dmem (pAt m i + BitVec.ofNat 64 8)) (8 * (pathI m i).leaf.length)
  sibs : Src m (word m.dmem (pAt m i + BitVec.ofNat 64 32)) (32 * (pathI m i).sibs.length)
  idx : (pathI m i).idx < 2 ^ 32
  height : (pathI m 0).sibs.length ≤ (pathI m i).sibs.length

/-- **The precondition.** -/
structure Pre (m : MachineData) : Prop where
  sp : wS ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  wMap : Mapped m.dmem (WS m) (wS + 8)
  wNw : NoWrap (WS m) (wS + 8)
  wG : Apart (WS m) (wS + 8) base size
  hdr : Hdr 1 m.dmem (outOf m) (WS m) (wS + 8)
  arr : Src m (psOf m) (56 * nOf m)
  pos : 0 < nOf m
  le : nOf m ≤ 256
  paths : ∀ i < nOf m, PathOk m i
  height : (pathI m 0).sibs.length ≤ 32
  width : (pathI m 0).leaf.length ≤ 64
  fit : lenOf m + (encOf m).length < 2 ^ 61
  df : m.df = false

/-- What the call may change. -/
def Chg (m : MachineData) (d : DataMem) (q : BitVec 64) : Prop :=
  InRange (outOf m) 24 q ∨ Old m q ∨ InRange (ptrW d (outOf m)) (capW d (outOf m)) q ∨ InRange base size q ∨
    InRange (WS m) wS q ∨ m.dmem.get? q = none

/-- **The postcondition.** -/
def Post (m m' : MachineData) : Prop :=
  Room 1 (encOf m).length m.dmem m'.dmem (outOf m) ∧
    word m'.dmem (outOf m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (lenOf m + (encOf m).length) ∧
    bytesOf m'.dmem (ptrW m'.dmem (outOf m) + BitVec.ofNat 64 (lenOf m)) (encOf m).length = encOf m ∧
    SameOutside m.dmem m'.dmem (Chg m m'.dmem) ∧ SavedOut m m' (Old m)

end

end

end X86.Auto.WP
