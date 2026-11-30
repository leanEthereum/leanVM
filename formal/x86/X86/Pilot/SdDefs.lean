module

public import X86.Pilot.SdWalks
public import X86.Pilot.SdModel
public import X86.Pilot.HashScalars
public import X86.Pilot.DaDigest
public import X86.Pilot.CellsDefs
public import X86.Pilot.SpecExtendLv
public import X86.Pilot.ImageFacts
public import X86.Pilot.SdImage
public import X86.Cfg.Tac2

/-!
# `statement::statement_digest`: the contract

`statement_digest(guest, lists, da_commitment, defer)` (`crates/aggregation/src/statement.rs`), into `out`: the header's
eight scalars (the guest's Fiat-Shamir seed, the 32 bytes at 128 in `guest`; each claim list's Keccak-256 digest; the
digest `da::digest` gives for the commitment) and `defer.cells()` laid out as bytes in a `Vec<u8>` (`spec_extend` per
cell), then hashed (`hash_from_state` from the zero state) and copied out (`hash_to_scalars`). `out` in RDI, `guest`
in RSI, `lists` in RDX, the commitment in RCX, `defer` in R8.
-/

namespace X86.Pilot.Sd

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Model.Keccak X86.Pilot.MallocKit X86.Pilot.PushKit
open X86.Pilot.HasherModel (keccak256L)
open X86.Pilot.KeccakF (rcL rhoL piL rcBytes rhoBytes piBytes tbl)

@[expose] public section

def outOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
def gOf (m : MachineData) : BitVec 64 := m.regs.get64 .rsi
def lsOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdx
def daOf (m : MachineData) : BitVec 64 := m.regs.get64 .rcx
def dfOf (m : MachineData) : BitVec 64 := m.regs.get64 .r8

/-- The zero state `keccak256::hash` starts from. -/
def zL : Label := ".Lanon.d12256a0162cfca439d7922472b72cd2.1"

/-- Claim list `i` of the lists at `ls`: its pointer, its count, its bytes (64 per claim). -/
def lp (d : DataMem) (ls : BitVec 64) (i : Nat) : BitVec 64 := word d (ls + BitVec.ofNat 64 (24 * i + 8))
def ln (d : DataMem) (ls : BitVec 64) (i : Nat) : Nat := (word d (ls + BitVec.ofNat 64 (24 * i + 16))).toNat
def lB (d : DataMem) (ls : BitVec 64) (i : Nat) : List UInt8 := bytesOf d (lp d ls i) (64 * ln d ls i)

/-- A word's bytes, little-endian. -/
def wB (w : BitVec 64) : List UInt8 := (List.range 8).map (byteOf w)

/-- Keccak-256's digest as four words. -/
def dgW (inp : List UInt8) : List (BitVec 64) := (List.range 4).map fun j => (lane (keccak256L inp) j).toBitVec

/-- The header's sixteen words: the seed, both lists' digests, the commitment's digest `dw`. -/
def hdrW (d : DataMem) (g ls : BitVec 64) (dw : Nat → BitVec 64) : List (BitVec 64) :=
  (List.range 4).map (fun j => word d (g + BitVec.ofNat 64 (128 + 8 * j))) ++ dgW (lB d ls 0) ++ dgW (lB d ls 1) ++
    (List.range 4).map dw

/-- `defer.cells()` of `defer` at `s`, as words: the bytecode point's cells, then the value. -/
def cellW (d : DataMem) (s : BitVec 64) : List (BitVec 64) :=
  (elems d (word d (s + BitVec.ofNat 64 8)) 2 (word d (s + BitVec.ofNat 64 16)).toNat).flatten ++
    [word d (s + BitVec.ofNat 64 24), word d (s + BitVec.ofNat 64 32)]

/-- The bytes hashed. -/
def msgL (d : DataMem) (g ls s : BitVec 64) (dw : Nat → BitVec 64) : List UInt8 := (hdrW d g ls dw ++ cellW d
  s).flatMap wB

/-- The commitment option at `r`: its tag, its root's words and bytes, the seeded sponge. -/
def hasRoot (d : DataMem) (r : BitVec 64) : Prop := (d.get? r).getD 0 = 1
def rootW (d : DataMem) (r : BitVec 64) (j : Nat) : BitVec 64 := word d (r + BitVec.ofNat 64 (1 + 8 * j))
def spg (d : DataMem) (r : BitVec 64) : X86.Model.Sponge.Sponge := DaDigestModel.s0 (rootW d r)

/-- `dw` is `da::digest`'s output: zeros without a root, else the root's hash after the smallest passing nonce. -/
def DaOk (d : DataMem) (r : BitVec 64) (dw : Nat → BitVec 64) : Prop :=
  (¬hasRoot d r → ∀ j < 4, dw j = 0) ∧
  (hasRoot d r → ∃ n, n < 2 ^ 64 ∧ DaDigestModel.okN (spg d r) n = true ∧
    (∀ i < n, DaDigestModel.okN (spg d r) i = false) ∧ ∀ j < 4,
      dw j = (lane (DaDigestModel.digestOf (DaDigestModel.bytesAt d (r + BitVec.ofNat 64 1) 32) (spg d r) n)
        j).toBitVec)

section
variable [AllocModel]

/-- The frame's base (the walks' region 0), 280 bytes below RSP; the body's RSP 16 above it. -/
def Z (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 280
/-- The stack: the callees' (`da::digest`'s 2152 bytes, the allocator's), the frame, the return address. -/
def K (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 (stack + 2424)

/-- `defer`'s cells: their pointer and count. -/
def cP (m : MachineData) : BitVec 64 := word m.dmem (dfOf m + BitVec.ofNat 64 8)
def nC (m : MachineData) : Nat := (word m.dmem (dfOf m + BitVec.ofNat 64 16)).toNat

variable [XHost]

/-- The precondition: the program's image loaded; the stack `K` data memory, not wrapping, apart from the registry,
aligned as at a call; DF clear; `out`, the seed, the lists, their claims, the zero state, the tables, the label and
the commitment that `da::digest` reads, `defer` and its cells data memory, not wrapping, apart from the stack, `out`
and those read after an allocation apart from the registry; the immediates below `2 ^ 32`; with a root, a passing
nonce (the search would not end otherwise); the cells' clone and the bytes' vector within `isize::MAX`. -/
structure Pre (m : MachineData) : Prop where
  img : X86.Code.ImageLoaded m
  sp : stack + 2424 ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  df : m.df = false
  kMap : Mapped m.dmem (K m) (stack + 2432)
  kNw : NoWrap (K m) (stack + 2432)
  kG : Apart (K m) (stack + 2432) base size
  oMap : Mapped m.dmem (outOf m) 32
  oNw : NoWrap (outOf m) 32
  oK : Apart (outOf m) 32 (K m) (stack + 2432)
  oG : Apart (outOf m) 32 base size
  gMap : Mapped m.dmem (gOf m + BitVec.ofNat 64 128) 32
  gNw : NoWrap (gOf m + BitVec.ofNat 64 128) 32
  gK : Apart (gOf m + BitVec.ofNat 64 128) 32 (K m) (stack + 2432)
  lMap : Mapped m.dmem (lsOf m) 48
  lNw : NoWrap (lsOf m) 48
  lK : Apart (lsOf m) 48 (K m) (stack + 2432)
  cMap : ∀ i < 2, Mapped m.dmem (lp m.dmem (lsOf m) i) (64 * ln m.dmem (lsOf m) i)
  cLt : ∀ i < 2, (lp m.dmem (lsOf m) i).toNat + 64 * ln m.dmem (lsOf m) i < 2 ^ 64
  cK : ∀ i < 2, Apart (lp m.dmem (lsOf m) i) (64 * ln m.dmem (lsOf m) i) (K m) (stack + 2432)
  zNw : NoWrap (tbl zL) 200
  zLo : (tbl zL).toNat < 2 ^ 32
  zK : Apart (tbl zL) 200 (K m) (stack + 2432)
  zG : Apart (tbl zL) 200 base size
  rcNw : NoWrap (tbl rcL) 192
  rcLo : (tbl rcL).toNat < 2 ^ 32
  rcK : Apart (tbl rcL) 192 (K m) (stack + 2432)
  rcG : Apart (tbl rcL) 192 base size
  rhoNw : NoWrap (tbl rhoL) 100
  rhoK : Apart (tbl rhoL) 100 (K m) (stack + 2432)
  piNw : NoWrap (tbl piL) 200
  piK : Apart (tbl piL) 200 (K m) (stack + 2432)
  rhoPi : Apart (tbl rhoL) 100 (tbl piL) 200
  lbNw : NoWrap DaDigest.labT 23
  lbLo : DaDigest.labT.toNat < 2 ^ 32
  lbK : Apart DaDigest.labT 23 (K m) (stack + 2432)
  rMap : Mapped m.dmem (daOf m) 33
  rNw : NoWrap (daOf m) 33
  rK : Apart (daOf m) 33 (K m) (stack + 2432)
  rL : Apart (daOf m) 33 DaDigest.labT 23
  found : hasRoot m.dmem (daOf m) → ∃ n < 2 ^ 64, DaDigestModel.okN (spg m.dmem (daOf m)) n = true
  sM : Mapped m.dmem (dfOf m) 40
  sN : NoWrap (dfOf m) 40
  sG : Apart (dfOf m) 40 base size
  sK : Apart (dfOf m) 40 (K m) (stack + 2432)
  n16 : 16 * nC m ≤ 9223372036854775800
  eM : Mapped m.dmem (cP m) (16 * nC m)
  eN : NoWrap (cP m) (16 * nC m)
  eG : Apart (cP m) (16 * nC m) base size
  eK : Apart (cP m) (16 * nC m) (K m) (stack + 2432)
  fit : ncap 16 (nC m) * 16 ≤ 2 ^ 63 - 8
  vfit : 32 * (nC m + 9) < 2 ^ 63

/-- The zero state, from the image. -/
theorem Pre.zAt {m : MachineData} (h : Pre m) : BytesAt m.dmem (tbl zL) (List.replicate 200 0) :=
  X86.Loaded.bytesAt h.img SdImage.zb

/-- `da::digest`'s label, from the image. -/
theorem Pre.lAt {m : MachineData} (h : Pre m) : BytesAt m.dmem DaDigest.labT DaDigestModel.label :=
  X86.Loaded.bytesAt h.img SdImage.lb

/-- The postcondition: `out` the digest of the header's and the cells' bytes, the commitment's digest as
`da::digest` gives it; every entry of the registry kept or gone; every data byte outside `out`, the stack and the
registry as it was; the callee-saved registers, data memory and DF kept. -/
def Post (m m' : MachineData) : Prop :=
  (∃ dw, DaOk m.dmem (daOf m) dw ∧ ∀ j < 4, word m'.dmem (outOf m + BitVec.ofNat 64 (8 * j)) =
    (lane (keccak256L (msgL m.dmem (gOf m) (lsOf m) (dfOf m) dw)) j).toBitVec) ∧
  (∀ q, live m'.dmem q = live m.dmem q ∨ live m'.dmem q = none) ∧
  SameOutside m.dmem m'.dmem (fun q => InRange (outOf m) 32 q ∨ InRange (K m) (stack + 2424) q ∨
    InRange base size q ∨ m.dmem.get? q = none) ∧ Saved m m'

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-- The pushes and the return address, from `Z`. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(232, m.regs.get64 .rbx), (240, m.regs.get64 .r12), (248, m.regs.get64 .r13), (256, m.regs.get64 .r14),
    (264, m.regs.get64 .r15), (272, m.regs.get64 .rbp), (280, word m.dmem (rspOf m))]

/-- What the precondition gives as numbers. -/
structure Geo (m : MachineData) : Prop where
  hZ : (Z m).toNat = (rspOf m).toNat - 280
  hK : (K m).toNat = (rspOf m).toNat - (stack + 2424)
  h0 : stack + 2424 ≤ (rspOf m).toNat
  k0 : (K m).toNat + (stack + 2432) ≤ 2 ^ 64
  e0 : (rspOf m).toNat + 8 ≤ 2 ^ 64

omit [XHost] in
theorem geo {m : MachineData} (sp : stack + 2424 ≤ (rspOf m).toNat) (kNw : NoWrap (K m) (stack + 2432)) : Geo m := by
  have hK : (K m).toNat = (rspOf m).toNat - (stack + 2424) := toNat_below sp
  have hZ : (Z m).toNat = (rspOf m).toNat - 280 := toNat_below (by omega)
  unfold NoWrap at kNw
  refine ⟨hZ, hK, sp, by omega, by omega⟩

end

end

end X86.Pilot.Sd
