module

public import X86.Pilot.LayoutOfModel
public import X86.Pilot.PushKit
public import X86.Pilot.CoordSpec
public import X86.Pilot.LeafCoordSpec
public import X86.Pilot.GPowersTask
public import X86.Pilot.KeccakF
public import X86.Cfg.SimBoundary

/-!
# `cpu::layout::layout_of`: the contract

Registers: the result (`Layout`, 208 bytes) RDI, `log_bytecode` RSI, `log_mem` RDX, `&rows` RCX (six words).
`Layout`'s fields as the binary lays them out: `push` (0), `pull` (24), `count` (48), each `Vec<Block>` (capacity,
pointer, length), `placements` (72, a `Vec` of 16-byte `Placement`s: `n_vars` at 0, `offset` at 8), `shape.mu` (96),
`shape.n_lanes` (104), `taus` (112), `rows` (160). A `Block` is 80 bytes: `owner` (tag 0 or 1, the table at 8),
`coords` (16, a `Vec` of 32-byte `Coord`s), `padding` (40, a `Vec` of words), `kappa` (64), `rows` (72).

The static flushes (`tables::Flush`, 456 bytes: `push` 16 `C`s, `pull`'s two `(at, C)` from 384, `len` at 448) at
the six labels `flL` decode (`FlushAt`) to the model's `FlushM`s (`flOf`). The callees' stacks lie below the frame
(`936` bytes below the entry RSP): the window `W` of `wN = stack + 4096` bytes holds them all for trees of depth at
most 8 (`Pre.dep`).

The postcondition: `Layout`'s fields are the model's (`LayoutOfModel`), every byte outside the result, the window,
the registry and bytes fresh at the entry as it was, the registry's entries at data bytes of the entry kept, the
callee-saved registers and data memory kept.
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit

@[expose] public section

/-! ## Labels and entry values -/

def floorsL : Label := ".Lanon.3825c34f5a8ce124acc549245dc313b3.127"
def basesL : Label := ColKappa.t8L
def widthsL : Label := ColKappa.t9L
/-- `count_columns()`' ends and starts. -/
def swEndL : Label := ".Lswitch.table._RNvNtNtCsadhuIQTyA0g_19stable_lean_vm_core3cpu6layout9layout_of"
def swStartL : Label := ".Lswitch.table._RNvNtNtCsadhuIQTyA0g_19stable_lean_vm_core3cpu6layout9layout_of.807"
/-- The flush arrays, by table. -/
def flL : Nat → Label
  | 0 => ".Lanon.d2f9437bc0fe25e7dea6e2f592fd4de7.21"
  | 1 => ".Lanon.d2f9437bc0fe25e7dea6e2f592fd4de7.24"
  | 2 => ".Lanon.d2f9437bc0fe25e7dea6e2f592fd4de7.25"
  | 3 => ".Lanon.d2f9437bc0fe25e7dea6e2f592fd4de7.28"
  | 4 => ".Lanon.d2f9437bc0fe25e7dea6e2f592fd4de7.31"
  | _ => ".Lanon.d2f9437bc0fe25e7dea6e2f592fd4de7.32"

/-- Small words as little-endian bytes. -/
def floorsBytes : List UInt8 := ColKappa.wordBytes floors
def swEndBytes : List UInt8 := ccEnd.map UInt8.ofNat
def swStartBytes : List UInt8 := ccStart.map UInt8.ofNat

def outOf (m : MachineData) : BitVec 64 := reg m .rdi
def lbOf (m : MachineData) : BitVec 64 := reg m .rsi
def lmOf (m : MachineData) : BitVec 64 := reg m .rdx
def rowsP (m : MachineData) : BitVec 64 := reg m .rcx
/-- `rows[t]`. -/
def rowW (m : MachineData) (t : Nat) : BitVec 64 := word m.dmem (rowsP m + BitVec.ofNat 64 (8 * t))
def rowsOf (m : MachineData) (t : Nat) : Nat := (rowW m t).toNat
def tauOf (m : MachineData) : Nat → Nat := tau (rowsOf m)
/-- `col_kappas(log_mem, log_bytecode, taus)`. -/
def ksOf (m : MachineData) : List (Option (BitVec 64)) := kappas (lbOf m) (lmOf m) (tauOf m)

section
variable [Labels]

def lab (l : Label) : BitVec 64 := (Labels.label l).toBitVec
/-- Flush `i` of table `t`. -/
def flA (t i : Nat) : BitVec 64 := lab (flL t) + BitVec.ofNat 64 (456 * i)

end

/-! ## The static flushes -/

/-- A `tables::Flush` at `p` decodes to `f`: its 16 `C`s, `len` (at most 16), the two pull entries (`at < 16`). -/
def FlushAt (d : DataMem) (Z : BitVec 64 → Prop) (p : BitVec 64) (f : FlushM) : Prop :=
  f.push.length = 16 ∧ (∀ j (h : j < f.push.length), CAt d Z (p + BitVec.ofNat 64 (24 * j)) f.push[j]) ∧
    word d (p + BitVec.ofNat 64 448) = BitVec.ofNat 64 f.len ∧ f.len ≤ 16 ∧ f.pull.length = 2 ∧
    ∀ e (h : e < f.pull.length), word d (p + BitVec.ofNat 64 (384 + 32 * e)) = BitVec.ofNat 64 f.pull[e].1 ∧
      f.pull[e].1 < 16 ∧ CAt d Z (p + BitVec.ofNat 64 (392 + 32 * e)) f.pull[e].2

section
variable [Labels]

open Classical in
/-- Flush `i` of table `t` as memory holds it. -/
noncomputable def flOf (m : MachineData) (t i : Nat) : FlushM :=
  if h : ∃ f, FlushAt m.dmem (fun _ => True) (flA t i) f then Classical.choose h else ⟨[], 0, []⟩

end

/-! ## The bus blocks in memory -/

/-- A `Block` at `p` holding `b`: the owner's tag and table, `coords` (`CoordAt`, a `Sum`'s elements' bytes in `Y`),
`padding`'s words, `kappa`, `rows`; the two arrays' bytes in `Y`. -/
def BlockAt (d : DataMem) (Y : BitVec 64 → Prop) (p : BitVec 64) (b : BlockM) : Prop :=
  word d p = (if b.owner.isSome then 1 else 0) ∧ (∀ o, b.owner = some o → word d (p + 8#64) = o) ∧
    lenAt d (p + 16#64) = b.coords.length ∧
    (∀ j (h : j < b.coords.length),
      CoordAt d Y (ptrAt d (p + 16#64) + BitVec.ofNat 64 (32 * j)) b.coords[j]) ∧
    (∀ j < 32 * b.coords.length, Y (ptrAt d (p + 16#64) + BitVec.ofNat 64 j)) ∧
    lenAt d (p + 40#64) = b.padding.length ∧
    (∀ j (h : j < b.padding.length), word d (ptrAt d (p + 40#64) + BitVec.ofNat 64 (8 * j)) = b.padding[j]) ∧
    (∀ j < 8 * b.padding.length, Y (ptrAt d (p + 40#64) + BitVec.ofNat 64 j)) ∧
    word d (p + 64#64) = b.kappa ∧ word d (p + 72#64) = b.rows

/-- A `Vec<Block>` at `v` holding `bs`. -/
def BlocksAt (d : DataMem) (Y : BitVec 64 → Prop) (v : BitVec 64) (bs : List BlockM) : Prop :=
  lenAt d v = bs.length ∧ ∀ i (h : i < bs.length), BlockAt d Y (ptrAt d v + BitVec.ofNat 64 (80 * i)) bs[i]

/-- A `Vec<Placement>` at `v` holding `ps`. -/
def PlacementsAt (d : DataMem) (v : BitVec 64) (ps : List (BitVec 64 × BitVec 64)) : Prop :=
  lenAt d v = ps.length ∧ ∀ j (h : j < ps.length),
    word d (ptrAt d v + BitVec.ofNat 64 (16 * j)) = ps[j].1 ∧
      word d (ptrAt d v + BitVec.ofNat 64 (16 * j + 8)) = ps[j].2

section
variable [XHost]

/-- The final pc, `g_pow((1 << log_bytecode) - 1)` as `boundary_blocks` computes it. -/
def fpcOf (m : MachineData) : BitVec 64 :=
  GPowersTask.gpowE m
    ((UnOp.apply .not .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 18446744073709551615) (lbOf m))).toNat % 2 ^ 32)

/-- The model's blocks after the tables below `n`. -/
noncomputable def pushOf (m : MachineData) (n : Nat) : List BlockM :=
  pushM (LeafCoord.gpw m) (rowsOf m) (flOf m) (lbOf m) (lmOf m) (fpcOf m) n
noncomputable def pullOf (m : MachineData) (n : Nat) : List BlockM :=
  pullM (LeafCoord.gpw m) (rowsOf m) (flOf m) (lbOf m) (lmOf m) (fpcOf m) n
def countOf (m : MachineData) (n : Nat) : List BlockM := countM (LeafCoord.gpw m) (rowsOf m) n

end

/-! ## Read-only objects -/

/-- The read-only data the function and its callees read: `TABLE_LOG_FLOORS`, `GLOBAL_COLUMN_BASES`,
`TABLE_WIDTHS`, the switch tables, the flush arrays, `boundary_blocks`' constants, `col_kappa_sources`' constant-pool
words, Keccak's round constants, `g_pow`'s tables and mask, the jump tables of `Coord` and `leaf::coord_at`. -/
inductive Ob where
  | floors | bases | widths | swEnd | swStart | fl (t : Nat) | bA | bC | ck2 | ck3 | rc | gLo | gHi | gM | cJt | lJt
  deriving DecidableEq

def Ob.ok : Ob → Prop
  | .fl t => t < 6
  | _ => True

section
variable [XHost]

/-- An object's place and size. -/
def oAt : Ob → BitVec 64 × Nat
  | .floors => (lab floorsL, 48)
  | .bases => (lab basesL, 48)
  | .widths => (lab widthsL, 48)
  | .swEnd => (lab swEndL, 6)
  | .swStart => (lab swStartL, 6)
  | .fl t => (lab (flL t), 456 * flN.getD t 0)
  | .bA => (X86.Cfg.Boundary.aT, 32)
  | .bC => (X86.Cfg.Boundary.cT, 4)
  | .ck2 => (lab ColKappa.c2L, 4)
  | .ck3 => (lab ColKappa.c3L, 4)
  | .rc => (lab KeccakF.rcL, 192)
  | .gLo => (GPow.loT, 524288)
  | .gHi => (GPow.hiT, 524288)
  | .gM => (GPow.mT, 8)
  | .cJt => (Coord.jtT, 40)
  | .lJt => (LeafCoord.jtT, 56)

end

section
variable [AllocModel] [XHost]

/-- The window's size below the entry RSP, its base. -/
def wN : Nat := stack + 4096
def W (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 wN

/-- Where the static `C`s' bytes lie: off the window, the registry, the result and the jump tables. -/
def Zr (m : MachineData) (a : BitVec 64) : Prop :=
  ¬InRange (W m) (wN + 8) a ∧ ¬InRange base size a ∧ ¬InRange (outOf m) 208 a ∧ ¬InRange Coord.jtT 40 a ∧
    ¬InRange LeafCoord.jtT 56 a

/-- The precondition. The window (and the return address) data memory, not wrapping, apart from the registry, RSP
`8 mod 16`, DF clear; the result's 208 bytes, `rows`' 48 and each read-only object data memory, not wrapping, apart
from each other, the window and the registry; the tables' bytes; each static flush decoding, in `Zr`, its trees of
depth at most 8. -/
structure Pre (m : MachineData) : Prop where
  sp : wN ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  df : m.df = false
  wMap : Mapped m.dmem (W m) (wN + 8)
  wNw : NoWrap (W m) (wN + 8)
  wG : Apart (W m) (wN + 8) base size
  oMap : Mapped m.dmem (outOf m) 208
  oNw : NoWrap (outOf m) 208
  oW : Apart (outOf m) 208 (W m) (wN + 8)
  oG : Apart (outOf m) 208 base size
  rMap : Mapped m.dmem (rowsP m) 48
  rNw : NoWrap (rowsP m) 48
  rW : Apart (rowsP m) 48 (W m) (wN + 8)
  rG : Apart (rowsP m) 48 base size
  rO : Apart (rowsP m) 48 (outOf m) 208
  obMap : ∀ o, o.ok → Mapped m.dmem (oAt o).1 (oAt o).2
  obNw : ∀ o, o.ok → NoWrap (oAt o).1 (oAt o).2
  obW : ∀ o, o.ok → Apart (oAt o).1 (oAt o).2 (W m) (wN + 8)
  obG : ∀ o, o.ok → Apart (oAt o).1 (oAt o).2 base size
  obO : ∀ o, o.ok → Apart (oAt o).1 (oAt o).2 (outOf m) 208
  obR : ∀ o, o.ok → Apart (oAt o).1 (oAt o).2 (rowsP m) 48
  obAp : ∀ o o', o.ok → o'.ok → o ≠ o' → Apart (oAt o).1 (oAt o).2 (oAt o').1 (oAt o').2
  floorsAt : BytesAt m.dmem (lab floorsL) floorsBytes
  basesAt : BytesAt m.dmem (lab basesL) ColKappa.basesBytes
  widthsAt : BytesAt m.dmem (lab widthsL) ColKappa.widthsBytes
  swEndAt : BytesAt m.dmem (lab swEndL) swEndBytes
  swStartAt : BytesAt m.dmem (lab swStartL) swStartBytes
  bAAt : BytesAt m.dmem X86.Cfg.Boundary.aT X86.Cfg.Boundary.aBytes
  bCAt : BytesAt m.dmem X86.Cfg.Boundary.cT X86.Cfg.Boundary.cBytes
  ck2At : BytesAt m.dmem (lab ColKappa.c2L) ColKappa.c2Bytes
  ck3At : BytesAt m.dmem (lab ColKappa.c3L) ColKappa.c3Bytes
  rcAt : BytesAt m.dmem (lab KeccakF.rcL) KeccakF.rcBytes
  gMAt : BytesAt m.dmem GPow.mT GPow.mBytes
  cJt : ∀ t < 5, word m.dmem (Coord.jtT + BitVec.ofNat 64 (8 * t)) = (Labels.label (Coord.jtLab t)).toBitVec
  lJt : ∀ t < 7, word m.dmem (LeafCoord.jtT + BitVec.ofNat 64 (8 * t)) =
    (Labels.label (LeafCoord.jtLab t)).toBitVec
  fl : ∀ t < 6, ∀ i < flN.getD t 0, FlushAt m.dmem (Zr m) (flA t i) (flOf m t i)
  dep : ∀ t < 6, ∀ i < flN.getD t 0, C.depthL (flOf m t i).push ≤ 8 ∧
    C.depthL ((flOf m t i).pull.map Prod.snd) ≤ 8

/-- What the function writes: the result, the window, the registry, bytes fresh at the entry. -/
def Wr (m : MachineData) (a : BitVec 64) : Prop :=
  InRange (outOf m) 208 a ∨ InRange (W m) wN a ∨ InRange base size a ∨ m.dmem.get? a = none

/-- The result's three `Vec<Block>` headers. -/
def oH (m : MachineData) : List (BitVec 64) := [outOf m, outOf m + 24#64, outOf m + 48#64]

/-- A `Vec` of `e`-byte elements at `v` owning its buffer: dangling for no capacity, else nonnull, live with its size,
data memory, not wrapping, off the registry, not data memory at the entry `m`. -/
def VOwn (m : MachineData) (d : DataMem) (v : BitVec 64) (e : Nat) : Prop :=
  lenAt d v ≤ capAt d v ∧ capAt d v * e < 2 ^ 63 ∧ (capAt d v = 0 → ptrAt d v = 8#64) ∧
    (capAt d v ≠ 0 → ptrAt d v ≠ 0 ∧ live d (ptrAt d v) = some (capAt d v * e) ∧
      Mapped d (ptrAt d v) (capAt d v * e) ∧ NoWrap (ptrAt d v) (capAt d v * e) ∧
      Apart (ptrAt d v) (capAt d v * e) base size ∧
      ∀ i < capAt d v * e, m.dmem.get? (ptrAt d v + BitVec.ofNat 64 i) = none)

/-- A byte of the returned blocks' arrays: not data memory at the entry, data memory, off the registry and the
`Vec<Block>` buffers. -/
def YR (m m' : MachineData) (a : BitVec 64) : Prop :=
  m.dmem.get? a = none ∧ (m'.dmem.get? a).isSome ∧ ¬InRange base size a ∧
    ∀ v ∈ oH m, capAt m'.dmem v ≠ 0 → ¬InRange (ptrAt m'.dmem v) (capAt m'.dmem v * 80) a

/-- **The returned buffers owned**: each `Vec<Block>`'s (`VOwn`, 80-byte elements), pairwise apart; the
placements' 158 entries (2528 bytes) nonnull, live, data memory, not wrapping, off the registry, not data memory at the
entry, apart from the `Vec<Block>` buffers. -/
def Own (m m' : MachineData) : Prop :=
  (∀ v ∈ oH m, VOwn m m'.dmem v 80) ∧
    (∀ v ∈ oH m, ∀ v' ∈ oH m, v ≠ v' → capAt m'.dmem v ≠ 0 → capAt m'.dmem v' ≠ 0 →
      Apart (ptrAt m'.dmem v) (capAt m'.dmem v * 80) (ptrAt m'.dmem v') (capAt m'.dmem v' * 80)) ∧
    (ptrAt m'.dmem (outOf m + 72#64) ≠ 0 ∧ live m'.dmem (ptrAt m'.dmem (outOf m + 72#64)) = some 2528 ∧
      Mapped m'.dmem (ptrAt m'.dmem (outOf m + 72#64)) 2528 ∧ NoWrap (ptrAt m'.dmem (outOf m + 72#64)) 2528 ∧
      Apart (ptrAt m'.dmem (outOf m + 72#64)) 2528 base size ∧
      (∀ i < 2528, m.dmem.get? (ptrAt m'.dmem (outOf m + 72#64) + BitVec.ofNat 64 i) = none) ∧
      ∀ v ∈ oH m, capAt m'.dmem v ≠ 0 →
        Apart (ptrAt m'.dmem (outOf m + 72#64)) 2528 (ptrAt m'.dmem v) (capAt m'.dmem v * 80))

/-- The postcondition: `push`, `pull`, `count` the model's, their arrays' bytes in `YR`; `placements`, `shape`,
`taus`, `rows` the model's; the returned buffers owned (`Own`); every byte outside `Wr` as it was; the registry's
entries at the entry's data bytes kept; the callee-saved registers, data memory and DF kept. -/
noncomputable def Post (m m' : MachineData) : Prop :=
  BlocksAt m'.dmem (YR m m') (outOf m) (pushOf m 6) ∧
    BlocksAt m'.dmem (YR m m') (outOf m + 24#64) (pullOf m 6) ∧
    BlocksAt m'.dmem (YR m m') (outOf m + 48#64) (countOf m 6) ∧
    PlacementsAt m'.dmem (outOf m + 72#64) (placements (ksOf m)) ∧
    word m'.dmem (outOf m + 96#64) = BitVec.ofNat 64 (mu (ksOf m)) ∧
    word m'.dmem (outOf m + 104#64) = BitVec.ofNat 64 (nLanes (ksOf m)) ∧
    (∀ t < 6, word m'.dmem (outOf m + BitVec.ofNat 64 (112 + 8 * t)) = BitVec.ofNat 64 (tauOf m t)) ∧
    (∀ t < 6, word m'.dmem (outOf m + BitVec.ofNat 64 (160 + 8 * t)) = rowW m t) ∧
    Own m m' ∧ SameOutside m.dmem m'.dmem (Wr m) ∧
    (∀ q, (m.dmem.get? q).isSome → live m'.dmem q = live m.dmem q) ∧ Saved m m'

noncomputable def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

end

end

end X86.Pilot.LayoutOf
