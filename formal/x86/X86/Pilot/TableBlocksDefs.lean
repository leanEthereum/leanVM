module

public import X86.Pilot.PushKit
public import X86.Pilot.LeafCoordSpec
public import X86.Pilot.RustAllocKit
public import X86.Pilot.TableBlocksWalks

/-!
# `cpu::layout::table_blocks`: the model and the contract

`table_blocks(out, t, kappa, rows, padding, flushes)` (`crates/stable_prover/lean_vm_core/src/cpu/layout.rs`) pushes
one `Block` on `out` per element `coords` of `flushes`, in order: `kappa`, `rows`, `padding` the vector of
`coord_at(c, padding, GLOBAL_COLUMN_BASES[t])` over `coords`, `coords` itself (moved), `owner: Some(t)`; then frees
`flushes`' buffer. Registers: `out` RDI, `t` RSI, `kappa` RDX, `rows` RCX, `padding` R8 (pointer) and R9 (length);
`&flushes` (its header: capacity, pointer, length) is the word above the return address. A `Block` is 80 bytes:
`owner` (tag 1, `t`), `coords` (capacity, pointer, length), `padding` (capacity, pointer, length), `kappa`, `rows`.
A padding vector of `n` values is `n` fresh words (`__rust_alloc(8 n, 8)`, a trap on null), dangling (8) for `n = 0`.

The callees' stacks lie below the calls' return slot, 208 below the entry RSP: `__rust_alloc`'s and `grow_one`'s
`stack + 216` bytes, `coord_at`'s `64 d + 168` for a tree of depth `d`. With every tree's depth at most `D`, the window
`X D` (from `stack + 424 + 64 D` below the entry RSP to the stack argument's end) holds them all.
-/

namespace X86.Pilot.TableBlocks

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.CoordModel

@[expose] public section

def outOf (m : MachineData) : BitVec 64 := reg m .rdi
/-- `padding`'s pointer and length. -/
def padP (m : MachineData) : BitVec 64 := reg m .r8
def padN (m : MachineData) : Nat := (reg m .r9).toNat
/-- `&flushes`, its header's words. -/
def flp (m : MachineData) : BitVec 64 := word m.dmem (rspOf m + 8#64)
def fcap (m : MachineData) : Nat := (word m.dmem (flp m)).toNat
def fptr (m : MachineData) : BitVec 64 := word m.dmem (flp m + 8#64)
def fn (m : MachineData) : Nat := (word m.dmem (flp m + 16#64)).toNat
/-- Flush `i`'s header and words. -/
def hd (m : MachineData) (i : Nat) : BitVec 64 := fptr m + BitVec.ofNat 64 (24 * i)
def hcap (m : MachineData) (i : Nat) : BitVec 64 := word m.dmem (hd m i)
def hptr (m : MachineData) (i : Nat) : BitVec 64 := word m.dmem (hd m i + 8#64)
def hlenW (m : MachineData) (i : Nat) : BitVec 64 := word m.dmem (hd m i + 16#64)
def hlen (m : MachineData) (i : Nat) : Nat := (hlenW m i).toNat
/-- Coordinate `j` of flush `i`. -/
def cp (m : MachineData) (i j : Nat) : BitVec 64 := hptr m i + BitVec.ofNat 64 (32 * j)

open Classical in
/-- The `Coord` at `cp m i j`. -/
noncomputable def cOf (m : MachineData) (i j : Nat) : Coord :=
  if h : ∃ c, CoordAt m.dmem (fun _ => True) (cp m i j) c then Classical.choose h else .index

/-- `out`'s header: its length, capacity, pointer, block, elements at the entry. -/
def lenM (m : MachineData) : Nat := lenAt m.dmem (outOf m)
def capM (m : MachineData) : Nat := capAt m.dmem (outOf m)
def ptrM (m : MachineData) : BitVec 64 := ptrAt m.dmem (outOf m)
def blkM (m : MachineData) : Nat := blkAt m.dmem (outOf m) 80
def xsOf (m : MachineData) : List (List (BitVec 64)) := elems m.dmem (ptrM m) 10 (lenM m)

/-- The block of flush `i`, its padding at `p`. -/
def blockW (m : MachineData) (i : Nat) (p : BitVec 64) : List (BitVec 64) :=
  [1, reg m .rsi, hcap m i, hptr m i, hlenW m i, hlenW m i, p, hlenW m i, reg m .rdx, reg m .rcx]

/-- The window, as a number of bytes below the entry RSP, and its base. -/
def xlo (D : Nat) [AllocModel] : Nat := stack + 424 + 64 * D
def X [AllocModel] (D : Nat) (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 (xlo D)

section
variable [Labels]

def anonT : BitVec 64 := (Labels.label TableBlocksWalks.anonL).toBitVec
/-- `GLOBAL_COLUMN_BASES[t]`. -/
def baseOf (m : MachineData) : BitVec 64 := word m.dmem (anonT + BitVec.ofNat 64 (8 * (reg m .rsi).toNat))

end

section
variable [XHostV]

/-- `coord_at` of coordinate `j` of flush `i`: `g_pow`'s tables and the padding row read at the entry. -/
noncomputable def val (m : MachineData) (i j : Nat) : BitVec 64 :=
  coordAt (LeafCoord.gpw m) (fun x => word m.dmem (padP m + BitVec.ofNat 64 (8 * x))) (baseOf m) (cOf m i j)

end

section
variable [AllocModel] [XHostV]

/-- Where a tree's bytes lie: off the window, the row, `coord_at`'s jump table, `out`'s header and block, the registry.
-/
def Yt (D : Nat) (m : MachineData) (a : BitVec 64) : Prop :=
  ¬InRange (X D m) (xlo D + 16) a ∧ ¬InRange (padP m) (8 * padN m) a ∧ ¬InRange LeafCoord.jtT 56 a ∧
    ¬InRange (outOf m) 24 a ∧ ¬InRange (ptrM m) (blkM m) a ∧ ¬InRange base size a

/-- The precondition. The stack: the window data memory, not wrapping, apart from the registry, RSP `8 mod 16`, DF
clear. `out` a vector of blocks whose new capacity after `fn` pushes is valid; `&flushes`' header, the flushes'
headers (each capacity below `2 ^ 63`), the row, `GLOBAL_COLUMN_BASES`' first `t + 1` words, `coord_at`'s jump table
and `g_pow`'s tables data memory, not wrapping, apart from the window, the registry, `out`'s header and block.
Each coordinate a tree of depth at most `D` whose bytes lie in `Yt`, valid for `coord_at` (`TableOk`). -/
structure Pre (D : Nat) (m : MachineData) : Prop where
  sp : xlo D ≤ (rspOf m).toNat
  wMap : Mapped m.dmem (X D m) (xlo D + 16)
  wNw : NoWrap (X D m) (xlo D + 16)
  wG : Apart (X D m) (xlo D + 16) base size
  al : (rspOf m).toNat % 16 = 8
  df : m.df = false
  oMap : Mapped m.dmem (outOf m) 24
  oNw : NoWrap (outOf m) 24
  oG : Apart (outOf m) 24 base size
  oW : Apart (outOf m) 24 (X D m) (xlo D + 16)
  vec : VecAt m.dmem (outOf m) 80
  bW : capM m ≠ 0 → Apart (ptrM m) (capM m * 80) (X D m) (xlo D + 16)
  fit : ncap 80 (lenM m + fn m) * 80 ≤ 2 ^ 63 - 8
  hMap : Mapped m.dmem (flp m) 24
  hNw : NoWrap (flp m) 24
  hG : Apart (flp m) 24 base size
  hW : Apart (flp m) 24 (X D m) (xlo D + 16)
  hO : Apart (flp m) 24 (outOf m) 24
  hB : capM m ≠ 0 → Apart (flp m) 24 (ptrM m) (capM m * 80)
  fle : fn m ≤ fcap m
  fcapOk : fcap m * 24 < 2 ^ 63
  fOwn : fcap m ≠ 0 → fptr m ≠ 0 ∧ live m.dmem (fptr m) = some (fcap m * 24) ∧
    Mapped m.dmem (fptr m) (fcap m * 24) ∧ NoWrap (fptr m) (fcap m * 24) ∧
    Apart (fptr m) (fcap m * 24) base size ∧
    Apart (fptr m) (fcap m * 24) (X D m) (xlo D + 16) ∧ Apart (fptr m) (fcap m * 24) (outOf m) 24 ∧
    Apart (fptr m) (fcap m * 24) (flp m) 24 ∧ (capM m ≠ 0 → Apart (fptr m) (fcap m * 24) (ptrM m) (capM m * 80))
  capOk : ∀ i < fn m, (hcap m i).toNat < 2 ^ 63
  lenOk : ∀ i < fn m, 32 * hlen m i < 2 ^ 63
  rMap : Mapped m.dmem (padP m) (8 * padN m)
  rNw : NoWrap (padP m) (8 * padN m)
  rW : Apart (padP m) (8 * padN m) (X D m) (xlo D + 16)
  rG : Apart (padP m) (8 * padN m) base size
  rO : Apart (padP m) (8 * padN m) (outOf m) 24
  rB : capM m ≠ 0 → Apart (padP m) (8 * padN m) (ptrM m) (capM m * 80)
  tMap : Mapped m.dmem anonT (8 * ((reg m .rsi).toNat + 1))
  tNw : NoWrap anonT (8 * ((reg m .rsi).toNat + 1))
  tW : Apart anonT (8 * ((reg m .rsi).toNat + 1)) (X D m) (xlo D + 16)
  tG : Apart anonT (8 * ((reg m .rsi).toNat + 1)) base size
  tO : Apart anonT (8 * ((reg m .rsi).toNat + 1)) (outOf m) 24
  tB : capM m ≠ 0 → Apart anonT (8 * ((reg m .rsi).toNat + 1)) (ptrM m) (capM m * 80)
  jMap : Mapped m.dmem LeafCoord.jtT 56
  jNw : NoWrap LeafCoord.jtT 56
  jt : ∀ t < 7, word m.dmem (LeafCoord.jtT + BitVec.ofNat 64 (8 * t)) = (Labels.label (LeafCoord.jtLab t)).toBitVec
  jW : Apart LeafCoord.jtT 56 (X D m) (xlo D + 16)
  jG : Apart LeafCoord.jtT 56 base size
  jR : Apart LeafCoord.jtT 56 (padP m) (8 * padN m)
  jO : Apart LeafCoord.jtT 56 (outOf m) 24
  jB : capM m ≠ 0 → Apart LeafCoord.jtT 56 (ptrM m) (capM m * 80)
  lMap : Mapped m.dmem GPow.loT 524288
  lNw : NoWrap GPow.loT 524288
  gHMap : Mapped m.dmem GPow.hiT 524288
  gHNw : NoWrap GPow.hiT 524288
  mAt : BytesAt m.dmem GPow.mT GPow.mBytes
  mNw : NoWrap GPow.mT 8
  lW : Apart GPow.loT 524288 (X D m) (xlo D + 16)
  gHW : Apart GPow.hiT 524288 (X D m) (xlo D + 16)
  mW : Apart GPow.mT 8 (X D m) (xlo D + 16)
  lO : Apart GPow.loT 524288 (outOf m) 24
  gHO : Apart GPow.hiT 524288 (outOf m) 24
  mO : Apart GPow.mT 8 (outOf m) 24
  lB : capM m ≠ 0 → Apart GPow.loT 524288 (ptrM m) (capM m * 80)
  gHB : capM m ≠ 0 → Apart GPow.hiT 524288 (ptrM m) (capM m * 80)
  mB : capM m ≠ 0 → Apart GPow.mT 8 (ptrM m) (capM m * 80)
  lh : Apart GPow.loT 524288 GPow.hiT 524288
  lG : Apart GPow.loT 524288 base size
  gHG : Apart GPow.hiT 524288 base size
  mG : Apart GPow.mT 8 base size
  dec : ∀ i < fn m, ∀ j < hlen m i, CoordAt m.dmem (Yt D m) (cp m i j) (cOf m i j)
  top : ∀ i < fn m, ∀ j < hlen m i, ∀ b < 32, Yt D m (cp m i j + BitVec.ofNat 64 b)
  cNw : ∀ i < fn m, ∀ j < hlen m i, NoWrap (cp m i j) 32
  depth : ∀ i < fn m, ∀ j < hlen m i, (cOf m i j).depth ≤ D
  ok : ∀ i < fn m, ∀ j < hlen m i, TableOk (padN m) (baseOf m) (cOf m i j)

/-- A block new since the entry: not wrapping, its bytes outside `out`'s old block (which a `grow_one` may free for
a later allocation) not data memory at the entry, data memory in `d`, apart from the registry. -/
def FreshOut (m : MachineData) (d : DataMem) (p : BitVec 64) (n : Nat) : Prop :=
  NoWrap p n ∧
    (∀ i < n, ¬InRange (ptrM m) (blkM m) (p + BitVec.ofNat 64 i) → m.dmem.get? (p + BitVec.ofNat 64 i) = none) ∧
    Mapped d p n ∧ Apart p n base size

/-- Flush `i`'s padding at `p`: dangling for no coordinates, else a new live block holding the values. -/
def PadAt (m : MachineData) (d : DataMem) (i : Nat) (p : BitVec 64) : Prop :=
  (hlen m i = 0 → p = 8) ∧
    (hlen m i ≠ 0 → p ≠ 0 ∧ FreshOut m d p (8 * hlen m i) ∧ live d p = some (8 * hlen m i) ∧
      ∀ j < hlen m i, word d (p + BitVec.ofNat 64 (8 * j)) = val m i j)

/-- The paddings of the first `n` flushes, at `ps`, apart from each other. -/
def Pads (m : MachineData) (d : DataMem) (ps : Nat → BitVec 64) (n : Nat) : Prop :=
  (∀ i < n, PadAt m d i (ps i)) ∧
    ∀ i < n, ∀ i' < n, i ≠ i' → hlen m i ≠ 0 → hlen m i' ≠ 0 →
      Apart (ps i) (8 * hlen m i) (ps i') (8 * hlen m i')

/-- A byte of one of the first `n` paddings. -/
def InPads (m : MachineData) (ps : Nat → BitVec 64) (n : Nat) (q : BitVec 64) : Prop :=
  ∃ i < n, InRange (ps i) (8 * hlen m i) q

/-- `flushes`' buffer's size, zero for none. -/
def fblk (m : MachineData) : Nat := if fcap m = 0 then 0 else fcap m * 24

/-- What the function writes: `out`'s header, its old and new blocks, the paddings, `flushes`' buffer (freed), the
registry, the stack below the return address. -/
def Wr (D : Nat) (m : MachineData) (d : DataMem) (ps : Nat → BitVec 64) (q : BitVec 64) : Prop :=
  InRange (outOf m) 24 q ∨ InRange (ptrM m) (blkM m) q ∨
    InRange (ptrAt d (outOf m)) (capAt d (outOf m) * 80) q ∨ InPads m ps (fn m) q ∨ InRange (fptr m) (fblk m) q ∨
    InRange base size q ∨ InRange (X D m) (xlo D) q

/-- The registry: the paddings and `out`'s block (if it moved) added, the old block (if it moved) and `flushes`'
buffer gone, every other entry kept. -/
def LiveOut (m : MachineData) (d : DataMem) (ps : Nat → BitVec 64) : Prop :=
  (fcap m ≠ 0 → live d (fptr m) = none) ∧
    (blkM m ≠ 0 → ptrM m ≠ ptrAt d (outOf m) → live d (ptrM m) = none) ∧
    ∀ q, (fcap m ≠ 0 → q ≠ fptr m) → (blkM m ≠ 0 → q ≠ ptrM m) → q ≠ ptrAt d (outOf m) →
      (∀ i < fn m, hlen m i ≠ 0 → q ≠ ps i) → live d q = live m.dmem q

/-- The postcondition: `out` a vector holding the entry's blocks then one per flush, each padding at `ps i`
(`Pads`), apart from `out`'s new block, whose bytes outside the old block were not data memory; `flushes`' buffer
freed; the registry as `LiveOut` says; every byte outside `Wr` as it was; the callee-saved registers kept, every data
byte outside the old block and `flushes`' buffer still data memory. -/
def Post (D : Nat) (m m' : MachineData) : Prop :=
  ∃ ps : Nat → BitVec 64, VecAt m'.dmem (outOf m) 80 ∧ lenAt m'.dmem (outOf m) = lenM m + fn m ∧
    elems m'.dmem (ptrAt m'.dmem (outOf m)) 10 (lenM m + fn m) =
      xsOf m ++ (List.range (fn m)).map (fun i => blockW m i (ps i)) ∧
    Pads m m'.dmem ps (fn m) ∧
    (∀ i < fn m, hlen m i ≠ 0 →
      Apart (ps i) (8 * hlen m i) (ptrAt m'.dmem (outOf m)) (capAt m'.dmem (outOf m) * 80)) ∧
    (∀ i < capAt m'.dmem (outOf m) * 80,
      ¬InRange (ptrM m) (blkM m) (ptrAt m'.dmem (outOf m) + BitVec.ofNat 64 i) →
      m.dmem.get? (ptrAt m'.dmem (outOf m) + BitVec.ofNat 64 i) = none) ∧
    (∀ i < fblk m, m'.dmem.get? (fptr m + BitVec.ofNat 64 i) = none) ∧
    LiveOut m m'.dmem ps ∧ SameOutside m.dmem m'.dmem (Wr D m m'.dmem ps) ∧
    SavedOut m m' (fun q => InRange (ptrM m) (blkM m) q ∨ InRange (fptr m) (fblk m) q)

def Ret (D : Nat) (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post D m st.data

end

end

end X86.Pilot.TableBlocks
