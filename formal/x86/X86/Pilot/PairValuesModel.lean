module

public import X86.Pilot.MulUnreduced
public import X86.Pilot.VecLanes
public import X86.Pilot.Gf2Affine
public import X86.Pilot.VecBytes
public import X86.Pilot.Along

/-!
# `keccak_gkr::table::pair_values` (`Table_pair_values`): the model and the contract

`pair_values(summand, source, p, rows, eq)` (`crates/stable_prover/keccak_gkr/src/table.rs`): `source.write(p, rows)`,
or, where it gives no values, `summand.pair(&rows[..BITS], &rows[BITS..])`; each value times `eq` by
`F128::mul_unreduced`. Arguments: RDI the 64-byte result, RSI `&Summand`, RDX `&Source`, RCX `p`, R8 and R9 `rows`,
`eq` on the stack (16 and 24 past RBP, 8 and 16 past the entry RSP).

Layouts. `Summand`: `weights` (ptr 0, len 8), `constant` from 16 (1600 `F128`). `Source`: the tag's low 32 bits at
0, 1 for `Table`; `Table`: the table (ptr 8, len 16), the challenge's eight lanes from 32; `Witness`: `&Layer` at 8,
`&PackFold` at 16 (32 maps of 128 bytes), `padding` (ptr 32, len 40), each 56 bytes: the rows (ptr 8, len 16), the
values from 24. `Layer`: two words, `Layer::state`'s RDI and RSI; at its first: the log of the block size's byte at 24,
the segments at 40, the blocks written at 48 (and `Layer::state`'s words at 8 and 32).

The rows each branch writes (`RowsOk`): `Table`, chunk `r < rows.len / 1600`'s element `e` as `l + challenge (l + h)`
from the table's rows `4 p + 2 r` and `4 p + 2 r + 1` (`tabW`, the product `mul_unreduced` then `reduce`, the challenge
lane `e % 8`); `Witness` past the segments, zeros; a written block, `PackFold::rows` (`foldB`: `transpose_bytes` then
`map_sums`, byte by byte); a padding block, the segment's padding rows. The values (`V`) are `Summand::pair` over the
rows (`pairV`, `Summand::pair`'s model over a memory) where the Rust calls it, else zero or the padding's.
-/

namespace X86.Pilot.PairValuesModel

open X86.Sym
open X86.Pilot.MulUnreduced (kar)
open X86.Pilot.ReduceMap (red64)
open X86.Pilot.Gf2Affine (xorBits affBit)
open X86.Pilot.VecBytes (memByte)
open X86.Pilot.Along (along)

@[expose] public section

/-! ## The arguments -/

def outP (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
def smP (m : MachineData) : BitVec 64 := m.regs.get64 .rsi
def srcP (m : MachineData) : BitVec 64 := m.regs.get64 .rdx
def pN (m : MachineData) : Nat := (m.regs.get64 .rcx).toNat
def rowsP (m : MachineData) : BitVec 64 := m.regs.get64 .r8
def rowsN (m : MachineData) : Nat := (m.regs.get64 .r9).toNat
/-- `eq`'s word `h`, on the stack. -/
def eqW (m : MachineData) (h : Nat) : BitVec 64 := word m.dmem (rspOf m + BitVec.ofNat 64 (8 + 8 * h))

/-- Word `h` of element `i` of an `F128` slice at `P`. -/
def el (d : DataMem) (P : BitVec 64) (i h : Nat) : BitVec 64 := word d (P + BitVec.ofNat 64 (16 * i + 8 * h))

/-- The word at `o` in `Source`. -/
def sw (m : MachineData) (o : Nat) : BitVec 64 := word m.dmem (srcP m + BitVec.ofNat 64 o)

/-- `Source::Table`: the tag's low 32 bits are 1. -/
abbrev IsTab (m : MachineData) : Prop := (wordN m.dmem (srcP m) 4).setWidth 32 = 1#32

/-! ## `Source::Table` -/

def tblP (m : MachineData) : BitVec 64 := sw m 8
def tblN (m : MachineData) : Nat := (sw m 16).toNat
/-- The challenge's lane `e % 8`, word `h`. -/
def chW (m : MachineData) (e h : Nat) : BitVec 64 := sw m (32 + 16 * (e % 8) + 8 * h)
/-- The chunks written: `rows.len / BITS`. -/
def nch (m : MachineData) : Nat := rowsN m / 1600

/-- Row element `i`'s `l` and `h`: element `i % 1600` of table rows `4 p + 2 r` and `4 p + 2 r + 1`, `r = i / 1600`. -/
def tabLo (m : MachineData) (i h : Nat) : BitVec 64 := el m.dmem (tblP m) (6400 * pN m + 3200 * (i / 1600) + i % 1600) h
def tabHi (m : MachineData) (i h : Nat) : BitVec 64 :=
  el m.dmem (tblP m) (6400 * pN m + 3200 * (i / 1600) + 1600 + i % 1600) h
/-- `challenge * (l + h)` unreduced: coefficient `c`, half `q`. -/
def tabAcc (m : MachineData) (i c q : Nat) : BitVec 64 :=
  (kar c (chW m i 0) (chW m i 1) (tabLo m i 0 ^^^ tabHi m i 0) (tabLo m i 1 ^^^ tabHi m i 1)).extractLsb' (64 * q) 64
/-- Row element `i`'s word `h`: `l + challenge (l + h)`. -/
def tabW (m : MachineData) (i h : Nat) : BitVec 64 := tabLo m i h ^^^ red64 (tabAcc m i h 0) (tabAcc m i h 1)

/-! ## `Source::Witness` -/

def layP (m : MachineData) : BitVec 64 := sw m 8
def l0 (m : MachineData) : BitVec 64 := word m.dmem (layP m)
def l1 (m : MachineData) : BitVec 64 := word m.dmem (layP m + BitVec.ofNat 64 8)
def foldP (m : MachineData) : BitVec 64 := sw m 16
def padP (m : MachineData) : BitVec 64 := sw m 32
def padN (m : MachineData) : Nat := (sw m 40).toNat
/-- The word at `o` past the layer's first word. -/
def lw (m : MachineData) (o : Nat) : BitVec 64 := word m.dmem (l0 m + BitVec.ofNat 64 o)
/-- The log of the blocks' size (`Layer::state`'s `logOf`, mod 64). -/
def lg (m : MachineData) : Nat := ((m.dmem.get? (l0 m + BitVec.ofNat 64 24)).getD 0).toNat % 64
/-- `n_blocks`. -/
def nb (m : MachineData) : Nat := 2 ^ lg m / 2 ^ 9
def seg (m : MachineData) : Nat := pN m / nb m
def gI (m : MachineData) : Nat := pN m % nb m
def segs (m : MachineData) : Nat := (lw m 40).toNat
def wrt (m : MachineData) : Nat := (lw m 48).toNat

/-- `layer.state(segment, g)` for a written block (`Layer::state`'s RAX). -/
def blkP (m : MachineData) : BitVec 64 :=
  let g := BitVec.ofNat 64 (gI m)
  let elem := lw m 8 + (g + g * 2) * 8#64
  let rnd := (BitVec.ofNat 64 (seg m) + 1) * lw m 32 - l1 m
  word m.dmem (elem + BitVec.ofNat 64 8) + (18446744073709538816#64 + rnd * 12800#64) <<< 3

def blkB (m : MachineData) (x : Nat) : BitVec 8 := memByte m.dmem (blkP m + BitVec.ofNat 64 x)
/-- Map `t`'s matrix of byte `r`. -/
def matW (m : MachineData) (t r : Nat) : BitVec 64 := word m.dmem (foldP m + BitVec.ofNat 64 (128 * t + 8 * r))
/-- Bit `q` of byte `b` of row element `i < 3200`: the sum over the 32 maps `t` of map `t`'s byte `b` of the block's
byte `64 (i % 1600) + 32 (i / 1600) + t`. -/
def foldBit (m : MachineData) (i b q : Nat) : Bool :=
  xorBits (fun t => affBit (matW m t b) (blkB m (64 * (i % 1600) + 32 * (i / 1600) + t)) q) 32
def foldB (m : MachineData) (i b : Nat) : BitVec 8 := BitVec.ofLanes 8 1 fun q => BitVec.ofBool (foldBit m i b q)

/-- The segment's padding: its rows and values. -/
def padE (m : MachineData) : BitVec 64 := padP m + BitVec.ofNat 64 (56 * seg m)
def pvP (m : MachineData) : BitVec 64 := word m.dmem (padE m + BitVec.ofNat 64 8)
def pvN (m : MachineData) : Nat := (word m.dmem (padE m + BitVec.ofNat 64 16)).toNat
def padRow (m : MachineData) (i h : Nat) : BitVec 64 := el m.dmem (pvP m) i h
def padV (m : MachineData) (k c : Nat) : BitVec 64 := word m.dmem (padE m + BitVec.ofNat 64 (24 + 16 * k + 8 * c))

/-! ## `Summand::pair` over a memory (`PairModel`'s model) -/

/-- The XOR of `f i` for `i < n`. -/
def xs : Nat → (Nat → BitVec 64) → BitVec 64
  | 0, _ => 0
  | n + 1, f => xs n f ^^^ f n

/-- Coefficient `k` of a reduced product (`LayerMulAdd.mulE`). -/
def mulR (a0 a1 b0 b1 : BitVec 64) (k : Nat) : BitVec 64 :=
  red64 ((kar k a0 a1 b0 b1).extractLsb' 0 64) ((kar k a0 a1 b0 b1).extractLsb' 64 64)

def posA (t : Nat) : Nat := 64 * (t / 8) + 8 * (t % 8)
def posB (t : Nat) : Nat := along (64 * (t / 8)) 1 + 8 * (t % 8)
def posC (t : Nat) : Nat := along (64 * (t / 8)) 2 + 8 * (t % 8)

section
variable (d : DataMem) (s lo hi : BitVec 64)

def pxW (k t e h : Nat) : BitVec 64 := el d lo (posB t + e) h ^^^ (if k = 0 then 0 else el d hi (posB t + e) h)
def pyW (k t e h : Nat) : BitVec 64 := el d lo (posC t + e) h ^^^ (if k = 0 then 0 else el d hi (posC t + e) h)
def pbW (k t e cc : Nat) : BitVec 64 :=
  mulR (el d (word d s) (posA t + e) 0) (el d (word d s) (posA t + e) 1) (pxW d lo hi k t e 0) (pxW d lo hi k t e 1)
    cc ^^^ (if k = 0 then el d (s + BitVec.ofNat 64 16) (posA t + e) cc else 0)
def pterm (k t e c q : Nat) : BitVec 64 :=
  (kar c (pbW d s lo hi k t e 0) (pbW d s lo hi k t e 1) (pyW d lo hi k t e 0) (pyW d lo hi k t e 1)).extractLsb'
    (64 * q) 64
/-- `Summand::pair(low, high)`'s value `k`, coefficient `c`, `self` at `s`. -/
def pairV (k c : Nat) : BitVec 64 :=
  red64 (xs 8 fun e => xs 200 fun t => pterm d s lo hi k t e c 0)
    (xs 8 fun e => xs 200 fun t => pterm d s lo hi k t e c 1)

end

/-! ## The values and the result -/

/-- `F128::mul_unreduced`'s word `e`: `[e0 + e2, e1 + x e2]`, `e0 = a0 b0`, `e1 = a0 b1 + a1 b0`, `e2 = a1 b1`. -/
def mulW (a0 a1 b0 b1 : BitVec 64) (e : Nat) : BitVec 64 :=
  if e < 2 then (BitVec.clmul a0 b0 ^^^ BitVec.clmul a1 b1).extractLsb' (64 * e) 64
  else (BitVec.clmul a0 b1 ^^^ BitVec.clmul a1 b0 ^^^ BitVec.clmul a1 b1 <<< 1).extractLsb' (64 * (e - 2)) 64

/-- The pair's values (value `k`, coefficient `c`), `Summand::pair` reading the rows from `d`. -/
def V (m : MachineData) (d : DataMem) (k c : Nat) : BitVec 64 :=
  if IsTab m then (if 3200 ≤ rowsN m then pairV d (smP m) (rowsP m) (rowsP m + BitVec.ofNat 64 25600) k c else 0)
  else if segs m ≤ seg m then 0
  else if gI m < wrt m then pairV d (smP m) (rowsP m) (rowsP m + BitVec.ofNat 64 25600) k c
  else padV m k c

/-- The rows as each branch writes them. -/
structure RowsOk (m : MachineData) (d : DataMem) : Prop where
  tab : IsTab m → ∀ i < 1600 * nch m, ∀ h < 2, el d (rowsP m) i h = tabW m i h
  zero : ¬IsTab m → segs m ≤ seg m → ∀ i < rowsN m, ∀ h < 2, el d (rowsP m) i h = 0
  fold : ¬IsTab m → seg m < segs m → gI m < wrt m → ∀ i < 3200, ∀ b < 16,
    memByte d (rowsP m + BitVec.ofNat 64 (16 * i + b)) = foldB m i b
  pad : ¬IsTab m → seg m < segs m → wrt m ≤ gI m →
    ∀ i < rowsN m, ∀ h < 2, el d (rowsP m) i h = padRow m i h

/-- The stack the function and its callees may write: the 12224 bytes below the return address. -/
def Wb (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 12224

/-- What may change: the result, the rows, the stack below the return address. -/
def Wr (m : MachineData) (p : BitVec 64) : Prop :=
  InRange (outP m) 64 p ∨ InRange (rowsP m) (16 * rowsN m) p ∨ InRange (Wb m) 12224 p

/-- The postcondition: each value times `eq`, unreduced; the rows; nothing else written but the stack; the
callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  (∀ k < 2, ∀ e < 4, word m'.dmem (outP m + BitVec.ofNat 64 (32 * k + 8 * e)) =
    mulW (V m m'.dmem k 0) (V m m'.dmem k 1) (eqW m 0) (eqW m 1) e) ∧
  RowsOk m m'.dmem ∧ SameOutside m.dmem m'.dmem (Wr m) ∧ Saved m m'

/-! ## The precondition -/

section
variable [XHostV]

/-- `transpose_bytes`' tables and `G_SPILL` (`TransposeBytes.T1`, `T2`, `AccReduce.T`). -/
def T1 : BitVec 64 := (Labels.label ".LCPI.X86_transpose_bytes_83be3869.1").toBitVec
def T2 : BitVec 64 := (Labels.label ".LCPI.X86_transpose_bytes_83be3869.2").toBitVec
def TG : BitVec 64 := (Labels.label ".LCPI.Reduce_52eedc55.1").toBitVec

/-- A read-only object: data memory, not wrapping, apart from what the function writes. -/
structure RO (m : MachineData) (a : BitVec 64) (n : Nat) : Prop where
  map : Mapped m.dmem a n
  nw : NoWrap a n
  k : Apart a n (Wb m) 12248
  r : Apart a n (rowsP m) (16 * rowsN m)
  o : Apart a n (outP m) 64

/-- `Source::Table`'s part: the table's rows `4 p` to `4 p + 2 rows.len / 1600` inside it, the challenge 32-byte
aligned. -/
structure TabPre (m : MachineData) : Prop where
  tbl : RO m (tblP m) (16 * tblN m)
  bound : 6400 * pN m + 2 * rowsN m ≤ tblN m
  al : (srcP m).toNat % 32 = 0

/-- `Source::Witness`'s part: the layer's words and header, apart from `Source` and each other; the blocks' count
nonzero. -/
structure WitPre (m : MachineData) : Prop where
  lay : RO m (layP m) 16
  hdr : RO m (l0 m) 56
  sl : Apart (srcP m) 160 (layP m) 16
  sh : Apart (srcP m) 160 (l0 m) 56
  lh : Apart (layP m) 16 (l0 m) 56
  nb0 : nb m ≠ 0
  fold : RO m (foldP m) 4096

/-- A written block's part: `Layer::state`'s bounds (`LayerState.Pre`), the block (BITS positions of 64 bytes), two
rows of `BITS`. -/
structure WrPre (m : MachineData) : Prop where
  hi : gI m < (lw m 16).toNat
  elem : RO m (lw m 8 + BitVec.ofNat 64 (24 * gI m)) 24
  ho : (18446744073709538816#64 + ((BitVec.ofNat 64 (seg m) + 1) * lw m 32 - l1 m) * 12800#64).toNat ≤
    (word m.dmem (lw m 8 + BitVec.ofNat 64 (24 * gI m + 16))).toNat
  hr : 12800 ≤ (word m.dmem (lw m 8 + BitVec.ofNat 64 (24 * gI m + 16)) -
    (18446744073709538816#64 + ((BitVec.ofNat 64 (seg m) + 1) * lw m 32 - l1 m) * 12800#64)).toNat
  blk : RO m (blkP m) 102400
  rows : 3200 ≤ rowsN m

/-- A padding block's part: the segment's padding, apart from `Source`, its rows as many as `rows`. -/
structure PadPre (m : MachineData) : Prop where
  lt : seg m < padN m
  arr : RO m (padP m) (56 * padN m)
  sp : Apart (srcP m) 160 (padP m) (56 * padN m)
  len : pvN m = rowsN m
  rows : RO m (pvP m) (16 * rowsN m)

/-- **The precondition**: the stack (12224 bytes below the return address, the return address and `eq`), the result,
`Source`, `Summand` (its `weights` at least `BITS` long) and the rows data memory, not wrapping, apart; the tables;
each branch's part; DF clear. The bounds are the binary's traps' (the Rust's slice bounds and `copy_from_slice`). -/
structure Pre (m : MachineData) : Prop where
  sp : 12224 ≤ (rspOf m).toNat
  kMap : Mapped m.dmem (Wb m) 12248
  kNw : NoWrap (Wb m) 12248
  oMap : Mapped m.dmem (outP m) 64
  oNw : NoWrap (outP m) 64
  oK : Apart (outP m) 64 (Wb m) 12248
  rMap : Mapped m.dmem (rowsP m) (16 * rowsN m)
  rNw : NoWrap (rowsP m) (16 * rowsN m)
  rK : Apart (rowsP m) (16 * rowsN m) (Wb m) 12248
  rO : Apart (rowsP m) (16 * rowsN m) (outP m) 64
  src : RO m (srcP m) 160
  sm : RO m (smP m) 25616
  wLo : 1600 ≤ (word m.dmem (smP m + BitVec.ofNat 64 8)).toNat
  wts : RO m (word m.dmem (smP m)) 25600
  t1At : BytesAt m.dmem T1
    [8, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]
  t1 : RO m T1 32
  t1Al : T1.toNat % 32 = 0
  t2At : BytesAt m.dmem T2 [1, 2, 4, 8, 16, 32, 64, 128]
  t2 : RO m T2 8
  t12 : Apart T1 32 T2 8
  tg : RO m TG 16
  tg0 : word m.dmem TG = BitVec.ofNat 64 X86.Pilot.VecLanes.G0
  tg1 : word m.dmem (TG + BitVec.ofNat 64 8) = BitVec.ofNat 64 X86.Pilot.VecLanes.G1
  tab : IsTab m → TabPre m
  wit : ¬IsTab m → WitPre m
  wr : ¬IsTab m → seg m < segs m → gI m < wrt m → WrPre m
  pad : ¬IsTab m → seg m < segs m → wrt m ≤ gI m → PadPre m
  df : m.df = false

end

end

end X86.Pilot.PairValuesModel
