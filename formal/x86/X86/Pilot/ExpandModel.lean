module

public import X86.Pilot.ExpandWalks
public import X86.Pilot.MbuFrame
public import X86.Pilot.AccReduce
public import X86.Pilot.Partial

/-!
# The model and contract of `constraints::expand`'s pool task (`New_call_23`)

`expand(form, cols, rows)` (`crates/stable_prover/lean_vm_core/src/constraints.rs`) is
`map_collect(rows.div_ceil(8) * width, |v| ...)`; the task fills items `s..e`. Item `v` is block `b = v / width`, column
`c = v % width`, `load(col)` the eight words of `cols[col]` from `8 b` (`load_k`: zero past `rows`). Odd `c`:
`F128x8::from_array(load(groups[c / 2].0).map(F128::from))`, each word `x` the pair `(x, 0)`. Even `c`: the `Lin` (`lin`
at `c = 0`, else `groups[c / 2 - 1].1`) dotted with `load` (`splat(w).mul_base_unreduced(load(col))` XORed over its
terms), then `reduce`: coefficient `h` of value `e` is `red64` of the XOR of the halves of `clmul (w.h) (load(col)[e])`.

Layout (LTO's): the closure at RDI holds `&width`, `cols` (ptr, len), `&rows`, `&form`, `out`; `form` holds `lin` (ptr
at 8, len at 16) and `groups` (ptr at 32, len at 40); a group is 32 bytes (column at 0, its `Lin`'s ptr at 16, len at
24); a `Lin` term is 24 bytes (column at 0, weight at 8 and 16); a column header is 16 bytes (ptr, len).
-/

namespace X86.Pilot.ExpandModel

open X86.Sym X86.Pilot.ExpandWalks
open X86.Pilot.ReduceMap (red64)
open X86.Pilot.VecLanes (G0 G1)

@[expose] public section

def clOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
def sOf (m : MachineData) : Nat := (m.regs.get64 .rsi).toNat
def eOf (m : MachineData) : Nat := (m.regs.get64 .rdx).toNat
/-- Closure word at `o`. -/
def cw (m : MachineData) (o : Nat) : BitVec 64 := word m.dmem (clOf m + BitVec.ofNat 64 o)
def widthP (m : MachineData) : BitVec 64 := cw m 0
def colsP (m : MachineData) : BitVec 64 := cw m 8
def colsN (m : MachineData) : Nat := (cw m 16).toNat
def rowsP (m : MachineData) : BitVec 64 := cw m 24
def formP (m : MachineData) : BitVec 64 := cw m 32
def outP (m : MachineData) : BitVec 64 := cw m 40
def widthOf (m : MachineData) : Nat := (word m.dmem (widthP m)).toNat
def rowsOf (m : MachineData) : Nat := (word m.dmem (rowsP m)).toNat
/-- `form`'s word at `o`. -/
def fw (m : MachineData) (o : Nat) : BitVec 64 := word m.dmem (formP m + BitVec.ofNat 64 o)
def grP (m : MachineData) : BitVec 64 := fw m 32
def grN (m : MachineData) : Nat := (fw m 40).toNat
/-- Group `g`'s word at `o`. -/
def grW (m : MachineData) (g o : Nat) : BitVec 64 := word m.dmem (grP m + BitVec.ofNat 64 (32 * g + o))

/-- The `Lin` of even column `c`: its terms' address and count. -/
def linOf (m : MachineData) (c : Nat) : BitVec 64 × Nat :=
  if c = 0 then (fw m 8, (fw m 16).toNat) else (grW m (c / 2 - 1) 16, (grW m (c / 2 - 1) 24).toNat)
/-- Where `linOf` is read: `form`'s header or the group, 8 past (the binary's `Lin` header). -/
def linHdr (m : MachineData) (c : Nat) : BitVec 64 :=
  if c = 0 then formP m else grP m + BitVec.ofNat 64 (32 * (c / 2 - 1) + 8)
def termCol (m : MachineData) (L : BitVec 64 × Nat) (t : Nat) : Nat := (word m.dmem (L.1 + BitVec.ofNat 64 (24 * t))).toNat
def termW (m : MachineData) (L : BitVec 64 × Nat) (t h : Nat) : BitVec 64 :=
  word m.dmem (L.1 + BitVec.ofNat 64 (24 * t + 8 + 8 * h))
def colData (m : MachineData) (col : Nat) : BitVec 64 := word m.dmem (colsP m + BitVec.ofNat 64 (16 * col))
def colLen (m : MachineData) (col : Nat) : Nat := (word m.dmem (colsP m + BitVec.ofNat 64 (16 * col + 8))).toNat

/-- `load_k(cols[col], 8 b, rows - 8 b)`'s word `k`. -/
def ld (m : MachineData) (col b k : Nat) : BitVec 64 :=
  if k < rowsOf m - 8 * b then word m.dmem (colData m col + BitVec.ofNat 64 (8 * (8 * b + k))) else 0

/-- Half `h` of the dot's coefficient `cf` of value `e`: the XOR over the terms of `clmul (w.cf) (load(col)[e])`. -/
def dotW (m : MachineData) (L : BitVec 64 × Nat) (b e cf h : Nat) : BitVec 64 :=
  (List.range L.2).foldl (fun a t =>
    a ^^^ (BitVec.clmul (termW m L t cf) (ld m (termCol m L t) b e)).extractLsb' (64 * h) 64) 0

/-- Word `w < 16` of item `v`. -/
def expandW (m : MachineData) (v w : Nat) : BitVec 64 :=
  let b := v / widthOf m
  let c := v % widthOf m
  if c % 2 = 1 then (if w % 2 = 0 then ld m (grW m (c / 2) 0).toNat b (w / 2) else 0)
  else red64 (dotW m (linOf m c) b (w / 2) (w % 2) 0) (dotW m (linOf m c) b (w / 2) (w % 2) 1)

/-- The stack: the pushes and the return address, and the frame below them however the alignment falls. -/
def T (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 976
/-- `out[v]`. -/
def outV (m : MachineData) (v : Nat) : BitVec 64 := outP m + BitVec.ofNat 64 (128 * v)

/-- A column loadable at block `b`: its header and the words `load_k` reads, data memory apart from the stack and the
range's slots; within its length (the `8 b + 7 < len` check, or `partial`'s `8 b + n <= len`). -/
structure ColOk (m : MachineData) (col b : Nat) : Prop where
  lt : col < colsN m
  len : rowsOf m ≤ colLen m col ∨ 8 * b + 8 ≤ colLen m col
  len8 : 8 ≤ rowsOf m - 8 * b → 8 * b + 8 ≤ colLen m col
  dMap : Mapped m.dmem (colData m col + BitVec.ofNat 64 (64 * b)) 64
  dNw : NoWrap (colData m col + BitVec.ofNat 64 (64 * b)) 64
  dK : Apart (colData m col + BitVec.ofNat 64 (64 * b)) 64 (T m) 984
  dO : Apart (colData m col + BitVec.ofNat 64 (64 * b)) 64 (outV m (sOf m)) (128 * (eOf m - sOf m))

/-- A `Lin` usable at block `b`: its terms data memory apart from the stack, the slots and the column headers; each
term's column loadable. -/
structure LinOk (m : MachineData) (L : BitVec 64 × Nat) (b : Nat) : Prop where
  tMap : Mapped m.dmem L.1 (24 * L.2)
  tNw : NoWrap L.1 (24 * L.2)
  tK : Apart L.1 (24 * L.2) (T m) 984
  tO : Apart L.1 (24 * L.2) (outV m (sOf m)) (128 * (eOf m - sOf m))
  tC : Apart L.1 (24 * L.2) (colsP m) (16 * colsN m)
  tR : Apart L.1 (24 * L.2) (rowsP m) 8
  cols : ∀ t < L.2, ColOk m (termCol m L t) b

/-- Item `v` computable: its block within the rows, its group and `Lin` in range, their columns loadable. -/
structure ItemOk (m : MachineData) (v : Nat) : Prop where
  rows : 8 * (v / widthOf m) < rowsOf m
  odd : v % widthOf m % 2 = 1 → v % widthOf m / 2 < grN m ∧
    ColOk m (grW m (v % widthOf m / 2) 0).toNat (v / widthOf m)
  even : v % widthOf m % 2 = 0 → (v % widthOf m ≠ 0 → v % widthOf m / 2 - 1 < grN m) ∧
    LinOk m (linOf m (v % widthOf m)) (v / widthOf m)

variable [XHostV]

/-- The precondition: a nonzero width, every item of the range computable; the stack (`T`, 984 bytes) data memory,
aligned as at a call, DF clear; the closure, `width`, `rows`, `form`'s header, the groups, the column headers, the
range's slots (32-byte aligned for `VMOVAPS`) and `reduce`'s `G_SPILL` data memory, not wrapping, apart. -/
structure Pre (m : MachineData) : Prop where
  wNZ : widthOf m ≠ 0
  items : ∀ v, sOf m ≤ v → v < eOf m → ItemOk m v
  kLo : 976 ≤ (rspOf m).toNat
  kMap : Mapped m.dmem (T m) 984
  kNw : NoWrap (T m) 984
  al : (rspOf m).toNat % 16 = 8
  df : m.df = false
  cMap : Mapped m.dmem (clOf m) 48
  cNw : NoWrap (clOf m) 48
  wMap : Mapped m.dmem (widthP m) 8
  wNw : NoWrap (widthP m) 8
  rMap : Mapped m.dmem (rowsP m) 8
  rNw : NoWrap (rowsP m) 8
  fMap : Mapped m.dmem (formP m) 48
  fNw : NoWrap (formP m) 48
  gMap : Mapped m.dmem (grP m) (32 * grN m)
  gNw : NoWrap (grP m) (32 * grN m)
  hMap : Mapped m.dmem (colsP m) (16 * colsN m)
  hNw : NoWrap (colsP m) (16 * colsN m)
  oMap : Mapped m.dmem (outV m (sOf m)) (128 * (eOf m - sOf m))
  oNw : NoWrap (outV m (sOf m)) (128 * (eOf m - sOf m))
  oAl : (outP m).toNat % 32 = 0
  tMap : Mapped m.dmem AccReduce.T 16
  tNw : NoWrap AccReduce.T 16
  t0 : word m.dmem AccReduce.T = BitVec.ofNat 64 G0
  t1 : word m.dmem (AccReduce.T + BitVec.ofNat 64 8) = BitVec.ofNat 64 G1
  /-- The fixed regions, pairwise apart: the stack, the slots, the closure, `width`, `rows`, `form`, the groups, the
  column headers, `G_SPILL`. -/
  sep : [(T m, 984), (outV m (sOf m), 128 * (eOf m - sOf m)), (clOf m, 48), (widthP m, 8), (rowsP m, 8),
    (formP m, 48), (grP m, 32 * grN m), (colsP m, 16 * colsN m), (AccReduce.T, 16)].Pairwise
    fun a b => Apart a.1 a.2 b.1 b.2

/-- The postcondition: each item's sixteen words in its slot; nothing else written but the slots and the stack; the
callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  (∀ v, sOf m ≤ v → v < eOf m → ∀ w < 16, word m'.dmem (outV m v + BitVec.ofNat 64 (8 * w)) = expandW m v w) ∧
  SameOutside m.dmem m'.dmem (fun p => InRange (outV m (sOf m)) (128 * (eOf m - sOf m)) p ∨ InRange (T m) 976 p) ∧
  Saved m m'

end

end X86.Pilot.ExpandModel
