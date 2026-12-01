module

public import X86.Pilot.EqTableSerialModel
public import X86.Pilot.FieldMul
public import X86.Pilot.ReduceMap
public import X86.Pilot.NC15Model

/-!
# `deferred::bytecode_sums`: the model and the contract

`bytecode_sums::<StableProver>(table, point)` (`crates/aggregation/src/deferred.rs`), LTO's arguments: the output
`Vec<F128>` at RDI, `table` at RSI:RDX (`u64` words), `point` at RCX:R8 (`F128` coordinates, two words each).

* The all-zero point (every coordinate's two words zero): `table[..1024]`, each word `w` as `F128::new(w, 0)`.
* Otherwise, with `ps = table.len() / 2^14` rows per slot, the live rows `3 ps..16 ps` (`bytecode_rows`): the
  weights `eq_table_serial(point[10..])[3 ps..16 ps]` (`to_scalar`, a copy), `n = 13 ps` of them, and
  `combine_rows(table[3 ps 1024..16 ps 1024], weights)` (`StableProver::combine_rows`): width
  `13 ps 1024 / n = 1024`; `fold_reduce` over `n` rows in `blocks = min(n, 128)` blocks, block `b` the rows
  `n b / blocks..n (b + 1) / blocks`, each block's accumulator (`NC15Model`'s task) `acc[t] ^= w_i ·
  row_i[t]` unreduced (`termB`: limb `h` of the weight times the row word, carry-less, into half `h`); the blocks'
  accumulators XOR'd in block order from zero (`accB`), each slot reduced limb by limb (`gf2_64::reduce`, `sumW`).

The result's element `t` is `res m t` (two words). Its shape is that of `X86Bridge.Batch.slot_eq`: `slotB` is
`NC15Model.slotV` over the model's weights and rows, so `red64_xor` and `kOf_xs` read `res` as `formal/`'s sums.
-/

namespace X86.Pilot.BS

open X86 X86.Sym X86.Alloc X86.AllocModel
open X86.Pilot.EqTableSerial (El eqT)
open X86.Pilot.ReduceMap (red64)
open X86.Pilot.NC15Model (xs)

@[expose] public section

/-! ## The inputs -/

def outOf (m : MachineData) : BitVec 64 := reg m .rdi
def tP (m : MachineData) : BitVec 64 := reg m .rsi
def tN (m : MachineData) : Nat := (reg m .rdx).toNat
def pP (m : MachineData) : BitVec 64 := reg m .rcx
def pN (m : MachineData) : Nat := (reg m .r8).toNat

/-- Table word `i`. -/
def tw (m : MachineData) (i : Nat) : BitVec 64 := word m.dmem (tP m + BitVec.ofNat 64 (8 * i))
/-- Word `j` of point coordinate `i`. -/
def pw (m : MachineData) (i j : Nat) : BitVec 64 := word m.dmem (pP m + BitVec.ofNat 64 (16 * i + 8 * j))

/-- Coordinate `i` is zero: both its words. -/
def ZeroAt (m : MachineData) (i : Nat) : Prop := pw m i 0 = 0 ∧ pw m i 1 = 0

instance (m : MachineData) (i : Nat) : Decidable (ZeroAt m i) := inferInstanceAs (Decidable (_ ∧ _))

/-- The all-zero point, a leaf's. -/
def AllZero (m : MachineData) : Prop := ∀ i < pN m, ZeroAt m i

instance (m : MachineData) : Decidable (AllZero m) := inferInstanceAs (Decidable (∀ i < pN m, _))

/-! ## The nonzero point's model -/

/-- `table.len() / BLOCK >> BUS_BITS`: rows per slot. -/
def ps (m : MachineData) : Nat := tN m / 2 ^ 14
/-- The weights' count, `13 ps` (`BYTECODE_SLOTS` is `3..16`). -/
def nW (m : MachineData) : Nat := 13 * ps m
/-- `fold_reduce`'s blocks, `min(n, TASKS)`. -/
def nB (m : MachineData) : Nat := min (nW m) 128
/-- `point[10..]`'s length. -/
def nv (m : MachineData) : Nat := pN m - 10
/-- `point[10..]`'s coordinate `k`, `eq_table_serial`'s `r_k`. -/
def rhi (m : MachineData) (k : Nat) : El := (pw m (10 + k) 0, pw m (10 + k) 1)

/-- Limb `h` of weight `i`: entry `3 ps + i` of `eq_table_serial(point[10..])`. -/
def wt (m : MachineData) (i h : Nat) : BitVec 64 :=
  if h = 0 then (eqT (rhi m) (nv m) (3 * ps m + i)).1 else (eqT (rhi m) (nv m) (3 * ps m + i)).2
/-- Word `t` of live row `i`. -/
def row (m : MachineData) (i t : Nat) : BitVec 64 := tw m (1024 * (3 * ps m + i) + t)
/-- Word `j` of row `i`'s term in slot `t`: half `j % 2` of limb `j / 2` of the weight times the row word. -/
def termB (m : MachineData) (i t j : Nat) : BitVec 64 :=
  (BitVec.clmul (wt m i (j / 2)) (row m i t)).extractLsb' (64 * (j % 2)) 64
/-- `block(b, n, blocks)`'s start. -/
def loB (m : MachineData) (b : Nat) : Nat := nW m * b / nB m
/-- Block `b`'s accumulator, slot `t`, word `j`. -/
def slotB (m : MachineData) (b t j : Nat) : BitVec 64 :=
  xs (loB m (b + 1) - loB m b) fun k => termB m (loB m b + k) t j
/-- The blocks' accumulators XOR'd, slot `t`, word `j`. -/
def accB (m : MachineData) (t j : Nat) : BitVec 64 := xs (nB m) fun b => slotB m b t j
/-- Slot `t` reduced, limb `h`. -/
def sumW (m : MachineData) (t h : Nat) : BitVec 64 := red64 (accB m t (2 * h)) (accB m t (2 * h + 1))

/-- **The result**: element `t`'s word `h`. -/
def res (m : MachineData) (t h : Nat) : BitVec 64 :=
  if AllZero m then (if h = 0 then tw m t else 0) else sumW m t h

/-! ## The contract -/

/-- What the nonzero point's path needs (the Rust panics otherwise): whole groups of 8 rows per slot (the
`bytecode_rows` assert), at least one, `point[10..]` within `eq_table_serial`'s bound, and its table covering the
live rows. -/
structure NZ (m : MachineData) : Prop where
  s8 : ps m % 8 = 0
  ps0 : 0 < ps m
  p10 : 10 ≤ pN m
  p68 : pN m ≤ 68
  cov : 16 * ps m ≤ 2 ^ nv m

variable [AllocModel]

/-- The callees' stack below the frame: `dispatch`'s frames (`D`) and the task's, more than any other callee's. -/
def Kw (D : Nat) : Nat := D + stack + 1024

/-- The stack: the callees' window, the frame's 224 bytes, the return address. -/
def W (D : Nat) (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 (Kw D + 224)

/-- The output's block, as `out` holds it at the return. -/
def blk (m m' : MachineData) : BitVec 64 := word m'.dmem (outOf m + BitVec.ofNat 64 8)

variable [XHostV]

/-- The precondition: the stack (`Kw D` bytes of callees' window, the frame, the return address) data memory, not
wrapping, apart from the registry, aligned as at a call, DF clear; `out`'s 24 bytes, `table`'s `8 len` (a Rust slice,
`len < 2^60`), `point`'s `16 len` and `lanes::x86::mul`'s table, which `eq_table_serial` reads (`G_SPILL`), data
memory, not wrapping, apart from the stack, the registry and `out`; at least one row of 1024 words; `NZ` for a nonzero
point; `combine_rows`' task below `2^32` (`dispatch` takes it as a 32-bit immediate). -/
structure Pre (D : Nat) (m : MachineData) : Prop where
  sp : Kw D + 224 ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  wMap : Mapped m.dmem (W D m) (Kw D + 232)
  wNw : NoWrap (W D m) (Kw D + 232)
  wG : Apart (W D m) (Kw D + 232) base size
  df : m.df = false
  oMap : Mapped m.dmem (outOf m) 24
  oNw : NoWrap (outOf m) 24
  oW : Apart (outOf m) 24 (W D m) (Kw D + 232)
  oG : Apart (outOf m) 24 base size
  t60 : tN m < 2 ^ 60
  tMap : Mapped m.dmem (tP m) (8 * tN m)
  tNw : NoWrap (tP m) (8 * tN m)
  tW : Apart (tP m) (8 * tN m) (W D m) (Kw D + 232)
  tG : Apart (tP m) (8 * tN m) base size
  tO : Apart (tP m) (8 * tN m) (outOf m) 24
  pMap : Mapped m.dmem (pP m) (16 * pN m)
  pNw : NoWrap (pP m) (16 * pN m)
  pW : Apart (pP m) (16 * pN m) (W D m) (Kw D + 232)
  pG : Apart (pP m) (16 * pN m) base size
  pO : Apart (pP m) (16 * pN m) (outOf m) 24
  gMap : Mapped m.dmem FieldMul.tableAddr 16
  gNw : NoWrap FieldMul.tableAddr 16
  gAl : FieldMul.tableAddr.toNat % 16 = 0
  g0 : word m.dmem FieldMul.tableAddr = BitVec.ofNat 64 X86.Pilot.VecLanes.G0
  g1 : word m.dmem (FieldMul.tableAddr + BitVec.ofNat 64 8) = BitVec.ofNat 64 X86.Pilot.VecLanes.G1
  gW : Apart FieldMul.tableAddr 16 (W D m) (Kw D + 232)
  gG : Apart FieldMul.tableAddr 16 base size
  gO : Apart FieldMul.tableAddr 16 (outOf m) 24
  big : 1024 ≤ tN m
  nz : ¬AllZero m → NZ m
  z15 : (Labels.label X86.Code.F.New_call_28e09140.sym).toBitVec.toNat < 2 ^ 32

/-- What `bytecode_sums` may write: `out`, its result's block, the registry, the stack below the return address,
bytes that were not data memory. -/
def Wr (D : Nat) (m m' : MachineData) (q : BitVec 64) : Prop :=
  InRange (outOf m) 24 q ∨ InRange (blk m m') 16384 q ∨ InRange base size q ∨ InRange (W D m) (Kw D + 224) q ∨
    m.dmem.get? q = none

/-- The postcondition: `out` is `Vec { cap: 1024, ptr, len: 1024 }`, `ptr` a fresh live block of 1024 elements, element
`t`'s words `res m t 0`, `res m t 1`; the registry's entries at the entry's data memory kept; every byte outside
`Wr` as it was; the callee-saved registers kept. -/
def Post (D : Nat) (m m' : MachineData) : Prop :=
  word m'.dmem (outOf m) = BitVec.ofNat 64 1024 ∧ word m'.dmem (outOf m + BitVec.ofNat 64 16) = BitVec.ofNat 64 1024 ∧
    blk m m' ≠ 0 ∧ Fresh m.dmem m'.dmem (blk m m') 16384 ∧ live m'.dmem (blk m m') = some 16384 ∧
    (∀ q, (m.dmem.get? q).isSome → live m'.dmem q = live m.dmem q) ∧
    (∀ t < 1024, ∀ h < 2, word m'.dmem (blk m m' + BitVec.ofNat 64 (16 * t + 8 * h)) = res m t h) ∧
    SameOutside m.dmem m'.dmem (Wr D m m') ∧ Saved m m'

/-- The contract's goal. -/
def Done (D : Nat) (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post D m st.data

end

end X86.Pilot.BS
