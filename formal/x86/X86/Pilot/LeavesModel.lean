module

public import X86.Pilot.LeavesWalks
public import X86.Pilot.MbuFrame
public import X86.Pilot.AccReduce
public import X86.Pilot.Partial
public import X86.Pilot.GPow
public import X86.Pilot.Memcpy

/-!
# The model and contract of `leaf::Formula::leaves`

`leaves(&self, cols, z)` (`crates/stable_prover/lean_vm_core/src/leaf.rs`) is `ONES` when `z ≥ rows`; else, with
`n = rows - z`, row `e < min(n, 8)` is `reduce(Σ_t splat(w_t).mul_base_unreduced(k_t))[e] + constant` and the rows past
`n` are `ONE`. Term `t`'s factors `k_t` are `load(cols[i])` (`Term::Col(i)`), `load(cols[i]) * load(cols[j])`
(`Term::Prod(i, j)`), `G_POWERS` (`Term::Index`, its weight times `g_pow(z)`), `load(c)` the eight words of `c` from
`z` (`load_k`: zero past `n`). Coefficient `c` of row `e` is `red64` of the XOR over the terms of the halves of
`clmul (w_t.c) (k_t e)`.

Layout (LTO's): `self` holds `terms` (ptr at 8, len at 16), `rows` at 40, `constant` at 48; a term is 40 bytes (its
kind at 0: 0 `Col`, 1 `Prod`, 2 `Index`; `i` at 8, `j` at 16, the weight at 24 and 32); a column header is 16 bytes
(ptr, len).
-/

namespace X86.Pilot.LeavesModel

open X86.Sym X86.Pilot.LeavesWalks
open X86.Pilot.ReduceMap (red64)
open X86.Pilot.XmulXAt (mulF64)

@[expose] public section

variable [XHostV]

def outP (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
def selfP (m : MachineData) : BitVec 64 := m.regs.get64 .rsi
def colsP (m : MachineData) : BitVec 64 := m.regs.get64 .rdx
def colsN (m : MachineData) : Nat := (m.regs.get64 .rcx).toNat
def zW (m : MachineData) : BitVec 64 := m.regs.get64 .r8
def zN (m : MachineData) : Nat := (zW m).toNat
/-- `self`'s word at `o`. -/
def sw (m : MachineData) (o : Nat) : BitVec 64 := word m.dmem (selfP m + BitVec.ofNat 64 o)
def termsP (m : MachineData) : BitVec 64 := sw m 8
def termsN (m : MachineData) : Nat := (sw m 16).toNat
def rowsN (m : MachineData) : Nat := (sw m 40).toNat
/-- `n = rows - z` and the words `load_k` reads, `min(n, 8)`. -/
def nN (m : MachineData) : Nat := rowsN m - zN m
def wn (m : MachineData) : Nat := min (nN m) 8

/-- Term `t` and its word at `o`. -/
def tA (m : MachineData) (t : Nat) : BitVec 64 := termsP m + BitVec.ofNat 64 (40 * t)
def tw (m : MachineData) (t o : Nat) : BitVec 64 := word m.dmem (tA m t + BitVec.ofNat 64 o)
def tag (m : MachineData) (t : Nat) : Nat := (tw m t 0).toNat
def tI (m : MachineData) (t : Nat) : Nat := (tw m t 8).toNat
def tJ (m : MachineData) (t : Nat) : Nat := (tw m t 16).toNat

/-- Column `c`'s header, its data and length; its words from `z`. -/
def hA (m : MachineData) (c : Nat) : BitVec 64 := colsP m + BitVec.ofNat 64 (16 * c)
def colData (m : MachineData) (c : Nat) : BitVec 64 := word m.dmem (hA m c)
def colLen (m : MachineData) (c : Nat) : Nat := (word m.dmem (hA m c + BitVec.ofNat 64 8)).toNat
def dataA (m : MachineData) (c : Nat) : BitVec 64 := colData m c + zW m * 8#64

/-- `load_k(cols[c], z, n)`'s word `e`. -/
def ld (m : MachineData) (c e : Nat) : BitVec 64 :=
  if e < nN m then word m.dmem (dataA m c + BitVec.ofNat 64 (8 * e)) else 0

/-- `g_pow(z)`, from `isa::program::g_pow`'s tables (`z as u32`). -/
def gz (m : MachineData) : BitVec 64 :=
  let e := zN m % 2 ^ 32
  if e / 65536 = 0 then GPow.gLo m e else mulF64 (GPow.gLo m (e % 65536)) (GPow.gHi m (e / 65536))

/-- Term `t`'s factor `e`. -/
def kT (m : MachineData) (t e : Nat) : BitVec 64 :=
  if tag m t = 0 then ld m (tI m t) e
  else if tag m t = 1 then mulF64 (ld m (tI m t) e) (ld m (tJ m t) e)
  else BitVec.ofNat 64 (2 ^ e)

/-- Term `t`'s weight's coefficient `c` (times `g_pow(z)` for `Term::Index`). -/
def wT (m : MachineData) (t c : Nat) : BitVec 64 :=
  if tag m t = 0 ∨ tag m t = 1 then tw m t (24 + 8 * c) else mulF64 (tw m t (24 + 8 * c)) (gz m)

/-- Half `h` of coefficient `c` of row `e`: the XOR over the terms of `clmul (w_t.c) (k_t e)`'s half. -/
def dotW (m : MachineData) (e c h : Nat) : BitVec 64 :=
  (List.range (termsN m)).foldl (fun a t => a ^^^ (BitVec.clmul (wT m t c) (kT m t e)).extractLsb' (64 * h) 64) 0

/-- `ONE`'s coefficient `c`. -/
def oneW (c : Nat) : BitVec 64 := if c = 0 then 1#64 else 0#64

/-- **Coefficient `c` of leaf `e`**, the Rust's value. -/
def leafW (m : MachineData) (e c : Nat) : BitVec 64 :=
  if rowsN m ≤ zN m then oneW c
  else if e < nN m then red64 (dotW m e c 0) (dotW m e c 1) ^^^ sw m (48 + 8 * c) else oneW c

/-- An accumulator word `w < 32`'s row, coefficient and half (`MulBaseUnreduced.outWord`'s layout). -/
def wEl (w : Nat) : Nat := 2 * (w / 8) + w / 2 % 2
def wCf (w : Nat) : Nat := w / 4 % 2
def wHf (w : Nat) : Nat := w % 2

/-- Term `t`'s product word `w`: `mul_base_unreduced`'s output for the term. -/
def termOut (m : MachineData) (t w : Nat) : BitVec 64 :=
  (BitVec.clmul (wT m t (wCf w)) (kT m t (wEl w))).extractLsb' (64 * wHf w) 64

/-- The accumulator word `w` after `t` terms. -/
def accW (m : MachineData) (t w : Nat) : BitVec 64 := (List.range t).foldl (fun a t' => a ^^^ termOut m t' w) 0

/-! ## Read-only tables -/

def onesT : BitVec 64 := (Labels.label onesL).toBitVec
def gT : BitVec 64 := (Labels.label gL).toBitVec
def p3T : BitVec 64 := (Labels.label p3L).toBitVec
def p4T : BitVec 64 := (Labels.label p4L).toBitVec
/-- `ONES`: eight `(1, 0)`. -/
def onesBytes : List UInt8 := (List.range 128).map fun i => if i % 16 = 0 then 1 else 0
/-- `G_SPILL`'s sixteen bytes. -/
def gBytes : List UInt8 := (List.range 16).map fun i => (byteOf (BitVec.ofNat 64 (if i < 8 then G0 else G1)) (i % 8))
def p3Bytes : List UInt8 := [16, 32, 64, 128]
def p4Bytes : List UInt8 := [1, 2, 4, 8]

/-- The stack: the return address and the 1104 bytes below it. -/
def T (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 1104

/-- Column `c`, used by term `t`: its header and the words `load_k` reads data memory, in range, apart from the stack,
the term and `G_SPILL`. -/
structure ColOk (m : MachineData) (t c : Nat) : Prop where
  lt : c < colsN m
  len : zN m + wn m ≤ colLen m c
  hMap : Mapped m.dmem (hA m c) 16
  hNw : NoWrap (hA m c) 16
  dMap : Mapped m.dmem (dataA m c) (8 * wn m)
  dNw : NoWrap (dataA m c) (8 * wn m)
  hT : Apart (hA m c) 16 (T m) 1112
  dT : Apart (dataA m c) (8 * wn m) (T m) 1112
  hd : Apart (hA m c) 16 (dataA m c) (8 * wn m)
  ht : Apart (hA m c) 16 (tA m t) 40
  dt : Apart (dataA m c) (8 * wn m) (tA m t) 40
  hg : Apart (hA m c) 16 gT 16
  dg : Apart (dataA m c) (8 * wn m) gT 16

/-- Term `t`: its kind one of the three, its 40 bytes data memory apart from the stack, its columns usable. -/
structure TermOk (m : MachineData) (t : Nat) : Prop where
  kind : tag m t < 3
  tMap : Mapped m.dmem (tA m t) 40
  tNw : NoWrap (tA m t) 40
  tT : Apart (tA m t) 40 (T m) 1112
  colI : tag m t ≠ 2 → ColOk m t (tI m t)
  colJ : tag m t = 1 → ColOk m t (tJ m t)
  hjdi : tag m t = 1 → Apart (hA m (tJ m t)) 16 (dataA m (tI m t)) (8 * wn m)

/-- The precondition: the stack (1104 bytes below the return address, which the callees' frames use) data memory,
aligned as at a call, DF clear; `self`, the result, the read-only tables (`ONES`, `G_SPILL` twice, `G_POWERS`' halves,
`g_pow`'s) data memory with their bytes, not wrapping, pairwise apart; when `z < rows`, every term usable. -/
structure Pre (m : MachineData) : Prop where
  kLo : 1104 ≤ (rspOf m).toNat
  kMap : Mapped m.dmem (T m) 1112
  kNw : NoWrap (T m) 1112
  al : (rspOf m).toNat % 16 = 8
  df : m.df = false
  sMap : Mapped m.dmem (selfP m) 64
  sNw : NoWrap (selfP m) 64
  oMap : Mapped m.dmem (outP m) 128
  oNw : NoWrap (outP m) 128
  onAt : BytesAt m.dmem onesT onesBytes
  onNw : NoWrap onesT 128
  gAt : BytesAt m.dmem gT gBytes
  gNw : NoWrap gT 16
  p3At : BytesAt m.dmem p3T p3Bytes
  p3Nw : NoWrap p3T 4
  p4At : BytesAt m.dmem p4T p4Bytes
  p4Nw : NoWrap p4T 4
  rMap : Mapped m.dmem AccReduce.T 16
  rNw : NoWrap AccReduce.T 16
  r0 : word m.dmem AccReduce.T = BitVec.ofNat 64 G0
  r1 : word m.dmem (AccReduce.T + BitVec.ofNat 64 8) = BitVec.ofNat 64 G1
  lMap : Mapped m.dmem GPow.loT 524288
  lNw : NoWrap GPow.loT 524288
  hMap : Mapped m.dmem GPow.hiT 524288
  hNw : NoWrap GPow.hiT 524288
  mAt : BytesAt m.dmem GPow.mT GPow.mBytes
  mNw : NoWrap GPow.mT 8
  /-- The fixed regions, pairwise apart: the stack, `self`, the result, `ONES`, `G_SPILL`, `G_POWERS`' halves,
  `reduce`'s `G_SPILL`, `g_pow`'s tables and matrix. -/
  sep : [(T m, 1112), (selfP m, 64), (outP m, 128), (onesT, 128), (gT, 16), (p3T, 4), (p4T, 4), (AccReduce.T, 16),
    (GPow.loT, 524288), (GPow.hiT, 524288), (GPow.mT, 8)].Pairwise fun a b => Apart a.1 a.2 b.1 b.2
  terms : zN m < rowsN m → ∀ t < termsN m, TermOk m t

/-- The postcondition: the eight leaves at the result; nothing else written but the result and the stack; the
callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  (∀ e < 8, ∀ c < 2, word m'.dmem (outP m + BitVec.ofNat 64 (16 * e + 8 * c)) = leafW m e c) ∧
  SameOutside m.dmem m'.dmem (fun p => InRange (outP m) 128 p ∨ InRange (T m) 1104 p) ∧ Saved m m'

end

end X86.Pilot.LeavesModel
