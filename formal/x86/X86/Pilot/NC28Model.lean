module

public import X86.Pilot.NC28Walks
public import X86.Pilot.MulUnreduced
public import X86.Pilot.XmulXAtF128
public import X86.Pilot.ReduceMap
public import X86.Pilot.EndRun

/-!
# `Dense::table`'s pool task (`New_call_28`): the model, the contract and the invariants

The Rust (`fold_reduce` in `crates/stable_prover/parallel/src/lib.rs`, its fold `map_reduce`'s, its map
`Dense::table`'s closure in `crates/stable_prover/pcs/src/whir.rs`): for each block `b` of the task's range,
`out[b] = fold(block(b, n, blocks), [0; 4], |acc, t| acc + map(t))`, `map(t)` for `m = t / n_chunks`,
`k = t % n_chunks`: `lf = f.lane(2 m)`, `lg = f.lane(2 m + 1)`, `w0`, `w1` the weights' rows, and for each chunk of
eight `c` in `k * 4096 .. min((k + 1) * 4096, low)` the products `w0 g`, `(w0 + w1) f`, `w0 x_at(lf, c + j)`,
`w1 x_at(lf, c + j)` added unreduced into four accumulators; `map(t)` is `Acc8::sum` of each.

`termW t q i e cc h` is chunk `q`'s product into accumulator `i`'s word `(e, cc, h)`, `accW t n` the XOR of the first
`n` chunks', `valW t i cc` the item's value, `partW b j` the block's partial after `j` items, `outV b` the block's
output.
-/

namespace X86.Pilot.NC28Model

open X86.Sym X86.Code.F.New_call_256db43a X86.Pilot.NC28Walks
open X86.Pilot.MulUnreduced (kar)
open X86.Pilot.ReduceMap (red64)
open X86.Pilot.XmulXAtF128 (xAt2)
open X86.Pilot.EndRun (and_m32 mapped_sub)

@[expose] public section

/-- The XOR of `f i` for `i < n`. -/
def xs : Nat → (Nat → BitVec 64) → BitVec 64
  | 0, _ => 0
  | n + 1, f => xs n f ^^^ f n

/-! ## The arguments -/

def clo (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
def sOf (m : MachineData) : Nat := (m.regs.get64 .rsi).toNat
def eOf (m : MachineData) : Nat := (m.regs.get64 .rdx).toNat
/-- Closure word `o`: `&n` (8), `&blocks` (16), the fold's closure (24), `out` (32). -/
def cw (m : MachineData) (o : Nat) : BitVec 64 := word m.dmem (clo m + BitVec.ofNat 64 o)
def nP (m : MachineData) : BitVec 64 := cw m 8
def bP (m : MachineData) : BitVec 64 := cw m 16
def fcP (m : MachineData) : BitVec 64 := cw m 24
def outB (m : MachineData) : BitVec 64 := cw m 32
def nT (m : MachineData) : Nat := (word m.dmem (nP m)).toNat
def nB (m : MachineData) : Nat := (word m.dmem (bP m)).toNat
/-- The map's closure (the fold's word 8) and its words: `&n_chunks` (0), `&f` (8), `&w` (16), `&low_stride` (24),
`&low` (32). -/
def mP (m : MachineData) : BitVec 64 := word m.dmem (fcP m + BitVec.ofNat 64 8)
def mw (m : MachineData) (o : Nat) : BitVec 64 := word m.dmem (mP m + BitVec.ofNat 64 o)
def ncP (m : MachineData) : BitVec 64 := mw m 0
def lnP (m : MachineData) : BitVec 64 := mw m 8
def wvP (m : MachineData) : BitVec 64 := mw m 16
def lsP (m : MachineData) : BitVec 64 := mw m 24
def lowP (m : MachineData) : BitVec 64 := mw m 32
def nc (m : MachineData) : Nat := (word m.dmem (ncP m)).toNat
/-- `f`: its coefficients' pointer and length (the `Vec` at 0), its stride (32). -/
def coefP (m : MachineData) : BitVec 64 := word m.dmem (lnP m + BitVec.ofNat 64 8)
def coefN (m : MachineData) : Nat := (word m.dmem (lnP m + BitVec.ofNat 64 16)).toNat
def strd (m : MachineData) : Nat := (word m.dmem (lnP m + BitVec.ofNat 64 32)).toNat
def wP (m : MachineData) : BitVec 64 := word m.dmem (wvP m + BitVec.ofNat 64 8)
def wN (m : MachineData) : Nat := (word m.dmem (wvP m + BitVec.ofNat 64 16)).toNat
def ls (m : MachineData) : Nat := (word m.dmem (lsP m)).toNat
def low (m : MachineData) : Nat := (word m.dmem (lowP m)).toNat

/-! ## Blocks, items, chunks -/

/-- `block(b, n, blocks)`. -/
def loB (m : MachineData) (b : Nat) : Nat := b * nT m / nB m
def hiB (m : MachineData) (b : Nat) : Nat := (b + 1) * nT m / nB m
def mm (m : MachineData) (t : Nat) : Nat := t / nc m
def kk (m : MachineData) (t : Nat) : Nat := t % nc m
/-- The lanes `2 m`, `2 m + 1` and the weights' rows. -/
def lfA (m : MachineData) (t : Nat) : BitVec 64 := coefP m + BitVec.ofNat 64 (16 * (2 * mm m t * strd m))
def lgA (m : MachineData) (t : Nat) : BitVec 64 := coefP m + BitVec.ofNat 64 (16 * ((2 * mm m t + 1) * strd m))
def w0A (m : MachineData) (t : Nat) : BitVec 64 := wP m + BitVec.ofNat 64 (16 * (2 * mm m t * ls m))
def w1A (m : MachineData) (t : Nat) : BitVec 64 := wP m + BitVec.ofNat 64 (16 * ((2 * mm m t + 1) * ls m))
/-- The item's chunks: from `4096 k` to `min(4096 (k + 1), low)`, eight at a time. -/
def hiC (m : MachineData) (t : Nat) : Nat := min (4096 * (kk m t + 1)) (low m)
def cnt (m : MachineData) (t : Nat) : Nat := (hiC m t - 4096 * kk m t + 7) / 8
def cAt (m : MachineData) (t q : Nat) : Nat := 4096 * kk m t + 8 * q

/-- Word `h` of element `i` of an `F128` slice at `P`. -/
def elW (d : DataMem) (P : BitVec 64) (i h : Nat) : BitVec 64 := word d (P + BitVec.ofNat 64 (16 * i + 8 * h))

section
variable [XHostV]

/-- Chunk `q`'s element `e`, word `h`: `f`, `g`, `w0`, `w1`, `x_at(lf, c + e)`, `w0 + w1`. -/
def fW (m : MachineData) (t q e h : Nat) : BitVec 64 := elW m.dmem (lfA m t) (cAt m t q + e) h
def gW (m : MachineData) (t q e h : Nat) : BitVec 64 := elW m.dmem (lgA m t) (cAt m t q + e) h
def w0W (m : MachineData) (t q e h : Nat) : BitVec 64 := elW m.dmem (w0A m t) (cAt m t q + e) h
def w1W (m : MachineData) (t q e h : Nat) : BitVec 64 := elW m.dmem (w1A m t) (cAt m t q + e) h
def xW (m : MachineData) (t q e h : Nat) : BitVec 64 :=
  let v := xAt2 m.dmem (lfA m t) (strd m) XmulXAt.T (BitVec.ofNat 64 (cAt m t q + e))
  if h = 0 then v.1 else v.2
def w01W (m : MachineData) (t q e h : Nat) : BitVec 64 := w0W m t q e h ^^^ w1W m t q e h

/-- Accumulator `i`'s operands: `(w0, g)`, `(w0 + w1, f)`, `(w0, x f)`, `(w1, x f)`. -/
def opAW (m : MachineData) (t q i e h : Nat) : BitVec 64 :=
  match i with | 0 => w0W m t q e h | 1 => w01W m t q e h | 2 => w0W m t q e h | _ => w1W m t q e h
def opBW (m : MachineData) (t q i e h : Nat) : BitVec 64 :=
  match i with | 0 => gW m t q e h | 1 => fW m t q e h | _ => xW m t q e h

/-- Chunk `q`'s product into accumulator `i`'s word `(e, cc, h)`. -/
def termW (m : MachineData) (t q i e cc h : Nat) : BitVec 64 :=
  (kar cc (opAW m t q i e 0) (opAW m t q i e 1) (opBW m t q i e 0) (opBW m t q i e 1)).extractLsb' (64 * h) 64
def accW (m : MachineData) (t n i e cc h : Nat) : BitVec 64 := xs n fun q => termW m t q i e cc h
/-- `Acc8::sum`'s coefficient `cc` of value `i` of item `t`. -/
def valW (m : MachineData) (t i cc : Nat) : BitVec 64 :=
  red64 (xs 8 fun e => accW m t (cnt m t) i e cc 0) (xs 8 fun e => accW m t (cnt m t) i e cc 1)
/-- Block `b`'s partial after `j` items, and its output. -/
def partW (m : MachineData) (b j i cc : Nat) : BitVec 64 := xs j fun u => valW m (loB m b + u) i cc
def outV (m : MachineData) (b i cc : Nat) : BitVec 64 := partW m b (hiB m b - loB m b) i cc

end

/-- Word `(e, cc, h)`'s offset in an accumulator (`MulUnreduced.Post`). -/
def accOff (e cc h : Nat) : Nat := 64 * (e / 2) + 32 * cc + 16 * (e % 2) + 8 * h

/-! ## The stack -/

def SA (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 48
/-- The frame: 3712 bytes below the aligned area (the callees' frames included). -/
def G (m : MachineData) : BitVec 64 := (SA m &&& BitVec.ofNat 64 18446744073709551584) - BitVec.ofNat 64 3712
/-- The stack below the return address. -/
def T0 (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 3792
/-- `out[b]` and the range's slots. -/
def slotA (m : MachineData) (b : Nat) : BitVec 64 := outB m + BitVec.ofNat 64 (64 * b)
def outS (m : MachineData) : BitVec 64 := slotA m (sOf m)
def oN (m : MachineData) : Nat := 64 * (eOf m - sOf m)

/-- The caller's words: the pushes and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(0, m.regs.get64 .rbx), (8, m.regs.get64 .r12), (16, m.regs.get64 .r13), (24, m.regs.get64 .r14),
    (32, m.regs.get64 .r15), (40, m.regs.get64 .rbp), (48, word m.dmem (rspOf m))]

section
variable [XHostV]

/-- The precondition. The data the task reads, each data memory, not wrapping, apart from the stack and the slots,
and apart from what one walk reads with it; the slots apart from the stack; DF clear. The Rust's bounds: `blocks`
nonzero and the range within it, the products `e * n` and `4096 n_chunks` not wrapping, `n_chunks` nonzero when
there are items, each item's two lanes within `f` and two weight rows within `w`, and every chunk of eight below
`low` within a lane and a row (else the Rust panics). -/
structure Pre (m : MachineData) : Prop where
  bPos : nB m ≠ 0
  eB : eOf m ≤ nB m
  eN : eOf m * nT m < 2 ^ 64
  ncPos : nT m ≠ 0 → nc m ≠ 0
  ncN : 4096 * nc m < 2 ^ 64
  rowF : ∀ t < nT m, (2 * (t / nc m) + 2) * strd m ≤ coefN m
  rowW : ∀ t < nT m, (2 * (t / nc m) + 2) * ls m ≤ wN m
  chF : 8 * ((low m + 7) / 8) ≤ strd m
  chW : 8 * ((low m + 7) / 8) ≤ ls m
  kLo : 3792 ≤ (rspOf m).toNat
  kMap : Mapped m.dmem (T0 m) 3800
  kNw : NoWrap (T0 m) 3800
  df : m.df = false
  -- What is read.
  cMap : Mapped m.dmem (clo m) 40
  cNw : NoWrap (clo m) 40
  nMap : Mapped m.dmem (nP m) 8
  nNw : NoWrap (nP m) 8
  bMap : Mapped m.dmem (bP m) 8
  bNw : NoWrap (bP m) 8
  fMap : Mapped m.dmem (fcP m) 16
  fNw : NoWrap (fcP m) 16
  mMap : Mapped m.dmem (mP m) 40
  mNw : NoWrap (mP m) 40
  ncMap : Mapped m.dmem (ncP m) 8
  ncNw : NoWrap (ncP m) 8
  lMap : Mapped m.dmem (lnP m) 40
  lNw : NoWrap (lnP m) 40
  vMap : Mapped m.dmem (wvP m) 24
  vNw : NoWrap (wvP m) 24
  sMap : Mapped m.dmem (lsP m) 8
  sNw : NoWrap (lsP m) 8
  lwMap : Mapped m.dmem (lowP m) 8
  lwNw : NoWrap (lowP m) 8
  fcMap : Mapped m.dmem (coefP m) (16 * coefN m)
  fcNw : NoWrap (coefP m) (16 * coefN m)
  wMap : Mapped m.dmem (wP m) (16 * wN m)
  wNw : NoWrap (wP m) (16 * wN m)
  tMap : Mapped m.dmem XmulXAt.T 1536
  tNw : NoWrap XmulXAt.T 1536
  -- The slots.
  oMap : Mapped m.dmem (outS m) (oN m)
  oNw : NoWrap (outS m) (oN m)
  oK : Apart (outS m) (oN m) (T0 m) 3800
  -- What is read, apart from the stack.
  cK : Apart (clo m) 40 (T0 m) 3800
  nK : Apart (nP m) 8 (T0 m) 3800
  bK : Apart (bP m) 8 (T0 m) 3800
  fK : Apart (fcP m) 16 (T0 m) 3800
  mK : Apart (mP m) 40 (T0 m) 3800
  ncK : Apart (ncP m) 8 (T0 m) 3800
  lK : Apart (lnP m) 40 (T0 m) 3800
  vK : Apart (wvP m) 24 (T0 m) 3800
  sK : Apart (lsP m) 8 (T0 m) 3800
  lwK : Apart (lowP m) 8 (T0 m) 3800
  fcK : Apart (coefP m) (16 * coefN m) (T0 m) 3800
  wK : Apart (wP m) (16 * wN m) (T0 m) 3800
  tK : Apart XmulXAt.T 1536 (T0 m) 3800
  -- What is read, apart from the slots.
  cO : Apart (clo m) 40 (outS m) (oN m)
  nO : Apart (nP m) 8 (outS m) (oN m)
  bO : Apart (bP m) 8 (outS m) (oN m)
  fO : Apart (fcP m) 16 (outS m) (oN m)
  mO : Apart (mP m) 40 (outS m) (oN m)
  ncO : Apart (ncP m) 8 (outS m) (oN m)
  lO : Apart (lnP m) 40 (outS m) (oN m)
  vO : Apart (wvP m) 24 (outS m) (oN m)
  sO : Apart (lsP m) 8 (outS m) (oN m)
  lwO : Apart (lowP m) 8 (outS m) (oN m)
  fcO : Apart (coefP m) (16 * coefN m) (outS m) (oN m)
  wO : Apart (wP m) (16 * wN m) (outS m) (oN m)
  tO : Apart XmulXAt.T 1536 (outS m) (oN m)
  -- What one walk reads together.
  nb : Apart (nP m) 8 (bP m) 8
  fm : Apart (fcP m) 16 (mP m) 40
  ml : Apart (mP m) 40 (lnP m) 40
  mv : Apart (mP m) 40 (wvP m) 24
  ms : Apart (mP m) 40 (lsP m) 8
  vs : Apart (wvP m) 24 (lsP m) 8
  mlw : Apart (mP m) 40 (lowP m) 8
  fw : Apart (coefP m) (16 * coefN m) (wP m) (16 * wN m)
  ft : Apart (coefP m) (16 * coefN m) XmulXAt.T 1536

/-- Written by blocks `s .. b` and the stack. -/
def Wr (m : MachineData) (b : Nat) (p : BitVec 64) : Prop :=
  InRange (outS m) (64 * (b - sOf m)) p ∨ InRange (T0 m) 3792 p

/-- The postcondition: `out[b]` for each block of the range; nothing written but the slots and the stack below the
return address; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  (∀ b, sOf m ≤ b → b < eOf m → ∀ i < 4, ∀ cc < 2,
    word m'.dmem (slotA m b + BitVec.ofNat 64 (16 * i + 8 * cc)) = outV m b i cc) ∧
    SameOutside m.dmem m'.dmem (Wr m (eOf m)) ∧ Saved m m'

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-! ## The invariants -/

/-- A frame word. -/
def fw (m : MachineData) (d : DataMem) (o : Nat) : BitVec 64 := word d (G m + BitVec.ofNat 64 o)

/-- What every point after the prologue keeps: RBP, the caller's words, the prologue's frame words. -/
structure Fx (m : MachineData) (st : MachineState) : Prop where
  rbp : st.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40
  cf : CallFrame m (SA m) (ws m) st.data
  c168 : fw m st.data.dmem 168 = fcP m
  c176 : fw m st.data.dmem 176 = outB m
  c184 : fw m st.data.dmem 184 = bP m
  c192 : fw m st.data.dmem 192 = nP m
  c200 : fw m st.data.dmem 200 = m.regs.get64 .rdx

/-- Blocks `s .. b` done, nothing else written but the stack. -/
structure Dn (m : MachineData) (b : Nat) (d : DataMem) : Prop where
  done : ∀ b', sOf m ≤ b' → b' < b → ∀ i < 4, ∀ cc < 2,
    word d (slotA m b' + BitVec.ofNat 64 (16 * i + 8 * cc)) = outV m b' i cc
  frame : SameOutside m.dmem d (Wr m b)

/-- Block `b` under way: its frame word, the slots before it. -/
structure Bk (m : MachineData) (b : Nat) (st : MachineState) : Prop where
  ge : sOf m ≤ b
  lt : b < eOf m
  fx : Fx m st
  w208 : fw m st.data.dmem 208 = BitVec.ofNat 64 b
  dn : Dn m b st.data.dmem

/-- The partial after `j` items. -/
def Pw (m : MachineData) (b j : Nat) (d : DataMem) : Prop :=
  ∀ i < 4, ∀ cc < 2, fw m d (320 + 16 * i + 8 * cc) = partW m b j i cc

/-- Item `t` of block `b` under way: the block's end, the closures' words, the partial before it. -/
structure It (m : MachineData) (b t : Nat) (st : MachineState) : Prop where
  bk : Bk m b st
  ge : loB m b ≤ t
  lt : t < hiB m b
  w224 : fw m st.data.dmem 224 = BitVec.ofNat 64 (hiB m b)
  w216 : fw m st.data.dmem 216 = ncP m
  w160 : fw m st.data.dmem 160 = mP m
  pw : Pw m b (t - loB m b) st.data.dmem

/-- Past the division: `t` in the frame. -/
structure Iv (m : MachineData) (b t : Nat) (st : MachineState) : Prop where
  it : It m b t st
  w232 : fw m st.data.dmem 232 = BitVec.ofNat 64 t

/-- Past the rows: the lanes' pointers and length, `low_stride`. -/
structure Rw (m : MachineData) (b t : Nat) (st : MachineState) : Prop where
  iv : Iv m b t st
  w272 : fw m st.data.dmem 272 = lfA m t
  w264 : fw m st.data.dmem 264 = lgA m t
  w280 : fw m st.data.dmem 280 = BitVec.ofNat 64 (strd m)
  w256 : fw m st.data.dmem 256 = BitVec.ofNat 64 (ls m)

/-- The accumulators after `n` chunks (accumulators below `j` after `n + 1`). -/
def Ac (m : MachineData) (t n j : Nat) (d : DataMem) : Prop :=
  ∀ i < 4, ∀ e < 8, ∀ cc < 2, ∀ h < 2,
    fw m d (2656 + 256 * i + accOff e cc h) = accW m t (if i < j then n + 1 else n) i e cc h

/-- Past `memset`: the weights' rows. -/
structure Ww (m : MachineData) (b t : Nat) (st : MachineState) : Prop where
  rw : Rw m b t st
  w248 : fw m st.data.dmem 248 = w0A m t
  w240 : fw m st.data.dmem 240 = w1A m t

/-- Chunk `q`'s frame: its counters, `f`, `g`, `w0`, `w1` and the weights' pieces. -/
structure Ch (m : MachineData) (t q : Nat) (d : DataMem) : Prop where
  w144 : fw m d 144 = BitVec.ofNat 64 (cAt m t q + 8)
  w152 : fw m d 152 = BitVec.ofNat 64 (cnt m t - q - 1)
  f : ∀ e < 8, ∀ h < 2, fw m d (992 + 16 * e + 8 * h) = fW m t q e h
  g : ∀ e < 8, ∀ h < 2, fw m d (1120 + 16 * e + 8 * h) = gW m t q e h
  w0 : ∀ e < 8, ∀ h < 2, fw m d (1248 + 16 * e + 8 * h) = w0W m t q e h
  w1 : ∀ e < 8, ∀ h < 2, fw m d (1376 + 16 * e + 8 * h) = w1W m t q e h

/-- The weights' pieces, before the products. -/
structure Pc (m : MachineData) (t q : Nat) (d : DataMem) : Prop where
  p0 : ∀ e < 8, ∀ h < 2, fw m d (c0.getD (e / 2) 0 + 16 * (e % 2) + 8 * h) = w0W m t q e h
  p1 : ∀ e < 8, ∀ h < 2, fw m d (c1.getD (e / 2) 0 + 16 * (e % 2) + 8 * h) = w1W m t q e h

/-- The products' operands: `x f` at 1504, `w0 + w1` at 512, the pointers at 432. -/
structure Op (m : MachineData) (t q : Nat) (d : DataMem) : Prop where
  x : ∀ e < 8, ∀ h < 2, fw m d (1504 + 16 * e + 8 * h) = xW m t q e h
  w01 : ∀ e < 8, ∀ h < 2, fw m d (512 + 16 * e + 8 * h) = w01W m t q e h
  pa : ∀ i < 4, fw m d (432 + 16 * i) = G m + BitVec.ofNat 64 (opA.getD i 0)
  pb : ∀ i < 4, fw m d (440 + 16 * i) = G m + BitVec.ofNat 64 (opB.getD i 0)

/-- The outer head (directive 22): block `b` next. -/
structure H22 (k : Nat) (m : MachineData) (b : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 22)
  ge : sOf m ≤ b
  lt : b < eOf m
  rsp : rspOf st.data = G m + BitVec.ofNat 64 128
  rcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 b
  fx : Fx m st
  dn : Dn m b st.data.dmem

/-- Back from `block` (34). -/
structure A34 (k : Nat) (m : MachineData) (b : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 34)
  rsp : rspOf st.data = G m + BitVec.ofNat 64 128
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 (loB m b)
  rdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 (hiB m b)
  bk : Bk m b st
  pw : Pw m b 0 st.data.dmem

/-- An item's head (43). -/
structure I43 (k : Nat) (m : MachineData) (b t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 43)
  rsp : rspOf st.data = G m + BitVec.ofNat 64 128
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 t
  it : It m b t st

/-- Past the division (52). -/
structure D52 (k : Nat) (m : MachineData) (b t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 52)
  rsp : rspOf st.data = G m + BitVec.ofNat 64 128
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 (mm m t)
  rdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 (kk m t)
  iv : Iv m b t st

/-- Back from the first row (66). -/
structure R66 (k : Nat) (m : MachineData) (b t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 66)
  rsp : rspOf st.data = G m + BitVec.ofNat 64 128
  rax : st.data.regs.get64 .rax = lfA m t
  rdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 (strd m)
  r12 : st.data.regs.get64 .r12 = mP m
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (mm m t)
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (kk m t)
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (2 * mm m t)
  w152 : fw m st.data.dmem 152 = coefP m
  w144 : fw m st.data.dmem 144 = BitVec.ofNat 64 (coefN m)
  w288 : fw m st.data.dmem 288 = BitVec.ofNat 64 (strd m)
  iv : Iv m b t st

/-- Back from the second row (74). -/
structure R74 (k : Nat) (m : MachineData) (b t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 74)
  rsp : rspOf st.data = G m + BitVec.ofNat 64 128
  rax : st.data.regs.get64 .rax = lgA m t
  rdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 (strd m)
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (strd m)
  r12 : st.data.regs.get64 .r12 = mP m
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (2 * mm m t + 1)
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (kk m t)
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (2 * mm m t)
  w272 : fw m st.data.dmem 272 = lfA m t
  iv : Iv m b t st

/-- Back from `memset` (99): the accumulators zero. -/
structure M99 (k : Nat) (m : MachineData) (b t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 99)
  rsp : rspOf st.data = G m + BitVec.ofNat 64 128
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (strd m)
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (2 * mm m t * ls m)
  r13 : st.data.regs.get64 .r13 = wP m
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (kk m t)
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 ((2 * mm m t + 1) * ls m)
  rw : Rw m b t st
  ac : Ac m t 0 0 st.data.dmem

/-- Chunk `q`'s head (119). -/
structure C119 (k : Nat) (m : MachineData) (b t q : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 119)
  lt : q < cnt m t
  rsp : rspOf st.data = G m + BitVec.ofNat 64 128
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (strd m)
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (cAt m t q)
  rsi : st.data.regs.get64 .rsi = BitVec.ofNat 64 (cnt m t - q)
  ww : Ww m b t st
  ac : Ac m t q 0 st.data.dmem

/-- Back from `x_at` of turn `j` (194). -/
structure X194 (k : Nat) (m : MachineData) (b t q j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 194)
  lt : q < cnt m t
  j8 : j < 8
  rsp : rspOf st.data = G m + BitVec.ofNat 64 128
  rax : st.data.regs.get64 .rax = xW m t q j 0
  rdx : st.data.regs.get64 .rdx = xW m t q j 1
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (strd m)
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (16 * j)
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 j
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (cAt m t q)
  r15 : st.data.regs.get64 .r15 = lfA m t
  ww : Ww m b t st
  ac : Ac m t q 0 st.data.dmem
  ch : Ch m t q st.data.dmem
  pz : Pc m t q st.data.dmem
  xr : ∀ j' < j, ∀ h < 2, fw m st.data.dmem (1632 + 16 * j' + 8 * h) = xW m t q j' h

/-- Back from product `j` (247). -/
structure U247 (k : Nat) (m : MachineData) (b t q j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 247)
  lt : q < cnt m t
  j4 : j < 4
  rsp : rspOf st.data = G m + BitVec.ofNat 64 128
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (strd m)
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (256 * (j + 1))
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (256 * j)
  r14 : st.data.regs.get64 .r14 = G m + BitVec.ofNat 64 (440 + 16 * j)
  r15 : st.data.regs.get64 .r15 = G m + BitVec.ofNat 64 1632
  ww : Ww m b t st
  ac : Ac m t q j st.data.dmem
  ch : Ch m t q st.data.dmem
  op : Op m t q st.data.dmem
  prod : ∀ e < 8, ∀ cc < 2, ∀ h < 2, fw m st.data.dmem (1632 + accOff e cc h) = termW m t q j e cc h

/-- The item's chunks done (279). -/
structure F279 (k : Nat) (m : MachineData) (b t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 279)
  rsp : rspOf st.data = G m + BitVec.ofNat 64 128
  iv : Iv m b t st
  ac : Ac m t (cnt m t) 0 st.data.dmem

/-- Back from `memcpy` (288): the accumulators' copy at 1632. -/
structure G288 (k : Nat) (m : MachineData) (b t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 288)
  rsp : rspOf st.data = G m + BitVec.ofNat 64 128
  rbx : st.data.regs.get64 .rbx = G m + BitVec.ofNat 64 1632
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (t + 1)
  iv : Iv m b t st
  cp : ∀ i < 4, ∀ e < 8, ∀ cc < 2, ∀ h < 2,
    fw m st.data.dmem (1632 + 256 * i + accOff e cc h) = accW m t (cnt m t) i e cc h

/-- The block's output next (370). -/
structure S370 (k : Nat) (m : MachineData) (b : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 370)
  rsp : rspOf st.data = G m + BitVec.ofNat 64 128
  bk : Bk m b st
  pw : Pw m b (hiB m b - loB m b) st.data.dmem

end

/-! ## Geometry -/

theorem geo {m : MachineData} (h : 3792 ≤ (rspOf m).toNat) :
    (SA m).toNat = (rspOf m).toNat - 48 ∧ (G m).toNat = 32 * (((rspOf m).toNat - 48) / 32) - 3712 ∧
      (T0 m).toNat = (rspOf m).toNat - 3792 := by
  have hsa : (SA m).toNat = (rspOf m).toNat - 48 := by
    unfold SA; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  refine ⟨hsa, ?_, by unfold T0; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega⟩
  unfold G
  have ha := and_m32 (SA m)
  rw [hsa] at ha
  rw [BitVec.toNat_sub, ha, BitVec.toNat_ofNat]
  omega

theorem sa48 (m : MachineData) : SA m + BitVec.ofNat 64 48 = rspOf m := BitVec.sub_add_cancel _ _

section
variable [XHostV]

/-- The places of the frame, the saves and the stack. -/
theorem gp {m : MachineData} (hpre : Pre m) :
    (G m).toNat % 32 = 0 ∧ (T0 m).toNat ≤ (G m).toNat ∧ (G m).toNat + 3712 ≤ (SA m).toNat ∧
      (SA m).toNat + 48 = (rspOf m).toNat ∧ (T0 m).toNat + 3792 = (rspOf m).toNat ∧
      (T0 m).toNat + 3800 ≤ 2 ^ 64 := by
  obtain ⟨hsa, hg, ht⟩ := geo hpre.kLo
  have k0 := hpre.kNw
  have hl := hpre.kLo
  unfold NoWrap at k0
  omega

theorem g_add {m : MachineData} (hpre : Pre m) {o : Nat} (ho : o ≤ 3712) :
    (G m + BitVec.ofNat 64 o).toNat = (G m).toNat + o := by
  obtain ⟨-, -, h2, h3, -, h5⟩ := gp hpre
  rw [toNat_add_ofNat _ _ (by omega)]

theorem mapG {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d (G m) 3712 ∧ NoWrap (G m) 3712 := by
  obtain ⟨_, h1, h2, h3, h4, h5⟩ := gp hpre
  exact ⟨(mapped_sub hpre.kMap hpre.kNw (by omega) (by omega)).of_kept hk, by unfold NoWrap; omega⟩

theorem mapSA {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d (SA m) 56 ∧ NoWrap (SA m) 56 := by
  obtain ⟨_, h1, h2, h3, h4, h5⟩ := gp hpre
  exact ⟨(mapped_sub hpre.kMap hpre.kNw (by omega) (by omega)).of_kept hk, by unfold NoWrap; omega⟩

theorem apGS {m : MachineData} (hpre : Pre m) : Apart (G m) 3712 (SA m) 56 := by
  obtain ⟨_, h1, h2, h3, h4, h5⟩ := gp hpre
  unfold Apart; omega

/-- A read region apart from the stack and the slots keeps its words. -/
theorem rdW {m : MachineData} {d : DataMem} {b : Nat} (hpre : Pre m) (hb : b ≤ eOf m)
    (hf : SameOutside m.dmem d (Wr m b))
    {a : BitVec 64} {n : Nat} (hna : NoWrap a n) (hk : Apart a n (T0 m) 3800) (ho : Apart a n (outS m) (oN m))
    {o : Nat} (hon : o + 8 ≤ n) : word d (a + BitVec.ofNat 64 o) = word m.dmem (a + BitVec.ofNat 64 o) := by
  have k0 := hpre.kNw
  have o0 := hpre.oNw
  unfold NoWrap at k0 o0 hna
  unfold Apart at hk ho
  unfold oN at ho o0
  refine hf.word fun j hj h => ?_
  have ha : (a + BitVec.ofNat 64 o + BitVec.ofNat 64 j).toNat = a.toNat + o + j := by
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
  rcases h with h | h
  · rw [inRange_iff (by omega), ha] at h; omega
  · rw [inRange_iff (by omega), ha] at h; omega

end

end

end X86.Pilot.NC28Model
