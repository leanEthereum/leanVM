module

public import X86.Pilot.MessageWalks
public import X86.Pilot.MulUnreduced
public import X86.Pilot.AccReduce
public import X86.Pilot.Block
public import X86.Pilot.Partial16
public import X86.Pilot.Memset
public import X86.Spec.CallStep

/-!
# The pool task of `constraints::message_joined`: the model and the contract

The Rust, item `i` of `fold_reduce`'s `map_collect` (`crates/stable_prover/parallel/src/lib.rs`): its tasks
`block(i, n, blocks)`; task `t` folds vectors `b` in `chunk t .. min(vectors, chunk (t + 1))` (the products wrapping,
as the binary has them) into three `Acc8` by `add_state_message` (`crates/stable_prover/lean_vm_core/src/
constraints.rs`), then adds `Acc8::sum` of each to the item's sums, written to output slot `i`.

Sum `e` of vector `b` (`add_state_message`): row `j` of `lo` (`lows[width b + j]`), of `hi`, or their sum (`rowW`);
the pairs' unreduced products `row(e, 2g + 1) * row(e, 2g + 2)` summed for `g < width / 2` when `e = 2` or `ends[e]`
(`sumP`, `gN`), reduced, plus row 0 when `e < 2` (`xW`), times the vector's `eq` lanes (`eqW`, `load_e`), unreduced
(`term`). `accN`, `tsum`, `isum` and `outV` are the task's accumulators, its sums, the item's after `k` tasks, and its
output. A word `(el, c, q)` of an `Acc8` (element, coefficient, half) is at `accOff el c q`, word `w` of it is
`(eOfW w, w / 4 % 2, w % 2)`.
-/

namespace X86.Pilot.MessageModel

open X86.Sym X86.Code.F.New_call_9c1f59df X86.Pilot.MessageWalks
open X86.Pilot.MulUnreduced (kar)
open X86.Pilot.ReduceMap (red64)
open X86.Pilot.VecLanes (G0 G1)

@[expose] public section

/-- The XOR of `f i` for `i < n`. -/
def xs : Nat → (Nat → BitVec 64) → BitVec 64
  | 0, _ => 0
  | n + 1, f => xs n f ^^^ f n

/-- Word `(el, c, q)`'s offset in an `Acc8`; word `w`'s element. -/
def accOff (el c q : Nat) : Nat := 64 * (el / 2) + 32 * c + 16 * (el % 2) + 8 * q
def eOfW (w : Nat) : Nat := 2 * (w / 8) + w / 2 % 2

/-! ## The inputs -/

def clOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
def sOf (m : MachineData) : Nat := (m.regs.get64 .rsi).toNat
def eOf (m : MachineData) : Nat := (m.regs.get64 .rdx).toNat
/-- Closure word `o`: `&n` (8), `&blocks` (16), `sum_vectors`' closure (24), the output (32). -/
def cw (m : MachineData) (o : Nat) : BitVec 64 := word m.dmem (clOf m + BitVec.ofNat 64 o)
def nW (m : MachineData) : BitVec 64 := word m.dmem (cw m 8)
def bkW (m : MachineData) : BitVec 64 := word m.dmem (cw m 16)
def svP (m : MachineData) : BitVec 64 := cw m 24
def outP (m : MachineData) : BitVec 64 := cw m 32
/-- `sum_vectors`' closure word `o`: `&chunk` (0), `&vectors` (8), `message_joined`'s closure (16). -/
def sv (m : MachineData) (o : Nat) : BitVec 64 := word m.dmem (svP m + BitVec.ofNat 64 o)
def chunkW (m : MachineData) : BitVec 64 := word m.dmem (sv m 0)
def vecW (m : MachineData) : BitVec 64 := word m.dmem (sv m 8)
def fP (m : MachineData) : BitVec 64 := sv m 16
/-- `message_joined`'s closure word `o`: `&width` (0), `lows` (8, 16), `highs` (24, 32), `eqr` (40, 48), `&per`
(56), `&ends` (64). -/
def fw (m : MachineData) (o : Nat) : BitVec 64 := word m.dmem (fP m + BitVec.ofNat 64 o)
def widthW (m : MachineData) : BitVec 64 := word m.dmem (fw m 0)
def perW (m : MachineData) : BitVec 64 := word m.dmem (fw m 56)
def lowsP (m : MachineData) : BitVec 64 := fw m 8
def highsP (m : MachineData) : BitVec 64 := fw m 24
def eqP (m : MachineData) : BitVec 64 := fw m 40
def endsP (m : MachineData) : BitVec 64 := fw m 64
def lowsN (m : MachineData) : Nat := (fw m 16).toNat
def highsN (m : MachineData) : Nat := (fw m 32).toNat
def eqN (m : MachineData) : Nat := (fw m 48).toNat
def wd (m : MachineData) : Nat := (widthW m).toNat
def per (m : MachineData) : Nat := (perW m).toNat
def vecs (m : MachineData) : Nat := (vecW m).toNat
/-- `ends[e]`'s byte. -/
def endsB (m : MachineData) (e : Nat) : BitVec 64 := wordN m.dmem (endsP m + BitVec.ofNat 64 e) 1

/-! ## The Rust -/

/-- Word `h` of lane `l` of row `r` of a state slice at `P`. -/
def stW (d : DataMem) (P : BitVec 64) (r l h : Nat) : BitVec 64 :=
  word d (P + BitVec.ofNat 64 (128 * r + 16 * l + 8 * h))
/-- Sum `e`'s row `j` of vector `b`: `lo`, `hi` or `lo + hi`; lane `l`, word `h`. -/
def rowW (m : MachineData) (e b j l h : Nat) : BitVec 64 :=
  if e = 0 then stW m.dmem (lowsP m) (wd m * b + j) l h
  else if e = 1 then stW m.dmem (highsP m) (wd m * b + j) l h
  else stW m.dmem (highsP m) (wd m * b + j) l h ^^^ stW m.dmem (lowsP m) (wd m * b + j) l h
/-- The pairs sum `e` adds: all when `e = 2` or `ends[e]`, else none. -/
def gN (m : MachineData) (e : Nat) : Nat := if e = 2 ∨ endsB m e ≠ 0 then wd m / 2 else 0
/-- Pair `g`'s unreduced product, word `(el, c, q)`. -/
def pairW (m : MachineData) (e b g el c q : Nat) : BitVec 64 :=
  (kar c (rowW m e b (2 * g + 1) el 0) (rowW m e b (2 * g + 1) el 1) (rowW m e b (2 * g + 2) el 0)
    (rowW m e b (2 * g + 2) el 1)).extractLsb' (64 * q) 64
/-- The first `n` pairs' sum. -/
def sumP (m : MachineData) (e b n el c q : Nat) : BitVec 64 := xs n fun g => pairW m e b g el c q
/-- The linear part: row 0, but for `e = 2`. -/
def lin (m : MachineData) (e b el c : Nat) : BitVec 64 := if e = 2 then 0 else rowW m e b 0 el c
/-- `sum.reduce() + linear`. -/
def xW (m : MachineData) (e b el c : Nat) : BitVec 64 :=
  red64 (sumP m e b (gN m e) el c 0) (sumP m e b (gN m e) el c 1) ^^^ lin m e b el c
/-- `load_e(eqr, per b, per)`'s lane `l`, word `h`. -/
def eqW (m : MachineData) (b l h : Nat) : BitVec 64 :=
  if 8 ≤ per m ∨ l < per m then word m.dmem (eqP m + BitVec.ofNat 64 (16 * (per m * b + l) + 8 * h)) else 0
/-- Vector `b`'s term of sum `e`, word `(el, c, q)`. -/
def term (m : MachineData) (e b el c q : Nat) : BitVec 64 :=
  (kar c (xW m e b el 0) (xW m e b el 1) (eqW m b el 0) (eqW m b el 1)).extractLsb' (64 * q) 64
/-- Task `t`'s vectors, `chunk t .. min(vectors, chunk (t + 1))`. -/
def bS (m : MachineData) (t : Nat) : Nat := (BitVec.ofNat 64 t * chunkW m).toNat
def bE (m : MachineData) (t : Nat) : Nat := min (vecs m) (BitVec.ofNat 64 (t + 1) * chunkW m).toNat
/-- Accumulator `e` of task `t` after its first `n` vectors. -/
def accN (m : MachineData) (t e n el c q : Nat) : BitVec 64 := xs n fun k => term m e (bS m t + k) el c q
/-- Task `t`'s `Acc8::sum` of accumulator `e`, coefficient `c`. -/
def tsum (m : MachineData) (t e c : Nat) : BitVec 64 :=
  red64 (xs 8 fun el => accN m t e (bE m t - bS m t) el c 0) (xs 8 fun el => accN m t e (bE m t - bS m t) el c 1)
/-- Item `i`'s tasks, `block(i, n, blocks)`. -/
def loW (m : MachineData) (i : Nat) : BitVec 64 := nW m * BitVec.ofNat 64 i / bkW m
def hiW (m : MachineData) (i : Nat) : BitVec 64 := nW m * (BitVec.ofNat 64 i + 1) / bkW m
def loT (m : MachineData) (i : Nat) : Nat := (loW m i).toNat
def hiT (m : MachineData) (i : Nat) : Nat := (hiW m i).toNat
/-- Item `i`'s sums after its first `k` tasks, and its output. -/
def isum (m : MachineData) (i k e c : Nat) : BitVec 64 := xs k fun j => tsum m (loT m i + j) e c
def outV (m : MachineData) (i e c : Nat) : BitVec 64 := isum m i (hiT m i - loT m i) e c

/-! ## The frame -/

/-- The pushes' base, the aligned frame (region 0 of the walks), the stack the task may use (from the frame's base
less the alignment's slack to the return address). -/
def SA (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 48
def G (m : MachineData) : BitVec 64 := (SA m &&& BitVec.ofNat 64 18446744073709551584) - BitVec.ofNat 64 2144
def T (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 2224
/-- Output slot `i`. -/
def outE (m : MachineData) (i : Nat) : BitVec 64 := outP m + BitVec.ofNat 64 (48 * i)
/-- The outputs of items `s..i` and the stack below the return address. -/
def Wr (m : MachineData) (i : Nat) (p : BitVec 64) : Prop :=
  InRange (outE m (sOf m)) (48 * (i - sOf m)) p ∨ InRange (T m) 2224 p

/-- The caller's words, from the pushes' base: the pushes and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(0, m.regs.get64 .rbx), (8, m.regs.get64 .r12), (16, m.regs.get64 .r13), (24, m.regs.get64 .r14),
    (32, m.regs.get64 .r15), (40, m.regs.get64 .rbp), (48, word m.dmem (rspOf m))]
/-- The frame's constants: the range's end, the output, `&n`, `&blocks`, `sum_vectors`' closure. -/
def cstW (m : MachineData) : List (Nat × BitVec 64) :=
  [(288, m.regs.get64 .rdx), (264, outP m), (280, cw m 8), (272, cw m 16), (200, svP m)]
/-- Item `i`'s words: the item, its tasks' end, `64 chunk`, `vectors`, `chunk`. -/
def itW (m : MachineData) (i : Nat) : List (Nat × BitVec 64) :=
  [(296, BitVec.ofNat 64 i), (328, hiW m i), (304, BitVec.ofNat 64 (64 * (chunkW m).toNat)), (312, vecW m),
    (320, chunkW m)]
/-- Task `t`'s words: `64 chunk t`, `t + 1`, its end. -/
def tkW (m : MachineData) (t : Nat) : List (Nat × BitVec 64) :=
  [(208, BitVec.ofNat 64 (64 * bS m t)), (336, BitVec.ofNat 64 (t + 1)), (360, BitVec.ofNat 64 (bE m t))]
/-- The words a task's first vector sets: `width`, `64 width`, `width / 2`, `lows.len()`, the closure. -/
def wkW (m : MachineData) : List (Nat × BitVec 64) :=
  [(192, widthW m), (344, BitVec.ofNat 64 (64 * wd m)), (248, BitVec.ofNat 64 (wd m / 2)), (352, fw m 16),
    (216, fP m)]
/-- Vector `b`'s row offset at its head. -/
def w240 (m : MachineData) (b : Nat) : List (Nat × BitVec 64) := [(240, BitVec.ofNat 64 (64 * (wd m * b) + 64))]
/-- Vector `b`'s words past its head: `b + 1`, its rows' bases. -/
def vbW (m : MachineData) (b : Nat) : List (Nat × BitVec 64) :=
  [(368, BitVec.ofNat 64 (b + 1)), (224, lowsP m + BitVec.ofNat 64 (128 * (wd m * b))),
    (232, highsP m + BitVec.ofNat 64 (128 * (wd m * b)))]

section
variable [XHostV]

/-- `G_SPILL`, `Acc8::reduce`'s table. -/
def TB : BitVec 64 := AccReduce.T

/-- A read-only input: mapped, not wrapping, apart from the stack and the outputs. -/
structure Ro (m : MachineData) (a : BitVec 64) (n : Nat) : Prop where
  map : Mapped m.dmem a n
  nw : NoWrap a n
  k : Apart a n (T m) 2232
  o : Apart a n (outE m (sOf m)) (48 * (eOf m - sOf m))

/-- The precondition: the stack (2224 bytes below the return address, the callees' frames included), the outputs of
the range, apart; the closures, the cells they point to, `lows`, `highs`, `eqr`, `ends` and `G_SPILL` read-only
(`Ro`), those a walk reads together apart; `G_SPILL`'s words; DF clear. The Rust's invariants the binary's traps
check: `blocks` nonzero (`block`'s division), `width` odd (each group's two columns), `vectors` vectors of `width`
rows in `lows` and `highs` (32-byte aligned, `F128x8`), `per b + per <= eqr.len()` for every vector. -/
structure Pre (m : MachineData) : Prop where
  kLo : 2224 ≤ (rspOf m).toNat
  kMap : Mapped m.dmem (T m) 2232
  kNw : NoWrap (T m) 2232
  df : m.df = false
  oMap : Mapped m.dmem (outE m (sOf m)) (48 * (eOf m - sOf m))
  oNw : NoWrap (outE m (sOf m)) (48 * (eOf m - sOf m))
  oK : Apart (outE m (sOf m)) (48 * (eOf m - sOf m)) (T m) 2232
  cl : Ro m (clOf m) 40
  nC : Ro m (cw m 8) 8
  bC : Ro m (cw m 16) 8
  svC : Ro m (svP m) 24
  chC : Ro m (sv m 0) 8
  vC : Ro m (sv m 8) 8
  fC : Ro m (fP m) 72
  wC : Ro m (fw m 0) 8
  pC : Ro m (fw m 56) 8
  eC : Ro m (endsP m) 2
  lo : Ro m (lowsP m) (128 * lowsN m)
  hi : Ro m (highsP m) (128 * highsN m)
  eq : Ro m (eqP m) (16 * eqN m)
  tb : Ro m TB 16
  t0 : word m.dmem TB = BitVec.ofNat 64 G0
  t1 : word m.dmem (TB + BitVec.ofNat 64 8) = BitVec.ofNat 64 G1
  nb : Apart (cw m 8) 8 (cw m 16) 8
  sch : Apart (svP m) 24 (sv m 0) 8
  svv : Apart (svP m) 24 (sv m 8) 8
  chv : Apart (sv m 0) 8 (sv m 8) 8
  svf : Apart (svP m) 24 (fP m) 72
  svw : Apart (svP m) 24 (fw m 0) 8
  fwd : Apart (fP m) 72 (fw m 0) 8
  fpe : Apart (fP m) 72 (fw m 56) 8
  fe : Apart (fP m) 72 (endsP m) 2
  qf : Apart (eqP m) (16 * eqN m) (fP m) 72
  qe : Apart (eqP m) (16 * eqN m) (endsP m) 2
  lh : Apart (lowsP m) (128 * lowsN m) (highsP m) (128 * highsN m)
  bk : bkW m ≠ 0
  odd : wd m % 2 = 1
  wl : wd m * vecs m ≤ lowsN m
  wh : wd m * vecs m ≤ highsN m
  pe : per m * vecs m ≤ eqN m
  la : (lowsP m).toNat % 32 = 0
  ha : (highsP m).toNat % 32 = 0

/-- The postcondition: each item's three sums in its output slot; nothing written but the outputs and the stack below
the return address; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  (∀ i, sOf m ≤ i → i < eOf m → ∀ e < 3, ∀ c < 2,
    word m'.dmem (outE m i + BitVec.ofNat 64 (16 * e + 8 * c)) = outV m i e c) ∧
    SameOutside m.dmem m'.dmem (Wr m (eOf m)) ∧ Saved m m'

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-! ## The invariants -/

/-- Items `s..i` written. -/
def Done (m : MachineData) (d : DataMem) (i : Nat) : Prop :=
  ∀ i', sOf m ≤ i' → i' < i → ∀ e < 3, ∀ c < 2, word d (outE m i' + BitVec.ofNat 64 (16 * e + 8 * c)) = outV m i' e c

/-- What every point inside the frame keeps, item `i` running or next. -/
structure Bs (m : MachineData) (i : Nat) (d : MachineData) : Prop where
  cf : CallFrame m (SA m) (ws m) d
  cst : WordsAt d.dmem (G m) (cstW m)
  done : Done m d.dmem i
  frame : SameOutside m.dmem d.dmem (Wr m i)
  rbp : d.regs.get64 .rbp = SA m + BitVec.ofNat 64 40

/-- Item `i`'s sums after `k` tasks. -/
def SumsAt (m : MachineData) (i k : Nat) (d : DataMem) : Prop :=
  ∀ e < 3, ∀ c < 2, word d (G m + BitVec.ofNat 64 (384 + 16 * e + 8 * c)) = isum m i k e c
/-- Task `t`'s accumulators, accumulator `e` after `n e` vectors. -/
def AccAt (m : MachineData) (t : Nat) (n : Nat → Nat) (d : DataMem) : Prop :=
  ∀ e < 3, ∀ el < 8, ∀ c < 2, ∀ q < 2, word d (G m + BitVec.ofNat 64 (1344 + 256 * e + accOff el c q)) =
    accN m t e (n e) el c q
/-- Vector `b`'s `eq` lanes at 1216. -/
def EqAt (m : MachineData) (b : Nat) (d : DataMem) : Prop :=
  ∀ l < 8, ∀ h < 2, word d (G m + BitVec.ofNat 64 (1216 + 16 * l + 8 * h)) = eqW m b l h
/-- `ends`' bytes at 190. -/
def EndsAt (m : MachineData) (d : DataMem) : Prop :=
  ∀ e < 2, wordN d (G m + BitVec.ofNat 64 (190 + e)) 1 = endsB m e

/-- A register of four lanes, as `lanes4` evaluates. -/
def L4 (a b c d : BitVec 64) : BitVec 512 := ((d ++ c) ++ (b ++ a)).zeroExtend 512

/-- At item `i`'s head (directive 22). -/
structure H22 (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 22)
  ge : sOf m ≤ i
  lt : i < eOf m
  bs : Bs m i st.data
  rsp : rspOf st.data = G m + BitVec.ofNat 64 160
  rcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 i

/-- Back from `block` (directive 34). -/
structure A34 (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 34)
  ge : sOf m ≤ i
  lt : i < eOf m
  bs : Bs m i st.data
  rsp : rspOf st.data = G m + BitVec.ofNat 64 160
  rax : st.data.regs.get64 .rax = loW m i
  rdx : st.data.regs.get64 .rdx = hiW m i
  w296 : word st.data.dmem (G m + BitVec.ofNat 64 296) = BitVec.ofNat 64 i
  sums : SumsAt m i 0 st.data.dmem

/-- What a point of task `t` of item `i` keeps. -/
structure TkB (m : MachineData) (i t : Nat) (d : MachineData) : Prop where
  ge : sOf m ≤ i
  lt : i < eOf m
  bs : Bs m i d
  t1 : loT m i ≤ t
  t2 : t < hiT m i
  it : WordsAt d.dmem (G m) (itW m i)
  w208 : word d.dmem (G m + BitVec.ofNat 64 208) = BitVec.ofNat 64 (64 * bS m t)
  sums : SumsAt m i (t - loT m i) d.dmem

/-- At task `t`'s head (directive 52). -/
structure T52 (k : Nat) (m : MachineData) (i t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 52)
  tk : TkB m i t st.data
  rsp : rspOf st.data = G m + BitVec.ofNat 64 160
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 t

/-- Back from `memset` (directive 59): the accumulators zero. -/
structure M59 (k : Nat) (m : MachineData) (i t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 59)
  tk : TkB m i t st.data
  rsp : rspOf st.data = G m + BitVec.ofNat 64 160
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 t
  acc : AccAt m t (fun _ => 0) st.data.dmem

/-- What a point of vector `b` of task `t` keeps; accumulator `e` after `n e` vectors. -/
structure VB (m : MachineData) (i t b : Nat) (d : MachineData) : Prop where
  tk : TkB m i t d
  b1 : bS m t ≤ b
  b2 : b < bE m t
  tw : WordsAt d.dmem (G m) (tkW m t)
  wk : WordsAt d.dmem (G m) (wkW m)
  r240 : WordsAt d.dmem (G m) (w240 m b)

/-- At vector `b`'s head (directive 90). -/
structure B90 (k : Nat) (m : MachineData) (i t b : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 90)
  vb : VB m i t b st.data
  rsp : rspOf st.data = G m + BitVec.ofNat 64 160
  rcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 b
  rdi : st.data.regs.get64 .rdi = widthW m
  acc : AccAt m t (fun _ => b - bS m t) st.data.dmem

/-- Past the vector's checks, before `eq`'s eight values (directive 120). -/
structure Q120 (k : Nat) (m : MachineData) (i t b : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 120)
  vb : VB m i t b st.data
  rsp : rspOf st.data = G m + BitVec.ofNat 64 160
  p8 : 8 ≤ per m
  rcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 (per m * b)
  rsi : st.data.regs.get64 .rsi = eqP m
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (wd m * b)
  rdi : st.data.regs.get64 .rdi = widthW m
  r15 : st.data.regs.get64 .r15 = lowsP m
  r13 : st.data.regs.get64 .r13 = highsP m
  w368 : word st.data.dmem (G m + BitVec.ofNat 64 368) = BitVec.ofNat 64 (b + 1)
  acc : AccAt m t (fun _ => b - bS m t) st.data.dmem

/-- Back from `partial` (directive 134): `eq`'s values at 1216. -/
structure P134 (k : Nat) (m : MachineData) (i t b : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 134)
  vb : VB m i t b st.data
  rsp : rspOf st.data = G m + BitVec.ofNat 64 160
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (wd m * b)
  r15 : st.data.regs.get64 .r15 = lowsP m
  r13 : st.data.regs.get64 .r13 = highsP m
  w368 : word st.data.dmem (G m + BitVec.ofNat 64 368) = BitVec.ofNat 64 (b + 1)
  eq : EqAt m b st.data.dmem
  acc : AccAt m t (fun _ => b - bS m t) st.data.dmem

/-- What a point of sum `e` of vector `b` keeps: the vector's words, `eq`, `ends`, the accumulators before `e` with
the vector's term. -/
structure SBs (m : MachineData) (i t b e : Nat) (d : MachineData) : Prop where
  vb : VB m i t b d
  e3 : e < 3
  vw : WordsAt d.dmem (G m) (vbW m b)
  eq : EqAt m b d.dmem
  ends : EndsAt m d.dmem
  r15 : d.regs.get64 .r15 = lowsP m
  r13 : d.regs.get64 .r13 = highsP m
  acc : AccAt m t (fun e' => b - bS m t + if e' < e then 1 else 0) d.dmem

/-- At sum `e`'s head (directive 147). -/
structure E147 (k : Nat) (m : MachineData) (i t b e : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 147)
  sb : SBs m i t b e st.data
  rsp : rspOf st.data = G m + BitVec.ofNat 64 160
  rcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 e
  rdi : st.data.regs.get64 .rdi = widthW m
  w256 : word st.data.dmem (G m + BitVec.ofNat 64 256) = BitVec.ofNat 64 (256 * e)

/-- Word `w` of the first `g` pairs' sum. -/
def swG (m : MachineData) (e b g w : Nat) : BitVec 64 := sumP m e b g (eOfW w) (w / 4 % 2) (w % 2)

/-- What a point of pair `g` of sum `e` keeps. -/
structure PG (m : MachineData) (i t b e g : Nat) (d : MachineData) : Prop where
  sb : SBs m i t b e d
  g2 : g < wd m / 2
  all : gN m e = wd m / 2
  w256 : word d.dmem (G m + BitVec.ofNat 64 256) = BitVec.ofNat 64 (256 * e)
  w376 : word d.dmem (G m + BitVec.ofNat 64 376) = BitVec.ofNat 64 e
  r12 : d.regs.get64 .r12 = BitVec.ofNat 64 (2 * g + 2)
  r14 : d.regs.get64 .r14 = BitVec.ofNat 64 (wd m / 2 - g)
  rbx : d.regs.get64 .rbx = BitVec.ofNat 64 (64 * (wd m * b) + 64 + 128 * g)

/-- At pair `g`'s head (directive 176): the pairs before summed in the registers. -/
structure G176 (k : Nat) (m : MachineData) (i t b e g : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 176)
  pg : PG m i t b e g st.data
  rsp : rspOf st.data = G m + BitVec.ofNat 64 160
  rcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 e
  rdi : st.data.regs.get64 .rdi = widthW m
  regs : ∀ q < 8, st.data.zmms.get512 (ymmR q) = L4 (swG m e b g (4 * q)) (swG m e b g (4 * q + 1))
    (swG m e b g (4 * q + 2)) (swG m e b g (4 * q + 3))

/-- Back from pair `g`'s product (directive 265): the sum before in the spill slots, the product at 864. -/
structure A265 (k : Nat) (m : MachineData) (i t b e g : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 265)
  pg : PG m i t b e g st.data
  rsp : rspOf st.data = G m + BitVec.ofNat 64 160
  spill : ∀ q < 8, ∀ j < 4, word st.data.dmem (G m + BitVec.ofNat 64 (spillO q + 8 * j)) = swG m e b g (4 * q + j)
  prod : ∀ w < 32, word st.data.dmem (G m + BitVec.ofNat 64 (864 + 8 * w)) =
    pairW m e b g (eOfW w) (w / 4 % 2) (w % 2)

/-- What the points after sum `e`'s reduction keep. -/
structure PR (m : MachineData) (i t b e : Nat) (d : MachineData) : Prop where
  sb : SBs m i t b e d
  rbx : d.regs.get64 .rbx = BitVec.ofNat 64 (256 * e)
  r12 : d.regs.get64 .r12 = BitVec.ofNat 64 (e + 1)
  w832 : word d.dmem (G m + BitVec.ofNat 64 832) = BitVec.ofNat 64 (256 * (e + 1))

/-- Back from `reduce` (directive 349): the reduced sum at 576, the linear part at 704. -/
structure R349 (k : Nat) (m : MachineData) (i t b e : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 349)
  pr : PR m i t b e st.data
  rsp : rspOf st.data = G m + BitVec.ofNat 64 160
  r14 : st.data.regs.get64 .r14 = G m + BitVec.ofNat 64 864
  red : ∀ el < 8, ∀ c < 2, word st.data.dmem (G m + BitVec.ofNat 64 (576 + 16 * el + 8 * c)) =
    red64 (sumP m e b (gN m e) el c 0) (sumP m e b (gN m e) el c 1)
  lin : ∀ el < 8, ∀ c < 2, word st.data.dmem (G m + BitVec.ofNat 64 (704 + 16 * el + 8 * c)) = lin m e b el c

/-- Back from the second product (directive 366): the vector's term of sum `e` at 864. -/
structure D366 (k : Nat) (m : MachineData) (i t b e : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 366)
  pr : PR m i t b e st.data
  rsp : rspOf st.data = G m + BitVec.ofNat 64 160
  prod : ∀ w < 32, word st.data.dmem (G m + BitVec.ofNat 64 (864 + 8 * w)) = term m e b (eOfW w) (w / 4 % 2) (w % 2)

/-- Past task `t`'s vectors (directive 402): its accumulators whole. -/
structure S402 (k : Nat) (m : MachineData) (i t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 402)
  tk : TkB m i t st.data
  rsp : rspOf st.data = G m + BitVec.ofNat 64 160
  tw : WordsAt st.data.dmem (G m) (tkW m t)
  acc : AccAt m t (fun _ => bE m t - bS m t) st.data.dmem

/-- Past item `i`'s tasks (directive 467). -/
structure O467 (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 467)
  ge : sOf m ≤ i
  lt : i < eOf m
  bs : Bs m i st.data
  rsp : rspOf st.data = G m + BitVec.ofNat 64 160
  w296 : word st.data.dmem (G m + BitVec.ofNat 64 296) = BitVec.ofNat 64 i
  sums : SumsAt m i (hiT m i - loT m i) st.data.dmem

/-- Past the range (directive 483). -/
structure X483 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 483)
  cf : CallFrame m (SA m) (ws m) st.data
  done : Done m st.data.dmem (eOf m)
  frame : SameOutside m.dmem st.data.dmem (Wr m (eOf m))
  rbp : st.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40

end

end

end X86.Pilot.MessageModel
