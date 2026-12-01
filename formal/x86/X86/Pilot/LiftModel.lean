module

public import X86.Pilot.LiftWalksO
public import X86.Pilot.FieldMul
public import X86.Pilot.MulUnreduced
public import X86.Pilot.AccReduce
public import X86.Pilot.LayerMulAdd
public import X86.Pilot.Memset
public import X86.Pilot.Memcpy
public import X86.Spec.CallFrame

/-!
# The model, contract and invariants of `stack_open::basis::Terms::lift`'s pool task (`New_call_31`)

`collect_chunks(1 << lane_vars, |h| ...)` (`crates/stable_prover/pcs/src/stack_open/basis.rs`, `lift`) is
`map_collect` of `[F128; 64]` items; the task fills blocks `s..e`. Block `h`'s element `x` (word `w`, low first) is
`liftW`: from zero, each pattern's `pi[x] * g` (`mulE`, the reduction of `mul_unreduced`) where its `g`, the sum of
`a[c] * gamma_c[h]` (`mulF128`, `field::mul`) over its claims whose range holds `h`, is nonzero; then each ring's
`fold_row(mul(eq_lo[s % bl], eq_hi[s / bl]))` at `s = 64 h + x - offset` where `offset <= 64 h + x < offset + len`
(`ringC`), `fold_row` the XOR of the tables' entries at the product's first `min(rows, 16)` bytes.

Layout (LTO's), as `LiftWalks` has it: the closure at RDI holds `&terms`, `a` (ptr, len), `&rings`, the output base;
`Terms` its claims (ptr at 8, len at 16) and patterns (ptr at 32, len at 40); a claim is 40 bytes (`gamma` ptr at 8,
len at 16, range at 24..32), a pattern 1048 (claims ptr at 8, len at 16, `pi` at 24); `rings` a `Vec` of 88-byte
entries (`eq_lo` ptr at 8, len at 16, `eq_hi` at 32 / 40, tables at 56 / 64, offset 72, len 80); a table is 256
16-byte entries.

The invariants: one structure per point between walks, each carrying `Base` (RSP, RBP, the saves and the return
address as a `CallFrame` at `SA`, the frame's constants `Cst`) and, inside a block, `Blk` (the frame written so far,
the blocks done). `out` (frame 736..1760) as a function of element and word (`OutW`): the patterns so far
(`patAcc`), then the rings so far and the current ring up to an absolute index (`ringTo`). The `DIV` at 233 has no
structure: the step from 228 runs `wD1`, `div_ok` and `wD2` in one environment.
-/

namespace X86.Pilot.LiftModel

open X86.Sym X86.Model X86.Pilot.LiftWalks
open X86.Pilot.LayerMulAdd (mulE)
open X86.Pilot.MulUnreduced (kar)

@[expose] public section

/-! ## The arguments -/

def clOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
def sOf (m : MachineData) : Nat := (m.regs.get64 .rsi).toNat
def eOf (m : MachineData) : Nat := (m.regs.get64 .rdx).toNat
/-- Closure word at `o`. -/
def cw (m : MachineData) (o : Nat) : BitVec 64 := word m.dmem (clOf m + BitVec.ofNat 64 o)
def termsP (m : MachineData) : BitVec 64 := cw m 0
def aP (m : MachineData) : BitVec 64 := cw m 8
def aN (m : MachineData) : Nat := (cw m 16).toNat
def ringsP (m : MachineData) : BitVec 64 := cw m 24
def outB (m : MachineData) : BitVec 64 := cw m 32

/-- `Terms`' word at `o`. -/
def tw (m : MachineData) (o : Nat) : BitVec 64 := word m.dmem (termsP m + BitVec.ofNat 64 o)
def claimsP (m : MachineData) : BitVec 64 := tw m 8
def claimsN (m : MachineData) : Nat := (tw m 16).toNat
def patsP (m : MachineData) : BitVec 64 := tw m 32
def patsN (m : MachineData) : Nat := (tw m 40).toNat

/-- Claim `c`'s word at `o`: `gamma` (ptr, len), its range. -/
def clW (m : MachineData) (c o : Nat) : BitVec 64 := word m.dmem (claimsP m + BitVec.ofNat 64 (40 * c + o))
def gamP (m : MachineData) (c : Nat) : BitVec 64 := clW m c 8
def gamN (m : MachineData) (c : Nat) : Nat := (clW m c 16).toNat
def rLo (m : MachineData) (c : Nat) : Nat := (clW m c 24).toNat
def rHi (m : MachineData) (c : Nat) : Nat := (clW m c 32).toNat

/-- Pattern `p`: its address, its word at `o`, its claims (ptr, len), `pi[x]`'s word `w`. -/
def patA (m : MachineData) (p : Nat) : BitVec 64 := patsP m + BitVec.ofNat 64 (1048 * p)
def ptW (m : MachineData) (p o : Nat) : BitVec 64 := word m.dmem (patsP m + BitVec.ofNat 64 (1048 * p + o))
def pcP (m : MachineData) (p : Nat) : BitVec 64 := ptW m p 8
def pcN (m : MachineData) (p : Nat) : Nat := (ptW m p 16).toNat
def piW (m : MachineData) (p x w : Nat) : BitVec 64 := ptW m p (24 + 16 * x + 8 * w)
/-- `pattern.claims[r]`. -/
def cIdx (m : MachineData) (p r : Nat) : Nat := (word m.dmem (pcP m p + BitVec.ofNat 64 (8 * r))).toNat

/-- `a[c]` and `gamma_c[h]` as `hi:lo`. -/
def aV (m : MachineData) (c : Nat) : V :=
  pair (word m.dmem (aP m + BitVec.ofNat 64 (16 * c + 8))) (word m.dmem (aP m + BitVec.ofNat 64 (16 * c)))
def gamV (m : MachineData) (c h : Nat) : V :=
  pair (word m.dmem (gamP m c + BitVec.ofNat 64 (16 * h + 8))) (word m.dmem (gamP m c + BitVec.ofNat 64 (16 * h)))

/-- The rings' entries and count; ring `i`'s word at `o`. -/
def rvP (m : MachineData) : BitVec 64 := word m.dmem (ringsP m + BitVec.ofNat 64 8)
def ringsN (m : MachineData) : Nat := (word m.dmem (ringsP m + BitVec.ofNat 64 16)).toNat
def ringA (m : MachineData) (i : Nat) : BitVec 64 := rvP m + BitVec.ofNat 64 (88 * i)
def rgW (m : MachineData) (i o : Nat) : BitVec 64 := word m.dmem (rvP m + BitVec.ofNat 64 (88 * i + o))
def eqLoP (m : MachineData) (i : Nat) : BitVec 64 := rgW m i 8
def eqLoN (m : MachineData) (i : Nat) : Nat := (rgW m i 16).toNat
def eqHiP (m : MachineData) (i : Nat) : BitVec 64 := rgW m i 32
def eqHiN (m : MachineData) (i : Nat) : Nat := (rgW m i 40).toNat
def tabP (m : MachineData) (i : Nat) : BitVec 64 := rgW m i 56
def tabN (m : MachineData) (i : Nat) : Nat := (rgW m i 64).toNat
def rOff (m : MachineData) (i : Nat) : Nat := (rgW m i 72).toNat
def rLen (m : MachineData) (i : Nat) : Nat := (rgW m i 80).toNat
/-- The bytes `fold_row` folds: the tables' count, at most a product's 16. -/
def rowsN (m : MachineData) (i : Nat) : Nat := min (tabN m i) 16
def eqLoV (m : MachineData) (i s : Nat) : V :=
  pair (word m.dmem (eqLoP m i + BitVec.ofNat 64 (16 * s + 8))) (word m.dmem (eqLoP m i + BitVec.ofNat 64 (16 * s)))
def eqHiV (m : MachineData) (i q : Nat) : V :=
  pair (word m.dmem (eqHiP m i + BitVec.ofNat 64 (16 * q + 8))) (word m.dmem (eqHiP m i + BitVec.ofNat 64 (16 * q)))

/-- Ring `i`'s part of block `h`: `lo = max(64 h, offset)`, `hi = min(64 h + 64, offset + len)`, `add_chunk`'s start
and length. -/
def loN (m : MachineData) (h i : Nat) : Nat := max (64 * h) (rOff m i)
def hiN (m : MachineData) (h i : Nat) : Nat := min (64 * h + 64) (rOff m i + rLen m i)
def startN (m : MachineData) (h i : Nat) : Nat := loN m h i - rOff m i
def lenN (m : MachineData) (h i : Nat) : Nat := hiN m h i - loN m h i
/-- The run from `done`: up to the end of `eq_lo` or of the part. -/
def runN (m : MachineData) (h i done : Nat) : Nat :=
  min (eqLoN m i - (startN m h i + done) % eqLoN m i) (lenN m h i - done)

/-! ## The model -/

section
variable [XHostV]

/-- `field::mul`'s table `G_SPILL`. -/
def tbl (m : MachineData) : V := word128 m.dmem FieldMul.tableAddr

/-- A claim's term of `g`: `a[c] * gamma_c[h]` if its range holds `h`. -/
def gStep (m : MachineData) (h : Nat) (acc : V) (c : Nat) : V :=
  if rLo m c ≤ h ∧ h < rHi m c then acc ^^^ mulF128 (tbl m) (aV m c) (gamV m c h) else acc
/-- `g` over pattern `p`'s first `r` claims, and over all. -/
def gAcc (m : MachineData) (p h r : Nat) : V := (List.range r).foldl (fun acc r' => gStep m h acc (cIdx m p r')) 0
def gP (m : MachineData) (p h : Nat) : V := gAcc m p h (pcN m p)
def gLo (m : MachineData) (p h : Nat) : BitVec 64 := (gP m p h).extractLsb' 0 64
def gHi (m : MachineData) (p h : Nat) : BitVec 64 := (gP m p h).extractLsb' 64 64

/-- Pattern `p`'s term of element `x`'s word `w`: `pi[x] * g`, none if `g = 0`. -/
def patT (m : MachineData) (p h x w : Nat) : BitVec 64 :=
  if gP m p h = 0 then 0 else mulE (piW m p x 0) (piW m p x 1) (gLo m p h) (gHi m p h) w
/-- The first `n` patterns' terms. -/
def patAcc (m : MachineData) (h n x w : Nat) : BitVec 64 := (List.range n).foldl (fun acc p => acc ^^^ patT m p h x w) 0

/-- `fold_row` of the product `e`'s first `b` bytes, word `w`: the XOR of table `b'`'s entry at byte `b'`. -/
def foldP (m : MachineData) (i : Nat) (e : V) (b w : Nat) : BitVec 64 :=
  (List.range b).foldl (fun acc b' =>
    acc ^^^ word m.dmem (tabP m i + BitVec.ofNat 64 (4096 * b' + 16 * (e.extractLsb' (8 * b') 8).toNat + 8 * w))) 0
/-- `mul(eq_lo[s % bl], eq_hi[s / bl])`. -/
def prodR (m : MachineData) (i s : Nat) : V :=
  mulF128 (tbl m) (eqLoV m i (s % eqLoN m i)) (eqHiV m i (s / eqLoN m i))
/-- Ring `i`'s weight at `s`, word `w`: `fold_row` of the product. -/
def ringT (m : MachineData) (i s w : Nat) : BitVec 64 := foldP m i (prodR m i s) (rowsN m i) w
/-- Ring `i`'s term at the absolute index `u`: its weight if `offset <= u < offset + len`. -/
def ringC (m : MachineData) (i u w : Nat) : BitVec 64 :=
  if rOff m i ≤ u ∧ u < rOff m i + rLen m i then ringT m i (u - rOff m i) w else 0
/-- The patterns, then the first `n` rings. -/
def ringAcc (m : MachineData) (h n x w : Nat) : BitVec 64 :=
  (List.range n).foldl (fun acc i => acc ^^^ ringC m i (64 * h + x) w) (patAcc m h (patsN m) x w)
/-- The first `i` rings, and ring `i` below the absolute index `t`. -/
def ringTo (m : MachineData) (h i t x w : Nat) : BitVec 64 :=
  ringAcc m h i x w ^^^ (if 64 * h + x < t then ringC m i (64 * h + x) w else 0)
/-- **Block `h`'s element `x`, word `w`.** -/
def liftW (m : MachineData) (h x w : Nat) : BitVec 64 := ringAcc m h (ringsN m) x w

end

/-! ## The stack -/

/-- The saves (6 words) and the return address, from RSP - 48. -/
def SA (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 48
/-- The frame region's base: 2816 below the 32-aligned base under the saves (RSP at offset 32). -/
def G (m : MachineData) : BitVec 64 := (SA m &&& BitVec.ofNat 64 18446744073709551584) - BitVec.ofNat 64 2816
/-- The stack the task may write: the frame however the alignment falls, the callees' red zones below it. -/
def T (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 2912
/-- Frame word at offset `o`. -/
def fwd (m : MachineData) (d : DataMem) (o : Nat) : BitVec 64 := word d (G m + BitVec.ofNat 64 o)
/-- Block `h` of the output. -/
def outV (m : MachineData) (h : Nat) : BitVec 64 := outB m + BitVec.ofNat 64 (1024 * h)
/-- The words `CallFrame` keeps at `SA`: the saves, the return address. -/
def svWs (m : MachineData) : List (Nat × BitVec 64) :=
  [(0, m.regs.get64 .rbx), (8, m.regs.get64 .r12), (16, m.regs.get64 .r13), (24, m.regs.get64 .r14),
    (32, m.regs.get64 .r15), (40, m.regs.get64 .rbp), (48, word m.dmem (rspOf m))]

/-! ## The contract -/

section
variable [XHostV]

/-- The objects the task reads at fixed places: the stack, the output, the closure, `Terms`, the claims, the
patterns, `a`, the rings' header and entries, `field::mul`'s and `reduce`'s tables. -/
def fixedObjs (m : MachineData) : List (BitVec 64 × Nat) :=
  [(T m, 2920), (outV m (sOf m), 1024 * (eOf m - sOf m)), (clOf m, 40), (termsP m, 72), (claimsP m, 40 * claimsN m),
    (patsP m, 1048 * patsN m), (aP m, 16 * aN m), (ringsP m, 24), (rvP m, 88 * ringsN m),
    (FieldMul.tableAddr, 16), (AccReduce.T, 16)]

/-- The objects behind the fixed ones: each pattern's claims, each claim's `gamma`, each ring's `eq_lo`, `eq_hi` and
the tables `fold_row` reads. -/
def varObjs (m : MachineData) : List (BitVec 64 × Nat) :=
  (List.range (patsN m)).map (fun p => (pcP m p, 8 * pcN m p)) ++
  (List.range (claimsN m)).map (fun c => (gamP m c, 16 * gamN m c)) ++
  (List.range (ringsN m)).flatMap fun i =>
    [(eqLoP m i, 16 * eqLoN m i), (eqHiP m i, 16 * eqHiN m i), (tabP m i, 4096 * rowsN m i)]

/-- An object data memory and not wrapping. -/
def ObjOk (d : DataMem) (o : BitVec 64 × Nat) : Prop := Mapped d o.1 o.2 ∧ NoWrap o.1 o.2

/-- **The precondition.** The Rust's invariants the binary checks (else it traps): every pattern's claim indexes a
claim, every claim one of `a` (`a` has a term per claim first), every `gamma` covers the range's blocks; each ring's
`eq_lo` nonempty and `len <= |eq_lo| |eq_hi|`, sums of offsets and lengths in range. The blocks' absolute indices in
range. The stack (`T`, 2920 bytes with the return address) aligned as at a call, DF clear. Every object data memory,
not wrapping; the fixed ones pairwise apart, each other object apart from them, a pattern's claims from every
`gamma` (one walk reads both). `field::mul`'s table 16-byte aligned, `reduce`'s its constants. -/
structure Pre (m : MachineData) : Prop where
  cIx : ∀ p < patsN m, ∀ r < pcN m p, cIdx m p r < claimsN m
  cA : claimsN m ≤ aN m
  gam : ∀ c < claimsN m, eOf m ≤ gamN m c
  loNZ : ∀ i < ringsN m, eqLoN m i ≠ 0
  lenB : ∀ i < ringsN m, rLen m i ≤ eqLoN m i * eqHiN m i
  rProd : ∀ i < ringsN m, eqLoN m i * eqHiN m i < 2 ^ 64
  rEnd : ∀ i < ringsN m, rOff m i + rLen m i < 2 ^ 64
  eB : eOf m < 2 ^ 54
  kLo : 2912 ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  df : m.df = false
  fixed : ∀ o ∈ fixedObjs m, ObjOk m.dmem o
  var : ∀ o ∈ varObjs m, ObjOk m.dmem o
  sep : (fixedObjs m).Pairwise fun a b => Apart a.1 a.2 b.1 b.2
  varSep : ∀ o ∈ varObjs m, ∀ q ∈ fixedObjs m, Apart o.1 o.2 q.1 q.2
  pcGam : ∀ p < patsN m, ∀ c < claimsN m, Apart (pcP m p) (8 * pcN m p) (gamP m c) (16 * gamN m c)
  tAl : FieldMul.tableAddr.toNat % 16 = 0
  t0 : word m.dmem AccReduce.T = BitVec.ofNat 64 X86.Pilot.VecLanes.G0
  t1 : word m.dmem (AccReduce.T + BitVec.ofNat 64 8) = BitVec.ofNat 64 X86.Pilot.VecLanes.G1

/-- The postcondition: each block's 64 elements in the output; nothing written but the output's blocks and the stack
below the return address; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  (∀ h, sOf m ≤ h → h < eOf m → ∀ x < 64, ∀ w < 2,
    word m'.dmem (outV m h + BitVec.ofNat 64 (16 * x + 8 * w)) = liftW m h x w) ∧
  SameOutside m.dmem m'.dmem (fun p => InRange (outV m (sOf m)) (1024 * (eOf m - sOf m)) p ∨ InRange (T m) 2912 p) ∧
  Saved m m'

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-! ## The invariants -/

/-- The frame's constants (the prologue's copies of the closure and `e`). -/
structure Cst (m : MachineData) (d : DataMem) : Prop where
  c48 : fwd m d 48 = termsP m
  c72 : fwd m d 72 = ringsP m
  c96 : fwd m d 96 = outB m
  c104 : fwd m d 104 = m.regs.get64 .rdx
  c128 : fwd m d 128 = aP m
  c136 : fwd m d 136 = cw m 16

/-- What every point after the prologue keeps. -/
structure Base (m : MachineData) (st : MachineState) : Prop where
  rsp : rspOf st.data = G m + BitVec.ofNat 64 32
  rbp : st.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40
  cf : CallFrame m (SA m) (svWs m) st.data
  cst : Cst m st.data.dmem

/-- Blocks `s..h` written, or the stack. -/
def Fr (m : MachineData) (h : Nat) (p : BitVec 64) : Prop :=
  InRange (outV m (sOf m)) (1024 * (h - sOf m)) p ∨ InRange (T m) 2912 p

/-- Blocks `s..h` stored. -/
def Prog (m : MachineData) (d : DataMem) (h : Nat) : Prop :=
  ∀ h', sOf m ≤ h' → h' < h → ∀ x < 64, ∀ w < 2,
    word d (outV m h' + BitVec.ofNat 64 (16 * x + 8 * w)) = liftW m h' x w

/-- Inside block `h`: its index in range, the frame written so far, the blocks done. -/
structure Blk (m : MachineData) (h : Nat) (st : MachineState) : Prop where
  ge : sOf m ≤ h
  lt : h < eOf m
  frame : SameOutside m.dmem st.data.dmem (Fr m h)
  done : Prog m st.data.dmem h

/-- `out` (frame 736..1760): element `x`'s word `w` is `f x w`. -/
def OutW (m : MachineData) (d : DataMem) (f : Nat → Nat → BitVec 64) : Prop :=
  ∀ x < 64, ∀ w < 2, fwd m d (736 + 16 * x + 8 * w) = f x w

/-- The pattern loop's words: `h` at 40, the patterns' end at 56. -/
structure PW (m : MachineData) (h : Nat) (d : DataMem) : Prop where
  w40 : fwd m d 40 = BitVec.ofNat 64 h
  w56 : fwd m d 56 = patsP m + BitVec.ofNat 64 (1048 * patsN m)

/-- Block `h`'s head (24). -/
structure AtH (k : Nat) (m : MachineData) (h : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 24)
  rsi : st.data.regs.get64 .rsi = BitVec.ofNat 64 h
  r15 : st.data.regs.get64 .r15 = G m + BitVec.ofNat 64 736
  blk : Blk m h st
  base : Base m st

/-- Back from `memset` (30): `out` zero. -/
structure AtZ (k : Nat) (m : MachineData) (h : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 30)
  w40 : fwd m st.data.dmem 40 = BitVec.ofNat 64 h
  out : OutW m st.data.dmem fun _ _ => 0
  blk : Blk m h st
  base : Base m st

/-- Pattern `p`'s head (39): `out` the first `p` patterns' terms. -/
structure AtP (k : Nat) (m : MachineData) (h p : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 39)
  lt : p < patsN m
  rbx : st.data.regs.get64 .rbx = patA m p
  pw : PW m h st.data.dmem
  out : OutW m st.data.dmem (patAcc m h p)
  blk : Blk m h st
  base : Base m st

/-- The claim loop's words: the pattern at 64 and in RBX, its claims at 192 and in RDI, their count in R12, `h` in
RSI, the claims' count in R15. -/
structure CW (m : MachineData) (h p : Nat) (st : MachineState) : Prop where
  w64 : fwd m st.data.dmem 64 = patA m p
  w192 : fwd m st.data.dmem 192 = pcP m p
  r12 : st.data.regs.get64 .r12 = ptW m p 16
  r15 : st.data.regs.get64 .r15 = tw m 16

/-- Claim `r` of pattern `p` (52): `g` over the first `r` claims in R8 (high) and R10 (low). -/
structure AtC (k : Nat) (m : MachineData) (h p r : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 52)
  lt : p < patsN m
  rl : r < pcN m p
  rbx : st.data.regs.get64 .rbx = patA m p
  rdi : st.data.regs.get64 .rdi = pcP m p
  rsi : st.data.regs.get64 .rsi = BitVec.ofNat 64 h
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 r
  r8 : st.data.regs.get64 .r8 = (gAcc m p h r).extractLsb' 64 64
  r10 : st.data.regs.get64 .r10 = (gAcc m p h r).extractLsb' 0 64
  cw : CW m h p st
  pw : PW m h st.data.dmem
  out : OutW m st.data.dmem (patAcc m h p)
  blk : Blk m h st
  base : Base m st

/-- Back from claim `r`'s `field::mul` (81): its range holds `h`; the product in RDX:RAX, `g` over the first `r`
claims in R13 (high) and RBX (low). -/
structure AtF (k : Nat) (m : MachineData) (h p r : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 81)
  lt : p < patsN m
  rl : r < pcN m p
  hold : rLo m (cIdx m p r) ≤ h ∧ h < rHi m (cIdx m p r)
  rax : st.data.regs.get64 .rax = (mulF128 (tbl m) (aV m (cIdx m p r)) (gamV m (cIdx m p r) h)).extractLsb' 0 64
  rdx : st.data.regs.get64 .rdx = (mulF128 (tbl m) (aV m (cIdx m p r)) (gamV m (cIdx m p r) h)).extractLsb' 64 64
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 r
  r13 : st.data.regs.get64 .r13 = (gAcc m p h r).extractLsb' 64 64
  rbx : st.data.regs.get64 .rbx = (gAcc m p h r).extractLsb' 0 64
  cw : CW m h p st
  pw : PW m h st.data.dmem
  out : OutW m st.data.dmem (patAcc m h p)
  blk : Blk m h st
  base : Base m st

/-- The `g` test (96): `g` in R8 (high) and R10 (low). -/
structure AtG (k : Nat) (m : MachineData) (h p : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 96)
  lt : p < patsN m
  rbx : st.data.regs.get64 .rbx = patA m p
  r8 : st.data.regs.get64 .r8 = gHi m p h
  r10 : st.data.regs.get64 .r10 = gLo m p h
  pw : PW m h st.data.dmem
  out : OutW m st.data.dmem (patAcc m h p)
  blk : Blk m h st
  base : Base m st

/-- `out` within pattern `p`'s vector loop: chunks below `k` with its term. -/
def outV8 (m : MachineData) (h p k : Nat) (x w : Nat) : BitVec 64 :=
  if x < 8 * k then patAcc m h (p + 1) x w else patAcc m h p x w

/-- The vector loop's words: the splat of `g` at 224..256, the pointers `mul_unreduced` and `reduce` take, `128 k` in
R14, the pattern in RBX. -/
structure VW (m : MachineData) (h p k : Nat) (st : MachineState) : Prop where
  rbx : st.data.regs.get64 .rbx = patA m p
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (128 * k)
  r12 : st.data.regs.get64 .r12 = G m + BitVec.ofNat 64 608
  r13 : st.data.regs.get64 .r13 = G m + BitVec.ofNat 64 1760
  r15 : st.data.regs.get64 .r15 = G m + BitVec.ofNat 64 480
  splat : ∀ j < 4, fwd m st.data.dmem (224 + 8 * j) = if j % 2 = 0 then gLo m p h else gHi m p h

/-- Vector turn `k` (109): `g` nonzero. -/
structure AtV (k0 : Nat) (m : MachineData) (h p k : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k0 + 109)
  lt : p < patsN m
  kl : k < 8
  nz : gP m p h ≠ 0
  vw : VW m h p k st
  pw : PW m h st.data.dmem
  out : OutW m st.data.dmem (outV8 m h p k)
  blk : Blk m h st
  base : Base m st

/-- Turn `k`'s copy of `out`'s chunk (`cpO`): its words before the turn. -/
def CopyOk (m : MachineData) (h p k : Nat) (d : DataMem) : Prop :=
  ∀ w < 16, fwd m d (cpO w) = patAcc m h p (8 * k + w / 2) (w % 2)

/-- Back from turn `k`'s `mul_unreduced` (136): the unreduced products of `pi`'s chunk and `g` at 1760. -/
structure AtVM (k0 : Nat) (m : MachineData) (h p k : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k0 + 136)
  lt : p < patsN m
  kl : k < 8
  nz : gP m p h ≠ 0
  acc : ∀ e < 8, ∀ c < 2, ∀ q < 2,
    fwd m st.data.dmem (1760 + 64 * (e / 2) + 32 * c + 16 * (e % 2) + 8 * q) =
      (kar c (piW m p (8 * k + e) 0) (piW m p (8 * k + e) 1) (gLo m p h) (gHi m p h)).extractLsb' (64 * q) 64
  copy : CopyOk m h p k st.data.dmem
  vw : VW m h p k st
  pw : PW m h st.data.dmem
  out : OutW m st.data.dmem (outV8 m h p k)
  blk : Blk m h st
  base : Base m st

/-- Back from turn `k`'s `reduce` (139): the chunk's terms at 352. -/
structure AtVR (k0 : Nat) (m : MachineData) (h p k : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k0 + 139)
  lt : p < patsN m
  kl : k < 8
  nz : gP m p h ≠ 0
  res : ∀ e < 8, ∀ c < 2,
    fwd m st.data.dmem (352 + 16 * e + 8 * c) = mulE (piW m p (8 * k + e) 0) (piW m p (8 * k + e) 1) (gLo m p h)
      (gHi m p h) c
  copy : CopyOk m h p k st.data.dmem
  vw : VW m h p k st
  pw : PW m h st.data.dmem
  out : OutW m st.data.dmem (outV8 m h p k)
  blk : Blk m h st
  base : Base m st

/-- Past the patterns (158). -/
structure AtR0 (k : Nat) (m : MachineData) (h : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 158)
  w40 : fwd m st.data.dmem 40 = BitVec.ofNat 64 h
  out : OutW m st.data.dmem (ringAcc m h 0)
  blk : Blk m h st
  base : Base m st

/-- The ring loop's words: `h` at 40, `64 h` at 80, the rings' end at 112, `64 h + 64` at 120. -/
structure RW (m : MachineData) (h : Nat) (d : DataMem) : Prop where
  w40 : fwd m d 40 = BitVec.ofNat 64 h
  w80 : fwd m d 80 = BitVec.ofNat 64 (64 * h)
  w112 : fwd m d 112 = rvP m + BitVec.ofNat 64 (88 * ringsN m)
  w120 : fwd m d 120 = BitVec.ofNat 64 (64 * h + 64)

/-- Ring `i`'s head (174): R14 `h`, RDX the entry. -/
structure AtR (k : Nat) (m : MachineData) (h i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 174)
  lt : i < ringsN m
  rdx : st.data.regs.get64 .rdx = ringA m i
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 h
  rw : RW m h st.data.dmem
  out : OutW m st.data.dmem (ringAcc m h i)
  blk : Blk m h st
  base : Base m st

/-- Ring `i`'s nonempty part: `add_chunk`'s words (`start` at 56, the entry at 88, `eq_hi` at 144 / 184, `eq_lo` at
152 / 168, the slice at 160, its length at 176, the tables at 224 / 256), `min(rows, 16)` in R12. -/
structure RF (m : MachineData) (h i : Nat) (st : MachineState) : Prop where
  lt : i < ringsN m
  ne : loN m h i < hiN m h i
  w56 : fwd m st.data.dmem 56 = BitVec.ofNat 64 (startN m h i)
  w88 : fwd m st.data.dmem 88 = ringA m i
  w144 : fwd m st.data.dmem 144 = eqHiP m i
  w152 : fwd m st.data.dmem 152 = eqLoP m i
  w160 : fwd m st.data.dmem 160 = G m + BitVec.ofNat 64 (736 + 16 * (loN m h i - 64 * h))
  w168 : fwd m st.data.dmem 168 = rgW m i 16
  w176 : fwd m st.data.dmem 176 = BitVec.ofNat 64 (lenN m h i)
  w184 : fwd m st.data.dmem 184 = rgW m i 40
  w224 : fwd m st.data.dmem 224 = tabP m i
  w256 : fwd m st.data.dmem 256 = rgW m i 64
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (rowsN m i)
  rw : RW m h st.data.dmem

/-- The run from `done` (228): RAX `done`, R8 the part's length, R9 `|eq_lo|`; ring `i` added below `lo + done`. -/
structure AtD (k : Nat) (m : MachineData) (h i done : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 228)
  dl : done < lenN m h i
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 done
  r8 : st.data.regs.get64 .r8 = BitVec.ofNat 64 (lenN m h i)
  r9 : st.data.regs.get64 .r9 = rgW m i 16
  rf : RF m h i st
  out : OutW m st.data.dmem (ringTo m h i (loN m h i + done))
  blk : Blk m h st
  base : Base m st

/-- The run's words: its element `j` in RBX, its length in R13, its slice in R14, `done` plus it at 64,
`&eq_lo[(start + done) % bl]` at 192, `e_hi = eq_hi[(start + done) / bl]` at 288 (high) and 320 (low). -/
structure JW (m : MachineData) (h i done j : Nat) (st : MachineState) : Prop where
  dl : done < lenN m h i
  jl : j < runN m h i done
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 j
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (runN m h i done)
  r14 : st.data.regs.get64 .r14 = G m + BitVec.ofNat 64 (736 + 16 * (loN m h i - 64 * h + done))
  w64 : fwd m st.data.dmem 64 = BitVec.ofNat 64 (done + runN m h i done)
  w192 : fwd m st.data.dmem 192 =
    eqLoP m i + BitVec.ofNat 64 (16 * ((startN m h i + done) % eqLoN m i))
  w288 : fwd m st.data.dmem 288 =
    word m.dmem (eqHiP m i + BitVec.ofNat 64 (16 * ((startN m h i + done) / eqLoN m i) + 8))
  w320 : fwd m st.data.dmem 320 = word m.dmem (eqHiP m i + BitVec.ofNat 64 (16 * ((startN m h i + done) / eqLoN m i)))

/-- The run's element `j` (266): ring `i` added below `lo + done + j`. -/
structure AtJ (k : Nat) (m : MachineData) (h i done j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 266)
  jw : JW m h i done j st
  rf : RF m h i st
  out : OutW m st.data.dmem (ringTo m h i (loN m h i + done + j))
  blk : Blk m h st
  base : Base m st

/-- The product of element `j`: `mul(eq_lo[s % bl], eq_hi[s / bl])` at `s = start + done + j`. -/
def prodJ (m : MachineData) (h i done j : Nat) : V := prodR m i (startN m h i + done + j)

/-- Back from element `j`'s `field::mul` (276): the product in RDX:RAX, `16 j` in R15. -/
structure AtJM (k : Nat) (m : MachineData) (h i done j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 276)
  rax : st.data.regs.get64 .rax = (prodJ m h i done j).extractLsb' 0 64
  rdx : st.data.regs.get64 .rdx = (prodJ m h i done j).extractLsb' 64 64
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (16 * j)
  jw : JW m h i done j st
  rf : RF m h i st
  out : OutW m st.data.dmem (ringTo m h i (loN m h i + done + j))
  blk : Blk m h st
  base : Base m st

/-- `fold_row`'s byte `b` (284): the product at 1760, the first `b` bytes folded in RCX:RAX, table `b` in RDX. -/
structure AtB (k : Nat) (m : MachineData) (h i done j b : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 284)
  bl : b < rowsN m i
  rsi : st.data.regs.get64 .rsi = BitVec.ofNat 64 b
  rdx : st.data.regs.get64 .rdx = tabP m i + BitVec.ofNat 64 (4096 * b)
  rax : st.data.regs.get64 .rax = foldP m i (prodJ m h i done j) b 0
  rcx : st.data.regs.get64 .rcx = foldP m i (prodJ m h i done j) b 1
  p0 : fwd m st.data.dmem 1760 = (prodJ m h i done j).extractLsb' 0 64
  p1 : fwd m st.data.dmem 1768 = (prodJ m h i done j).extractLsb' 64 64
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (16 * j)
  jw : JW m h i done j st
  rf : RF m h i st
  out : OutW m st.data.dmem (ringTo m h i (loN m h i + done + j))
  blk : Blk m h st
  base : Base m st

/-- The `out` update of element `j` (297): its weight in RCX:RAX. -/
structure AtO (k : Nat) (m : MachineData) (h i done j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 297)
  rax : st.data.regs.get64 .rax = ringT m i (startN m h i + done + j) 0
  rcx : st.data.regs.get64 .rcx = ringT m i (startN m h i + done + j) 1
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (16 * j)
  jw : JW m h i done j st
  rf : RF m h i st
  out : OutW m st.data.dmem (ringTo m h i (loN m h i + done + j))
  blk : Blk m h st
  base : Base m st

/-- The copy-out (316): `out` block `h`, R14 `h`. -/
structure AtE (k : Nat) (m : MachineData) (h : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 316)
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 h
  w40 : fwd m st.data.dmem 40 = BitVec.ofNat 64 h
  out : OutW m st.data.dmem (liftW m h)
  blk : Blk m h st
  base : Base m st

/-- Back from the first `memcpy` (327): block `h` at 1760, R12 its address, R14 the output's block, RBX `h + 1`. -/
structure AtC1 (k : Nat) (m : MachineData) (h : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 327)
  scr : ∀ x < 64, ∀ w < 2, fwd m st.data.dmem (1760 + 16 * x + 8 * w) = liftW m h x w
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (h + 1)
  r12 : st.data.regs.get64 .r12 = G m + BitVec.ofNat 64 1760
  r14 : st.data.regs.get64 .r14 = outV m h
  r15 : st.data.regs.get64 .r15 = G m + BitVec.ofNat 64 736
  blk : Blk m h st
  base : Base m st

/-- Back from the second `memcpy` (331): blocks `s..h + 1` stored. -/
structure AtC2 (k : Nat) (m : MachineData) (h : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 331)
  ge : sOf m ≤ h
  lt : h < eOf m
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (h + 1)
  r15 : st.data.regs.get64 .r15 = G m + BitVec.ofNat 64 736
  frame : SameOutside m.dmem st.data.dmem (Fr m (h + 1))
  done : Prog m st.data.dmem (h + 1)
  base : Base m st

/-- The exit (334): every block stored (the frame's constants unwritten if the range is empty). -/
structure EX (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 334)
  rsp : rspOf st.data = G m + BitVec.ofNat 64 32
  rbp : st.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40
  cf : CallFrame m (SA m) (svWs m) st.data
  frame : SameOutside m.dmem st.data.dmem (Fr m (eOf m))
  done : Prog m st.data.dmem (eOf m)

end

end

end X86.Pilot.LiftModel
