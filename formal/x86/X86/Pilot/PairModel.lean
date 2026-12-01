module

public import X86.Pilot.PairWalks
public import X86.Pilot.LayerMulAdd
public import X86.Pilot.MulUnreduced
public import X86.Pilot.AccReduce
public import X86.Pilot.Along
public import X86.Pilot.Memcpy

/-!
# `keccak_gkr::table::Summand::pair`: the model and the contract

The Rust (`Summand::pair`): for `lane < 25` and `z` in `0, 8, .., 56`, with `a = 64 lane`, `b = along(a, 1)`,
`c = along(a, 2)`, the eight values from `+ z`: `x = [lb, lb + hb]`, `y = [lc, lc + hc]`, `constant = [C[a..],
0]`, and `acc[k] += (w * x[k] + constant[k]).mul_unreduced(y[k])`; the result is `acc.map(Acc8::sum)`.

`term k t e c q` is turn `t = 8 lane + z / 8`'s contribution to accumulator `k`'s word `(e, c, q)` (element `e`,
coefficient `c`, half `q`), `kar` of the reduced product plus the constant by `y`; `accAt n` is the XOR of the first
`n` turns' contributions; `outV k c` is `Acc8::sum`'s coefficient `c` of value `k`.
-/

namespace X86.Pilot.PairModel

open X86.Sym X86.Code.F.Pair_5591b055 X86.Pilot.PairWalks
open X86.Pilot.LayerMulAdd (mulE)
open X86.Pilot.MulUnreduced (kar)
open X86.Pilot.Along (along)
open X86.Pilot.ReduceMap (red64)
open X86.Pilot.VecLanes (G0 G1)

@[expose] public section

/-- The XOR of `f i` for `i < n`. -/
def xs : Nat → (Nat → BitVec 64) → BitVec 64
  | 0, _ => 0
  | n + 1, f => xs n f ^^^ f n

/-- Word `h` of element `i` of an `F128` slice at `P`. -/
def elW (d : DataMem) (P : BitVec 64) (i h : Nat) : BitVec 64 := word d (P + BitVec.ofNat 64 (16 * i + 8 * h))

def outP (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
def selfP (m : MachineData) : BitVec 64 := m.regs.get64 .rsi
def lowP (m : MachineData) : BitVec 64 := m.regs.get64 .rdx
def highP (m : MachineData) : BitVec 64 := m.regs.get64 .rcx
def highN (m : MachineData) : Nat := (m.regs.get64 .r8).toNat
def wP (m : MachineData) : BitVec 64 := word m.dmem (selfP m)
def wN (m : MachineData) : Nat := (word m.dmem (selfP m + BitVec.ofNat 64 8)).toNat
def cP (m : MachineData) : BitVec 64 := selfP m + BitVec.ofNat 64 16

/-- Turn `t`'s positions: `a + z`, `b + z`, `c + z` for `lane = t / 8`, `z = 8 (t % 8)`. -/
def posA (t : Nat) : Nat := 64 * (t / 8) + 8 * (t % 8)
def posB (t : Nat) : Nat := along (64 * (t / 8)) 1 + 8 * (t % 8)
def posC (t : Nat) : Nat := along (64 * (t / 8)) 2 + 8 * (t % 8)

/-- `x[k]`'s element `e`, word `h`: `lb`, or `lb + hb`. -/
def xW (m : MachineData) (k t e h : Nat) : BitVec 64 :=
  elW m.dmem (lowP m) (posB t + e) h ^^^ (if k = 0 then 0 else elW m.dmem (highP m) (posB t + e) h)
/-- `y[k]`'s element `e`, word `h`: `lc`, or `lc + hc`. -/
def yW (m : MachineData) (k t e h : Nat) : BitVec 64 :=
  elW m.dmem (lowP m) (posC t + e) h ^^^ (if k = 0 then 0 else elW m.dmem (highP m) (posC t + e) h)
/-- `w * x[k] + constant[k]`, element `e`, coefficient `cc`. -/
def bW (m : MachineData) (k t e cc : Nat) : BitVec 64 :=
  mulE (elW m.dmem (wP m) (posA t + e) 0) (elW m.dmem (wP m) (posA t + e) 1) (xW m k t e 0) (xW m k t e 1) cc ^^^
    (if k = 0 then elW m.dmem (cP m) (posA t + e) cc else 0)

/-- Turn `t`'s contribution to accumulator `k`'s word `(e, c, q)`. -/
def term (m : MachineData) (k t e c q : Nat) : BitVec 64 :=
  (kar c (bW m k t e 0) (bW m k t e 1) (yW m k t e 0) (yW m k t e 1)).extractLsb' (64 * q) 64

/-- Accumulator `k`'s word `(e, c, q)` after `n` turns. -/
def accAt (m : MachineData) (n k e c q : Nat) : BitVec 64 := xs n fun t => term m k t e c q

/-- `Acc8::sum`'s coefficient `c` of value `k`. -/
def outV (m : MachineData) (k c : Nat) : BitVec 64 :=
  red64 (xs 8 fun e => accAt m 200 k e c 0) (xs 8 fun e => accAt m 200 k e c 1)

/-- Word `(e, c, q)`'s offset in an accumulator (`MulUnreduced.Post`, `AccReduce.accW`). -/
def accOff (e c q : Nat) : Nat := 64 * (e / 2) + 32 * c + 16 * (e % 2) + 8 * q

/-- The pushes' base, the aligned frame (region 0 of the walks, 2304 bytes). -/
def SA (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 48
def G (m : MachineData) : BitVec 64 := (SA m &&& BitVec.ofNat 64 18446744073709551584) - BitVec.ofNat 64 2304

section
variable [XHostV]

/-- `G_SPILL`, `Acc8::reduce`'s table. -/
def T : BitVec 64 := AccReduce.T

/-- The precondition: the frame and the pushes below RSP; `self`'s header, `weights`, `constant`, `low` (`BITS`
values) and `high` (at least `BITS`) readable, apart from the frame and the pushes; the output apart from the frame
and the pushes; `G_SPILL`'s words; DF clear. The bounds are the binary's traps' (the Rust slices `BITS` values). -/
structure Pre (m : MachineData) : Prop where
  kLo : 2400 ≤ (rspOf m).toNat
  kMap : Mapped m.dmem (G m) 2400
  kNw : NoWrap (G m) 2400
  sMap : Mapped m.dmem (selfP m) 16
  sNw : NoWrap (selfP m) 16
  wLo : 1600 ≤ wN m
  wMap : Mapped m.dmem (wP m) (16 * 1600)
  wNw : NoWrap (wP m) (16 * 1600)
  cMap : Mapped m.dmem (cP m) (16 * 1600)
  cNw : NoWrap (cP m) (16 * 1600)
  lMap : Mapped m.dmem (lowP m) (16 * 1600)
  lNw : NoWrap (lowP m) (16 * 1600)
  hLo : 1600 ≤ highN m
  hMap : Mapped m.dmem (highP m) (16 * 1600)
  hNw : NoWrap (highP m) (16 * 1600)
  oMap : Mapped m.dmem (outP m) 32
  oNw : NoWrap (outP m) 32
  tMap : Mapped m.dmem T 16
  tNw : NoWrap T 16
  t0 : word m.dmem T = BitVec.ofNat 64 G0
  t1 : word m.dmem (T + BitVec.ofNat 64 8) = BitVec.ofNat 64 G1
  sK : Apart (selfP m) 16 (G m) 2400
  wK : Apart (wP m) (16 * 1600) (G m) 2400
  cK : Apart (cP m) (16 * 1600) (G m) 2400
  lK : Apart (lowP m) (16 * 1600) (G m) 2400
  hK : Apart (highP m) (16 * 1600) (G m) 2400
  oK : Apart (outP m) 32 (G m) 2400
  tK : Apart T 16 (G m) 2400
  df : m.df = false

/-- The postcondition: the two values, `Acc8::sum` of each accumulator; every byte but the output's, the frame's and
the pushes' as it was; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  (∀ k < 2, ∀ c < 2, word m'.dmem (outP m + BitVec.ofNat 64 (16 * k + 8 * c)) = outV m k c) ∧
    SameOutside m.dmem m'.dmem (fun p => InRange (outP m) 32 p ∨ InRange (G m) 2400 p) ∧ Saved m m'

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-- What every point inside the frame keeps: the pushes, RBP, the argument words, the callee-saved registers the
walks do not use, DF, the inputs' bytes (apart from the frame), the frame's mapping. -/
structure Fix (m : MachineData) (st : MachineState) : Prop where
  rbp : st.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40
  pushes : ∀ o < 48, o % 8 = 0 → word st.data.dmem (SA m + BitVec.ofNat 64 o) =
    [m.regs.get64 .rbx, m.regs.get64 .r12, m.regs.get64 .r13, m.regs.get64 .r14, m.regs.get64 .r15,
      m.regs.get64 .rbp].getD (o / 8) 0
  ret : word st.data.dmem (rspOf m) = word m.dmem (rspOf m)
  aOut : word st.data.dmem (G m + BitVec.ofNat 64 80) = outP m
  aW : word st.data.dmem (G m + BitVec.ofNat 64 96) = wP m
  aC : word st.data.dmem (G m + BitVec.ofNat 64 104) = cP m
  aH : word st.data.dmem (G m + BitVec.ofNat 64 112) = highP m
  aHN : word st.data.dmem (G m + BitVec.ofNat 64 120) = m.regs.get64 .r8
  aL : word st.data.dmem (G m + BitVec.ofNat 64 128) = lowP m
  aWN : word st.data.dmem (G m + BitVec.ofNat 64 136) = word m.dmem (selfP m + BitVec.ofNat 64 8)
  frame : SameOutside m.dmem st.data.dmem (fun p => InRange (G m) 2400 p)
  kept : Kept m.dmem st.data.dmem
  df : st.data.df = m.df

/-- The accumulators after `n` turns, accumulator `k` at `992 + 256 k`. -/
def AccD (m : MachineData) (d : DataMem) (n : Nat) : Prop :=
  ∀ k < 2, ∀ e < 8, ∀ c < 2, ∀ q < 2,
    word d (G m + BitVec.ofNat 64 (992 + 256 * k + accOff e c q)) = accAt m n k e c q

/-- The lane loop's head (directive 41): lanes below `l` done. -/
structure OH (kk : Nat) (m : MachineData) (l : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (kk + 41)
  lt : l < 25
  fix : Fix m st
  rsp : rspOf st.data = G m + BitVec.ofNat 64 64
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 l
  r14 : st.data.regs.get64 .r14 = m.regs.get64 .r8
  r15 : st.data.regs.get64 .r15 = highP m
  acc : AccD m st.data.dmem (8 * l)

/-- The `z` loop's head (directive 60): turn `t = 8 l + zi` next. -/
structure MH (kk : Nat) (m : MachineData) (t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (kk + 60)
  lt : t < 200
  fix : Fix m st
  rsp : rspOf st.data = G m + BitVec.ofNat 64 64
  r8 : st.data.regs.get64 .r8 = G m + BitVec.ofNat 64 1632
  r9 : st.data.regs.get64 .r9 = BitVec.ofNat 64 (8 - t % 8)
  r10 : st.data.regs.get64 .r10 = BitVec.ofNat 64 (8 * (t % 8))
  r14 : st.data.regs.get64 .r14 = m.regs.get64 .r8
  r15 : st.data.regs.get64 .r15 = highP m
  lane : word st.data.dmem (G m + BitVec.ofNat 64 88) = BitVec.ofNat 64 (t / 8 + 1)
  wA : word st.data.dmem (G m + BitVec.ofNat 64 160) = BitVec.ofNat 64 (64 * (t / 8))
  wB : word st.data.dmem (G m + BitVec.ofNat 64 152) = BitVec.ofNat 64 (along (64 * (t / 8)) 1)
  wC : word st.data.dmem (G m + BitVec.ofNat 64 144) = BitVec.ofNat 64 (along (64 * (t / 8)) 2)
  acc : AccD m st.data.dmem t

/-- The turn's blocks in the frame (after directive 60's walk): `x`, `y`, the constant and zeros, the weights'
pointer, the counters. -/
structure Blocks (m : MachineData) (t : Nat) (d : DataMem) : Prop where
  x : ∀ k < 2, ∀ e < 8, ∀ h < 2, word d (G m + BitVec.ofNat 64 (352 + 128 * k + 16 * e + 8 * h)) = xW m k t e h
  y : ∀ k < 2, ∀ e < 8, ∀ h < 2, word d (G m + BitVec.ofNat 64 (608 + 128 * k + 16 * e + 8 * h)) = yW m k t e h
  c : ∀ e < 8, ∀ h < 2, word d (G m + BitVec.ofNat 64 (1504 + 16 * e + 8 * h)) = elW m.dmem (cP m) (posA t + e) h
  z : ∀ e < 8, ∀ h < 2, word d (G m + BitVec.ofNat 64 (1632 + 16 * e + 8 * h)) = 0
  wp : word d (G m + BitVec.ofNat 64 184) = wP m + BitVec.ofNat 64 (16 * posA t)
  nz : word d (G m + BitVec.ofNat 64 168) = BitVec.ofNat 64 (8 * (t % 8) + 8)
  nl : word d (G m + BitVec.ofNat 64 176) = BitVec.ofNat 64 (7 - t % 8)

/-- The `k` loop's head (directive 154): accumulator `k` of turn `t` next. -/
structure KH (kk : Nat) (m : MachineData) (t k : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (kk + 154)
  lt : t < 200
  k2 : k < 2
  fix : Fix m st
  rsp : rspOf st.data = G m + BitVec.ofNat 64 64
  flag : (st.data.regs.get64 .rax).toNat % 2 = (if k = 0 then 1 else 0)
  rdx : st.data.regs.get64 .rdx = G m + BitVec.ofNat 64 (352 + 128 * k)
  r12 : st.data.regs.get64 .r12 = G m + BitVec.ofNat 64 (608 + 128 * k)
  r13 : st.data.regs.get64 .r13 = G m + BitVec.ofNat 64 (992 + 256 * k)
  r14 : st.data.regs.get64 .r14 = G m + BitVec.ofNat 64 (1504 + 128 * k)
  r8 : st.data.regs.get64 .r8 = G m + BitVec.ofNat 64 1632
  blocks : Blocks m t st.data.dmem
  lane : word st.data.dmem (G m + BitVec.ofNat 64 88) = BitVec.ofNat 64 (t / 8 + 1)
  wA : word st.data.dmem (G m + BitVec.ofNat 64 160) = BitVec.ofNat 64 (64 * (t / 8))
  wB : word st.data.dmem (G m + BitVec.ofNat 64 152) = BitVec.ofNat 64 (along (64 * (t / 8)) 1)
  wC : word st.data.dmem (G m + BitVec.ofNat 64 144) = BitVec.ofNat 64 (along (64 * (t / 8)) 2)
  acc : ∀ k' < 2, ∀ e < 8, ∀ c < 2, ∀ q < 2,
    word st.data.dmem (G m + BitVec.ofNat 64 (992 + 256 * k' + accOff e c q)) =
      accAt m (if k' < k then t + 1 else t) k' e c q

end

end

end X86.Pilot.PairModel
