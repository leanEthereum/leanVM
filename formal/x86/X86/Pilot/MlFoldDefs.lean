module

public import X86.Pilot.MlFoldWalks
public import X86.Pilot.MallocKit
public import X86.Pilot.ImageFacts
public import X86.Pilot.RustAlloc

/-!
# `multilinear::fold`: the contract and the cuts' facts

`fold(table, width, challenge)`: `out` in RDI, `table` (`n` elements of 16 bytes) in RSI and RDX, `width` in RCX,
the challenge `t = (t0, t1)` in R8 and R9. The result is `Vec { cap: n / 2, ptr, len: (n / (2 width)) width }`,
element `q` of pair `p = q / width` at `j = q % width` being `lo + t (lo + hi)` for `lo = table[2 width p + j]` and
`hi = table[2 width p + width + j]` (`foldE`). The frame `B` is 144 bytes below the return address (`MallocKit.R`),
`malloc`'s window below it (`Stk 144`).

This is the contract of `fold` before the verification-stabilized build, not of its present code: that code has a
frame of 168 bytes, calls `malloc` with the stack at 176 below the return address (outside `Stk 144`) and multiplies
through `lanes::x86::mul` (its table `FieldMul.tableAddr`), not `G_SPILL` of the constant pool. `X86.Auto.MlFDefs`
restates the contract for the present code (`Stk 176`, `mul`'s table). No theorem here proves the present code
(`SweepDRdProgram` takes this contract as a hypothesis false of it).
-/

namespace X86.Pilot.MlFold

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.LayerMulAdd (mulP pxor tV)

@[expose] public section

def outOf (m : MachineData) : BitVec 64 := reg m .rdi
def tabOf (m : MachineData) : BitVec 64 := reg m .rsi
def nOf (m : MachineData) : Nat := (reg m .rdx).toNat
def wOf (m : MachineData) : Nat := (reg m .rcx).toNat
def t0Of (m : MachineData) : BitVec 64 := reg m .r8
def t1Of (m : MachineData) : BitVec 64 := reg m .r9
/-- The capacity, `n / 2`. -/
def capOf (m : MachineData) : Nat := nOf m / 2
/-- The pairs of rows, `n / (2 width)`. -/
def pairsOf (m : MachineData) : Nat := nOf m / (2 * wOf m)
/-- The length, a row per pair. -/
def lenOf (m : MachineData) : Nat := pairsOf m * wOf m

/-- Word `h` of `table[i]` at the entry. -/
def tabW (m : MachineData) (i h : Nat) : BitVec 64 := word m.dmem (tabOf m + BitVec.ofNat 64 (16 * i + 8 * h))

/-- `interp(lo, hi, t) = lo + t (lo + hi)`. -/
def interp (t0 t1 l0 l1 h0 h1 : BitVec 64) : BitVec 64 × BitVec 64 :=
  pxor (l0, l1) (mulP t0 t1 (l0 ^^^ h0) (l1 ^^^ h1))

/-- `lo`'s index for output element `q`. -/
def loIx (m : MachineData) (q : Nat) : Nat := 2 * wOf m * (q / wOf m) + q % wOf m

/-- Output element `q`. -/
def foldE (m : MachineData) (q : Nat) : BitVec 64 × BitVec 64 :=
  interp (t0Of m) (t1Of m) (tabW m (loIx m q) 0) (tabW m (loIx m q) 1) (tabW m (loIx m q + wOf m) 0)
    (tabW m (loIx m q + wOf m) 1)

/-- The frame: the callee's return slot, the vector at 8, `width` at 32, `out` at 40, `32 width` at 48, the saves
from 96, the return address at 144. -/
def B (m : MachineData) : BitVec 64 := R 144 m

/-- The caller's words in the frame: `width`, `out`, the saves, the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(32, reg m .rcx), (40, reg m .rdi), (96, reg m .rbx), (104, reg m .r12), (112, reg m .r13), (120, reg m .r14),
    (128, reg m .r15), (136, reg m .rbp), (144, word m.dmem (rspOf m))]

/-- Output elements below `c` written. -/
def Done (m : MachineData) (blk : BitVec 64) (d : DataMem) (c : Nat) : Prop :=
  ∀ q < c, word d (blk + BitVec.ofNat 64 (16 * q)) = (foldE m q).1 ∧
    word d (blk + BitVec.ofNat 64 (16 * q + 8)) = (foldE m q).2

/-- A 64-bit word in the low lane of a vector register. -/
def l4 (a : BitVec 64) : BitVec 512 :=
  ((BitVec.ofNat 64 0 ++ BitVec.ofNat 64 0) ++ (BitVec.ofNat 64 0 ++ a)).zeroExtend 512
/-- XMM5: the challenge. -/
def c5Val (m : MachineData) : BitVec 512 := VBin.apply (.unpack 64 false) .W128 (l4 (t0Of m)) (l4 (t1Of m))
/-- XMM6: `(t0 + t1, t1)`. -/
def c6Val (m : MachineData) : BitVec 512 := VBin.apply .xor .W128 (c5Val m) (l4 (t1Of m))

section
variable [AllocModel]

/-- The block: born in the function when the capacity is positive, else the dangling `8`. -/
structure Heap (m : MachineData) (blk : BitVec 64) (d : MachineData) : Prop where
  h0 : capOf m = 0 → blk = BitVec.ofNat 64 8 ∧ Same m.dmem d.dmem
  h1 : capOf m ≠ 0 → blk ≠ 0 ∧ blk.toNat % 16 = 0 ∧ Fresh m.dmem d.dmem blk (16 * capOf m) ∧
    Adds m.dmem d.dmem blk (16 * capOf m)

/-- `Heap`, and every byte outside the block, the registry and the stack as at the entry. -/
structure Body (m : MachineData) (blk : BitVec 64) (d : MachineData) : Prop where
  heap : Heap m blk d
  frame : SameOutside m.dmem d.dmem (fun q => InRange blk (16 * capOf m) q ∨ InRange base size q ∨
    InRange (W 144 m) (stack + 144) q)

variable [XHostV]

/-- `G_SPILL` in the constant pool. -/
def T : BitVec 64 := (Labels.label tL).toBitVec

/-- The precondition: the stack `malloc` and the frame use (`Stk 144`); the loaded image; `width` positive and
`32 width` a size; the table (`16 n < 2 ^ 63`, as a slice) and `out`'s 24 bytes data memory, not wrapping, apart from
the stack, the registry and each other; `G_SPILL` not wrapping, 16-byte aligned, apart from the stack and the
registry. -/
structure Pre (m : MachineData) : Prop where
  stk : Stk 144 m
  img : X86.Code.ImageLoaded m
  w1 : 1 ≤ wOf m
  wLt : 32 * wOf m < 2 ^ 64
  nLt : 16 * nOf m < 2 ^ 63
  tMap : Mapped m.dmem (tabOf m) (16 * nOf m)
  tNw : NoWrap (tabOf m) (16 * nOf m)
  tW : Apart (tabOf m) (16 * nOf m) (W 144 m) (stack + 152)
  tG : Apart (tabOf m) (16 * nOf m) base size
  oMap : Mapped m.dmem (outOf m) 24
  oNw : NoWrap (outOf m) 24
  oW : Apart (outOf m) 24 (W 144 m) (stack + 152)
  oG : Apart (outOf m) 24 base size
  ot : Apart (outOf m) 24 (tabOf m) (16 * nOf m)
  gNw : NoWrap T 16
  gAl : T.toNat % 16 = 0
  gW : Apart T 16 (W 144 m) (stack + 152)
  gG : Apart T 16 base size

/-- The postcondition: `out` is `Vec { cap: n / 2, ptr, len }`, `ptr` the dangling `8` with the registry unchanged
when the capacity is zero, else a fresh 16-byte aligned block of `16 cap` bytes in the registry; its first `len`
elements `foldE`; every byte outside `out`, the block, the registry and the stack below the return address as it
was; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  word m'.dmem (outOf m) = BitVec.ofNat 64 (capOf m) ∧
    word m'.dmem (outOf m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (lenOf m) ∧
    Heap m (word m'.dmem (outOf m + BitVec.ofNat 64 8)) m' ∧
    Done m (word m'.dmem (outOf m + BitVec.ofNat 64 8)) m'.dmem (lenOf m) ∧
    SameOutside m.dmem m'.dmem (fun q => InRange (outOf m) 24 q ∨
      InRange (word m'.dmem (outOf m + BitVec.ofNat 64 8)) (16 * capOf m) q ∨ InRange base size q ∨
      InRange (W 144 m) (stack + 144) q) ∧ Saved m m'

/-- At 29: the block's pointer in R8, the capacity in R11. -/
structure At29 (k : Nat) (m : MachineData) (blk : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 29)
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  r8 : reg st.data .r8 = blk
  r11 : reg st.data .r11 = BitVec.ofNat 64 (capOf m)
  rcx : reg st.data .rcx = reg m .rcx
  r12 : reg st.data .r12 = reg m .rsi
  r13 : reg st.data .r13 = reg m .r8
  rbp : reg st.data .rbp = reg m .r9
  r15 : reg st.data .r15 = reg m .rdx
  cf : CallFrame m (B m) (ws m) st.data
  body : Body m blk st.data

/-- The vector's words in the frame: capacity, pointer, length. -/
def VecAt (m : MachineData) (blk : BitVec 64) (len : Nat) (d : MachineData) : Prop :=
  WordsAt d.dmem (B m) [(8, BitVec.ofNat 64 (capOf m)), (16, blk), (24, BitVec.ofNat 64 len)]

/-- At 48, after the `DIV`: the remainder of `n` by `2 width` in RDX. -/
structure At48 (k : Nat) (m : MachineData) (blk : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 48)
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  r8 : reg st.data .r8 = blk
  r11 : reg st.data .r11 = BitVec.ofNat 64 (capOf m)
  rcx : reg st.data .rcx = reg m .rcx
  r12 : reg st.data .r12 = reg m .rsi
  r13 : reg st.data .r13 = reg m .r8
  rbp : reg st.data .rbp = reg m .r9
  r15 : reg st.data .r15 = reg m .rdx
  rdx : reg st.data .rdx = BitVec.ofNat 64 (nOf m % (2 * wOf m))
  r14 : reg st.data .r14 = BitVec.ofNat 64 (2 * wOf m)
  cf : CallFrame m (B m) (ws m) st.data
  vec : VecAt m blk 0 st.data
  body : Body m blk st.data

/-- At 52, every pair done. -/
structure AtR (k : Nat) (m : MachineData) (blk : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 52)
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  cf : CallFrame m (B m) (ws m) st.data
  vec : VecAt m blk (lenOf m) st.data
  done : Done m blk st.data.dmem (lenOf m)
  body : Body m blk st.data

/-- The registers both loops keep. -/
structure Loop (m : MachineData) (blk : BitVec 64) (p : Nat) (d : MachineData) : Prop where
  lt : p < pairsOf m
  r12 : reg d .r12 = tabOf m + BitVec.ofNat 64 (32 * wOf m * p)
  r13 : reg d .r13 = tabOf m + BitVec.ofNat 64 (32 * wOf m * p + 16 * wOf m)
  r11 : reg d .r11 = BitVec.ofNat 64 (capOf m)
  rcx : reg d .rcx = reg m .rcx
  rsi : reg d .rsi = BitVec.ofNat 64 (p * wOf m)
  rbx : reg d .rbx = -reg m .rcx
  v5 : d.zmms.get512 .mm5 = c5Val m
  v6 : d.zmms.get512 .mm6 = c6Val m
  v7 : d.zmms.get512 .mm7 = LayerMulAdd.tVal
  rsp : rspOf d = B m + BitVec.ofNat 64 8
  w48 : word d.dmem (B m + BitVec.ofNat 64 48) = BitVec.ofNat 64 (32 * wOf m)

/-- At 93, pairs `0..p` done. -/
structure OH (k : Nat) (m : MachineData) (blk : BitVec 64) (p : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 93)
  lp : Loop m blk p st.data
  r8 : reg st.data .r8 = blk
  r14 : reg st.data .r14 = BitVec.ofNat 64 (2 * wOf m)
  r15 : reg st.data .r15 = BitVec.ofNat 64 ((pairsOf m - p) * (2 * wOf m))
  cf : CallFrame m (B m) (ws m) st.data
  vec : VecAt m blk (p * wOf m) st.data
  done : Done m blk st.data.dmem (p * wOf m)
  body : Body m blk st.data

/-- At 109, pair `p`'s first `j` elements done. -/
structure IH (k : Nat) (m : MachineData) (blk : BitVec 64) (p j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 109)
  lp : Loop m blk p st.data
  jlt : j < wOf m
  rax : reg st.data .rax = blk + BitVec.ofNat 64 (16 * (p * wOf m))
  rdx : reg st.data .rdx = BitVec.ofNat 64 (8 + 16 * j)
  rdi : reg st.data .rdi = 0 - BitVec.ofNat 64 j
  rbp : reg st.data .rbp = BitVec.ofNat 64 (2 * wOf m)
  r14 : reg st.data .r14 = blk
  r15 : reg st.data .r15 = BitVec.ofNat 64 ((pairsOf m - p) * (2 * wOf m))
  cf : CallFrame m (B m) (ws m) st.data
  vec : VecAt m blk (p * wOf m) st.data
  done : Done m blk st.data.dmem (p * wOf m + j)
  body : Body m blk st.data

end

end

end X86.Pilot.MlFold
