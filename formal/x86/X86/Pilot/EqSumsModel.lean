module

public import X86.Pilot.EqSumsIns
public import X86.Pilot.EqSumsWalks
public import X86.Pilot.EqTabModel
public import X86.Pilot.MallocKit
public import X86.Pilot.EqTableSerialLanes

/-!
# `multilinear::eq_sums`: the model and the contract

`eq_sums(point, columns)` (`crates/stable_prover/primitives/src/multilinear.rs`), LTO passing the output `Vec` in
RDI, `point` in RSI:RDX, `columns` (a slice of `&[F64]` headers) in RCX:R8: `SplitEq::new(point)` (`lo = eq_table(
point[..lo_bits])`, `hi = eq_table(point[lo_bits..])`, `lo_bits = min(n, 10)`), `rows = hi.len()` below 8192 points
else 1, then `parallel::fold_reduce(hi.len() / rows, ..)` inlined: `blocks = min(n_tasks, 128)` output slots
(`malloc(24 blocks)`), `dispatch(blocks, New_call_39, ..)` (each block's sums in a fresh vector), then the sum
vector (`malloc(16 cols)`, zeroed by `memset`), each block's vector XORed in and freed, the slots, `hi` and `lo`
freed. With no column the sums' vector is dangling (8, no `malloc`) and the blocks' empty vectors are skipped,
not freed.

The model `sumV m t` is the XOR over the blocks of the task's sums (`Ins.slotV`) over the entry's inputs (`insE`):
`lo`, `hi` as `EqTab.eqTab` gives them, the columns' words.

The precondition fixes the stack (`Stk (fr D)`: the frame, `eq_table`'s window for 48 variables with `D` for
`dispatch`'s frames, which also covers `dispatch`'s window over the task's stack), `n ≤ 58`, the inputs mapped and
apart from the stack and the registry, the output's 24 bytes apart from those, the reduction tables (`eq_table`'s
three, `field::mul`'s), the labels the binary loads by `movl` below `2 ^ 32`. Any number of columns, any of them
empty.
-/

namespace X86.Pilot.EqSums

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.EqTableSerial (El TblAt toV)
open X86.Pilot.NC39Model (xv xs)
open X86.Pilot.VecLanes (G0 G1)

@[expose] public section

/-! ## The arguments -/

def outOf (m : MachineData) : BitVec 64 := reg m .rdi
def pP (m : MachineData) : BitVec 64 := reg m .rsi
def nOf (m : MachineData) : Nat := (reg m .rdx).toNat
def cP (m : MachineData) : BitVec 64 := reg m .rcx
def cN (m : MachineData) : Nat := (reg m .r8).toNat

/-- `lo_bits` and the high table's variables. -/
def lb (m : MachineData) : Nat := min (nOf m) 10
def nh (m : MachineData) : Nat := nOf m - lb m

/-- The point's coordinates. -/
def rV (m : MachineData) (k : Nat) : El :=
  (word m.dmem (pP m + BitVec.ofNat 64 (16 * k)), word m.dmem (pP m + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 8))

/-- `lo` and `hi`: `eq_table` of the point's low and high coordinates. -/
def loT (m : MachineData) : Nat → El := EqTab.eqTab (rV m) (lb m)
def hiT (m : MachineData) : Nat → El := EqTab.eqTab (fun k => rV m (k + lb m)) (nh m)

/-- Column `t`: its pointer, its length, its words. -/
def colP (m : MachineData) (t : Nat) : BitVec 64 := word m.dmem (cP m + BitVec.ofNat 64 (16 * t))
def colL (m : MachineData) (t : Nat) : Nat := (word m.dmem (cP m + BitVec.ofNat 64 (16 * t + 8))).toNat
def colW (m : MachineData) (t j : Nat) : BitVec 64 := word m.dmem (colP m t + BitVec.ofNat 64 (8 * j))

/-- `rows`, `n_tasks = hi.len() / rows`, `blocks = min(n_tasks, 128)`. -/
def rows (m : MachineData) : Nat := if 2 ^ nh m * 2 ^ lb m < 8192 then 2 ^ nh m else 1
def nT (m : MachineData) : Nat := 2 ^ nh m / rows m
def bk (m : MachineData) : Nat := min (nT m) 128

/-- The reduction table `G_SPILL` as `field::mul` loads it. -/
def gT : V := BitVec.ofNat 64 G1 ++ BitVec.ofNat 64 G0

/-- **The inputs the tasks read**, over the entry. -/
def insE (m : MachineData) : Ins where
  nt := BitVec.ofNat 64 (nT m)
  bk := BitVec.ofNat 64 (bk m)
  rows := BitVec.ofNat 64 (rows m)
  hiL := BitVec.ofNat 64 (2 ^ nh m)
  lbS := lb m
  colL := cN m
  nA := cN m
  clt := colL m
  cwd := colW m
  loL := 2 ^ lb m
  loW j e := if e = 0 then (loT m j).1 else (loT m j).2
  hiV h := toV (hiT m h)
  tb := gT

/-- **The model**: column `t`'s sum, the XOR over the blocks of their sums. -/
def sumV (m : MachineData) (t : Nat) : V := xv (bk m) fun b => (insE m).slotV b t

/-! ## The frame -/

/-- The callee-saved registers' pushes and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(280, reg m .rbx), (288, reg m .r12), (296, reg m .r13), (304, reg m .r14), (312, reg m .r15), (320, reg m .rbp),
    (328, word m.dmem (rspOf m))]

def pops : List (Reg64 × Nat) := [(.rbx, 280), (.r12, 288), (.r13, 296), (.r14, 304), (.r15, 312), (.rbp, 320)]

/-- The stack below the return address: the frame and `eq_table`'s window for 48 variables. -/
def fr (D : Nat) : Nat := D + 944

theorem fr_eq (D : Nat) : fr D = D + 944 := rfl

section
variable [AllocModel]

/-- The frame's base: the callees' return slot, 328 below the return address (region 0 of the walks). -/
abbrev B (m : MachineData) : BitVec 64 := R 328 m

/-- What the stack window covers. -/
def Win (D : Nat) (m : MachineData) (q : BitVec 64) : Prop := InRange (W (fr D) m) (stack + fr D + 8) q

/-- What a point keeps: every byte outside the stack below the return address, the registry and what was not data
memory at the entry. -/
def Fx (D : Nat) (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (W (fr D) m) (stack + fr D) q ∨ InRange base size q ∨ m.dmem.get? q = none

/-- A 16-byte reduction table `G_SPILL` at `t`, apart from the stack and the registry. -/
structure Tb (D : Nat) (m : MachineData) (t : BitVec 64) : Prop where
  map : Mapped m.dmem t 16
  nw : NoWrap t 16
  al : t.toNat % 16 = 0
  w0 : word m.dmem t = BitVec.ofNat 64 G0
  w1 : word m.dmem (t + BitVec.ofNat 64 8) = BitVec.ofNat 64 G1
  win : Apart t 16 (W (fr D) m) (stack + fr D + 8)
  g : Apart t 16 base size

/-- A block allocated since the entry: nonnull, 16-byte aligned, fresh, live. -/
structure Bk (m : MachineData) (d : DataMem) (p : BitVec 64) (n : Nat) : Prop where
  ne : p ≠ 0
  al : p.toNat % 16 = 0
  fresh : Fresh m.dmem d p n
  lv : live d p = some n

section
variable [XHostV]

/-- **The precondition.** -/
structure Pre (D : Nat) (m : MachineData) : Prop where
  stk : Stk (fr D) m
  al : (rspOf m).toNat % 16 = 8
  n58 : nOf m ≤ 58
  pM : Mapped m.dmem (pP m) (16 * nOf m)
  pN : NoWrap (pP m) (16 * nOf m)
  pW : Apart (pP m) (16 * nOf m) (W (fr D) m) (stack + fr D + 8)
  pG : Apart (pP m) (16 * nOf m) base size
  oM : Mapped m.dmem (outOf m) 24
  oN : NoWrap (outOf m) 24
  oW : Apart (outOf m) 24 (W (fr D) m) (stack + fr D + 8)
  oG : Apart (outOf m) 24 base size
  hM : Mapped m.dmem (cP m) (16 * cN m)
  hN : NoWrap (cP m) (16 * cN m)
  hW : Apart (cP m) (16 * cN m) (W (fr D) m) (stack + fr D + 8)
  hG : Apart (cP m) (16 * cN m) base size
  cM : ∀ t < cN m, Mapped m.dmem (colP m t) (8 * colL m t)
  cNw : ∀ t < cN m, NoWrap (colP m t) (8 * colL m t)
  cW : ∀ t < cN m, Apart (colP m t) (8 * colL m t) (W (fr D) m) (stack + fr D + 8)
  cG : ∀ t < cN m, Apart (colP m t) (8 * colL m t) base size
  c16 : 16 * cN m ≤ 9223372036854775800
  t1 : Tb D m EqTab.T1
  t2 : Tb D m EqTab.T2
  t3 : Tb D m EqTab.T3
  tm : Tb D m FieldMul.tableAddr
  z32 : (Labels.label EqTabWalks.taskL).toBitVec.toNat < 2 ^ 32
  z39 : (Labels.label EqSumsWalks.taskL).toBitVec.toNat < 2 ^ 32

/-- The sums' block in the output. -/
def sP (m m' : MachineData) : BitVec 64 := word m'.dmem (outOf m + BitVec.ofNat 64 8)

/-- **The postcondition**: the output is `Vec { cap: cols, ptr, len: cols }`, for `cols > 0` `ptr` a fresh 16-byte
aligned live block of `16 cols` bytes, holding `sumV`; every other entry of the registry at an address that was data
memory kept; every byte outside the output, the stack, the registry and what was not data memory as it was; `Saved`. -/
def Post (D : Nat) (m m' : MachineData) : Prop :=
  word m'.dmem (outOf m) = BitVec.ofNat 64 (cN m) ∧
    word m'.dmem (outOf m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (cN m) ∧
    (0 < cN m → Bk m m'.dmem (sP m m') (16 * cN m)) ∧
    (∀ q, q ≠ sP m m' → (m.dmem.get? q).isSome → live m'.dmem q = live m.dmem q) ∧
    (∀ t < cN m, word128 m'.dmem (sP m m' + BitVec.ofNat 64 (16 * t)) = sumV m t) ∧
    SameOutside m.dmem m'.dmem (fun q => InRange (outOf m) 24 q ∨ Fx D m q) ∧ Saved m m'

def Ret (D : Nat) (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post D m st.data

end

end

end

end X86.Pilot.EqSums
