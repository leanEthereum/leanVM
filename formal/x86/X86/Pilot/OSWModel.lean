module

public import X86.Pilot.EqTabModel
public import X86.Pilot.FieldMul
public import X86.Pilot.LayoutOfTau
public import X86.Spec.CallStep
public import X86.Cfg.Tac2Kit

/-!
# `keccak_gkr::open::slot_weights`: the model and the contract

`slot_weights(shape, claim, first, count)` (`crates/stable_prover/keccak_gkr/src/open.rs`): `segments =
eq_table(&claim.point[shape.pack_vars()..])`, `out = vec![ZERO; 64 << shape.slot_log()]`, then for `segment <
count` and `j < BITS` (1600), `out[1600 (first + segment) + j] = mul(segments[segment], claim.weights[j])`;
`segments` freed. The binary takes the output `Vec` in RDI, `shape.n_log` in RSI (`pack_vars = n_log - 4`),
`shape.segments` in RDX (`slots = 25 segments`), the claim in RCX (the point's pointer and length at 8 and 16, the
weights' at 32 and 40), `first` in R8, `count` in R9. It allocates with `calloc(1, 16 L)`, `L = 64 << slot_log`, and
frees `segments` by a tail jump to `free`. LLVM hoisted the inner loop's bounds checks out of the loop: a weight
count or an output length below a segment's 1600 entries traps before the segment's first write.

The precondition fixes the stack (`Stk (D + 880)`: the frame, `eq_table`'s window for at most 58 variables with `D`
for `dispatch`'s frames), the claim's fields, the point's tail and the 1600 weights mapped and apart from the
stack and the registry, the output's 24 bytes apart from those and from the claim, `eq_table`'s three reduction
tables and `field::mul`'s (`Tb`), and the bounds that exclude every trap.
-/

namespace X86.Pilot.OSW

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.EqTableSerial (El TblAt)
open X86.Pilot.VecLanes (G0 G1)

@[expose] public section

/-! ## The arguments -/

def outOf (m : MachineData) : BitVec 64 := reg m .rdi
def nLog (m : MachineData) : Nat := (reg m .rsi).toNat
def segs (m : MachineData) : Nat := (reg m .rdx).toNat
def clOf (m : MachineData) : BitVec 64 := reg m .rcx
def fOf (m : MachineData) : Nat := (reg m .r8).toNat
def cOf (m : MachineData) : Nat := (reg m .r9).toNat

/-- The claim's fields: the point's pointer and length, the weights' pointer and length. -/
def ptP (m : MachineData) : BitVec 64 := word m.dmem (clOf m + BitVec.ofNat 64 8)
def ptL (m : MachineData) : Nat := (word m.dmem (clOf m + BitVec.ofNat 64 16)).toNat
def wP (m : MachineData) : BitVec 64 := word m.dmem (clOf m + BitVec.ofNat 64 32)
def wL (m : MachineData) : Nat := (word m.dmem (clOf m + BitVec.ofNat 64 40)).toNat

/-- `eq_table`'s argument `claim.point[pack_vars..]`: its pointer, its length. -/
def rE (m : MachineData) : BitVec 64 := ptP m + BitVec.ofNat 64 (16 * (nLog m - 4))
def nE (m : MachineData) : Nat := ptL m - (nLog m - 4)

/-- Its entries. -/
def rV (m : MachineData) (k : Nat) : El :=
  (word m.dmem (rE m + BitVec.ofNat 64 (16 * k)), word m.dmem (rE m + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 8))

/-- `segments`: `eq_table`'s table. -/
def eqV (m : MachineData) : Nat → El := EqTab.eqTab (rV m) (nE m)

/-- `claim.weights[j]`. -/
def wV (m : MachineData) (j : Nat) : El :=
  (word m.dmem (wP m + BitVec.ofNat 64 (16 * j)), word m.dmem (wP m + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 8))

/-- `shape.slot_log()`: `log2` of `(25 segments).next_power_of_two()`. -/
def slotLog (m : MachineData) : Nat := LayoutOf.log2CeilN (25 * segs m)

/-- The output's length `64 << slot_log`. -/
def L (m : MachineData) : Nat := 64 * 2 ^ slotLog m

/-- `field::mul(a, b)` on two entries, the low word first. -/
def mulW (a b : El) : El :=
  let v := mulF128 (BitVec.ofNat 64 G1 ++ BitVec.ofNat 64 G0) (pair a.2 a.1) (pair b.2 b.1)
  (v.extractLsb' 0 64, v.extractLsb' 64 64)

/-- **The output's entry `i`**: `segments[segment] * weights[j]` at `i = 1600 (first + segment) + j` for `segment <
count`, else zero. -/
def val (m : MachineData) (i : Nat) : El :=
  if fOf m ≤ i / 1600 ∧ i / 1600 < fOf m + cOf m then mulW (eqV m (i / 1600 - fOf m)) (wV m (i % 1600)) else (0, 0)

/-- The entries below `b` written, the others zero. -/
def valB (m : MachineData) (b i : Nat) : El := if i < b then val m i else (0, 0)

/-! ## The frame -/


/-- The caller's words: the pushes, the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(96, reg m .rbx), (104, reg m .r12), (112, reg m .r13), (120, reg m .r14), (128, reg m .r15), (136, reg m .rbp),
    (144, word m.dmem (rspOf m))]

def pops : List (Reg64 × Nat) := [(.rbx, 96), (.r12, 104), (.r13, 112), (.r14, 120), (.r15, 128), (.rbp, 136)]

/-- The frame below the return address: ours, `eq_table`'s window for 58 variables. -/
def fr (D : Nat) : Nat := D + 880

section
variable [AllocModel]

/-- The frame's base: the call slot, 144 below the return address. -/
abbrev B (m : MachineData) : BitVec 64 := R 144 m

/-- What the stack window covers. -/
def Win (D : Nat) (m : MachineData) (q : BitVec 64) : Prop := InRange (W (fr D) m) (stack + fr D + 8) q

/-- A 16-byte reduction table `G_SPILL` at `t`, apart from the stack, the registry and the output. -/
structure Tb (D : Nat) (m : MachineData) (t : BitVec 64) : Prop where
  map : Mapped m.dmem t 16
  nw : NoWrap t 16
  al : t.toNat % 16 = 0
  w0 : word m.dmem t = BitVec.ofNat 64 G0
  w1 : word m.dmem (t + BitVec.ofNat 64 8) = BitVec.ofNat 64 G1
  win : Apart t 16 (W (fr D) m) (stack + fr D + 8)
  g : Apart t 16 base size
  o : Apart t 16 (outOf m) 24

section
variable [XHostV]

/-- **The precondition.** -/
structure Pre (D : Nat) (m : MachineData) : Prop where
  stk : Stk (fr D) m
  al : (rspOf m).toNat % 16 = 8
  cM : Mapped m.dmem (clOf m) 48
  cN : NoWrap (clOf m) 48
  cW : Apart (clOf m) 48 (W (fr D) m) (stack + fr D + 8)
  cG : Apart (clOf m) 48 base size
  n4 : 4 ≤ nLog m
  nP : nLog m - 4 ≤ ptL m
  n58 : nE m ≤ 58
  rM : Mapped m.dmem (rE m) (16 * nE m)
  rN : NoWrap (rE m) (16 * nE m)
  rW : Apart (rE m) (16 * nE m) (W (fr D) m) (stack + fr D + 8)
  rG : Apart (rE m) (16 * nE m) base size
  wM : Mapped m.dmem (wP m) 25600
  wN : NoWrap (wP m) 25600
  wW : Apart (wP m) 25600 (W (fr D) m) (stack + fr D + 8)
  wG : Apart (wP m) 25600 base size
  w16 : 1600 ≤ wL m
  oM : Mapped m.dmem (outOf m) 24
  oN : NoWrap (outOf m) 24
  oW : Apart (outOf m) 24 (W (fr D) m) (stack + fr D + 8)
  oG : Apart (outOf m) 24 base size
  oC : Apart (outOf m) 24 (clOf m) 48
  oWt : Apart (outOf m) 24 (wP m) 25600
  s40 : 25 * segs m ≤ 2 ^ 40
  cE : cOf m ≤ 2 ^ nE m
  sz : 1600 * (fOf m + cOf m) ≤ L m
  t1 : Tb D m EqTab.T1
  t2 : Tb D m EqTab.T2
  t3 : Tb D m EqTab.T3
  tm : Tb D m FieldMul.tableAddr
  z32 : (Labels.label EqTabWalks.taskL).toBitVec.toNat < 2 ^ 32

/-- **The postcondition**: the output is `Vec { cap: L, ptr, len: L }`, `ptr` a fresh 16-byte aligned live block of
`16 L` bytes holding `val`; every other entry of the registry at an address that was data memory kept; every byte
outside the output, the stack, the registry and what was not data memory as it was; `Saved`. -/
def Post (D : Nat) (m m' : MachineData) : Prop :=
  word m'.dmem (outOf m) = BitVec.ofNat 64 (L m) ∧
    word m'.dmem (outOf m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (L m) ∧
    word m'.dmem (outOf m + BitVec.ofNat 64 8) ≠ 0 ∧ (word m'.dmem (outOf m + BitVec.ofNat 64 8)).toNat % 16 = 0 ∧
    Fresh m.dmem m'.dmem (word m'.dmem (outOf m + BitVec.ofNat 64 8)) (16 * L m) ∧
    live m'.dmem (word m'.dmem (outOf m + BitVec.ofNat 64 8)) = some (16 * L m) ∧
    (∀ q, q ≠ word m'.dmem (outOf m + BitVec.ofNat 64 8) → (m.dmem.get? q).isSome →
      live m'.dmem q = live m.dmem q) ∧
    TblAt m'.dmem (word m'.dmem (outOf m + BitVec.ofNat 64 8)) (val m) (L m) ∧
    SameOutside m.dmem m'.dmem (fun q => InRange (outOf m) 24 q ∨ InRange (W (fr D) m) (stack + fr D) q ∨
      InRange base size q ∨ m.dmem.get? q = none) ∧ Saved m m'

def Ret (D : Nat) (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post D m st.data

end

end

end

end X86.Pilot.OSW
