module

public import X86.Pilot.LeafBalanceCallees
public import X86.Pilot.KeccakF
public import X86.Pilot.FieldMul
public import X86.Pilot.StackOpenCuts
public import X86.Pilot.EqTabModel
public import X86.Pilot.AccReduce
public import X86.Spec.CallFrame
public import X86.Code.Image
public import X86.Code.F.New_call_13
public import X86.Code.F.New_call_17
public import X86.Code.F.New_call_18
public import X86.Code.F.New_call_22

/-!
# `leaf::prove_balance` (`Leaf_prove_balance`): the arguments in memory, the contract

The entry (`crates/stable_prover/lean_vm_core/src/leaf.rs`, System V, LTO's argument order): the result's slot in
RDI (a `BusProof`, 312 bytes), `&blocks` (three slices `&[Block]`, pointer then length) in RSI, `columns` (pointer and
length; a column is a slice header, 16 bytes) in RDX and RCX, `ps` in R8. Layouts (bytes):

- `Block` (80): as `LeafBalanceCallees.BlkAt` reads it.
- `BusProof` (312): `claims` (`Vec<ColumnClaim>`, 16-byte elements: `col`, `n_vars`) at 0, `point` (`Vec<F128>`) at
  24, `trees` from 48: three `Tree`s of 88 bytes (`layout.offsets` at 0, `layout.mu` at 24, `alpha` at 32, `blocks`
  at 56, `beta` at 72).
- `ProverState`: as `StackOpenDefs` reads it (`psOf`, `PsBytes`, `PSOk`).

The contract (`Pre`, `Post`) is over the model's input `I` (`InAt`: the blocks and columns in memory) and a `Callees`
record `C` (`product_sumcheck`'s moves): the transcript after the call is a run of `proveBalance C I` from the one
before, with result `r`, and the result's slot is `r` (`BusAt`). The precondition excludes every `ud2`: the run's
existence (the model's assertions, as `stuck`), the shapes (`Shape`).
-/

namespace X86.Pilot.LeafBalanceDefs

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
open X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceCallees
open X86.Pilot.StackOpenDefs (esAt wsAt vecE at' psOf PsBytes PSOk)

@[expose] public section

/-! ## The entry's values -/

def outOf (m : MachineData) : BitVec 64 := reg m .rdi
def arrP (m : MachineData) : BitVec 64 := reg m .rsi
def colsP (m : MachineData) : BitVec 64 := reg m .rdx
def colsN (m : MachineData) : Nat := (reg m .rcx).toNat
def psR (m : MachineData) : BitVec 64 := reg m .r8

/-- Slice `t`'s pointer and length; its block `j`. -/
def bpT (m : MachineData) (t : Nat) : BitVec 64 := word m.dmem (at' (arrP m) (16 * t))
def bnT (m : MachineData) (t : Nat) : Nat := (word m.dmem (at' (arrP m) (16 * t + 8))).toNat
def blkA (m : MachineData) (t j : Nat) : BitVec 64 := at' (bpT m t) (80 * j)

/-- Column `i`'s pointer and length. -/
def colP (m : MachineData) (i : Nat) : BitVec 64 := word m.dmem (at' (colsP m) (16 * i))
def colN (m : MachineData) (i : Nat) : Nat := (word m.dmem (at' (colsP m) (16 * i + 8))).toNat

/-- A term's columns; a block's terms' columns (`Formula::new`'s terms do not depend on the weights' values). -/
def tmCols : Tm → List Nat
  | .col i => [i]
  | .prod i j => [i, j]
  | .index => []

def fCols (b : Blk) (pub : Nat) : List Nat :=
  (formulaNew b 0 (List.replicate 16 0) 0 pub).terms.flatMap fun tw => tmCols tw.1

/-- **The shapes** that exclude the binary's size traps (allocation sizes, `Formula::leaves`' loads): at most `2^16`
blocks a tree, `kappa ≤ 32`, every term's column at least as long as its block's rows. -/
structure Shape (I : In) : Prop where
  nB : ∀ t < 3, (I.tr t).length ≤ 2 ^ 16
  kap : ∀ t < 3, ∀ b ∈ I.tr t, b.kappa ≤ 32
  cov : ∀ t < 3, ∀ b ∈ I.tr t, ∀ i ∈ fCols b I.nC, b.rows ≤ (I.cols.getD i []).length

section
variable [XHost] [AllocModel]

/-- The frame: the six pushes, the alignment to 32 bytes and 2368 bytes, at most 2448 below the return address. -/
def FR : Nat := 2448

/-- The stack the body and its callees use: the frame, `K` bytes below it, the window an allocator call writes. -/
def Stack (K : Nat) (m : MachineData) : BitVec 64 × Nat := (W (FR + K) m, stack + FR + K + 8)

/-- The prover state's vectors' blocks at the entry, which pushes may reallocate. -/
def PsBlk (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (ptrAt m.dmem (at' (psR m) 232)) (16 * capAt m.dmem (at' (psR m) 232)) q ∨
    InRange (ptrAt m.dmem (at' (psR m) 256)) (24 * capAt m.dmem (at' (psR m) 256)) q

/-- The bytes of the prover state's vectors' blocks in `d` (their capacities): `PsBlk` at the entry. -/
def PsCap (d : DataMem) (p q : BitVec 64) : Prop :=
  InRange (ptrAt d (at' p 232)) (16 * capAt d (at' p 232)) q ∨
    InRange (ptrAt d (at' p 256)) (24 * capAt d (at' p 256)) q

/-- The stream's block in `d`. -/
def StBlk (d : DataMem) (p q : BitVec 64) : Prop :=
  InRange (ptrAt d (at' p 232)) (16 * capAt d (at' p 232)) q

/-- **The hints apart**: their bytes outside the state's first 256 and the stream's block, the stream's block apart
from the hints' block. -/
def MkSep (d : DataMem) (p : BitVec 64) : Prop :=
  ∀ q, (StackOpenHead.MkBytes d p q → ¬InRange p 256 q ∧ ¬StBlk d p q) ∧
    (StBlk d p q → ¬InRange (ptrAt d (at' p 256)) (24 * capAt d (at' p 256)) q)

/-- A byte the call only reads: data memory, outside the stack, the registry, the result's slot, the prover state's
280 bytes, the bytes `psOf` reads and the prover state's blocks. -/
def Rd (K : Nat) (m : MachineData) (q : BitVec 64) : Prop :=
  (m.dmem.get? q).isSome ∧ ¬InRange (Stack K m).1 (Stack K m).2 q ∧ ¬InRange base size q ∧
    ¬InRange (outOf m) 312 q ∧ ¬InRange (psR m) 280 q ∧ ¬PsBytes m.dmem (psR m) q ∧ ¬PsBlk m q

/-- `n` read-only bytes at `a`, not wrapping. -/
def RdR (K : Nat) (m : MachineData) (a : BitVec 64) (n : Nat) : Prop := NoWrap a n ∧ ∀ i < n, Rd K m (at' a i)

/-- **The input in memory**: the slices' headers, the blocks, the column headers and the columns, read only; the
model's trees and columns their values. -/
structure InAt (K : Nat) (m : MachineData) (I : In) : Prop where
  arr : RdR K m (arrP m) 48
  n3 : I.trees.length = 3
  nB : ∀ t < 3, bnT m t = (I.tr t).length
  bR : ∀ t < 3, RdR K m (bpT m t) (80 * bnT m t)
  blk : ∀ t < 3, ∀ j (h : j < (I.tr t).length), BlkAt m.dmem (Rd K m) (blkA m t j) (I.tr t)[j]
  hR : RdR K m (colsP m) (16 * colsN m)
  nc : I.cols.length = colsN m
  col : ∀ i < colsN m, RdR K m (colP m i) (8 * colN m i) ∧ I.cols.getD i [] = wsAt m.dmem (colP m i) (colN m i)

/-- **The precondition**, for `K` bytes of stack below the frame for the callees: the stack, aligned as at a call;
the image loaded (the tables); the result's slot; the prover state as `stack_open::open` asks for it (nothing held,
at most four scalars pending, its bytes and its vectors' blocks apart from the rest, its vectors well formed); the
input; the shapes; the model has a run (every assertion holds, every grind finds its nonce), the stream below `2^58`
elements in each; the pool tasks' labels below `2^32`; the tables the callees read, read only (`eq_table`'s holding
`G_SPILL`). -/
structure Pre (C : LeafBalanceModel.Callees) (I : In) (K : Nat) (m : MachineData) : Prop where
  stk : Stk (FR + K) m
  al : (rspOf m).toNat % 16 = 8
  img : X86.Code.ImageLoaded m
  oMap : Mapped m.dmem (outOf m) 312
  oNw : NoWrap (outOf m) 312
  oS : Apart (outOf m) 312 (Stack K m).1 (Stack K m).2
  oG : Apart (outOf m) 312 base size
  oP : Apart (outOf m) 312 (psR m) 280
  psM : Mapped m.dmem (psR m) 280
  psN : NoWrap (psR m) 280
  psS : Apart (psR m) 280 (Stack K m).1 (Stack K m).2
  psG : Apart (psR m) 280 base size
  psB : ∀ q, PsBytes m.dmem (psR m) q → (m.dmem.get? q).isSome ∧ ¬InRange (Stack K m).1 (Stack K m).2 q ∧
    ¬InRange base size q ∧ ¬InRange (outOf m) 312 q
  /-- The prover state's vectors' blocks, whole, apart from the stack, the slot and the state. -/
  pbS : ∀ q, PsBlk m q → ¬InRange (Stack K m).1 (Stack K m).2 q
  pbX : ∀ q, PsBlk m q → ¬InRange (outOf m) 312 q ∧ ¬InRange (psR m) 280 q
  /-- The stream's and the hints' bytes outside the state's first 232. -/
  psV : ∀ q, (StackOpenHead.MkBytes m.dmem (psR m) q ∨ StackOpenHead.StBytes m.dmem (psR m) q) →
    ¬InRange (psR m) 232 q
  psOk : PSOk m.dmem (psR m)
  /-- The hints apart from the stream (`add_scalar` writes the state up to 256 and moves the stream). -/
  mks : MkSep m.dmem (psR m)
  ground : word m.dmem (psR m) = 0
  n4 : (ProverTr.tOf m.dmem (psR m)).n ≤ 4
  /-- The pool tasks' labels, which the code loads by `movl`, lie below `2^32`. -/
  lab32 : ∀ l ∈ [X86.Code.F.New_call_18.sym, X86.Code.F.New_call_17.sym, X86.Code.F.New_call_22.sym,
    X86.Code.F.New_call_13.sym], (Labels.label l).toBitVec.toNat < 2 ^ 32
  inp : InAt K m I
  /-- Keccak's round constants (`sample`'s), read only. -/
  rc : RdR K m (KeccakF.tbl KeccakF.rcL) 192
  /-- `field::mul`'s table (`G_SPILL`), read only, 16-byte aligned. -/
  gs : RdR K m FieldMul.tableAddr 16
  gsA : FieldMul.tableAddr.toNat % 2 ^ 4 = 0
  /-- `eq_table`'s reduction tables (`G_SPILL`), read only, 16-byte aligned, apart from the registry. -/
  tb : ∀ t ∈ [EqTab.T1, EqTab.T2, EqTab.T3], RdR K m t 16 ∧ t.toNat % 16 = 0 ∧
    word m.dmem t = BitVec.ofNat 64 VecLanes.G0 ∧ word m.dmem (t + BitVec.ofNat 64 8) = BitVec.ofNat 64 VecLanes.G1 ∧
    Apart t 16 base size
  /-- `Acc8::reduce`'s table (`G_SPILL`), read only. -/
  ar : RdR K m AccReduce.T 16 ∧ word m.dmem AccReduce.T = BitVec.ofNat 64 VecLanes.G0 ∧
    word m.dmem (AccReduce.T + BitVec.ofNat 64 8) = BitVec.ofNat 64 VecLanes.G1
  /-- `eq_table`'s pool task's label, which it loads by `movl`, below `2^32`. -/
  z32 : (Labels.label EqTabWalks.taskL).toBitVec.toNat < 2 ^ 32
  sh : Shape I
  run : ∃ r s', Runs (proveBalance C I) (psOf m.dmem (psR m)) r s'
  /-- The stream stays below `2^58` elements in every run (its pushes' capacities fit). -/
  fit : ∀ r s', Runs (proveBalance C I) (psOf m.dmem (psR m)) r s' → s'.stream.length < 2 ^ 58

/-! ## The result -/

/-- A vector's block as a range (empty when the capacity is zero). -/
def blkR (d : DataMem) (v : BitVec 64) (e : Nat) : BitVec 64 × Nat := (ptrAt d v, blkAt d v e)

/-- **Tree `t` at `a`** (88 bytes): `layout.offsets` (capacity and length the blocks' count, the offsets), `layout.mu`
(push's for all three), `alpha`, the entry's slice of blocks, `beta` (low limb first). -/
structure TreeAt (d : DataMem) (m : MachineData) (I : In) (alpha : List V) (beta : V) (a : BitVec 64) (t : Nat) :
    Prop where
  offs : VecAt d a 8 ∧ capAt d a = (I.tr t).length ∧ lenAt d a = (I.tr t).length ∧
    (wsAt d (ptrAt d a) (I.tr t).length).map BitVec.toNat = (layoutOf (I.tr t)).offsets
  mu : (word d (at' a 24)).toNat = (layoutOf (I.tr 0)).mu
  alpha : VecAt d (at' a 32) 16 ∧ vecE d (at' a 32) = alphaT alpha t
  blocks : word d (at' a 56) = bpT m t ∧ (word d (at' a 64)).toNat = bnT m t
  beta : pair (word d (at' a 80)) (word d (at' a 72)) = betaT beta t

/-- The trees' owned blocks at `a`: each tree's offsets and weights. -/
def treeBlks (d : DataMem) (a : BitVec 64) : List (BitVec 64 × Nat) :=
  (List.range 3).flatMap fun t => [blkR d (at' a (88 * t)) 8, blkR d (at' a (88 * t + 32)) 16]

/-- The blocks a `BusProof` at `o` owns. -/
def busBlks (d : DataMem) (o : BitVec 64) : List (BitVec 64 × Nat) :=
  [blkR d o 16, blkR d (at' o 24) 16] ++ treeBlks d (at' o 48)

/-- **The result at the slot**: the claims, `ζ`, the three trees; its blocks new since the entry (or in the prover
state's old blocks, which pushes may free and an allocation reuse), pairwise apart. -/
structure BusAt (d : DataMem) (m : MachineData) (I : In) (r : Out) : Prop where
  cl : VecAt d (outOf m) 16 ∧ (List.range (lenAt d (outOf m))).map (pairAt d (ptrAt d (outOf m))) = r.claims
  pt : VecAt d (at' (outOf m) 24) 16 ∧ vecE d (at' (outOf m) 24) = r.point
  tr : ∀ t < 3, TreeAt d m I r.alpha r.beta (at' (outOf m) (48 + 88 * t)) t
  new : ∀ b ∈ busBlks d (outOf m), ∀ i < b.2, m.dmem.get? (at' b.1 i) = none ∨ PsBlk m (at' b.1 i)
  sep : (busBlks d (outOf m)).Pairwise fun a b => a.2 ≠ 0 → b.2 ≠ 0 → Apart a.1 a.2 b.1 b.2

/-- What the call may write: the slot, the stack, the registry, bytes not data memory at the entry, the prover state
and its old blocks. -/
def Wr (K : Nat) (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (outOf m) 312 q ∨ InRange (Stack K m).1 (Stack K m).2 q ∨ InRange base size q ∨ m.dmem.get? q = none ∨
    InRange (psR m) 280 q ∨ PsBlk m q

/-- **The postcondition**: the transcript after the call is the model's run from the one before, with result `r`,
and the slot holds `r`; the prover state's vectors well formed; every byte outside `Wr` as it was; the callee-saved
registers, DF and every data byte outside the prover state's old blocks kept. -/
def Post (C : LeafBalanceModel.Callees) (I : In) (K : Nat) (m m' : MachineData) : Prop :=
  (∃ r, Runs (proveBalance C I) (psOf m.dmem (psR m)) r (psOf m'.dmem (psR m)) ∧ BusAt m'.dmem m I r) ∧
    PSOk m'.dmem (psR m) ∧ SameOutside m.dmem m'.dmem (Wr K m) ∧ SavedOut m m' (PsBlk m)

end

end

end X86.Pilot.LeafBalanceDefs
