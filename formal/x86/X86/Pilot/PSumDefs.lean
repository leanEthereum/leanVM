module

public import X86.Pilot.PSumModel
public import X86.Pilot.PSumWalks
public import X86.Pilot.StackOpenCuts
public import X86.Pilot.ADCallees
public import X86.Pilot.MlFoldDefs
public import X86.Pilot.RoundPolyDefs
public import X86.Pilot.Sample

/-!
# `sumcheck::product_sumcheck`: the arguments in memory, the contract

The entry (`crates/stable_prover/pcs/src/sumcheck.rs`, System V): the result's slot `out` in RDI (three `Vec<F128>`
headers, `a` at 0, `b` at 24, `point` at 48), `ps` in RSI, `&a` and `&b` (the moved vectors' headers, which the
function rewrites each round) in RDX and RCX, `width` in R8, `scale` in R9 and the first stack argument. A `Vec` is
capacity, pointer, length; an element its low and high words.

The contract: the transcript after the call is a run (`Runs`) of the model's `prodSumM` from the one before, its
result the three vectors at `out`; the entry's blocks of `a`, `b` and the stream may be freed (`Blk0`), every block at
the end is made of their bytes or of bytes that were not data memory.
-/

namespace X86.Pilot.PSumDefs

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
  X86.Pilot.PSum
open X86.Pilot.StackOpenDefs (psOf PSOk at')
open X86.Pilot.StackOpenHead (MkBytes)
open X86.Pilot.ADCallees (Sep InAny blkR ImgApart)

@[expose] public section

/-! ## The arguments -/

def outP (m : MachineData) : BitVec 64 := reg m .rdi
def psP (m : MachineData) : BitVec 64 := reg m .rsi
def aV (m : MachineData) : BitVec 64 := reg m .rdx
def bV (m : MachineData) : BitVec 64 := reg m .rcx
def wOf (m : MachineData) : Nat := (reg m .r8).toNat
def sc0 (m : MachineData) : BitVec 64 := reg m .r9
def sc1 (m : MachineData) : BitVec 64 := word m.dmem (rspOf m + BitVec.ofNat 64 8)
def scaleOf (m : MachineData) : P := (sc0 m, sc1 m)

/-- The `n` elements at `p`, each its low and high words. -/
def elP (d : DataMem) (p : BitVec 64) (n : Nat) : List P :=
  (List.range n).map fun i => (word d (p + BitVec.ofNat 64 (16 * i)), word d (p + BitVec.ofNat 64 (16 * i + 8)))

/-- A `Vec<F128>`'s elements. -/
def vecP (d : DataMem) (v : BitVec 64) : List P := elP d (ptrAt d v) (lenAt d v)

def aOf (m : MachineData) : List P := vecP m.dmem (aV m)
def bOf (m : MachineData) : List P := vecP m.dmem (bV m)

/-- **The program the call runs.** -/
def whole (m : MachineData) : Mv (List P × List P × List P) := prodSumM (aOf m) (bOf m) (wOf m) (scaleOf m)

/-- The transcript at the entry, and at `d`. -/
def s0 (m : MachineData) : PS := psOf m.dmem (psP m)
def psAt (m : MachineData) (d : DataMem) : PS := psOf d (psP m)

/-- The stream's header. -/
def sV (m : MachineData) : BitVec 64 := at' (psP m) 232

section
variable [AllocModel]

/-- The stack below the return address the body and its callees use (`add_round_poly`'s 648 bytes below its own
return address, the deepest), with the return address and the stack argument. -/
def KS : Nat := 856
def Stack (m : MachineData) : BitVec 64 × Nat := (W KS m, stack + KS + 16)

/-- The entry's blocks of `a`, `b` and the stream, which the call may free. -/
def blk0L (m : MachineData) : List (BitVec 64 × Nat) :=
  [blkR m.dmem (aV m) 16, blkR m.dmem (bV m) 16, blkR m.dmem (sV m) 16]
def Blk0 (m : MachineData) (q : BitVec 64) : Prop := InAny (blk0L m) q

/-- The ranges the call writes in place: the stack, the slot, the prover state's first 256 bytes, the two headers,
the registry. -/
def wrL (m : MachineData) : List (BitVec 64 × Nat) :=
  [Stack m, (outP m, 72), (psP m, 256), (aV m, 24), (bV m, 24), (base, size)]

/-- What the call may write: those ranges, the entry's blocks, bytes not data memory at the entry. -/
def Wr (m : MachineData) (q : BitVec 64) : Prop := InAny (wrL m) q ∨ Blk0 m q ∨ m.dmem.get? q = none

/-- A block made of the entry's blocks' bytes and of bytes that were not data memory. -/
def NewB (m : MachineData) (r : BitVec 64 × Nat) : Prop :=
  ∀ i < r.2, Blk0 m (r.1 + BitVec.ofNat 64 i) ∨ m.dmem.get? (r.1 + BitVec.ofNat 64 i) = none

/-- A result vector at `v`: its elements `xs`, its block `NewB`. -/
def VOut (m : MachineData) (d : DataMem) (v : BitVec 64) (xs : List P) : Prop :=
  VecAt d v 16 ∧ vecP d v = xs ∧ NewB m (blkR d v 16)

/-- The registry's entries at data bytes outside the entry's blocks kept. -/
def LiveK (m : MachineData) (d : DataMem) : Prop :=
  ∀ q, (m.dmem.get? q).isSome → ¬Blk0 m q → live d q = live m.dmem q

variable [XHostV]

/-- `G_SPILL` in this function's constant pool. -/
def T280 : BitVec 64 := (Labels.label PSumWalks.tL).toBitVec

/-- **The precondition**: the stack, aligned as at a call, and the prover state's 256 bytes apart from the
registry; the loaded image apart from what the call writes and the entry's blocks; the reduction tables (this
function's, `field::mul`'s, `fold`'s) aligned, not wrapping, apart from the registry, the round constants not
wrapping, apart from the registry; `width` positive, `32 width` a size; nothing held and at most four scalars
pending; the slot, the prover state (280 bytes) and the two headers data memory, not wrapping; `a`, `b` and the
prover state's vectors well formed; the written ranges and the entry's blocks pairwise apart; the hints' bytes and
the hints' block data memory outside them; `a` shorter than `2^56` and as long as `b`, the stream far from `2^58`
after the rounds' pushes. -/
structure Pre (m : MachineData) : Prop where
  sp : stack + KS ≤ (rspOf m).toNat
  sM : Mapped m.dmem (Stack m).1 (Stack m).2
  sN : NoWrap (Stack m).1 (Stack m).2
  sG : Apart (Stack m).1 (Stack m).2 base size
  pG : Apart (psP m) 256 base size
  al : (rspOf m).toNat % 16 = 8
  df : m.df = false
  img : X86.Code.ImageLoaded m
  imgSep : ImgApart (wrL m ++ blk0L m)
  tbls : ∀ l ∈ [PSumWalks.tL, MlFold.tL, ".LCPI.Leaves_4f5325c5.5"], NoWrap (Labels.label l).toBitVec 16 ∧
    (Labels.label l).toBitVec.toNat % 16 = 0 ∧ Apart (Labels.label l).toBitVec 16 base size
  rcN : NoWrap (KeccakF.tbl KeccakF.rcL) 192
  rcG : Apart (KeccakF.tbl KeccakF.rcL) 192 base size
  w1 : 1 ≤ wOf m
  w32 : 32 * wOf m < 2 ^ 64
  ground : word m.dmem (psP m) = 0
  n4 : (ProverTr.tOf m.dmem (psP m)).n ≤ 4
  wMap : ∀ r ∈ [(outP m, 72), (psP m, 280), (aV m, 24), (bV m, 24)], Mapped m.dmem r.1 r.2 ∧ NoWrap r.1 r.2
  vec : ∀ v ∈ [aV m, bV m], VecAt m.dmem v 16
  psOk : PSOk m.dmem (psP m)
  sep : Sep (wrL m ++ blk0L m)
  hk : ∀ q, MkBytes m.dmem (psP m) q → (m.dmem.get? q).isSome ∧ ¬InAny (wrL m ++ blk0L m) q
  mkB : ∀ q, InRange (blkR m.dmem (at' (psP m) 256) 24).1 (blkR m.dmem (at' (psP m) 256) 24).2 q →
    (m.dmem.get? q).isSome ∧ ¬InAny (wrL m ++ blk0L m) q
  aLen : lenAt m.dmem (aV m) < 2 ^ 56
  bLen : lenAt m.dmem (bV m) = lenAt m.dmem (aV m)
  fitS : lenAt m.dmem (sV m) + 2 * lenAt m.dmem (aV m) + 4 < 2 ^ 58

/-- **The postcondition**: the transcript after the call is a run of the model from the one before, its result
`(a, b, point)` at the slot; the prover state's vectors well formed, the stream's block `NewB`; the result's and the
stream's blocks pairwise apart; every byte outside `Wr` as it was; the callee-saved registers, DF, every data byte and
every registry entry outside the entry's blocks kept. -/
def Post (m m' : MachineData) : Prop :=
  (∃ r : List P × List P × List P, Runs (whole m) (s0 m) r (psAt m m'.dmem) ∧ VOut m m'.dmem (outP m) r.1 ∧
    VOut m m'.dmem (at' (outP m) 24) r.2.1 ∧ VOut m m'.dmem (at' (outP m) 48) r.2.2) ∧
  PSOk m'.dmem (psP m) ∧ NewB m (blkR m'.dmem (sV m) 16) ∧
  Sep [blkR m'.dmem (outP m) 16, blkR m'.dmem (at' (outP m) 24) 16, blkR m'.dmem (at' (outP m) 48) 16,
    blkR m'.dmem (sV m) 16] ∧
  SameOutside m.dmem m'.dmem (Wr m) ∧ SavedOut m m' (Blk0 m) ∧ LiveK m m'.dmem

end

end

end X86.Pilot.PSumDefs
