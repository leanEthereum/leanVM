module

public import X86.Pilot.WitPHeadModel
public import X86.Pilot.WitPCuts

/-!
# `Witness::prove`'s head: the claim and the tables in memory, what the head's cuts keep

`ClAt`: a claim's 304 bytes (`point` at 0, `weights` at 24, each a `Vec<F128>` whose block the call allocated, `mu`
at 48); `TbAt`: the tables by their six header words; `headR`, the `Rep` of `headC`. `HK`: what every cut between 84
and the layer loop keeps (the challenges' vectors, `seg_log` at 32, `64 - slot_log` at 552, the arguments' words,
RBP); `TrA` and `TrB`: the transcript before and after `output_words`' `add_scalar`.
-/

namespace X86.Pilot.WitPHead

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.WitPModel
  X86.Pilot.WitPDefs X86.Pilot.WitPCuts
open X86.Pilot.StackOpenDefs (at' esAt vecE)
open X86.Pilot.EqTableSerial (El toV)
open X86.Pilot.StackOpenModel (Mv)

@[expose] public section

section
variable [AllocModel]

/-! ## Objects in memory -/

/-- A block of `n` bytes at `p` the call allocated: each byte not data memory at the entry or in the prover state's
old blocks. -/
def FreshB (m : MachineData) (p : BitVec 64) (n : Nat) : Prop :=
  ∀ i < n, m.dmem.get? (p + BitVec.ofNat 64 i) = none ∨ PsBlocks m (p + BitVec.ofNat 64 i)

/-- A `Vec<F128>` with its header at `v`, elements `xs`, its block the call's. -/
def OwnV (m : MachineData) (d : DataMem) (v : BitVec 64) (xs : List V) : Prop :=
  VecAt d v 16 ∧ vecE d v = xs ∧ FreshV m d v

/-- A `Vec<F128>` by its header's words (capacity, pointer, length) wherever they sit, its block the call's. -/
def OwnS (m : MachineData) (d : DataMem) (c p n : BitVec 64) (xs : List V) : Prop :=
  VecS d c p n xs ∧ (c.toNat ≠ 0 → FreshB m p (c.toNat * 16))

/-- **A claim at `a`**: the point's and the weights' vectors, `mu`'s sixteen elements. -/
def ClAt (m : MachineData) (d : DataMem) (a : BitVec 64) (c : Claim) : Prop :=
  OwnV m d a c.point ∧ OwnV m d (at' a 24) c.weights ∧ esAt d (at' a 48) 16 = c.mu

/-- **The tables** by their words: the first vector's capacity, pointer and length, then the second's. -/
def TbAt (m : MachineData) (d : DataMem) (ws : List (BitVec 64)) (t : Tables) : Prop :=
  OwnS m d (ws.getD 0 0) (ws.getD 1 0) (ws.getD 2 0) t.t0 ∧ OwnS m d (ws.getD 3 0) (ws.getD 4 0) (ws.getD 5 0) t.t1

/-- **The representation with the head fixed**: the witness's as given, `ClAt`, `TbAt`. -/
def headR {Wt : Type} {layer : Wt → Shape → Nat → Claim → Tables → Mv (Claim × Tables)}
    {oo : List V → List V → List V → Mv (List V)} {oi : Shape → List (BitVec 64) → Claim → Mv (List V)}
    (wtOf : DataMem → BitVec 64 → Wt) (wtFoot : DataMem → BitVec 64 → BitVec 64 → Prop) :
    Rep (headC Wt layer oo oi) where
  wtOf := wtOf
  wtFoot := wtFoot
  clAt := ClAt
  tbAt := TbAt

end

/-! ## The head's values -/

/-- The first claim's weight `j`: `mul(lanes[j / 64], F128::new(1 << (j % 64), 0))`. -/
def wgt (rl : List V) (j : Nat) : V := mulV ((eqL rl).getD (j / 64) 0) (unit j)

/-- `slot_weights(shape, claim, 1, segments - 1)`: its `64 << slot_log` entries. -/
def swL (sh : Shape) (c : Claim) : List V :=
  (List.range (64 * 2 ^ sh.slotLog)).map fun i => toV (swE sh c 1 (sh.segments - 1) i)

/-- `2 ^ slot_log`, the word weights' count. -/
def cnt (m : MachineData) : BitVec 64 := BitVec.ofNat 64 (2 ^ (shapeOf m).slotLog)

/-- `2 ^ n_log`. -/
def nn (m : MachineData) : BitVec 64 := BitVec.ofNat 64 (2 ^ (shapeOf m).nLog)

/-- The stack argument, `output.instance.len()`. -/
def ilen (m : MachineData) : BitVec 64 := word m.dmem (at' (rspOf m) 8)

section
variable (C : Callees) (R : Rep C) [XHostV] [AllocModel]

/-- The first claim. -/
def c0 (m : MachineData) (seg rl : List V) : C.Cl := C.first (instOf m) seg rl
/-- The word weights. -/
def wsOf (m : MachineData) (seg rl : List V) : List V := C.wordWeights (shapeOf m) (c0 C m seg rl)
/-- The output words and value. -/
def owOf (m : MachineData) (seg rl : List V) : List V × V :=
  C.outputWords (shapeOf m) (cmOf m) (instOf m) (wsOf C m seg rl)

/-- **The transcript before `add_scalar`**: the rest from the first claim. -/
def TrA (m : MachineData) (seg rl : List V) (st : MachineState) : Prop :=
  TrW C R m (fromFirst C (wtE C R m) (shapeOf m) (cmOf m) (instOf m) seg rl) st

/-- **The transcript after**: the rest from the layer loop's head at step 0. -/
def TrB (m : MachineData) (seg rl : List V) (st : MachineState) : Prop :=
  TrW C R m (fromHead C (wtE C R m) (shapeOf m) (cmOf m) (instOf m) (owOf C m seg rl).1 (wsOf C m seg rl) 0
    (c0 C m seg rl) (C.tables (shapeOf m))) st

end

section
variable [XHostV] [AllocModel]

/-- **What every head cut keeps**: `Body`, the stream and hints apart, the challenges' vectors, `seg_log` at 32,
`64 - slot_log` at 552, the arguments' words, RBP, the challenges' counts, `FsZ`, the challenges' blocks apart
from the transcript. -/
structure HK (K : Nat) (m : MachineData) (seg rl : List V) (st : MachineState) : Prop where
  bd : Body K m st
  sep : ∃ dg, Sep K m dg st.data.dmem
  sgL : seg.length = (shapeOf m).segLog
  rlL : rl.length = laneBits
  seg : OwnV m st.data.dmem (at' (B m) 784) seg
  rl : OwnV m st.data.dmem (at' (B m) 808) rl
  sg : fw m st.data.dmem 32 = BitVec.ofNat 64 (shapeOf m).segLog
  sl : fw m st.data.dmem 552 = BitVec.ofNat 64 (64 - (shapeOf m).slotLog)
  args : Args m st.data.dmem
  rbp : reg st.data .rbp = at' (PB m) 40
  fz : FsZ m st.data.dmem
  onp : ∀ r ∈ old m st.data.dmem, NPs m st.data.dmem r.1 r.2

end

end

end X86.Pilot.WitPHead
