module

public import X86.Pilot.NC4Model

/-!
# `skip::sums`' pool task (`New_call_4`): the fold's body, its points and its precondition (stage 1)

The fold's body (`skip::sums`' closure #1, `crates/stable_prover/keccak_gkr/src/skip.rs`) for task `j` of item `i`,
from directive 48. Stage 1: the `block` array zeroed (130 rows of 256 bytes at frame 58592, from the 256 zero bytes at
6752), then `layer.task(j)` (`Layer::task`, `crates/stable_prover/keccak_gkr/src/layer.rs`): `Layer::state` at
`j / held` and `j % held`, back at 110 with the block's slice.

The fold's closure (`fcP`) holds at word 0 the layer `P`: its witness `W` at 0, its step at 8. The witness holds the
divisor `held` at 16. `BP1` is the closure's part of the body's precondition, `TP` a task's (`Layer::state`'s
precondition at the task, over the entry's memory).
-/

namespace X86.Pilot.NC4BodyModel

open X86.Sym X86.Pilot.NC4Model

@[expose] public section

/-! ## The closure -/

/-- The layer, its witness, its step, the witness's `held`. -/
def lyP (m : MachineData) : BitVec 64 := word m.dmem (fcP m)
def wtP (m : MachineData) : BitVec 64 := word m.dmem (lyP m)
def stp (m : MachineData) : BitVec 64 := word m.dmem (lyP m + BitVec.ofNat 64 8)
def hd (m : MachineData) : BitVec 64 := word m.dmem (wtP m + BitVec.ofNat 64 16)

/-- The weights' words (`words`, closure word 8). -/
def wdP (m : MachineData) : BitVec 64 := word m.dmem (fcP m + BitVec.ofNat 64 8)

/-- Task `j`'s segment and block. -/
def sg (m : MachineData) (j : Nat) : BitVec 64 := BitVec.ofNat 64 j / hd m
def gb (m : MachineData) (j : Nat) : BitVec 64 := BitVec.ofNat 64 j % hd m

/-! ## `Layer::state` at a task, over the entry's memory (`LayerState`'s definitions) -/

def lgW (m : MachineData) : Nat := ((m.dmem.get? (wtP m + BitVec.ofNat 64 24)).getD 0).toNat
def heldW (m : MachineData) : Nat := 2 ^ (lgW m % 64) / 2 ^ 9
def wrW (m : MachineData) : BitVec 64 := word m.dmem (wtP m + BitVec.ofNat 64 48)
def vlW (m : MachineData) : BitVec 64 := word m.dmem (wtP m + BitVec.ofNat 64 16)
def vpW (m : MachineData) : BitVec 64 := word m.dmem (wtP m + BitVec.ofNat 64 8)
def sgW (m : MachineData) : BitVec 64 := word m.dmem (wtP m + BitVec.ofNat 64 32)
def idxT (m : MachineData) (j : Nat) : BitVec 64 := if (gb m j).toNat < (wrW m).toNat then gb m j else wrW m
def rndT (m : MachineData) (j : Nat) : BitVec 64 := (sg m j + 1) * sgW m - stp m
def offT (m : MachineData) (j : Nat) : BitVec 64 := 18446744073709538816#64 + rndT m j * 12800#64
def elT (m : MachineData) (j : Nat) : BitVec 64 := vpW m + (idxT m j + idxT m j * 2) * 8#64
def ilT (m : MachineData) (j : Nat) : BitVec 64 := word m.dmem (elT m j + BitVec.ofNat 64 16)
def ipT (m : MachineData) (j : Nat) : BitVec 64 := word m.dmem (elT m j + BitVec.ofNat 64 8)
/-- Task `j`'s block: `layer.task(j)`'s first word. -/
def blkT (m : MachineData) (j : Nat) : BitVec 64 := ipT m j + offT m j <<< 3

/-- The closure's part of the body's precondition: the closure (40 bytes), the layer (16) and the witness (56) data
memory, not wrapping, apart from the stack, the slots and each other. -/
structure BP1 (m : MachineData) : Prop where
  fMap : Mapped m.dmem (fcP m) 40
  fNw : NoWrap (fcP m) 40
  fK : Apart (fcP m) 40 (T0 m) 93896
  fO : Apart (fcP m) 40 (outS m) (oN m)
  lMap : Mapped m.dmem (lyP m) 16
  lNw : NoWrap (lyP m) 16
  lK : Apart (lyP m) 16 (T0 m) 93896
  lO : Apart (lyP m) 16 (outS m) (oN m)
  wMap : Mapped m.dmem (wtP m) 56
  wNw : NoWrap (wtP m) 56
  wK : Apart (wtP m) 56 (T0 m) 93896
  wO : Apart (wtP m) 56 (outS m) (oN m)
  fl : Apart (fcP m) 40 (lyP m) 16
  fwt : Apart (fcP m) 40 (wtP m) 56
  lw : Apart (lyP m) 16 (wtP m) 56
  hdPos : hd m ≠ 0

/-- Task `j`'s part: `Layer::state`'s precondition at `j / held`, `j % held`; the element (24 bytes) data memory,
apart from the stack and the slots. -/
structure TP (m : MachineData) (j : Nat) : Prop where
  hg : (gb m j).toNat < heldW m
  hi : (idxT m j).toNat < (vlW m).toNat
  ho : (offT m j).toNat ≤ (ilT m j).toNat
  hr : ¬(ilT m j - offT m j).toNat ≤ 12799
  eMap : Mapped m.dmem (elT m j) 24
  eNw : NoWrap (elT m j) 24
  eK : Apart (elT m j) 24 (T0 m) 93896
  eO : Apart (elT m j) 24 (outS m) (oN m)

/-! ## The points -/

/-- A frame word's 32 zero words from offset `o`. -/
def Z32 (m : MachineData) (d : DataMem) (o : Nat) : Prop := ∀ x < 32, fw m d (o + 8 * x) = 0

/-- What every point of task `j`'s body keeps: `T48` but its pc and R8. -/
structure Bk (c : Cf) (m : MachineData) (i j : Nat) (st : MachineState) : Prop where
  it : It c m i st
  ge : loN m i ≤ j
  lt : j < hiN m i
  w40 : fw m st.data.dmem 40 = hiV m i
  w48 : fw m st.data.dmem 48 = bP m
  w56 : fw m st.data.dmem 56 = BitVec.ofNat 64 i
  acc : Acc c m i (j - loN m i) st.data.dmem

section
variable [XHostV]

/-- The zeroing loop's head (61): the source zero, rows `t' < t` zero. -/
structure Z61 (k : Nat) (c : Cf) (m : MachineData) (i j t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 61)
  bk : Bk c m i j st
  r8 : st.data.regs.get64 .r8 = BitVec.ofNat 64 j
  lt : t < 130
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 (256 * t)
  src : Z32 m st.data.dmem 6752
  rows : ∀ t' < t, Z32 m st.data.dmem (58592 + 256 * t')

/-- The rows zero (81): `layer.task(j)` next. -/
structure V81 (k : Nat) (c : Cf) (m : MachineData) (i j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 81)
  bk : Bk c m i j st
  r8 : st.data.regs.get64 .r8 = BitVec.ofNat 64 j
  rows : ∀ t' < 130, Z32 m st.data.dmem (58592 + 256 * t')

/-- Back from `Layer::state` (110): the block's slice in RAX, `j + 1` and `j` at frame words 64 and 72. -/
structure R110 (k : Nat) (c : Cf) (m : MachineData) (i j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 110)
  bk : Bk c m i j st
  rax : st.data.regs.get64 .rax = blkT m j
  w64 : fw m st.data.dmem 64 = BitVec.ofNat 64 (j + 1)
  w72 : fw m st.data.dmem 72 = BitVec.ofNat 64 j
  rows : ∀ t' < 130, Z32 m st.data.dmem (58592 + 256 * t')

/-- Back from `memset` (117): `extended` (frame 6752, 51840 bytes) zero, the block's slice at frame word 136, the
weights' words in R13. -/
structure M117 (k : Nat) (c : Cf) (m : MachineData) (i j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 117)
  bk : Bk c m i j st
  r13 : st.data.regs.get64 .r13 = wdP m
  w64 : fw m st.data.dmem 64 = BitVec.ofNat 64 (j + 1)
  w72 : fw m st.data.dmem 72 = BitVec.ofNat 64 j
  w136 : fw m st.data.dmem 136 = blkT m j
  rows : ∀ t' < 130, Z32 m st.data.dmem (58592 + 256 * t')
  ext : ∀ w < 6480, fw m st.data.dmem (6752 + 8 * w) = 0

end

end

end X86.Pilot.NC4BodyModel
