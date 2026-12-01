module

public import X86.Auto.JumpHintDemo
public import X86.Pilot.FvPHDec
public import X86.Pilot.IsaFromDefs

/-!
# `isa::bytes::Reader::hint`: the contract

`Reader::hint(&mut self, w: [u32; 11]) -> Option<RHint>` (`crates/isa/src/bytes.rs`): the result (40 bytes) at RDI,
the reader (a slice's pointer and length) at RSI, the record `w` (44 bytes) at RDX. The meaning is `FvPModel.hintR`
over the record's words after its pc, run on the reader's remaining bytes: `Some` is a record `RecOk` for the hint the
model reads (the reader advanced to the bytes the model leaves, a variant's vector a fresh block), `None` is the tag
word `-1` (the registry as it was, up to blocks born and freed). The jump table is the image's (`Pre.jt`).
-/

namespace X86.Auto.Hint

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.IsaFrom X86.Pilot.FvPModel X86.Pilot.FvPH
  X86.Pilot.NodeAggCallees

@[expose] public section

def outP (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
def selfP (m : MachineData) : BitVec 64 := m.regs.get64 .rsi
def wP (m : MachineData) : BitVec 64 := m.regs.get64 .rdx
/-- The frame: the six pushes, the locals and the call slot, from 112 below the entry RSP. -/
def F (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 112
/-- The stack the callees (`Reader::string`, `fill`, `grow_one`, `free`) use below the frame. -/
def cw : Nat := 512

/-- The record's words, its pc first. -/
def wl (m : MachineData) : List Nat := (List.range 11).map fun j => u32At m.dmem (wP m) (4 * j)

/-- The reader's remaining bytes. -/
def rdG (d : DataMem) (m : MachineData) : List UInt8 :=
  bytesOf d (word d (selfP m)) (word d (selfP m + BitVec.ofNat 64 8)).toNat

/-- The result's ten `u32`s (an `RHint`'s 40 bytes). -/
def rvOut (d : DataMem) (m : MachineData) : List Nat := (List.range 10).map fun j => u32At d (outP m) (4 * j)

section
variable [XHostV] [AllocModel]

/-- The reader's data: pointer and length. -/
def rp (m : MachineData) : BitVec 64 := word m.dmem (selfP m)
def rl (m : MachineData) : Nat := (word m.dmem (selfP m + BitVec.ofNat 64 8)).toNat

def jtT : BitVec 64 := (Labels.label X86.Auto.JumpHintDemo.jtL).toBitVec

/-- The precondition: the frame and the callees' window (data memory, apart from the registry), the record, the
reader, the result and the table mapped, not wrapping, pairwise apart and apart from the registry; the table's
contents. -/
structure Pre (m : MachineData) : Prop where
  win : AllocWin m 112 cw
  kMap : Mapped m.dmem (F m) 120
  kNw : NoWrap (F m) 120
  wMap : Mapped m.dmem (wP m) 44
  wNw : NoWrap (wP m) 44
  sMap : Mapped m.dmem (selfP m) 16
  sNw : NoWrap (selfP m) 16
  oMap : Mapped m.dmem (outP m) 40
  oNw : NoWrap (outP m) 40
  jMap : Mapped m.dmem jtT 128
  jNw : NoWrap jtT 128
  kw : Apart (F m) 120 (wP m) 44
  ks : Apart (F m) 120 (selfP m) 16
  ko : Apart (F m) 120 (outP m) 40
  kj : Apart (F m) 120 jtT 128
  ws : Apart (wP m) 44 (selfP m) 16
  wo : Apart (wP m) 44 (outP m) 40
  wj : Apart (wP m) 44 jtT 128
  so : Apart (selfP m) 16 (outP m) 40
  sj : Apart (selfP m) 16 jtT 128
  oj : Apart (outP m) 40 jtT 128
  wG : Apart (wP m) 44 base size
  sG : Apart (selfP m) 16 base size
  oG : Apart (outP m) 40 base size
  kG : Apart (F m) 120 base size
  dMap : Mapped m.dmem (rp m) (rl m)
  dNw : NoWrap (rp m) (rl m)
  dK : rl m ≠ 0 → Apart (rp m) (rl m) (F m) 120
  dO : rl m ≠ 0 → Apart (rp m) (rl m) (outP m) 40
  dW : rl m ≠ 0 → Apart (rp m) (rl m) (winBase m 112 cw) (stack + cw)
  dG : rl m ≠ 0 → Apart (rp m) (rl m) base size
  jt : ∀ t < 16, word m.dmem (jtT + BitVec.ofNat 64 (8 * t)) =
    (Labels.label (X86.Auto.JumpHintDemo.tgts.getD t "")).toBitVec

/-- What `Some`'s block is: where the registry grew, the variant's vector. -/
def NewBlock (rv : List Nat) (q : BitVec 64) : Prop :=
  ∃ o e, rhVec (rv.getD 0 0) = some (o, e) ∧ q = BitVec.ofNat 64 (rw64 rv (o / 4 + 2))

/-- The postcondition. -/
def Post (m m' : MachineData) : Prop :=
  (∀ hv g', (hintR ((wl m).drop 1)).run (rdG m.dmem m) = some (hv, g') →
    RecOk m'.dmem (rvOut m'.dmem m) hv ∧ rdG m'.dmem m = g' ∧
      ∀ q, live m'.dmem q ≠ live m.dmem q → NewBlock (rvOut m'.dmem m) q ∧ live m.dmem q = none) ∧
  ((hintR ((wl m).drop 1)).run (rdG m.dmem m) = none → u32At m'.dmem (outP m) 0 = 4294967295 ∧
    ∀ q, live m'.dmem q = live m.dmem q ∨ (live m'.dmem q = none ∧ m.dmem.get? q = none)) ∧
  SameOutside m.dmem m'.dmem (fun a => InRange (outP m) 40 a ∨ InRange (selfP m) 16 a ∨ InRange (F m) 112 a ∨
    InRange (winBase m 112 cw) (stack + cw) a ∨ InRange base size a ∨ m.dmem.get? a = none) ∧ Saved m m'

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = X86.retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

end

end

end X86.Auto.Hint
