module

public import X86.Auto.BytesOpCuts
public import X86.Pilot.FvPModel

/-!
# `isa::bytes::op`: the contract

`op(w: [u32; 12]) -> Option<Op>` (`crates/isa/src/bytes.rs`): the record's words at RSI (`wl`), the result at RDI.
`Some(op)` when the model's checks pass (`FvPModel.opOk`): the `Op` at the result (`IsaFrom.opAt`, rustc's layout) is
`FvPModel.opOfW` of the words, valid (`IsaFrom.OpOk`); else `None`, the tag byte 255. Only the result's 40 bytes and
the frame are written. The jump table and the byte table `[0, 1, 2]` are the image's (`ImageFacts`).
-/

namespace X86.Auto.BytesOp

open X86 X86.Sym X86.Cfg X86.Pilot.IsaFrom X86.Pilot.FvPModel

@[expose] public section

def wP (m : MachineData) : BitVec 64 := m.regs.get64 .rsi
def outP (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
/-- The frame: the four pushes and the return address, from 32 below the entry RSP. -/
def F (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 32
/-- The record's words. -/
def wl (m : MachineData) : List Nat := (List.range 12).map fun j => u32At m.dmem (wP m) (4 * j)

section
variable [XHostV]

def jtT : BitVec 64 := (Labels.label jtL).toBitVec
def anonT : BitVec 64 := (Labels.label anonL).toBitVec

/-- The precondition: the frame, the record, the result and both tables mapped, not wrapping, pairwise apart; the
tables' contents. -/
structure Pre (m : MachineData) : Prop where
  kLo : 32 ≤ (rspOf m).toNat
  kMap : Mapped m.dmem (F m) 40
  kNw : NoWrap (F m) 40
  wMap : Mapped m.dmem (wP m) 48
  wNw : NoWrap (wP m) 48
  oMap : Mapped m.dmem (outP m) 40
  oNw : NoWrap (outP m) 40
  jMap : Mapped m.dmem jtT 48
  jNw : NoWrap jtT 48
  aMap : Mapped m.dmem anonT 3
  aNw : NoWrap anonT 3
  kw : Apart (F m) 40 (wP m) 48
  ko : Apart (F m) 40 (outP m) 40
  kj : Apart (F m) 40 jtT 48
  ka : Apart (F m) 40 anonT 3
  wo : Apart (wP m) 48 (outP m) 40
  wj : Apart (wP m) 48 jtT 48
  wa : Apart (wP m) 48 anonT 3
  oj : Apart (outP m) 40 jtT 48
  oa : Apart (outP m) 40 anonT 3
  ja : Apart jtT 48 anonT 3
  jt : ∀ t < 6, word m.dmem (jtT + BitVec.ofNat 64 (8 * t)) = (Labels.label (tgtL t)).toBitVec
  an : BytesAt m.dmem anonT [0, 1, 2]

/-- The postcondition: `Some(opOfW w)` valid, or `None`; only the result and the frame written; `Saved`. -/
def Post (m m' : MachineData) : Prop :=
  (opOk (wl m) = true → OpOk m'.dmem (outP m) ∧ opAt m'.dmem (outP m) = opOfW (wl m)) ∧
    (opOk (wl m) = false → byteAt m'.dmem (outP m) 0 = 255) ∧
    SameOutside m.dmem m'.dmem (fun a => InRange (outP m) 40 a ∨ InRange (F m) 32 a) ∧ Saved m m'

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = X86.retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

end

end

end X86.Auto.BytesOp
