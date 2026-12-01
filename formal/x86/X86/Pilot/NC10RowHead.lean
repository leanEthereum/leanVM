module

public import X86.Pilot.NC10RowCall
public import X86.Pilot.NC10RowTail

/-!
# `New_call_10`'s row: its head (`w116`)

From the rows loop's head, the row `R = 4096 t + 64 j + i` against `n_rows`: to the padding (283) or the trace row
(129), `AtH` at either (R14 the width, R15 the row, the words 256 and 264 written).
-/

namespace X86.Pilot.NC10RowHead

open X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Code.F.New_call_f142c997 X86.Pilot.NC10Model X86.Pilot.NC10StageModel
open X86.Pilot.NC10Entry X86.Pilot.NC10StageKit X86.Pilot.NC10StageCols X86.Pilot.NC10RowModel X86.Pilot.NC10RowCuts
open X86.Pilot.NC10RowKit X86.Pilot.NC10RowPre X86.Pilot.NC10RowWalks X86.Pilot.NC10RowCall

@[expose] public section

/-- `CMP` of numbers below `2 ^ 64`. -/
theorem ult_nat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    CmpOp.apply .ult .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

variable [AllocModel] [XHostV]

/-- A row's `Fix` at its head. -/
theorem fix116 {k : Nat} {cv : Cv} {m : MachineData} {t j : Nat} {c p : BitVec 64} {i : Nat} {st : MachineState}
    (h : At116 k cv m t j c p i st) : Fix cv m t j c p i st :=
  ⟨h.base.lo, h.base.hi, h.base.jlt, h.ilt, h.base.rsp, h.base.stg, h.base.frame, h.base.done, h.base.cur, h.stgd⟩

/-- **Past the row's head** (directive `q`, 283 or 129): R12 the rows left, R13 the row's values, R14 and RBX the
width, R15 the row, RDX `&padding`; the row's words. -/
structure AtH (k : Nat) (cv : Cv) (m : MachineData) (t j : Nat) (c p : BitVec 64) (i q : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + q)
  fix : Fix cv m t j c p i st
  r12 : reg st.data .r12 = BitVec.ofNat 64 (sl m t j - i)
  r13 : reg st.data .r13 = vP m p i
  r14 : reg st.data .r14 = BitVec.ofNat 64 (widthOf m)
  r15 : reg st.data .r15 = BitVec.ofNat 64 (rowOf t j i)
  rbx : reg st.data .rbx = BitVec.ofNat 64 (widthOf m)
  rdx : reg st.data .rdx = cw m 64
  cf : CallFrame m (G m) (wsW m t c p j i) st.data

/-- The head's environment: the frame, `n_rows`. -/
abbrev E116 (d m : MachineData) : Env := Env.ofMachine d [(G m, 392), (cw m 8, 8)] (fun _ => 0) 0

end

end X86.Pilot.NC10RowHead
