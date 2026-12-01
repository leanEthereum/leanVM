module

public import X86.Pilot.TWPTurn
public meta import X86.Code.F.Table_write_pairs_5f5a922d
public meta import X86.Sym

/-!
# `write_pairs`: the reduction and the return

`w104` reduces each accumulated word pair (`F128Unreduced::reduce`, `ReduceMap.red64`) into the result (region 1),
pops and returns (`tail`); its leaf that exits the first inner turn is refuted by the flag's bit (`flag_set`).
-/

namespace X86.Pilot.TWP

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.TWPWalks
open X86.Pilot.TransposeProg (mapped_in fresh_none inN)
open X86.Code.F.Table_write_pairs_5f5a922d
open X86.Pilot.ReduceMap (red64)

@[expose] public section

theorem flag_set [Labels] (E : Env) : flagC.eval E = true := by
  show (!(low .W8 (BinOp.apply .and .W8 (UnOp.apply .trunc .W32 (BinOp.apply .merge .W8 (E.regs .r10)
    (BitVec.ofNat 64 1))) (BitVec.ofNat 64 1)) == low .W8 (BitVec.ofNat 64 0))) = true
  rw [Bool.not_eq_true', beq_eq_false_iff_ne]
  intro h
  have := congrArg (fun v => v.getLsbD 0) h
  simp [BinOp.apply, UnOp.apply, low, ext, BitVec.replaceLow, Width.bits] at this
  rw [BitVec.getElem_append] at this
  simp at this

theorem redS_eq (lo hi : Sym) : TWPWalks.redS lo hi = ReduceMap.redS lo hi := rfl

theorem cs_pop {q : Reg64} (hq : calleeSaved q = true) : q ∈ popL.map Prod.fst := by
  cases q <;> simp_all [calleeSaved, popL]

section
variable [AllocModel] [XHostV]

/-- The environment of `w104`. -/
abbrev E104 (m : MachineData) (st : MachineState) : Env :=
  Env.ofMachine st.data [(B0 m, 352), (resP m, 32)] (fun _ => 0) 0

end

end

end X86.Pilot.TWP
