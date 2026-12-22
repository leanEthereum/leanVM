module

public import NativeRustcVmArm.Bus.AccumulateSide.Loop4
public import NativeRustcVmArm.Bus.AccumulateSide.Padding

/-! Indexed layout reads and the cubic padding span at `b29`. -/

namespace NativeRustcVmArm.Bus.AccumulateSide

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.AccumulateSide
open NativeVm.Model NativeRustcVmArm.Ring NativeRustcVm.Bus NativeRustcVm.Layout

public section

abbrev tableLayoutRegions (m0 : MachineData) : List (BitVec 64 × Nat) :=
  [(base m0 F, F), (m0.regs.X6.toBitVec, 128)]

variable [Labels] {m0 : MachineData} {L : LayoutW} {rows : Array Nat}
  {bl : List NativeRustcVm.Data.Block} {Fm : Array (Array FormW)} {SL : BusLayoutW}

theorem tableLayoutWf (h : Pre L rows bl Fm SL m0) {m : MachineData} (hk : Kept m0.dmem m.dmem) :
    (Env.ofMachine m (tableLayoutRegions m0)).WF := by
  have hL : InOk m0 m0.regs.X6.toBitVec layoutBytes N :=
    (h.inputOk (m0.regs.X6.toBitVec, layoutBytes) (by simp [inputs])).1
  have hr := ROk.sub (o := 0) (n' := 128) hL (by native_decide) (by native_decide)
  exact wf1 h hk (by simpa only [NativeRustcVm.addr_add_zero] using hr)

theorem matchTableLayout (h : Pre L rows bl Fm SL m0) {j : Nat} (hj : j < bl.length)
    {m : MachineData} (hs : St m0 (TV SL m0 L rows bl Fm j) tableAddKept m) :
    Match (Env.ofMachine m (tableLayoutRegions m0)) sQ m := by
  have hh := Holds.reg0 (rs' := tableLayoutRegions m0) hs.hd (by native_decide) rfl
  have ho := blockOwner h hj
  refine match_ofMachine (sregions := [(368, true), (128, false)]) (regions := tableLayoutRegions m0)
    ⟨rfl, fun _ ↦ Bus.base_aligned h.stack (by native_decide) rfl, rfl, nofun, trivial⟩
    (sp_eval hs.fr.sp (A := 0) [(m0.regs.X6.toBitVec, 128)] (fun _ ↦ 0))
    trivial trivial ⟨?_, trivial⟩ ⟨?_, ?_, trivial⟩
  · change ((Sym.reg .X21).eval (Env.ofMachine m (tableLayoutRegions m0))).toNat < 6
    rw [Holds.evc hh (i := 43) (by native_decide), UInt64.toNat_toBitVec]
    change (blk (BA L rows bl) j).owner.toUInt64.toNat < 6
    rw [Nat.toUInt64, UInt64.toNat_ofNat_of_lt' (by change (blk (BA L rows bl) j).owner < 2 ^ 64; omega)]
    exact ho
  · change (Sym.load 0 56 8).eval (Env.ofMachine m (tableLayoutRegions m0)) = _
    rw [Holds.evc hh (i := 20) (by native_decide)]
    rfl
  · change (Sym.load 0 48 8).eval (Env.ofMachine m (tableLayoutRegions m0)) = _
    rw [Holds.evc hh (i := 21) (by native_decide)]
    rfl

abbrev tableLayoutRead (c : Nat) : Sym :=
  .loadx 1 c (.un (.memExtend ⟨.UXTX, .E3⟩) .W64 (.reg .X21)) 8

theorem tableLayoutWord (h : Pre L rows bl Fm SL m0) {j : Nat} (hj : j < bl.length)
    {m : MachineData} (hs : St m0 (TV SL m0 L rows bl Fm j) tableAddKept m) {c : Nat}
    (hc : c = 32 ∨ c = 80) :
    (tableLayoutRead c).eval (Env.ofMachine m (tableLayoutRegions m0)) =
      (NativeRustcVm.wordOf m0.dmem (m0.regs.X6.toBitVec +
        BitVec.ofNat 64 (c + 8 * (blk (BA L rows bl) j).owner))).toBitVec := by
  let o := (blk (BA L rows bl) j).owner
  let env := Env.ofMachine m (tableLayoutRegions m0)
  let shift := Sym.un (.memExtend ⟨.UXTX, .E3⟩) .W64 (.reg .X21)
  have hh := Holds.reg0 (rs' := tableLayoutRegions m0) hs.hd (by native_decide) rfl
  have ho : o < 6 := blockOwner h hj
  have hw : (Sym.reg .X21).eval env = o.toUInt64.toBitVec := Holds.evc hh (i := 43) (by native_decide)
  have hx : (shift.eval env).toNat = 8 * o := by
    change (UnOp.apply (.memExtend ⟨.UXTX, .E3⟩) .W64 ((Sym.reg .X21).eval env)).toNat = _
    rw [hw]
    interval_cases o <;> rfl
  change env.load 1 (c + (shift.eval env).toNat) 8 = _
  rw [hx]
  change (Sym.load 1 (c + 8 * o) 8).eval env = _
  rw [load_rk (m := m) (b := m0.regs.X6.toBitVec) (n := 128) rfl,
    word_in h hs.fr (n := layoutBytes) (by simp [inputs])]
  rcases hc with rfl | rfl <;> change _ ≤ 5168 <;> omega

abbrev tablePaddingGuard : SBool :=
  (SBool.ite (.not (.cmp .ult .W64 (.bin .add .W64 (.reg .X28) (.reg .X29)) (.reg .X29)))
    (.not (.cmp .ult .W64 (.bin .add .W64 (.reg .X28) (.reg .X29)) (.lit 205))) (.lit true)).not

theorem tablePaddingGuard_ok {env : Env} {o : Nat} (ho : o < 6)
    (hstart : env.regs .X29 = (tableWord o 2).toBitVec)
    (hlen : env.regs .X28 = (tableWord o 3).toBitVec) : tablePaddingGuard.eval env = true := by
  simp only [SBool.eval, Sym.eval, hstart, hlen]
  interval_cases o <;> native_decide

theorem tablePaddingPointer {env : Env} {o : Nat}
    (hstart : env.regs .X29 = (tableWord o 2).toBitVec) :
    (Sym.bin .add .W64 (.bin .mul .W64 (.reg .X29) (.lit 24))
      (.label NativeRustcVmArm.Vm.Symbols.rodata11Label)).eval env =
      NativeRustcVmArm.rodataAddr .padding + BitVec.ofNat 64 (24 * (tableWord o 2).toNat) := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hstart, NativeRustcVmArm.rodataAddr,
    NativeRustcVmArm.itemLabel]
  rw [BitVec.add_comm, BitVec.ofNat_mul, BitVec.mul_comm, ← UInt64.toNat_toBitVec (tableWord o 2),
    BitVec.ofNat_toNat]
  simp

end
end NativeRustcVmArm.Bus.AccumulateSide
