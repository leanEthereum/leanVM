module

public import NativeRustcVmArm.KeccakGkr.SlotWeights.Step

/-! A lane's slot coefficients, one for each segment present in the input slice. -/

namespace NativeRustcVmArm.KeccakGkr.SlotWeights

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeVm.Model
open NativeRustcVmArm.Vm.SlotWeights
open NativeRustcVm.KeccakGkr (slotLaneFactor slotRowPrefix)
open NativeRustcVm.Layout (Same)
open NativeRustcVm (Region WordAt)

@[expose] public section

/-- The order rustc loads the segment coefficients and pointers for the two factors. -/
def locals (m0 : MachineData) (segments slots : Array EW) : List (Nat × UInt64) :=
  [(8, 1), (16, (segments.getD 1 0).c1), (24, (segments.getD 1 0).c0),
    (32, UInt64.ofBitVec (cell (slotsA m0) 25)), (40, (slots.size - 25).toUInt64),
    (48, (segments.getD 0 0).c1), (56, (segments.getD 0 0).c0),
    (64, m0.regs.X3), (72, slots.size.toUInt64)]

structure Lane (m0 m : MachineData) (segments weights slots : Array EW) (lane : Nat) : Prop where
  frame : Body m0 m
  words : Bus.FrameWords m.dmem (fb m0) (locals m0 segments slots)
  x19 : m.regs.X19.toBitVec = rowA m0
  x20 : m.regs.X20.toNat = 1600 - 64 * lane
  x21 : m.regs.X21.toBitVec = cell (wA m0) (64 * lane)
  x29 : m.regs.X29.toNat = lane
  row : ElemsAt m.dmem (rowA m0) (fun i ↦ (slotRowPrefix segments weights slots lane).getD i 0) 64

end

public section

variable {m0 m : MachineData} {segment segments weights slots : Array EW} {lane : Nat}

theorem locals_le (m0 : MachineData) (segments slots : Array EW) :
    ∀ q ∈ locals m0 segments slots, q.1 + 8 ≤ 208 := by
  intro q hq
  simp only [locals, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem keep_words {d d' : DataMem} (p : Bus.FrameWords d (fb m0) (locals m0 segments slots))
    (hs : Same d d' (fb m0) 208) : Bus.FrameWords d' (fb m0) (locals m0 segments slots) :=
  fun q hq ↦ NativeRustcVm.Layout.WordAt.of_same (p q hq) (hs.sub (locals_le _ _ _ q hq)) (by decide)

theorem Lane.keep {m' : MachineData} (p : Lane m0 m segments weights slots lane)
    (hb : Body m0 m') (hs : Same m.dmem m'.dmem (fb m0) 208)
    (hk : Bus.KeepRegs [.X19, .X20, .X21, .X29] m m')
    (hr : ElemsAt m'.dmem (rowA m0) (fun i ↦ (slotRowPrefix segments weights slots lane).getD i 0) 64) :
    Lane m0 m' segments weights slots lane :=
  ⟨hb, keep_words p.words hs,
    (congrArg UInt64.toBitVec (hk .X19 (by simp))).trans p.x19,
    (congrArg UInt64.toNat (hk .X20 (by simp))).trans p.x20,
    (congrArg UInt64.toBitVec (hk .X21 (by simp))).trans p.x21,
    (congrArg UInt64.toNat (hk .X29 (by simp))).trans p.x29, hr⟩

private def slotGroup (second : Bool) : Nat := if second then 25 else 0
private def segIndex (second : Bool) : Nat := if second then 1 else 0
private def ptrOff (second : Bool) : Nat := if second then 32 else 64
private def lowOff (second : Bool) : Nat := if second then 24 else 56
private def highOff (second : Bool) : Nat := if second then 16 else 48
private def factorBlock (second : Bool) : List Directive := if second then b7 else b5
private def factorOffset (second : Bool) : Nat := if second then b7Offset else b5Offset
private def afterOffset (second : Bool) : Nat := if second then b8Offset else b6Offset

private theorem factor_next (second : Bool) :
    factorOffset second + (factorBlock second).length = afterOffset second := by
  cases second
  · exact b5_next
  · exact b7_next

private theorem factor_exec (second : Bool) :
    ∃ S, exec (factorBlock second) (laneSlotS (ptrOff second)) =
        some (S, .call NativeRustcVmArm.Vm.EWMul.entryLabel) ∧
      S.sp = .ptr 0 0 ∧ S.mem = [] ∧
      S.reg .X0 = some (.load 0 (lowOff second) 8) ∧
      S.reg .X1 = some (.load 0 (highOff second) 8) ∧
      S.reg .X2 = some (.load 1 0 8) ∧ S.reg .X3 = some (.load 1 8 8) ∧
      [.X19, .X20, .X21, .X27, .X28, .X29].all (fun r ↦ S.reg r == some (.reg r)) = true := by
  cases second
  · exact ⟨_, e5, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨_, e7, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

variable [Host] {k : Nat}

/-- Multiply one segment coefficient by the corresponding slot weight of this lane. -/
private theorem factor_run (hp : Placed code k) (h : Context m0 segment weights slots)
    (hmul : Spec (label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (p : Lane m0 m segments weights slots lane) (second : Bool)
    (hi : slotGroup second + lane < slots.size) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + afterOffset second) ∧
      Lane m0 st.data segments weights slots lane ∧
      Bus.KeepRegs [.X27, .X28] m st.data ∧
      ewRet st.data = segments.getD (segIndex second) 0 * slots.getD (slotGroup second + lane) 0)
      ⟨m, Host.addrOf (k + factorOffset second)⟩ := by
  let wa := cell (slotsA m0) (slotGroup second + lane)
  let env := Env.ofMachine m [(fb m0, 208), (wa, 16)]
  let coeff := segments.getD (segIndex second) 0
  let value := slots.getD (slotGroup second + lane) 0
  have hwok : Region.Ok m0.dmem (ewsRegion (slotsA m0) slots.size) :=
    Areas.ok h.areas (Or.inr (by simp))
  have waok := sub_ok hwok (o := 16 * (slotGroup second + lane)) (n := 16) (by omega)
  have hfN := base_noWrap (m0 := m0) (F := 208) (Nat.le_trans frame_le h.stack.2.1)
  have ha := apart_frame h.stack.2.1 frame_le
    (Areas.stack_rs h.areas (r := ewsRegion (slotsA m0) slots.size) (by simp)).symm
  change Apart (slotsA m0) (16 * slots.size) (fb m0) 208 at ha
  have hwa : Apart wa 16 (fb m0) 208 := by
    have he := Apart.sub (o := 16 * (slotGroup second + lane)) (n := 16) (o' := 0) (n' := 208)
      ha hwok.2 hfN (by omega) (by decide) (by decide) (by decide)
    simpa only [NativeRustcVm.addr_add_zero] using he
  have hwf : env.WF := Env.wf_of
    ⟨⟨fun i hi ↦ p.frame.kept _ (frame_mapped h.stack frame_le i hi), hfN⟩,
      ⟨fun i hi ↦ p.frame.kept _ (waok.1 i hi), waok.2⟩, trivial⟩
    (List.Pairwise.cons (fun x hx ↦ by simp at hx; subst x; exact hwa.symm) (List.pairwise_singleton _ _))
  have wp : WordAt m.dmem (fb m0 + BitVec.ofNat 64 (ptrOff second))
      (UInt64.ofBitVec (cell (slotsA m0) (slotGroup second))) := by
    apply p.words ((ptrOff second), UInt64.ofBitVec (cell (slotsA m0) (slotGroup second)))
    cases second <;> simp [ptrOff, slotGroup, locals]
    rfl
  have lp : env.load 0 (ptrOff second) 8 = (cell (slotsA m0) (slotGroup second)) := load_word wp
  have xl : (m.regs.getXReg .X29).toBitVec = BitVec.ofNat 64 lane := by
    apply BitVec.eq_of_toNat_eq
    change m.regs.X29.toNat = _
    rw [p.x29, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    rw [← p.x29]; exact m.regs.X29.toNat_lt
  have hlane64 : lane < 2 ^ 64 := by rw [← p.x29]; exact m.regs.X29.toNat_lt
  have hsh : UnOp.apply (.shift .LSL 4) .W64 (BitVec.ofNat 64 lane) = BitVec.ofNat 64 (16 * lane) := by
    apply BitVec.eq_of_toNat_eq
    simp only [UnOp.apply, shiftW, low_W64, ext_W64, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega : lane < 2 ^ 64)]
    congr 1
    omega
  have hm : Match env (laneSlotS (ptrOff second)) m := by
    refine match_ofMachine ⟨rfl, fun _ ↦ frame_aligned h.stack frame_le (by decide),
      ⟨rfl, nofun, trivial⟩⟩ (by rw [p.frame.sp]; simp [Sym.eval]) trivial trivial trivial ⟨?_, trivial⟩
    show (Sym.bin .add .W64 (.load 0 (ptrOff second) 8) (.un (.shift .LSL 4) .W64 (.reg .X29))).eval env =
      wa + BitVec.ofInt 64 0
    simp only [Sym.eval]
    rw [lp, show env.regs .X29 = _ from xl, hsh]
    simp only [BinOp.apply, low_W64, ext_W64, NativeRustcVm.addr_add_add]
    show (slotsA m0 + BitVec.ofNat 64 (16 * slotGroup second + 16 * lane)) = wa + 0#64
    rw [BitVec.add_zero, ← Nat.mul_add]
  have hlo : WordAt m.dmem (fb m0 + BitVec.ofNat 64 (lowOff second)) coeff.c0 := by
    apply p.words (lowOff second, coeff.c0)
    cases second <;> simp [lowOff, segIndex, locals, coeff]
  have hhi : WordAt m.dmem (fb m0 + BitVec.ofNat 64 (highOff second)) coeff.c1 := by
    apply p.words (highOff second, coeff.c1)
    cases second <;> simp [highOff, segIndex, locals, coeff]
  have hval : NativeRustcVm.EWAt m.dmem wa value := ewsAt_getD (Body.slots_data h p.frame) hi
  have lv := load_ew (env := env) (r := 1) (o := 0) (x := value) (by
    change NativeRustcVm.EWAt m.dmem (wa + BitVec.ofNat 64 0) value
    rwa [NativeRustcVm.addr_add_zero])
  obtain ⟨S, hcert, hsp, hmem, h0, h1, h2, h3, hk⟩ := factor_exec second
  have place : (factorBlock second).IsInfixAt Host.prog (k + factorOffset second) := by
    cases second
    · exact b5_in_code.trans hp.1 (by simp [b5])
    · exact b7_in_code.trans hp.1 (by simp [b7])
  refine exec_then place hcert hwf hm fun st hm' hpc ↦ ?_
  rw [Nat.add_assoc, factor_next] at hpc
  have hb : Body m0 st.data := Fr.ofBlock p.frame hm hm' hwf rfl hmem hsp (by simp)
  have hd : st.data.dmem = m.dmem := hm'.dmem_eq hwf hmem
  have kr := Bus.KeepRegs.of_block hm' hk
  refine call_then hpc hmul (hb.stackOk h.stack (by decide) mul_le) fun st' hpc' hq ↦ .done _ ?_
  have hs := frame_after_mul h hb hq
  rw [hd] at hs
  have hkr (r : XReg) (hr : r ∈ [.X19, .X20, .X21, .X27, .X28, .X29]) :
      st'.data.regs.getXReg r = m.regs.getXReg r := by
    have hc : calleeSaved r = true := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hq.2.2.2.1 r hc, kr r hr]
  refine ⟨hpc', p.keep (keep_after_mul h hb hq) hs (fun r hr ↦ hkr r (by simp at hr ⊢; tauto))
      (row_after_mul h hb hq (hd.symm ▸ p.row)), (fun r hr ↦ hkr r (by simp at hr ⊢; tauto)), ?_⟩
  have e0 : st.data.regs.X0 = coeff.c0 := UInt64.toBitVec_inj.mp ((hm'.regs .X0 _ h0).trans (load_word hlo))
  have e1 : st.data.regs.X1 = coeff.c1 := UInt64.toBitVec_inj.mp ((hm'.regs .X1 _ h1).trans (load_word hhi))
  have e2 : st.data.regs.X2 = value.c0 := UInt64.toBitVec_inj.mp ((hm'.regs .X2 _ h2).trans lv.1)
  have e3 : st.data.regs.X3 = value.c1 := UInt64.toBitVec_inj.mp ((hm'.regs .X3 _ h3).trans lv.2)
  unfold ewRet
  rw [hq.1, hq.2.1, e0, e1, e2, e3]
  rfl

/-- The first segment's lane factor. -/
theorem first_factor (hp : Placed code k) (h : Context m0 segment weights slots)
    (hmul : Spec (label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (p : Lane m0 m segments weights slots lane) (hi : lane < slots.size) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + b6Offset) ∧
      Lane m0 st.data segments weights slots lane ∧
      Bus.KeepRegs [.X27, .X28] m st.data ∧
      ewRet st.data = segments.getD 0 0 * slots.getD lane 0)
      ⟨m, Host.addrOf (k + b5Offset)⟩ := by
  have hr := factor_run hp h hmul p false (show slotGroup false + lane < slots.size by
    simpa only [slotGroup, Bool.false_eq_true, ite_false, Nat.zero_add] using hi)
  simpa only [slotGroup, segIndex, afterOffset, factorOffset, Bool.false_eq_true, ite_false, Nat.zero_add] using hr

/-- The second segment's lane factor. -/
theorem second_factor (hp : Placed code k) (h : Context m0 segment weights slots)
    (hmul : Spec (label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (p : Lane m0 m segments weights slots lane) (hi : 25 + lane < slots.size) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + b8Offset) ∧
      Lane m0 st.data segments weights slots lane ∧
      Bus.KeepRegs [.X27, .X28] m st.data ∧
      ewRet st.data = segments.getD 1 0 * slots.getD (25 + lane) 0)
      ⟨m, Host.addrOf (k + b7Offset)⟩ := by
  have hr := factor_run hp h hmul p true (show slotGroup true + lane < slots.size from hi)
  simpa only [slotGroup, segIndex, afterOffset, factorOffset, ite_true] using hr

end

end NativeRustcVmArm.KeccakGkr.SlotWeights
