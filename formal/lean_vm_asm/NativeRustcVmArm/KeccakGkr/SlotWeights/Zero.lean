module

public import NativeRustcVmArm.KeccakGkr.SlotWeights.Pro
public import NativeRustcVmArm.KeccakGkr.SlotWeights.SegA

/-! Initialize the row and lay out the kernel factors for `b3`. -/

namespace NativeRustcVmArm.KeccakGkr.SlotWeights

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeVm.Model
open NativeRustcVmArm.Vm.SlotWeights
open NativeRustcVmArm.Bus.Gkr (at_pc reg_of)
open NativeRustcVm.KeccakGkr (slotRowPrefix_zero)

public section

variable [Host] {k : Nat} {m0 : MachineData} {segment weights slots : Array EW}
private theorem row_zeros {env : Env} {S : SState} {m : MachineData} {r : BitVec 64}
    (hm : Match env S m) (hb : env.regions[1]? = some (r, 1024))
    (hz : ∀ i : Fin 64, ∀ j : Fin 8,
      findWrite 1 (16 * i.val + j.val) S.mem = some (.lit 0, j.val) ∧
      findWrite 1 (16 * i.val + 8 + j.val) S.mem = some (.lit 0, j.val)) :
    ElemsAt m.dmem r (fun _ ↦ 0) 64 := by
  intro i hi
  change NativeRustcVm.EWAt m.dmem (r + BitVec.ofNat 64 (16 * i)) 0
  have hw := KeccakGkr.Match.ewAt_write hm (o := 16 * i) hb (by omega) (v0 := .lit 0) (v1 := .lit 0)
    (fun j hj ↦ (hz ⟨i, hi⟩ ⟨j, hj⟩).1) (fun j hj ↦ (hz ⟨i, hi⟩ ⟨j, hj⟩).2)
  have hw' : NativeRustcVm.EWAt m.dmem (r + BitVec.ofNat 64 (16 * i)) (⟨0, 0⟩ : EW) := hw
  have hzero : (⟨0, 0⟩ : EW) = 0 := rfl
  rwa [hzero] at hw'

private theorem frame_writes {env : Env} {S : SState} {m : MachineData}
    (_hm : Match env S m)
    (hw : S.mem.all (fun w ↦ decide ((w.r = 0 ∧ w.off + w.n ≤ 112) ∨ (w.r = 1 ∧ w.off + w.n ≤ 1024))) = true) :
    ∀ w ∈ S.mem, (w.r = 0 ∧ w.off + w.n ≤ 112) ∨ (w.r = 1 ∧ w.off + w.n ≤ 1024) :=
  fun w h ↦ of_decide_eq_true (List.all_eq_true.mp hw w h)

private theorem kept_word {m m' : MachineData} {S : SState} {r : BitVec 64} {o : Nat} {x : UInt64}
    (hm : Match (Env.ofMachine m [(fb m0, 208), (r, 1024)]) S m')
    (hwf : (Env.ofMachine m [(fb m0, 208), (r, 1024)]).WF)
    (ho : o + 8 ≤ 208)
    (hc : S.mem.all (fun w ↦ decide ((w.r = 0 ∧ (w.off + w.n ≤ o ∨ o + 8 ≤ w.off)) ∨
      (w.r ≠ 0 ∧ w.off + w.n ≤ ([208, 1024][w.r]?).getD 0))) = true)
    (h : NativeRustcVm.WordAt m.dmem (localAddr m0 o) x) :
    NativeRustcVm.WordAt m'.dmem (localAddr m0 o) x :=
  Bus.Gkr.keep_block hm hwf (sizes := [208, 1024]) rfl (r := 0) rfl (L := 8) ho
    (fun w hw ↦ of_decide_eq_true (List.all_eq_true.mp hc w hw))
    (by rw [NativeRustcVm.length_wordBytes]) h

/-- The kernel succeeded: record its return tag and initialize the opening row. -/
theorem initializeRow (hp : Placed code k) (h : Context m0 segment weights slots) {m : MachineData}
    (p : Prologue m0 m segment) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + b3Offset) ∧
      Lane m0 st.data (eqKernel segment) weights slots 0) ⟨m, Host.addrOf (k + b1Offset)⟩ := by
  have hn := h.stack.2.1
  have fw := Bus.wf_frame h.stack frame_le p.frame.kept
  have mm := Bus.match_frame h.stack frame_le rfl p.frame.sp
  refine exec_then (b1_in_code.trans hp.1 (by simp [b1])) e1 fw mm fun st hm hpc ↦ ?_
  have hb : Body m0 st.data := Fr.ofBlockW p.frame mm hm fw rfl rfl (by simp) rfl frame_le hn savedSlots_le
    (fun w hw ↦ Or.inl (by revert w; decide))
  have hz : SBool.eval (Env.ofMachine m [(fb m0, 208)]) (.not (.cmp .eq .W64 (.reg .X0) (.lit 1))) = false := by
    sym_simp
    rw [Env.ofMachine_regs, show m.regs.getXReg .X0 = 1 from p.x0]
    rfl
  have pc1 : st.pc = Host.addrOf (k + b2Offset) := by
    simpa only [PcOk, hz, Bool.false_eq_true, ite_false, Nat.add_assoc, b1_next] using hpc
  have hsame : NativeRustcVm.Layout.Same m.dmem st.data.dmem (localAddr m0 16) 96 :=
    NativeRustcVm.Layout.Same.of_sameOutside (hm.sameOutside fw) fun i hi ↦ by
      rw [NativeRustcVm.addr_add_add]
      exact Bus.Gkr.not_written fw (sizes := [208]) rfl (r := 0) rfl (by omega)
        (fun w hw ↦ Or.inl (by simp at hw; subst w; simp))
  have hs : NativeRustcVm.WordAt st.data.dmem (localAddr m0 64) m0.regs.X3 := by
    have e : NativeRustcVm.Layout.Same m.dmem st.data.dmem (localAddr m0 64) 8 := by
      simpa only [NativeRustcVm.addr_add_add] using hsame.sub (o := 48) (k := 8) (by decide)
    exact NativeRustcVm.Layout.WordAt.of_same p.slotAddr e (by decide)
  have ksz : (eqKernel segment).size = 2 := by rw [NativeVm.Math.Keccak.eqKernel_size, h.segSize]; rfl
  have hk : NativeRustcVm.EWsAt st.data.dmem (localAddr m0 80) (eqKernel segment).toList := by
    have e : NativeRustcVm.Layout.Same m.dmem st.data.dmem (localAddr m0 80) 32 := by
      simpa only [NativeRustcVm.addr_add_add] using hsame.sub (o := 64) (k := 32) (by decide)
    exact NativeRustcVm.Layout.BytesAt.of_same p.kernel e (by
      rw [NativeRustcVm.length_ewsBytes, Array.length_toList, ksz])
  have ht := Bus.wordAt_write hm (r := 0) (o := 8) (v := .reg .X0) rfl (by decide) (by decide)
  have ht1 : NativeRustcVm.WordAt st.data.dmem (localAddr m0 8) 1 := by
    simpa only [Sym.eval, Env.ofMachine_regs, show m.regs.getXReg .X0 = 1 from p.x0,
      UInt64.ofBitVec_toBitVec] using ht
  have r19 : st.data.regs.X19.toBitVec = rowA m0 :=
    (congrArg UInt64.toBitVec (reg_of hm (r := .X19) (r' := .X19) rfl)).trans p.x19
  have r21 : st.data.regs.X21.toBitVec = wA m0 :=
    (congrArg UInt64.toBitVec (reg_of hm (r := .X21) (r' := .X21) rfl)).trans p.x21
  have r23 : st.data.regs.X23 = slots.size.toUInt64 := by
    rw [show st.data.regs.X23 = m.regs.X23 from reg_of hm (r := .X23) (r' := .X23) rfl, p.x23]
    apply UInt64.toBitVec_inj.mp
    apply BitVec.eq_of_toNat_eq
    rw [UInt64.toNat_toBitVec, UInt64.toNat_toBitVec, UInt64.toNat_ofNat', h.slotsLen,
      Nat.mod_eq_of_lt m0.regs.X4.toNat_lt]
  let env := Env.ofMachine st.data [(fb m0, 208), (rowA m0, 1024)]
  have hwf : env.WF := Bus.wf_frame2 h.stack frame_le hb.kept (row_ok h)
    (Areas.apart_stack h.areas List.mem_cons_self)
  have hmatch : Match env zeroS st.data := Bus.Gkr.match_frameW h.stack frame_le rfl hb.sp r19
  have sl : env.load 0 64 8 = (slotsA m0) := load_word hs
  have k0 := load_ew (env := env) (r := 0) (o := 80) (by
    change NativeRustcVm.EWAt st.data.dmem (localAddr m0 80) _
    simpa only [Nat.mul_zero, NativeRustcVm.addr_add_zero] using
      (ewsAt_getD hk (i := 0) (by rw [ksz]; decide)))
  have k1 := load_ew (env := env) (r := 0) (o := 96) (by
    have hh := ewsAt_getD hk (i := 1) (by rw [ksz]; decide)
    rw [NativeRustcVm.addr_add_add] at hh
    exact hh)
  refine exec_at (b2_in_code.trans hp.1 (by simp [b2])) e2 hwf pc1 hmatch fun st2 hm2 pc2 ↦ ?_
  have hw := frame_writes hm2 (by decide)
  have hb2 : Body m0 st2.data := Fr.ofBlockW hb hmatch hm2 hwf rfl rfl (by simp) rfl frame_le hn savedSlots_le
    (fun w hw' ↦ by
      rcases hw w hw' with ⟨hw1, hw2⟩ | ⟨hw1, hw2⟩
      · exact Or.inl ⟨hw1, by omega, fun q hq ↦ Or.inl (Nat.le_trans hw2 (by
          simp only [savedSlots, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))⟩
      · refine Or.inr ⟨by omega, fun b n hbn ↦ ?_⟩
        rw [hw1] at hbn
        have e : b = rowA m0 ∧ n = 1024 := by
          change some (rowA m0, 1024) = some (b, n) at hbn
          simpa using hbn.symm
        obtain ⟨rfl, rfl⟩ := e
        exact ⟨hw2, fun _ hj ↦ NativeRustcVm.inRange_add hj (by have := (row_ok h).2; omega)⟩)
  have w8 := kept_word hm2 hwf (o := 8) (by decide) (by decide) ht1
  have w64 := kept_word hm2 hwf (o := 64) (by decide) (by decide) hs
  have w16 := Bus.wordAt_write hm2 (r := 0) (o := 16) (v := .load 0 104 8) rfl (by decide) (by decide)
  have w24 := Bus.wordAt_write hm2 (r := 0) (o := 24) (v := .load 0 96 8) rfl (by decide) (by decide)
  have w48 := Bus.wordAt_write hm2 (r := 0) (o := 48) (v := .load 0 88 8) rfl (by decide) (by decide)
  have w56 := Bus.wordAt_write hm2 (r := 0) (o := 56) (v := .load 0 80 8) rfl (by decide) (by decide)
  have w32 := Bus.wordAt_write hm2 (r := 0) (o := 32)
    (v := .bin .add .W64 (.load 0 64 8) (.lit 400)) rfl (by decide) (by decide)
  have w72 := Bus.wordAt_write hm2 (r := 0) (o := 72) (v := _) rfl (by decide)
    (fun i hi ↦ by interval_cases i <;> rfl)
  have w40 := Bus.wordAt_write hm2 (r := 0) (o := 40) (v := _) rfl (by decide)
    (fun i hi ↦ by interval_cases i <;> rfl)
  simp only [Sym.eval, k0.1, k0.2, k1.1, k1.2, UInt64.ofBitVec_toBitVec] at w16 w24 w48 w56
  sym_simp at w32
  rw [sl] at w32
  have reg23 : env.regs .X23 = BitVec.ofNat 64 slots.size := congrArg UInt64.toBitVec r23
  have w72' : NativeRustcVm.WordAt st2.data.dmem (localAddr m0 72) slots.size.toUInt64 := by
    sym_simp at w72
    rw [reg23] at w72
    rcases h.slotSizes with e | e <;> rw [e] at w72 ⊢ <;> exact w72
  have w40' : NativeRustcVm.WordAt st2.data.dmem (localAddr m0 40) (slots.size - 25).toUInt64 := by
    sym_simp at w40
    rw [reg23] at w40
    rcases h.slotSizes with e | e <;> rw [e] at w40 ⊢ <;> exact w40
  refine .done _ ⟨by simpa only [PcOk, Nat.add_assoc, b2_next] using pc2,
    ⟨hb2, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro q hq
    simp only [locals, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact w8
    · exact w16
    · exact w24
    · exact w32
    · exact w40'
    · exact w48
    · exact w56
    · exact w64
    · exact w72'
  · rw [show st2.data.regs.X19 = st2.data.regs.getXReg .X19 from rfl, hm2.regs .X19 _ rfl]
    simp [Sym.eval, env]
  · exact congrArg BitVec.toNat (hm2.regs .X20 _ rfl)
  · rw [show cell (wA m0) (64 * 0) = wA m0 by simp [cell]]
    exact (congrArg UInt64.toBitVec (reg_of hm2 (r := .X21) (r' := .X21) rfl)).trans r21
  · exact congrArg BitVec.toNat (hm2.regs .X29 _ rfl)
  · intro i hi
    change NativeRustcVm.EWAt st2.data.dmem (cell (rowA m0) i)
      ((NativeRustcVm.KeccakGkr.slotRowPrefix (eqKernel segment) weights slots 0).getD i 0)
    rw [slotRowPrefix_zero _ _ _ hi]
    exact row_zeros hm2 rfl (by decide +kernel) i hi

end

end NativeRustcVmArm.KeccakGkr.SlotWeights
