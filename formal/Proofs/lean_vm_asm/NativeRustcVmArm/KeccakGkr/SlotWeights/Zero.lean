module

public import NativeRustcVmArm.KeccakGkr.SlotWeights.Pro

/-! Initialize the row and lay out the kernel factors for `b3`. -/

namespace NativeRustcVmArm.KeccakGkr.SlotWeights

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeVm.Model
open NativeRustcVmArm.Vm.SlotWeights
open NativeRustcVmArm.Bus.Gkr (at_pc reg_of)
open NativeRustcVm.KeccakGkr (slotRowPrefix_zero)

public section

variable [Host] {k : Nat} {m0 : MachineData} {segment weights slots : Array EW}
abbrev locals (m0 : MachineData) (slots : Array EW) : List (Nat × UInt64) :=
  [(8, 1), (16, UInt64.ofBitVec (cell (slotsA m0) 25)), (24, (slots.size - 25).toUInt64),
    (32, UInt64.ofBitVec (rowA m0 + 16#64)), (40, UInt64.ofBitVec (cell (slotsA m0) slots.size)),
    (48, slots.size.toUInt64), (56, 0), (64, m0.regs.X3)]

structure Fixed (m0 m : MachineData) (segments slots : Array EW) : Prop where
  words : ∀ p ∈ locals m0 slots, NativeRustcVm.WordAt m.dmem (localAddr m0 p.1) p.2
  kernel : NativeRustcVm.EWsAt m.dmem (localAddr m0 80) segments.toList

structure Lane (m0 m : MachineData) (segments weights slots : Array EW) (lane : Nat) : Prop where
  frame : Body m0 m
  fixed : Fixed m0 m segments slots
  remaining : m.regs.X22.toNat = 1600 - 64 * lane
  laneNum : m.regs.X24.toNat = lane
  weightsPtr : m.regs.X20.toBitVec = cell (wA m0) (64 * lane)
  scratchPtr : m.regs.X23.toBitVec = localAddr m0 128
  row : ElemsAt m.dmem (rowA m0) (fun i ↦
    (NativeRustcVm.KeccakGkr.slotRowPrefix segments weights slots lane).getD i 0) 64

private theorem row_zeros {env : Env} {S : SState} {m : MachineData} {r : BitVec 64}
    (hm : Match env S m) (hb : env.regions[1]? = some (r, 1536))
    (hz : ∀ i : Fin 64, ∀ j : Fin 8,
      findWrite 1 (24 * i.val + j.val) S.mem = some (.lit 0, j.val) ∧
      findWrite 1 (24 * i.val + 8 + j.val) S.mem = some (.lit 0, j.val) ∧
      findWrite 1 (24 * i.val + 16 + j.val) S.mem = some (.lit 0, j.val)) :
    ElemsAt m.dmem r (fun _ ↦ 0) 64 := by
  intro i hi
  change NativeRustcVm.EWAt m.dmem (r + BitVec.ofNat 64 (24 * i)) (⟨0, 0, 0⟩ : EW)
  have hw := KeccakGkr.Match.ewAt_write hm (o := 24 * i) hb (by omega)
    (v0 := .lit 0) (v1 := .lit 0) (v2 := .lit 0)
    (fun j hj ↦ (hz ⟨i, hi⟩ ⟨j, hj⟩).1)
    (fun j hj ↦ (hz ⟨i, hi⟩ ⟨j, hj⟩).2.1)
    (fun j hj ↦ (hz ⟨i, hi⟩ ⟨j, hj⟩).2.2)
  exact hw

private theorem zero_writes {env : Env} {S : SState} {m : MachineData} (_ : Match env S m)
    (h : S.mem.all (fun w ↦ decide
      ((w.r = 0 ∧ w.off + w.n ≤ 64) ∨ (w.r = 1 ∧ w.off + w.n ≤ 1536))) = true) :
    ∀ w ∈ S.mem, (w.r = 0 ∧ w.off + w.n ≤ 64) ∨ (w.r = 1 ∧ w.off + w.n ≤ 1536) :=
  fun w hw ↦ of_decide_eq_true (List.all_eq_true.mp h w hw)

private def remainder : Sym :=
  .bin .and .W64 (.bin .sub .W32 (.reg .X23) (.bin .mul .W32
    (.un (.ubfm 10 15) .W32 (.bin .add .W32 (.bin .mul .W32 (.reg .X23) (.lit 41)) (.lit 0)))
    (.lit 25))) (.lit 255)

private def whole : Sym := .bin .sub .W64 (.reg .X23) remainder

private theorem zero_word {env : Env} {S : SState} {m : MachineData} {o : Nat} {v : Sym}
    {a : BitVec 64} {n : Nat} (hm : Match env S m) (ha : env.regions[0]? = some (a, n))
    (ho : o + 8 ≤ n) (hv : ∀ i : Fin 8, findWrite 0 (o + i.val) S.mem = some (v, i.val)) :
    NativeRustcVm.WordAt m.dmem (a + BitVec.ofNat 64 o) (UInt64.ofBitVec (v.eval env)) :=
  Sumcheck.Match.wordAt_write hm ha ho fun i hi ↦ hv ⟨i, hi⟩

private theorem kept_word {m m' : MachineData} {S : SState} {r : BitVec 64} {o : Nat} {x : UInt64}
    (hm : Match (Env.ofMachine m [(fb m0, 368), (r, 1536)]) S m')
    (hwf : (Env.ofMachine m [(fb m0, 368), (r, 1536)]).WF)
    (ho : o + 8 ≤ 368)
    (hc : S.mem.all (fun w ↦ decide ((w.r = 0 ∧ (w.off + w.n ≤ o ∨ o + 8 ≤ w.off)) ∨
      (w.r ≠ 0 ∧ w.off + w.n ≤ ([368, 1536][w.r]?).getD 0))) = true)
    (h : NativeRustcVm.WordAt m.dmem (localAddr m0 o) x) :
    NativeRustcVm.WordAt m'.dmem (localAddr m0 o) x :=
  Bus.Gkr.keep_block hm hwf (sizes := [368, 1536]) rfl (r := 0) rfl (L := 8) ho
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
    (fun w hw ↦ Or.inl (by revert w; native_decide))
  have hz : SBool.eval (Env.ofMachine m [(fb m0, 368)]) (.not (.cmp .eq .W64 (.reg .X0) (.lit 1))) = false := by
    sym_simp
    rw [Env.ofMachine_regs, show m.regs.getXReg .X0 = 1 from p.x0]
    rfl
  have pc1 : st.pc = Host.addrOf (k + b2Offset) := by
    change st.pc = if SBool.eval (Env.ofMachine m [(fb m0, 368)])
        (.not (.cmp .eq .W64 (.reg .X0) (.lit 1))) = true then _ else _ at hpc
    rw [hz] at hpc
    simpa only [Bool.false_eq_true, ite_false, Nat.add_assoc, b1_next] using hpc
  have hsame : NativeRustcVm.Layout.Same m.dmem st.data.dmem (localAddr m0 16) 112 :=
    NativeRustcVm.Layout.Same.of_sameOutside (hm.sameOutside fw) fun i hi ↦ by
      rw [NativeRustcVm.addr_add_add]
      exact Bus.Gkr.not_written fw (sizes := [368]) rfl (r := 0) rfl (by omega)
        (fun w hw ↦ Or.inl (by simp at hw; subst w; simp))
  have hs : NativeRustcVm.WordAt st.data.dmem (localAddr m0 64) m0.regs.X3 := by
    have e : NativeRustcVm.Layout.Same m.dmem st.data.dmem (localAddr m0 64) 8 := by
      simpa only [NativeRustcVm.addr_add_add] using hsame.sub (o := 48) (k := 8) (by native_decide)
    exact NativeRustcVm.Layout.WordAt.of_same p.slotAddr e (by native_decide)
  have ksz : (eqKernel segment).size = 2 := by rw [NativeVm.Math.Keccak.eqKernel_size, h.segSize]; rfl
  have hk : NativeRustcVm.EWsAt st.data.dmem (localAddr m0 80) (eqKernel segment).toList := by
    have e : NativeRustcVm.Layout.Same m.dmem st.data.dmem (localAddr m0 80) 48 := by
      simpa only [NativeRustcVm.addr_add_add] using hsame.sub (o := 64) (k := 48) (by native_decide)
    exact NativeRustcVm.Layout.BytesAt.of_same p.kernel e (by
      rw [NativeRustcVm.length_ewsBytes, Array.length_toList, ksz])
  have ht := Bus.wordAt_write hm (r := 0) (o := 8) (v := .reg .X0) rfl (by native_decide) (by native_decide)
  have ht1 : NativeRustcVm.WordAt st.data.dmem (localAddr m0 8) 1 := by
    simpa only [Sym.eval, Env.ofMachine_regs, show m.regs.getXReg .X0 = 1 from p.x0,
      UInt64.ofBitVec_toBitVec] using ht
  have r22 : st.data.regs.X22.toBitVec = rowA m0 :=
    (congrArg UInt64.toBitVec (reg_of hm (r := .X22) (r' := .X22) rfl)).trans p.rowPtr
  have r20 : st.data.regs.X20.toBitVec = wA m0 :=
    (congrArg UInt64.toBitVec (reg_of hm (r := .X20) (r' := .X20) rfl)).trans p.weightsPtr
  have r23 : st.data.regs.X23 = slots.size.toUInt64 := by
    rw [show st.data.regs.X23 = m.regs.X23 from reg_of hm (r := .X23) (r' := .X23) rfl, p.x23]
    apply UInt64.toBitVec_inj.mp
    apply BitVec.eq_of_toNat_eq
    rw [UInt64.toNat_toBitVec, UInt64.toNat_toBitVec, UInt64.toNat_ofNat', h.slotsLen,
      Nat.mod_eq_of_lt m0.regs.X4.toNat_lt]
  let env := Env.ofMachine st.data [(fb m0, 368), (rowA m0, 1536)]
  have hwf : env.WF := Bus.wf_frame2 h.stack frame_le hb.kept (row_ok h)
    (Areas.apart_stack h.areas List.mem_cons_self)
  have hmatch : Match env zeroS st.data := Bus.Gkr.match_frameW h.stack frame_le rfl hb.sp r22
  have sl : env.load 0 64 8 = (slotsA m0) := load_word hs
  refine exec_at (b2_in_code.trans hp.1 (by simp [b2])) e2 hwf pc1 hmatch fun st2 hm2 pc2 ↦ ?_
  have hw := zero_writes hm2 (by native_decide)
  have hb2 : Body m0 st2.data := Fr.ofBlockW hb hmatch hm2 hwf rfl rfl (by simp) rfl frame_le hn savedSlots_le
    (fun w hw' ↦ by
      rcases hw w hw' with ⟨hw1, hw2⟩ | ⟨hw1, hw2⟩
      · exact Or.inl ⟨hw1, by omega, fun q hq ↦ Or.inl (Nat.le_trans hw2 (by
          simp only [savedSlots, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> native_decide))⟩
      · refine Or.inr ⟨by omega, fun b n hbn ↦ ?_⟩
        rw [hw1] at hbn
        have e : b = rowA m0 ∧ n = 1536 := by
          change some (rowA m0, 1536) = some (b, n) at hbn
          simpa using hbn.symm
        obtain ⟨rfl, rfl⟩ := e
        exact ⟨hw2, fun _ hj ↦ NativeRustcVm.inRange_add hj (by have := (row_ok h).2; omega)⟩)
  have w8 := kept_word hm2 hwf (o := 8) (by native_decide) (by native_decide) ht1
  have w64 := kept_word hm2 hwf (o := 64) (by native_decide) (by native_decide) hs
  have w16 := zero_word hm2 (o := 16) (v := .bin .add .W64 (.load 0 64 8) (.lit 600))
    rfl (by native_decide) (by native_decide)
  have w24 := zero_word hm2 (o := 24) (v := .bin .sub .W64 whole (.lit 25))
    rfl (by native_decide) (by native_decide)
  have w32 := zero_word hm2 (o := 32) (v := .ptr 1 16) rfl (by native_decide) (by native_decide)
  have w40 := zero_word hm2 (o := 40)
    (v := .bin .add .W64 (.bin .mul .W64 whole (.lit 24)) (.load 0 64 8))
    rfl (by native_decide) (by native_decide)
  have w48 := zero_word hm2 (o := 48) (v := whole) rfl (by native_decide) (by native_decide)
  have w56 := zero_word hm2 (o := 56) (v := remainder) rfl (by native_decide) (by native_decide)
  have hkeep : NativeRustcVm.Layout.Same st.data.dmem st2.data.dmem (localAddr m0 80) 48 :=
    NativeRustcVm.Layout.Same.of_sameOutside (hm2.sameOutside hwf) fun i hi ↦ by
      rw [NativeRustcVm.addr_add_add]
      exact Bus.Gkr.not_written hwf (sizes := [368, 1536]) rfl (r := 0) rfl (by omega)
        (fun w hh ↦ by
          rcases hw w hh with ⟨h0, hn⟩ | ⟨h1, hn⟩
          · exact Or.inl ⟨h0, Or.inl (by omega)⟩
          · exact Or.inr ⟨by omega, by simpa [h1] using hn⟩)
  have hk2 := NativeRustcVm.Layout.BytesAt.of_same hk hkeep (by
    rw [NativeRustcVm.length_ewsBytes, Array.length_toList, ksz])
  have reg23 : env.regs .X23 = BitVec.ofNat 64 slots.size := congrArg UInt64.toBitVec r23
  refine .done _ ⟨by simpa only [PcOk, Nat.add_assoc, b2_next] using pc2,
    ⟨hb2, ⟨?_, hk2⟩, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro q hq
    simp only [locals, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact w8
    · have he : (.bin .add .W64 (.load 0 64 8) (.lit 600) : Sym).eval env =
          cell (slotsA m0) 25 := by sym_simp; rw [sl]
      rw [he] at w16
      exact w16
    · have he : (.bin .sub .W64 whole (.lit 25) : Sym).eval env =
          (slots.size - 25).toUInt64.toBitVec := by
        simp only [whole, remainder]
        sym_simp
        rw [reg23]
        rcases h.slotSizes with e | e <;> rw [e] <;> native_decide
      rw [he, UInt64.ofBitVec_toBitVec] at w24
      exact w24
    · exact w32
    · have he : (.bin .add .W64 (.bin .mul .W64 whole (.lit 24)) (.load 0 64 8) : Sym).eval env =
          cell (slotsA m0) slots.size := by
        simp only [whole, remainder]
        sym_simp
        rw [reg23, sl, BitVec.add_comm]
        rcases h.slotSizes with e | e <;> rw [e] <;> rfl
      rw [he] at w40
      exact w40
    · have he : whole.eval env = slots.size.toUInt64.toBitVec := by
        simp only [whole, remainder]
        sym_simp
        rw [reg23]
        rcases h.slotSizes with e | e <;> rw [e] <;> native_decide
      rw [he, UInt64.ofBitVec_toBitVec] at w48
      exact w48
    · have he : remainder.eval env = 0#64 := by
        simp only [remainder]
        sym_simp
        rw [reg23]
        rcases h.slotSizes with e | e <;> rw [e] <;> native_decide
      rw [he] at w56
      exact w56
    · exact w64
  · exact congrArg BitVec.toNat (hm2.regs .X22 _ rfl)
  · exact congrArg BitVec.toNat (hm2.regs .X24 _ rfl)
  · have e : st2.data.regs.X20.toBitVec = wA m0 :=
      (congrArg UInt64.toBitVec (reg_of hm2 (r := .X20) (r' := .X20) rfl)).trans r20
    simpa only [cell, Nat.mul_zero, NativeRustcVm.addr_add_zero] using e
  · exact hm2.regs .X23 _ rfl
  · intro i hi
    change NativeRustcVm.EWAt st2.data.dmem (cell (rowA m0) i)
      ((NativeRustcVm.KeccakGkr.slotRowPrefix (eqKernel segment) weights slots 0).getD i 0)
    rw [slotRowPrefix_zero _ _ _ hi]
    exact row_zeros hm2 rfl (by native_decide) i hi

end

end NativeRustcVmArm.KeccakGkr.SlotWeights
