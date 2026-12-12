module

public import NativeRustcVmArm.KeccakGkr.SlotWeights.Defs
public import NativeRustcVmArm.Code.Vm.EWMul.Names
public import NativeRustcVmArm.Bus.GkrCommon

/-! One slice update and the induction over the 64 slices of a lane. -/

namespace NativeRustcVmArm.KeccakGkr.SlotWeights

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeVm.Model
open NativeRustcVm.KeccakGkr (slotLaneFactor slotRowPrefix)
open NativeRustcVm.Layout (Same)
open NativeRustcVmArm.Vm.SlotWeights

public section

variable {m0 : MachineData} {segment segments weights slots : Array EW}

private theorem bits_of {x : UInt64} {n : Nat} (h : x.toNat = n) :
    x.toBitVec = BitVec.ofNat 64 n := BitVec.eq_of_toNat_eq (by
  rw [UInt64.toNat_toBitVec, BitVec.toNat_ofNat, ← h]
  exact (Nat.mod_eq_of_lt x.toNat_lt).symm)

private theorem addr_cell (a : BitVec 64) (n i : Nat) :
    cell a n + BitVec.ofNat 64 (16 * i) = cell a (n + i) := by
  rw [cell, cell, NativeRustcVm.addr_add_add, Nat.mul_add]

private theorem below_frame {m : MachineData} (h : Context m0 segment weights slots) (hb : Body m0 m) :
    Apart (stackBelow m ewMulStack) ewMulStack (fb m0) 208 := by
  have hn := h.stack.2.1
  have hN : 208 + ewMulStack ≤ m0.regs.SP.toNat := Nat.le_trans mul_le hn
  unfold Apart
  rw [stackBelow_eq hb.sp hN, base_toNat hN, base_toNat (show 208 ≤ m0.regs.SP.toNat from by omega)]
  omega

private theorem row_avoids_frame {q : BitVec 64} (h : Context m0 segment weights slots)
    (hr : InRange (rowA m0) 1024 q) : ¬InRange (fb m0) 208 q :=
  NativeRustcVm.Apart.not_inRange (row_apart h) (row_ok h).2
    (base_noWrap (Nat.le_trans frame_le h.stack.2.1)) hr

private theorem frame_byte_in {o : Nat} (h : Context m0 segment weights slots) (ho : o < 208) :
    InRange (fb m0) 208 (fb m0 + BitVec.ofNat 64 o) := by
  have hn : (fb m0).toNat + 208 ≤ 2 ^ 64 := base_noWrap (Nat.le_trans frame_le h.stack.2.1)
  exact NativeRustcVm.inRange_add ho (by omega)

theorem keep_after_mul {m m' : MachineData} (h : Context m0 segment weights slots)
    (hb : Body m0 m) (hm : EWMulPost m m') : Body m0 m' :=
  hb.call h.stack.2.1 mul_le (by decide) savedSlots_le (fun _ x ↦ x) (fun _ ↦ row_avoids_frame h)
    hm.2.2.2 (NativeRustcVm.SameOutside.mono hm.2.2.1 (fun _ x ↦ Or.inl x))

theorem frame_after_mul {m m' : MachineData} (h : Context m0 segment weights slots)
    (hb : Body m0 m) (hm : EWMulPost m m') : Same m.dmem m'.dmem (fb m0) 208 := by
  apply Same.of_sameOutside hm.2.2.1
  intro i hi hq
  exact NativeRustcVm.Apart.not_inRange (below_frame h hb)
    (noWrap_stackBelow (hb.stackOk h.stack (by decide) mul_le))
    (base_noWrap (Nat.le_trans frame_le h.stack.2.1)) hq (frame_byte_in h hi)

theorem row_after_mul {m m' : MachineData} {f : Nat → EW}
    (h : Context m0 segment weights slots) (hb : Body m0 m) (hm : EWMulPost m m')
    (hr : ElemsAt m.dmem (rowA m0) f 64) : ElemsAt m'.dmem (rowA m0) f 64 := by
  apply ElemsAt.keep hr hm.2.2.1 _ (row_ok h).2
  intro q hq
  exact NativeRustcVm.Apart.not_inRange
    (hb.apart h.stack.2.1 (Areas.apart_stack h.areas List.mem_cons_self) mul_le)
    (row_ok h).2 (noWrap_stackBelow (hb.stackOk h.stack (by decide) mul_le)) hq

private theorem body_after_store {m m' : MachineData} {i : Nat}
    (h : Context m0 segment weights slots) (hb : Body m0 m) (hi : i < 64)
    (hsp : m'.regs.SP = m.regs.SP) (hk : Kept m.dmem m'.dmem)
    (hs : SameOutside m.dmem m'.dmem (InRange (cell (rowA m0) i) 16)) : Body m0 m' := by
  have hin : ∀ q, InRange (cell (rowA m0) i) 16 q → InRange (rowA m0) 1024 q := fun _ hq ↦
    NativeRustcVm.InRange.of_sub hq (row_ok h).2 (by omega)
  refine hb.step hsp (by simp) hk hs (fun q hq ↦ Or.inr (hin q hq)) ?_
  intro p hp j hj hq
  rw [NativeRustcVm.addr_add_add] at hq
  exact row_avoids_frame h (hin _ hq) (frame_byte_in h (by have := savedSlots_le p hp; omega))

variable [Host] {k : Nat}

/-- The two element loads, `EW::mul`, then xor the product into slice `i`. -/
theorem inner_step (hp : Placed code k) (h : Context m0 segment weights slots)
    (hmul : Spec (label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {lane i : Nat} (hlane : lane < 25) (hi : i < 64) {m : MachineData}
    (hh : Inner m0 m segments weights slots lane i) :
    Eventually (step1 Host.exe) (fun st ↦
      Inner m0 st.data segments weights slots lane (i + 1) ∧
      Same m.dmem st.data.dmem (fb m0) 208 ∧
      st.pc = Host.addrOf (k + (if i + 1 = 64 then b12Offset else b10Offset)))
      ⟨m, Host.addrOf (k + b10Offset)⟩ := by
  let wa := cell (wA m0) (64 * lane + i)
  let ra := cell (rowA m0) i
  let env := Env.ofMachine m [(wa, 16), (ra, 16)]
  have waok := sub_ok (weights_ok h) (o := 16 * (64 * lane + i)) (n := 16) (by omega)
  have raok := sub_ok (row_ok h) (o := 16 * i) (n := 16) (by omega)
  have hwr : Apart wa 16 ra 16 := Apart.sub (row_weights h).symm (weights_ok h).2 (row_ok h).2
    (by omega) (by omega) (by decide) (by decide)
  have hwf : env.WF := Env.wf_of
    ⟨⟨fun j hj ↦ hh.frame.kept _ (waok.1 j hj), waok.2⟩,
      ⟨fun j hj ↦ hh.frame.kept _ (raok.1 j hj), raok.2⟩, trivial⟩
    (List.Pairwise.cons (fun p hp ↦ by simp at hp; subst p; exact hwr) (List.pairwise_singleton _ _))
  have hx26 : (m.regs.getXReg .X26).toBitVec = BitVec.ofNat 64 (16 * i) := bits_of hh.x26
  have hx21 : (m.regs.getXReg .X21).toBitVec = cell (wA m0) (64 * lane) := hh.x21
  have hx19 : (m.regs.getXReg .X19).toBitVec = rowA m0 := hh.x19
  have hm : Match env innerS m := by
    refine match_ofMachine ⟨rfl, nofun, ⟨rfl, nofun, trivial⟩⟩
      rfl trivial trivial trivial ⟨?_, ?_, trivial⟩
    · show (Sym.bin .add .W64 (.reg .X21) (.reg .X26)).eval env = wa + BitVec.ofInt 64 0
      sym_simp
      rw [show env.regs .X21 = _ from hx21, show env.regs .X26 = _ from hx26, addr_cell]
      change wa = wa + 0#64
      rw [BitVec.add_zero]
    · show (Sym.bin .add .W64 (.reg .X19) (.reg .X26)).eval env = ra + BitVec.ofInt 64 0
      sym_simp
      rw [show env.regs .X19 = _ from hx19, show env.regs .X26 = _ from hx26]
      change ra = ra + 0#64
      rw [BitVec.add_zero]
  have hw := ewsAt_getD (Body.weight_data h hh.frame) (i := 64 * lane + i) (by rw [h.weightsSize]; omega)
  have hr := hh.row i hi
  have lw := load_ew (env := env) (r := 0) (o := 0) (x := weights.getD (64 * lane + i) 0)
    (by change NativeRustcVm.EWAt m.dmem (wa + BitVec.ofNat 64 0) _; rwa [NativeRustcVm.addr_add_zero])
  have lr := load_ew (env := env) (r := 1) (o := 0) (x := partialRow segments weights slots lane i i)
    (by change NativeRustcVm.EWAt m.dmem (ra + BitVec.ofNat 64 0) _; rwa [NativeRustcVm.addr_add_zero])
  refine exec_then (b10_in_code.trans hp.1 (by simp [b10])) e10 hwf hm fun st hmb hpc ↦ ?_
  have hmem : st.data.dmem = m.dmem := hmb.dmem_eq hwf rfl
  have hb : Body m0 st.data := Fr.ofBlock hh.frame hm hmb hwf rfl rfl rfl (by simp)
  have kp := Bus.KeepRegs.of_block (L := [.X19, .X20, .X21, .X25, .X26, .X27, .X28, .X29]) hmb (by decide)
  have fac : (⟨st.data.regs.X0, st.data.regs.X1⟩ : EW) = slotLaneFactor segments slots lane := by
    rw [show st.data.regs.X0 = m.regs.X27 from UInt64.toBitVec_inj.mp (hmb.regs .X0 _ rfl),
      show st.data.regs.X1 = m.regs.X28 from UInt64.toBitVec_inj.mp (hmb.regs .X1 _ rfl)]
    exact hh.factor
  have input : (⟨st.data.regs.X2, st.data.regs.X3⟩ : EW) = weights.getD (64 * lane + i) 0 := by
    have x2 : st.data.regs.X2 = (weights.getD (64 * lane + i) 0).c0 :=
      UInt64.toBitVec_inj.mp ((hmb.regs .X2 _ rfl).trans lw.1)
    have x3 : st.data.regs.X3 = (weights.getD (64 * lane + i) 0).c1 :=
      UInt64.toBitVec_inj.mp ((hmb.regs .X3 _ rfl).trans lw.2)
    rw [x2, x3]
  have old := lr
  have old0 : st.data.regs.X24 = (partialRow segments weights slots lane i i).c0 :=
    UInt64.toBitVec_inj.mp ((hmb.regs .X24 _ rfl).trans old.1)
  have old1 : st.data.regs.X22 = (partialRow segments weights slots lane i i).c1 :=
    UInt64.toBitVec_inj.mp ((hmb.regs .X22 _ rfl).trans old.2)
  have addr : st.data.regs.X23.toBitVec = ra := by
    rw [show st.data.regs.X23 = st.data.regs.getXReg .X23 from rfl, hmb.regs .X23 _ rfl]
    sym_simp
    rw [show env.regs .X19 = _ from hx19, show env.regs .X26 = _ from hx26]
  have hnext : k + b10Offset + b10.length = k + b11Offset := by rw [Nat.add_assoc, b10_next]
  rw [hnext] at hpc
  refine call_then hpc hmul (hb.stackOk h.stack (by decide) mul_le) fun st2 hpc2 mul ↦ ?_
  have hb2 := keep_after_mul h hb mul
  have s2 := frame_after_mul h hb mul
  have r2 := row_after_mul h hb mul (hmem.symm ▸ hh.row)
  have addr2 : st2.data.regs.X23.toBitVec = ra := by
    rw [show st2.data.regs.X23 = st2.data.regs.getXReg .X23 from rfl, mul.2.2.2.1 .X23 rfl]
    exact addr
  let env2 := Env.ofMachine st2.data [(ra, 16)]
  have hwf2 : env2.WF := Arrays.wf_one (fun j hj ↦ hb2.kept _ (raok.1 j hj)) raok.2
  have hm2 : Match env2 storeS st2.data := match_ofMachine ⟨rfl, nofun, trivial⟩ rfl
    ⟨by
      change st2.data.regs.X23.toBitVec = ra + 0#64
      simpa only [BitVec.add_zero] using addr2, trivial⟩ trivial trivial trivial
  refine exec_at (b11_in_code.trans hp.1 (by simp [b11])) e11 hwf2 hpc2 hm2 fun st3 hm3 hc ↦ ?_
  have hs : SameOutside st2.data.dmem st3.data.dmem (InRange ra 16) :=
    NativeRustcVm.SameOutside.mono (hm3.sameOutside hwf2) fun _ q ↦
      Bus.Written.inRange (r := 0) rfl raok.2 (by decide) q
  have hb3 := body_after_store h hb2 hi (UInt64.toBitVec_inj.mp hm3.sp) (hm3.kept hwf2) hs
  have kw := Bus.KeepRegs.of_block (L := [.X19, .X20, .X21, .X25, .X27, .X28, .X29]) hm3 (by decide)
  have keep : ∀ r ∈ [.X19, .X20, .X21, .X25, .X27, .X28, .X29],
      st3.data.regs.getXReg r = m.regs.getXReg r := by
    intro r hr
    have hcs : calleeSaved r = true := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [kw r hr, mul.2.2.2.1 r hcs, kp r (by simp at hr ⊢; tauto)]
  have x26_2 : (st2.data.regs.getXReg .X26).toBitVec = BitVec.ofNat 64 (16 * i) := by
    rw [mul.2.2.2.1 .X26 rfl, kp.get (r := .X26) (by simp), hx26]
  have x26sum : env2.regs .X26 + 16#64 = BitVec.ofNat 64 (16 * (i + 1)) := by
    rw [show env2.regs .X26 = _ from x26_2, Nat.mul_succ, BitVec.ofNat_add]
  have x26_3 : st3.data.regs.X26.toNat = 16 * (i + 1) := by
    change (st3.data.regs.getXReg .X26).toBitVec.toNat = _
    rw [hm3.regs .X26 _ rfl]
    sym_simp
    rw [x26sum, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hv := KeccakGkr.Match.ewAt_write hm3 (b := ra) (sz := 16) rfl (by decide) (r := 0) (o := 0)
    (v0 := .bin .eor .W64 (.reg .X0) (.reg .X24))
    (v1 := .bin .eor .W64 (.reg .X1) (.reg .X22)) (by decide) (by decide)
  have hv' : NativeRustcVm.EWAt st3.data.dmem ra
      (partialRow segments weights slots lane i i +
        slotLaneFactor segments slots lane * weights.getD (64 * lane + i) 0) := by
    have h0 : st2.data.regs.getXReg .X0 =
        (slotLaneFactor segments slots lane * weights.getD (64 * lane + i) 0).c0 := by
      change st2.data.regs.X0 = _
      rw [mul.1, fac, input]
      rfl
    have h1 : st2.data.regs.getXReg .X1 =
        (slotLaneFactor segments slots lane * weights.getD (64 * lane + i) 0).c1 := by
      change st2.data.regs.X1 = _
      rw [mul.2.1, fac, input]
      rfl
    have h24 : st2.data.regs.getXReg .X24 = _ := (mul.2.2.2.1 .X24 rfl).trans old0
    have h22 : st2.data.regs.getXReg .X22 = _ := (mul.2.2.2.1 .X22 rfl).trans old1
    rw [NativeRustcVm.addr_add_zero] at hv
    sym_simp at hv
    change NativeRustcVm.EWAt st3.data.dmem ra
      ⟨UInt64.ofBitVec ((st2.data.regs.getXReg .X0).toBitVec ^^^ (st2.data.regs.getXReg .X24).toBitVec),
        UInt64.ofBitVec ((st2.data.regs.getXReg .X1).toBitVec ^^^ (st2.data.regs.getXReg .X22).toBitVec)⟩ at hv
    rw [h0, h1, h24, h22, ← UInt64.toBitVec_xor, ← UInt64.toBitVec_xor,
      UInt64.ofBitVec_toBitVec, UInt64.ofBitVec_toBitVec] at hv
    rw [UInt64.xor_comm ((slotLaneFactor segments slots lane * weights.getD (64 * lane + i) 0).c0),
      UInt64.xor_comm ((slotLaneFactor segments slots lane * weights.getD (64 * lane + i) 0).c1)] at hv
    exact hv
  have rr := update_element r2 (row_ok h).2 hi hs hv'
  rw [partialRow_next _ _ _ hi] at rr
  refine .done _ ⟨⟨hb3, ?_, ?_, ?_, ?_, x26_3, ?_, ?_, rr⟩, ?_, ?_⟩
  · exact (congrArg UInt64.toBitVec (keep .X19 (by simp))).trans hh.x19
  · exact (congrArg UInt64.toNat (keep .X20 (by simp))).trans hh.x20
  · exact (congrArg UInt64.toBitVec (keep .X21 (by simp))).trans hh.x21
  · exact (congrArg UInt64.toBitVec (keep .X25 (by simp))).trans hh.x25
  · change (⟨st3.data.regs.getXReg .X27, st3.data.regs.getXReg .X28⟩ : EW) = _
    rw [keep .X27 (by simp), keep .X28 (by simp)]
    exact hh.factor
  · exact (congrArg UInt64.toNat (keep .X29 (by simp))).trans hh.x29
  · rw [hmem] at s2
    exact s2.trans (Same.of_sameOutside hs fun j hj hq ↦ row_avoids_frame h
      (NativeRustcVm.InRange.of_sub hq (row_ok h).2 (by omega)) (frame_byte_in h hj))
  · have he : SBool.eval env2 (.not (.cmp .eq .W64 (.bin .add .W64 (.reg .X26) (.lit 16)) (.lit 1024))) =
        decide (i + 1 ≠ 64) := by
      sym_simp
      rw [x26sum, Bool.eq_iff_iff, Bool.not_eq_true', beq_eq_false_iff_ne, decide_eq_true_iff]
      apply not_congr
      rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      change 16 * (i + 1) = 1024 ↔ i + 1 = 64
      omega
    have hn' : k + b11Offset + b11.length = k + b12Offset := by rw [Nat.add_assoc, b11_next]
    have hj : Labels.label ".LSlotWeights_7" = Host.addrOf (k + b10Offset) := hp.label label_7_at
    by_cases h64 : i + 1 = 64
    · simpa only [PcOk, he, hn', h64, ne_self_iff_false, decide_false, Bool.false_eq_true,
        ite_false, ite_true] using hc
    · have hdec : decide (i + 1 ≠ 64) = true := decide_eq_true h64
      simpa only [PcOk, he, hn', hj, h64, hdec, ite_true, ite_false] using hc

/-- Run the bit loop to its exit. -/
theorem inner_loop (hp : Placed code k) (h : Context m0 segment weights slots)
    (hmul : Spec (label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {lane : Nat} (hlane : lane < 25) :
    ∀ n i (m : MachineData), i < 64 → 64 - i = n → Inner m0 m segments weights slots lane i →
      Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + b12Offset) ∧
        Inner m0 st.data segments weights slots lane 64 ∧ Same m.dmem st.data.dmem (fb m0) 208)
        ⟨m, Host.addrOf (k + b10Offset)⟩ := by
  intro n
  induction n with
  | zero => intro i m hi hn; omega
  | succ n ih =>
    intro i m hi hn hb
    refine (inner_step hp h hmul hlane hi hb).bind fun st ⟨hr, hframe, hpc⟩ ↦ ?_
    by_cases hd : i + 1 = 64
    · rw [hd] at hr
      exact .done _ ⟨by simpa only [hd, ite_true] using hpc, hr, hframe⟩
    · have hpc' : st.pc = Host.addrOf (k + b10Offset) := by simpa only [hd, ite_false] using hpc
      refine NativeRustcVmArm.Bus.Gkr.at_pc hpc' ((ih (i + 1) st.data (by omega) (by omega) hr).bind ?_)
      exact fun st' ⟨he, he', hs⟩ ↦ .done _ ⟨he, he', hframe.trans hs⟩

end

end NativeRustcVmArm.KeccakGkr.SlotWeights
