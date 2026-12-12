module

public import NativeRustcVmArm.KeccakGkr.KeccakOpen.RowsData
public import NativeRustcVmArm.Code.Vm.EqKernel.Names

/-! Opening blocks `b10`–`b14`: validate the two segment suffixes and compute the slot kernel. -/

namespace NativeRustcVmArm.KeccakGkr.KeccakOpen

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Arrays
open NativeRustcVmArm.Vm.KeccakOpen
open NativeRustcVmArm.Sumcheck (load_word)
open NativeRustcVm (Region WordAt EWsAt)
open NativeRustcVm.Transcript (TStateAt)
open NativeRustcVm.KeccakGkr (off ClaimAt KeccakOutAt claimBytes outBytes)
open LeanVM.Protocol.Verifier

@[expose] public section

/-- The state before `slot_weights` for the first row. -/
structure KernelAt (a : Region) (m0 : MachineData) (t : TState) (p sl : Array EW)
    (gamma value : EW) (n : Nat) (st : MachineData) : Prop where
  body : Body m0 st
  ts : TStateAt st.dmem (tA m0) a t
  out : KeccakOutAt st.dmem (oA m0) p sl
  pointSize : p.size = m0.regs.X2.toNat + qkeccakSlotBits
  words : BatchWords m0 gamma st
  w104 : WordAt st.dmem (loc m0 104) value.c0
  w32 : WordAt st.dmem (loc m0 32) value.c1
  w40 : WordAt st.dmem (loc m0 40) (m0.regs.X2 - 4)
  eq : EWsAt st.dmem (eqA m0) (slotKernel n p).toList
  x19 : st.regs.X19 = m0.regs.X2
  x20 : st.regs.X20.toBitVec = scA m0
  x21 : st.regs.X21.toBitVec = off m0.regs.X4.toBitVec 288
  x22 : st.regs.X22.toBitVec = oA m0
  x24 : st.regs.X24.toBitVec = off (oA m0) 8
  x25 : st.regs.X25.toNat = 1
  x26 : st.regs.X26.toBitVec = off m0.regs.X3.toBitVec 288
  x27 : st.regs.X27.toNat = 1
  x28 : st.regs.X28.toBitVec = eqA m0

end

private structure KernelInput (a : Region) (m0 : MachineData) (t : TState) (p sl : Array EW)
    (gamma value : EW) (n : Nat) (st : MachineData) : Prop where
  body : Body m0 st
  ts : TStateAt st.dmem (tA m0) a t
  out : KeccakOutAt st.dmem (oA m0) p sl
  pointSize : p.size = m0.regs.X2.toNat + qkeccakSlotBits
  words : BatchWords m0 gamma st
  w104 : WordAt st.dmem (loc m0 104) value.c0
  x8 : st.regs.X8.toBitVec = BitVec.ofNat 64 (n - 4 + 1)
  x10 : st.regs.X10.toBitVec = m0.regs.X3.toBitVec
  x11 : st.regs.X11 = m0.regs.X2 - 4
  x19 : st.regs.X19 = m0.regs.X2
  x20 : st.regs.X20 = value.c1
  x21 : st.regs.X21.toBitVec = off m0.regs.X4.toBitVec 288
  x22 : st.regs.X22.toBitVec = oA m0
  x24 : st.regs.X24.toBitVec = off (oA m0) 8
  x25 : st.regs.X25.toNat = 1
  x27 : st.regs.X27.toNat = 1

variable [Host] {k : Nat} {a : Region} {s t : TState} {inst iw p sl : Array EW}
  {first claim : KeccakClaimW} {m0 st : MachineData} {gamma value : EW}

private theorem claim_match {r : BitVec 64} {o : Nat} {v : UInt64} (hS : StackOk m0 keccakOpenStack)
    (hb : Body m0 st) (hw : WordAt st.dmem (loc m0 o) v) (hv : v.toBitVec = r) :
    Match (Env.ofMachine st [(fbA m0, 272), (r, 768)]) (claimS o) st := by
  refine match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hS frame_le rfl, rfl, nofun, trivial⟩
    (by rw [hb.sp]; simp [Sym.eval]) trivial trivial trivial ⟨?_, trivial⟩
  show (Env.ofMachine st [(fbA m0, 272), (r, 768)]).load 0 o 8 = r + BitVec.ofInt 64 0
  rw [load_word hw, hv, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

private theorem claim_count (h : KeccakOpenPre a s inst first claim iw m0) (hb : Body m0 st)
    {r : Region} {c : KeccakClaimW} (hr : r ∈ rsOf a inst.size m0) (hc : ClaimAt m0.dmem r.addr c)
    (hle : 288 ≤ r.size) : WordAt st.dmem (off r.addr 280) c.point.size.toUInt64 := by
  have hw := hc.2.2.2.1
  rw [Array.length_toList] at hw
  exact read_bytes h hb hr (by rw [NativeRustcVm.length_wordBytes]; exact hle) hw

omit [Host] in
private theorem count_small {n : Nat} (hn : n ≤ 30) : (BitVec.ofNat 64 (n - 4 + 1)).ult 31#64 = true := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]
  omega

omit [Host] in
private theorem count_fits (n : Nat) (hn : n ≤ 30) :
    (BitVec.ofNat 64 (n - 4 + 1)).ult (BitVec.ofNat 64 (n - 4)) = false := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not]
  omega

omit [Host] in
private theorem count_sub (n : Nat) :
    BitVec.ofNat 64 (n - 4 + 1) - BitVec.ofNat 64 (n - 4) = 1#64 := by
  rw [BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel]

omit [Host] in
/-- The machine word for the number of packed instance coordinates. -/
public theorem pack_eq (hc : RowPre m0 inst first claim) :
    (m0.regs.X2 - 4).toBitVec = BitVec.ofNat 64 (inst.size - 4) := by
  have hn : m0.regs.X2.toBitVec.toNat = inst.size := hc.instSize.symm
  apply BitVec.eq_of_toNat_eq
  rw [UInt64.toBitVec_sub, show (4 : UInt64).toBitVec = 4#64 from rfl,
    toNat_sub_ofNat (show 4 ≤ m0.regs.X2.toBitVec.toNat by rw [hn]; exact hc.instMin), hn,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hc.instMax; omega)]

private theorem claim_guards (hp : Placed code k) (h : KeccakOpenPre a s inst first claim iw m0)
    {u : MachineState} (hpc : u.pc = Host.addrOf (k + b10Offset))
    (hI : ReadAt a m0 t p sl gamma value u.data) :
    Eventually (step1 Host.exe) (fun v ↦ v.pc = Host.addrOf (k + b13Offset) ∧
      KernelInput a m0 t p sl gamma value inst.size v.data) u := by
  have hh := row_preFacts h
  have hn : m0.regs.X2.toBitVec.toNat = inst.size := hh.instSize.symm
  have hx19 : (u.data.regs.getXReg .X19).toBitVec = m0.regs.X2.toBitVec := congrArg UInt64.toBitVec hI.x19
  have hn4 : m0.regs.X2.toBitVec.ult 4#64 = false := by
    simp only [BitVec.ult, hn, decide_eq_false_iff_not]
    exact Nat.not_lt_of_ge hh.instMin
  have small := count_small hh.instMax
  have fits := count_fits inst.size hh.instMax
  have hpack := pack_eq hh
  refine exec_at (b10_in_code.trans hp.1 (by simp [b10])) e10 (Env.wf_nil _) hpc (match_nil _)
    fun v hv pc10 ↦ ?_
  simp only [PcOk, b10_length, b10Length] at pc10
  sym_simp at pc10
  simp only [Env.ofMachine_regs, hx19, hn4, Bool.false_eq_true, ite_false] at pc10
  have hb10 := hI.body.of_block (match_nil _) hv (Env.wf_nil _) rfl all_slots (by decide)
  have hd10 : v.data.dmem = u.data.dmem := hv.dmem_eq (Env.wf_nil _) rfl
  have h11 : v.data.regs.X11 = m0.regs.X2 - 4 := by
    apply UInt64.toBitVec_inj.mp
    change (v.data.regs.getXReg .X11).toBitVec = _
    rw [hv.regs .X11 _ rfl]
    sym_simp
    rw [Env.ofMachine_regs, hx19, UInt64.toBitVec_sub]
    rfl
  have hv11 : (v.data.regs.getXReg .X11).toBitVec = BitVec.ofNat 64 (inst.size - 4) :=
    (congrArg UInt64.toBitVec h11).trans hpack
  have hcMem : (⟨m0.regs.X4.toBitVec, claimBytes⟩ : Region) ∈ rsOf a inst.size m0 := by simp
  have hfMem : (⟨m0.regs.X3.toBitVec, claimBytes⟩ : Region) ∈ rsOf a inst.size m0 := by simp
  have ha := pre_areas h
  have hwf11 : (Env.ofMachine v.data [(fbA m0, 272), (m0.regs.X4.toBitVec, 768)]).WF :=
    wf_frame_extra h hb10 (Areas.ok ha (Or.inr hcMem)) (Areas.stack_rs ha hcMem).symm
  have hcount11 := claim_count h hb10 hcMem hh.claimAt (by decide : 288 ≤ claimBytes)
  have hl11 : (Env.ofMachine v.data [(fbA m0, 272), (m0.regs.X4.toBitVec, 768)]).load 1 280 8 =
      BitVec.ofNat 64 (inst.size - 4 + 1) := by
    have hl := load_word (env := Env.ofMachine v.data [(fbA m0, 272), (m0.regs.X4.toBitVec, 768)])
      (r := 1) (off := 280) hcount11
    rw [hh.claimSize] at hl
    exact hl
  have hcp : WordAt v.data.dmem (loc m0 144) m0.regs.X4 := hd10 ▸ hI.words.w144
  refine exec_at (b11_in_code.trans hp.1 (by simp [b11])) e11 hwf11 pc10
    (claim_match h.1 hb10 hcp rfl) fun w hw pc11 ↦ ?_
  simp only [PcOk, b11_length, b11Length] at pc11
  sym_simp at pc11
  simp only [hl11, small, ite_true, Env.ofMachine_regs, hv11, fits, Bool.false_eq_true,
    ite_false] at pc11
  have hb11 := hb10.of_block (claim_match h.1 hb10 hcp rfl) hw hwf11 rfl all_slots (by decide)
  have hd11 : w.data.dmem = v.data.dmem := hw.dmem_eq hwf11 rfl
  have h21 : w.data.regs.X21.toBitVec = off m0.regs.X4.toBitVec 288 := by
    show (w.data.regs.getXReg .X21).toBitVec = _
    rw [hw.regs .X21 _ rfl]
    have hl := load_word (env := Env.ofMachine v.data [(fbA m0, 272), (m0.regs.X4.toBitVec, 768)])
      (r := 0) (off := 144) hcp
    sym_simp
    simp only [hl11, small, ite_true, hl]
  have h27 : w.data.regs.X27.toNat = 1 := by
    show (w.data.regs.getXReg .X27).toBitVec.toNat = _
    rw [hw.regs .X27 _ rfl]
    sym_simp
    simp only [hl11, small, ite_true, Env.ofMachine_regs, hv11, count_sub]
    rfl
  have hk11 := KeccakGkr.Match.regs_keep (claim_match h.1 hb10 hcp rfl) hw
    [.X11, .X19, .X20, .X22, .X24] (by decide)
  have hw11 : (w.data.regs.getXReg .X11).toBitVec = BitVec.ofNat 64 (inst.size - 4) := by
    rw [hk11 .X11 (by simp)]; exact hv11
  have hwf12 : (Env.ofMachine w.data [(fbA m0, 272), (m0.regs.X3.toBitVec, 768)]).WF :=
    wf_frame_extra h hb11 (Areas.ok ha (Or.inr hfMem)) (Areas.stack_rs ha hfMem).symm
  have hcount12 := claim_count h hb11 hfMem hh.firstAt (by decide : 288 ≤ claimBytes)
  have hl12 : (Env.ofMachine w.data [(fbA m0, 272), (m0.regs.X3.toBitVec, 768)]).load 1 280 8 =
      BitVec.ofNat 64 (inst.size - 4 + 1) := by
    have hl := load_word (env := Env.ofMachine w.data [(fbA m0, 272), (m0.regs.X3.toBitVec, 768)])
      (r := 1) (off := 280) hcount12
    rw [hh.firstSize] at hl
    exact hl
  have hfp : WordAt w.data.dmem (loc m0 120) m0.regs.X3 := (hd11.trans hd10) ▸ hI.words.w120
  refine exec_at (b12_in_code.trans hp.1 (by simp [b12])) e12 hwf12 pc11
    (claim_match h.1 hb11 hfp rfl) fun z hz pc12 ↦ ?_
  simp only [PcOk, b12_length, b12Length] at pc12
  sym_simp at pc12
  simp only [hl12, small, ite_true, Env.ofMachine_regs, hw11, fits, Bool.false_eq_true,
    ite_false] at pc12
  have hb12 := hb11.of_block (claim_match h.1 hb11 hfp rfl) hz hwf12 rfl all_slots (by decide)
  have hd12 : z.data.dmem = w.data.dmem := hz.dmem_eq hwf12 rfl
  have hd := hd12.trans (hd11.trans hd10)
  have hk10 := KeccakGkr.Match.regs_keep (match_nil _) hv [.X19, .X20, .X22, .X24] (by decide)
  have hk12 := KeccakGkr.Match.regs_keep (claim_match h.1 hb11 hfp rfl) hz
    [.X11, .X19, .X20, .X21, .X22, .X24, .X27] (by decide)
  have hkeep (r : XReg) (hr : r ∈ [XReg.X19, .X20, .X22, .X24]) :
      z.data.regs.getXReg r = u.data.regs.getXReg r := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      exact (hk12 _ (by simp)).trans ((hk11 _ (by simp)).trans (hk10 _ (by simp)))
  refine .done _ ⟨pc12, hb12, hd ▸ hI.ts, hd ▸ hI.out, hI.pointSize, ?_, hd ▸ hI.w104,
    (hz.regs .X8 _ rfl).trans hl12, (hz.regs .X10 _ rfl).trans (load_word (r := 0) (off := 120) hfp), ?_,
    (hkeep .X19 (by simp)).trans hI.x19, (hkeep .X20 (by simp)).trans hI.x20,
    (congrArg UInt64.toBitVec (hk12 .X21 (by simp))).trans h21,
    (congrArg UInt64.toBitVec (hkeep .X22 (by simp))).trans hI.x22,
    (congrArg UInt64.toBitVec (hkeep .X24 (by simp))).trans hI.x24, ?_,
    (congrArg UInt64.toNat (hk12 .X27 (by simp))).trans h27⟩
  · exact ⟨hd ▸ hI.words.w112, hd ▸ hI.words.w120, hd ▸ hI.words.w128, hd ▸ hI.words.w136, hd ▸ hI.words.w144⟩
  · exact (hk12 .X11 (by simp)).trans ((hk11 .X11 (by simp)).trans h11)
  · show (z.data.regs.getXReg .X25).toBitVec.toNat = _
    rw [hz.regs .X25 _ rfl]
    sym_simp
    simp only [hl12, small, ite_true, Env.ofMachine_regs, hw11, count_sub]
    rfl

public section

omit [Host] in
/-- The opening's suffix is six coordinates; its equality kernel has 64 weights. -/
theorem slot_kernel_size {n : Nat} {p : Array EW} (h : p.size = n + qkeccakSlotBits) :
    (slotKernel n p).size = 64 := by
  rw [slotKernel, NativeVm.Math.Keccak.eqKernel_size, Array.size_extract, Nat.min_self,
    h, NativeVm.Math.Keccak.qkeccakSlotBits_eq]
  simp

/-- **`b10` to `b15`**: check the claim suffixes and initialize the slot equality weights. -/
theorem rows_kernel (hp : Placed code k) (h : KeccakOpenPre a s inst first claim iw m0)
    (heq : Spec (Labels.label NativeRustcVmArm.Vm.EqKernel.entryLabel) EqKernelPre EqKernelPost)
    {u : MachineState} (hpc : u.pc = Host.addrOf (k + b10Offset))
    (hread : ReadAt a m0 t p sl gamma value u.data) :
    Eventually (step1 Host.exe) (fun v ↦ v.pc = Host.addrOf (k + b15Offset) ∧
      KernelAt a m0 t p sl gamma value inst.size v.data) u := by
  refine (claim_guards hp h hpc hread).bind fun v ⟨pc13, hI⟩ ↦ ?_
  have hh := row_preFacts h
  have hnMax := hh.instMax
  have hn : inst.size = m0.regs.X2.toNat := hh.instSize
  have h19 : (v.data.regs.getXReg .X19).toBitVec = BitVec.ofNat 64 inst.size := by
    rw [show v.data.regs.getXReg .X19 = m0.regs.X2 from hI.x19, hn]
    simp [← UInt64.toNat_toBitVec]
  have hwf13 := (match_body h hI.body).1
  have hm13 := (match_body h hI.body).2
  have hsc := arg_word h hI.body (o := 8) (by decide)
  have hload : (Env.ofMachine v.data [(fbA m0, 296)]).load 0 280 8 = scA m0 := load_word hsc
  refine exec_at (b13_in_code.trans hp.1 (by simp [b13])) e13 hwf13 pc13 hm13 fun w hw pcw ↦ ?_
  obtain ⟨hbw, hchw⟩ := row_local h hI.body hw hwf13 (by decide) (by decide +kernel)
  have hchange := local_change hw hwf13 (frame_args h).2 (lo := 32) (hi := 48)
    (by decide) (by decide +kernel)
  have keepW {o : Nat} {x : UInt64} (ho : 48 ≤ o) (ho' : o + 8 ≤ 272)
      (hx : WordAt v.data.dmem (loc m0 o) x) : WordAt w.data.dmem (loc m0 o) x :=
    local_block_keep hx hchange ho' (by decide) (Or.inr ho)
  have w32 : WordAt w.data.dmem (loc m0 32) value.c1 := by
    have hw' := Sumcheck.Match.wordAt_write hw (r := 0) (o := 32) (v := .reg .X20) rfl
      (by decide) (by decide +kernel)
    change WordAt w.data.dmem (loc m0 32) v.data.regs.X20 at hw'
    rwa [hI.x20] at hw'
  have w40 : WordAt w.data.dmem (loc m0 40) (m0.regs.X2 - 4) := by
    have hw' := Sumcheck.Match.wordAt_write hw (r := 0) (o := 40) (v := .reg .X11) rfl
      (by decide) (by decide +kernel)
    change WordAt w.data.dmem (loc m0 40) v.data.regs.X11 at hw'
    rwa [hI.x11] at hw'
  obtain ⟨tsw, outw⟩ := row_keep_live h hI.ts hI.out (hw.kept hwf13)
    (fun q hp' ↦ hchw q fun hq ↦ hp' (Or.inl hq))
  have hx0 : w.data.regs.X0.toBitVec = off (oA m0) (8 + 16 * inst.size) := by
    show (w.data.regs.getXReg .X0).toBitVec = _
    rw [hw.regs .X0 _ rfl]
    sym_simp
    simp only [Env.ofMachine_regs, show (v.data.regs.getXReg .X24).toBitVec = _ from hI.x24,
      h19, shift_four, NativeRustcVm.addr_add_add]
  have hx1 : w.data.regs.X1.toNat = 6 := by
    show (w.data.regs.getXReg .X1).toBitVec.toNat = _; rw [hw.regs .X1 _ rfl]; rfl
  have hx2 : w.data.regs.X2.toBitVec = eqA m0 := by
    show (w.data.regs.getXReg .X2).toBitVec = _
    rw [hw.regs .X2 _ rfl]; sym_simp; rw [hload]
    rfl
  have hx3 : w.data.regs.X3.toNat = 64 := by
    show (w.data.regs.getXReg .X3).toBitVec.toNat = _; rw [hw.regs .X3 _ rfl]; rfl
  have ha := pre_areas h
  have heqOk := Areas.ok ha (Or.inl mem_eq)
  have hOutOk := Areas.ok ha (Or.inl mem_out)
  have hfit : (8 + 16 * inst.size) + 16 * 6 ≤ outBytes := by
    change (8 + 16 * inst.size) + 16 * 6 ≤ 1608
    omega
  have hsrc := rows_sub_ok hOutOk hfit
  have hStack := hbw.stackOk h.1 (by decide) (n := eqKernelStack) (by decide)
  have hapRead := rows_slice_stack h hbw hOutOk (Areas.apart_stack ha mem_out) hfit (by decide)
    (C := eqKernelStack) (by decide)
  have hapWrite := hbw.apart_callee h.1 (n := eqKernelStack) (by decide) (Areas.apart_stack ha mem_eq)
  have hsource : slice w.data w.data.regs.X0 w.data.regs.X1 = p.extract inst.size p.size := by
    have hpt := rows_extract outw.1.2.2 inst.size p.size
    change EWsAt w.data.dmem (oA m0 + BitVec.ofNat 64 8 + BitVec.ofNat 64 (16 * inst.size)) _ at hpt
    rw [NativeRustcVm.addr_add_add] at hpt
    have hlen : (p.extract inst.size p.size).toList.length = 6 := by
      rw [Array.length_toList, Array.size_extract, Nat.min_self, hI.pointSize, ← hn,
        NativeVm.Math.Keccak.qkeccakSlotBits_eq]
      omega
    have he := NativeRustcVm.ewsOf_of_ewsAt hpt
    rw [hlen] at he
    unfold slice
    rw [hx0, hx1, he, Array.toArray_toList]
  refine call_then pcw heq ⟨hStack, by rw [hx1]; decide,
    ⟨by rw [hx0, hx1]; exact ⟨Mapped.kept' hsrc.1 hbw.kept, hsrc.2⟩,
      by rw [hx0, hx1]; exact hapRead⟩,
    ⟨by rw [hx2, hx3]; exact ⟨Mapped.kept' heqOk.1 hbw.kept, heqOk.2⟩,
      by rw [hx2, hx3]; exact hapWrite⟩, ?_⟩ fun z pcz hpost ↦ ?_
  · rw [hx0, hx1, hx2, hx3]
    have hp' := sub_apart_rows (out_eq_apart h) hOutOk heqOk hfit
      (o' := 0) (n' := 1024) (by show 0 + 1024 ≤ 1024; decide) (by decide) (by decide)
    simpa only [outR, eqR, ewsRegion, off, NativeRustcVm.addr_add_zero,
      show 16 * 64 = 1024 from rfl] using hp'
  obtain ⟨hret, hch, hsv⟩ := hpost
  rw [hx1, hx3, ite_eq_left (by decide), hx2, hsource] at hret
  obtain ⟨hr, -, hker⟩ := hret
  rw [hx2, hx3] at hch
  obtain ⟨hbz, hchz⟩ := row_call_frame h hbw (r := eqR m0) (by decide) hch hsv
    (fun _ hw' ↦ Or.inl hw')
  obtain ⟨tsz, outz⟩ := row_keep_live h tsw outw hsv.2.2 hchz
  have hr' : (z.data.regs.getXReg .X0).toBitVec = 1#64 := congrArg UInt64.toBitVec hr
  refine exec_at (b14_in_code.trans hp.1 (by simp [b14])) e14 (Env.wf_nil _) pcz (match_nil _)
    fun z' hz' pcz' ↦ ?_
  simp only [PcOk, b14_length, b14Length] at pcz'
  sym_simp at pcz'
  simp only [Env.ofMachine_regs, hr'] at pcz'
  rw [ite_eq_right (by decide)] at pcz'
  have hb' := hbz.of_block (match_nil _) hz' (Env.wf_nil _) rfl all_slots (by decide)
  have hd' : z'.data.dmem = z.data.dmem := hz'.dmem_eq (Env.wf_nil _) rfl
  have keepCall {o : Nat} {x : UInt64} (ho : o + 8 ≤ 272) (hx : WordAt w.data.dmem (loc m0 o) x) :
      WordAt z'.data.dmem (loc m0 o) x := hd' ▸ local_call_keep hbw hx ho
    (N := eqKernelStack) (by decide) hch
    (fun _ hq ↦ hq.elim (fun hq ↦ Or.inr ⟨_, mem_eq, hq⟩) Or.inl) h
  have hk13 := KeccakGkr.Match.regs_keep hm13 hw [.X19, .X21, .X22, .X24, .X25, .X27] (by decide)
  have hk14 := KeccakGkr.Match.regs_keep (match_nil _) hz' [.X19, .X20, .X21, .X22, .X24, .X25, .X26, .X27, .X28]
    (by decide)
  have keepReg (r : XReg) (hr : r ∈ [XReg.X19, .X20, .X21, .X22, .X24, .X25, .X26, .X27, .X28]) :
      z'.data.regs.getXReg r = w.data.regs.getXReg r := by
    rw [hk14 r hr]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hsv.1 _ rfl
  have x20 : w.data.regs.X20.toBitVec = scA m0 := (hw.regs .X20 _ rfl).trans hload
  have x26 : w.data.regs.X26.toBitVec = off m0.regs.X3.toBitVec 288 := by
    show (w.data.regs.getXReg .X26).toBitVec = _
    rw [hw.regs .X26 _ rfl]
    sym_simp
    simp only [Env.ofMachine_regs, show (v.data.regs.getXReg .X8).toBitVec = _ from hI.x8,
      show (v.data.regs.getXReg .X10).toBitVec = _ from hI.x10, count_small hnMax, ite_true]
  have x28 : w.data.regs.X28.toBitVec = eqA m0 := by
    show (w.data.regs.getXReg .X28).toBitVec = _
    rw [hw.regs .X28 _ rfl]; sym_simp; rw [hload]
    rfl
  refine .done _ ⟨pcz', hb', hd' ▸ tsz, hd' ▸ outz, hI.pointSize, ?_,
    keepCall (by decide) (keepW (by decide) (by decide) hI.w104), keepCall (by decide) w32,
    keepCall (by decide) w40, hd' ▸ hker, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨keepCall (by decide) (keepW (by decide) (by decide) hI.words.w112),
      keepCall (by decide) (keepW (by decide) (by decide) hI.words.w120),
      keepCall (by decide) (keepW (by decide) (by decide) hI.words.w128),
      keepCall (by decide) (keepW (by decide) (by decide) hI.words.w136),
      keepCall (by decide) (keepW (by decide) (by decide) hI.words.w144)⟩
  · exact (keepReg .X19 (by simp)).trans ((hk13 .X19 (by simp)).trans hI.x19)
  · exact (congrArg UInt64.toBitVec (keepReg .X20 (by simp))).trans x20
  · exact (congrArg UInt64.toBitVec ((keepReg .X21 (by simp)).trans (hk13 .X21 (by simp)))).trans hI.x21
  · exact (congrArg UInt64.toBitVec ((keepReg .X22 (by simp)).trans (hk13 .X22 (by simp)))).trans hI.x22
  · exact (congrArg UInt64.toBitVec ((keepReg .X24 (by simp)).trans (hk13 .X24 (by simp)))).trans hI.x24
  · exact (congrArg UInt64.toNat ((keepReg .X25 (by simp)).trans (hk13 .X25 (by simp)))).trans hI.x25
  · exact (congrArg UInt64.toBitVec (keepReg .X26 (by simp))).trans x26
  · exact (congrArg UInt64.toNat ((keepReg .X27 (by simp)).trans (hk13 .X27 (by simp)))).trans hI.x27
  · exact (congrArg UInt64.toBitVec (keepReg .X28 (by simp))).trans x28

end

end NativeRustcVmArm.KeccakGkr.KeccakOpen
