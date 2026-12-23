module

public import NativeRustcVmArm.KeccakGkr.LinearTranspose.Out
public import NativeRustcVmArm.KeccakGkr.LinearTranspose.Columns

/-! The multiply-high remainder selects the two columns at the start of each lane. -/
namespace NativeRustcVmArm.KeccakGkr.LinearTranspose

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Sumcheck
open NativeRustcVmArm.Vm.LinearTranspose

@[expose] public section

structure OutHead (m0 : MachineData) (ws : Array EW) (l : Nat) (s : MachineData) : Prop where
  regs : OutRegs m0 s l
  mem : OutMem m0 ws (64 * l) s

structure OutDone (m0 : MachineData) (ws : Array EW) (s : MachineData) : Prop where
  body : Body m0 s
  o : ElemsAt s.dmem (oA m0) (oF ws) 1600

private def q5 : Sym := .un (.ubfm 2 63) .W64 (.bin .umulh .W64 (.reg .X8) (.reg .X12))
private def r5 : Sym := .bin .sub .W64 (.reg .X8) (.bin .add .W64 q5 (.un (.shift .LSL 2) .W64 q5))
private def r1 : Sym := .bin .add .W64 r5 (.lit 1)
private def nextOff : Sym := .bin .mul .W64
  (.ite (.cmp .eq .W64 r1 (.lit 5)) (.lit 0) (.un (.ubfm 58 57) .W64 r1)) (.reg .X16)
private def prevOff : Sym := .ite (.cmp .eq .W64 r5 (.lit 0)) (.reg .X15)
  (.bin .add .W64 (.bin .mul .W64 r5 (.reg .X13)) (.reg .X14))

end

public section

variable [Host] {m0 : MachineData} {ws : Array EW} {k : Nat}

private theorem colOffsets {s : MachineData} {l : Nat} (h : OutRegs m0 s l) :
    let env := Env.ofMachine s []
    nextOff.eval env = BitVec.ofNat 64 (24 * (64 * nextCol l)) ∧
      prevOff.eval env = BitVec.ofNat 64 (24 * (64 * prevCol l)) := by
  let env := Env.ofMachine s []
  have he8 : env.regs .X8 = BitVec.ofNat 64 l := h.x8
  have he12 : env.regs .X12 = 14757395258967641293#64 := h.x12
  have he13 : env.regs .X13 = 1536#64 := h.x13
  have he14 : env.regs .X14 = -1536#64 := h.x14
  have he15 : env.regs .X15 = 6144#64 := h.x15
  have he16 : env.regs .X16 = 24#64 := h.x16
  have hl := h.lt
  change nextOff.eval env = _ ∧ prevOff.eval env = _
  simp only [nextOff, prevOff, r1, r5, q5, Sym.eval, SBool.eval, he8, he12, he13, he14, he15, he16]
  interval_cases l <;> native_decide

private theorem out_setup (hp : Placed code k) {s : MachineState}
    (hc : s.pc = Host.addrOf (k + b15Offset)) (h : ColDone m0 ws .four s.data) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + b16Offset) ∧ OutHead m0 ws 0 s'.data) s := by
  refine exec_at (b15_in_code.trans hp.1 (by simp [b15])) e15 (Env.wf_nil _) hc (match_nil _)
    fun s' hm hc' ↦ .done _ ⟨hc', ?_⟩
  have hb := h.ctx.body.of_block (match_nil _) hm (Env.wf_nil _) rfl free_ok (by native_decide)
  have hd := hm.dmem_eq (Env.wf_nil _) rfl
  have h9 := hm.regs .X9 _ rfl; have h10 := hm.regs .X10 _ rfl; have h11 := hm.regs .X11 _ rfl
  sym_simp at h9 h10 h11
  have he19 : (Env.ofMachine s.data []).regs .X19 = cA m0 := congrArg UInt64.toBitVec h.ctx.x19
  have he21 : (Env.ofMachine s.data []).regs .X21 = gA m0 := congrArg UInt64.toBitVec h.ctx.x21
  have he20 : (Env.ofMachine s.data []).regs .X20 = oA m0 := congrArg UInt64.toBitVec h.ctx.x20
  refine ⟨⟨hb, by native_decide, hm.regs .X8 _ rfl, ?_, ?_, ?_, hm.regs .X12 _ rfl, hm.regs .X13 _ rfl,
    hm.regs .X14 _ rfl, hm.regs .X15 _ rfl, hm.regs .X16 _ rfl, (hm.regs .X19 _ rfl).trans he19⟩,
    ⟨by rw [hd]; exact h.mem.g, by rw [hd]; exact h.mem.c, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩⟩
  · exact h9.trans (congrArg (· + 16#64) he19)
  · exact h10.trans (by rw [he21]; change gA m0 + 16#64 = (gA m0 + 0#64) + 16#64; rw [BitVec.add_zero])
  · exact h11.trans (by rw [he20]; change oA m0 + 16#64 = (oA m0 + 0#64) + 16#64; rw [BitVec.add_zero])

private theorem out_head (hp : Placed code k) {l : Nat} {s : MachineState}
    (hc : s.pc = Host.addrOf (k + b16Offset)) (h : OutHead m0 ws l s.data) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + b17Offset) ∧ Out m0 ws l 0 s'.data) s := by
  refine exec_at (b16_in_code.trans hp.1 (by simp [b16])) e16 (Env.wf_nil _) hc (match_nil _)
    fun s' hm hc' ↦ .done _ ⟨hc', ?_⟩
  have hb := h.regs.body.of_block (match_nil _) hm (Env.wf_nil _) rfl free_ok (by native_decide)
  have hr := h.regs.keep hb (KeccakGkr.Match.regs_keep (match_nil _) hm _ (by native_decide))
  have hd := hm.dmem_eq (Env.wf_nil _) rfl
  have h17 := hm.regs .X17 (.bin .add .W64 nextOff (.reg .X9)) rfl
  have h18 := hm.regs .X18 (.bin .add .W64 (.reg .X19) prevOff) rfl
  have ⟨eN, eP⟩ := colOffsets h.regs
  refine ⟨hr, by rw [Nat.add_zero]; exact h.mem.keep hd, by native_decide,
    (hm.regs .X0 (.reg .X11) rfl).trans h.regs.x11, (hm.regs .X1 (.reg .X10) rfl).trans h.regs.x10,
    hm.regs .X2 (.lit 1) rfl, ?_, ?_⟩
  · refine h17.trans ?_
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [eN, show (Env.ofMachine s.data []).regs .X9 = _ from h.regs.x9]
    unfold aN atEW
    simp only [Nat.add_zero]
    ac_rfl
  · refine h18.trans ?_
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [eP, show (Env.ofMachine s.data []).regs .X19 = _ from h.regs.x19]
    rfl

private theorem out_loop (hp : Placed code k) (hpre : LinearTransposePre ws m0) {l z : Nat} {s : MachineState}
    (hc : s.pc = Host.addrOf (k + b17Offset)) (h : Out m0 ws l z s.data) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + b18Offset) ∧
      OutRegs m0 s'.data l ∧ OutMem m0 ws (64 * l + 64) s'.data) s :=
  Sym.loop (fun n s ↦ ∃ z, n = 64 - z ∧ s.pc = Host.addrOf (k + b17Offset) ∧ Out m0 ws l z s.data)
    (fun _ s ⟨z, hn, hc, h⟩ ↦ (out_step hp hpre hc h).mono fun s' h' ↦ by
      rcases h' with ⟨hc', h'⟩ | he
      · exact .inr ⟨64 - (z + 1), by have := h.lt; omega, z + 1, rfl, hc', h'⟩
      · exact .inl he)
    ⟨z, rfl, hc, h⟩

omit [Host] in
private theorem nextLanePtr (a : BitVec 64) (l : Nat) :
    atEW a (64 * l + 0) + 16#64 + 1536#64 = atEW a (64 * (l + 1) + 0) + 16#64 := by
  have e : atEW a (64 * l + 0) + 1536#64 = atEW a (64 * (l + 1) + 0) := by
    rw [atEW, atEW, show 1536#64 = BitVec.ofNat 64 1536 from rfl, NativeRustcVm.addr_add_add]
    congr 2
  calc
    _ = (atEW a (64 * l + 0) + 1536#64) + 16#64 := by ac_rfl
    _ = _ := congrArg (· + 16#64) e

private theorem out_next (hp : Placed code k) {l : Nat} {s : MachineState}
    (hc : s.pc = Host.addrOf (k + b18Offset)) (hr : OutRegs m0 s.data l) (h : OutMem m0 ws (64 * l + 64) s.data) :
    Eventually (step1 Host.exe) (fun s' ↦ (s'.pc = Host.addrOf (k + b16Offset) ∧ OutHead m0 ws (l + 1) s'.data) ∨
      (s'.pc = Host.addrOf (k + b19Offset) ∧ OutDone m0 ws s'.data)) s := by
  have hl := hr.lt
  refine exec_at (b18_in_code.trans hp.1 (by simp [b18])) e18 (Env.wf_nil _) hc (match_nil _)
    fun s' hm hc' ↦ ?_
  have hb := hr.body.of_block (match_nil _) hm (Env.wf_nil _) rfl free_ok (by native_decide)
  have hd := hm.dmem_eq (Env.wf_nil _) rfl
  have e8 : (Env.ofMachine s.data []).regs .X8 = BitVec.ofNat 64 l := hr.x8
  have h8 := hm.regs .X8 _ rfl
  simp only [PcOk] at hc'
  sym_simp at hc' h8
  simp only [e8, BitVec.ofNat_add_ofNat] at hc' h8
  by_cases hlast : l = 24
  · subst l
    simp only [show (BitVec.ofNat 64 (24 + 1) == 25#64) = true from rfl, Bool.not_true,
      Bool.false_eq_true, ite_false, b18_length, b18Length] at hc'
    exact .done _ (.inr ⟨hc', hb, (h.keep hd).o⟩)
  · have hnot : (BitVec.ofNat 64 (l + 1) == 25#64) = false := by
      rw [beq_eq_false_iff_ne]; intro e
      have e := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at e
      change l + 1 = 25 at e
      omega
    simp only [hnot, Bool.not_false, ite_true] at hc'
    have h10 := hm.regs .X10 _ rfl; have h11 := hm.regs .X11 _ rfl
    sym_simp at h10 h11
    have e10 : (Env.ofMachine s.data []).regs .X10 = _ := hr.x10
    have e11 : (Env.ofMachine s.data []).regs .X11 = _ := hr.x11
    refine .done _ (.inl ⟨hc'.trans (hp.label label_15_at), ⟨hb, by omega, h8,
      (hm.regs .X9 _ rfl).trans hr.x9, ?_, ?_, (hm.regs .X12 _ rfl).trans hr.x12,
      (hm.regs .X13 _ rfl).trans hr.x13, (hm.regs .X14 _ rfl).trans hr.x14, (hm.regs .X15 _ rfl).trans hr.x15,
      (hm.regs .X16 _ rfl).trans hr.x16, (hm.regs .X19 _ rfl).trans hr.x19⟩, ?_⟩)
    · refine h10.trans ?_
      rw [e10]; exact nextLanePtr _ _
    · refine h11.trans ?_
      rw [e11]; exact nextLanePtr _ _
    · rw [show 64 * (l + 1) = 64 * l + 64 by omega]; exact h.keep hd

theorem output (hp : Placed code k) (hpre : LinearTransposePre ws m0) {s : MachineState}
    (hc : s.pc = Host.addrOf (k + b15Offset)) (h : ColDone m0 ws .four s.data) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + b19Offset) ∧ OutDone m0 ws s'.data) s :=
  (out_setup hp hc h).bind fun s1 ⟨hc1, h1⟩ ↦
    Sym.loop (fun n s ↦ ∃ l, n = 25 - l ∧ s.pc = Host.addrOf (k + b16Offset) ∧ OutHead m0 ws l s.data)
      (fun _ _ ⟨l, hn, hc, h⟩ ↦ (out_head hp hc h).bind fun _ ⟨hc', h'⟩ ↦
        (out_loop hp hpre hc' h').bind fun _ ⟨hc'', hr, hm⟩ ↦
          (out_next hp hc'' hr hm).mono fun _ he ↦ by
            rcases he with ⟨hc', h'⟩ | he
            · exact .inr ⟨25 - (l + 1), by have := h.regs.lt; omega, l + 1, rfl, hc', h'⟩
            · exact .inl he)
      ⟨0, rfl, hc1, h1⟩

end

end NativeRustcVmArm.KeccakGkr.LinearTranspose
