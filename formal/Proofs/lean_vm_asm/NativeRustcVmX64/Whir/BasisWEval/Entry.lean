module

public import NativeRustcVmX64.Whir.BasisWEval.Steps
public import NativeRustcVmX64.KeccakGkr.Common

/-! Save the point arguments, read the Keccak placement, and select the first scale. -/

namespace NativeRustcVmX64.Whir.BasisWEval

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Whir NativeRustcVmX64.Transcript
open NativeRustcVmX64.Vm.BasisWEval
open LeanVM.Protocol.Verifier (qkeccak)
open NativeRustcVmX64.KeccakGkr (label_of_infix)
open NativeRustcVm.Transcript (off off_add off_zero)

@[expose] public section

structure A4 (m0 : MachineData) (ba : BasisAddrs) (b : BasisW) (v : Vals) (d : MachineData) : Prop where
  base : Base m0 ba 24 d
  rbx : reg d .rbx = ba.scales
  rbp : reg d .rbp = sA ba (min 1 ba.count)
  r12 : reg d .r12 = reg m0 .rdi
  r13 : reg d .r13 = reg m0 .rsi
  r15 : reg d .r15 = ba.count.toUInt64.toBitVec
  rax : reg d .rax = (v.L.placement qkeccak).variableCount.toUInt64.toBitVec
  rdx : reg d .rdx = (v.L.placement qkeccak).index.toUInt64.toBitVec
  scale : FE m0 d 128 (sAt b.scales 0)

end

public section

theorem test64 (x : BitVec 64) :
    CmpOp.apply .eq .W64 (BinOp.apply .and .W64 x x) (BitVec.ofNat 64 0) = decide (x.toNat = 0) := by
  simp only [BinOp.apply, CmpOp.apply, low_W64, ext_W64, BitVec.and_self]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_ofNat]

theorem sA_zero (ba : BasisAddrs) : sA ba 0 = ba.scales := by simp [sA, off]

theorem sA_succ (ba : BasisAddrs) (j : Nat) : sA ba j + 24#64 = sA ba (j + 1) := by
  rw [sA, sA, off_add, Nat.mul_succ]

theorem inf [Host] {k : Nat} (hp : Placed code k) {ds : List Directive} {j : Nat}
    (hb : ds.IsInfixAt code j) (hne : ds ≠ []) : ds.IsInfixAt Host.prog (k + j) := infix_of hb hne hp

variable [Host] {k : Nat} {m0 : MachineData} {ba : BasisAddrs} {b : BasisW} {v : Vals}

/-- The prologue and the first scale, up to the ring claim's call block. -/
theorem entry (hp : Placed code k) (h : In m0 ba b v)
    (hpl : ∀ L, Spec (Labels.label NativeRustcVmX64.Vm.LayoutWPlacement.entryLabel) (LayoutWPlacementPre L)
      (LayoutWPlacementPost L)) {R : MachineState → Prop}
    (cont : ∀ st : MachineState, st.pc = Host.addrOf (k + b4Offset) → A4 m0 ba b v st.data →
      Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R ⟨m0, Host.addrOf (k + b0Offset)⟩ := by
  let p := reg m0 .rsi
  let ret0 := (Host.addrOf (k + b0Offset + b0.length)).toBitVec
  have hwf : (envB m0 m0 [(p, 56)] ret0).WF := h.wf1 (fun _ hx ↦ hx) h.basis
  have hm : Match (envB m0 m0 [(p, 56)] ret0) entryS m0 :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨match_rsp, (eval_ptr rfl).symm, trivial⟩ trivial trivial trivial
  refine exec_then (inf hp b0_in_code (by simp [b0])) exit_b0 hwf (fun _ _ ↦ rfl) hm
    fun st1 hm1 hpc1 ↦ ?_
  obtain ⟨hpro, h0, hr13, hr12, hrbx, hr15, hrdi, hrsi, w40, w48, w72⟩ := ok_b0
  have hf1 : Fb m0 16 st1.data := Fr.of_prologue h.stackOk N_ge hwf hm1 hpro slots_le slots_cs
    (fun w hw ↦ (h0 w hw).1)
  have l0 : (envB m0 m0 [(p, 56)] ret0).load 1 0 8 = ba.scales :=
    load_ofMachine (r := 1) (o := 0) rfl (h.word0 0 (by native_decide))
  have l8 : (envB m0 m0 [(p, 56)] ret0).load 1 8 8 = ba.count.toUInt64.toBitVec :=
    load_ofMachine (r := 1) (o := 8) rfl (h.word0 1 (by native_decide))
  have l16 : (envB m0 m0 [(p, 56)] ret0).load 1 16 8 = ba.layout :=
    load_ofMachine (r := 1) (o := 16) rfl (h.word0 2 (by native_decide))
  have base1 : Base m0 ba 16 st1.data :=
    ⟨hf1, FW.wrote hm1 (by omega) w40 rfl, FW.wrote hm1 (by omega) w48 rfl, FW.wrote hm1 (by omega) w72 l16⟩
  have a13 : reg st1.data .r13 = p := (reg_eval hm1 hr13).trans (eval_ptr rfl)
  have a12 : reg st1.data .r12 = reg m0 .rdi := reg_eval hm1 hr12
  have a15 : reg st1.data .r15 = ba.count.toUInt64.toBitVec := (reg_eval hm1 hr15).trans l8
  have abx : reg st1.data .rbx = ba.scales := (reg_eval hm1 hrbx).trans l0
  have adi : reg st1.data .rdi = ba.layout := (reg_eval hm1 hrdi).trans l16
  have asi : reg st1.data .rsi = 5#64 := reg_eval hm1 hrsi
  have hle0 : 336 - 16 + layoutWPlacementStack ≤ basisWEvalStack := stack_le.2.2.2.2.1
  have hpre : LayoutWPlacementPre v.L st1.data := by
    refine ⟨h.stackOk_at hf1 (by omega) hle0, ?_, ?_, ?_⟩
    · rw [asi]; native_decide
    · rw [adi]; exact h.layoutAt hf1
    · rw [adi]; exact (h.argIn hf1 (by omega) hle0 h.layoutIn).1
  refine Fr.call (c := 16) (Nc := layoutWPlacementStack) (lo := 24) (len := 0)
    (X := fun _ ↦ False) h.stackOk N_ge (by omega) hle0 slots_c16 (by omega) (fun _ hx ↦ hx.elim)
    (fun _ hx ↦ hx.elim) (hpl v.L) hf1 hpc1 hpre
    (fun _ hq ↦ ⟨NativeRustcVm.SameOutside.mono hq.2.2.1 fun _ hx ↦ hx.elim, hq.2.2.2⟩)
    fun m2 hf2 hq2 hk2 hcs2 ↦ ?_
  obtain ⟨hy0, hy1, -, -⟩ := hq2
  rw [asi, show (5#64).toNat = qkeccak from rfl] at hy0 hy1
  have base2 : Base m0 ba 24 m2 := base1.call hf2 hk2 (by omega) (.inr (by omega))
  rw [show k + b0Offset + b0.length = k + b1Offset by rw [Nat.add_assoc, b0_next]]
  obtain ⟨hmid1, hmem1, hk1⟩ := ok_b1
  refine h.block hf2 (h.wf0 hf2 (ret := 0)) (inf hp b1_in_code (by simp [b1])) exit_b1 nofun
    (match_body hf2 ⟨rfl, trivial⟩) hmid1 (h0_of_nil hmem1) fun st3 hm3 hpc3 hf3 ↦ ?_
  have base3 := base2.nil hf3 (h.wf0 hf2) hm3 hmem1
  have kr (r : Reg64) (hr : r ∈ [.rax, .rdx, .rbx, .r12, .r13, .r15]) := keeps_reg hm3 hk1 hr
  have rax := (kr .rax (by simp)).trans hy0
  have rdx := (kr .rdx (by simp)).trans hy1
  have rbx : reg st3.data .rbx = ba.scales := (kr .rbx (by simp)).trans ((hcs2 .rbx rfl).trans abx)
  have r12 : reg st3.data .r12 = reg m0 .rdi := (kr .r12 (by simp)).trans ((hcs2 .r12 rfl).trans a12)
  have r13 : reg st3.data .r13 = p := (kr .r13 (by simp)).trans ((hcs2 .r13 rfl).trans a13)
  have r15 : reg st3.data .r15 = ba.count.toUInt64.toBitVec := (kr .r15 (by simp)).trans ((hcs2 .r15 rfl).trans a15)
  have htest : c1.eval (envB m0 m2 [] 0) = decide (ba.count = 0) := by
    simp only [c1, SBool.eval, Sym.eval, test64]
    rw [show (envB m0 m2 [] 0).regs .r15 = _ from (hcs2 .r15 rfl).trans a15, toNat_bv_toUInt64 (count_lt h)]
  simp only [PcOk, htest] at hpc3
  by_cases hn : ba.count = 0
  · simp only [hn, decide_true, ite_true] at hpc3
    obtain ⟨hmid, hws, hmiss, hbp, hkeeps, w0, w1, w2⟩ := ok_b3
    have hwf3 := h.wf0 hf3 (ret := 0)
    refine at_pc (hpc3.trans (label_of_infix hp b3_in_code rfl))
      (h.block hf3 hwf3 (inf hp b3_in_code (by simp [b3])) exit_b3 nofun
        (match_body hf3 ⟨rfl, trivial⟩) hmid (fun w hw ↦ (hws w hw).1) fun st4 hm4 hpc4 hf4 ↦ ?_)
    simp only [PcOk] at hpc4
    have z : sAt b.scales 0 = 0 := sAt_ge (by rw [h.pre.2.1.scales_size, hn])
    refine cont st4 (hpc4.trans (by rw [Nat.add_assoc, b3_next]))
      ⟨base3.block hf4 hwf3 hm4 hmid hmiss (by simp) (by simp) (by simp),
        (keeps_reg hm4 hkeeps (by simp)).trans rbx, ?_,
        (keeps_reg hm4 hkeeps (by simp)).trans r12, (keeps_reg hm4 hkeeps (by simp)).trans r13,
        (keeps_reg hm4 hkeeps (by simp)).trans r15, (keeps_reg hm4 hkeeps (by simp)).trans rax,
        (keeps_reg hm4 hkeeps (by simp)).trans rdx, ?_⟩
    · rw [reg_eval hm4 hbp, hn, Nat.min_zero, sA_zero]; exact rbx
    · rw [z]; exact FE.of_words (FW.wrote hm4 (by native_decide) w0 rfl)
        (FW.wrote hm4 (by native_decide) w1 rfl) (FW.wrote hm4 (by native_decide) w2 rfl)
  · simp only [hn, decide_false, Bool.false_eq_true, ite_false] at hpc3
    have hz : 0 < ba.count := Nat.pos_of_ne_zero hn
    have wf := h.wf1 hf3.frame.kept (h.scaleIn (j := 0) hz) (ret := 0)
    have hm : Match (envB m0 st3.data [(sA ba 0, 24)]) (scaleS .rbx) st3.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hf3.frame.rsp_eval,
        known_ptr rfl (by rw [sA_zero]; exact rbx), trivial⟩ trivial trivial trivial
    obtain ⟨hmid, hws, hmiss, hbx, hbp, hkeeps, w0, w1, w2⟩ := ok_b2
    refine at_pc (hpc3.trans (by rw [Nat.add_assoc, b1_next]))
      (h.block hf3 wf (inf hp b2_in_code (by simp [b2])) exit_b2 nofun hm hmid
        (fun w hw ↦ (hws w hw).1) fun st4 hm4 hpc4 hf4 ↦ ?_)
    obtain ⟨hs0, hs1, hs2⟩ := h.scaleAt hf3 (j := 0) hz
    refine cont st4 (hpc4.trans (label_of_infix hp b4_in_code rfl))
      ⟨base3.block hf4 wf hm4 hmid hmiss (by simp) (by simp) (by simp), ?_, ?_,
        (keeps_reg hm4 hkeeps (by simp)).trans r12, (keeps_reg hm4 hkeeps (by simp)).trans r13,
        (keeps_reg hm4 hkeeps (by simp)).trans r15, (keeps_reg hm4 hkeeps (by simp)).trans rax,
        (keeps_reg hm4 hkeeps (by simp)).trans rdx,
        FE.of_words (FW.wrote hm4 (by native_decide) w0 (load_ofMachine (r := 1) rfl hs0))
          (FW.wrote hm4 (by native_decide) w1 (load_ofMachine (r := 1) rfl hs1))
          (FW.wrote hm4 (by native_decide) w2 (load_ofMachine (r := 1) rfl hs2))⟩
    · rw [reg_eval hm4 hbx, eval_ptr rfl, sA_zero]
    · rw [reg_eval hm4 hbp, show min 1 ba.count = 0 + 1 by omega, ← sA_succ]
      rfl

end

end NativeRustcVmX64.Whir.BasisWEval
