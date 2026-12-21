module

public import NativeRustcVmX64.Ring.Weight.Entry
public import NativeRustcVmX64.Ring.Weight.Sum
public import NativeRustcVmX64.Ring.Weight.Copy
public import NativeRustcVmX64.Ring.Weight.Outer
public import NativeRustcVmX64.Ring.Weight.EmptyQ

namespace NativeRustcVmX64.Ring.Weight

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript
open NativeRustcVmX64.Arrays hiding after after_eq
open NativeRustcVmX64.Vm.RingWeight NativeVm.Model
open NativeRustcVm.Transcript (off off_zero)

public section

set_option linter.concreteInstances false

private abbrev plus3 : Sym := .bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .rax) (.lit 2))
private abbrev boundQ : Sym := .ite (.cmp .ult .W64 (.reg .rbx) (.reg .r13)) (.reg .rbx) (.reg .r13)
private abbrev noQ : Exit := .cond (.cmp .eq .W64 (.bin .and .W64 (.reg .rbx) (.reg .rbx)) (.lit 0)) label_15

private theorem setupFacts :
    let U := after b11 stk
    exec b11 stk = some (U, noQ) ∧ MidOk F 8 slots U = true ∧
      Writes U (fun o n ↦ 72 ≤ o ∧ o + n ≤ 88) ∧
      (∀ j < 8, findWrite 0 (72 + j) U.mem = some (plus3, j)) ∧
      (∀ j < 8, findWrite 0 (80 + j) U.mem = some (.reg .r12, j)) ∧
      U.reg .r13 = some boundQ ∧ U.reg .r12 = some (.reg .r12) := by
  unfold Writes
  decide +kernel

private theorem startFacts :
    let U := after b12 stk
    exec b12 stk = some (U, .fall) ∧ MidOk F 8 slots U = true ∧
      Writes U (fun o n ↦ 136 ≤ o ∧ o + n ≤ 144) ∧
      (∀ j < 8, findWrite 0 (136 + j) U.mem = some (.reg .r13, j)) ∧
      U.reg .r13 = some (.reg .r13) ∧ U.reg .r12 = some (.reg .r12) ∧ U.reg .rdi = some (.lit 0) ∧
      U.reg .rbp = some (ptr 8) ∧ U.reg .rbx = some (ptr 88) ∧ U.reg .r15 = some (ptr 168) ∧
      U.reg .rsi = some (.lit 0) ∧ U.reg .rdx = some (.lit 0) ∧ U.reg .rcx = some (.lit 0) := by
  unfold Writes
  decide +kernel

variable [Host] {m : MachineData} {k : Nat}

private theorem turns (hp : Placed code k) (h : RingWeightPre m)
    (hmul : Spec (Kraken.Labels.label! mulLabel) EWMulPre EWMulPost)
    (hsq : Spec (Kraken.Labels.label! sqLabel) EWSquarePre EWSquarePost)
    (hnr : 0 < nR m) {s : MachineState} (initial : CopyDone m k s) :
    Eventually (step1 Host.exe) (Goal m) s := by
  have hN : nR m ≤ 36 := h.2.1
  obtain ⟨pc, hc, live, hP⟩ := initial
  have hwf := wfBare (ret := 0) h hc
  obtain ⟨run, mid, writes, tagN, tagC, r13, r12⟩ := setupFacts
  refine exec_at (placed hp b11_in_code) run hwf nofun pc (stkMatch hc) fun s1 hm1 pc1 ↦ ?_
  have hf1 := blockLow h hc hwf hm1 mid fun w hw ↦ ⟨(writes w hw).1, by have := (writes w hw).2; omega⟩
  have hk1 := keepsBlock h hwf hm1 (p := fun j ↦ 88 ≤ j ∧ j < 1056)
    (fun _ h ↦ by omega) (fun w hw' ↦ ⟨(writes w hw').1, fun _ hj ↦ .inr ((writes w hw').2.2.trans hj.1)⟩)
  have hP1 : PowAt m s1.data (P m 0) := ⟨fun i hi ↦ keepEW (hP.atCell i hi) fun _ hl hh ↦
    hk1 _ ⟨by unfold powerOff at hl; omega, by unfold powerOff at hh; omega⟩⟩
  have r12_1 := (hm1.regs _ _ r12).trans live.r12
  have bytes := storedWord hm1 (by decide : 72 + 8 ≤ 1112) tagN
  have cptr := storedWord hm1 (by decide : 80 + 8 ≤ 1112) tagC
  change localWord m s1.data 80 (reg s.data .r12) at cptr
  rw [live.r12] at cptr
  have bytes_eq : plus3.eval (E m s.data [] 0) = BitVec.ofNat 64 (24*nR m) := by
    rw [plus3, eval_add, eval_mul, eval_reg, eval_lit]
    change reg s.data .rax + reg s.data .rax * 2#64 = _
    rw [live.rax, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
    congr 1
    omega
  rw [bytes_eq] at bytes
  have hOut := keepWord live.out fun _ _ _ ↦ hk1 _ (by omega)
  have hQ := keepWord live.qPtr fun _ _ _ ↦ hk1 _ (by omega)
  have rbx_n : reg s.data .rbx = BitVec.ofNat 64 (nQ m) := by
    rw [live.rbx]; exact (BitVec.ofNat_toNat 64 (reg m .r8)).symm
  have r13_n : reg s.data .r13 = BitVec.ofNat 64 (nR m) := by
    rw [live.r13]; exact (BitVec.ofNat_toNat 64 (reg m .rdx)).symm
  have qbound : nQ m < 2 ^ 64 := (reg m .r8).isLt
  have branch : (.bin .and .W64 (.reg .rbx) (.reg .rbx) : Sym).eval (E m s.data [] 0) = BitVec.ofNat 64 (nQ m) := by
    change reg s.data .rbx &&& reg s.data .rbx = _
    rw [BitVec.and_self, rbx_n]
  simp only [PcOk] at pc1
  rw [eval_cmp_eq, branch, eval_lit, ofNat_beq qbound (by decide)] at pc1
  obtain ⟨yes, no⟩ := pc_cond pc1
  by_cases nq0 : nQ m = 0
  · exact emptyQPath hp h hsq ((yes (by simp [nq0])).trans (hp.label label_15_at)) hf1 hnr nq0 r12_1 bytes cptr hOut hP1
  · have hmN : 0 < mn m := Nat.lt_min.mpr ⟨hnr, by omega⟩
    have min_eq : boundQ.eval (E m s.data [] 0) = BitVec.ofNat 64 (mn m) := by
      change (if (reg s.data .rbx).ult (reg s.data .r13) then reg s.data .rbx else reg s.data .r13) = _
      rw [rbx_n, r13_n]
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt qbound, Nat.mod_eq_of_lt (by omega : nR m < 2^64)]
      by_cases hlt : nQ m < nR m
      · simp [hlt, mn, Nat.min_eq_right (Nat.le_of_lt hlt)]
      · simp [hlt, mn, Nat.min_eq_left (Nat.le_of_not_gt hlt)]
    have r13_1 : reg s1.data .r13 = BitVec.ofNat 64 (mn m) := (hm1.regs _ _ r13).trans min_eq
    have wf1 := wfBare (ret := 0) h hf1
    obtain ⟨run1, mid1, writes1, tagM, r13_2, r12_2, di2, bp2, bx2, r15_2, si2, dx2, cx2⟩ := startFacts
    refine exec_at (placed hp b12_in_code) run1 wf1 nofun
      ((no (by simp [nq0])).trans (congrArg Host.addrOf (by rw [Nat.add_assoc]; rfl))) (stkMatch hf1) fun s2 hm2 pc2 ↦ ?_
    have hf2 := blockLow h hf1 wf1 hm2 mid1 fun w hw ↦ ⟨(writes1 w hw).1, by have := (writes1 w hw).2; omega⟩
    have hk2 := keepsBlock h wf1 hm2 (p := fun j ↦ j < 136 ∨ 144 ≤ j ∧ j < 1056)
      (fun _ h ↦ by omega) (fun w hw' ↦ ⟨(writes1 w hw').1, fun _ hj ↦ by have := (writes1 w hw').2; omega⟩)
    have hP2 : PowAt m s2.data (P m 0) := ⟨fun i hi ↦ keepEW (hP1.atCell i hi) fun _ hl hh ↦
      hk2 _ (.inr ⟨by unfold powerOff at hl; omega, by unfold powerOff at hh; omega⟩)⟩
    have hLen := storedWord hm2 (by decide : 136 + 8 ≤ 1112) tagM
    change localWord m s2.data 136 (reg s1.data .r13) at hLen
    rw [r13_1] at hLen
    have hzero : total s2.data = T m 0 := by
      have a : reg s2.data .rsi = 0 := hm2.regs _ _ si2
      have b : reg s2.data .rdx = 0 := hm2.regs _ _ dx2
      have c : reg s2.data .rcx = 0 := hm2.regs _ _ cx2
      rw [total, a, b, c, tZero]; rfl
    exact normalPath hp h hmul hsq hmN (pc2.trans (congrArg Host.addrOf (by rw [Nat.add_assoc]; rfl)))
      ⟨hf2, by decide, hP2, keepWord bytes (fun _ _ _ ↦ hk2 _ (by omega)),
        keepWord cptr (fun _ _ _ ↦ hk2 _ (by omega)), keepWord hOut (fun _ _ _ ↦ hk2 _ (by omega)), hLen,
        keepWord hQ (fun _ _ _ ↦ hk2 _ (by omega)), hm2.regs _ _ di2, (hm2.regs _ _ r12_2).trans r12_1,
        (hm2.regs _ _ r13_2).trans r13_1, hm2.regs _ _ bp2, hm2.regs _ _ bx2, hm2.regs _ _ r15_2, hzero⟩

/-- The placed x64 `ring_weight` computes the exact cubic field weight and writes `Some`
into its sret slot. The initialization call follows the read-only ELF GOT binding. -/
theorem ringWeight_spec (hp : Placed code k)
    (hmul : Spec (Kraken.Labels.label! mulLabel) EWMulPre EWMulPost)
    (hsq : Spec (Kraken.Labels.label! sqLabel) EWSquarePre EWSquarePost)
    (hmset : Spec (Kraken.Labels.label! "memset") MemsetPre MemsetPost) :
    Spec (Kraken.Labels.label! entryLabel) RingWeightPre RingWeightPost := by
  intro m h
  refine (enterW hp hmset m h).bind ?_
  rintro st (⟨hpc,h0,hc,ho,h12⟩ | ⟨hc,hl,(⟨hpc,hn⟩ | ⟨hpc,hcx,h1⟩)⟩)
  · exact sumPath hp h h0 hpc hc ho h12
  · exact (copyPairs hp h hpc hc hn hl).bind fun _ hf ↦ turns hp h hmul hsq (by omega) hf
  · exact (copyLast hp h hpc hc h1 hcx hl).bind fun _ hf ↦ turns hp h hmul hsq (by omega) hf

end
end NativeRustcVmX64.Ring.Weight
