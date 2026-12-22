module

public import NativeRustcVmX64.Ring.Weight.Exit
public import NativeRustcVmX64.Ring.Weight.Mul
public import NativeRustcVmX64.Ring.Weight.Sq

namespace NativeRustcVmX64.Ring.Weight

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript
open NativeRustcVmX64.Arrays hiding after after_eq
open NativeRustcVmX64.Vm.RingWeight NativeVm.Model
open NativeRustcVm (EWAt ewOf)
open NativeRustcVm.Ring (coeffCount)
open NativeRustcVm.Transcript (off off_add off_zero)

public section

set_option linter.concreteInstances false

structure Outer (m : MachineData) (n : Nat) (d : MachineData) : Prop where
  frame : Ctx m 8 d
  lt : n < 64
  powers : PowAt m d (P m n)
  bytes : localWord m d 72 (BitVec.ofNat 64 (24 * nR m))
  cp : localWord m d 80 (cPtr m)
  out : localWord m d 128 (out m)
  len : localWord m d 136 (BitVec.ofNat 64 (mn m))
  qp : localWord m d 144 (qPtr m)
  rdi : reg d .rdi = BitVec.ofNat 64 (24 * n)
  r12 : reg d .r12 = cPtr m
  r13 : reg d .r13 = BitVec.ofNat 64 (mn m)
  rbp : reg d .rbp = off (fb m) 8
  rbx : reg d .rbx = off (fb m) 88
  r15 : reg d .r15 = off (fb m) 168
  total : total d = T m n

private abbrev xor (a b : Nat) : Sym := .bin .xor .W64 (.load 0 a 8) (.load 0 b 8)
private abbrev adv : Sym := .bin .add .W64 (.lit 24) (.load 0 40 8)
private abbrev guard19 : Exit := .cond (.not (.cmp .eq .W64 adv (.lit 1536))) label_7

private theorem prepareFacts :
    let U := after b13 (coefWin .rdi)
    exec b13 (coefWin .rdi) = some (U, .fall) ∧ MidOk F 8 slots U = true ∧
      Writes U (fun o n ↦ 8 ≤ o ∧ o + n ≤ 72) ∧
      Stores U 0 8 (.load 1 0 8) (.load 1 8 8) (.load 1 16 8) ∧
      Stores U 0 48 (.reg .rsi) (.reg .rdx) (.reg .rcx) ∧
      (∀ j < 8, findWrite 0 (40 + j) U.mem = some (.reg .rdi, j)) ∧
      U.reg .r14 = some (ptr 192) ∧ U.reg .r12 = some (.load 0 144 8) ∧ U.reg .r13 = some (.reg .r13) ∧
      U.reg .rbp = some (.reg .rbp) ∧ U.reg .rbx = some (.reg .rbx) ∧ U.reg .r15 = some (.reg .r15) := by
  simp only [Writes, Stores]
  repeat' first | native_decide | constructor

private theorem spillFacts :
    let U := after b16 stk
    exec b16 stk = some (U, .fall) ∧ MidOk F 8 slots U = true ∧
      Writes U (fun o n ↦ 32 ≤ o ∧ o + n ≤ 40 ∨ 152 ≤ o ∧ o + n ≤ 168) ∧
      (∀ j < 8, findWrite 0 (152 + j) U.mem = some (.load 0 8 8, j)) ∧
      (∀ j < 8, findWrite 0 (160 + j) U.mem = some (.load 0 16 8, j)) ∧
      (∀ j < 8, findWrite 0 (32 + j) U.mem = some (.load 0 24 8, j)) ∧
      U.reg .r13 = some (ptr 192) ∧ U.reg .r12 = some (.load 0 72 8) ∧ U.reg .rbx = some (.reg .rbx) := by
  unfold Writes
  native_decide

private theorem advanceFacts :
    let U := after b19 stk
    exec b19 stk = some (U, guard19) ∧ MidOk F 8 slots U = true ∧ U.mem = [] ∧
      U.reg .rsi = some (xor 48 152) ∧ U.reg .rdx = some (xor 56 160) ∧ U.reg .rcx = some (xor 64 32) ∧
      U.reg .rdi = some adv ∧ U.reg .r12 = some (.load 0 80 8) ∧ U.reg .r13 = some (.load 0 136 8) ∧
      U.reg .rbp = some (.reg .rbp) ∧ U.reg .rbx = some (.reg .rbx) ∧ U.reg .r15 = some (.reg .r15) := by
  native_decide

variable [Host] {m : MachineData} {k : Nat}

private theorem squareFinish (hp : Placed code k) (h : RingWeightPre m)
    (hsq : Spec (Labels.label sqLabel) EWSquarePre EWSquarePost) {n : Nat} {s : MachineState}
    (hnr : 0 < nR m) (hn : n < 64) (hpc : s.pc = Host.addrOf (k + b16Offset)) (hc : Ctx m 8 s.data)
    (hv : localEW m s.data 8 (term m n)) (hP : PowAt m s.data (P m n))
    (hsum : localEW m s.data 48 (T m n)) (hoff : localWord m s.data 40 (BitVec.ofNat 64 (24*n)))
    (hbytes : localWord m s.data 72 (BitVec.ofNat 64 (24*nR m))) (hcp : localWord m s.data 80 (cPtr m))
    (ho : localWord m s.data 128 (out m)) (hlen : localWord m s.data 136 (BitVec.ofNat 64 (mn m)))
    (hqp : localWord m s.data 144 (qPtr m)) (hbx : reg s.data .rbx = off (fb m) 88)
    (hbp : reg s.data .rbp = off (fb m) 8) (h15 : reg s.data .r15 = off (fb m) 168) :
    Eventually (step1 Host.exe) (fun f ↦
      (f.pc = Host.addrOf (k + b20Offset) ∧ Ctx m 8 f.data ∧ localWord m f.data 128 (out m) ∧ total f.data = T m 64) ∨
      (f.pc = Host.addrOf (k + b13Offset) ∧ Outer m (n+1) f.data)) s := by
  have hN : nR m ≤ 36 := h.2.1
  have wf0 := wfBare (ret := 0) h hc
  obtain ⟨run, mid, writes, tag0, tag1, tag2, r13, r12, rbx⟩ := spillFacts
  refine exec_at (placed hp b16_in_code) run wf0 nofun hpc (stkMatch hc) fun s1 hm1 pc1 ↦ ?_
  have hc1 := blockLow h hc wf0 hm1 mid fun w hw ↦ ⟨(writes w hw).1, by have := (writes w hw).2; omega⟩
  have hk1 := keepsBlock h wf0 hm1 (p := fun j ↦ 40 ≤ j ∧ j < 152 ∨ 168 ≤ j ∧ j < 1056)
    (fun _ h ↦ by omega) (fun w hw ↦ ⟨(writes w hw).1, fun _ hj ↦ by have := (writes w hw).2; omega⟩)
  have regs (r : Reg64) (hr : (after b16 stk).reg r = some (.reg r)) : reg s1.data r = reg s.data r := hm1.regs _ _ hr
  have hkP : PowAt m s1.data (P m n) := ⟨fun i hi ↦ keepEW (hP.atCell i hi) fun _ hl hh ↦
    hk1 _ (.inr ⟨by unfold powerOff at hl; omega, by unfold powerOff at hh; omega⟩)⟩
  have hv0 := ewLoad (r := 0) (o := 8) (rs := []) (ret := 0) hv
  have hstore0 := storedWord hm1 (by decide : 152 + 8 ≤ 1112) tag0
  have hstore1 := storedWord hm1 (by decide : 160 + 8 ≤ 1112) tag1
  have hstore2 := storedWord hm1 (by decide : 32 + 8 ≤ 1112) tag2
  rw [eval_load, hv0.1] at hstore0
  rw [eval_load, hv0.2.1] at hstore1
  rw [eval_load, hv0.2.2] at hstore2
  refine (squareAll hp h hsq false (n := n) (pc1.trans (congrArg Host.addrOf (by rw [Nat.add_assoc]; rfl)))
    ⟨hc1, hnr, (regs _ rbx).trans hbx, hm1.regs _ _ r13,
      (hm1.regs _ _ r12).trans (wordLoad hbytes), ⟨fun i hi ↦ by simpa only [fSq, Nat.not_lt_zero, ite_false] using hkP.atCell i hi⟩⟩).bind
    fun s2 ⟨pc2, hc2, hP2, hk2, hp2⟩ ↦ ?_
  have hk : Keeps m s.data s2.data (fun j ↦ 40 ≤ j ∧ j < 88 ∨ 128 ≤ j ∧ j < 152) :=
    fun j hj ↦ (hk2 _ (by omega)).trans (hk1 _ (by omega))
  have carries {o : Nat} {x : BitVec 64} (hword : localWord m s.data o x)
      (hb : ∀ j, o ≤ j → j < o + 8 → 40 ≤ j ∧ j < 88 ∨ 128 ≤ j ∧ j < 152) : localWord m s2.data o x :=
    keepWord hword fun _ hl hh ↦ hk _ (hb _ hl hh)
  have hpcLoad := wordLoad (rs := []) (ret := 0) (carries hcp (by omega))
  have hnLoad := wordLoad (rs := []) (ret := 0) (carries hlen (by omega))
  have hoLoad := wordLoad (rs := []) (ret := 0) (carries hoff (by omega))
  have loadSum := ewLoad (r := 0) (o := 48) (rs := []) (ret := 0)
    (keepEW hsum (fun _ hlo hhi ↦ hk _ (by omega)))
  have load0 := wordLoad (rs := []) (ret := 0) (keepWord hstore0 fun _ hl hh ↦ hk2 _ (by omega))
  have load1 := wordLoad (rs := []) (ret := 0) (keepWord hstore1 fun _ hl hh ↦ hk2 _ (by omega))
  have load2 := wordLoad (rs := []) (ret := 0) (keepWord hstore2 fun _ hl hh ↦ hk2 _ (by omega))
  have wf2 := wfBare (ret := 0) h hc2
  obtain ⟨run2, mid2, empty, si2, dx2, cx2, di2, r12_2, r13_2, bp2, bx2, r15_2⟩ := advanceFacts
  refine exec_at (placed hp b19_in_code) run2 wf2 nofun pc2 (stkMatch hc2) fun fin hm pc ↦ ?_
  have hcf := blockLow h hc2 wf2 hm mid2 (by unfold Writes; rw [empty]; simp)
  have hK := keepsBlock h wf2 hm (p := fun j ↦ j < 1112) (fun _ h ↦ h) (by rw [empty]; simp)
  have hcarry {o : Nat} {x : BitVec 64} (hword : localWord m s.data o x)
      (hb : ∀ j, o ≤ j → j < o + 8 → 40 ≤ j ∧ j < 88 ∨ 128 ≤ j ∧ j < 152) (hbound : o + 8 ≤ 1112) :
      localWord m fin.data o x := keepWord (carries hword hb) fun _ _ _ ↦ hK _ (by omega)
  have totalf : total fin.data = T m (n+1) := by
    have a : reg fin.data .rsi = (xor 48 152).eval (E m s2.data [] 0) := hm.regs _ _ si2
    have b : reg fin.data .rdx = (xor 56 160).eval (E m s2.data [] 0) := hm.regs _ _ dx2
    have c : reg fin.data .rcx = (xor 64 32).eval (E m s2.data [] 0) := hm.regs _ _ cx2
    rw [total, a, b, c]
    simp only [xor, eval_xor, eval_load, loadSum.1, loadSum.2.1, loadSum.2.2, load0, load1, load2, ewArg_xor, tNext m hn]
    simp only [ewArg, UInt64.ofBitVec_toBitVec]
  have stride : adv.eval (E m s2.data [] 0) = BitVec.ofNat 64 (24 * (n+1)) := by
    rw [adv, eval_add, eval_lit, eval_load, hoLoad, ← BitVec.ofNat_add, Nat.mul_succ, Nat.add_comm]
  simp only [PcOk] at pc
  rw [eval_not, eval_cmp_eq, stride, eval_lit, ofNat_beq (by omega) (by native_decide)] at pc
  obtain ⟨yes, no⟩ := pc_cond pc
  by_cases endN : n+1 = 64
  · exact .done _ (.inl ⟨(no (by simp [endN])).trans (congrArg Host.addrOf (by rw [Nat.add_assoc]; rfl)),
      hcf, hcarry ho (by omega) (by native_decide), by simpa only [endN] using totalf⟩)
  · have nz : 24 * (n+1) ≠ 1536 := by omega
    have hpF : PowAt m fin.data (P m (n+1)) := ⟨fun i hi ↦ by
      rw [pNext m hn hi]
      exact keepEW (hP2.atCell i hi) fun _ _ hh ↦ hK _ (by unfold powerOff at hh; omega)⟩
    exact .done _ (.inr ⟨(yes (by simp [nz])).trans (hp.label label_7_at), hcf, by omega, hpF,
      hcarry hbytes (by omega) (by native_decide), hcarry hcp (by omega) (by native_decide), hcarry ho (by omega) (by native_decide),
      hcarry hlen (by omega) (by native_decide), hcarry hqp (by omega) (by native_decide), (hm.regs _ _ di2).trans stride,
      (hm.regs _ _ r12_2).trans hpcLoad, (hm.regs _ _ r13_2).trans hnLoad,
      (hm.regs _ _ bp2).trans (hp2.2.1.trans ((regs _ (by native_decide)).trans hbp)),
      (hm.regs _ _ bx2).trans (hp2.1.trans ((regs _ rbx).trans hbx)),
      (hm.regs _ _ r15_2).trans (hp2.2.2.trans ((regs _ (by native_decide)).trans h15)), totalf⟩)

private theorem turn (hp : Placed code k) (h : RingWeightPre m)
    (hmul : Spec (Labels.label mulLabel) EWMulPre EWMulPost)
    (hsq : Spec (Labels.label sqLabel) EWSquarePre EWSquarePost) {n : Nat} {s : MachineState}
    (hmin : 0 < mn m) (hpc : s.pc = Host.addrOf (k + b13Offset)) (hI : Outer m n s.data) :
    Eventually (step1 Host.exe) (fun f ↦
      (f.pc = Host.addrOf (k + b20Offset) ∧ Ctx m 8 f.data ∧ localWord m f.data 128 (out m) ∧ total f.data = T m 64) ∨
      (f.pc = Host.addrOf (k + b13Offset) ∧ Outer m (n+1) f.data)) s := by
  let a := off (cPtr m) (24*n)
  let env := E m s.data [(a,24)] 0
  have hn := hI.lt
  have hN : nR m ≤ 36 := h.2.1
  have hwf : env.WF := wfWin h hI.frame h.2.2.2.2.1.1 h.2.2.2.2.1.2
    (show 24*n+24 ≤ 24*coeffCount by unfold coeffCount; omega) (by native_decide)
  have hm : Match env (coefWin .rdi) s.data := by
    refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hI.frame.frame.rsp_eval, trivial⟩ trivial trivial ⟨?_, trivial⟩
    change (ptrPlus .r12 .rdi).eval env = a + BitVec.ofInt 64 0
    rw [ptrPlus, eval_add, eval_reg, eval_reg]
    change reg s.data .r12 + reg s.data .rdi = _
    rw [hI.r12, hI.rdi]; simp [a]
  obtain ⟨run, mid, writes, coeff, sum, index, r14, r12, r13, rbp, rbx, r15⟩ := prepareFacts
  refine exec_at (placed hp b13_in_code) run hwf nofun hpc hm fun s1 hm1 pc1 ↦ ?_
  have hc1 := blockLow h hI.frame hwf hm1 mid fun w hw ↦ ⟨(writes w hw).1, by have := (writes w hw).2; omega⟩
  have hk1 := keepsBlock h hwf hm1 (p := fun j ↦ 72 ≤ j ∧ j < 1056)
    (fun _ h ↦ by omega) (fun w hw' ↦ ⟨(writes w hw').1, fun _ hj ↦ .inr ((writes w hw').2.2.trans hj.1)⟩)
  have hP1 : PowAt m s1.data (P m n) := ⟨fun i hi ↦ keepEW (hI.powers.atCell i hi) fun _ hl hh ↦
    hk1 _ ⟨by unfold powerOff at hl; omega, by unfold powerOff at hh; omega⟩⟩
  have coeffLoad := ewLoad (r := 1) (o := 0) (rs := [(a,24)]) (ret := 0)
    (show EWAt s.data.dmem (off (env.base 1) 0) (C m n) by
      rw [off_zero]; exact inputEW h hI.frame h.2.2.2.2.1.1 h.2.2.2.2.1.2 (show n < coeffCount from hn))
  have hcoef1 : localEW m s1.data 8 (part m n 0) := by
    have v := stored hm1 (by decide : 8 + 24 ≤ 1112) coeff
    change localEW m s1.data 8 (C m n)
    simpa only [eval_load, coeffLoad.1, coeffLoad.2.1, coeffLoad.2.2, ewArg, UInt64.ofBitVec_toBitVec] using v
  have hxsum : localEW m s1.data 48 (T m n) := by
    have v := stored hm1 (by decide : 48 + 24 ≤ 1112) sum
    change localEW m s1.data 48 (total s.data) at v
    rwa [hI.total] at v
  have hindex := storedWord hm1 (by decide : 40 + 8 ≤ 1112) index
  change localWord m s1.data 40 (reg s.data .rdi) at hindex
  rw [hI.rdi] at hindex
  have b1 := (hm1.regs _ _ rbx).trans hI.rbx
  refine (multiplyAll hp h hmul (pc1.trans (congrArg Host.addrOf (by rw [Nat.add_assoc]; rfl)))
    ⟨hc1, hmin, hcoef1, hP1, hm1.regs _ _ r14, (hm1.regs _ _ r12).trans (by rw [off_zero]; exact wordLoad hI.qp),
      (hm1.regs _ _ rbp).trans hI.rbp, b1, (hm1.regs _ _ r15).trans hI.r15, (hm1.regs _ _ r13).trans hI.r13⟩).bind
    fun s2 ⟨pc2, hc2, hv, hP2, hk2, hbx2, hbp2, h15_2⟩ ↦ ?_
  have keeps {o : Nat} {x : BitVec 64} (hw : localWord m s.data o x)
      (hb : ∀ j, o ≤ j → j < o + 8 → 72 ≤ j ∧ j < 88 ∨ 128 ≤ j ∧ j < 168) : localWord m s2.data o x :=
    keepWord hw fun j hlo hhi ↦ (hk2 _ (by have := hb _ hlo hhi; omega)).trans (hk1 _ (by have := hb _ hlo hhi; omega))
  exact squareFinish hp h hsq (Nat.lt_of_lt_of_le hmin (Nat.min_le_left _ _)) hn pc2 hc2 hv hP2
    (keepEW hxsum fun _ _ _ ↦ hk2 _ (by omega)) (keepWord hindex fun _ _ _ ↦ hk2 _ (by omega))
    (keeps hI.bytes (by omega)) (keeps hI.cp (by omega)) (keeps hI.out (by omega)) (keeps hI.len (by omega))
    (keeps hI.qp (by omega)) (hbx2.trans b1) (hbp2.trans ((hm1.regs _ _ rbp).trans hI.rbp))
    (h15_2.trans ((hm1.regs _ _ r15).trans hI.r15))

/-- Accumulate the 64 products when both input slices are nonempty. -/
theorem normalPath (hp : Placed code k) (h : RingWeightPre m)
    (hmul : Spec (Labels.label mulLabel) EWMulPre EWMulPost)
    (hsq : Spec (Labels.label sqLabel) EWSquarePre EWSquarePost) {s : MachineState}
    (hmin : 0 < mn m) (hpc : s.pc = Host.addrOf (k + b13Offset)) (hI : Outer m 0 s.data) :
    Eventually (step1 Host.exe) (Goal m) s := by
  refine Sym.loop (fun t st ↦ st.pc = Host.addrOf (k + b13Offset) ∧ ∃ n, 64 - n = t ∧ Outer m n st.data)
    (fun t st ⟨pc, n, ht, hI⟩ ↦ ?_) ⟨hpc, 0, rfl, hI⟩
  refine (turn hp h hmul hsq hmin pc hI).bind fun f next ↦ ?_
  rcases next with ⟨pc, hc, ho, ha⟩ | ⟨pc, hI'⟩
  · have wf := wfBare (ret := 0) h hc
    refine exec_at (placed hp b20_in_code) run_b20 wf nofun pc (stkMatch hc) fun fin hm hpc' ↦ ?_
    have he : (after b20 stk).mem = [] := by native_decide
    have hfin := blockLow h hc wf hm (after_eq run_b20 ▸ (show MidOk F 8 slots (after b20 stk) = true by native_decide))
      (by unfold Writes; rw [← after_eq run_b20, he]; simp)
    have hk := keepsBlock h wf hm (p := fun j ↦ j < 1112) (fun _ h ↦ h) (by rw [← after_eq run_b20, he]; simp)
    have hf : total fin.data = T m 64 := by
      have a : reg fin.data .rsi = reg f.data .rsi := hm.regs .rsi (.reg .rsi) (by native_decide)
      have b : reg fin.data .rdx = reg f.data .rdx := hm.regs .rdx (.reg .rdx) (by native_decide)
      have c : reg fin.data .rcx = reg f.data .rcx := hm.regs .rcx (.reg .rcx) (by native_decide)
      simpa only [total, a, b, c] using ha
    exact (exitW hp h (hpc'.trans (hp.label label_12_at)) hfin (keepWord ho fun _ _ _ ↦ hk _ (by omega)) hf).mono
      fun _ hf ↦ .inl hf
  · exact .done _ (.inr ⟨64 - (n+1), by have := hI'.lt; omega, pc, n+1, rfl, hI'⟩)

end
end NativeRustcVmX64.Ring.Weight
