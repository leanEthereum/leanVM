module

public import NativeRustcVmX64.Ring.Weight.Sq
public import NativeRustcVmX64.Ring.Weight.Exit

/-! When `q` is empty, the product contributes just the coefficient at each Frobenius step. -/

namespace NativeRustcVmX64.Ring.Weight

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript
open NativeRustcVmX64.Arrays hiding after after_eq
open NativeRustcVmX64.Ring.LeafFrame NativeRustcVmX64.Vm.RingWeight NativeVm.Model
open NativeRustcVm (EWAt)
open NativeRustcVm.Ring (coeffCount)
open NativeRustcVm.Transcript (off off_add)

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

private abbrev stepIndex : Sym := .bin .add .W64 (.lit 24) (.reg .rbp)
private abbrev more : SBool := (SBool.cmp .eq .W64 stepIndex (.lit 1536)).not
private abbrev sum0 : Sym := .bin .xor .W64 (.load 0 48 8) (.reg .r13)
private abbrev sum1 : Sym := .bin .xor .W64 (.load 0 56 8) (.load 0 32 8)
private abbrev sum2 : Sym := .bin .xor .W64 (.load 0 64 8) (.load 0 40 8)

private theorem initCert : MidOk F 8 slots (after b21 stk) = true ∧ (after b21 stk).mem = [] ∧
    (after b21 stk).reg .rbx = some (ptr 88) ∧ (after b21 stk).reg .rbp = some (.lit 0) ∧
    (after b21 stk).reg .r12 = some (.reg .r12) ∧ (after b21 stk).reg .rsi = some (.lit 0) ∧
    (after b21 stk).reg .rdx = some (.lit 0) ∧ (after b21 stk).reg .rcx = some (.lit 0) := by
  native_decide

private theorem setupCert :
    let S := after b22 (coefWin .rbp)
    MidOk F 8 slots S = true ∧ Writes S (fun o n ↦ o + n ≤ 72) ∧
      Stores S 0 48 (.reg .rsi) (.reg .rdx) (.reg .rcx) ∧
      (∀ j < 8, findWrite 0 (32 + j) S.mem = some (.load 1 8 8, j)) ∧
      (∀ j < 8, findWrite 0 (40 + j) S.mem = some (.load 1 16 8, j)) ∧
      S.reg .rbx = some (.reg .rbx) ∧ S.reg .rbp = some (.reg .rbp) ∧
      S.reg .r13 = some (.load 1 0 8) ∧ S.reg .r14 = some (.load 0 72 8) ∧
      S.reg .r15 = some (ptr 192) := by
  unfold Writes Stores
  native_decide

private theorem recurCert :
    let S := after b25 stk
    MidOk F 8 slots S = true ∧ S.mem = [] ∧ S.reg .rbx = some (.reg .rbx) ∧
      S.reg .rbp = some stepIndex ∧ S.reg .r12 = some (.load 0 80 8) ∧
      S.reg .rsi = some sum0 ∧ S.reg .rdx = some sum1 ∧ S.reg .rcx = some sum2 := by
  native_decide

private structure EmptyInv (m : MachineData) (n : Nat) (d : MachineData) : Prop where
  frame : Ctx m 8 d
  powers : PowAt m d (P m n)
  index : reg d .rbp = BitVec.ofNat 64 (24 * n)
  coeff : reg d .r12 = cPtr m
  scratch : reg d .rbx = off (fb m) 88
  bytes : localWord m d 72 (BitVec.ofNat 64 (24 * nR m))
  coeffPtr : localWord m d 80 (cPtr m)
  outPtr : localWord m d 128 (out m)
  sum : total d = T m n

private theorem ewEta (e : EW) : ewArg e.c0.toBitVec e.c1.toBitVec e.c2.toBitVec = e := by
  cases e
  simp [ewArg]

public section

variable [Host] {m : MachineData} {k : Nat}

/-- The state expected by the common epilogue after the empty-`q` recurrence. -/
abbrev EmptyDone (m : MachineData) (k : Nat) (s : MachineState) :=
  s.pc = Host.addrOf (k + b26Offset) ∧ Ctx m 8 s.data ∧ localWord m s.data 128 (out m) ∧ total s.data = T m 64

private theorem oneTurn (hp : Placed code k) (h : RingWeightPre m)
    (hsq : Spec (Labels.label sqLabel) EWSquarePre EWSquarePost) (hnr : 0 < nR m) (hnq : nQ m = 0)
    {n : Nat} {s : MachineState} (hn : n < 64) (hpc : s.pc = Host.addrOf (k + b22Offset))
    (I : EmptyInv m n s.data) : Eventually (step1 Host.exe) (fun s' ↦
      EmptyDone m k s' ∨ (s'.pc = Host.addrOf (k + b22Offset) ∧ n + 1 < 64 ∧ EmptyInv m (n + 1) s'.data)) s := by
  have hCoeff : ArrOk m (cPtr m) 64 N := h.2.2.2.2.1
  let rs := [(off (cPtr m) (24 * n), 24)]
  have hwf : (E m s.data rs 0).WF := wfWin (ret := 0) h I.frame hCoeff.1 hCoeff.2
    (o := 24 * n) (k := 24) (by omega) (by native_decide)
  have hm : Match (E m s.data rs 0) (coefWin .rbp) s.data := by
    refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨I.frame.frame.rsp_eval, trivial⟩ trivial trivial ⟨?_, trivial⟩
    change reg s.data .r12 + reg s.data .rbp = off (cPtr m) (24 * n) + BitVec.ofInt 64 0
    rw [I.coeff, I.index]
    simp [off]
  have code22 : exec b22 (coefWin .rbp) = some (after b22 (coefWin .rbp), .fall) :=
    run_b22.trans (by rw [after_eq run_b22])
  obtain ⟨hmid, hw, hsum, hc1, hc2, hx, hi, h13, h14, h15⟩ := setupCert
  refine exec_at (placed hp b22_in_code) code22 hwf nofun hpc hm fun s' hm' hs' ↦ ?_
  have fr := blockLow h I.frame hwf hm' hmid (fun w z ↦ ⟨(hw w z).1, by have := (hw w z).2; omega⟩)
  have keep22 : Keeps m s.data s'.data (fun j ↦ 72 ≤ j ∧ j < 1112) :=
    keepsBlock h hwf hm' (fun _ z ↦ z.2) (fun w z ↦ ⟨(hw w z).1, fun _ hj ↦ .inr ((hw w z).2.trans hj.1)⟩)
  have hcoef := inputEW h I.frame hCoeff.1 hCoeff.2 hn
  have hl := ewLoad (m := m) (r := 1) (o := 0) (rs := rs) (ret := 0) (x := C m n) (by
    change EWAt s.data.dmem (off (off (cPtr m) (24 * n)) 0) (C m n)
    simpa only [NativeRustcVm.Transcript.off_zero] using hcoef)
  have coef0 : reg s'.data .r13 = (C m n).c0.toBitVec := by
    exact (hm'.regs .r13 _ h13).trans hl.1
  have coef1 : localWord m s'.data 32 (C m n).c1.toBitVec := by
    have H := storedWord hm' (by native_decide) hc1
    rwa [eval_load, show (E m s.data rs 0).load 1 8 8 = _ from hl.2.1] at H
  have coef2 : localWord m s'.data 40 (C m n).c2.toBitVec := by
    have H := storedWord hm' (by native_decide) hc2
    rwa [eval_load, show (E m s.data rs 0).load 1 16 8 = _ from hl.2.2] at H
  have sum : localEW m s'.data 48 (T m n) := by
    have H := stored hm' (by native_decide) hsum
    exact I.sum ▸ H
  have bytes := keepWord I.bytes (fun j hj he ↦ keep22 j ⟨hj, by omega⟩)
  have ptrC := keepWord I.coeffPtr (fun j hj he ↦ keep22 j ⟨by omega, by omega⟩)
  have outC := keepWord I.outPtr (fun j hj he ↦ keep22 j ⟨by omega, by omega⟩)
  have hN : nR m ≤ 36 := h.2.1
  have sq : SqInv m true n 0 s'.data := by
    refine ⟨fr, hnr, (hm'.regs .rbx _ hx).trans I.scratch, hm'.regs .r15 _ h15, ?_, ⟨?_⟩⟩
    · have R := hm'.regs .r14 _ h14
      rw [eval_load, wordLoad I.bytes] at R
      simpa only [remaining, ↓reduceIte, Nat.sub_zero] using R
    · intro i h'
      simp only [fSq, Nat.not_lt_zero, ↓reduceIte]
      exact keepEW (I.powers.atCell i h') (fun j hj he ↦ keep22 j ⟨by unfold powerOff at hj; omega,
        by unfold powerOff at he; omega⟩)
  have p23 : s'.pc = Host.addrOf (k + sqBOff true) := by
    simpa only [PcOk, Nat.add_assoc, b22_next, sqBOff, ↓reduceIte] using hs'
  refine Eventually.bind (squareAll hp h hsq true p23 sq) fun t ⟨ht, fr', hp', hKeeps, hb, hi', h13'⟩ ↦ ?_
  have hc0 : reg t.data .r13 = (C m n).c0.toBitVec := h13'.trans coef0
  have h32 := keepWord coef1 (fun j hj he ↦ hKeeps j (.inl ⟨by omega, by omega⟩))
  have h40 := keepWord coef2 (fun j hj he ↦ hKeeps j (.inl ⟨by omega, by omega⟩))
  have h48 := keepEW sum (fun j hj he ↦ hKeeps j (.inl ⟨by omega, by omega⟩))
  have h72 := keepWord bytes (fun j hj he ↦ hKeeps j (.inl ⟨by omega, by omega⟩))
  have h80 := keepWord ptrC (fun j hj he ↦ hKeeps j (.inl ⟨by omega, by omega⟩))
  have h128 := keepWord outC (fun j hj he ↦ hKeeps j (.inr ⟨by omega, by omega⟩))
  have code25 : exec b25 stk = some (after b25 stk, .cond more label_16) :=
    run_b25.trans (by rw [after_eq run_b25])
  obtain ⟨hmid', hmem, hbx, hbp, h12, ha, hd, hx⟩ := recurCert
  have hwf' := wfBare (ret := 0) h fr'
  refine exec_at (placed hp b25_in_code) code25 hwf' nofun ht (stkMatch fr') fun fin hm'' hfin ↦ .done _ ?_
  have hdmem : fin.data.dmem = t.data.dmem := hm''.dmem_eq hwf' hmem
  have frfin := blockLow h fr' hwf' hm'' hmid'
    (fun w hW ↦ by rw [hmem] at hW; cases hW)
  have hlo := ewLoad (r := 0) (o := 48) (rs := []) (ret := 0) (x := T m n) h48
  have hNow : total fin.data = T m (n + 1) := by
    change ewArg (fin.data.regs.get64 .rsi) (fin.data.regs.get64 .rdx) (fin.data.regs.get64 .rcx) = _
    rw [hm''.regs .rsi _ ha, hm''.regs .rdx _ hd, hm''.regs .rcx _ hx]
    rw [eval_xor, eval_xor, eval_xor, eval_reg, Env.ofMachine_regs]
    change ewArg
      ((E m t.data [] 0).load 0 48 8 ^^^ reg t.data .r13)
      ((E m t.data [] 0).load 0 56 8 ^^^ (E m t.data [] 0).load 0 32 8)
      ((E m t.data [] 0).load 0 64 8 ^^^ (E m t.data [] 0).load 0 40 8) = _
    rw [hc0, hlo.1, show (E m t.data [] 0).load 0 56 8 = _ from hlo.2.1,
      show (E m t.data [] 0).load 0 64 8 = _ from hlo.2.2, wordLoad h32, wordLoad h40,
      ewArg_xor, ewEta, ewEta, tNext m hn, termEmpty m n hnq]
  have hIndex : stepIndex.eval (E m t.data [] 0) = BitVec.ofNat 64 (24 * (n + 1)) := by
    change 24#64 + reg t.data .rbp = _
    have x : reg s'.data .rbp = BitVec.ofNat 64 (24 * n) := (hm'.regs .rbp _ hi).trans I.index
    rw [hi', x, ← BitVec.ofNat_add]
    congr 1
    omega
  have hout : localWord m fin.data 128 (out m) := by simpa only [localWord, hdmem] using h128
  simp only [PcOk] at hfin
  rw [eval_not, eval_cmp_eq, hIndex, eval_lit, ofNat_beq (by omega) (by native_decide)] at hfin
  obtain ⟨yes, no⟩ := pc_cond hfin
  by_cases he : n + 1 = 64
  · have he' : 24 * (n + 1) = 1536 := by omega
    refine .inl ⟨(no (by simp [he'])).trans (congrArg Host.addrOf (by rw [Nat.add_assoc, b25_next])),
      frfin, hout, ?_⟩
    simpa only [he] using hNow
  · have hne : 24 * (n + 1) ≠ 1536 := by omega
    refine .inr ⟨(yes (by simp [hne])).trans (hp.label label_16_at), by omega, frfin, ⟨?_⟩,
      (hm''.regs .rbp _ hbp).trans hIndex, ?_, (hm''.regs .rbx _ hbx).trans (hb.trans sq.ax),
      by simpa only [localWord, hdmem] using h72, by simpa only [localWord, hdmem] using h80, hout, hNow⟩
    · intro i hi
      rw [pNext m hn hi, hdmem]
      exact hp'.atCell i hi
    · exact (hm''.regs .r12 _ h12).trans (wordLoad h80)

private theorem loopEmpty (hp : Placed code k) (h : RingWeightPre m)
    (hsq : Spec (Labels.label sqLabel) EWSquarePre EWSquarePost) (hnr : 0 < nR m) (hnq : nQ m = 0)
    {s : MachineState} (hpc : s.pc = Host.addrOf (k + b22Offset)) (I : EmptyInv m 0 s.data) :
    Eventually (step1 Host.exe) (EmptyDone m k) s := by
  refine Sym.loop (fun t st ↦ st.pc = Host.addrOf (k + b22Offset) ∧
      ∃ n, n < 64 ∧ t = 64 - n ∧ EmptyInv m n st.data) ?_ ⟨hpc, 0, by native_decide, rfl, I⟩
  intro t st ⟨hpc, n, hn, hT, hi⟩
  refine (oneTurn hp h hsq hnr hnq hn hpc hi).mono fun u hu ↦ ?_
  rcases hu with hu | ⟨hpc', nt, hi'⟩
  · exact .inl hu
  · exact .inr ⟨64 - (n + 1), by omega, hpc', n + 1, nt, rfl, hi'⟩

/-- Run the empty-`q` coefficient path, then return through the common epilogue. -/
theorem emptyQPath (hp : Placed code k) (h : RingWeightPre m)
    (hsq : Spec (Labels.label sqLabel) EWSquarePre EWSquarePost) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b21Offset)) (hc : Ctx m 8 st.data)
    (hnr : 0 < nR m) (hnq : nQ m = 0) (hr12 : reg st.data .r12 = cPtr m)
    (hbytes : localWord m st.data 72 (BitVec.ofNat 64 (24 * nR m)))
    (hcptr : localWord m st.data 80 (cPtr m)) (hout : localWord m st.data 128 (out m))
    (hpow : PowAt m st.data (P m 0)) : Eventually (step1 Host.exe) (Goal m) st := by
  have hr : exec b21 stk = some (after b21 stk, .fall) := run_b21.trans (by rw [after_eq run_b21])
  have hwf := wfBare (ret := 0) h hc
  obtain ⟨hmid, hmem, hbx, hbp, h12, h0, h1, h2⟩ := initCert
  refine exec_at (placed hp b21_in_code) hr hwf nofun hpc (stkMatch hc) fun s' hm' hs' ↦ ?_
  have p22 : s'.pc = Host.addrOf (k + b22Offset) := by
    simpa only [PcOk, Nat.add_assoc, b21_next] using hs'
  have hdmem : s'.data.dmem = st.data.dmem := hm'.dmem_eq hwf hmem
  have hi : EmptyInv m 0 s'.data := by
    refine ⟨blockLow h hc hwf hm' hmid (fun w hW ↦ by rw [hmem] at hW; cases hW), ⟨?_⟩,
      hm'.regs .rbp _ hbp, (hm'.regs .r12 _ h12).trans hr12, hm'.regs .rbx _ hbx,
      by simpa only [localWord, hdmem] using hbytes, by simpa only [localWord, hdmem] using hcptr,
      by simpa only [localWord, hdmem] using hout, ?_⟩
    · intro i hi
      rw [hdmem]
      exact hpow.atCell i hi
    · change ewArg (s'.data.regs.get64 .rsi) (s'.data.regs.get64 .rdx) (s'.data.regs.get64 .rcx) = _
      rw [hm'.regs .rsi _ h0, hm'.regs .rdx _ h1, hm'.regs .rcx _ h2, tZero]
      rfl
  exact (loopEmpty hp h hsq hnr hnq p22 hi).bind fun fin ⟨pc, fr, out', sum⟩ ↦
    exitW hp h pc fr out' sum

end
end NativeRustcVmX64.Ring.Weight
