module

public import NativeRustcVmX64.Ring.Weight.Exit

/-!
# `ring_weight` with `r` empty (x86-64)

`b4` clears the three accumulator limbs. `b5` adds two cubic coefficients a turn with no
memory writes. `b6` jumps to the epilogue with the sum of all 64 coefficients.
-/

namespace NativeRustcVmX64.Ring.Weight

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVmX64.Arrays
open NativeRustcVmX64.Ring.LeafFrame NativeRustcVmX64.Vm.RingWeight NativeVm.Model NativeRustcVm.Ring
open NativeRustcVm (EWAt)
open NativeRustcVm.Transcript (off off_add off_zero)

public section

variable {m : MachineData}

private theorem sumStep (hz : nR m = 0) {i : Nat} (hi : i < 64) :
    T m (i + 1) = T m i + C m i := by
  have hp : (A m i).2 = #[] := Array.eq_empty_of_size_eq_zero ((pSize m i).trans hz)
  have hstep : A m (i + 1) = wStep (qL m) (A m i) ((cL m)[i]'(by rwa [cSize])) :=
    accW_succ (by rwa [cSize])
  unfold T
  rw [hstep, wStep_nil hp, cEq m hi]

private theorem sumPair (hz : nR m = 0) {i : Nat} (hi : i < 32) :
    T m (2 * (i + 1)) = T m (2 * i) + C m (2 * i) + C m (2 * i + 1) := by
  rw [show 2 * (i + 1) = 2 * i + 1 + 1 by omega, sumStep hz (by omega), sumStep hz (by omega)]

private theorem byteNext (i : Nat) :
    48#64 + BitVec.ofNat 64 (48 * i) = BitVec.ofNat 64 (48 * (i + 1)) := by
  rw [BitVec.add_comm, show 48#64 = BitVec.ofNat 64 48 from rfl, ← BitVec.ofNat_add]
  rfl

private theorem lastPair {i : Nat} (hi : i < 32) :
    (BitVec.ofNat 64 (48 * (i + 1)) == 1536#64) = decide (i + 1 = 32) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj]
  rw [show 1536#64 = BitVec.ofNat 64 1536 from rfl]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 48 * (i + 1) < 2 ^ 64),
    Nat.mod_eq_of_lt (by decide : 1536 < 2 ^ 64)]
  omega

private theorem noWrites {S : SState} (hm : S.mem = []) :
    Writes S (fun o n ↦ o + n ≤ 1056) := by
  intro w hw
  rw [hm] at hw
  exact (List.not_mem_nil hw).elim

private theorem keepOutput [Kraken.Labels] {d d' : MachineData} (hd : d'.dmem = d.dmem)
    (ho : localWord m d 128 (out m)) : localWord m d' 128 (out m) :=
  keepWord ho (fun i _ _ ↦ congrArg (·.get? (off (fb m) i)) hd)

private theorem pairLane [Kraken.Labels] {env : Env} {S : SState} {d : MachineData} {r : Reg64}
    {o p : Nat} {a b : BitVec 64} (hm : Match env S d)
    (hr : S.reg r = some (.bin .xor .W64 (.bin .xor .W64 (.reg r) (.load 1 o 8)) (.load 1 p 8)))
    (h₀ : env.load 1 o 8 = a) (h₁ : env.load 1 p 8 = b) :
    reg d r = (env.regs r ^^^ a) ^^^ b := by
  change d.regs.get64 r = _
  rw [hm.regs r _ hr, eval_xor, eval_xor, eval_reg, eval_load, eval_load, h₀, h₁]

variable [Host] {k : Nat}

private theorem sumLoop (hp : Placed code k) (h : RingWeightPre m) (hz : nR m = 0)
    (i : Nat) (hi : i < 32) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b5Offset)) (hc : Ctx m 8 st.data)
    (ho : localWord m st.data 128 (out m)) (hcoef : reg st.data .r12 = cPtr m)
    (hidx : reg st.data .rax = BitVec.ofNat 64 (48 * i))
    (ha : total st.data = T m (2 * i)) : Eventually (step1 Host.exe) (Goal m) st := by
  let rs := [(off (cPtr m) (48 * i), 48)]
  let env := E m st.data rs 0
  have hrd := h.2.2.2.2.1.1
  have hap := h.2.2.2.2.1.2
  have hwf : env.WF := wfWin h hc hrd hap (by change 48 * i + 48 ≤ 24 * 64; omega) (by decide)
  have hm : Match env sumWin st.data := by
    refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hc.frame.rsp_eval, trivial⟩ trivial trivial ⟨?_, trivial⟩
    change (ptrPlus .r12 .rax).eval env = off (cPtr m) (48 * i) + BitVec.ofInt 64 0
    rw [eval_add, eval_reg, eval_reg]
    change reg st.data .r12 + reg st.data .rax = _
    rw [hcoef, hidx, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have he0 : EWAt st.data.dmem (off (env.base 1) 0) (C m (2 * i)) := by
    change EWAt st.data.dmem (off (off (cPtr m) (48 * i)) 0) _
    rw [off_zero, show 48 * i = 24 * (2 * i) by omega]
    exact inputEW h hc hrd hap (by change 2 * i < 64; omega)
  have he1 : EWAt st.data.dmem (off (env.base 1) 24) (C m (2 * i + 1)) := by
    change EWAt st.data.dmem (off (cPtr m) (48 * i) + BitVec.ofNat 64 24) _
    rw [off_add, show 48 * i + 24 = 24 * (2 * i + 1) by omega]
    exact inputEW h hc hrd hap (by change 2 * i + 1 < 64; omega)
  obtain ⟨h0, h1, h2⟩ := ewLoad (r := 1) (o := 0) he0
  obtain ⟨h3, h4, h5⟩ := ewLoad (r := 1) (o := 24) he1
  refine exec_at (placed hp b5_in_code) run_b5 hwf nofun hpc hm fun st' hm' hpc' ↦ ?_
  have hc' : Ctx m 8 st'.data := blockLow h hc hwf hm' (by decide +kernel) (noWrites rfl)
  have hd : st'.data.dmem = st.data.dmem := hm'.dmem_eq hwf rfl
  have ho' := keepOutput hd ho
  have hcoef' : reg st'.data .r12 = cPtr m := (hm'.regs .r12 (.reg .r12) rfl).trans hcoef
  have hx : (Sym.bin .add .W64 (.lit 48) (.reg .rax)).eval env = BitVec.ofNat 64 (48 * (i + 1)) := by
    rw [eval_add, eval_lit, eval_reg]
    change 48#64 + reg st.data .rax = _
    rw [hidx, byteNext]
  have hidx' : reg st'.data .rax = BitVec.ofNat 64 (48 * (i + 1)) := (hm'.regs .rax _ rfl).trans hx
  have hv0 := pairLane hm' (r := .rsi) (o := 0) (p := 24) rfl h0 h3
  have hv1 := pairLane hm' (r := .rdx) (o := 8) (p := 32) rfl h1 h4
  have hv2 := pairLane hm' (r := .rcx) (o := 16) (p := 40) rfl h2 h5
  have ha' : total st'.data = T m (2 * (i + 1)) := by
    rw [sumPair hz hi, ← ha]
    unfold total
    rw [hv0, hv1, hv2]
    rfl
  have hmore : (SBool.not (.cmp .eq .W64 (.bin .add .W64 (.lit 48) (.reg .rax)) (.lit 1536))).eval env =
      decide (i + 1 ≠ 32) := by
    rw [eval_not, eval_cmp_eq, hx, eval_lit, lastPair hi]
    by_cases hd : i + 1 = 32 <;> simp [hd]
  change st'.pc = (if (SBool.not (.cmp .eq .W64 (.bin .add .W64 (.lit 48) (.reg .rax)) (.lit 1536))).eval env
    then Kraken.Labels.label! label_14 else Host.addrOf (k + b5Offset + b5.length)) at hpc'
  simp only [hmore, decide_eq_true_eq] at hpc'
  by_cases hd : i + 1 = 32
  · rw [ite_eq_right (not_not_intro hd), show k + b5Offset + b5.length = k + b6Offset by
      rw [Nat.add_assoc, b5_next]] at hpc'
    have hwf' := wfBare (ret := 0) h hc'
    refine exec_at (placed hp b6_in_code) run_b6 hwf' nofun hpc' (stkMatch hc') fun fin hm'' hfin ↦ ?_
    have hcf : Ctx m 8 fin.data := blockLow h hc' hwf' hm'' (by decide +kernel) (noWrites rfl)
    have hdf : fin.data.dmem = st'.data.dmem := hm''.dmem_eq hwf' rfl
    have haf : total fin.data = T m 64 := by
      change ewArg (fin.data.regs.get64 .rsi) (fin.data.regs.get64 .rdx) (fin.data.regs.get64 .rcx) = _
      rw [hm''.regs .rsi (.reg .rsi) rfl, hm''.regs .rdx (.reg .rdx) rfl, hm''.regs .rcx (.reg .rcx) rfl]
      change total st'.data = _
      rw [← show 2 * (i + 1) = 64 by omega]
      exact ha'
    simp only [PcOk] at hfin
    rw [hp.label (j := b26Offset) label_12_at] at hfin
    exact exitW hp h hfin hcf (keepOutput hdf ho') haf
  · rw [ite_eq_left hd, hp.label (j := b5Offset) label_14_at] at hpc'
    exact sumLoop hp h hz (i + 1) (by omega) hpc' hc' ho' hcoef' hidx' ha'
termination_by 32 - i

/-- In the empty-left branch, the machine adds all coefficients and returns their cubic sum. -/
theorem sumPath (hp : Placed code k) (h : RingWeightPre m) (hzero : nR m = 0)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b4Offset)) (hc : Ctx m 8 st.data)
    (ho : localWord m st.data 128 (out m)) (hcoef : reg st.data .r12 = cPtr m) :
    Eventually (step1 Host.exe) (Goal m) st := by
  have hwf := wfBare (ret := 0) h hc
  refine exec_at (placed hp b4_in_code) run_b4 hwf nofun hpc (stkMatch hc) fun st' hm hpc' ↦ ?_
  have hc' : Ctx m 8 st'.data := blockLow h hc hwf hm (by decide +kernel) (noWrites rfl)
  have hd : st'.data.dmem = st.data.dmem := hm.dmem_eq hwf rfl
  have hcoef' : reg st'.data .r12 = cPtr m := (hm.regs .r12 (.reg .r12) rfl).trans hcoef
  have ha : total st'.data = T m (2 * 0) := by
    change ewArg (st'.data.regs.get64 .rsi) (st'.data.regs.get64 .rdx) (st'.data.regs.get64 .rcx) = _
    rw [hm.regs .rsi (.lit 0) rfl, hm.regs .rdx (.lit 0) rfl, hm.regs .rcx (.lit 0) rfl]
    rfl
  simp only [PcOk] at hpc'
  rw [show k + b4Offset + b4.length = k + b5Offset by rw [Nat.add_assoc, b4_next]] at hpc'
  exact sumLoop hp h hzero 0 (by decide) hpc' hc' (keepOutput hd ho) hcoef' (hm.regs .rax (.lit 0) rfl) ha

end

end NativeRustcVmX64.Ring.Weight
