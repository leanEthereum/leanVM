module

public import NativeRustcVmX64.KeccakGkr.KeccakOpen.Windows.Frame

/-! # The next input weight and the first window's bounds checks -/

namespace NativeRustcVmX64.KeccakGkr.KeccakOpen.Windows

open NativeRustcX64 hiding SameOutside
open NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVmX64.Vm.KeccakOpen
open NativeRustcVm.Transcript (off off_off off_zero off_add SameOutside.mono)
open NativeRustcVm (SameOutside ewAt_iff WordsAt WordAt)
open NativeRustcVm.Data (windowWords)
open NativeVm.Model

@[expose] public section

abbrev wnat (n : Nat) := BitVec.ofNat 64 n
abbrev WinRun [Host] (R : MachineState → Prop) (st : MachineState) := Eventually (step1 Host.exe) R st
abbrev MulSpec [Host] := Spec (Labels.label mulLabel) EWMulPre EWMulPost

structure EntryRegs [Labels] (m0 d : MachineData) (v : Nat) : Prop where
  rax : reg d .rax = wnat v
  rcx : reg d .rcx = inputWeightsA m0
  rbx : reg d .rbx = inputWindowsRegion.addr

structure FirstBounds [Labels] (m0 d : MachineData) (gamma : EW) (rho : Array EW) (v : Nat) : Prop where
  body : Body m0 d
  idx : frameWord m0 d 24 (wnat v)
  rbx : reg d .rbx = inputWindowsRegion.addr
  r15 : reg d .r15 = wnat (64 * v)
  r14 : reg d .r14 = wnat (firstWindow v).fromBit
  rdx : reg d .rdx = wnat (firstWindow v).len
  rsi : reg d .rsi = (gamma * rho.getD v 0).c0.toBitVec
  r8 : reg d .r8 = (gamma * rho.getD v 0).c1.toBitVec

end

public section
private theorem shiftCount_nat : ∀ k < 64, shiftCount .W64 (wnat k) = k := by decide +kernel

theorem wint0 : BitVec.ofInt 64 0 = 0#64 := rfl

theorem atoms_eq [Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    {rs : List Reg64} (h : atoms S rs = true) {r : Reg64} (hr : r ∈ rs) :
    reg m r = env.regs r :=
  hm.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp h r hr))


theorem shl_nat [Labels] (env : Env) {x : Sym} {n : Nat} (hx : x.eval env = wnat n) (k : Nat)
    (hk : k < 64) : (Sym.bin .shl .W64 x (.lit k)).eval env = wnat (2 ^ k * n) := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hx]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, shiftCount_nat k hk, Nat.shiftLeft_eq]
  change ((n % 2 ^ 64) * 2 ^ k) % 2 ^ 64 = (2 ^ k * n) % 2 ^ 64
  rw [Nat.mod_mul_mod, Nat.mul_comm]

private theorem bitvec_sum_test {x y : Nat} (h : x + y ≤ 64) :
    (wnat (x + y)).toNat = x + y := toNat_ofNat_lt (by omega)

variable [Host] {k : Nat} {a : NativeRustcVm.Region} {s : TState} {inst rho : Array EW}
  {first claim : KeccakClaimW} {m0 : MachineData} {x : OpenData}

/-- The window table's four words can be read at a named byte offset. -/
theorem table_word {d : MachineData} {v j : Nat} (hd : InputWindowsAt d) (hv : v < 21)
    (hj : j < (windowWords (firstWindow v) ++ windowWords (secondWindow v)).length) :
    WordAt d.dmem (off (tableA v) (8 * j))
      (windowWords (firstWindow v) ++ windowWords (secondWindow v))[j] :=
  (table_at hd hv).getElem hj

/-- `b23` multiplies the word equality weight by gamma; `b24`–`b25` establish the first run's bounds. -/
theorem first_bounds (hp : Placed code k) (hmul : MulSpec) (h : PreOk a s inst first claim rho m0)
    {st : MachineState} {v : Nat} (hv : v < 21) (hpc : st.pc = Host.addrOf (k + b23Offset))
    (hb : Body m0 st.data) (hr : EntryRegs m0 st.data v)
    (hg0 : frameWord m0 st.data 88 x.gamma.c0.toBitVec)
    (hg1 : frameWord m0 st.data 80 x.gamma.c1.toBitVec) :
    WinRun (fun st' ↦ st'.pc = Host.addrOf (k + b26Offset) ∧ FirstBounds m0 st'.data x.gamma rho v ∧
      SameOutside st.data.dmem st'.data.dmem (StackChanged m0 [0, 32]) ∧ Kept st.data.dmem st'.data.dmem) st := by
  let w := rho.getD v 0
  let q := x.gamma * w
  let E := frameEnv m0 st.data F [(off (inputWeightsA m0) (16 * v), 16)] (fun _ ↦ 0)
    (Host.addrOf (k + b23Offset + b23.length)).toBitVec
  have hwf : E.WF := wf_weight h hb hv
  have hra : (Sym.reg .rax).eval E = wnat v := hr.rax
  have hsh : (shift4 (.reg .rax)).eval E = wnat (16 * v) := shl_nat E hra 4 (by decide)
  have hm : Match E weightIn st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hb.fr.rsp_eval, trivial⟩ trivial trivial ⟨by
      change reg st.data .rcx + (shift4 (.reg .rax)).eval E =
        off (inputWeightsA m0) (16 * v) + BitVec.ofInt 64 0
      rw [hr.rcx, hsh, wint0, BitVec.add_zero], trivial⟩
  have hwat : NativeRustcVm.EWAt st.data.dmem (off (inputWeightsA m0) (16 * v)) w :=
    ewsAt_getD (weights_kept h hb) (by rw [h.inputSize, wordCount]; exact hv)
  obtain ⟨hw0, hw1⟩ := ewAt_iff.mp hwat
  refine exec_at (infix_of b23_in_code (by simp [b23]) hp) exit23 hwf (fun _ _ ↦ rfl) hpc hm fun st1 hm1 hp1 ↦ ?_
  obtain ⟨hmid, hfw, hww, hidx, h15, hd, hs, hx, hc, hbx⟩ := ok23
  have hb1 := hb.frameBlock h.stack hwf hm1 hmid (fun w hw ↦ ⟨(hfw w hw).1, (hfw w hw).2.trans (by decide)⟩)
  have hs1 := frame_stack_writes hwf hm1 hww (by decide)
  have hi1 : frameWord m0 st1.data 24 (wnat v) := by
    have hi := wordAt_write hm1 (r := 0) (o := 32) rfl (by decide) hidx
    rw [hra] at hi
    exact hi
  have harg1 : reg st1.data .rdi = x.gamma.c0.toBitVec := (hm1.regs _ _ hd).trans (load_frame hg0)
  have harg2 : reg st1.data .rsi = x.gamma.c1.toBitVec := (hm1.regs _ _ hs).trans (load_frame hg1)
  have hw0' : WordAt E.mem0 (E.base 1 + BitVec.ofNat 64 0) w.c0 := by
    change WordAt st.data.dmem (off (off (inputWeightsA m0) (16 * v)) 0) w.c0
    rw [off_zero (off (inputWeightsA m0) (16 * v))]
    exact hw0
  have harg3 : reg st1.data .rdx = w.c0.toBitVec := (hm1.regs _ _ hx).trans (load_of_wordAt hw0')
  have harg4 : reg st1.data .rcx = w.c1.toBitVec := (hm1.regs _ _ hc).trans (load_of_wordAt hw1)
  have hprod : EW.mul (ewArg (reg st1.data .rdi) (reg st1.data .rsi))
      (ewArg (reg st1.data .rdx) (reg st1.data .rcx)) = q := by
    rw [harg1, harg2, harg3, harg4]
    simp only [ewArg, UInt64.ofBitVec_toBitVec]
    rfl
  have h15' : reg st1.data .r15 = wnat (64 * v) := (hm1.regs _ _ h15).trans (shl_nat E hra 6 (by decide))
  have hbx' : reg st1.data .rbx = inputWindowsRegion.addr := (atoms_eq hm1 hbx (by simp)).trans hr.rbx
  refine call_then hp1 hmul (hb1.callStack h.stack (by decide)) fun st2 hp2 hsp2 ⟨hlo, hhi, hs2, hsv⟩ ↦ ?_
  change reg st2.data .rax = (EW.mul (ewArg (reg st1.data .rdi) (reg st1.data .rsi))
    (ewArg (reg st1.data .rdx) (reg st1.data .rcx))).c0.toBitVec at hlo
  change reg st2.data .rdx = (EW.mul (ewArg (reg st1.data .rdi) (reg st1.data .rsi))
    (ewArg (reg st1.data .rdx) (reg st1.data .rcx))).c1.toBitVec at hhi
  rw [hprod] at hlo hhi
  have hb2 := call_body h hb1 hsv hsp2 hs2
  have hs2' : SameOutside st1.data.dmem st2.data.dmem (StackChanged m0 [0, 32]) := call_stack_writes h hb1 hs2
  have hi2 := keep_word h (call_writes (o := 0) h hb1 hs2) (by decide) (by decide) (by decide) hi1
  have hpc2 : st2.pc = Host.addrOf (k + b24Offset) := by simpa only [Nat.add_assoc, b23_next] using hp2
  have e15 : reg st2.data .r15 = wnat (64 * v) := (hsv.1 .r15 rfl).trans h15'
  have ebx : reg st2.data .rbx = inputWindowsRegion.addr := (hsv.1 .rbx rfl).trans hbx'
  let T := frameEnv m0 st2.data F [(tableA v, 64)] (fun _ ↦ 0) 0
  have hwt : T.WF := wf_table h hb2 hv
  have hmt : Match T tableIn st2.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hb2.fr.rsp_eval, trivial⟩ trivial trivial ⟨by
      change reg st2.data .r15 + reg st2.data .rbx = tableA v + BitVec.ofInt 64 0
      rw [e15, ebx, wint0, BitVec.add_zero, BitVec.add_comm], trivial⟩
  have hfrom : T.load 1 8 8 = wnat (firstWindow v).fromBit :=
    (load_of_wordAt (table_word (j := 1) (windows_kept h hb2) hv (by simp [windowWords]))).trans rfl
  have hlen : T.load 1 16 8 = wnat (firstWindow v).len :=
    (load_of_wordAt (table_word (j := 2) (windows_kept h hb2) hv (by simp [windowWords]))).trans rfl
  refine exec_at (infix_of b24_in_code (by simp [b24]) hp) exit24 hwt nofun hpc2 hmt fun st3 hm3 hp3 ↦ ?_
  obtain ⟨hm24, hmem24, hax24, h1424, hd24, hs24, h824, ha24⟩ := ok24
  have hsum : sum24.eval T = wnat ((firstWindow v).fromBit + (firstWindow v).len) := by
    simp only [sum24, Sym.eval, BinOp.apply, low_W64, ext_W64, hfrom, hlen, add_ofNat']
    rw [Nat.add_comm]
  have hle := (wnd_fit v hv).1.2.2.1
  have hfalse : (SBool.cmp .ult .W64 sum24 (.load 1 8 8)).eval T = false := by
    simp only [SBool.eval, CmpOp.apply, low_W64, hsum, Sym.eval, hfrom, BitVec.ult,
      bitvec_sum_test hle, toNat_ofNat_lt (show (firstWindow v).fromBit < 2 ^ 64 by omega)]
    exact decide_eq_false (by omega)
  simp only [PcOk, hfalse, Bool.false_eq_true, ite_false] at hp3
  have hpc3 : st3.pc = Host.addrOf (k + b25Offset) := by simpa only [Nat.add_assoc, b24_next] using hp3
  have hf3 : Body m0 st3.data := hb2.frameBlock h.stack hwt hm3 hm24 (by rw [hmem24]; simp)
  have hsame3 : st3.data.dmem = st2.data.dmem := hm3.dmem_eq hwt hmem24
  let U := frameEnv m0 st3.data F [] (fun _ ↦ 0) 0
  have hwu : U.WF := frame_only_wf h.stack hf3.fr.kept
  have hmu : Match U frameS st3.data := match_ofMachine ⟨rfl, trivial⟩ ⟨hf3.fr.rsp_eval, trivial⟩ trivial trivial trivial
  have hax3 : reg st3.data .rax = wnat ((firstWindow v).fromBit + (firstWindow v).len) := (hm3.regs _ _ hax24).trans hsum
  refine exec_at (infix_of b25_in_code (by simp [b25]) hp) exit25 hwu nofun hpc3 hmu fun st4 hm4 hp4 ↦ ?_
  obtain ⟨hm25, hmem25, ha25⟩ := ok25
  have hfalse : ((SBool.cmp .ult .W64 (.reg .rax) (.lit 64)).not.and
      (SBool.cmp .eq .W64 (.reg .rax) (.lit 64)).not).eval U = false := by
    have e : U.regs .rax = wnat ((firstWindow v).fromBit + (firstWindow v).len) := hax3
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, e, BitVec.ult,
      bitvec_sum_test hle, beq_ofNat (show (firstWindow v).fromBit + (firstWindow v).len < 2 ^ 64 by omega)
        (by decide : 64 < 2 ^ 64)]
    rcases Nat.lt_or_eq_of_le hle with hh | hh
    · simp [hh]
    · simp [hh]
  simp only [PcOk, hfalse, Bool.false_eq_true, ite_false] at hp4
  have hpc4 : st4.pc = Host.addrOf (k + b26Offset) := by simpa only [Nat.add_assoc, b25_next] using hp4
  have hf4 : Body m0 st4.data := hf3.frameBlock h.stack hwu hm4 hm25 (by rw [hmem25]; simp)
  have hsame4 : st4.data.dmem = st3.data.dmem := hm4.dmem_eq hwu hmem25
  have ks (r : Reg64) (hr : r ∈ [.r14, .rdx, .rbx, .r15, .rsi, .r8]) :
      reg st4.data r = reg st3.data r := atoms_eq hm4 ha25 hr
  have hi4 : frameWord m0 st4.data 24 (wnat v) := by
    change WordAt st4.data.dmem _ _
    rw [hsame4, hsame3]
    exact hi2
  have hso : SameOutside st.data.dmem st4.data.dmem (StackChanged m0 [0, 32]) := by
    rw [hsame4, hsame3]
    exact hs1.trans' hs2'
  exact .done _ ⟨hpc4, ⟨hf4, hi4,
    (ks _ (by simp)).trans ((atoms_eq hm3 ha24 (by simp)).trans ebx),
    (ks _ (by simp)).trans ((atoms_eq hm3 ha24 (by simp)).trans e15),
    (ks _ (by simp)).trans ((hm3.regs _ _ h1424).trans hfrom),
    (ks _ (by simp)).trans ((hm3.regs _ _ hd24).trans hlen),
    (ks _ (by simp)).trans ((hm3.regs _ _ hs24).trans hlo),
    (ks _ (by simp)).trans ((hm3.regs _ _ h824).trans hhi)⟩,
    hso,
    kept_trans (hm1.kept hwf) (kept_trans hsv.2 (kept_trans (hm3.kept hwt) (hm4.kept hwu)))⟩

end

end NativeRustcVmX64.KeccakGkr.KeccakOpen.Windows
