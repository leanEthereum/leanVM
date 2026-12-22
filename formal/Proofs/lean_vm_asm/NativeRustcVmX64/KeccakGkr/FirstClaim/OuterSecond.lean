module

public import NativeRustcVmX64.KeccakGkr.FirstClaim.OuterFirst

/-! Read the optional second output window and prepare its cubic loop. -/

namespace NativeRustcVmX64.KeccakGkr.FirstClaim

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVmX64.Vm.FirstClaim
open NativeRustcVm.Transcript (off off_off)
open NativeVm.Model NativeVm.Math.Keccak

@[expose] public section

abbrev prefix1 (words : Array EW) (j : Nat) : Array EW :=
  addWin (weightPrefix words j) (words.getD j 0) (win1 j)

structure AfterFirst [Labels] (m0 : MachineData) (words : Array EW) (j : Nat) (d : MachineData) : Prop where
  body : Body m0 d
  spills : WordSpills m0 j d.dmem
  w : ElemsAt d.dmem (wA m0) ((prefix1 words j).getD · 0) 1600
  scale0 : reg d .r8 = (words.getD j 0).c0.toBitVec
  scale1 : reg d .rbp = (words.getD j 0).c1.toBitVec
  scale2 : reg d .r13 = (words.getD j 0).c2.toBitVec
  spill0 : NativeRustcVm.WordAt d.dmem (off (fbA m0) 88) (words.getD j 0).c0
  spill1 : NativeRustcVm.WordAt d.dmem (off (fbA m0) 80) (words.getD j 0).c1

structure SecondStart [Labels] (m0 : MachineData) (words : Array EW) (j : Nat) (d : MachineData) : Prop where
  spills : WordSpills m0 j d.dmem
  two : twoWin j = true
  inner : InnerInv .second m0 (prefix1 words j) (winBase (win2 j)) (win2 j).toBit (win2 j).len 0 (words.getD j 0) d

structure Restart (m0 : MachineData) (words : Array EW) (j : Nat) (d : MachineData) : Prop where
  body : Body m0 d
  args : ArgLocals m0 d.dmem
  next : FrameWord m0 d.dmem 120 (BitVec.ofNat 64 (j + 1))
  w : ElemsAt d.dmem (wA m0) ((weightPrefix words (j + 1)).getD · 0) 1600

end

public section

variable [Host] {inst segment words : Array EW} {m0 : MachineData} {k : Nat}

private theorem transport {d d' : MachineData} {j : Nat} (hi : AfterFirst m0 words j d)
    (hb : Body m0 d') (hm : d'.dmem = d.dmem) (h0 : reg d' .r8 = reg d .r8)
    (h1 : reg d' .rbp = reg d .rbp) (h2 : reg d' .r13 = reg d .r13) : AfterFirst m0 words j d' :=
  ⟨hb, hm ▸ hi.spills, hm ▸ hi.w, h0.trans hi.scale0, h1.trans hi.scale1, h2.trans hi.scale2,
    hm ▸ hi.spill0, hm ▸ hi.spill1⟩

private structure Desc [Labels] (m0 : MachineData) (words : Array EW) (j : Nat) (d : MachineData) : Prop where
  old : AfterFirst m0 words j d
  table : reg d .r9 = tableA j
  dst : reg d .rsi = wA m0
  base : reg d .rdx = BitVec.ofNat 64 (winBase (win2 j))
  len : reg d .rax = BitVec.ofNat 64 (win2 j).len

private theorem second_desc (hp : Placed code k) (h : PreOk inst segment words m0)
    {j : Nat} (hj : j < 36) {s : MachineState} (hc : s.pc = Host.addrOf (k + b13Offset))
    (hi : AfterFirst m0 words j s.data) :
    Eventually (step1 Host.exe) (fun u ↦ u.pc = Host.addrOf (k + b15Offset) ∧ Desc m0 words j u.data) s := by
  let env := windowEnv m0 s.data [(tableA j, 64)]
  have htable : env.load 0 112 8 = tableA j := load_local hi.spills.table
  have ha : (Sym.load 0 112 8).eval env = tableA j + BitVec.ofInt 64 0 := by
    change env.load 0 112 8 = _
    rw [htable, int_zero64, BitVec.add_zero]
  have hm : Match env rowAfterS s.data :=
    match_ofMachine_ro (vars := fun _ ↦ 0) (ret := 0) ⟨rfl, rfl, rfl, trivial⟩
      ⟨hi.body.frame.rsp_eval (vars := fun _ ↦ 0) (ret := 0), trivial⟩ trivial trivial
      ⟨arg_alias (d := s.data) (vars := fun _ ↦ 0) (ret := 0) 0,
       arg_alias (d := s.data) (vars := fun _ ↦ 0) (ret := 0) 1, ha, trivial⟩
  have hwf := wf_table h hi.body hj
  have w := (windows_fit j hj).2.2.2
  have l := window_loads (m0 := m0) (rest := []) (windows_kept h hi.body hj)
  have eb : baseSecondS.eval env = BitVec.ofNat 64 (winBase (win2 j)) := by
    change BinOp.apply .shl .W64 (env.load 2 32 8) 6#64 = _
    have hs : (win2 j).slot < 2 ^ 64 := by have := w.1; dsimp only [winBase] at this; omega
    rw [l.slot2, shift6_eval, shl6, toNat_ofNat_lt hs]
    simp only [winBase, w.2.2.1, Nat.add_zero]
  have en : endSecondS.eval env = BitVec.ofNat 64 (winBase (win2 j) + (win2 j).len) := by
    change baseSecondS.eval env + env.load 2 48 8 = _
    rw [eb, l.len2, add_ofNat']
  refine exec_at_readonly (infix_of b13_in_code (by simp [b13]) hp) exit_b13 hwf nofun hc hm fun u hu hpu ↦ ?_
  obtain ⟨hmid, hmem, hb, hl, he, ht, hd, hat⟩ := ok_b13
  have eo : (SBool.cmp .ult .W64 endSecondS baseSecondS).eval env = false :=
    (ult_nat en eb (by have := w.1; omega) (by have := w.1; omega)).trans (decide_eq_false (by omega))
  have hpc14 : u.pc = Host.addrOf (k + b14Offset) := by
    change PcOk env (.cond (.cmp .ult .W64 endSecondS baseSecondS) label_8) _ u at hpu
    simpa only [PcOk, eo, Bool.false_eq_true, ite_false, Nat.add_assoc, b13_next] using hpu
  have hB := frame_readonly hi.body hu hwf hmid hmem
  have hi' := transport hi hB (hu.dmem_eq_ro hwf hmem) (atoms_eq hu hat (by simp))
    (atoms_eq hu hat (by simp)) (atoms_eq hu hat (by simp))
  have he' : reg u.data .rcx = BitVec.ofNat 64 (winBase (win2 j) + (win2 j).len) := (hu.regs _ _ he).trans en
  have h14 := wf_body h hB.frame.kept (d := u.data) (vars := fun _ ↦ 0) (ret := 0)
  refine exec_at (infix_of b14_in_code (by simp [b14]) hp) exit_b14 h14 nofun hpc14 (match_callS hB.frame)
    fun v hv hpv ↦ ?_
  obtain ⟨hmid', hmem', hat'⟩ := ok_b14
  let e := frameEnv m0 u.data 1328 [(argA m0,16)] (fun _ ↦ 0) 0
  have hlt : (SBool.cmp .ult .W64 (.reg .rcx) (.lit 1600)).eval e = decide (winBase (win2 j) + (win2 j).len < 1600) :=
    ult_nat (env := e) he' rfl (by have := w.1; omega) (by native_decide)
  have heq : (SBool.cmp .eq .W64 (.reg .rcx) (.lit 1600)).eval e = decide (winBase (win2 j) + (win2 j).len = 1600) :=
    eq_nat (env := e) he' rfl (by have := w.1; omega) (by native_decide)
  have htest : ((SBool.cmp .ult .W64 (.reg .rcx) (.lit 1600)).not.and
      (SBool.cmp .eq .W64 (.reg .rcx) (.lit 1600)).not).eval e = false := by
    change (!(SBool.cmp .ult .W64 (.reg .rcx) (.lit 1600)).eval e &&
      !(SBool.cmp .eq .W64 (.reg .rcx) (.lit 1600)).eval e) = false
    rw [hlt, heq]
    have hh := w.1
    by_cases hlt : winBase (win2 j) + (win2 j).len < 1600
    · simp [hlt]
    · simp [show winBase (win2 j) + (win2 j).len = 1600 by omega]
  have hpc15 : v.pc = Host.addrOf (k + b15Offset) := by
    change PcOk e (.cond ((SBool.cmp .ult .W64 (.reg .rcx) (.lit 1600)).not.and
      (SBool.cmp .eq .W64 (.reg .rcx) (.lit 1600)).not) label_8) _ v at hpv
    simpa only [PcOk, htest, Bool.false_eq_true, ite_false, Nat.add_assoc, b14_next] using hpv
  have mem := hv.dmem_eq h14 hmem'
  have hb' := hB.of_mem (Frame.of_block hB.frame h14 hv hmid' slots_le') mem
  have a r (hr : r ∈ [Reg64.rdx, .rax, .r9, .rsi, .r8, .rbp, .r13]) : reg v.data r = reg u.data r := atoms_eq hv hat' hr
  exact .done _ ⟨hpc15, transport hi' hb' mem (a .r8 (by simp)) (a .rbp (by simp)) (a .r13 (by simp)),
    (a .r9 (by simp)).trans ((hu.regs _ _ ht).trans htable),
    (a .rsi (by simp)).trans ((hu.regs _ _ hd).trans
      (load_arg h hi.body.same (vars := fun _ ↦ 0) (ret := 0) (i := 1) (by native_decide) [(tableA j,64)])),
    (a .rdx (by simp)).trans ((hu.regs _ _ hb).trans eb), (a .rax (by simp)).trans ((hu.regs _ _ hl).trans l.len2)⟩

private theorem enter_second (hp : Placed code k) (h : PreOk inst segment words m0)
    {j : Nat} (hj : j < 36) (hj' : twoWin j = true) {s : MachineState} (hc : s.pc = Host.addrOf (k + b13Offset))
    (hi : AfterFirst m0 words j s.data) :
    Eventually (step1 Host.exe) (fun u ↦ u.pc = Host.addrOf (k + b16Offset) ∧ SecondStart m0 words j u.data) s := by
  refine (second_desc hp h hj hc hi).bind fun u ⟨hpu, hi⟩ ↦ ?_
  let e := windowEnv m0 u.data [(tableA j,64)]
  have hm : Match e rowSecondS u.data :=
    match_ofMachine_ro (vars := fun _ ↦ 0) (ret := 0) ⟨rfl, rfl, rfl, trivial⟩
      ⟨hi.old.body.frame.rsp_eval (vars := fun _ ↦ 0) (ret := 0), trivial⟩ trivial trivial
      ⟨by change reg u.data .r9 = tableA j + BitVec.ofInt 64 0; rw [hi.table, int_zero64, BitVec.add_zero], trivial⟩
  have hwf := wf_table h hi.old.body hj
  refine exec_at_readonly (infix_of b15_in_code (by simp [b15]) hp) exit_b15 hwf nofun hpu hm fun v hv hpv ↦ ?_
  obtain ⟨hmid, hwi, hcursor, hbit, hstop, htop, hat⟩ := ok_b15
  have hsh := window_writes hwf hv hwi (by native_decide)
  have hf := keep_slots hi.old.body.frame hwf hv hmid hsh (by intro i hi; omega)
    (frame_noWrap h.st (by rw [stack_eq]; native_decide))
  have hb := block_body h hi.old.body hf (by native_decide) hsh
  have keepW {o w} (ho : o+8 ≤ 1336) (hmiss : o+8 ≤ 24 ∨ 40 ≤ o)
      (hw : NativeRustcVm.WordAt u.data.dmem (off (fbA m0) o) w) : NativeRustcVm.WordAt v.data.dmem (off (fbA m0) o) w := by
    exact keep_touch h hsh (by rwa [NativeRustcVm.length_wordBytes]) (by simpa only [NativeRustcVm.length_wordBytes] using hmiss) hw
  have hargs : ArgLocals m0 v.data.dmem := ⟨keepW (by native_decide) (by native_decide) hi.old.spills.args.out,
    keepW (by native_decide) (by native_decide) hi.old.spills.args.seg, keepW (by native_decide) (by native_decide) hi.old.spills.args.ip,
    keepW (by native_decide) (by native_decide) hi.old.spills.args.ov, keepW (by native_decide) (by native_decide) hi.old.spills.args.il,
    keepW (by native_decide) (by native_decide) hi.old.spills.args.wp⟩
  have hspills : WordSpills m0 j v.data.dmem := ⟨hargs, keepW (by native_decide) (by native_decide) hi.old.spills.next,
    keepW (by native_decide) (by native_decide) hi.old.spills.index, keepW (by native_decide) (by native_decide) hi.old.spills.table⟩
  have hweights := w_keep h hsh (stk_w h (fun _ hq ↦ touch_stk h (by omega) hq)) hi.old.w
  have hweights' : ElemsAt v.data.dmem (wA m0)
      ((windowPrefix (prefix1 words j) (winBase (win2 j)) (win2 j).toBit 0 (words.getD j 0)).getD · 0) 1600 := by
    intro i hi
    change NativeRustcVm.EWAt _ _ ((windowPrefix _ _ _ _ _).getD i 0)
    rw [windowPrefix_getD _ _ _ _ _ (by rw [prefix1, addWin, windowPrefix_size, weightPrefix_size]; exact hi),
      ite_eq_right (by omega)]
    exact hweights i hi
  have hc' : cursorSecondS.eval e = off (wA m0) (24 * winBase (win2 j)) := by
    change reg u.data .rsi + (laneBytes (.reg .rdx)).eval e = _
    rw [hi.dst, laneBytes_eval (e := e) (x := .reg .rdx) hi.base]
  have he' : stopSecondS.eval e = off (wA m0) (24 * (winBase (win2 j) + (win2 j).len)) := by
    change cursorSecondS.eval e + (laneBytes (.reg .rax)).eval e = _
    rw [hc', laneBytes_eval (e := e) (x := .reg .rax) hi.len]
    change off (off (wA m0) (24 * winBase (win2 j))) (24 * (win2 j).len) = _
    rw [off_off, show 24 * winBase (win2 j) + 24 * (win2 j).len = 24 * (winBase (win2 j) + (win2 j).len) by omega]
  have hs : FrameWord m0 v.data.dmem 32 (off (wA m0) (24 * (winBase (win2 j) + (win2 j).len))) := by
    rw [← he']
    exact wordAt_write hv (r := 0) rfl (by native_decide) hstop
  have ht : NativeRustcVm.WordAt v.data.dmem (off (fbA m0) 24) (words.getD j 0).c2 := by
    have ht := wordAt_write hv (r := 0) rfl (by native_decide) htop
    change FrameWord m0 v.data.dmem 24 (reg u.data .r13) at ht
    rwa [hi.old.scale2, FrameWord, UInt64.ofBitVec_toBitVec] at ht
  have l := window_loads (m0 := m0) (rest := []) (windows_kept h hi.old.body hj)
  exact .done _ ⟨hpv.trans (by rw [Nat.add_assoc, b15_next]), hspills, hj', hb,
    hweights', (hv.regs _ _ hcursor).trans hc', hs, (hv.regs _ _ hbit).trans l.to2,
    (atoms_eq hv hat (by simp)).trans hi.old.scale0, (atoms_eq hv hat (by simp)).trans hi.old.scale1,
    load_of_wordAt ht, keepW (by native_decide) (by native_decide) hi.old.spill0, keepW (by native_decide) (by native_decide) hi.old.spill1⟩

/-- The window table has a second window exactly for the two-window output words (`twoWin`). -/
theorem setup_second (hp : Placed code k) (h : PreOk inst segment words m0)
    {j : Nat} (hj : j < 36) {s : MachineState} (hc : s.pc = Host.addrOf (k + b12Offset))
    (hi : AfterFirst m0 words j s.data) :
    Eventually (step1 Host.exe) (fun u ↦
      (u.pc = Host.addrOf (k + b4Offset) ∧ Restart m0 words j u.data) ∨
      (u.pc = Host.addrOf (k + b16Offset) ∧ SecondStart m0 words j u.data)) s := by
  let e := frameEnv m0 s.data 1328 [(argA m0,16)] (fun _ ↦ 0) 0
  have hwf : e.WF := wf_body h hi.body.frame.kept
  refine exec_at (infix_of b12_in_code (by simp [b12]) hp) exit_b12 hwf nofun hc
    (match_callS hi.body.frame) fun u hu hpu ↦ ?_
  obtain ⟨hmid, hmem, hat⟩ := ok_b12
  have he := hu.dmem_eq hwf hmem
  have hb := hi.body.of_mem (Frame.of_block hi.body.frame hwf hu hmid slots_le') he
  have hi' := transport hi hb he (atoms_eq hu hat (by simp)) (atoms_eq hu hat (by simp)) (atoms_eq hu hat (by simp))
  have ht : oneWindowS.eval e = !twoWin j := by
    change CmpOp.apply .ult .W64 (18446744073709551581#64 + e.load 0 128 8) 18446744073709551610#64 = _
    rw [load_wordslot hi.spills.index]
    exact one_window j hj
  cases hh : twoWin j
  · have hpc : u.pc = Labels.label label_15 := by
      simpa only [PcOk, ht, hh, Bool.not_false, ite_true] using hpu
    refine .done _ (.inl ⟨hpc.trans (label_of_infix hp b4_in_code rfl), hb, hi'.spills.args, hi'.spills.next, ?_⟩)
    rw [weightPrefix_succ words hj, hh]
    exact hi'.w
  · have hpc : u.pc = Host.addrOf (k + b13Offset) := by
      simpa only [PcOk, ht, hh, Bool.not_true, Bool.false_eq_true, ite_false, Nat.add_assoc, b12_next] using hpu
    exact (enter_second hp h hj hh hpc hi').mono fun _ hu ↦ Or.inr hu

end

end NativeRustcVmX64.KeccakGkr.FirstClaim
