module

public import NativeRustcVmX64.KeccakGkr.FirstClaim.OuterFirst

/-! Read the padded second descriptor and either prepare its window or skip it. -/

namespace NativeRustcVmX64.KeccakGkr.FirstClaim

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript
open NativeRustcVmX64.Vm.FirstClaim
open NativeRustcVm.Transcript (off off_off)
open NativeVm.Model NativeVm.Math.Keccak

@[expose] public section

abbrev prefix1 (words : Array EW) (j : Nat) : Array EW :=
  addWin (weightPrefix words j) (words.getD j 0) (win1 j)

structure AfterFirst [Labels] (m0 : MachineData) (words : Array EW) (j : Nat) (d : MachineData) : Prop where
  body : Body m0 d
  spills : WordSpills m0 j d.dmem
  w : ElemsAt d.dmem (wA m0) ((prefix1 words j).getD · 0) 1600
  scaleLo : reg d .r15 = (words.getD j 0).c0.toBitVec
  scaleHi : reg d .rbp = (words.getD j 0).c1.toBitVec
  argHi : reg d .rsi = (words.getD j 0).c1.toBitVec

structure SecondStart [Labels] (m0 : MachineData) (words : Array EW) (j : Nat) (d : MachineData) : Prop where
  inv : AfterFirst m0 words j d
  cursor : reg d .rbx = off (wA m0) (16 * winBase (win2 j))
  stop : reg d .r12 = off (wA m0) (16 * (winBase (win2 j) + (win2 j).len))
  bit : reg d .rcx = BitVec.ofNat 64 (win2 j).toBit
  two : 29 ≤ j

structure Restart (m0 : MachineData) (words : Array EW) (j : Nat) (d : MachineData) : Prop where
  body : Body m0 d
  args : ArgLocals m0 d.dmem
  next : FrameWord m0 d.dmem 72 (BitVec.ofNat 64 j)
  w : ElemsAt d.dmem (wA m0) ((weightPrefix words j).getD · 0) 1600

end

public section

variable [Host] {inst segment words : Array EW} {m0 : MachineData} {k : Nat}

private theorem transport {d d' : MachineData} {j : Nat} (hi : AfterFirst m0 words j d)
    (hb : Body m0 d') (he : d'.dmem = d.dmem)
    (ha : ∀ r ∈ [Reg64.r15, .rbp, .rsi], reg d' r = reg d r) : AfterFirst m0 words j d' :=
  ⟨hb, he ▸ hi.spills, he ▸ hi.w, (ha .r15 (by simp)).trans hi.scaleLo,
    (ha .rbp (by simp)).trans hi.scaleHi, (ha .rsi (by simp)).trans hi.argHi⟩

private structure SecondDesc (m0 : MachineData) (words : Array EW) (j : Nat) (d : MachineData) : Prop where
  inv : AfterFirst m0 words j d
  base : reg d .rbx = BitVec.ofNat 64 (winBase (win2 j))
  len : reg d .r12 = BitVec.ofNat 64 (win2 j).len
  index : reg d .rdx = BitVec.ofNat 64 j
  table : reg d .rcx = tableA j

private theorem second_desc (hp : Placed code k) (h : PreOk inst segment words m0)
    {j : Nat} (hj : j < 35) {s : MachineState} (hc : s.pc = Host.addrOf (k + b10Offset))
    (hi : AfterFirst m0 words j s.data) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + b12Offset) ∧ SecondDesc m0 words j s'.data) s := by
  let env := windowEnv m0 s.data [(tableA j, 64)]
  have w := windows_fit j hj
  have tl : env.load 0 88 8 = tableA j := load_local hi.spills.table
  have hm : Match env rowAfterS s.data :=
    match_ofMachine_ro ⟨rfl,rfl,rfl,trivial⟩ ⟨hi.body.frame.rsp_eval (vars := fun _ ↦ 0) (ret := 0),trivial⟩ trivial trivial
      ⟨by change env.load 0 88 8 = tableA j + BitVec.ofInt 64 0;
          rw [tl, int_zero64, BitVec.add_zero], trivial⟩
  have hwf := wf_table h hi.body hj
  have l := window_loads (m0 := m0) (rest := []) (windows_kept h hi.body hj)
  have eb : baseSecondS.eval env = BitVec.ofNat 64 (winBase (win2 j)) := by
    simp only [baseSecondS, Sym.eval, shift6_eval]
    rw [l.slot2, shl6, toNat_ofNat_lt (by have hw := w.2.2.2.1; dsimp only [winBase] at hw; omega :
      (win2 j).slot < 2 ^ 64)]
    simp only [winBase, w.2.2.2.2.2.1, Nat.add_zero]
  have en : endSecondS.eval env = BitVec.ofNat 64 (winBase (win2 j) + (win2 j).len) := by
    change baseSecondS.eval env + env.load 2 48 8 = _
    rw [eb, l.len2, add_ofNat']
  refine exec_at_readonly (infix_of b10_in_code (by simp [b10]) hp) exit_b10 hwf nofun hc hm fun st hm' hc' ↦ ?_
  obtain ⟨hmid, hmem, hb, hl, he, hjr, ht, hat⟩ := ok_b10
  have hpc11 : st.pc = Host.addrOf (k + b11Offset) := by
    have et := ult_nat en eb (by omega) (by omega)
    rw [decide_eq_false (show ¬ winBase (win2 j) + (win2 j).len < winBase (win2 j) by omega)] at et
    change PcOk env (.cond (.cmp .ult .W64 endSecondS baseSecondS) label_18) _ st at hc'
    simp only [PcOk, et, Bool.false_eq_true, ite_false] at hc'
    exact hc'.trans (by rw [Nat.add_assoc, b10_next])
  have hbody := frame_readonly hi.body hm' hwf hmid hmem
  have hi' := transport hi hbody (hm'.dmem_eq_ro hwf hmem) (fun _ hr ↦ atoms_eq hm' hat hr)
  have hrax := (hm'.regs .rax _ he).trans en
  have h11 := wf_body h hbody.frame.kept (d := st.data) (vars := fun _ ↦ 0) (ret := 0)
  refine exec_at (infix_of b11_in_code (by simp [b11]) hp) exit_b11 h11 nofun hpc11 (match_callS hbody.frame)
    fun st' hm11 hc11 ↦ ?_
  obtain ⟨hmid11, hmem11, hat11⟩ := ok_b11
  have hd11 : st'.data.dmem = st.data.dmem := hm11.dmem_eq h11 hmem11
  have pc12 : st'.pc = Host.addrOf (k + b12Offset) := by
    let e := frameEnv m0 st.data 896 [(argA m0,32)]
    have et := ult_nat (x := .reg .rax) (y := .lit 1600) (env := e) hrax rfl (by omega) (by decide)
    have eq := eq_nat (x := .reg .rax) (y := .lit 1600) (env := e) hrax rfl (by omega) (by decide)
    have ef : ((SBool.cmp .ult .W64 (.reg .rax) (.lit 1600)).not.and
        (SBool.cmp .eq .W64 (.reg .rax) (.lit 1600)).not).eval e = false := by
      change (!_ && !_) = false
      rw [et, eq]
      by_cases endEq : winBase (win2 j) + (win2 j).len = 1600
      · simp [endEq]
      · rw [decide_eq_true (show winBase (win2 j) + (win2 j).len < 1600 by omega)]
        rfl
    change PcOk e (.cond ((SBool.cmp .ult .W64 (.reg .rax) (.lit 1600)).not.and
      (SBool.cmp .eq .W64 (.reg .rax) (.lit 1600)).not) label_18) _ st' at hc11
    simp only [PcOk, ef, Bool.false_eq_true, ite_false] at hc11
    exact hc11.trans (by rw [Nat.add_assoc, b11_next])
  have a r (hr : r ∈ [Reg64.rbx, .r12, .rdx, .rcx, .r15, .rbp, .rsi]) : reg st'.data r = reg st.data r :=
    atoms_eq hm11 hat11 hr
  exact .done _ ⟨pc12, transport hi' (hbody.of_mem (Frame.of_block hbody.frame h11 hm11 hmid11 slots_le') hd11)
    hd11 (fun r hr ↦ a r (by simp_all)),
    (a .rbx (by simp)).trans ((hm'.regs .rbx _ hb).trans eb),
    (a .r12 (by simp)).trans ((hm'.regs .r12 _ hl).trans l.len2),
    (a .rdx (by simp)).trans ((hm'.regs .rdx _ hjr).trans (load_local hi.spills.index)),
    (a .rcx (by simp)).trans ((hm'.regs .rcx _ ht).trans tl)⟩

theorem setup_second (hp : Placed code k) (h : PreOk inst segment words m0)
    {j : Nat} (hj : j < 35) {s : MachineState} (hc : s.pc = Host.addrOf (k + b10Offset))
    (hi : AfterFirst m0 words j s.data) :
    Eventually (step1 Host.exe) (fun s' ↦
      (s'.pc = Host.addrOf (k + b4Offset) ∧ Restart m0 words (j + 1) s'.data) ∨
      (s'.pc = Host.addrOf (k + b14Offset) ∧ SecondStart m0 words j s'.data)) s := by
  refine (second_desc hp h hj hc hi).bind fun st ⟨hpc, hi⟩ ↦ ?_
  have h12 := wf_body h hi.inv.body.frame.kept (d := st.data) (vars := fun _ ↦ 0) (ret := 0)
  refine exec_at (infix_of b12_in_code (by simp [b12]) hp) exit_b12 h12 nofun hpc (match_callS hi.inv.body.frame)
    fun st' hm hp' ↦ ?_
  obtain ⟨hmid, hmem, hat⟩ := ok_b12
  have hd : st'.data.dmem = st.data.dmem := hm.dmem_eq h12 hmem
  have a r (hr : r ∈ [Reg64.rbx, .r12, .rcx, .r15, .rbp, .rsi]) : reg st'.data r = reg st.data r := atoms_eq hm hat hr
  have hb := hi.inv.body.of_mem (Frame.of_block hi.inv.body.frame h12 hm hmid slots_le') hd
  have hi' := transport hi.inv hb hd (fun r hr ↦ a r (by simp_all))
  have et := ult_nat (x := .reg .rdx) (y := .lit 29) (env := frameEnv m0 st.data 896 [(argA m0,32)])
    hi.index rfl (by omega) (by decide)
  simp only [PcOk, et] at hp'
  by_cases hskip : j < 29
  · simp only [hskip, decide_true, ite_true] at hp'
    have ew : weightPrefix words (j + 1) = prefix1 words j := by
      rw [weightPrefix_succ _ hj, ite_eq_left hskip]
    exact .done _ (Or.inl ⟨hp'.trans (label_of_infix hp b4_in_code rfl),
      hb, hi'.spills.args, hi'.spills.next, ew ▸ hi'.w⟩)
  · simp only [hskip, decide_false, Bool.false_eq_true, ite_false] at hp'
    let env := windowEnv m0 st'.data [(tableA j,64)]
    have ht : reg st'.data .rcx = tableA j := (a .rcx (by simp)).trans hi.table
    have arg (i : Nat) := arg_alias (m0 := m0) (d := st'.data) (vars := fun _ ↦ 0) (ret := 0)
      (extra := [(tableA j, 64)]) i
    have hm' : Match env rowSecondS st'.data :=
      match_ofMachine_ro ⟨rfl,rfl,rfl,trivial⟩ ⟨hb.frame.rsp_eval (vars := fun _ ↦ 0) (ret := 0),
        by change reg st'.data .rcx = tableA j + BitVec.ofInt 64 0; rw [ht, int_zero64, BitVec.add_zero],
        trivial⟩ trivial trivial ⟨arg 0, arg 1, arg 2, arg 3, trivial⟩
    have hwf := wf_table h hb hj
    refine exec_at_readonly (infix_of b13_in_code (by simp [b13]) hp) exit_b13 hwf nofun
      (hp'.trans (by rw [Nat.add_assoc, b12_next])) hm' fun sf hm13 hpc13 ↦ ?_
    obtain ⟨hmid13, hmem13, hbit, hc, he, hat13⟩ := ok_b13
    have hbody := frame_readonly hb hm13 hwf hmid13 hmem13
    have hs := transport hi' hbody (hm13.dmem_eq_ro hwf hmem13) (fun _ hr ↦ atoms_eq hm13 hat13 hr)
    have w := windows_fit j hj
    have hl := window_loads (m0 := m0) (rest := []) (windows_kept h hb hj)
    have ex : env.load 1 24 8 = wA m0 :=
      load_arg h hb.same (vars := fun _ ↦ 0) (ret := 0) (i := 3) (by decide) [(tableA j, 64)]
    have ec : cursorSecondS.eval env = off (wA m0) (16 * winBase (win2 j)) := by
      simp only [cursorSecondS, Sym.eval, shift4_eval]
      simp only [BinOp.apply, low_W64, ext_W64]
      change env.load 1 24 8 + (reg st'.data .rbx <<< (4 : Nat)) = _
      rw [ex, a .rbx (by simp), hi.base, shl4, toNat_ofNat_lt (by omega : winBase (win2 j) < 2^64)]
    have ee : stopSecondS.eval env = off (wA m0) (16 * (winBase (win2 j) + (win2 j).len)) := by
      simp only [stopSecondS, Sym.eval, shift4_eval]
      simp only [BinOp.apply, low_W64, ext_W64]
      change cursorSecondS.eval env + (reg st'.data .r12 <<< (4 : Nat)) = _
      rw [ec, a .r12 (by simp), hi.len, shl4, toNat_ofNat_lt (by omega : (win2 j).len < 2^64)]
      change off (off (wA m0) (16 * winBase (win2 j))) (16 * (win2 j).len) = _
      rw [off_off, show 16 * winBase (win2 j) + 16 * (win2 j).len =
        16 * (winBase (win2 j) + (win2 j).len) by omega]
    exact .done _ (Or.inr ⟨hpc13.trans (by rw [Nat.add_assoc, b13_next]), hs,
      (hm13.regs .rbx _ hc).trans ec, (hm13.regs .r12 _ he).trans ee,
      (hm13.regs .rcx _ hbit).trans hl.to2, by omega⟩)

end

end NativeRustcVmX64.KeccakGkr.FirstClaim
