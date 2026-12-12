module

public import NativeRustcVmX64.KeccakGkr.FirstClaim.OuterData

/-! Read an output word and set up its first window. -/

namespace NativeRustcVmX64.KeccakGkr.FirstClaim

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript
open NativeRustcVmX64.Vm.FirstClaim
open NativeRustcVm (Region WordsAt)
open NativeRustcVm.Transcript (off off_add off_off toNat_off off_zero Touch)
open NativeVm.Model NativeVm.Math.Keccak LeanVM.Protocol.Verifier

@[expose] public section

abbrev FrameWord (m0 : MachineData) (d : DataMem) (o : Nat) (v : BitVec 64) : Prop :=
  NativeRustcVm.WordAt d (off (fbA m0) o) (UInt64.ofBitVec v)

structure WordSpills [Labels] (m0 : MachineData) (j : Nat) (d : DataMem) : Prop where
  args : ArgLocals m0 d
  next : FrameWord m0 d 72 (BitVec.ofNat 64 (j + 1))
  index : FrameWord m0 d 80 (BitVec.ofNat 64 j)
  table : FrameWord m0 d 88 (tableA j)

structure FirstStart [Labels] (m0 : MachineData) (words : Array EW) (j : Nat) (d : MachineData) : Prop where
  body : Body m0 d
  spills : WordSpills m0 j d.dmem
  w : ElemsAt d.dmem (wA m0) ((weightPrefix words j).getD · 0) 1600
  cursor : reg d .r13 = off (wA m0) (16 * winBase (win1 j))
  stop : reg d .rbx = off (wA m0) (16 * (winBase (win1 j) + (win1 j).len))
  bit : reg d .rcx = BitVec.ofNat 64 (win1 j).toBit
  scaleLo : reg d .rdi = (words.getD j 0).c0.toBitVec
  scaleHi : reg d .rsi = (words.getD j 0).c1.toBitVec

end

public section

theorem shl4 (x : BitVec 64) : x <<< (4 : Nat) = BitVec.ofNat 64 (16 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

theorem shl6 (x : BitVec 64) : x <<< (6 : Nat) = BitVec.ofNat 64 (64 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

theorem int_zero64 : BitVec.ofInt 64 0 = 0#64 := rfl

theorem shift4_eval (x : BitVec 64) : BinOp.apply .shl .W64 x (4#64) = x <<< (4 : Nat) := by
  simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (4#64) = 4 from rfl]

theorem shift6_eval (x : BitVec 64) : BinOp.apply .shl .W64 x (6#64) = x <<< (6 : Nat) := by
  simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (6#64) = 6 from rfl]

theorem load_local [Labels] {m0 d : MachineData} {rest : List (BitVec 64 × Nat)} {o : Nat} {v : BitVec 64}
    (h : FrameWord m0 d.dmem o v) : (windowEnv m0 d rest).load 0 o 8 = v := by
  rw [load_of_wordAt h, UInt64.toBitVec_ofBitVec]

theorem load_wordslot [Labels] {m0 d : MachineData} {rest : List (BitVec 64 × Nat)} {o : Nat} {v : BitVec 64}
    (h : FrameWord m0 d.dmem o v) : (frameEnv m0 d 896 ((argA m0, 32) :: rest)).load 0 o 8 = v := by
  rw [load_of_wordAt h, UInt64.toBitVec_ofBitVec]

/-- The window row's already decoded fields, as 64-bit loads. -/
structure WindowLoads (env : Env) (j : Nat) : Prop where
  slot1 : env.load 2 0 8 = BitVec.ofNat 64 (win1 j).slot
  from1 : env.load 2 8 8 = BitVec.ofNat 64 (win1 j).fromBit
  len1 : env.load 2 16 8 = BitVec.ofNat 64 (win1 j).len
  to1 : env.load 2 24 8 = BitVec.ofNat 64 (win1 j).toBit
  slot2 : env.load 2 32 8 = BitVec.ofNat 64 (win2 j).slot
  len2 : env.load 2 48 8 = BitVec.ofNat 64 (win2 j).len
  to2 : env.load 2 56 8 = BitVec.ofNat 64 (win2 j).toBit

theorem window_loads [Labels] {m0 d : MachineData} {rest : List (BitVec 64 × Nat)} {j : Nat}
    (h : WordsAt d.dmem (tableA j) (NativeRustcVm.Data.windowWords (win1 j) ++
      NativeRustcVm.Data.windowWords (win2 j))) :
    WindowLoads (windowEnv m0 d ((tableA j, 64) :: rest)) j := by
  have atWord i (hi : i < 8) :
      (windowEnv m0 d ((tableA j, 64) :: rest)).load 2 (8 * i) 8 =
        ((NativeRustcVm.Data.windowWords (win1 j) ++ NativeRustcVm.Data.windowWords (win2 j))[i]'(by
          simpa [NativeRustcVm.Data.windowWords] using hi)).toBitVec :=
    load_of_wordAt (h.getElem (by simpa [NativeRustcVm.Data.windowWords] using hi))
  exact ⟨atWord 0 (by decide), atWord 1 (by decide), atWord 2 (by decide),
    atWord 3 (by decide), atWord 4 (by decide), atWord 6 (by decide), atWord 7 (by decide)⟩

private theorem keep_slots [Labels] {m0 d d' : MachineData} {rest : List (BitVec 64 × Nat)} {S : SState}
    (h : Frame m0 896 slots 8 d) (hwf : (windowEnv m0 d rest).WFRo)
    (hm : Match (windowEnv m0 d rest) S d') (hmid : MidOk 896 8 slots S = true)
    (hs : NativeRustcVm.SameOutside d.dmem d'.dmem (Touch (fbA m0) 904 (fun j ↦ 72 ≤ j ∧ j < 96)))
    (hnw : NativeRustcVm.NoWrap (fbA m0) 904) : Frame m0 896 slots 8 d' := by
  simp only [MidOk, Bool.and_eq_true, beq_iff_eq] at hmid
  obtain ⟨⟨⟨⟨-, -⟩, -⟩, hk⟩, hsp⟩ := hmid
  have hmiss {j : Nat} (hlo : 96 ≤ j) (hhi : j < 904) :
      ¬ Touch (fbA m0) 904 (fun i ↦ 72 ≤ i ∧ i < 96) (off (fbA m0) j) := by
    rintro ⟨i, hi, hsmall, he⟩
    have := NativeRustcVm.Transcript.off_inj hnw hhi hi he.symm
    omega
  refine ⟨(hm.regs .rsp _ hsp).trans (by rfl), fun p hp ↦ ?_, fun i hi ↦ ?_,
    kept_trans h.kept (hm.kept_ro hwf), fun r hr hr' ↦ ?_⟩
  · have := slots_le p hp
    refine NativeRustcVm.Transcript.bytesAt_congr (h.slot p hp) fun i hi ↦ ?_
    rw [NativeRustcVm.length_wordBytes] at hi
    rw [off_add]
    exact hs _ (hmiss (by omega) (by omega))
  · exact (hs _ (hmiss (by omega) (by omega))).trans (h.ret i hi)
  · exact (hm.regs r _ (keepsOthers_spec hk hr hr')).trans (h.regs r hr hr')

theorem ult_nat [Labels] {env : Env} {x y : Sym} {a b : Nat}
    (hx : x.eval env = BitVec.ofNat 64 a) (hy : y.eval env = BitVec.ofNat 64 b)
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (SBool.cmp .ult .W64 x y).eval env = decide (a < b) := by
  simp only [SBool.eval, CmpOp.apply, low_W64, hx, hy, BitVec.ult, toNat_ofNat_lt ha, toNat_ofNat_lt hb]

theorem eq_nat [Labels] {env : Env} {x y : Sym} {a b : Nat}
    (hx : x.eval env = BitVec.ofNat 64 a) (hy : y.eval env = BitVec.ofNat 64 b)
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (SBool.cmp .eq .W64 x y).eval env = decide (a = b) := by
  simp only [SBool.eval, CmpOp.apply, low_W64, hx, hy, beq_ofNat ha hb]

variable [Host] {inst segment words : Array EW} {m0 : MachineData} {k : Nat}

theorem exec_at_readonly {env : Env} {ds : List Directive} {k : Nat} {S S' : SState} {x : Exit}
    {st : MachineState} {R : MachineState → Prop} (hk : ds.IsInfixAt Host.prog k)
    (hx : exec ds S = some (S', x)) (hwf : env.WFRo)
    (hret : ∀ l, x = .call l → env.ret = (Host.addrOf (k + ds.length)).toBitVec)
    (hpc : st.pc = Host.addrOf k) (hm : Match env S st.data)
    (cont : ∀ st', Match env S' st'.data → PcOk env x (Host.addrOf (k + ds.length)) st' →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨m, pc⟩ := st
  cases hpc
  exact exec_then_ro hk hx hwf hret hm cont

theorem frame_readonly {m d : MachineData} {rest : List (BitVec 64 × Nat)} {S : SState}
    (h : Body m0 m) (hm : Match (windowEnv m0 m rest) S d) (hwf : (windowEnv m0 m rest).WFRo)
    (hmid : MidOk 896 8 slots S = true) (hmem : S.mem = []) : Body m0 d := by
  have he : d.dmem = m.dmem := hm.dmem_eq_ro hwf hmem
  simp only [MidOk, Bool.and_eq_true, beq_iff_eq] at hmid
  obtain ⟨⟨⟨⟨-, -⟩, -⟩, hk⟩, hsp⟩ := hmid
  exact ⟨⟨(hm.regs .rsp _ hsp).trans (by rfl), he ▸ h.frame.slot, he ▸ h.frame.ret,
    he ▸ h.frame.kept, fun r hr hs ↦ (hm.regs r _ (keepsOthers_spec hk hr hs)).trans (h.frame.regs r hr hs)⟩,
    he ▸ h.same⟩

/-- The first window descriptor in registers after its unsigned checks. -/
private structure FirstDesc (m0 : MachineData) (words : Array EW) (j : Nat) (d : MachineData) : Prop where
  inv : WordInv m0 words j d
  base : reg d .r13 = BitVec.ofNat 64 (winBase (win1 j))
  len : reg d .rbx = BitVec.ofNat 64 (win1 j).len
  stride : reg d .r8 = BitVec.ofNat 64 (64 * j)

private theorem first_desc (hp : Placed code k) (h : PreOk inst segment words m0)
    {j : Nat} (hj : j < 35) {s : MachineState} (hc : s.pc = Host.addrOf (k + b5Offset))
    (hi : WordInv m0 words j s.data) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + b7Offset) ∧ FirstDesc m0 words j s'.data) s := by
  let env := windowEnv m0 s.data [(tableA j, 64)]
  have w := windows_fit j hj
  have hnum : j < 2 ^ 64 := by omega
  have hshift : (BitVec.ofNat 64 j) <<< (6 : Nat) = BitVec.ofNat 64 (64 * j) := by rw [shl6, toNat_ofNat_lt hnum]
  have ha1 : rowAddrS.eval env = tableA j := by
    simp only [rowAddrS, Sym.eval, shift6_eval]
    simp only [BinOp.apply, low_W64, ext_W64]
    change (reg s.data .rcx <<< (6 : Nat)) + outputWindowsRegion.addr = _
    rw [hi.rcx, hshift, BitVec.add_comm]
  have ha2 : (Sym.bin .add .W64 (.label windowsLabel) (.bin .shl .W64 (.reg .rcx) (.lit 6))).eval env = tableA j := by
    simp only [Sym.eval, shift6_eval]
    simp only [BinOp.apply, low_W64, ext_W64]
    change outputWindowsRegion.addr + (reg s.data .rcx <<< (6 : Nat)) = _
    rw [hi.rcx, hshift]
  have hm : Match env rowS s.data :=
    match_ofMachine_ro (vars := fun _ ↦ 0) (ret := 0) ⟨rfl, rfl, rfl, trivial⟩ ⟨hi.body.frame.rsp_eval (vars := fun _ ↦ 0) (ret := 0), trivial⟩ trivial trivial
      ⟨by
         change rowAddrS.eval env = tableA j + BitVec.ofInt 64 0
         rw [ha1, int_zero64, BitVec.add_zero],
       by
         change _ = tableA j + BitVec.ofInt 64 0
         rw [int_zero64, BitVec.add_zero]; exact ha2, trivial⟩
  have hwf := wf_table h hi.body hj
  have l := window_loads (m0 := m0) (rest := []) (windows_kept h hi.body hj)
  have eb : baseFirstS.eval env = BitVec.ofNat 64 (winBase (win1 j)) := by
    simp only [baseFirstS, Sym.eval, shift6_eval]
    simp only [BinOp.apply, low_W64, ext_W64]
    change env.load 2 8 8 + ((env.load 2 0 8) <<< (6 : Nat)) = _
    rw [l.from1, l.slot1, shl6, toNat_ofNat_lt (by have hw := w.1; dsimp only [winBase] at hw; omega : (win1 j).slot < 2^64), add_ofNat', Nat.add_comm]
  have en : endFirstS.eval env = BitVec.ofNat 64 (winBase (win1 j) + (win1 j).len) := by
    change env.load 2 16 8 + baseFirstS.eval env = _
    rw [l.len1, eb, add_ofNat', Nat.add_comm]
  refine exec_at_readonly (infix_of b5_in_code (by simp [b5]) hp) exit_b5 hwf nofun hc hm fun st hm' hc' ↦ ?_
  obtain ⟨hmid, hmem, hb, hl, he, hs, hat⟩ := ok_b5
  have hpc6 : st.pc = Host.addrOf (k + b6Offset) := by
    have et := ult_nat en eb (by omega) (by omega)
    rw [decide_eq_false (show ¬ winBase (win1 j) + (win1 j).len < winBase (win1 j) by omega)] at et
    change PcOk env (.cond (.cmp .ult .W64 endFirstS baseFirstS) label_18) _ st at hc'
    simp only [PcOk, et, Bool.false_eq_true, ite_false] at hc'
    exact hc'.trans (by rw [Nat.add_assoc, b5_next])
  have hd : st.data.dmem = s.data.dmem := hm'.dmem_eq_ro hwf hmem
  have hbody := frame_readonly hi.body hm' hwf hmid hmem
  have hrax := (hm'.regs .rax _ he).trans en
  have h6 := wf_body h hbody.frame.kept (d := st.data) (vars := fun _ ↦ 0) (ret := 0)
  refine exec_at (infix_of b6_in_code (by simp [b6]) hp) exit_b6 h6 nofun hpc6 (match_callS hbody.frame)
    fun st' hm6 hc6 ↦ ?_
  obtain ⟨hmid6, hmem6, ha6⟩ := ok_b6
  have hd6 : st'.data.dmem = st.data.dmem := hm6.dmem_eq h6 hmem6
  have pc7 : st'.pc = Host.addrOf (k + b7Offset) := by
    have et := ult_nat (x := .reg .rax) (y := .lit 1601)
      (env := frameEnv m0 st.data 896 [(argA m0,32)]) hrax rfl (by omega) (by decide)
    rw [decide_eq_true (show winBase (win1 j) + (win1 j).len < 1601 by omega)] at et
    have ef : (SBool.cmp .ult .W64 (.reg .rax) (.lit 1601)).not.eval
        (frameEnv m0 st.data 896 [(argA m0,32)]) = false := by
      change (!_) = false
      rw [et]; rfl
    simp only [PcOk, ef, Bool.false_eq_true, ite_false] at hc6
    exact hc6.trans (by rw [Nat.add_assoc, b6_next])
  have a r (hr : r ∈ [Reg64.r13, .rbx, .rcx, .rdx, .r8]) : reg st'.data r = reg st.data r := atoms_eq hm6 ha6 hr
  exact .done _ ⟨pc7, ⟨hbody.of_mem (Frame.of_block hbody.frame h6 hm6 hmid6 slots_le') hd6,
    (hd6.trans hd) ▸ hi.args, (hd6.trans hd) ▸ hi.w,
    (a .rdx (by simp)).trans ((atoms_eq hm' hat (by simp)).trans hi.rdx),
    (a .rcx (by simp)).trans ((atoms_eq hm' hat (by simp)).trans hi.rcx)⟩,
    (a .r13 (by simp)).trans ((hm'.regs .r13 _ hb).trans eb),
    (a .rbx (by simp)).trans ((hm'.regs .rbx _ hl).trans l.len1),
    (a .r8 (by simp)).trans ((hm'.regs .r8 _ hs).trans (by
      simp only [Sym.eval, shift6_eval]
      change reg s.data .rcx <<< (6 : Nat) = _
      rw [hi.rcx, hshift]))⟩

/-- Load the word scale and the starting and stopping addresses of its first window. -/
theorem setup_first (hp : Placed code k) (h : PreOk inst segment words m0)
    {j : Nat} (hj : j < 35) {s : MachineState} (hc : s.pc = Host.addrOf (k + b5Offset))
    (hi : WordInv m0 words j s.data) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + b8Offset) ∧ FirstStart m0 words j s'.data) s := by
  refine (first_desc hp h hj hc hi).bind fun st ⟨hpc, hi⟩ ↦ ?_
  let env := windowEnv m0 st.data [(tableA j,64), (wordA m0 j,16)]
  have w := windows_fit j hj
  have hs : (BitVec.ofNat 64 j) <<< (4 : Nat) = BitVec.ofNat 64 (16 * j) := by
    rw [shl4, toNat_ofNat_lt (by omega : j < 2^64)]
  have ep : env.load 0 64 8 = reg m0 .r8 := load_local hi.inv.args.wp
  have er : setupRowS.eval env = tableA j := by
    change outputWindowsRegion.addr + reg st.data .r8 = _
    rw [hi.stride]
  have ew' : env.load 0 64 8 + (reg st.data .rcx <<< (4 : Nat)) = wordA m0 j := by
    rw [ep, hi.inv.rcx, hs]
  have ew : wordAddrS.eval env = wordA m0 j := by
    simp only [wordAddrS, Sym.eval, shift4_eval]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact ew'
  have hm : Match env setupS st.data := by
    refine match_ofMachine_ro (vars := fun _ ↦ 0) (ret := 0) ⟨rfl,rfl,rfl,rfl,trivial⟩ ⟨hi.inv.body.frame.rsp_eval (vars := fun _ ↦ 0) (ret := 0),trivial⟩ trivial trivial
      ⟨?_, ?_, ?_, ?_, trivial⟩
    · change reg st.data .r8 + outputWindowsRegion.addr = tableA j + BitVec.ofInt 64 0
      rw [BitVec.add_comm (reg st.data .r8)]
      change setupRowS.eval env = tableA j + BitVec.ofInt 64 0
      rw [er, int_zero64, BitVec.add_zero]
    · change setupRowS.eval env = tableA j + BitVec.ofInt 64 0
      rw [er, int_zero64, BitVec.add_zero]
    · change wordAddrS.eval env = wordA m0 j + BitVec.ofInt 64 0
      rw [ew, int_zero64, BitVec.add_zero]
    · simp only [Sym.eval, shift4_eval]
      simp only [BinOp.apply, low_W64, ext_W64]
      change (reg st.data .rcx <<< (4 : Nat)) + env.load 0 64 8 = wordA m0 j + BitVec.ofInt 64 0
      rw [BitVec.add_comm (reg st.data .rcx <<< (4 : Nat))]
      rw [ew', int_zero64, BitVec.add_zero]
  have hwf := wf_setup h hi.inv.body hj
  refine exec_at_readonly (infix_of b7_in_code (by simp [b7]) hp) exit_b7 hwf nofun hpc hm fun st' hm' hc' ↦ ?_
  obtain ⟨hmid, hwi, hdi, hsi, hcx, hcursor, hstop, hn, hjw, hta⟩ := ok_b7
  have hpc8 : st'.pc = Host.addrOf (k + b8Offset) := hc'.trans (by rw [Nat.add_assoc, b7_next])
  have hsh := window_writes hwf hm' hwi (by decide)
  have hf := keep_slots hi.inv.body.frame hwf hm' hmid hsh (frame_noWrap h.st (by rw [stack_eq]; decide))
  have hbody := block_body h hi.inv.body hf (by decide) hsh
  have eqj : wordNoS.eval env = BitVec.ofNat 64 (j + 1) := by
    change reg st.data .rcx + BitVec.ofNat 64 1 = _
    rw [hi.inv.rcx, add_ofNat']
  have hn' := wordAt_write hm' (r := 0) (o := 72) (v := wordNoS) rfl (by decide) hn
  have hj' := wordAt_write hm' (r := 0) (o := 80) (v := .reg .rcx) rfl (by decide) hjw
  have ht' := wordAt_write hm' (r := 0) (o := 88) (v := setupRowS) rfl (by decide) hta
  change FrameWord m0 st'.data.dmem 72 (wordNoS.eval env) at hn'
  change FrameWord m0 st'.data.dmem 80 (reg st.data .rcx) at hj'
  change FrameWord m0 st'.data.dmem 88 (setupRowS.eval env) at ht'
  rw [eqj] at hn'
  rw [hi.inv.rcx] at hj'
  rw [er] at ht'
  have ha {o : Nat} {v : BitVec 64} (ho : o + 8 ≤ 72) (hw : FrameWord m0 st.data.dmem o v) :
      FrameWord m0 st'.data.dmem o v :=
    keep_touch h hsh (by rw [NativeRustcVm.length_wordBytes]; omega)
      (Or.inl (by rw [NativeRustcVm.length_wordBytes]; exact ho)) hw
  have args : ArgLocals m0 st'.data.dmem :=
    ⟨ha (by decide) hi.inv.args.out, ha (by decide) hi.inv.args.seg, ha (by decide) hi.inv.args.ip,
      ha (by decide) hi.inv.args.ov, ha (by decide) hi.inv.args.il, ha (by decide) hi.inv.args.wp⟩
  have weights := w_keep h hsh (stk_w h (fun _ hq ↦ touch_stk h (fun _ hq' ↦ by omega) hq)) hi.inv.w
  have c : cursorFirstS.eval env = off (wA m0) (16 * winBase (win1 j)) := by
    simp only [cursorFirstS, Sym.eval, shift4_eval]
    simp only [BinOp.apply, low_W64, ext_W64]
    change reg st.data .rdx + (reg st.data .r13 <<< (4 : Nat)) = _
    rw [hi.inv.rdx, hi.base, shl4, toNat_ofNat_lt (by omega : winBase (win1 j) < 2^64)]
  have e : stopFirstS.eval env = off (wA m0) (16 * (winBase (win1 j) + (win1 j).len)) := by
    simp only [stopFirstS, Sym.eval, shift4_eval]
    simp only [BinOp.apply, low_W64, ext_W64]
    change cursorFirstS.eval env + (reg st.data .rbx <<< (4 : Nat)) = _
    rw [c, hi.len, shl4, toNat_ofNat_lt (by omega : (win1 j).len < 2^64)]
    rw [show off (wA m0) (16 * winBase (win1 j)) + BitVec.ofNat 64 (16 * (win1 j).len) =
      off (off (wA m0) (16 * winBase (win1 j))) (16 * (win1 j).len) from rfl, off_off,
        show 16 * winBase (win1 j) + 16 * (win1 j).len = 16 * (winBase (win1 j) + (win1 j).len) by omega]
  have wl := window_loads (m0 := m0) (rest := [(wordA m0 j, 16)]) (windows_kept h hi.inv.body hj)
  obtain ⟨el, eh⟩ := NativeRustcVm.ewAt_iff.mp (word_kept h hi.inv.body hj)
  exact .done _ ⟨hpc8, hbody, ⟨args, hn', hj', ht'⟩, weights,
    (hm'.regs .r13 _ hcursor).trans c, (hm'.regs .rbx _ hstop).trans e,
    (hm'.regs .rcx _ hcx).trans wl.to1, (hm'.regs .rdi _ hdi).trans (load_of_wordAt (by change NativeRustcVm.WordAt _ (off (wordA m0 j) 0) _; rwa [off_zero])),
    (hm'.regs .rsi _ hsi).trans (load_of_wordAt eh)⟩

end

end NativeRustcVmX64.KeccakGkr.FirstClaim
