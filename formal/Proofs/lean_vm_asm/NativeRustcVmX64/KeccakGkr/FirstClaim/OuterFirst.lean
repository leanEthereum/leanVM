module

public import NativeRustcVmX64.KeccakGkr.FirstClaim.OuterData
public import NativeRustcVmX64.KeccakGkr.FirstClaim.Loop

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
  next : FrameWord m0 d 120 (BitVec.ofNat 64 (j + 1))
  index : FrameWord m0 d 128 (BitVec.ofNat 64 j)
  table : FrameWord m0 d 112 (tableA j)

structure FirstStart [Labels] (m0 : MachineData) (words : Array EW) (j : Nat) (d : MachineData) : Prop where
  body : Body m0 d
  spills : WordSpills m0 j d.dmem
  inner : InnerInv .first m0 (weightPrefix words j) (winBase (win1 j)) (win1 j).toBit (win1 j).len 0 (words.getD j 0) d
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
    (h : FrameWord m0 d.dmem o v) : (frameEnv m0 d 1328 ((argA m0, 16) :: rest)).load 0 o 8 = v := by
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
  exact ⟨atWord 0 (by native_decide), atWord 1 (by native_decide), atWord 2 (by native_decide),
    atWord 3 (by native_decide), atWord 4 (by native_decide), atWord 6 (by native_decide), atWord 7 (by native_decide)⟩

theorem keep_slots [Labels] {m0 d d' : MachineData} {rest : List (BitVec 64 × Nat)} {S : SState} {W : Nat → Prop}
    (h : Frame m0 1328 slots 8 d) (hwf : (windowEnv m0 d rest).WFRo)
    (hm : Match (windowEnv m0 d rest) S d') (hmid : MidOk 1328 8 slots S = true)
    (hs : NativeRustcVm.SameOutside d.dmem d'.dmem (Touch (fbA m0) 1336 W)) (hW : ∀ i, W i → i < 1280)
    (hnw : NativeRustcVm.NoWrap (fbA m0) 1336) : Frame m0 1328 slots 8 d' := by
  simp only [MidOk, Bool.and_eq_true, beq_iff_eq] at hmid
  obtain ⟨⟨⟨⟨-, -⟩, -⟩, hk⟩, hsp⟩ := hmid
  have hmiss {j : Nat} (hlo : 1280 ≤ j) (hhi : j < 1336) :
      ¬ Touch (fbA m0) 1336 W (off (fbA m0) j) := by
    rintro ⟨i, hi, hsmall, he⟩
    have := NativeRustcVm.Transcript.off_inj hnw hhi hi he.symm
    have := hW i hsmall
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
    (hmid : MidOk 1328 8 slots S = true) (hmem : S.mem = []) : Body m0 d := by
  have he : d.dmem = m.dmem := hm.dmem_eq_ro hwf hmem
  simp only [MidOk, Bool.and_eq_true, beq_iff_eq] at hmid
  obtain ⟨⟨⟨⟨-, -⟩, -⟩, hk⟩, hsp⟩ := hmid
  exact ⟨⟨(hm.regs .rsp _ hsp).trans (by rfl), he ▸ h.frame.slot, he ▸ h.frame.ret,
    he ▸ h.frame.kept, fun r hr hs ↦ (hm.regs r _ (keepsOthers_spec hk hr hs)).trans (h.frame.regs r hr hs)⟩,
    he ▸ h.same⟩

omit [Host] in
theorem plus_eval [Labels] (e : Env) (a b : Sym) : (plus a b).eval e = a.eval e + b.eval e := rfl

omit [Host] in
theorem laneBytes_eval [Labels] {e : Env} {x : Sym} {n : Nat}
    (hx : x.eval e = BitVec.ofNat 64 n) : (laneBytes x).eval e = BitVec.ofNat 64 (24 * n) := by
  change ((x.eval e + x.eval e * 2#64) * 8#64) = _
  rw [hx, BitVec.add_mul, BitVec.mul_assoc, ← BitVec.mul_add, show (8#64 + 2#64 * 8#64) = 24#64 by native_decide,
    show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, ← BitVec.ofNat_mul, Nat.mul_comm]

/-- Descriptor values after the two unsigned bounds checks. -/
private structure FirstDesc (m0 : MachineData) (words : Array EW) (j : Nat) (d : MachineData) : Prop where
  body : Body m0 d
  args : ArgLocals m0 d.dmem
  w : ElemsAt d.dmem (wA m0) ((weightPrefix words j).getD · 0) 1600
  dst : reg d .rdi = wA m0
  base : reg d .rdx = BitVec.ofNat 64 (winBase (win1 j))
  len : reg d .rax = BitVec.ofNat 64 (win1 j).len
  jReg : reg d .rsi = BitVec.ofNat 64 j
  stride : reg d .r9 = BitVec.ofNat 64 (64 * j)

private theorem first_desc (hp : Placed code k) (h : PreOk inst segment words m0)
    {j : Nat} (hj : j < 36) {s : MachineState} (hc : s.pc = Host.addrOf (k + b5Offset))
    (hi : WordInv m0 words j s.data) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + b7Offset) ∧ FirstDesc m0 words j s'.data) s := by
  let env := windowEnv m0 s.data [(tableA j, 64)]
  have w := (windows_fit j hj).1
  have hshift : (BitVec.ofNat 64 j) <<< (6 : Nat) = BitVec.ofNat 64 (64 * j) := by
    rw [shl6, toNat_ofNat_lt (by omega)]
  have hstride : (Sym.bin .shl .W64 (.reg .rax) (.lit 6)).eval env = BitVec.ofNat 64 (64 * j) := by
    change BinOp.apply .shl .W64 (reg s.data .rax) 6#64 = _
    rw [shift6_eval, hi.rax, hshift]
  have ha : rowAddrS.eval env = tableA j := by
    change (Sym.bin .shl .W64 (.reg .rax) (.lit 6)).eval env + outputWindowsRegion.addr = _
    rw [hstride, BitVec.add_comm]
  have hm : Match env rowS s.data :=
    match_ofMachine_ro (vars := fun _ ↦ 0) (ret := 0) ⟨rfl, rfl, rfl, trivial⟩
      ⟨hi.body.frame.rsp_eval (vars := fun _ ↦ 0) (ret := 0), trivial⟩ trivial trivial
      ⟨by change rowAddrS.eval env = tableA j + BitVec.ofInt 64 0; rw [ha, int_zero64, BitVec.add_zero], trivial⟩
  have hwf := wf_table h hi.body hj
  have l := window_loads (m0 := m0) (rest := []) (windows_kept h hi.body hj)
  have eb : baseFirstS.eval env = BitVec.ofNat 64 (winBase (win1 j)) := by
    change env.load 2 8 8 + BinOp.apply .shl .W64 (env.load 2 0 8) 6#64 = _
    rw [l.from1, l.slot1, shift6_eval, shl6, toNat_ofNat_lt (by
      have hb := w; dsimp only [winBase] at hb; omega), add_ofNat', Nat.add_comm]
  have en : endFirstS.eval env = BitVec.ofNat 64 (winBase (win1 j) + (win1 j).len) := by
    change baseFirstS.eval env + env.load 2 16 8 = _
    rw [l.len1, eb, add_ofNat']
  refine exec_at_readonly (infix_of b5_in_code (by simp [b5]) hp) exit_b5 hwf nofun hc hm fun st hm' hc' ↦ ?_
  obtain ⟨hmid, hmem, hb, hl, he, hj', hs, hat⟩ := ok_b5
  have e5 : (SBool.cmp .ult .W64 endFirstS baseFirstS).eval env = false :=
    (ult_nat en eb (by omega) (by omega)).trans (decide_eq_false (by omega))
  have hpc6 : st.pc = Host.addrOf (k + b6Offset) := by
    change PcOk env (.cond (.cmp .ult .W64 endFirstS baseFirstS) label_8) _ st at hc'
    simpa only [PcOk, e5, Bool.false_eq_true, ite_false, Nat.add_assoc, b5_next] using hc'
  have hd : st.data.dmem = s.data.dmem := hm'.dmem_eq_ro hwf hmem
  have hbody := frame_readonly hi.body hm' hwf hmid hmem
  have hrcx : reg st.data .rcx = BitVec.ofNat 64 (winBase (win1 j) + (win1 j).len) := (hm'.regs _ _ he).trans en
  have h6 := wf_body h hbody.frame.kept (d := st.data) (vars := fun _ ↦ 0) (ret := 0)
  refine exec_at (infix_of b6_in_code (by simp [b6]) hp) exit_b6 h6 nofun hpc6 (match_callS hbody.frame)
    fun st' hm6 hc6 ↦ ?_
  obtain ⟨hmid6, hmem6, ha6⟩ := ok_b6
  have hd6 : st'.data.dmem = st.data.dmem := hm6.dmem_eq h6 hmem6
  have e6 := ult_nat (x := .reg .rcx) (y := .lit 1601)
    (env := frameEnv m0 st.data 1328 [(argA m0,16)]) hrcx rfl (by omega) (by native_decide)
  rw [decide_eq_true (show winBase (win1 j) + (win1 j).len < 1601 by omega)] at e6
  have e6' : (SBool.cmp .ult .W64 (.reg .rcx) (.lit 1601)).not.eval
      (frameEnv m0 st.data 1328 [(argA m0,16)]) = false := by
    change Bool.not ((SBool.cmp .ult .W64 (.reg .rcx) (.lit 1601)).eval _) = false
    rw [e6]
    rfl
  have hpc7 : st'.pc = Host.addrOf (k + b7Offset) := by
    simpa only [PcOk, e6', Bool.false_eq_true, ite_false, Nat.add_assoc, b6_next] using hc6
  have a r (hr : r ∈ [Reg64.rdx, .rax, .rsi, .r9, .rdi]) : reg st'.data r = reg st.data r := atoms_eq hm6 ha6 hr
  exact .done _ ⟨hpc7, hbody.of_mem (Frame.of_block hbody.frame h6 hm6 hmid6 slots_le') hd6,
    (hd6.trans hd) ▸ hi.args, (hd6.trans hd) ▸ hi.w,
    (a .rdi (by simp)).trans ((atoms_eq hm' hat (by simp)).trans hi.rdi),
    (a .rdx (by simp)).trans ((hm'.regs _ _ hb).trans eb), (a .rax (by simp)).trans ((hm'.regs _ _ hl).trans l.len1),
    (a .rsi (by simp)).trans ((hm'.regs _ _ hj').trans hi.rax), (a .r9 (by simp)).trans ((hm'.regs _ _ hs).trans hstride)⟩

abbrev SetupWrites (o : Nat) := (24 ≤ o ∧ o < 32) ∨ (80 ≤ o ∧ o < 96) ∨ (112 ≤ o ∧ o < 136)

/-- Load the cubic scale and byte addresses for the first output window. -/
theorem setup_first (hp : Placed code k) (h : PreOk inst segment words m0)
    {j : Nat} (hj : j < 36) {s : MachineState} (hc : s.pc = Host.addrOf (k + b5Offset))
    (hi : WordInv m0 words j s.data) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + b8Offset) ∧ FirstStart m0 words j s'.data) s := by
  refine (first_desc hp h hj hc hi).bind fun st ⟨hpc, hi⟩ ↦ ?_
  let env := windowEnv m0 st.data [(tableA j,64), (wordA m0 j,24)]
  have er : setupRowS.eval env = tableA j := by
    change outputWindowsRegion.addr + reg st.data .r9 = _
    rw [hi.stride]
  have ew : wordAddrS.eval env = wordA m0 j := by
    change env.load 0 104 8 + (laneBytes (.reg .rsi)).eval env = _
    rw [load_local hi.args.wp, laneBytes_eval (e := env) (x := .reg .rsi) hi.jReg]
  have hm : Match env setupS st.data :=
    match_ofMachine_ro (vars := fun _ ↦ 0) (ret := 0) ⟨rfl, rfl, rfl, rfl, trivial⟩
      ⟨hi.body.frame.rsp_eval (vars := fun _ ↦ 0) (ret := 0), trivial⟩ trivial trivial
      ⟨by change setupRowS.eval env = tableA j + BitVec.ofInt 64 0; rw [er, int_zero64, BitVec.add_zero],
       by change wordAddrS.eval env = wordA m0 j + BitVec.ofInt 64 0; rw [ew, int_zero64, BitVec.add_zero], trivial⟩
  have hwf := wf_setup h hi.body hj
  refine exec_at_readonly (infix_of b7_in_code (by simp [b7]) hp) exit_b7 hwf nofun hpc hm fun u hu hpu ↦ ?_
  obtain ⟨hmid, hwi, hcursor, hbit, h0, h1, h2, hstop, hs1, hs0, htable, hnext, hidx⟩ := ok_b7
  have hsh : NativeRustcVm.SameOutside st.data.dmem u.data.dmem (Touch (fbA m0) 1336 SetupWrites) := by
    intro p hp
    apply hu.get?_mem0_ro hwf
    rintro ⟨w, hw, b, n, hb, hlo, hhi⟩
    obtain ⟨hr, hlim⟩ := hwi w hw
    rw [hr] at hb
    change some (fbA m0, 1336) = some (b, n) at hb
    obtain ⟨rfl, rfl⟩ := Option.some.inj hb
    have eq : p = off (fbA m0) (p.toNat - (fbA m0).toNat) := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_off (by have := p.isLt; omega)]
      omega
    exact hp ⟨_, by omega, by unfold SetupWrites; omega, eq⟩
  have hsmall : ∀ i, SetupWrites i → i < 1280 := by intro i hi; unfold SetupWrites at hi; omega
  have hf := keep_slots hi.body.frame hwf hu hmid hsh hsmall (frame_noWrap h.st (by rw [stack_eq]; native_decide))
  have hb : Body m0 u.data := ⟨hf, fun p hp ↦
    (hsh p fun ht ↦ hp (touch_out h (by intro i hi; have := hsmall i hi; omega) ht)).trans (hi.body.same p hp)⟩
  have keepW {o v} (ho : o + 8 ≤ 1336) (hmiss : ∀ i < 8, ¬ SetupWrites (o + i))
      (hw : FrameWord m0 st.data.dmem o v) : FrameWord m0 u.data.dmem o v :=
    keep_W h hsh (by rwa [NativeRustcVm.length_wordBytes]) (by simpa only [NativeRustcVm.length_wordBytes] using hmiss) hw
  have hargs : ArgLocals m0 u.data.dmem := ⟨keepW (by native_decide) (by native_decide) hi.args.out,
    keepW (by native_decide) (by native_decide) hi.args.seg, keepW (by native_decide) (by native_decide) hi.args.ip,
    keepW (by native_decide) (by native_decide) hi.args.ov, keepW (by native_decide) (by native_decide) hi.args.il,
    keepW (by native_decide) (by native_decide) hi.args.wp⟩
  have hweights := w_keep h hsh (stk_w h (fun _ hp ↦ touch_stk h (by intro i hi; have := hsmall i hi; omega) hp)) hi.w
  have hc' : cursorFirstS.eval env = off (wA m0) (24 * winBase (win1 j)) := by
    change reg st.data .rdi + (laneBytes (.reg .rdx)).eval env = _
    rw [hi.dst, laneBytes_eval (e := env) (x := .reg .rdx) hi.base]
  have he' : stopFirstS.eval env = off (wA m0) (24 * (winBase (win1 j) + (win1 j).len)) := by
    change cursorFirstS.eval env + (laneBytes (.reg .rax)).eval env = _
    rw [hc', laneBytes_eval (e := env) (x := .reg .rax) hi.len]
    change off (off (wA m0) (24 * winBase (win1 j))) (24 * (win1 j).len) = _
    rw [off_off, show 24 * winBase (win1 j) + 24 * (win1 j).len =
      24 * (winBase (win1 j) + (win1 j).len) by omega]
  have hn : wordNoS.eval env = BitVec.ofNat 64 (j + 1) := by
    change reg st.data .rsi + BitVec.ofNat 64 1 = _
    rw [hi.jReg, add_ofNat']
  have wh {o : Nat} {s : Sym} {v : BitVec 64} (ho : o + 8 ≤ 1336)
      (hs : putWord (after b7 setupS) o s) (hv : s.eval env = v) : FrameWord m0 u.data.dmem o v := by
    rw [← hv]
    exact wordAt_write hu (r := 0) rfl ho hs
  have w := window_loads (m0 := m0) (rest := [(wordA m0 j, 24)]) (windows_kept h hi.body hj)
  let scale := words.getD j 0
  obtain ⟨l0, l1, l2⟩ := NativeRustcVm.ewAt_iff.mp (word_kept h hi.body hj)
  have v0 : env.load 3 0 8 = scale.c0.toBitVec := by
    apply load_of_wordAt
    change NativeRustcVm.WordAt st.data.dmem (wordA m0 j + 0#64) scale.c0
    rwa [BitVec.add_zero]
  have v1 : env.load 3 8 8 = scale.c1.toBitVec := load_of_wordAt l1
  have v2 : env.load 3 16 8 = scale.c2.toBitVec := load_of_wordAt l2
  have hweights' : ElemsAt u.data.dmem (wA m0)
      ((windowPrefix (weightPrefix words j) (winBase (win1 j)) (win1 j).toBit 0 scale).getD · 0) 1600 := by
    intro i hi
    change NativeRustcVm.EWAt _ _ ((windowPrefix _ _ _ _ _).getD i 0)
    rw [windowPrefix_getD _ _ _ _ _ (by rw [weightPrefix_size]; exact hi), ite_eq_right (by omega)]
    exact hweights i hi
  exact .done _ ⟨hpu.trans (by rw [Nat.add_assoc, b7_next]), hb,
    ⟨hargs, wh (by native_decide) hnext hn, wh (by native_decide) hidx hi.jReg, wh (by native_decide) htable er⟩,
    hb, hweights', (hu.regs _ _ hcursor).trans hc', wh (by native_decide) hstop he',
    (hu.regs _ _ hbit).trans w.to1, (hu.regs _ _ h0).trans v0,
    (hu.regs _ _ h1).trans v1, (hu.regs _ _ h2).trans v2,
    UInt64.ofBitVec_toBitVec scale.c0 ▸ wh (by native_decide) hs0 v0,
    UInt64.ofBitVec_toBitVec scale.c1 ▸ wh (by native_decide) hs1 v1⟩

end

end NativeRustcVmX64.KeccakGkr.FirstClaim
