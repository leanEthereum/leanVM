module

public import NativeRustcVmX64.KeccakGkr.KeccakOpen.Windows.Frame

/-! Each bit updates three limbs using the three consecutive base-field calls. -/

namespace NativeRustcVmX64.KeccakGkr.KeccakOpen.Windows

open NativeRustcX64 hiding InRange NoWrap Apart SameOutside Mapped
open NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVmX64.Vm.KeccakOpen
open NativeRustcVm (Region InRange NoWrap Apart SameOutside Mapped EWAt WordAt)
open NativeRustcVm.Transcript hiding rowsBytes
open NativeVm.Model NativeVm.Math.Keccak
open NativeRustcVm.KeccakGkr (rowsBytes)

set_option linter.concreteInstances false

@[expose] public section

abbrev cell (m : MachineData) (i : Nat) : BitVec 64 := off (committedA m) (24 * i)
abbrev bitReg (second : Bool) : Reg64 := if second then .rbx else .rcx
abbrev maskReg (second : Bool) : Reg64 := if second then .r15 else .rbx
abbrev prodReg (second : Bool) : Reg64 := if second then .rbx else .r15
/-- The middle limb's product: the second loop keeps its row cursor in `r13` and this in `r14`. -/
abbrev midReg (second : Bool) : Reg64 := if second then .r14 else .r13
abbrev curReg (second : Bool) : Reg64 := if second then .r13 else .r14
abbrev startOff (second : Bool) : Nat := if second then b30Offset else b23Offset
abbrev doneOff (second : Bool) : Nat := if second then b34Offset else b27Offset

structure BitSetup (b : Bool) (m d : MachineData) (start len : Nat) (scale : EW) : Prop where
  body : Body m d
  cursor : reg d (curReg b) = cell m start
  stop : frameWord m d 80 (cell m (start + len))
  lo : frameWord m d 72 scale.c0.toBitVec
  hi : frameWord m d 64 scale.c1.toBitVec
  top : frameWord m d 56 scale.c2.toBitVec

end

private def loadB : Bool → List Directive | false => b23 | true => b30
private def cellOf : Bool → SState | false => cellS | true => cellS2
private def mulB : Bool → Bool → List Directive
  | false, false => b24 | false, true => b25
  | true, false => b31 | true, true => b32
private abbrev mulOff (b last : Bool) : Nat := if b then (if last then b32Offset else b31Offset) else (if last then b25Offset else b24Offset)
private def storeB : Bool → List Directive | false => b26 | true => b33
private abbrev storeOff (b : Bool) : Nat := if b then b33Offset else b26Offset
private abbrev bitLabel (b : Bool) : Label := if b then label_19 else label_16
private abbrev maskS (b : Bool) : Sym := .bin .shl .W64 (.lit 1)
  (if b then .un .trunc .W32 (.reg .rbx) else .reg .rcx)
private abbrev nextS (b : Bool) : Sym := .bin .add .W64 (.reg (bitReg b)) (.lit 1)
private abbrev klab := NativeRustcVmX64.Vm.Kmul.entryLabel
private abbrev mulDst (b last : Bool) : Reg64 := if last then midReg b else prodReg b
private abbrev mulSrc (last : Bool) : Nat := if last then 64 else 72
public abbrev touched : List Nat := [0, 8, 16]

private theorem load_cert (b : Bool) :
    exec (loadB b) (cellOf b) = some (after (loadB b) (cellOf b), .call klab) := by
  cases b
  · exact e23.trans (by simp only [loadB, cellOf, after_eq e23])
  · exact e30.trans (by simp only [loadB, cellOf, after_eq e30])

private theorem mul_cert (b last : Bool) : exec (mulB b last) frameS = some (after (mulB b last) frameS, .call klab) := by
  cases b <;> cases last
  · exact e24.trans (by simp only [mulB, after_eq e24])
  · exact e25.trans (by simp only [mulB, after_eq e25])
  · exact e31.trans (by simp only [mulB, after_eq e31])
  · exact e32.trans (by simp only [mulB, after_eq e32])

private theorem store_cert (b : Bool) : exec (storeB b) (cellOf b) = some (after (storeB b) (cellOf b),
    .cond (.not (.cmp .eq .W64 (.ptr 1 24) (.load 0 88 8))) (bitLabel b)) := by
  cases b
  · exact e26.trans (by simp only [storeB, cellOf, after_eq e26]; rfl)
  · exact e33.trans (by simp only [storeB, cellOf, after_eq e33]; rfl)

private theorem load_ok (b : Bool) :
    let S := after (loadB b) (cellOf b)
    mid 0 S ∧ frameWrites S ∧ writesOnly S touched ∧
      S.reg .rdi = some (maskS b) ∧ S.reg .rsi = some (.load 0 80 8) ∧
      S.reg (maskReg b) = some (maskS b) ∧ S.reg (curReg b) = some (.ptr 1 0) ∧
      S.reg .rbp = some (.load 1 0 8) ∧ S.reg .r12 = some (.load 1 8 8) ∧
      winWord S 0 8 (nextS b) ∧ winWord S 0 16 (.load 1 16 8) := by
  cases b
  · dsimp only [loadB, cellOf]; rw [after_eq e23]; native_decide
  · dsimp only [loadB, cellOf]; rw [after_eq e30]; native_decide

private def preserved : List Reg64 := [.rbx, .rbp, .r12, .r13, .r14, .r15]

private theorem mem_preserved {r : Reg64} (hr : calleeSaved r = true) : r ∈ preserved := by
  cases r <;> first | contradiction | simp [preserved]

private theorem mul_ok (b last : Bool) :
    let S := after (mulB b last) frameS
    mid 0 S ∧ frameWrites S ∧ writesOnly S [0] ∧
      S.reg .rdi = some (.reg (maskReg b)) ∧ S.reg .rsi = some (.load 0 (mulSrc last) 8) ∧
      S.reg (mulDst b last) = some (.reg .rax) ∧
      ∀ r ∈ preserved, r ≠ mulDst b last → S.reg r = some (.reg r) := by
  cases b <;> cases last
  · dsimp only [mulB]; rw [after_eq e24]; native_decide
  · dsimp only [mulB]; rw [after_eq e25]; native_decide
  · dsimp only [mulB]; rw [after_eq e31]; native_decide
  · dsimp only [mulB]; rw [after_eq e32]; native_decide

private theorem store_ok (b : Bool) :
    let S := after (storeB b) (cellOf b)
    mid 8 S ∧ (∀ w ∈ S.mem, w.r = 1 ∧ w.off + w.n ≤ 24) ∧
      S.reg (curReg b) = some (.ptr 1 24) ∧ S.reg (bitReg b) = some (.load 0 8 8) ∧
      winWord S 1 0 (.bin .xor .W64 (.reg (prodReg b)) (.reg .rbp)) ∧
      winWord S 1 8 (.bin .xor .W64 (.reg (midReg b)) (.reg .r12)) ∧
      winWord S 1 16 (.bin .xor .W64 (.reg .rax) (.load 0 16 8)) := by
  cases b
  · dsimp only [storeB, cellOf]; rw [after_eq e26]; native_decide
  · dsimp only [storeB, cellOf]; rw [after_eq e33]; native_decide

private theorem scaled_bit (scale : EW) {n : Nat} (hn : n < 64) :
    EW.scale ((1 : UInt64) <<< n.toUInt64) scale = scale * EW.ofNat (2 ^ n) := by
  rw [← ofK_shift_eq_ofNat hn]
  have hz (x : UInt64) : kmul x 0 = 0 := by
    rw [kmul, show LeanVM.Parameters.K.ofLane 0 = 0 from rfl, mul_zero]
    rfl
  cases scale
  simp [EW.scale, EW.ofK, HMul.hMul, Mul.mul, EW.mul, kmul_comm, hz]

private theorem mask_value : ∀ b : Bool, ∀ n < 64,
    BinOp.apply .shl .W64 1#64 (if b then UnOp.apply .trunc .W32 (BitVec.ofNat 64 n) else BitVec.ofNat 64 n) =
      ((1 : UInt64) <<< n.toUInt64).toBitVec := by native_decide

private theorem prefix_update (row : Array EW) {start outBit j i : Nat} (scale : EW) (hi : i < row.size) :
    (windowPrefix row start outBit (j + 1) scale).getD i 0 =
      if i = start + j then (windowPrefix row start outBit j scale).getD i 0 + scale * EW.ofNat (2 ^ (outBit + j))
      else (windowPrefix row start outBit j scale).getD i 0 := by
  rw [windowPrefix_succ]
  by_cases h : i = start + j
  · subst i
    rw [← windowPrefix_size row start outBit j scale] at hi
    simp [Array.getD_eq_getD_getElem?, Array.getElem_modify_self, hi]
  · simp [Array.getD_eq_getD_getElem?, Array.getElem?_modify, h, Ne.symm h]

section

variable [Labels] {a : Region} {s : TState} {inst rho : Array EW} {first claim : KeccakClaimW}
  {m d d' : MachineData}

private theorem in_rows (h : PreOk a s inst first claim rho m) {q : BitVec 64}
    (hq : InRange (committedA m) 1536 q) : InRange (inputsA m) rowsBytes q := by
  rw [show committedA m = off (inputsA m) 1536 from (off_off ..).symm] at hq
  exact off_in (row_ok h).2 (by decide : 1536 + 1536 ≤ rowsBytes) hq

private theorem row_apart (h : PreOk a s inst first claim rho m) :
    Apart (committedA m) 1536 (stackBelow m N) (N + 8) := by
  have hw : rowR m ∈ openWrites m := by simp [openWrites]
  have hn : (inputsA m).toNat + 3072 ≤ 2 ^ 64 := (row_ok h).2
  have he : (committedA m).toNat = (inputsA m).toNat + 1536 := by
    rw [show committedA m = off (inputsA m) 1536 from (off_off ..).symm, toNat_off (by omega)]
  have hl : (inputsA m).toNat ≤ (committedA m).toNat := by rw [he]; omega
  have hu : (committedA m).toNat + 1536 ≤ (inputsA m).toNat + rowsBytes := by
    rw [he, show rowsBytes = 3072 from rfl, Nat.add_assoc]
  exact (Areas.apart_stack h.areas hw).mono hl hu (Nat.le_refl _) (Nat.le_refl _)

private theorem cell_wf (h : PreOk a s inst first claim rho m) (hb : Body m d)
    {i : Nat} (hi : i < 64) {ret : BitVec 64} : (frameEnv m d F [(cell m i, 24)] (fun _ ↦ 0) ret).WF := by
  have hcut : 24 * i + 24 ≤ 1536 := by omega
  have hn : (committedA m).toNat + 1536 ≤ 2 ^ 64 := row_noWrap h
  have hc : Mapped m.dmem (committedA m) 1536 := by
    rw [show committedA m = off (inputsA m) 1536 from (off_off ..).symm]
    exact mapped_off (row_ok h).1 (by decide : 1536 + 1536 ≤ rowsBytes)
  refine frame_wf ⟨Mapped.keeps (frame_mapped h.stack (by native_decide)) hb.fr.kept, frame_noWrap h.stack (by native_decide)⟩
    ?_ (List.pairwise_pair.mpr ?_)
  · intro p hp
    rw [List.mem_singleton] at hp
    subst p
    exact ⟨Mapped.keeps (mapped_off hc hcut) hb.fr.kept, (row_noWrap h).sub hcut⟩
  · have ha := (NativeRustcVmX64.Transcript.apart_frame (row_apart h) h.stack.1 (by decide : F ≤ N)).symm
    have he := toNat_off (b := committedA m) (j := 24 * i) (by omega)
    exact ha.mono_right (by rw [he]; omega) (by rw [he]; omega)

private theorem cell_match (b : Bool) (hb : Body m d) {i : Nat} {ret : BitVec 64}
    (hp : reg d (curReg b) = cell m i) : Match (frameEnv m d F [(cell m i, 24)] (fun _ ↦ 0) ret) (cellOf b) d := by
  cases b <;>
    exact match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hb.fr.rsp_eval, known_ptr rfl hp, trivial⟩ trivial trivial trivial

private theorem cell_keep (h : PreOk a s inst first claim rho m) {f : Nat → EW}
    (hr : ElemsAt d.dmem (committedA m) f 64) (hs : SameOutside d.dmem d'.dmem (StackChanged m touched)) :
    ElemsAt d'.dmem (committedA m) f 64 := by
  refine hr.keep hs (fun q hq hS ↦ ?_) (row_noWrap h)
  exact (row_apart h).not_inRange (row_noWrap h) (noWrap_stackBelow h.stack) hq
    (outside_stack h (by decide : ∀ i ∈ touched, i + 8 ≤ F) hS)

private theorem word_keep (h : PreOk a s inst first claim rho m)
    (hs : SameOutside d.dmem d'.dmem (StackChanged m [0])) {o : Nat} (ho : o + 16 ≤ F + 8) {v : BitVec 64}
    (hw : frameWord m d o v) : frameWord m d' o v :=
  keep_word h (hs.mono fun _ ↦ Or.inr) (by native_decide) ho (by simp) hw

end

section

variable [Host] {k : Nat} {a : Region} {s : TState} {inst rho : Array EW} {first claim : KeccakClaimW}
  {m : MachineData}

private theorem next_kmul (hp : Placed code k) (hmul : KmulSpec) (h : PreOk a s inst first claim rho m)
    (b last : Bool) {st : MachineState} (hc : st.pc = Host.addrOf (k + mulOff b last)) (hb : Body m st.data)
    {mask rhs : UInt64} (ha : reg st.data (maskReg b) = mask.toBitVec)
    (hw : frameWord m st.data (mulSrc last - 8) rhs.toBitVec) :
    Eventually (step1 Host.exe) (fun u ↦
      u.pc = Host.addrOf (k + (if last then storeOff b else mulOff b true)) ∧ Body m u.data ∧
      reg u.data .rax = (kmul mask rhs).toBitVec ∧ reg u.data (mulDst b last) = reg st.data .rax ∧
      (∀ r, calleeSaved r = true → r ≠ mulDst b last → reg u.data r = reg st.data r) ∧
      SameOutside st.data.dmem u.data.dmem (StackChanged m [0]) ∧ Kept st.data.dmem u.data.dmem) st := by
  let E := frameEnv m st.data F [] (fun _ ↦ 0) (Host.addrOf (k + mulOff b last + (mulB b last).length)).toBitVec
  have hwf : E.WF := frame_only_wf h.stack hb.fr.kept
  have hm : Match E frameS st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hb.fr.rsp_eval, trivial⟩ trivial trivial trivial
  have hblk : (mulB b last).IsInfixAt Host.prog (k + mulOff b last) := by
    cases b <;> cases last
    · exact infix_of b24_in_code (by change b24 ≠ []; simp [b24]) hp
    · exact infix_of b25_in_code (by change b25 ≠ []; simp [b25]) hp
    · exact infix_of b31_in_code (by change b31 ≠ []; simp [b31]) hp
    · exact infix_of b32_in_code (by change b32 ≠ []; simp [b32]) hp
  refine exec_at hblk (mul_cert b last) hwf (fun _ _ ↦ rfl) hc hm fun t ht hpt ↦ ?_
  obtain ⟨hmid, hfw, hwr, hdi, hsi, hdst, hkeep⟩ := mul_ok b last
  have hbt := hb.frameBlock h.stack hwf ht hmid hfw
  have harg1 : reg t.data .rdi = mask.toBitVec := (ht.regs _ _ hdi).trans ha
  have harg2 : reg t.data .rsi = rhs.toBitVec := (ht.regs _ _ hsi).trans (by cases last <;> exact load_frame hw)
  refine call_then hpt hmul (hbt.callStack h.stack (by native_decide)) fun u hu hsp ⟨hv, hs, hsv⟩ ↦ .done _ ?_
  rw [harg1, harg2, UInt64.ofBitVec_toBitVec, UInt64.ofBitVec_toBitVec] at hv
  have hnext : mulOff b last + (mulB b last).length = (if last then storeOff b else mulOff b true) := by
    cases b <;> cases last <;> native_decide
  have hd : calleeSaved (mulDst b last) = true := by cases b <;> cases last <;> native_decide
  exact ⟨by simpa only [Nat.add_assoc, hnext] using hu, call_body h hbt (by native_decide) hsv hsp hs, hv,
    (hsv.1 _ hd).trans (ht.regs _ _ hdst), fun r hr hn ↦ (hsv.1 r hr).trans (ht.regs _ _ (hkeep r (mem_preserved hr) hn)),
    (frame_stack_writes hwf ht hwr (by native_decide)).trans' (call_stack_writes h hbt (by native_decide) hs),
    kept_trans (ht.kept hwf) hsv.2⟩

private structure AtBit (b : Bool) (m d : MachineData) (row : Array EW) (start outBit len : Nat)
    (scale : EW) (j : Nat) : Prop where
  setup : BitSetup b m d (start + j) (len - j) scale
  bit : reg d (bitReg b) = BitVec.ofNat 64 (outBit + j)
  rowAt : ElemsAt d.dmem (committedA m) ((windowPrefix row start outBit j scale).getD · 0) 64

private theorem bit_step (hp : Placed code k) (hmul : KmulSpec) (h : PreOk a s inst first claim rho m)
    (b : Bool) {row : Array EW} {start outBit len : Nat} {scale : EW}
    (hrow : row.size = 64) (hf : start + len ≤ 64) (ht : outBit + len ≤ 64) {j : Nat} (hj : j < len)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + startOff b))
    (hi : AtBit b m st.data row start outBit len scale j) :
    Eventually (step1 Host.exe) (fun u ↦
      u.pc = Host.addrOf (k + if j + 1 = len then doneOff b else startOff b) ∧
      AtBit b m u.data row start outBit len scale (j + 1) ∧
      SameOutside st.data.dmem u.data.dmem (Changed m touched) ∧ Kept st.data.dmem u.data.dmem) st := by
  let i := start + j
  let old := (windowPrefix row start outBit j scale).getD i 0
  let mask : UInt64 := (1 : UInt64) <<< (outBit + j).toUInt64
  let prod := EW.scale mask scale
  have hi64 : i < 64 := by dsimp [i]; omega
  have hshift : outBit + j < 64 := by omega
  let E := frameEnv m st.data F [(cell m i, 24)] (fun _ ↦ 0)
    (Host.addrOf (k + startOff b + (loadB b).length)).toBitVec
  have hE : E.WF := cell_wf h hi.setup.body hi64
  have hblk : (loadB b).IsInfixAt Host.prog (k + startOff b) := by
    cases b
    · exact infix_of b23_in_code (by change b23 ≠ []; simp [b23]) hp
    · exact infix_of b30_in_code (by change b30 ≠ []; simp [b30]) hp
  refine exec_at hblk (load_cert b) hE (fun _ _ ↦ rfl) hpc (cell_match b hi.setup.body hi.setup.cursor)
    fun t hm hpt ↦ ?_
  obtain ⟨hmid, hfw, hwr, hdi, hsi, hmask, hptr, hlo, hhi, hbit, htop⟩ := load_ok b
  have hbt := hi.setup.body.frameBlock h.stack hE hm hmid hfw
  have hv' : (maskS b).eval E = mask.toBitVec := by
    cases b
    · exact (congrArg (BinOp.apply .shl .W64 1#64) hi.bit).trans (mask_value false _ hshift)
    · exact (congrArg (fun z ↦ BinOp.apply .shl .W64 1#64 (UnOp.apply .trunc .W32 z)) hi.bit).trans (mask_value true _ hshift)
  have hR : reg t.data (curReg b) = cell m i := (hm.regs _ _ hptr).trans (eval_ptr (i := 1) rfl)
  obtain ⟨ho0, ho1, ho2⟩ := NativeRustcVm.ewAt_iff.mp (hi.rowAt i hi64)
  have hL : reg t.data .rbp = old.c0.toBitVec := (hm.regs _ _ hlo).trans
    (load_ofMachine (r := 1) (o := 0) (b := cell m i) rfl (by simpa only [off_zero] using ho0))
  have hH : reg t.data .r12 = old.c1.toBitVec := (hm.regs _ _ hhi).trans
    (load_ofMachine (r := 1) (o := 8) (b := cell m i) rfl ho1)
  have hT : frameWord m t.data 8 old.c2.toBitVec := by
    have hh := wordAt_write hm (r := 0) (o := 16) rfl (by native_decide) htop
    change frameWord m t.data 8 (E.load 1 16 8) at hh
    rw [show E.load 1 16 8 = old.c2.toBitVec from load_ofMachine (r := 1) (o := 16) (b := cell m i) rfl ho2] at hh
    exact hh
  have hB : frameWord m t.data 0 (BitVec.ofNat 64 (outBit + (j + 1))) := by
    have hh := wordAt_write hm (r := 0) (o := 8) rfl (by native_decide) hbit
    have hx : (nextS b).eval E = BitVec.ofNat 64 (outBit + (j + 1)) := by
      change reg st.data (bitReg b) + 1#64 = _
      rw [hi.bit, add_ofNat', Nat.add_assoc]
    rwa [hx] at hh
  refine call_then hpt hmul (hbt.callStack h.stack (by native_decide)) fun u hpu hsp ⟨hk0, hs, hsv⟩ ↦ ?_
  rw [show reg t.data .rdi = mask.toBitVec from (hm.regs _ _ hdi).trans hv',
    show reg t.data .rsi = scale.c0.toBitVec from (hm.regs _ _ hsi).trans (load_frame hi.setup.lo),
    UInt64.ofBitVec_toBitVec, UInt64.ofBitVec_toBitVec] at hk0
  have hu := call_body h hbt (by native_decide) hsv hsp hs
  have hs0 := (frame_stack_writes hE hm hwr (by native_decide)).trans' (call_stack_writes h hbt (by native_decide) hs)
  have hk := kept_trans (hm.kept hE) hsv.2
  have hstop : frameWord m u.data 80 (cell m (start + len)) := by
    have he : start + j + (len - j) = start + len := by omega
    simpa only [he] using keep_word h (hs0.mono fun _ ↦ Or.inr) (by native_decide) (by native_decide) (by native_decide) hi.setup.stop
  have hU1 := keep_word h (hs0.mono fun _ ↦ Or.inr) (by native_decide) (by native_decide) (by native_decide) hi.setup.hi
  have hU2 := keep_word h (hs0.mono fun _ ↦ Or.inr) (by native_decide) (by native_decide) (by native_decide) hi.setup.top
  have hsCall := call_stack_writes h (W := [0]) hbt (by native_decide) hs
  have htU := word_keep h hsCall (by native_decide) hT
  have hbU := word_keep h hsCall (by native_decide) hB
  have hMask := (hsv.1 (maskReg b) (by cases b <;> native_decide)).trans ((hm.regs _ _ hmask).trans hv')
  have hnext : startOff b + (loadB b).length = mulOff b false := by cases b <;> native_decide
  refine (next_kmul hp hmul h b false (by simpa only [Nat.add_assoc, hnext] using hpu) hu hMask hU1).bind
    fun v ⟨hpv, hbv, hk1, hvprod, hvreg, hvs, hvk⟩ ↦ ?_
  have hvMask : reg v.data (maskReg b) = mask.toBitVec := by
    rw [hvreg _ (by cases b <;> native_decide) (by cases b <;> native_decide)]; exact hMask
  refine (next_kmul hp hmul h b true hpv hbv hvMask (word_keep h hvs (by native_decide) hU2)).bind
    fun w ⟨hpw, hbw, hk2, hwprod, hwreg, hws, hwk⟩ ↦ ?_
  have keepR (r : Reg64) (hr : calleeSaved r = true) (h1 : r ≠ mulDst b false) (h2 : r ≠ mulDst b true) :
      reg w.data r = reg t.data r := (hwreg _ hr h2).trans ((hvreg _ hr h1).trans (hsv.1 _ hr))
  have hwp : reg w.data (curReg b) = cell m i := (keepR _ (by cases b <;> rfl) (by cases b <;> native_decide) (by cases b <;> native_decide)).trans hR
  have hw0 : reg w.data (prodReg b) = (kmul mask scale.c0).toBitVec :=
    (hwreg _ (by cases b <;> native_decide) (by cases b <;> native_decide)).trans (hvprod.trans hk0)
  have hw1 : reg w.data (midReg b) = (kmul mask scale.c1).toBitVec := hwprod.trans hk1
  have hwL := (keepR .rbp rfl (by cases b <;> native_decide) (by cases b <;> native_decide)).trans hL
  have hwH := (keepR .r12 rfl (by cases b <;> native_decide) (by cases b <;> native_decide)).trans hH
  have hvws := hvs.trans' hws
  have hwT := word_keep h hvws (by native_decide) htU
  have hwB := word_keep h hvws (by native_decide) hbU
  have hwStop := word_keep h hvws (by native_decide) hstop
  have hsAll : SameOutside st.data.dmem w.data.dmem (StackChanged m touched) :=
    hs0.trans' (hvws.mono fun _ hh ↦ hh.elim (fun ⟨p, hp, hq⟩ ↦ Or.inl
      ⟨p, List.mem_cons.mpr (Or.inl (List.mem_singleton.mp hp)), hq⟩) Or.inr)
  let W := frameEnv m w.data F [(cell m i, 24)] (fun _ ↦ 0) 0
  have hW : W.WF := cell_wf h hbw hi64
  have hstore : (storeB b).IsInfixAt Host.prog (k + storeOff b) := by
    cases b
    · exact infix_of b26_in_code (by change b26 ≠ []; simp [b26]) hp
    · exact infix_of b33_in_code (by change b33 ≠ []; simp [b33]) hp
  refine exec_at hstore (store_cert b) hW (fun _ h ↦ False.elim (by cases h)) hpw (cell_match b hbw hwp)
    fun q hq hpq ↦ ?_
  obtain ⟨hmid', hwr', hc', hbit', hsL, hsH, hsT⟩ := store_ok b
  have hn := row_noWrap h
  have hbound : 24 * i + 24 ≤ 1536 := by omega
  have hwrite {p : BitVec 64} (hh : Written W (after (storeB b) (cellOf b)) p) : InRange (cell m i) 24 p :=
    inRange_of_touch (hn.sub hbound) (touch_of_written hW (r := 1) (lo := 0) rfl (by native_decide)
      (fun p hp ↦ ⟨(hwr' p hp).1, Nat.zero_le _, (hwr' p hp).2⟩) hh)
  have hqs : SameOutside w.data.dmem q.data.dmem (InRange (cell m i) 24) :=
    fun p hp ↦ hq.get?_mem0 hW (fun hh ↦ hp (hwrite hh))
  have hqB := hbw.block h.stack hW hq hmid' fun p hh ↦
    ⟨rowR m, List.mem_cons_of_mem _ (by simp [openWrites]), in_rows h (off_in hn hbound (hwrite hh))⟩
  have hsum : EWAt q.data.dmem (cell m i) (old + prod) := by
    have he := KeccakGkr.Match.ewAt_write hq (r := 1) (o := 0) (b := cell m i) (sz := 24) rfl (by native_decide) hsL hsH hsT
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64] at he
    change EWAt q.data.dmem (off (cell m i) 0)
      (ewArg (reg w.data (prodReg b) ^^^ reg w.data .rbp) (reg w.data (midReg b) ^^^ reg w.data .r12)
        (reg w.data .rax ^^^ W.load 0 16 8)) at he
    rw [off_zero, hw0, hwL, hw1, hwH, hk2, show W.load 0 16 8 = _ from load_frame hwT] at he
    change EWAt q.data.dmem (cell m i) (prod + old) at he
    have heq : prod + old = old + prod := by
      change EW.mk _ _ _ = EW.mk _ _ _
      rw [EW.mk.injEq]
      exact ⟨UInt64.xor_comm _ _, UInt64.xor_comm _ _, UInt64.xor_comm _ _⟩
    rwa [heq] at he
  have hrow' : ElemsAt q.data.dmem (committedA m) ((windowPrefix row start outBit (j + 1) scale).getD · 0) 64 := by
    have hupdate := (cell_keep h hi.rowAt hsAll).update hn hi64 hqs hsum
    intro x hx
    change EWAt q.data.dmem (cell m x) ((windowPrefix row start outBit (j + 1) scale).getD x 0)
    rw [prefix_update row scale (by omega : x < row.size)]
    by_cases hxi : x = start + j
    · subst x
      simpa only [i, old, prod, mask, ite_true, scaled_bit scale hshift] using hupdate i hi64
    · simpa only [i, hxi, ite_false] using hupdate x hx
  have hcNext : cell m i + 24#64 = cell m (start + (j + 1)) := by
    change off (committedA m) (24 * i) + BitVec.ofNat 64 24 = _
    rw [off_add, show 24 * i + 24 = 24 * (start + (j + 1)) by dsimp [i]; omega]
  have hpc' : q.pc = if !(cell m (start + (j + 1)) == cell m (start + len)) then
      Host.addrOf (k + startOff b) else Host.addrOf (k + doneOff b) := by
    have hbase : W.base 1 = cell m i := rfl
    have hst : W.load 0 88 8 = cell m (start + len) := load_frame hwStop
    have hlabel : Labels.label (bitLabel b) = Host.addrOf (k + startOff b) := by
      cases b
      · exact label_of_infix hp b23_in_code rfl
      · exact label_of_infix hp b30_in_code rfl
    have haf : storeOff b + (storeB b).length = doneOff b := by cases b <;> native_decide
    simp only [PcOk, SBool.eval, CmpOp.apply, low_W64, Sym.eval, hbase, hst, hlabel, Nat.add_assoc, haf] at hpq
    rwa [show BitVec.ofInt 64 24 = 24#64 from rfl, hcNext] at hpq
  have hstable : SameOutside st.data.dmem q.data.dmem (Changed m touched) :=
    (hsAll.mono fun _ ↦ Or.inr).trans' (hqs.mono fun _ hh ↦ Or.inl (off_in hn hbound hh))
  have hkw {o : Nat} {v : BitVec 64} (ho : o + 16 ≤ F + 8)
      (hm : ∀ p ∈ touched, p + 8 ≤ o + 8 ∨ o + 16 ≤ p) (hw : frameWord m st.data o v) :=
    keep_word h hstable (by native_decide) ho hm hw
  refine .done _ ⟨?_, ⟨⟨hqB, (hq.regs _ _ hc').trans hcNext, ?_,
      hkw (by native_decide) (by native_decide) hi.setup.lo, hkw (by native_decide) (by native_decide) hi.setup.hi,
      hkw (by native_decide) (by native_decide) hi.setup.top⟩, (hq.regs _ _ hbit').trans (load_frame hwB), hrow'⟩,
    hstable, kept_trans hk (kept_trans hvk (kept_trans hwk (hq.kept hW)))⟩
  · rw [hpc']
    by_cases hh : j + 1 = len
    · simp [hh]
    · have hne : cell m (start + (j + 1)) ≠ cell m (start + len) := by
        intro he
        have he' : BitVec.ofNat 64 (24 * (start + (j + 1))) = BitVec.ofNat 64 (24 * (start + len)) := by
          apply (BitVec.add_left_inj (committedA m)).mp
          rw [BitVec.add_comm _ (committedA m), BitVec.add_comm _ (committedA m)]
          exact he
        have hx := congrArg BitVec.toNat he'
        rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)] at hx
        omega
      simp [hh, hne]
  · have he : start + (j + 1) + (len - (j + 1)) = start + j + (len - j) := by omega
    rw [he]
    exact hkw (by native_decide) (by native_decide) hi.setup.stop

public section

/-- Apply one nonempty window, stopping exactly at the compiler's end pointer. -/
theorem inner_run (hp : Placed code k) (hmul : KmulSpec) (h : PreOk a s inst first claim rho m)
    (b : Bool) (row : Array EW) (start outBit len : Nat) (scale : EW)
    (hrow : row.size = 64) (hlen : 0 < len) (hfrom : start + len ≤ 64) (hto : outBit + len ≤ 64)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + startOff b))
    (hsetup : BitSetup b m st.data start len scale) (hbit : reg st.data (bitReg b) = BitVec.ofNat 64 outBit)
    (hrowAt : ElemsAt st.data.dmem (committedA m) (row.getD · 0) 64) :
    Eventually (step1 Host.exe) (fun u ↦ u.pc = Host.addrOf (k + doneOff b) ∧ Body m u.data ∧
      ElemsAt u.data.dmem (committedA m) ((windowPrefix row start outBit len scale).getD · 0) 64 ∧
      SameOutside st.data.dmem u.data.dmem (Changed m touched) ∧ Kept st.data.dmem u.data.dmem) st := by
  let goal (st u : MachineState) := u.pc = Host.addrOf (k + doneOff b) ∧ Body m u.data ∧
    ElemsAt u.data.dmem (committedA m) ((windowPrefix row start outBit len scale).getD · 0) 64 ∧
    SameOutside st.data.dmem u.data.dmem (Changed m touched) ∧ Kept st.data.dmem u.data.dmem
  let rec run (j : Nat) (hj : j < len) (st : MachineState)
      (hpc : st.pc = Host.addrOf (k + startOff b)) (hi : AtBit b m st.data row start outBit len scale j) :
      Eventually (step1 Host.exe) (goal st) st := by
    refine (bit_step hp hmul h b hrow hfrom hto hj hpc hi).bind fun u ⟨hpc', hi', hso, hk⟩ ↦ ?_
    by_cases hdone : j + 1 = len
    · exact .done _ ⟨by simpa only [hdone, ite_true] using hpc', hi'.setup.body, hdone ▸ hi'.rowAt, hso, hk⟩
    · have hpc'' : u.pc = Host.addrOf (k + startOff b) := by simpa only [hdone, ite_false] using hpc'
      exact (run (j + 1) (by omega) u hpc'' hi').mono fun v ⟨hpcv, hbv, hrv, hsv, hkv⟩ ↦
        ⟨hpcv, hbv, hrv, hso.trans' hsv, kept_trans hk hkv⟩
    termination_by len - j
  exact run 0 hlen st hpc ⟨hsetup, hbit, hrowAt⟩

end
end

end NativeRustcVmX64.KeccakGkr.KeccakOpen.Windows
