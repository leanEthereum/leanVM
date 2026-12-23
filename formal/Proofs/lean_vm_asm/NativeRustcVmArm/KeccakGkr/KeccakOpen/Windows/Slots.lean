module

public import NativeRustcVmArm.KeccakGkr.KeccakOpen.Windows.Front
public import NativeRustcVmArm.KeccakGkr.KeccakOpen.Windows.Bits
public meta import NativeRustcVmArm.KeccakGkr.KeccakOpen.Windows.Front

namespace NativeRustcVmArm.KeccakGkr.KeccakOpen.Windows

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Arrays NativeRustcVmArm.Sumcheck
open NativeRustcVmArm.Vm.KeccakOpen NativeVm.Math.Keccak LeanVM.Protocol.Verifier
open NativeRustcVm (Region WordAt EWAt EWsAt addr_add_add addr_add_zero)
open NativeRustcVm.KeccakGkr (off)

@[expose] public section

structure WindowSave [Labels] (m : MachineData) (gamma : EW) (iw : Array EW) (v : Nat)
    (st : MachineData) : Prop where
  record : WordAt st.dmem (loc m 80) (UInt64.ofBitVec (recordAddr v))
  next : WordAt st.dmem (loc m 104) (v + 1).toUInt64
  product : EWAt st.dmem (loc m 304) (gamma * iw.getD v 0)

/-- Bytes in the 8-byte frame words at offsets `os`. -/
def InWords (m : MachineData) (os : List Nat) (q : BitVec 64) : Prop :=
  ∃ o ∈ os, InRange (loc m o) 8 q

end

set_option Elab.async false

sym_block slot21 := exec b21 recordFrameS
sym_block slot22 := exec b22 bodyS
sym_block slot28 := exec b28 savedRecordS
sym_block slot29 := exec b29 bodyS

public section

variable [Host] {a : Region} {s t : TState} {inst iw slots inputs row p sl : Array EW}
  {first claim : KeccakClaimW} {m : MachineData} {k : Nat} {gamma value : EW} {v : Nat}

theorem WindowSave.keep_bits {st st' : MachineData} (h : KeccakOpenPre a s inst first claim iw m)
    (hs : SameOutside st.dmem st'.dmem (BitWrites m)) (hh : WindowSave m gamma iw v st) :
    WindowSave m gamma iw v st' :=
  ⟨word_keep_bits h (by native_decide) hh.record hs, word_keep_bits h (by native_decide) hh.next hs,
    NativeRustcVm.BytesAt.of_sameOutside hh.product hs fun i hi ↦ by
      rw [NativeRustcVm.length_ewBytes] at hi
      exact word_not_bits h (by omega)⟩

/-- The frame words a block writes, each inside one of the words at `os`. -/
private theorem written_words (h : KeccakOpenPre a s inst first claim iw m) {env : Env}
    {T : SState} (hb : env.regions[0]? = some (fbA m, 448)) {os : List Nat}
    (hos : ∀ o ∈ os, o + 8 ≤ 448) (hS : ∀ w ∈ T.mem, w.r = 0 ∧ ∃ o ∈ os, o ≤ w.off ∧ w.off + w.n ≤ o + 8)
    {q : BitVec 64} (hq : Written env T q) : InWords m os q := by
  obtain ⟨w, hw, b', sz', hb', h1, h2⟩ := hq
  obtain ⟨hr, o, ho, hlo, hhi⟩ := hS w hw
  rw [hr, hb] at hb'
  cases hb'
  have hn : (fbA m).toNat + 448 ≤ 2 ^ 64 := (frame_ok h.1 frame_le).2.1
  have h8 := hos o ho
  have e : (fbA m + BitVec.ofNat 64 o).toNat = (fbA m).toNat + o := toNat_add_ofNat' (by omega)
  exact ⟨o, ho, (NativeRustcVm.inRange_iff (show (fbA m + BitVec.ofNat 64 o).toNat + 8 ≤ 2 ^ 64 by
    omega)).mpr ⟨by omega, by omega⟩⟩

omit [Host] in
private theorem inWords_local {os : List Nat} (hos : ∀ o ∈ os, o ∈ [80, 104, 120, 144])
    {q : BitVec 64} (h : InWords m os q) : WordLocal m q := by
  obtain ⟨o, ho, hq⟩ := h
  have h' := hos o ho
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h'
  rcases h' with rfl | rfl | rfl | rfl
  · exact .inl hq
  · exact .inr (.inl hq)
  · exact .inr (.inr (.inl hq))
  · exact .inr (.inr (.inr (.inl hq)))

omit [Host] in
/-- Frame bytes apart from the words at `os` and from a callee's stack are unchanged. -/
private theorem keep_words {st st' : MachineData} {bs : List UInt8} {o : Nat} {os : List Nat}
    (hw : NativeRustcVm.BytesAt st.dmem (loc m o) bs) (ho : o + bs.length ≤ 448)
    (hos : ∀ o' ∈ os, o' + 8 ≤ 448 ∧ (o + bs.length ≤ o' ∨ o' + 8 ≤ o))
    (hs : SameOutside st.dmem st'.dmem (fun q ↦ InRange (mulBase m) ewMulStack q ∨ InWords m os q)) :
    NativeRustcVm.BytesAt st'.dmem (loc m o) bs := by
  refine NativeRustcVm.BytesAt.of_sameOutside hw hs fun i hi hh ↦ ?_
  rw [show loc m o + BitVec.ofNat 64 i = loc m (o + i) from addr_add_add ..] at hh
  rcases hh with hh | ⟨o', ho', hh⟩
  · unfold mulBase loc at hh
    exact not_inRange_below (by unfold ewMulStack; omega) hh
  · have := hos o' ho'
    exact not_inRange_off (by omega) (by omega) (by omega) hh

omit [Host] in
private theorem keep_local {st st' : MachineData} {bs : List UInt8} {o o' n : Nat}
    (hw : NativeRustcVm.BytesAt st.dmem (loc m o) bs) (ho : o + bs.length ≤ 448)
    (hf : o' + n ≤ 448) (hap : o + bs.length ≤ o' ∨ o' + n ≤ o)
    (hs : SameOutside st.dmem st'.dmem (fun q ↦ InRange (mulBase m) ewMulStack q ∨ InRange (loc m o') n q)) :
    NativeRustcVm.BytesAt st'.dmem (loc m o) bs := by
  refine NativeRustcVm.BytesAt.of_sameOutside hw hs fun i hi hh ↦ ?_
  rw [show loc m o + BitVec.ofNat 64 i = loc m (o + i) from addr_add_add ..] at hh
  rcases hh with hh | hh
  · unfold mulBase loc at hh
    exact not_inRange_below (by unfold ewMulStack; omega) hh
  · exact not_inRange_off (by omega) (by omega) (by omega) hh

private theorem after_slot_mul (_h : KeccakOpenPre a s inst first claim iw m)
    {st st' : MachineData} (hb : Body m st) (hx : st.regs.X0.toBitVec = loc m 176)
    (hs : EWMulPost st st') {o : Nat} {x : UInt64} (hw : WordAt st.dmem (loc m o) x)
    (ho : o + 8 ≤ 176) : WordAt st'.dmem (loc m o) x := by
  have hw' : SameOutside st.dmem st'.dmem (fun q ↦ InRange (mulBase m) ewMulStack q ∨ InRange (loc m 176) 24 q) := by
    have hh := hs.2.1
    rw [hx] at hh
    unfold Changes stackBelow at hh
    rw [hb.sp] at hh
    exact NativeRustcVm.SameOutside.mono hh (fun _ hq ↦ hq.symm)
  exact keep_local hw (by rw [NativeRustcVm.length_wordBytes]; omega) (by native_decide)
    (by rw [NativeRustcVm.length_wordBytes]; omega) hw'

private theorem save_after_mul (h : KeccakOpenPre a s inst first claim iw m)
    {st st' : MachineData} (hb : Body m st) (hx : st.regs.X0.toBitVec = loc m 176)
    (hs : EWMulPost st st') (H : WindowSave m gamma iw v st) :
    WindowSave m gamma iw v st' := by
  have hw : SameOutside st.dmem st'.dmem (fun q ↦ InRange (mulBase m) ewMulStack q ∨ InRange (loc m 176) 24 q) := by
    have hh := hs.2.1
    rw [hx] at hh
    unfold Changes stackBelow at hh
    rw [hb.sp] at hh
    exact NativeRustcVm.SameOutside.mono hh (fun _ hq ↦ hq.symm)
  exact ⟨after_slot_mul h hb hx hs H.record (by native_decide), after_slot_mul h hb hx hs H.next (by native_decide),
    keep_local H.product (by rw [NativeRustcVm.length_ewBytes]; native_decide) (by native_decide)
      (by rw [NativeRustcVm.length_ewBytes]; native_decide) hw⟩

private theorem mul_pre (h : KeccakOpenPre a s inst first claim iw m) {st : MachineData} (hb : Body m st)
    {i : Nat} (hi : i < 64) (hx0 : st.regs.X0.toBitVec = loc m 176)
    (hx1 : st.regs.X1.toBitVec = loc m 304) (hx2 : st.regs.X2.toBitVec = off (eqA m) (24 * i)) :
    EWMulPre st := by
  have r := mem_eq (m0 := m)
  obtain ⟨h0, h0'⟩ := local_mul_ok h hb (o := 176) (by native_decide)
  obtain ⟨h1, h1'⟩ := local_mul_ok h hb (o := 304) (by native_decide)
  obtain ⟨h2, h2'⟩ := external_mul_ok h hb (Areas.ok (pre_areas h) (.inl r))
    (Areas.apart_stack (pre_areas h) r) (o := 24 * i) (show 24 * i + 24 ≤ 1536 by omega)
  unfold EWMulPre
  rw [hx0, hx1, hx2]
  exact ⟨hb.stackOk h.1 (by native_decide) (by native_decide), h0, h0', h1, h1', h2, h2'⟩

omit [Host] in
private theorem pos176 {q : BitVec 64} (h : InRange (loc m 176) 24 q) : WordLocal m q :=
  .inr (.inr (.inr (.inr (.inl h))))

private theorem save_after_words {st st' : MachineData} {os : List Nat} (H : WindowSave m gamma iw v st)
    (hos : ∀ o ∈ os, 112 ≤ o ∧ o + 8 ≤ 304)
    (hh : SameOutside st.dmem st'.dmem (InWords m os)) : WindowSave m gamma iw v st' := by
  have hw : SameOutside st.dmem st'.dmem (fun q ↦ InRange (mulBase m) ewMulStack q ∨ InWords m os q) :=
    NativeRustcVm.SameOutside.mono hh (fun _ z ↦ .inr z)
  have hk {o : Nat} {bs : List UInt8} (hb : NativeRustcVm.BytesAt st.dmem (loc m o) bs)
      (hl : o + bs.length ≤ 112 ∨ 304 ≤ o ∧ o + bs.length ≤ 448) :
      NativeRustcVm.BytesAt st'.dmem (loc m o) bs :=
    keep_words hb (by omega) (fun o' ho' ↦ by have := hos o' ho'; omega) hw
  exact ⟨hk H.record (by rw [NativeRustcVm.length_wordBytes]; native_decide),
    hk H.next (by rw [NativeRustcVm.length_wordBytes]; native_decide),
    hk H.product (by rw [NativeRustcVm.length_ewBytes]; native_decide)⟩

private theorem block_effect (h : KeccakOpenPre a s inst first claim iw m)
    {st st' : MachineData} {env : Env} {S T : SState} (hm : Match env S st) (hm' : Match env T st')
    (hwf : env.WF) (hd : env.mem0 = st.dmem) (hb : Body m st) (hk : keepsRegs S T [] = true)
    {R : BitVec 64 → Prop} (hw : ∀ q, Written env T q → R q) (hl : ∀ q, R q → WordLocal m q) :
    Body m st' ∧ Kept st.dmem st'.dmem ∧ SameOutside st.dmem st'.dmem R := by
  have hr := local_setup h hb hm hm' hwf hd hk (fun q hq ↦ hl q (hw q hq)) (fun _ ↦ wordLoc_local)
  exact ⟨hr.1, hr.2.1, hd ▸ NativeRustcVm.SameOutside.mono (hm'.sameOutside hwf) hw⟩

private theorem carryFixed (h : KeccakOpenPre a s inst first claim iw m)
    (hiw : iw.size = 27) (hs : slots.size = 64) (hin : inputs.size = 64)
    {u w : MachineData} (F : Fixed a m t p sl gamma value iw slots inputs u)
    (hb : Body m w) (hk : Kept u.dmem w.dmem) (hw : SameOutside u.dmem w.dmem (SetupWrites m)) :
    Fixed a m t p sl gamma value iw slots inputs w :=
  F.advance h (hiw.trans wordCount.symm) hs hin hb hk (NativeRustcVm.SameOutside.mono hw (fun _ ↦ setup_writes_word))

theorem first_slot_run (hp : Placed code k) (h : KeccakOpenPre a s inst first claim iw m) (hmul : MulSpec)
    (hiw : iw.size = 27) (hslots : slots.size = 64) (hinputs : inputs.size = 64) (hrow : row.size = 64)
    (hv : v < 27) {st : MachineState} (hpc : st.pc = Host.addrOf (k + b21Offset))
    (I : FirstFactor a m t p sl gamma value iw slots inputs row v st.data)
    (h8 : st.data.regs.X8.toBitVec = BitVec.ofNat 64 (firstWin v).fromBit)
    (h20 : st.data.regs.X20.toBitVec = BitVec.ofNat 64 (firstWin v).len) :
    Eventually (step1 Host.exe) (fun u ↦ u.pc = Host.addrOf (k + b23Offset) ∧
      Fixed a m t p sl gamma value iw slots inputs u.data ∧ WindowSave m gamma iw v u.data ∧
      WordAt u.data.dmem (loc m 120) v.toUInt64 ∧
      BitInv .first m row (firstWin v) (scale gamma iw slots v (firstWin v)) 0 u.data) st := by
  let env := Env.ofMachine st.data [(fbA m, 448), (recordAddr v, 64)]
  have W := first_fits hv
  have hwf := record_frame_wf h I.fixed.body hv
  have record := (record_ok h I.fixed.body hv).2
  obtain ⟨rs, _, _, rt⟩ := record_first hv record
  have hm : Match env recordFrameS st.data := match_ofMachine
    ⟨rfl, fun _ ↦ frame_aligned h.1 frame_le rfl, rfl, nofun, trivial⟩
    (by rw [I.fixed.body.sp]; simp [Sym.eval])
    ⟨by change st.data.regs.X19.toBitVec = recordAddr v + 0#64
        simpa only [BitVec.add_zero] using I.record, trivial⟩
      trivial trivial trivial
  refine exec_at (b21_in_code.trans hp.1 (by simp [b21])) slot21 hwf hpc hm fun u hu hpu ↦ ?_
  have hw : ∀ q, Written env (after b21 recordFrameS) q → InWords m [80, 104, 120] q :=
    fun _ ↦ written_words h rfl (by native_decide) (by native_decide)
  have hw' : ∀ q, Written env _ q → InWords m [80, 104, 120] q := after_eq slot21 ▸ hw
  obtain ⟨bu, ku, su⟩ := block_effect h hm hu hwf rfl I.fixed.body (by native_decide) hw'
    (fun _ ↦ inWords_local (by native_decide))
  let slot := (firstWin v).slot
  have fU := carryFixed h hiw hslots hinputs I.fixed bu ku
    (NativeRustcVm.SameOutside.mono su (fun _ hh ↦ Or.inr (inWords_local (by native_decide) hh)))
  have pU : EWAt u.data.dmem (loc m 304) (gamma * iw.getD v 0) :=
    keep_words I.product (by rw [NativeRustcVm.length_ewBytes]; native_decide)
      (by rw [NativeRustcVm.length_ewBytes]; native_decide)
      (NativeRustcVm.SameOutside.mono su (fun _ hh ↦ .inr hh))
  have hx0 : u.data.regs.X0.toBitVec = loc m 176 := (hu.regs .X0 (.ptr 0 176) rfl).trans rfl
  have hx1 : u.data.regs.X1.toBitVec = loc m 304 := (hu.regs .X1 (.ptr 0 304) rfl).trans rfl
  have hx2 : u.data.regs.X2.toBitVec = off (eqA m) (24 * slot) := by
    have ls : env.load 1 0 8 = BitVec.ofNat 64 slot := load_word (by
      change WordAt st.data.dmem (recordAddr v + 0#64) (firstWin v).slot.toUInt64
      rw [BitVec.add_zero]
      exact rs)
    rw [show u.data.regs.X2.toBitVec = _ from hu.regs .X2 _ rfl]
    sym_simp
    change env.load 1 0 8 * 24#64 + env.regs .X22 = _
    rw [ls, show env.regs .X22 = _ from I.x22, stride, BitVec.add_comm]
  have hptr : u.data.regs.X21.toBitVec = cell m (firstWin v).fromBit := by
    rw [show u.data.regs.X21.toBitVec = _ from hu.regs .X21 _ rfl]
    sym_simp
    change env.regs .X8 * 24#64 + env.load 0 96 8 = _
    rw [show env.regs .X8 = _ from h8, (load_word I.fixed.data.w96).trans (UInt64.toBitVec_ofBitVec _),
      stride, BitVec.add_comm]
  have hrot : u.data.regs.X19.toBitVec = BitVec.ofNat 64 (firstWin v).toBit :=
    (hu.regs .X19 _ rfl).trans (load_word rt)
  have ix : env.regs .X24 = BitVec.ofNat 64 v := I.index
  have save : WindowSave m gamma iw v u.data := by
    refine ⟨?_, ?_, pU⟩
    · have h' := Match.wordAt_write hu (r := 0) (o := 80) (v := .ptr 1 0) rfl (by native_decide) (by native_decide)
      have hb : (Env.ofMachine st.data [(fbA m, 448), (recordAddr v, 64)]).base 1 = recordAddr v := rfl
      simpa only [Sym.eval, hb, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] using h'
    · let V := Sym.bin .add .W64 (.reg .X24) (.lit 1)
      have hx : V.eval env = BitVec.ofNat 64 (v + 1) := by
        unfold V
        sym_simp
        change env.regs .X24 + 1#64 = _
        rw [ix, ← BitVec.ofNat_add]
      have h' := Match.wordAt_write hu (r := 0) (o := 104) (v := V) rfl (by native_decide) (by native_decide)
      rw [hx] at h'
      exact h'
  have index : WordAt u.data.dmem (loc m 120) v.toUInt64 := by
    have h' := Match.wordAt_write hu (r := 0) (o := 120) (v := .reg .X24) rfl (by native_decide) (by native_decide)
    rw [show (Sym.reg .X24).eval env = _ from ix] at h'
    exact h'
  have hS : EWAt u.data.dmem u.data.regs.X2.toBitVec (slots.getD slot 0) := by
    rw [hx2]; exact ewsAt_getD (a := eqA m) (xs := slots) fU.weights (by rw [hslots]; exact W.1)
  refine call_then hpu hmul (mul_pre h bu W.1 hx0 hx1 hx2) fun w hpw pw ↦ ?_
  obtain ⟨bw, kw, sw⟩ := mul_setup h bu hx0 (fun _ ↦ pos176) pw
  have fW := carryFixed h hiw hslots hinputs fU bw kw sw
  have saveW := save_after_mul h bu hx0 pw save
  have indexW := after_slot_mul h bu hx0 pw index (by native_decide)
  have fac : EWAt w.data.dmem (loc m 176) (scale gamma iw slots v (firstWin v)) := hx0 ▸
    pw.1 (gamma * iw.getD v 0) (slots.getD slot 0) (hx1 ▸ pU) hS
  have wptr : w.data.regs.X21.toBitVec = cell m (firstWin v).fromBit :=
    (congrArg UInt64.toBitVec (pw.2.2.1 .X21 rfl)).trans hptr
  have wlen : w.data.regs.X20.toBitVec = BitVec.ofNat 64 (firstWin v).len :=
    (congrArg UInt64.toBitVec (pw.2.2.1 .X20 rfl)).trans ((hu.regs .X20 _ rfl).trans h20)
  have wstride : w.data.regs.X23.toBitVec = 24#64 :=
    (congrArg UInt64.toBitVec (pw.2.2.1 .X23 rfl)).trans (hu.regs .X23 _ rfl)
  have wrot : w.data.regs.X19.toBitVec = BitVec.ofNat 64 (firstWin v).toBit :=
    (congrArg UInt64.toBitVec (pw.2.2.1 .X19 rfl)).trans hrot
  let env' := frameEnv m w.data
  obtain ⟨wf', hm'⟩ := frame_match h bw
  refine exec_at (b22_in_code.trans hp.1 (by simp [b22])) slot22 wf' hpw hm' fun y my py ↦ .done _ ?_
  have hwStop₀ : ∀ q, Written env' (after b22 bodyS) q → InWords m [144] q :=
    fun _ ↦ written_words h rfl (by native_decide) (by native_decide)
  have hwStop : ∀ q, Written env' _ q → InWords m [144] q := after_eq slot22 ▸ hwStop₀
  obtain ⟨by', ky, sy⟩ := block_effect h hm' my wf' rfl bw (by native_decide) hwStop
    (fun _ ↦ inWords_local (by native_decide))
  have sy' : SameOutside w.data.dmem y.data.dmem (SetupWrites m) :=
    NativeRustcVm.SameOutside.mono sy (fun _ hh ↦ Or.inr (inWords_local (by native_decide) hh))
  have syU : SameOutside st.data.dmem u.data.dmem (SetupWrites m) :=
    NativeRustcVm.SameOutside.mono su (fun _ hh ↦ Or.inr (inWords_local (by native_decide) hh))
  have hmRow := row_keep_setup h hrow I.row (fun q hq ↦ (sy' q hq).trans ((sw q hq).trans (syU q hq)))
  obtain ⟨l0, l1, l2⟩ := load_ew (env := env') (r := 0) (o := 176) fac
  let T := Sym.bin .add .W64 (.bin .mul .W64 (.reg .X20) (.reg .X23)) (.reg .X21)
  have te : T.eval env' = cell m ((firstWin v).fromBit + (firstWin v).len) := by
    unfold T
    sym_simp
    change env'.regs .X20 * env'.regs .X23 + env'.regs .X21 = _
    rw [show env'.regs .X20 = _ from wlen, show env'.regs .X23 = _ from wstride,
      show env'.regs .X21 = _ from wptr, stride]
    change _ = comRowA m + BitVec.ofNat 64 (24 * ((firstWin v).fromBit + (firstWin v).len))
    change BitVec.ofNat 64 (24 * (firstWin v).len) +
      (comRowA m + BitVec.ofNat 64 (24 * (firstWin v).fromBit)) = _
    rw [BitVec.add_comm (BitVec.ofNat 64 (24 * (firstWin v).len)), addr_add_add,
      ← Nat.mul_add 24 (firstWin v).fromBit (firstWin v).len]
  have he := Match.wordAt_write my (r := 0) (o := 144) (v := T) rfl (by native_decide) (by native_decide)
  rw [te] at he
  refine ⟨by simpa only [PcOk, Nat.add_assoc, b22Offset, b22_length, b22Length, b23Offset] using py,
    carryFixed h hiw hslots hinputs fW by' ky sy', save_after_words saveW (by native_decide) sy,
    keep_words indexW (by rw [NativeRustcVm.length_wordBytes]; native_decide)
      (by rw [NativeRustcVm.length_wordBytes]; native_decide) (NativeRustcVm.SameOutside.mono sy (fun _ z ↦ .inr z)),
    ⟨by', ?_, he, ?_, ?_, fun _ ↦ UInt64.toBitVec_inj.mp ((my.regs .X28 _ rfl).trans l0), nofun,
      UInt64.toBitVec_inj.mp ((my.regs .X29 _ rfl).trans l1),
      UInt64.toBitVec_inj.mp ((my.regs .X26 _ rfl).trans l2), nofun, hmRow⟩⟩
  · change (y.data.regs.getXReg .X21).toBitVec = _
    simpa only [Nat.add_zero] using (my.regs .X21 (.reg .X21) rfl).trans wptr
  · simpa only [Pass.shift, Nat.add_zero] using (my.regs .X19 (.reg .X19) rfl).trans wrot
  · intro hn; exact (hn.elim (fun h ↦ h rfl) (by intro hh; cases hh)).elim


/-- Multiply the saved first factor by the slot weight for the second descriptor. -/
theorem second_slot_run (hp : Placed code k) (h : KeccakOpenPre a s inst first claim iw m) (hmul : MulSpec)
    (hiw : iw.size = 27) (hslots : slots.size = 64) (hinputs : inputs.size = 64) (hrow : row.size = 64)
    (hv : v < 27) (hs : splitWord v) {st : MachineState} (hpc : st.pc = Host.addrOf (k + b28Offset))
    (F : Fixed a m t p sl gamma value iw slots inputs st.data) (save : WindowSave m gamma iw v st.data)
    (hone : st.data.regs.X24.toBitVec = 1#64) (h23 : st.data.regs.X23.toBitVec = oA m)
    (hr : EWsAt st.data.dmem (comRowA m) row.toList) :
    Eventually (step1 Host.exe) (fun u ↦ u.pc = Host.addrOf (k + b30Offset) ∧
      Fixed a m t p sl gamma value iw slots inputs u.data ∧ WindowSave m gamma iw v u.data ∧
      BitInv .second m row (secondWin v) (scale gamma iw slots v (secondWin v)) 0 u.data) st := by
  let env := Env.ofMachine st.data [(fbA m, 448), (recordAddr v, 64)]
  have W := second_fits hv hs
  have hwf := record_frame_wf h F.body hv
  have record := (record_ok h F.body hv).2
  have al : env.load 0 80 8 = recordAddr v :=
    (load_word (env := env) (r := 0) save.record).trans (UInt64.toBitVec_ofBitVec _)
  have hm : Match env savedRecordS st.data := match_ofMachine
    ⟨rfl, fun _ ↦ frame_aligned h.1 frame_le rfl, rfl, nofun, trivial⟩
    (by rw [F.body.sp]; simp [Sym.eval]) trivial trivial trivial
    ⟨by change env.load 0 80 8 = recordAddr v + 0#64; rwa [BitVec.add_zero], trivial⟩
  refine exec_at (b28_in_code.trans hp.1 (by simp [b28])) slot28 hwf hpc hm fun u hu hpu ↦ ?_
  have bu := F.body.of_block hm hu hwf rfl all_slots (by native_decide)
  have du : u.data.dmem = st.data.dmem := hu.dmem_eq hwf rfl
  have hx0 : u.data.regs.X0.toBitVec = loc m 176 := (hu.regs .X0 (.ptr 0 176) rfl).trans rfl
  have hx1 : u.data.regs.X1.toBitVec = loc m 304 := (hu.regs .X1 (.ptr 0 304) rfl).trans rfl
  obtain ⟨ls, ll, lt⟩ := record_second hv record
  let slot := (secondWin v).slot
  have hx2 : u.data.regs.X2.toBitVec = off (eqA m) (24 * slot) := by
    have es : env.load 1 32 8 = BitVec.ofNat 64 slot := load_word ls
    have ee : env.load 0 88 8 = eqA m := (load_word F.w88).trans (UInt64.toBitVec_ofBitVec _)
    rw [show u.data.regs.X2.toBitVec = _ from hu.regs .X2 _ rfl]
    sym_simp
    change env.load 1 32 8 * 24#64 + env.load 0 88 8 = _
    rw [es, ee, stride, BitVec.add_comm]
  have hS : EWAt u.data.dmem u.data.regs.X2.toBitVec (slots.getD slot 0) := by
    rw [hx2, du]
    exact ewsAt_getD (a := eqA m) (xs := slots) F.weights (by rw [hslots]; exact W.1)
  have hP : EWAt u.data.dmem u.data.regs.X1.toBitVec (gamma * iw.getD v 0) := by
    rw [hx1, du]; exact save.product
  have saveU : WindowSave m gamma iw v u.data :=
    ⟨by rw [du]; exact save.record, by rw [du]; exact save.next, by rw [du]; exact save.product⟩
  refine call_then hpu hmul (mul_pre h bu W.1 hx0 hx1 hx2) fun w hpw pw ↦ ?_
  obtain ⟨bw, kw, sw⟩ := mul_setup h bu hx0 (fun _ ↦ pos176) pw
  have fW := carryFixed h hiw hslots hinputs F bw (by rwa [du] at kw)
    (fun q hq ↦ (sw q hq).trans (congrArg (fun d ↦ d.get? q) du))
  have saveW := save_after_mul h bu hx0 pw saveU
  have fac : EWAt w.data.dmem (loc m 176) (scale gamma iw slots v (secondWin v)) :=
    hx0 ▸ pw.1 (gamma * iw.getD v 0) (slots.getD slot 0) hP hS
  have wlen : w.data.regs.X20.toBitVec = BitVec.ofNat 64 (secondWin v).len :=
    (congrArg UInt64.toBitVec (pw.2.2.1 .X20 rfl)).trans ((hu.regs .X20 _ rfl).trans (load_word ll))
  have wrot : w.data.regs.X19.toBitVec = BitVec.ofNat 64 (secondWin v).toBit :=
    (congrArg UInt64.toBitVec (pw.2.2.1 .X19 rfl)).trans ((hu.regs .X19 _ rfl).trans (load_word lt))
  have wstride : w.data.regs.X21.toBitVec = 24#64 :=
    (congrArg UInt64.toBitVec (pw.2.2.1 .X21 rfl)).trans (hu.regs .X21 _ rfl)
  have wone : w.data.regs.X24.toBitVec = 1#64 :=
    (congrArg UInt64.toBitVec (pw.2.2.1 .X24 rfl)).trans ((hu.regs .X24 _ rfl).trans hone)
  have wout : w.data.regs.X22.toBitVec = oA m :=
    (congrArg UInt64.toBitVec (pw.2.2.1 .X22 rfl)).trans ((hu.regs .X22 _ rfl).trans h23)
  let env' := frameEnv m w.data
  obtain ⟨wf', hm'⟩ := frame_match h bw
  refine exec_at (b29_in_code.trans hp.1 (by simp [b29])) slot29 wf' hpw hm' fun y my py ↦ .done _ ?_
  have hwStop₀ : ∀ q, Written env' (after b29 bodyS) q → InWords m [120, 144] q :=
    fun _ ↦ written_words h rfl (by native_decide) (by native_decide)
  have hwStop : ∀ q, Written env' _ q → InWords m [120, 144] q := after_eq slot29 ▸ hwStop₀
  obtain ⟨by', ky, sy⟩ := block_effect h hm' my wf' rfl bw (by native_decide) hwStop
    (fun _ ↦ inWords_local (by native_decide))
  have sy' : SameOutside w.data.dmem y.data.dmem (SetupWrites m) :=
    NativeRustcVm.SameOutside.mono sy (fun _ hh ↦ Or.inr (inWords_local (by native_decide) hh))
  have hmRow := row_keep_setup h hrow hr (fun q hq ↦
    (sy' q hq).trans ((sw q hq).trans (congrArg (fun d ↦ d.get? q) du)))
  obtain ⟨l0, l1, l2⟩ := load_ew (env := env') (r := 0) (o := 176) fac
  have ea : env'.load 0 96 8 = comRowA m :=
    (load_word fW.data.w96).trans (UInt64.toBitVec_ofBitVec _)
  let T := Sym.bin .add .W64 (.bin .mul .W64 (.reg .X20) (.reg .X21)) (.load 0 96 8)
  have te : T.eval env' = cell m ((secondWin v).fromBit + (secondWin v).len) := by
    unfold T
    sym_simp
    change env'.regs .X20 * env'.regs .X21 + env'.load 0 96 8 = _
    rw [show env'.regs .X20 = _ from wlen, show env'.regs .X21 = _ from wstride,
      ea, stride, W.2.2.1, Nat.zero_add, BitVec.add_comm]
  have he := Match.wordAt_write my (r := 0) (o := 144) (v := T) rfl (by native_decide) (by native_decide)
  rw [te] at he
  have hc0 := Match.wordAt_write my (r := 0) (o := 120) (v := .load 0 176 8) rfl (by native_decide)
    (by native_decide)
  rw [show (Sym.load 0 176 8).eval env' = _ from l0, UInt64.ofBitVec_toBitVec] at hc0
  refine ⟨by simpa only [PcOk, Nat.add_assoc, b29Offset, b29_length, b29Length, b30Offset] using py,
    carryFixed h hiw hslots hinputs fW by' ky sy', save_after_words saveW (by native_decide) sy,
    ⟨by', ?_, he, ?_, fun _ ↦ (my.regs .X24 (.reg .X24) rfl).trans wone, nofun, fun _ ↦ hc0,
      UInt64.toBitVec_inj.mp ((my.regs .X29 _ rfl).trans l1),
      UInt64.toBitVec_inj.mp ((my.regs .X26 _ rfl).trans l2),
      fun _ ↦ (my.regs .X22 (.reg .X22) rfl).trans wout, hmRow⟩⟩
  · rw [W.2.2.1]; exact (my.regs .X20 (.load 0 96 8) rfl).trans
      (ea.trans (BitVec.add_zero _).symm)
  · simpa only [Pass.shift, Nat.add_zero] using (my.regs .X19 (.reg .X19) rfl).trans wrot

end

end NativeRustcVmArm.KeccakGkr.KeccakOpen.Windows
