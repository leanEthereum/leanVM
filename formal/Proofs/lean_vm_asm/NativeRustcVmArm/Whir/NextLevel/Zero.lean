module

public import NativeRustcVmArm.Whir.NextLevel.RowsBase
public meta import Bridge.NativeRustcVmArm.Code.Vm.NextLevel
public meta import NativeRustcVmArm.Whir.NextLevel.Exec

/-! Check the alpha suffix and initialize the batched sum, power and closure references. -/

namespace NativeRustcVmArm.Whir.NextLevel

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmArm.Ring NativeRustcVm.Whir LeanVM.Parameters NativeRustcVmArm.Vm.NextLevel
open NativeRustcVm (EWAt WordAt)
open NativeRustcVm.Layout (Same)
open NativeRustcVmArm.Whir.Levels (rowsAt_move)

@[expose] public section

abbrev alphaA (m0 : MachineData) := off (pA m0) (32 + 24 * m0.regs.X6.toNat)

/-- The row iterator's exact input at the call instruction's target. -/
structure RowCall (a : NativeRustcVm.Region) (m0 : MachineData) (w : WhirStateW)
    (point : Array EW) (v lam : EW) (qs : Array UInt64) (rws : RowsW) (s' : TState)
    (m : MachineData) : Prop where
  fr : NFr m0 m
  work : m.regs.X20.toBitVec = pA m0
  payload : Payload m0 w point qs m.dmem
  ood : EWAt m.dmem (loc m0 0) v
  lambda : EWAt m.dmem (loc m0 24) lam
  ts : TStateAt m.dmem (tA m0) a s'
  pre : EachRowNextPre a (merkleA m0) rws m
  index : m.regs.X0 = m0.regs.X1
  queries : wordSlice m m.regs.X1.toBitVec m.regs.X2.toNat = qs
  alpha : slice m m.regs.X4 m.regs.X5 = alphas m0 w
  batch : (eachRowEnv m 0).toBitVec = loc m0 144
  weight : (eachRowEnv m 1).toBitVec = loc m0 168
  challenge : (eachRowEnv m 2).toBitVec = loc m0 24

/-- Region 1 is the working area; the alpha length word is at 24. -/
def alphaS : SState := init [(272, true), (35344, false)] (.ptr 0 0) [(.X20, .ptr 1 0)]

end

set_option Elab.async false
sym_block suffix_b15 := exec b15 alphaS
sym_block suffix_b16 := exec b16 fS

public section

variable [Labels] {a : NativeRustcVm.Region} {s : TState} {level : Whir.Level} {w : WhirStateW}
  {m0 : MachineData}

theorem localApart (h : NextLevelPre a s level w m0) {o n o' n' : Nat}
    (ho : o + n ≤ 272) (ho' : o' + n' ≤ 272) (ha : o + n ≤ o' ∨ o' + n' ≤ o) :
    Apart (loc m0 o) n (loc m0 o') n' := by
  unfold Apart
  rw [loc_toNat (hN8 h) (by omega), loc_toNat (hN8 h) (by omega)]
  omega

theorem localExternal (h : NextLevelPre a s level w m0) {o n : Nat} {p : BitVec 64} {k : Nat}
    (ho : o + n ≤ 272) (ha : Apart p k (stackBelow m0 nextLevelStack) nextLevelStack) :
    Apart (loc m0 o) n p k :=
  apart_sub (apart_frame (ctx h).hN (ctx h).hF ha).symm (frNoWrap h) ho

omit [Labels] in
theorem alphaSize : (alphas m0 w).size = w.alphas.size - m0.regs.X6.toNat := by
  simp [alphas, Array.size_extract]

theorem alphaIn (h : NextLevelPre a s level w m0) (hw : WhirStateAt m0.dmem (pA m0) w) :
    WhirIn m0 (alphaA m0) (24 * (alphas m0 w).size) nextLevelStack := by
  have hlen : w.alphas.size ≤ stackCap := by simpa using hw.alphas.1
  have := (input h).foldStart
  exact whirIn_sub (pIn h) (by rw [alphaSize]; unfold whirBytes stackCap at *; omega)

end

public section

variable [Host] {a : NativeRustcVm.Region} {s : TState} {level : Whir.Level} {w : WhirStateW}
  {m0 : MachineData} {k : Nat} {point : Array EW} {qs : Array UInt64} {v lam : EW}

/-- The length guard succeeds because the caller gave the start of an actual alpha suffix. -/
theorem alpha_guard (hp : Placed code k) (h : NextLevelPre a s level w m0)
    {st : MachineState} {rws : RowsW} {s' : TState} (hpc : st.pc = Host.addrOf (k + b15Offset))
    (ho : Opened a m0 w point v lam qs rws s' 48 st.data) {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + b16Offset) → Opened a m0 w point v lam qs rws s' 48 st'.data →
      st'.data.regs.X8.toNat = w.alphas.size → st'.data.regs.X5.toNat = (alphas m0 w).size →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have c := ctx h
  let e := Env.ofMachine st.data [(base m0 272, 272), (pA m0, 35344)]
  have hwf : e.WF := Bus.wf_frame2 c.stack c.hF ho.fr.kept (pIn h).1 (pIn h).2
  have hm : Match e alphaS st.data := by
    have hh := Bus.match_frame2 (r := .X20) (n := 35344) c.stack c.hF c.h16 ho.fr.sp
    rwa [show (st.data.regs.getXReg .X20).toBitVec = pA m0 from ho.regs.work] at hh
  have hl : e.load 1 24 8 = w.alphas.size.toUInt64.toBitVec := by
    apply load_word
    change WordAt st.data.dmem (off (pA m0) alphasOff) w.alphas.size.toUInt64
    simpa only [Array.length_toList] using ho.payload.state.alphas.2.1
  have hsz : w.alphas.size ≤ stackCap := by simpa using ho.payload.state.alphas.1
  have hlt : w.alphas.size < 31 := by unfold stackCap at hsz; omega
  have hmod : w.alphas.size < 2 ^ 64 := by omega
  have hcut : (e.load 1 24 8).toNat < 31 := by rw [hl, toNat_toUInt64' hmod]; exact hlt
  have hz : (Sym.ite (.cmp .ult .W64 (.load 1 24 8) (.lit 31)) (.load 1 24 8) (.lit 0)).eval e =
      w.alphas.size.toUInt64.toBitVec := by
    rw [ite_ult (by exact hcut) (by native_decide)]
    exact hl
  refine blk hp h b15_in_code (by simp [b15]) suffix_b15 hwf hm
    (by native_decide) rfl (by native_decide) ho.fr hpc fun st1 hm1 hpc1 hf1 _ ↦ ?_
  have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf rfl
  have h8 : st1.data.regs.X8.toNat = w.alphas.size := by
    change (st1.data.regs.getXReg .X8).toNat = _
    rw [← UInt64.toNat_toBitVec, hm1.regs .X8 (.load 1 24 8) rfl]
    exact (congrArg BitVec.toNat hl).trans (toNat_toUInt64' hmod)
  have h5 : st1.data.regs.X5.toNat = (alphas m0 w).size := by
    change (st1.data.regs.getXReg .X5).toNat = _
    rw [← UInt64.toNat_toBitVec, hm1.regs .X5 _ rfl]
    simp only [Sym.eval, BinOp.apply, Sym.low_W64, Sym.ext_W64]
    -- Use the value of the CSEL, not a division of its symbolic expression.
    change ((Sym.ite (.cmp .ult .W64 (.load 1 24 8) (.lit 31)) (.load 1 24 8) (.lit 0)).eval e -
      st.data.regs.X21.toBitVec).toNat = _
    rw [hz, ho.regs.start, alphaSize]
    have he := (input h).foldStart
    rw [BitVec.toNat_sub, UInt64.toNat_toBitVec, toNat_toUInt64' hmod]
    omega
  have hr1 := ho.regs.block hm hm1 (by native_decide)
  have hpc16 : st1.pc = Host.addrOf (k + b16Offset) := by
    simp only [PcOk] at hpc1
    have hnot : ((Sym.ite (.cmp .ult .W64 (.load 1 24 8) (.lit 31)) (.load 1 24 8) (.lit 0)).eval e).ult
        st.data.regs.X21.toBitVec = false := by
      rw [hz, ho.regs.start, bv_ult_toNat', toNat_toUInt64' hmod, UInt64.toNat_toBitVec]
      exact decide_eq_false (by have := (input h).foldStart; omega)
    have hn' : (SBool.cmp .ult .W64
        (.ite (.cmp .ult .W64 (.load 1 24 8) (.lit 31)) (.load 1 24 8) (.lit 0))
        (.reg .X21)).eval e = false := by
      simp only [SBool.eval, CmpOp.apply, Sym.low_W64]
      exact hnot
    change st1.pc = (if (SBool.cmp .ult .W64
        (.ite (.cmp .ult .W64 (.load 1 24 8) (.lit 31)) (.load 1 24 8) (.lit 0))
        (.reg .X21)).eval e then _ else _) at hpc1
    rw [hn'] at hpc1
    simpa only [Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b15_next] using hpc1
  exact cont st1 hpc16 ⟨hf1, hr1, hd ▸ ho.payload, hd ▸ ho.ood, hd ▸ ho.lambda, hd ▸ ho.rows, hd ▸ ho.ts⟩ h8 h5

/-- Form the row iterator's mutable closure: zero sum, unit running power, and λ by reference. -/
theorem init_rows (hp : Placed code k) (h : NextLevelPre a s level w m0)
    {st : MachineState} {rws : RowsW} {s' : TState} (hpc : st.pc = Host.addrOf (k + b16Offset))
    (ho : Opened a m0 w point v lam qs rws s' 48 st.data)
    (h8 : st.data.regs.X8.toNat = w.alphas.size) (h5 : st.data.regs.X5.toNat = (alphas m0 w).size)
    {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Labels.label NativeRustcVmArm.Vm.EachRowOfNextLevel.entryLabel ∧
      retOf st'.data = Host.addrOf (k + b17Offset) →
      RowCall a m0 w point v lam qs rws s' st'.data → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have c := ctx h
  have hm := mF (rs := []) h ho.fr
  have hwf := wfF h ho.fr
  have hlt : st.data.regs.X8.toNat < 31 := by
    have hsz : w.alphas.size ≤ stackCap := by simpa using ho.payload.state.alphas.1
    rw [h8]; unfold stackCap at hsz; omega
  refine blk hp h b16_in_code (by simp [b16]) suffix_b16 hwf hm
    (by native_decide) rfl (by native_decide) ho.fr hpc fun st1 hm1 hpc1 hf1 hsF ↦ ?_
  have h0 : st1.data.regs.X0 = m0.regs.X1 := (UInt64.toBitVec_inj.mp (hm1.regs .X0 (.reg .X19) rfl)).trans ho.regs.index
  have h1 : st1.data.regs.X1.toBitVec = queryA m0 w := (hm1.regs .X1 (.reg .X24) rfl).trans ho.regs.query
  have h2 : st1.data.regs.X2.toNat = qs.size := (congrArg BitVec.toNat (hm1.regs .X2 (.reg .X23) rfl)).trans ho.regs.count
  have h3 : st1.data.regs.X3.toBitVec = loc m0 48 := hm1.regs .X3 (.ptr 0 48) rfl
  have h4 : st1.data.regs.X4.toBitVec = alphaA m0 := by
    rw [show st1.data.regs.X4.toBitVec = (st1.data.regs.getXReg .X4).toBitVec from rfl, hm1.regs .X4 _ rfl]
    simp only [Sym.eval, BinOp.apply, Sym.low_W64, Sym.ext_W64]
    have hcc : st.data.regs.X8.toBitVec.ult 31#64 = true := by
      rw [bv_ult_toNat']; exact decide_eq_true hlt
    have he : (SBool.cmp .ult .W64 (.reg .X8) (.lit 31)).eval (envF m0 st.data) = true := by
      simp only [SBool.eval, CmpOp.apply, Sym.eval, Sym.low_W64]
      exact hcc
    rw [he]
    simp only [↓reduceIte]
    change st.data.regs.X21.toBitVec * 24#64 + (st.data.regs.X20.toBitVec + 32#64) = _
    rw [ho.regs.start, ho.regs.work]
    have hmul : m0.regs.X6.toBitVec * 24#64 = BitVec.ofNat 64 (24 * m0.regs.X6.toNat) := by
      rw [BitVec.ofNat_mul, ← UInt64.toNat_toBitVec, BitVec.ofNat_toNat, BitVec.mul_comm]
      rfl
    rw [hmul]
    change BitVec.ofNat 64 (24 * m0.regs.X6.toNat) + (pA m0 + BitVec.ofNat 64 32) = _
    rw [BitVec.add_comm, NativeRustcVm.addr_add_add]
  have h5' : st1.data.regs.X5.toNat = (alphas m0 w).size :=
    (congrArg BitVec.toNat (hm1.regs .X5 (.reg .X5) rfl)).trans h5
  have h6 : st1.data.regs.X6.toBitVec = loc m0 96 := hm1.regs .X6 (.ptr 0 96) rfl
  have h20 : st1.data.regs.X20.toBitVec = pA m0 := (hm1.regs .X20 (.reg .X20) rfl).trans ho.regs.work
  have ww {o : Nat} {x : Sym} (ho : o + 8 ≤ 272)
      (he : ∀ i < 8, findWrite 0 (o + i) (after b16 fS).mem = some (x, i)) :
      WordAt st1.data.dmem (loc m0 o) (UInt64.ofBitVec (x.eval (envF m0 st.data))) :=
    NativeRustcVmArm.Sumcheck.Match.wordAt_write hm1 (r := 0) (o := o) rfl ho
      (by rw [← after_eq suffix_b16]; exact he)
  have wb := ww (o := 96) (x := .ptr 0 144) (by native_decide) (by rw [after_eq suffix_b16]; native_decide)
  have ww' := ww (o := 104) (x := .ptr 0 168) (by native_decide) (by rw [after_eq suffix_b16]; native_decide)
  have wl := ww (o := 112) (x := .ptr 0 24) (by native_decide) (by rw [after_eq suffix_b16]; native_decide)
  have hb : (eachRowEnv st1.data 0).toBitVec = loc m0 144 := by
    unfold eachRowEnv; rw [h6, off_zero, NativeRustcVm.wordOf_of_wordAt wb]; rfl
  have hw : (eachRowEnv st1.data 1).toBitVec = loc m0 168 := by
    unfold eachRowEnv; rw [h6, off_off, NativeRustcVm.wordOf_of_wordAt ww']; rfl
  have hl : (eachRowEnv st1.data 2).toBitVec = loc m0 24 := by
    unfold eachRowEnv; rw [h6, off_off, NativeRustcVm.wordOf_of_wordAt wl]; rfl
  have hzero : EWAt st1.data.dmem (loc m0 144) 0 := by
    rw [NativeRustcVm.ewAt_iff]
    simp only [loc, off, NativeRustcVm.addr_add_add]
    exact ⟨ww (o := 144) (x := .lit 0) (by native_decide) (by rw [after_eq suffix_b16]; native_decide),
      ww (o := 152) (x := .lit 0) (by native_decide) (by rw [after_eq suffix_b16]; native_decide),
      ww (o := 160) (x := .lit 0) (by native_decide) (by rw [after_eq suffix_b16]; native_decide)⟩
  have hone : EWAt st1.data.dmem (loc m0 168) 1 := by
    rw [NativeRustcVm.ewAt_iff]
    simp only [loc, off, NativeRustcVm.addr_add_add]
    exact ⟨ww (o := 168) (x := .lit 1) (by native_decide) (by rw [after_eq suffix_b16]; native_decide),
      ww (o := 176) (x := .lit 0) (by native_decide) (by rw [after_eq suffix_b16]; native_decide),
      ww (o := 184) (x := .lit 0) (by native_decide) (by rw [after_eq suffix_b16]; native_decide)⟩
  have hs := hm1.sameOutside hwf
  have hmW : ∀ q, Written (envF m0 st.data) (after b16 fS) q → InRange (loc m0 96) 96 q := by
    intro q hq
    have hW : ∀ w ∈ (after b16 fS).mem, w.r = 0 ∧ 96 ≤ w.off ∧ w.off + w.n ≤ 192 := by
      rw [after_eq suffix_b16]; native_decide
    have hb0 : (envF m0 st.data).regions[0]? = some (base m0 272, 272) := rfl
    have hB := NativeRustcVmArm.Sumcheck.Written.toNat hb0 hW hq
    rw [Sym.inRange_iff (NativeRustcVm.NoWrap.sub (frNoWrap h) (by decide : 96 + 96 ≤ 272)),
      loc_toNat (hN8 h) (by native_decide)]
    rw [base_toNat (hN8 h)] at hB
    omega
  have hstack : ∀ q, Written (envF m0 st.data) (after b16 fS) q →
      InRange (stackBelow m0 nextLevelStack) nextLevelStack q :=
    fun q hq ↦ suffixLocal h (by decide : 96 + 96 ≤ 272) (hmW q hq)
  have ht := ho.ts.frame (hm1.kept hwf) (fun q hq ↦ stackAway h (hstack q hq)) hs
  have hpay := payload_keep h hs (fun q hq ↦ .inl (hstack q hq)) ho.payload
  have hV := localEW_keep h ho.fr (N := 0) (by native_decide) (by decide : 96 + 96 ≤ 272) (by decide : 0 + 24 ≤ 272)
    (by native_decide) hs (fun q hq ↦ .inr (.inl (hmW q hq))) ho.ood
  have hL := localEW_keep h ho.fr (N := 0) (by native_decide) (by decide : 96 + 96 ≤ 272) (by decide : 24 + 24 ≤ 272)
    (by native_decide) hs (fun q hq ↦ .inr (.inl (hmW q hq))) ho.lambda
  have hsa : Same st.data.dmem st1.data.dmem a.addr a.size :=
    Same.of_sameOutside hs fun i hi hq ↦ (stackAway h (hstack _ hq)).2
      (NativeRustcVm.inRange_add hi (Nat.le_trans (Nat.le_add_left _ _) c.fp.2.1.2))
  have hsm : Same st.data.dmem st1.data.dmem (merkleA m0) (8 * queryCap) :=
    Same.of_sameOutside hs fun i hi hq ↦ merkleAway h (hstack _ hq) (NativeRustcVm.inRange_add hi (by native_decide))
  have hor : Same st.data.dmem st1.data.dmem (loc m0 48) rowsBytes := by
    refine Same.of_sameOutside hs fun i hi hq ↦ ?_
    have h48 := NativeRustcVm.NoWrap.sub (frNoWrap h) (by decide : 48 + rowsBytes ≤ 272)
    have h96 := NativeRustcVm.NoWrap.sub (frNoWrap h) (by decide : 96 + 96 ≤ 272)
    exact NativeRustcVm.Apart.not_inRange (localApart h (by native_decide) (by native_decide) (by native_decide)) h48 h96
      (NativeRustcVm.inRange_add hi (by native_decide)) (hmW _ hq)
  have hrAgree : Agree st.data.dmem st1.data.dmem (loc m0 48) rowsBytes (fun _ ↦ False) :=
    fun j hj _ ↦ hor j hj
  have hrows := rowsAt_move ho.rows (fun i hi u hw ↦ by
    have hlen : 8 * i + 8 ≤ rowsBytes := by unfold rowsBytes; omega
    exact wordAt_of_agree (agree_sub hrAgree hlen (fun _ _ ↦ id)) le_rfl hw) hsa hsm
  have hle : 272 + eachRowNextStack ≤ nextLevelStack := by native_decide
  have hqs : qs.size ≤ queryCap := by simpa using hpay.queries.1
  have hqi := queryIn h hqs
  have hai := alphaIn h (input h).state
  have hmi := whirIn_sub (pIn h) (o := merkleOff) (k := 8 * queryCap) (by native_decide)
  have hdi := decIn h
  have hazard {o : Nat} (hlo : 120 ≤ o) (hhi : o + 24 ≤ 272) : ∀ r ∈
      ([⟨loc m0 24, 24⟩, ⟨loc m0 96, 24⟩, ⟨loc m0 48, rowsBytes⟩,
        a, ⟨merkleA m0, 8 * queryCap⟩, ⟨queryA m0 w, 8 * qs.size⟩,
        ⟨alphaA m0, 24 * (alphas m0 w).size⟩] : List NativeRustcVm.Region),
      Apart (loc m0 o) 24 r.addr r.size := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact localApart h hhi (by decide : 24 + 24 ≤ 272) (.inr (by omega : 24 + 24 ≤ o))
    · exact localApart h hhi (by decide : 96 + 24 ≤ 272) (.inr hlo)
    · exact localApart h hhi (by decide : 48 + rowsBytes ≤ 272)
        (.inr (by unfold rowsBytes; omega : 48 + rowsBytes ≤ o))
    · exact localExternal h hhi hdi.2
    · exact localExternal h hhi hmi.2
    · exact localExternal h hhi hqi.2
    · exact localExternal h hhi hai.2
  have hpre : EachRowNextPre a (merkleA m0) rws st1.data := by
    unfold EachRowNextPre
    rw [hb, hw, hl]
    refine ⟨?_, locIn h hf1 hle (by native_decide), locIn h hf1 hle (by native_decide), locIn h hf1 hle (by native_decide),
      localApart h (by native_decide) (by native_decide) (by native_decide), hzero, hone, ?_⟩
    · unfold EachRowIn SliceOk
      rw [h1, h2, h3, h4, h5', h6]
      exact ⟨c.stackOk hf1 hle, hrows, locIn h hf1 hle (by native_decide), whirIn' h hf1 hle hdi,
        whirIn' h hf1 hle hmi, whirIn' h hf1 hle hqi, whirIn' h hf1 hle hai, locIn h hf1 hle (by native_decide)⟩
    · rw [h1, h2, h3, h4, h5', h6]
      intro b hb r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact hazard (by native_decide) (by native_decide) r hr
      · exact hazard (by native_decide) (by native_decide) r hr
  have hqueries : wordSlice st1.data st1.data.regs.X1.toBitVec st1.data.regs.X2.toNat = qs := by
    unfold wordSlice
    rw [h1, h2, ← Array.length_toList, NativeRustcVm.wordsOf_of_wordsAt (queryBuf_words hpay.queries), Array.toArray_toList]
  have halpha : slice st1.data st1.data.regs.X4 st1.data.regs.X5 = alphas m0 w := by
    unfold slice
    rw [h4, h5', ← Array.length_toList, NativeRustcVm.ewsOf_of_ewsAt (alphasAt h hpay.state), Array.toArray_toList]
  simp only [PcOk] at hpc1
  rw [Nat.add_assoc, b16_next] at hpc1
  exact cont st1 hpc1 ⟨hf1, h20, hpay, hV, hL, ht, hpre, h0, hqueries, halpha, hb, hw, hl⟩

end

end NativeRustcVmArm.Whir.NextLevel
