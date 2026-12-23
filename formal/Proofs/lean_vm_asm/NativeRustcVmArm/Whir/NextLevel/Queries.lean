module

public import Bridge.NativeRustcVmArm.Code.Vm.SpongeWSqueeze.Names
public import NativeRustcVmArm.Whir.NextLevel.Regions
public import NativeRustcVmArm.Whir.State
public meta import Bridge.NativeRustcVmArm.Code.Vm.NextLevel
public meta import NativeRustcVmArm.Whir.NextLevel.Exec

/-! Squeeze the batching challenge after sampling the fresh glue slot's queries. -/

namespace NativeRustcVmArm.Whir.NextLevel

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmArm.Ring NativeRustcVm.Whir LeanVM.Parameters NativeRustcVmArm.Vm.NextLevel
open NativeRustcVm (EWAt BufEWAt BufWordsAt)

@[expose] public section

abbrev merkleA (m0 : MachineData) := off (pA m0) merkleOff
abbrev pointA (m0 : MachineData) (w : WhirStateW) := off (gA m0 w) 32
abbrev queryLenA (m0 : MachineData) (w : WhirStateW) := off (gA m0 w) 760
abbrev queryA (m0 : MachineData) (w : WhirStateW) := off (gA m0 w) 768

/-- The state and the two prepared buffers in the next (not yet committed) glue slot. -/
structure Payload (m0 : MachineData) (w : WhirStateW) (point : Array EW) (qs : Array UInt64)
    (d : Mem 64) : Prop where
  state : WhirStateAt d (pA m0) w
  point : BufEWAt d (pointA m0 w) stackCap point.toList
  queries : BufWordsAt d (queryLenA m0 w) queryCap qs.toList

/-- The preserved argument registers before the query-opening call. -/
structure QueryRegs (m0 : MachineData) (w : WhirStateW) (m : MachineData) : Prop where
  index : m.regs.X19 = m0.regs.X1
  work : m.regs.X20.toBitVec = pA m0
  start : m.regs.X21 = m0.regs.X6
  trans : m.regs.X22 = m0.regs.X0
  glue : m.regs.X26.toBitVec = gA m0 w

end

set_option Elab.async false
sym_block suffix_b11 := exec b11 fS

public section

variable [Labels] {a : NativeRustcVm.Region} {s : TState} {level : Whir.Level} {w : WhirStateW}
  {m0 m m' : MachineData} {point : Array EW} {qs : Array UInt64}

omit [Labels] in
/-- The entire fresh glue slot fits in the state. -/
theorem glueSpan (hroom : w.glued.size < gluedCap) :
    gluedOff + 8 + gluedBytes * w.glued.size + gluedBytes ≤ stateBytes := by
  change 760 + 2576 * w.glued.size + 2576 ≤ 13640
  change w.glued.size < 5 at hroom
  omega

omit [Labels] in
/-- State preservation also preserves the uncommitted point and query buffers. -/
theorem Payload.agree (hp : Payload m0 w point qs m.dmem) (hroom : w.glued.size < gluedCap)
    (ha : Agree m.dmem m'.dmem (pA m0) stateBytes (fun _ ↦ False)) : Payload m0 w point qs m'.dmem := by
  have hw : 760 + 2576 * w.glued.size + 2576 ≤ 13640 := glueSpan hroom
  refine ⟨hp.state.agree ha, bufEWAt_of_agree (n := 728) ?_ (by native_decide) hp.point,
    bufWordsAt_of_agree (n := queryBufBytes) ?_ (by native_decide) hp.queries⟩
  · rw [pointA, gA, off_off]
    refine agree_sub ha ?_ (fun _ _ ↦ id)
    change 760 + 2576 * w.glued.size + 32 + 728 ≤ 13640
    omega
  · rw [queryLenA, gA, off_off]
    refine agree_sub ha ?_ (fun _ _ ↦ id)
    change 760 + 2576 * w.glued.size + 760 + 1816 ≤ 13640
    omega

omit [Labels] in
/-- Equality on a represented region disjoint from all writes. -/
theorem regionAgree {d d' : Mem 64} {p : BitVec 64} {n : Nat} {R : BitVec 64 → Prop}
    (hs : SameOutside d d' R) (hn : n ≤ 2 ^ 64) (hR : ∀ q, R q → ¬ InRange p n q) :
    Agree d d' p n (fun _ ↦ False) :=
  agree_of_sameOutside hs fun _ hj _ hq ↦ hR _ hq (NativeRustcVm.inRange_add hj hn)

/-- A callee's stack lies in the entry's whole stack, below its fixed frame. -/
theorem suffixStack {N : Nat} (h : NextLevelPre a s level w m0) (hf : NFr m0 m)
    (hn : 272 + N ≤ nextLevelStack) {q : BitVec 64} (hq : InRange (stackBelow m N) N q) :
    InRange (stackBelow m0 nextLevelStack) nextLevelStack q := by
  have c := ctx h
  have hN := c.hN
  have hF : 272 + N ≤ m0.regs.SP.toNat := by omega
  change InRange (base m0 nextLevelStack) nextLevelStack q
  rw [stackBelow_eq hf.sp hF] at hq
  have hm := base_noWrap (m0 := m0) hF
  have hfull := base_noWrap (m0 := m0) hN
  refine NativeRustcVm.InRange.mono hq (NativeRustcVm.NoWrap.mono hm (by omega)) hfull ?_ ?_
  · rw [base_toNat hF, base_toNat hN]; omega
  · rw [base_toNat hF, base_toNat hN]; omega

/-- Any range inside this frame is in the caller's stack. -/
theorem suffixLocal (h : NextLevelPre a s level w m0) {o n : Nat} (ho : o + n ≤ 272)
    {q : BitVec 64} (hq : InRange (loc m0 o) n q) :
    InRange (stackBelow m0 nextLevelStack) nextLevelStack q := by
  have c := ctx h
  have hN := c.hN
  have hF := Nat.le_trans c.hF hN
  have hfr := base_noWrap (m0 := m0) hF
  have hsub := NativeRustcVm.NoWrap.sub hfr ho
  have he := loc_toNat (o := o) hF (by omega)
  change InRange (base m0 nextLevelStack) nextLevelStack q
  refine NativeRustcVm.InRange.mono hq hsub (base_noWrap hN) ?_ ?_
  · rw [he, base_toNat hN]; have := c.hF; omega
  · rw [he, base_toNat hN]; have := c.hF; omega

/-- Neither the transcript, the stack, nor Merkle scratch intersects the live WHIR state. -/
theorem payload_keep (h : NextLevelPre a s level w m0) {R : BitVec 64 → Prop}
    (hs : SameOutside m.dmem m'.dmem R)
    (hR : ∀ q, R q → InRange (stackBelow m0 nextLevelStack) nextLevelStack q ∨
      InRange (tA m0) tstateBytes q ∨ InRange (merkleA m0) merkleBytes q)
    (hp : Payload m0 w point qs m.dmem) : Payload m0 w point qs m'.dmem := by
  have ho := (whirOut h).1
  have hn := ho.2.1
  have hsmall : NoWrap (pA m0) stateBytes := NativeRustcVm.NoWrap.mono hn (by native_decide)
  have hap := apart_sub (n := whirBytes) (o := 0) (k := stateBytes) ho.2.2.2.2.1 hn (by native_decide)
  rw [NativeRustcVm.addr_add_zero] at hap
  have hat := apart_sub (n := whirBytes) (o := 0) (k := stateBytes) ho.2.2.1 hn (by native_decide)
  rw [NativeRustcVm.addr_add_zero] at hat
  refine hp.agree (input h).glued (regionAgree hs (by native_decide) fun q hq hp' ↦ ?_)
  rcases hR q hq with hq | hq | hq
  · exact NativeRustcVm.Apart.not_inRange hap hsmall (base_noWrap (ctx h).hN) hp' hq
  · exact NativeRustcVm.Apart.not_inRange hat hsmall (ctx h).fp.1.2 hp' hq
  · have hm : NoWrap (merkleA m0) merkleBytes := NativeRustcVm.NoWrap.sub hn (by native_decide)
    have he : (merkleA m0).toNat = (pA m0).toNat + merkleOff := by
      have hlt : merkleOff < whirBytes := by native_decide
      unfold NoWrap at hn
      exact NativeRustcVm.toNat_add_ofNat (by omega)
    have hsep : Apart (pA m0) stateBytes (merkleA m0) merkleBytes := by
      unfold Apart; rw [he]; exact .inl (Nat.add_le_add_left (by decide : stateBytes ≤ merkleOff) _)
    exact NativeRustcVm.Apart.not_inRange hsep hsmall hm hp' hq

/-- The OOD evaluation or batching scalar survives writes to the designated frame window and
callee stack, and to regions outside the frame. -/
theorem localEW_keep (h : NextLevelPre a s level w m0) (hf : NFr m0 m)
    {N o n j : Nat} (hN : 272 + N ≤ nextLevelStack) (hh : o + n ≤ 272) (hj : j + 24 ≤ 272)
    (hsep : j + 24 ≤ o ∨ o + n ≤ j)
    {d' : Mem 64} {R : BitVec 64 → Prop} (hs : SameOutside m.dmem d' R)
    (hR : ∀ q, R q → InRange (stackBelow m N) N q ∨ InRange (loc m0 o) n q ∨ outs m0 q)
    {x : EW} (hx : EWAt m.dmem (loc m0 j) x) : EWAt d' (loc m0 j) x := by
  have c := ctx h
  have hF := Nat.le_trans c.hF c.hN
  have hfr := base_noWrap (m0 := m0) hF
  have hjn := NativeRustcVm.NoWrap.sub hfr hj
  have hon := NativeRustcVm.NoWrap.sub hfr hh
  have hja : (loc m0 j).toNat = (base m0 272).toNat + j := by
    rw [loc_toNat hF (by omega), base_toNat hF]
  have hoa : (loc m0 o).toNat = (base m0 272).toNat + o := by
    rw [loc_toNat hF (by omega), base_toNat hF]
  refine ewAt_of_agree (regionAgree hs (by native_decide) fun q hq hq' ↦ ?_) le_rfl hx
  rcases hR q hq with hq | hq | hq
  · have hl := c.localOk hf hN hj
    exact NativeRustcVm.Apart.not_inRange hl.2.2.2.2.1 hjn
      (base_noWrap (c.stackOk hf hN).2.1) hq' hq
  · have ha : Apart (loc m0 j) 24 (loc m0 o) n := by unfold Apart; rw [hja, hoa]; omega
    exact NativeRustcVm.Apart.not_inRange ha hjn hon hq' hq
  · exact c.frame_outs _ hq (NativeRustcVm.InRange.of_sub hq' hfr hj)

end

public section

variable [Host] {a : NativeRustcVm.Region} {s : TState} {level : Whir.Level} {w : WhirStateW}
  {m0 : MachineData} {k : Nat} {point : Array EW} {qs : Array UInt64} {v : EW}

/-- Prepare the challenge's output pointer, squeeze it and retain the decoded queries. -/
theorem squeeze_suffix (hp : Placed code k) (h : NextLevelPre a s level w m0)
    (hsqz : ∀ sp, Spec (Labels.label NativeRustcVmArm.Vm.SpongeWSqueeze.entryLabel) (SqueezePre sp) (SqueezePost sp))
    {st : MachineState} {s8 : TState} (hpc : st.pc = Host.addrOf (k + b11Offset))
    (hf : NFr m0 st.data) (hr : QueryRegs m0 w st.data)
    (hpay : Payload m0 w point qs st.data.dmem) (hv : EWAt st.data.dmem (loc m0 0) v)
    (hts : TStateAt st.data.dmem (tA m0) a s8) {R : MachineState → Prop}
    (cont : ∀ (st' : MachineState), st'.pc = Host.addrOf (k + b12Offset) → NFr m0 st'.data →
      QueryRegs m0 w st'.data → Payload m0 w point qs st'.data.dmem →
      EWAt st'.data.dmem (loc m0 0) v → EWAt st'.data.dmem (loc m0 24) (sq s8).1 →
      TStateAt st'.data.dmem (tA m0) a (sq s8).2 → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have c := ctx h
  have hm := mF (rs := []) h hf
  refine blk hp h b11_in_code (by simp [b11]) suffix_b11 (wfF h hf) hm
    (by native_decide) rfl (by native_decide) hf hpc fun st1 hm1 hpc1 hf1 _ ↦ ?_
  have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq (wfF h hf) rfl
  have h19 := (Match.reg_eq hm hm1 (r := .X19) (v := .reg .X19) rfl rfl).trans hr.index
  have h20 := (congrArg UInt64.toBitVec (Match.reg_eq hm hm1 (r := .X20) (v := .reg .X20) rfl rfl)).trans hr.work
  have h21 := (Match.reg_eq hm hm1 (r := .X21) (v := .reg .X21) rfl rfl).trans hr.start
  have h22 := (Match.reg_eq hm hm1 (r := .X22) (v := .reg .X22) rfl rfl).trans hr.trans
  have h26 := (congrArg UInt64.toBitVec (Match.reg_eq hm hm1 (r := .X26) (v := .reg .X26) rfl rfl)).trans hr.glue
  have hx0 : st1.data.regs.X0.toBitVec = loc m0 24 := hm1.regs .X0 (.ptr 0 24) rfl
  have hx1 : st1.data.regs.X1.toBitVec = tA m0 :=
    (hm1.regs .X1 (.reg .X22) rfl).trans (congrArg UInt64.toBitVec hr.trans)
  have hts1 : TStateAt st1.data.dmem (tA m0) a s8 := hd ▸ hts
  have hle : 272 + squeezeStack ≤ nextLevelStack := by native_decide
  simp only [PcOk] at hpc1
  rw [Nat.add_assoc, b11_next] at hpc1
  refine tsqueezeWrites c hsqz hf1 hle kept_saved slots_le' hpc1
    (o := 24) (by native_decide) (by native_decide) hx0 hx1 hts1 fun m2 hf2 ht2 hlam hrs hs ↦ ?_
  have hV2 := localEW_keep h hf1 hle (o := 24) (n := 24) (j := 0) (by native_decide) (by native_decide) (by native_decide) hs
    (fun q hq ↦ by
      rcases hq with hq | hq | hq
      · exact .inr (.inl hq)
      · exact .inr (.inr (.inl (sponge_t h hq)))
      · exact .inl hq) (hd ▸ hv)
  have hP2 := payload_keep h hs (fun q hq ↦ by
    rcases hq with hq | hq | hq
    · exact .inl (suffixLocal h (by decide : 24 + 24 ≤ 272) hq)
    · exact .inr (.inl (sponge_t h hq))
    · exact .inl (suffixStack h hf1 hle hq)) (hd ▸ hpay)
  exact cont _ rfl hf2 ⟨(hrs .X19 rfl).trans h19, (congrArg UInt64.toBitVec (hrs .X20 rfl)).trans h20,
    (hrs .X21 rfl).trans h21, (hrs .X22 rfl).trans h22, (congrArg UInt64.toBitVec (hrs .X26 rfl)).trans h26⟩
    hP2 hV2 hlam ht2

end

end NativeRustcVmArm.Whir.NextLevel
