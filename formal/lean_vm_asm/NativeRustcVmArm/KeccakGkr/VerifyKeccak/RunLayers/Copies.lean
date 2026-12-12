module

public import NativeRustcVmArm.KeccakGkr.VerifyKeccak.RunLayers.Basis
public import NativeRustcVmArm.Code.Vm.Memcpy.Names
public import Elf.Arm.Spec.Mem
public import NativeRustcVmArm.Transcript.Stack
public import NativeRustcVm.Tables.Same

/-! Move the first claim into its two frame slots and initialize the running bit weights. -/

namespace NativeRustcVmArm.KeccakGkr.VerifyKeccak.V6

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeRustcVmArm.Vm.VerifyKeccak
open NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Layout
open NativeRustcVm (Region InAny EWsAt addr_add_add addr_add_zero)
open NativeRustcVm.KeccakGkr (ClaimAt WeightsAt scratchBytes weightsOff weightsBytes wordEqOff claimBytes)
open LeanVM.Protocol.Verifier (keccakInputBase keccakInputWords)

public section

abbrev Memcpy [Host] := Spec (Labels.label NativeRustcVmArm.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost

variable [Host] {k : Nat} {m0 m : MachineData} {a : Region} {s sj : TState} {inst values : Array EW}
  {first : KeccakClaimW} {iw : Array EW} {inputValue committed : EW} {R : MachineState → Prop}

private theorem copy (hmemcpy : Memcpy) {ds : List Directive} {j : Nat} {S : SState}
    {dst src : BitVec 64} {n : Nat}
    (hk : ds.IsInfixAt Host.prog j) (hx : exec ds bodyS = some (S, .call NativeRustcVmArm.Vm.Memcpy.entryLabel))
    (hs : StackOk m0 verifyKeccakStack) (ha : Areas m0 verifyKeccakStack (outputs m0) (inputs a inst values m0))
    (hb : Body m0 m) (hr : LayerRegs m0 m inst inputValue committed)
    (hm0 : S.mem = []) (hsp : S.sp = .ptr 0 0) (hkeep : Keeps bodyS S = true)
    (hargs : ∀ st, Match (bodyEnv m0 m) S st →
      st.regs.X0.toBitVec = dst ∧ st.regs.X1.toBitVec = src ∧ st.regs.X2.toNat = n)
    (hdst : (⟨dst, n⟩ : Region).Ok m.dmem) (hsrc : (⟨src, n⟩ : Region).Ok m.dmem)
    (hap : Apart dst n src n)
    (hbody : ∀ st m', Body m0 st → Saved st m' → SameOutside st.dmem m'.dmem (InRange dst n) → Body m0 m')
    (cont : ∀ m', Body m0 m' → LayerRegs m0 m' inst inputValue committed →
      NativeRustcVm.BytesAt m'.dmem dst (bytesOf m.dmem src n) →
      SameOutside m.dmem m'.dmem (InRange dst n) → Kept m.dmem m'.dmem →
      Eventually (step1 Host.exe) R ⟨m', Host.addrOf (j + ds.length)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf j⟩ := by
  have hwf := body_wf hs ha hb
  have hm := body_match hs hb
  refine exec_then hk hx hwf hm fun st hm' hpc ↦ ?_
  obtain ⟨e0, e1, e2⟩ := hargs st.data hm'
  have hd : st.data.dmem = m.dmem := hm'.dmem_eq hwf hm0
  have hb' := hb.ofBlock hm hm' hwf rfl hm0 (by rw [hsp]; rfl) (by simp)
  have hr' := hr.mono (regs_kept hm hm' hkeep)
  have hp : MemcpyPre st.data := by
    unfold MemcpyPre; rw [e0, e1, e2, hd]
    exact ⟨hdst.1, hsrc.1, hdst.2, hsrc.2, hap⟩
  refine call_then hpc hmemcpy hp fun st' hpc' hpost ↦ ?_
  obtain ⟨-, hcp, hc, hsave⟩ := hpost
  rw [e0, e1, e2, hd] at hcp
  rw [e0, e2] at hc
  exact Bus.Gkr.at_pc hpc' (cont st'.data (hbody _ _ hb' hsave hc)
    (hr'.mono fun r h ↦ hsave.1 r (layer_callee r h)) hcp (hd ▸ hc) (hd ▸ hsave.2.2))

private theorem copyLocal (hmemcpy : Memcpy) {ds : List Directive} {j : Nat} {S : SState}
    {dst src : Nat} (hk : ds.IsInfixAt Host.prog j)
    (hx : exec ds bodyS = some (S, .call NativeRustcVmArm.Vm.Memcpy.entryLabel))
    (hs : StackOk m0 verifyKeccakStack) (ha : Areas m0 verifyKeccakStack (outputs m0) (inputs a inst values m0))
    (hb : Body m0 m) (hr : LayerRegs m0 m inst inputValue committed)
    (hm0 : S.mem = []) (hsp : S.sp = .ptr 0 0) (hkeep : Keeps bodyS S = true)
    (hargs : ∀ st, Match (bodyEnv m0 m) S st →
      st.regs.X0.toBitVec = loc m0 dst ∧ st.regs.X1.toBitVec = loc m0 src ∧ st.regs.X2.toNat = 768)
    (hdst : dst + 768 ≤ 2480) (hsrc : src + 768 ≤ 2480) (hap : dst + 768 ≤ src ∨ src + 768 ≤ dst)
    (cont : ∀ m', Body m0 m' → LayerRegs m0 m' inst inputValue committed →
      NativeRustcVm.BytesAt m'.dmem (loc m0 dst) (bytesOf m.dmem (loc m0 src) 768) →
      SameOutside m.dmem m'.dmem (InRange (loc m0 dst) 768) → Kept m.dmem m'.dmem →
      Eventually (step1 Host.exe) R ⟨m', Host.addrOf (j + ds.length)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf j⟩ := by
  refine copy hmemcpy hk hx hs ha hb hr hm0 hsp hkeep hargs (loc_ok hs hb (by omega))
    (loc_ok hs hb (by omega)) ?_ ?_ cont
  · unfold Apart
    rw [loc_nat hs (by omega), loc_nat hs (by omega)]
    omega
  · intro st m' hb' hv hw
    refine hb'.callIn (N' := 0) (lo := dst) (n := 768) (outs' := fun _ ↦ False) hs.2.1 frame_le
      (by omega) (by simp) (fun p hp ↦ ⟨slots_fit p hp, Or.inr (hdst.trans (slots_lower p hp))⟩)
      (fun _ h ↦ h.elim) (fun _ h ↦ body_outside hs ha h) hv (NativeRustcVm.SameOutside.mono hw ?_)
    exact fun _ h ↦ Or.inr (Or.inl h)

omit [Host] in
private theorem claim_copy {d d' : DataMem} {src dst : BitVec 64} (h : ClaimAt d src first)
    (hc : NativeRustcVm.BytesAt d' dst (bytesOf d src 768)) : ClaimAt d' dst first := by
  obtain ⟨hv, hmu, hp⟩ := h
  have move : ∀ {o : Nat} {N : Nat} {xs : List EW}, NativeRustcVm.BufEWAt d (src + BitVec.ofNat 64 o) N xs →
      o + 8 + 16 * N ≤ 768 → NativeRustcVm.BufEWAt d' (dst + BitVec.ofNat 64 o) N xs := by
    intro o N xs hN hle
    obtain ⟨hs, hw, he⟩ := hN
    refine ⟨hs, bytes_copy hw hc (by rw [NativeRustcVm.length_wordBytes]; omega), ?_⟩
    rw [addr_add_add] at he ⊢
    exact bytes_copy he hc (by rw [NativeRustcVm.length_ewsBytes]; omega)
  refine ⟨?_, move hmu (by decide), move hp (by decide)⟩
  have he := bytes_copy (o := 0) (by rw [addr_add_zero]; exact hv) hc
    (by rw [NativeRustcVm.length_ewBytes]; decide)
  rwa [addr_add_zero] at he

omit [Host] in
theorem claim_same {d d' : DataMem} {p : BitVec 64} (h : ClaimAt d p first)
    (hs : Same d d' p 768) : ClaimAt d' p first :=
  ⟨EWAt.of_same h.1 hs (by decide), BufEWAt.of_same h.2.1 (hs.sub (o := 16) (k := 264) (by decide)) (by decide),
    BufEWAt.of_same h.2.2 (hs.sub (o := 280) (k := 488) (by decide)) (by decide)⟩

omit [Host] in
private theorem local_same (hs : StackOk m0 verifyKeccakStack) {d d' : DataMem} {dst n o k : Nat}
    (hd : dst + n ≤ 2576) (ho : o + k ≤ 2576) (ha : dst + n ≤ o ∨ o + k ≤ dst)
    (hc : SameOutside d d' (InRange (loc m0 dst) n)) : Same d d' (loc m0 o) k := by
  refine Same.of_sameOutside hc fun j hj hq ↦ ?_
  rw [show loc m0 o + BitVec.ofNat 64 j = loc m0 (o + j) from addr_add_add _ _ _] at hq
  exact Bus.Gkr.not_loc (frame_le.trans hs.2.1) hd (by omega) (by omega) hq

omit [Host] in
private theorem frameCopySame (hs : StackOk m0 verifyKeccakStack)
    {d d' : DataMem} {dst n : Nat} (hd : dst + n ≤ 2576)
    (hc : SameOutside d d' (InRange (loc m0 dst) n)) :
    SameOutside d d' (InRange (base m0 2576) 2576) := by
  refine NativeRustcVm.SameOutside.mono hc fun q hq ↦ ?_
  have hw := base_noWrap (m0 := m0) (frame_le.trans hs.2.1)
  exact NativeRustcVmArm.Transcript.inRange_sub hw (by
    rw [loc_nat hs (by omega), base_toNat (frame_le.trans hs.2.1)]; omega) (by
    rw [loc_nat hs (by omega), base_toNat (frame_le.trans hs.2.1)]; omega) hq

omit [Host] in
private theorem copyWeights {d d' : DataMem} {src dst : BitVec 64} (h : WeightsAt d src first)
    (hc : NativeRustcVm.BytesAt d' dst (bytesOf d src weightsBytes)) : WeightsAt d' dst first := by
  refine ⟨h.1, ?_⟩
  have := bytes_copy (o := 0) (by rw [addr_add_zero]; exact h.2) hc
    (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList, h.1]; decide)
  rwa [addr_add_zero] at this

omit [Host] in
/-- The address of a nonempty subregion of scratch does not wrap. -/
theorem scratch_nat (hw : NoWrap (scA m0) scratchBytes) {o : Nat} (ho : o < scratchBytes) :
    (off (scA m0) o).toNat = (scA m0).toNat + o := by
  unfold NoWrap at hw
  exact NativeRustcVm.toNat_add_ofNat (by omega)

omit [Host] in
theorem scratch_in (hw : NoWrap (scA m0) scratchBytes) {o n : Nat}
    (hon : o + n ≤ scratchBytes) {q : BitVec 64}
    (hq : InRange (off (scA m0) o) n q) : InRange (scA m0) scratchBytes q := by
  have hn : n ≠ 0 := by
    intro h
    subst n
    exact (Nat.not_lt_zero _ hq)
  have ho := scratch_nat hw (show o < scratchBytes by omega)
  exact NativeRustcVmArm.Transcript.inRange_sub hw (by omega) (by omega) hq

omit [Host] in
theorem scratch_same (hw : NoWrap (scA m0) scratchBytes) {d d' : DataMem} {src n dst k : Nat}
    (hs : src + n ≤ scratchBytes) (hd : dst + k ≤ scratchBytes)
    (ha : src + n ≤ dst ∨ dst + k ≤ src)
    (hc : SameOutside d d' (InRange (off (scA m0) dst) k)) :
    Same d d' (off (scA m0) src) n := by
  refine Same.of_sameOutside hc fun j hj hq ↦ ?_
  rw [show off (scA m0) src + BitVec.ofNat 64 j = scA m0 + BitVec.ofNat 64 (src + j) from addr_add_add _ _ _] at hq
  exact NativeRustcVm.not_inRange_sub hw hd (by omega) (by omega) hq

omit [Host] in
theorem sc_ok [Labels] (ha : Areas m0 verifyKeccakStack (outputs m0) (inputs a inst values m0)) :
    (⟨scA m0, scratchBytes⟩ : Region).Ok m0.dmem :=
  Areas.ok ha (.inl (by simp [outputs]))

private theorem copy_ts (hs : StackOk m0 verifyKeccakStack)
    (ha : Areas m0 verifyKeccakStack (outputs m0) (inputs a inst values m0))
    {d d' : DataMem} (ht : TStateAt d (tA m0) a sj) (hk : Kept d d')
    (hc : SameOutside d d' (fun q ↦ InRange (base m0 2576) 2576 q ∨ InRange (scA m0) scratchBytes q)) :
    TStateAt d' (tA m0) a sj := by
  have htMem : (⟨tA m0, tstateBytes⟩ : Region) ∈ outputs m0 := by simp [outputs]
  have haMem : a ∈ inputs a inst values m0 := by simp [inputs]
  have hcMem : (⟨scA m0, scratchBytes⟩ : Region) ∈ outputs m0 := by simp [outputs]
  refine ht.frame hk (fun q hq ↦ ?_) hc
  rcases hq with hq | hq
  · refine ⟨fun h ↦ body_outside hs ha ⟨_, htMem, h⟩ hq, ?_⟩
    exact NativeRustcVm.Apart.not_inRange
      (apart_frame hs.2.1 frame_le (Areas.stack_rs ha haMem).symm).symm
      (base_noWrap (frame_le.trans hs.2.1)) (Areas.ok ha (.inr haMem)).2 hq
  · refine ⟨?_, NativeRustcVm.Apart.not_inRange (Areas.apart_rs ha hcMem haMem)
      (sc_ok ha).2 (Areas.ok ha (.inr haMem)).2 hq⟩
    exact NativeRustcVm.Apart.not_inRange (Areas.apart_ws ha (i := 1) (j := 0)
      (by simp [outputs] : 1 < (outputs m0).length) (by simp [outputs] : 0 < (outputs m0).length) (by decide))
      (sc_ok ha).2 (Areas.ok ha (.inl htMem)).2 hq

private theorem frameCopy_scratch (hs : StackOk m0 verifyKeccakStack)
    (ha : Areas m0 verifyKeccakStack (outputs m0) (inputs a inst values m0))
    {d d' : DataMem} {o n : Nat} (hon : o + n ≤ scratchBytes)
    (hc : SameOutside d d' (InRange (base m0 2576) 2576)) :
    Same d d' (off (scA m0) o) n := by
  refine Same.of_sameOutside hc fun j hj hq ↦ ?_
  have hw : NativeRustcVm.NoWrap (scA m0) scratchBytes := (sc_ok ha).2
  have hN : scratchBytes ≤ 2 ^ 64 := by decide
  have hin := NativeRustcVm.inRange_add (a := off (scA m0) o) hj (by omega)
  exact body_outside hs ha ⟨⟨scA m0, scratchBytes⟩, by simp [outputs], scratch_in hw hon hin⟩ hq

private theorem scratchCopy_frame (hs : StackOk m0 verifyKeccakStack)
    (ha : Areas m0 verifyKeccakStack (outputs m0) (inputs a inst values m0))
    {d d' : DataMem} (hc : SameOutside d d' (InRange (scA m0) scratchBytes)) :
    Same d d' (loc m0 168) 768 ∧ Same d d' (loc m0 936) 768 := by
  have hsc : (⟨scA m0, scratchBytes⟩ : Region) ∈ outputs m0 := by simp [outputs]
  have h : Same d d' (base m0 2576) 2576 :=
    Same.of_sameOutside hc fun j hj hc' ↦
      body_outside hs ha ⟨_, hsc, hc'⟩ (NativeRustcVm.inRange_add hj (by decide))
  exact ⟨h.sub (o := 168) (k := 768) (by decide), h.sub (o := 936) (k := 768) (by decide)⟩

theorem match_loc {st : MachineData} {S : SState} {r : XReg} {o : Nat}
    (hm : Match (bodyEnv m0 m) S st) (hr : S.reg r = some (.ptr 0 (Int.ofNat o))) :
    (st.regs.getXReg r).toBitVec = loc m0 o := by
  rw [hm.regs r _ hr]
  simp only [Sym.eval]
  rfl

theorem match_litNat {env : Env} {st : MachineData} {S : SState} {r : XReg} {n : Nat}
    (hm : Match env S st) (hr : S.reg r = some (.lit n)) (hn : n < 2 ^ 64) :
    (st.regs.getXReg r).toNat = n := by
  rw [← UInt64.toNat_toBitVec, hm.regs r _ hr]
  simp only [Sym.eval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

/-- Four calls: move `first`, duplicate it into the running slot, and copy its weights. -/
theorem runCopies (hp : Placed code k) (hpre : VerifyKeccakPre a s inst values m0) (hcp : Memcpy)
    (h : BeforeCopies a inst m0 m sj first iw inputValue committed)
    (cont : ∀ m', LayerState a inst m0 m' sj first first iw inputValue committed →
      Eventually (step1 Host.exe) R ⟨m', Host.addrOf (k + b20Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b16Offset)⟩ := by
  have hs := hpre.1
  have ha := mainAreas hpre
  refine copyLocal hcp (dst := 1712) (src := 944) (b16_in_code.trans hp.1 (by simp [b16])) e16
    hs ha h.body h.regs rfl rfl (by decide) (fun st hm ↦ ?_) (by decide) (by decide) (by decide)
    fun m1 hb1 hr1 hc1 hw1 hk1 ↦ ?_
  · refine ⟨match_loc (r := .X0) (o := 1712) hm rfl, ?_,
      match_litNat (r := .X2) hm rfl (by decide : 768 < 2 ^ 64)⟩
    have e27 : (bodyEnv m0 m).regs .X27 = loc m0 936 := h.regs.x27
    have he := hm.regs .X1 _ rfl
    sym_simp at he
    exact he.trans (by rw [e27]; exact addr_add_add _ _ _)
  have first1 := claim_copy h.firstAt hc1
  refine copyLocal hcp (dst := 168) (src := 1712) (b17_in_code.trans hp.1 (by simp [b17])) e17
    hs ha hb1 hr1 rfl rfl (by decide)
    (fun _ hm ↦ ⟨match_loc (r := .X0) (o := 168) hm rfl, match_loc (r := .X1) (o := 1712) hm rfl,
      match_litNat (r := .X2) hm rfl (by decide : 768 < 2 ^ 64)⟩)
    (by decide) (by decide) (by decide) fun m2 hb2 hr2 hc2 hw2 hk2 ↦ ?_
  have first2 := claim_copy first1 hc2
  have temp2 := claim_same first1 (local_same hs (by decide) (by decide) (by decide) hw2)
  refine copyLocal hcp (dst := 936) (src := 1712) (b18_in_code.trans hp.1 (by simp [b18])) e18
    hs ha hb2 hr2 rfl rfl (by decide)
    (fun _ hm ↦ ⟨match_loc (r := .X0) (o := 936) hm rfl, match_loc (r := .X1) (o := 1712) hm rfl,
      match_litNat (r := .X2) hm rfl (by decide : 768 < 2 ^ 64)⟩)
    (by decide) (by decide) (by decide) fun m3 hb3 hr3 hc3 hw3 hk3 ↦ ?_
  have first3 := claim_same first2 (local_same hs (by decide) (by decide) (by decide) hw3)
  have claim3 := claim_copy temp2 hc3
  have hframe := NativeRustcVm.SameOutside.trans' (frameCopySame hs (by decide) hw1)
    (NativeRustcVm.SameOutside.trans' (frameCopySame hs (by decide) hw2) (frameCopySame hs (by decide) hw3))
  have hwsc := (sc_ok ha).2
  have hsc := outer_ok ha hb3 (r := ⟨scA m0, scratchBytes⟩) (.inl (by simp [outputs]))
  have hsrc : (⟨scA m0, weightsBytes⟩ : Region).Ok m3.dmem := by
    obtain ⟨hm, hn⟩ := hsc
    have hle : 0 + weightsBytes ≤ scratchBytes := by decide
    have hm' := hm.sub (o := 0) hle
    have hn' := hn.sub (o := 0) hle
    rw [addr_add_zero] at hm' hn'
    exact ⟨hm', hn'⟩
  have hdst : (⟨off (scA m0) weightsOff, weightsBytes⟩ : Region).Ok m3.dmem := by
    have hle : weightsOff + weightsBytes ≤ scratchBytes := by decide
    exact ⟨hsc.1.sub hle, hsc.2.sub hle⟩
  refine copy hcp (b19_in_code.trans hp.1 (by simp [b19])) e19 hs ha hb3 hr3 rfl rfl (by decide)
    (fun st hm ↦ ?_) hdst hsrc ?_ ?_ fun m4 hb4 hr4 hc4 hw4 hk4 ↦ ?_
  · have e19' : (bodyEnv m0 m3).regs .X19 = scA m0 := congrArg UInt64.toBitVec hr3.x19
    have e0 := hm.regs .X0 _ rfl
    have e1 := hm.regs .X1 _ rfl
    sym_simp at e0 e1
    rw [e19'] at e0 e1
    exact ⟨e0, e1, match_litNat (r := .X2) hm rfl (by decide : 25600 < 2 ^ 64)⟩
  · right
    rw [scratch_nat hwsc (by decide : weightsOff < scratchBytes)]
    rfl
  · intro st m' hb hv hw
    refine hb.call (N' := 0) hs.2.1 frame_le (by simp) slots_fit
      (fun q hq ↦ ⟨⟨scA m0, scratchBytes⟩, by simp [outputs], scratch_in hwsc (by decide) hq⟩)
      (fun _ h ↦ body_outside hs ha h) hv (NativeRustcVm.SameOutside.mono hw (fun _ h ↦ Or.inr h))
  have hscratch : SameOutside m3.dmem m4.dmem (InRange (scA m0) scratchBytes) :=
    NativeRustcVm.SameOutside.mono hw4 fun _ h ↦ scratch_in hwsc (by decide) h
  obtain ⟨hfirst, hclaim⟩ := scratchCopy_frame hs ha hscratch
  have hts := copy_ts hs ha h.ts (fun q hq ↦ hk4 q (hk3 q (hk2 q (hk1 q hq))))
    (NativeRustcVm.SameOutside.trans hframe hscratch)
  have hfirstW : WeightsAt m3.dmem (scA m0) first := by
    have hs0 := frameCopy_scratch hs ha (o := 0) (n := weightsBytes) (by decide) hframe
    rw [show off (scA m0) 0 = scA m0 from addr_add_zero _] at hs0
    exact ⟨h.firstWeights.1, NativeRustcVm.Tables.EWsAt.of_same h.firstWeights.2 hs0
      (by rw [Array.length_toList, h.firstWeights.1]; decide)⟩
  have hsaved := scratch_same hwsc (src := 0) (n := weightsBytes) (by decide) (by decide) (by decide) hw4
  rw [show off (scA m0) 0 = scA m0 from addr_add_zero _] at hsaved
  have hfirstW4 : WeightsAt m4.dmem (scA m0) first :=
    ⟨hfirstW.1, NativeRustcVm.Tables.EWsAt.of_same hfirstW.2 hsaved
      (by rw [Array.length_toList, hfirstW.1]; decide)⟩
  have hiw := (frameCopy_scratch hs ha (o := wordEqOff + 16 * keccakInputBase)
    (n := 16 * keccakInputWords) (by decide) hframe).trans
      (scratch_same hwsc (src := wordEqOff + 16 * keccakInputBase) (n := 16 * keccakInputWords)
        (by decide) (by decide) (by decide) hw4)
  exact cont m4 ⟨hb4, hr4, hts, claim_same first3 hfirst, claim_same claim3 hclaim,
    hfirstW4, copyWeights hfirstW hc4,
    NativeRustcVm.Tables.EWsAt.of_same h.inputsAt hiw (by rw [Array.length_toList, h.inputSize]),
    h.inputSize, h.firstSize, h.firstSize⟩

end

end NativeRustcVmArm.KeccakGkr.VerifyKeccak.V6
