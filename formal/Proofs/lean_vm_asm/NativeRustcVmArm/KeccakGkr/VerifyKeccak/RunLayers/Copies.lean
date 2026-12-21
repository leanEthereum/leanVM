module

public import NativeRustcVmArm.KeccakGkr.VerifyKeccak.RunLayers.Basis
public import Bridge.NativeRustcVmArm.Code.Vm.Memcpy.Names
public import Bridge.Elf.Arm.Spec.Mem
public import NativeRustcVmArm.Transcript.Stack
public import NativeRustcVm.Tables.Same

/-! Move the first claim into its fixed and running frame slots. -/

namespace NativeRustcVmArm.KeccakGkr.VerifyKeccak.V6

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeRustcVmArm.Vm.VerifyKeccak
open NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Layout
open NativeRustcVm (Region InAny EWsAt addr_add_add addr_add_zero)
open NativeRustcVm.KeccakGkr (ClaimAt WeightsAt scratchBytes weightsOff weightsBytes wordEqOff claimBytes)
open LeanVM.Protocol.Verifier (keccakInputBase keccakInputWords)

public section

abbrev Memcpy [Host] := Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost

variable [Host] {k : Nat} {m0 m : MachineData} {a : Region} {s sj : TState} {inst values : Array EW}
  {first : KeccakClaimW} {iw : Array EW} {inputValue committed : EW} {R : MachineState → Prop}

private theorem copy (hmemcpy : Memcpy) {ds : List Directive} {j : Nat} {S : SState}
    {dst src : BitVec 64} {n : Nat}
    (hk : ds.IsInfixAt Host.prog j) (hx : exec ds bodyS = some (S, .call NativeRustcVmArm.Vm.Memcpy.entryLabel))
    (hs : StackOk m0 verifyKeccakStack)
    (hb : Body m0 m) (hr : LayerRegs m0 m)
    (hm0 : S.mem = []) (hsp : S.sp = .ptr 0 0) (hkeep : Keeps bodyS S = true)
    (hargs : ∀ st, Match (bodyEnv m0 m) S st →
      st.regs.X0.toBitVec = dst ∧ st.regs.X1.toBitVec = src ∧ st.regs.X2.toNat = n)
    (hdst : (⟨dst, n⟩ : Region).Ok m.dmem) (hsrc : (⟨src, n⟩ : Region).Ok m.dmem)
    (hap : Apart dst n src n)
    (hbody : ∀ st m', Body m0 st → Saved st m' → SameOutside st.dmem m'.dmem (InRange dst n) → Body m0 m')
    (cont : ∀ m', Body m0 m' → LayerRegs m0 m' →
      NativeRustcVm.BytesAt m'.dmem dst (bytesOf m.dmem src n) →
      SameOutside m.dmem m'.dmem (InRange dst n) → Kept m.dmem m'.dmem →
      Eventually (step1 Host.exe) R ⟨m', Host.addrOf (j + ds.length)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf j⟩ := by
  have hwf := body_wf hs hb
  have hm := body_match hs hb
  refine exec_then hk hx hwf hm fun st hm' hpc ↦ ?_
  obtain ⟨e0, e1, e2⟩ := hargs st.data hm'
  have hd : st.data.dmem = m.dmem := hm'.dmem_eq hwf hm0
  have hb' := body_step hs hb hwf hm' hsp (by rw [hm0]; rfl) (keeps_frame hkeep)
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
    (hb : Body m0 m) (hr : LayerRegs m0 m)
    (hm0 : S.mem = []) (hsp : S.sp = .ptr 0 0) (hkeep : Keeps bodyS S = true)
    (hargs : ∀ st, Match (bodyEnv m0 m) S st →
      st.regs.X0.toBitVec = loc m0 dst ∧ st.regs.X1.toBitVec = loc m0 src ∧ st.regs.X2.toNat = claimBytes)
    (hdst : dst + claimBytes ≤ 3712) (hsrc : src + claimBytes ≤ 3712)
    (hap : dst + claimBytes ≤ src ∨ src + claimBytes ≤ dst)
    (cont : ∀ m', Body m0 m' → LayerRegs m0 m' →
      NativeRustcVm.BytesAt m'.dmem (loc m0 dst) (bytesOf m.dmem (loc m0 src) claimBytes) →
      SameOutside m.dmem m'.dmem (InRange (loc m0 dst) claimBytes) → Kept m.dmem m'.dmem →
      Eventually (step1 Host.exe) R ⟨m', Host.addrOf (j + ds.length)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf j⟩ := by
  refine copy hmemcpy hk hx hs hb hr hm0 hsp hkeep hargs (loc_ok hs hb (hdst.trans (by decide)))
    (loc_ok hs hb (hsrc.trans (by decide))) ?_ ?_ cont
  · unfold Apart
    rw [loc_toNat hs (by omega), loc_toNat hs (by omega)]
    omega
  · intro st m' hb' hv hw
    refine hb'.callIn (N' := 0) (lo := dst) (n := claimBytes) (outs' := fun _ ↦ False) hs.2.1 frame_le
      (by omega) keep_cs (fun p hp ↦ ⟨slots_fit p hp, Or.inr (hdst.trans (slots_lower p hp))⟩)
      (fun _ h ↦ h.elim) (fun _ h ↦ body_outside hs ha h) hv (NativeRustcVm.SameOutside.mono hw ?_)
    exact fun _ h ↦ Or.inr (Or.inl h)

omit [Host] in
private theorem claim_copy {d d' : DataMem} {src dst : BitVec 64} (h : ClaimAt d src first)
    (hc : NativeRustcVm.BytesAt d' dst (bytesOf d src claimBytes)) : ClaimAt d' dst first := by
  obtain ⟨hv, hmu, hp⟩ := h
  have move : ∀ {o : Nat} {N : Nat} {xs : List EW}, NativeRustcVm.BufEWAt d (src + BitVec.ofNat 64 o) N xs →
      o + 8 + 24 * N ≤ claimBytes → NativeRustcVm.BufEWAt d' (dst + BitVec.ofNat 64 o) N xs := by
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
    (hs : Same d d' p claimBytes) : ClaimAt d' p first :=
  ⟨EWAt.of_same h.1 hs (by decide), BufEWAt.of_same h.2.1 (hs.sub (o := 24) (k := 392) (by decide)) (by decide),
    BufEWAt.of_same h.2.2 (hs.sub (o := 416) (k := 728) (by decide)) (by decide)⟩

omit [Host] in
private theorem frameCopySame (hs : StackOk m0 verifyKeccakStack)
    {d d' : DataMem} {dst n : Nat} (hd : dst + n ≤ 3792)
    (hc : SameOutside d d' (InRange (loc m0 dst) n)) :
    SameOutside d d' (InRange (base m0 3792) 3792) := by
  refine NativeRustcVm.SameOutside.mono hc fun q hq ↦ ?_
  have hw := base_noWrap (m0 := m0) (frame_le.trans hs.2.1)
  exact NativeRustcVmArm.Transcript.inRange_sub hw (by
    rw [loc_toNat hs (by omega), base_toNat (frame_le.trans hs.2.1)]; omega) (by
    rw [loc_toNat hs (by omega), base_toNat (frame_le.trans hs.2.1)]; omega) hq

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
theorem sc_ok [Kraken.Labels] (ha : Areas m0 verifyKeccakStack (outputs m0) (inputs a inst values m0)) :
    (⟨scA m0, scratchBytes⟩ : Region).Ok m0.dmem :=
  Areas.ok ha (.inl (by simp [outputs]))

private theorem copy_ts (hs : StackOk m0 verifyKeccakStack)
    (ha : Areas m0 verifyKeccakStack (outputs m0) (inputs a inst values m0))
    {d d' : DataMem} (ht : TStateAt d (tA m0) a sj) (hk : Kept d d')
    (hc : SameOutside d d' (InRange (base m0 3792) 3792)) :
    TStateAt d' (tA m0) a sj := by
  have htMem : (⟨tA m0, tstateBytes⟩ : Region) ∈ outputs m0 := by simp [outputs]
  have haMem : a ∈ inputs a inst values m0 := by simp [inputs]
  refine ht.frame hk (fun q hq ↦ ?_) hc
  refine ⟨fun h ↦ body_outside hs ha ⟨_, htMem, h⟩ hq, ?_⟩
  exact NativeRustcVm.Apart.not_inRange
    (apart_frame hs.2.1 frame_le (Areas.stack_rs ha haMem).symm).symm
    (base_noWrap (frame_le.trans hs.2.1)) (Areas.ok ha (.inr haMem)).2 hq

private theorem frameCopy_scratch (hs : StackOk m0 verifyKeccakStack)
    (ha : Areas m0 verifyKeccakStack (outputs m0) (inputs a inst values m0))
    {d d' : DataMem} {o n : Nat} (hon : o + n ≤ scratchBytes)
    (hc : SameOutside d d' (InRange (base m0 3792) 3792)) :
    Same d d' (off (scA m0) o) n := by
  refine Same.of_sameOutside hc fun j hj hq ↦ ?_
  have hw : NativeRustcVm.NoWrap (scA m0) scratchBytes := (sc_ok ha).2
  have hN : scratchBytes ≤ 2 ^ 64 := by decide
  have hin := NativeRustcVm.inRange_add (a := off (scA m0) o) hj (by omega)
  exact body_outside hs ha ⟨⟨scA m0, scratchBytes⟩, by simp [outputs], scratch_in hw hon hin⟩ hq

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

/-- Save the fixed claim at 248 and initialize the running claim at 1392. -/
theorem runCopies (hp : Placed code k) (hpre : VerifyKeccakPre a s inst values m0) (hcp : Memcpy)
    (h : BeforeCopies a inst m0 m sj first iw inputValue committed)
    (cont : ∀ m', LayerState a inst m0 m' sj first first iw inputValue committed →
      Eventually (step1 Host.exe) R ⟨m', Host.addrOf (k + b17Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b14Offset)⟩ := by
  have hs := hpre.1
  have ha := mainAreas hpre
  refine copyLocal hcp (dst := 2544) (src := 1400) (b14_in_code.trans hp.1 (by simp [b14])) e14
    hs ha h.body h.regs rfl rfl (by decide) (fun st hm ↦ ?_) (by decide) (by decide) (by decide)
    fun m1 hb1 hr1 hc1 hw1 hk1 ↦ ?_
  · refine ⟨match_loc (r := .X0) (o := 2544) hm rfl, ?_,
      match_litNat (r := .X2) hm rfl (by decide : claimBytes < 2 ^ 64)⟩
    have e23 : (bodyEnv m0 m).regs .X23 = loc m0 1392 := h.returnPtr
    have he := hm.regs .X1 _ rfl
    sym_simp at he
    exact he.trans (by rw [e23]; exact addr_add_add _ _ _)
  have temp1 := claim_copy h.firstAt hc1
  refine copyLocal hcp (dst := 248) (src := 2544) (b15_in_code.trans hp.1 (by simp [b15])) e15
    hs ha hb1 hr1 rfl rfl (by decide)
    (fun _ hm ↦ ⟨match_loc (r := .X0) (o := 248) hm rfl, match_loc (r := .X1) (o := 2544) hm rfl,
      match_litNat (r := .X2) hm rfl (by decide : claimBytes < 2 ^ 64)⟩)
    (by decide) (by decide) (by decide) fun m2 hb2 hr2 hc2 hw2 hk2 ↦ ?_
  have first2 := claim_copy temp1 hc2
  have temp2 := claim_same temp1 (local_same hs (by decide) (by decide) (by decide) hw2)
  refine copyLocal hcp (dst := 1392) (src := 2544) (b16_in_code.trans hp.1 (by simp [b16])) e16
    hs ha hb2 hr2 rfl rfl (by decide)
    (fun _ hm ↦ ⟨match_loc (r := .X0) (o := 1392) hm rfl, match_loc (r := .X1) (o := 2544) hm rfl,
      match_litNat (r := .X2) hm rfl (by decide : claimBytes < 2 ^ 64)⟩)
    (by decide) (by decide) (by decide) fun m3 hb3 hr3 hc3 hw3 hk3 ↦ ?_
  have first3 := claim_same first2 (local_same hs (by decide) (by decide) (by decide) hw3)
  have claim3 := claim_copy temp2 hc3
  have hframe := NativeRustcVm.SameOutside.trans' (frameCopySame hs (by decide) hw1)
    (NativeRustcVm.SameOutside.trans' (frameCopySame hs (by decide) hw2) (frameCopySame hs (by decide) hw3))
  have hts := copy_ts hs ha h.ts (fun q hq ↦ hk3 q (hk2 q (hk1 q hq))) hframe
  have hfw : WeightsAt m3.dmem (scA m0) first := by
    have hs0 := frameCopy_scratch hs ha (o := 0) (n := weightsBytes) (by decide) hframe
    rw [show off (scA m0) 0 = scA m0 from addr_add_zero _] at hs0
    exact ⟨h.firstWeights.1, NativeRustcVm.Tables.EWsAt.of_same h.firstWeights.2 hs0
      (by rw [Array.length_toList, h.firstWeights.1]; decide)⟩
  have hiw := frameCopy_scratch hs ha (o := wordEqOff + 24 * keccakInputBase)
    (n := 24 * keccakInputWords) (by decide) hframe
  have local_eq {o : Nat} (ho : o + 24 ≤ 3792)
      (h1 : 3688 ≤ o ∨ o + 24 ≤ 2544) (h2 : 1392 ≤ o ∨ o + 24 ≤ 248)
      (h3 : 2536 ≤ o ∨ o + 24 ≤ 1392) : Same m.dmem m3.dmem (loc m0 o) 24 :=
    (local_same hs (by decide) ho h1 hw1).trans
      ((local_same hs (by decide) ho h2 hw2).trans (local_same hs (by decide) ho h3 hw3))
  have hin := EWAt.of_same h.inputAt (local_eq (by decide) (by decide) (by decide) (by decide)) le_rfl
  have hcomm := EWAt.of_same h.committedAt (local_eq (by decide) (by decide) (by decide) (by decide)) le_rfl
  have hnext : b14Offset + b14.length + b15.length + b16.length = b17Offset := rfl
  rw [show k + b14Offset + b14.length + b15.length + b16.length = k + b17Offset by omega]
  exact cont m3 ⟨hb3, hr3, hts, first3, claim3, hfw,
    NativeRustcVm.Tables.EWsAt.of_same h.inputsAt hiw (by rw [Array.length_toList, h.inputSize]),
    h.inputSize, h.firstSize, h.firstSize, hin, hcomm⟩

end

end NativeRustcVmArm.KeccakGkr.VerifyKeccak.V6
