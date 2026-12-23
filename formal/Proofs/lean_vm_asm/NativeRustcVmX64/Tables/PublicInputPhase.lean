module

public import NativeRustcVmX64.Tables.PublicInputPhase.Limbs
public import Bridge.NativeRustcVmX64.Code.Vm.LayoutWPlacement.Names
public import Bridge.NativeRustcVmX64.Code.Vm.Memset.Names
public import Bridge.NativeRustcVmX64.Code.Vm.SpongeWSqueeze.Names
public import NativeRustcVmX64.Bus.Common
public import Elf.X64.Got

/-! `public_input_phase` samples once, clears the tail of the cubic point, and appends the three
memory claims, returning `None` if any claim does not fit. -/

namespace NativeRustcVmX64.Tables.PublicInputPhase

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck
open NativeRustcVm.Transcript NativeVm.Model NativeRustcVm.Tables
open NativeRustcVmX64.Vm.PublicInputPhase
open NativeRustcVmX64.Bus.Gkr (Fr written_fb)
open NativeRustcVm.Layout (LayoutWAt layoutBytes Same ClaimsWAt claimsBytes claimCap)
open NativeRustcVm (EWAt)

public section

variable [Host] {k : Nat} {a : NativeRustcVm.Region} {s : TState} {L : LayoutW} {pub : Vector UInt64 4}
  {cs : Array ColumnClaimW} {m0 : MachineData}

omit [Host] in
private theorem cond31 {v : Nat} (hv : v ≤ 31) :
    (!CmpOp.apply .ult .W64 (BitVec.ofNat 64 v) 31#64 &&
      !CmpOp.apply .eq .W64 (BitVec.ofNat 64 v) 31#64) = false := by
  simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Bool.and_eq_false_iff,
    Bool.not_eq_false', decide_eq_true_eq, beq_iff_eq, Width.bits]
  rcases Nat.lt_or_eq_of_le hv with h | rfl
  · left; rw [Nat.mod_eq_of_lt (by omega)]; omega
  · right; rfl

omit [Host] in
private theorem len_max {v : Nat} {x : BitVec 64} (hx : x = BitVec.ofNat 64 v) (hv : v ≤ 31)
    {inst : Decidable (CmpOp.apply .ult .W64 x (BitVec.ofNat 64 1) = true)} :
    BinOp.apply .add .W64 x (@ite _ (CmpOp.apply .ult .W64 x (BitVec.ofNat 64 1) = true) inst
      (BitVec.ofNat 64 1) (BitVec.ofNat 64 0)) = BitVec.ofNat 64 (max v 1) := by
  subst hx
  apply BitVec.eq_of_toNat_eq
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.ult, BitVec.toNat_ofNat, Width.bits]
  split <;> rename_i hh <;> simp only [decide_eq_true_eq] at hh <;>
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega

private abbrev PlaceSpec := ∀ L, Spec (Labels.label NativeRustcVmX64.Vm.LayoutWPlacement.entryLabel)
  (LayoutWPlacementPre L) (LayoutWPlacementPost L)

private abbrev SetSpec := Spec (Labels.label NativeRustcVmX64.Vm.Memset.entryLabel) MemsetPre MemsetPost

private theorem placement (hp : Placed code k) (h : PublicInputPhasePre a s L pub cs m0)
    (hplace : PlaceSpec) (hmle : MleSpec) (hpush : PushSpec)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b2Offset)) (fr : St m0 8 st.data)
    (hbx : reg st.data .rbx = reg m0 .rcx) (h14 : reg st.data .r14 = reg m0 .rsi)
    (h15 : reg st.data .r15 = reg m0 .rdx) (hch : EWAt st.data.dmem (off (fb m0) 64) (chOf s))
    (hpt : PtW m0 st.data.dmem (chOf s) 3) (hcl : ClaimsWAt st.data.dmem (reg m0 .rcx) cs)
    (hts : TStateAt st.data.dmem (reg m0 .rdi) a { s with sponge := s.sponge.squeeze.2 }) :
    Eventually (step1 Host.exe) (PhaseReturn a s L pub cs m0) st := by
  have p := pre_parts h
  obtain ⟨hm2, h02, hr2⟩ := after_eq run_b2 ▸ ok_b2
  have hsmall := after_eq run_b2 ▸ retSlotCalls.2.1
  refine blk h fr (b2_in_code.trans hp.1 (by simp [b2])) run_b2 hm2 h02 hpc fun st1 fr1 mm hs1 hpc1 ↦ ?_
  have wf := wfF h fr (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + b2Offset + b2.length)).toBitVec)
  have e1di : reg st1.data .rdi = reg m0 .rsi :=
    (mm.regs _ _ (hr2 (.rdi, .reg .r14) (by simp))).trans h14
  have e1si : reg st1.data .rsi = 0#64 := mm.regs _ _ (hr2 (.rsi, .lit 0) (by simp))
  have hat := at_call h fr1
  have hle : F + layoutWPlacementStack ≤ N := by native_decide
  have hL : LayoutWAt st1.data.dmem (reg m0 .rsi) L :=
    NativeRustcVm.Tables.LayoutWAt.of_same p.2.2.2.2.2.2.2.1 (same_in h fr1 p.2.2.2.2.2.2.1)
  have hpre : LayoutWPlacementPre L st1.data := by
    unfold LayoutWPlacementPre
    rw [e1di, e1si]
    exact ⟨(ctx h N_ge).stackOk hat hle, by native_decide, hL,
      (readIn_call h fr1 hle p.2.2.2.2.2.2.1).1⟩
  refine Fr.call p.1 N_ge (c := 0) (lo := 0) (len := 0) (by omega) (by simpa using hle)
    (fun p hp ↦ ⟨Nat.zero_le _, Nat.zero_le _, slots_le p hp⟩) (by omega)
    (fun _ hq ↦ outs_not_frame h hq) (X := fun _ ↦ False) (fun _ hq ↦ hq.elim) (hplace L) fr1 hpc1
    hpre (fun m' hq ↦ ⟨NativeRustcVm.SameOutside.mono hq.2.2.1 fun _ hq' ↦ hq'.elim, hq.2.2.2⟩)
    fun m2 fr2 hpost _ hcs2 ↦ ?_
  have hvc := hpost.1
  rw [e1si] at hvc
  have hvc' : reg m2 .rax = BitVec.ofNat 64 (vcOf L) := by rw [hvc]; rfl
  have hd2 : m2.dmem = st1.data.dmem := Std.ExtHashMap.ext_getElem? fun q ↦ by
    rw [← Std.ExtHashMap.get?_eq_getElem?, ← Std.ExtHashMap.get?_eq_getElem?]
    exact hpost.2.2.1 q id
  obtain ⟨hm3, he3, hr3⟩ := after_eq run_b3 ▸ ok_b3
  refine blk h fr2 (st := ⟨m2, _⟩) (b3_in_code.trans hp.1 (by simp [b3])) run_b3 hm3
    (by rw [he3]; simp) rfl fun st3 fr3 mm3 _ hc ↦ ?_
  have hd3 : st3.data.dmem = m2.dmem := mm3.dmem_eq (wfF h fr2) he3
  obtain ⟨_, hF⟩ := NativeRustcVmX64.Arrays.pc_cond hc
  have hvc31 := p.2.2.2.2.2.2.2.2.1
  have hpc3 := hF (by
    simp only [SBool.eval, Sym.eval, Env.ofMachine_regs]
    rw [show m2.regs.get64 .rax = reg m2 .rax from rfl, hvc', cond31 hvc31]
    native_decide)
  have hkeep : ∀ j, 8 ≤ j → j < F + 8 →
      st1.data.dmem.get? (off (fb m0) j) = st.data.dmem.get? (off (fb m0) j) :=
    fun j hj hj' ↦ word_block_keep wf mm (writesIn_of_mid hm2) hj'
      fun w hw ↦ .inl ((hsmall w hw).2.trans hj)
  refine first hp h hmle hpush (st := st3) (by rw [hpc3]; rfl) ⟨fr3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (mm3.regs _ _ (hr3 (.rbx, .reg .rbx) (by simp))).trans
      ((hcs2 .rbx rfl).trans ((mm.regs _ _ (hr2 (.rbx, .reg .rbx) (by simp))).trans hbx))
  · rw [show reg st3.data .r14 = _ from mm3.regs _ _ (hr3 (.r14, lenSym) (by simp))]
    simp only [lenSym, Sym.eval, SBool.eval, Env.ofMachine_regs]
    exact len_max hvc' hvc31
  · exact (mm3.regs _ _ (hr3 (.r15, .reg .r15) (by simp))).trans
      ((hcs2 .r15 rfl).trans ((mm.regs _ _ (hr2 (.r15, .reg .r15) (by simp))).trans h15))
  · rw [hd3, hd2]
    refine NativeRustcVm.Layout.EWAt.of_same hch (n := 24) (fun j hj ↦ ?_) (by native_decide)
    rw [off_add]; exact hkeep _ (by omega) (by unfold F; omega)
  · rw [hd3, hd2]; exact hpt.keep fun j hj hj' ↦ hkeep j (by omega) (by unfold F; omega)
  · rw [hd3, hd2]; exact claims_keep h hs1 (fun _ hq ↦ frame_in h hq) hcl
  · rw [hd3, hd2]; exact tstate_keep h hts (mm.kept wf) hs1 fun _ hq ↦ .inl (frame_in h hq)

private theorem clearTail (hp : Placed code k) (h : PublicInputPhasePre a s L pub cs m0)
    (hset : SetSpec) (hplace : PlaceSpec) (hmle : MleSpec) (hpush : PushSpec)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b1Offset)) (fr : St m0 8 st.data)
    (hbx : reg st.data .rbx = reg m0 .rcx) (h14 : reg st.data .r14 = reg m0 .rsi)
    (h15 : reg st.data .r15 = reg m0 .rdx) (hch : EWAt st.data.dmem (off (fb m0) 64) (chOf s))
    (hcl : ClaimsWAt st.data.dmem (reg m0 .rcx) cs)
    (hts : TStateAt st.data.dmem (reg m0 .rdi) a { s with sponge := s.sponge.squeeze.2 }) :
    Eventually (step1 Host.exe) (PhaseReturn a s L pub cs m0) st := by
  have p := pre_parts h
  have hg := got h
  have hl : ("memset" : Label) ∈ ["memcpy", "memset"] := by simp
  have hslot := hg.1 "memset" hl
  have hwf := NativeRustcVmX64.Bus.wf1 p.1 N_ge fr.frame.kept ⟨hg.mapped hl, hslot.2.1⟩ hslot.2.2.1
    (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + b1Offset + b1.length)).toBitVec)
  have hm : Match (frameEnv m0 st.data F [(gotAddr "memset", 8)] (fun _ ↦ 0)
      (Host.addrOf (k + b1Offset + b1.length)).toBitVec) setS st.data := by
    have hi := match_ofMachine (m := st.data) (regions := [(fb m0, F + 8), (gotAddr "memset", 8)])
      (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + b1Offset + b1.length)).toBitVec)
      (sregions := [F + 8, 8]) (known := [(.rsp, .ptr 0 8)]) (labels := []) (bounds := [])
      (aliases := [(.gotSlot "memset", 1, 0)]) ⟨rfl, rfl, trivial⟩ ⟨fr.frame.sp, trivial⟩
      trivial trivial ⟨(BitVec.add_zero _).symm, trivial⟩
    apply hi.withKnownBytes (r := 1) (off := 0) (n := 8) (v := .label "memset")
    intro i hi
    have hT : Apart (gotAddr "memset") 8 (reg m0 .rdi) tstateBytes :=
      hslot.2.2.2 (reg m0 .rdi, tstateBytes) (by simp)
    have hC : Apart (gotAddr "memset") 8 (reg m0 .rcx) claimsBytes :=
      hslot.2.2.2 (reg m0 .rcx, claimsBytes) (by simp)
    have he := fr.same (gotAddr "memset" + BitVec.ofNat 64 i) (fun hq ↦ by
      rcases hq with hq | hq | hq
      · exact NativeRustcVm.Apart.not_inRange_add hslot.2.2.1 hslot.2.1 (ctx h N_ge).noWrap_stack hi
          (inRange_mono hq (by omega))
      · exact NativeRustcVm.Apart.not_inRange_add hT hslot.2.1 hts.footprint.1.2 hi hq
      · exact NativeRustcVm.Apart.not_inRange_add hC hslot.2.1 p.2.2.2.2.1.2.1 hi hq)
    simpa only [Env.ofMachine_mem0, Env.base_ofMachine_eq, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.map_some, Option.getD_some, Nat.zero_add, Sym.eval]
      using he.trans (hg.byte hl hi)
  refine exec_at (b1_in_code.trans hp.1 (by simp [b1])) run_b1 hwf (fun _ _ ↦ rfl) hpc hm
    fun st1 mm hpc1 ↦ ?_
  obtain ⟨hmid, h0, hr⟩ := after_eq run_b1 ▸ ok_b1
  have hsmall := after_eq run_b1 ▸ retSlotCalls.1
  obtain ⟨fr1, hs1⟩ := fr.block0 p.1 N_ge hwf mm hmid slots_le h0
  have edi : reg st1.data .rdi = off (fb m0) 136 :=
    (mm.regs _ _ (hr (.rdi, .ptr 0 136) (by simp))).trans (eval_ptr0 136)
  have esi : reg st1.data .rsi = 0#64 := mm.regs _ _ (hr (.rsi, .lit 0) (by simp))
  have edx : (reg st1.data .rdx).toNat = 720 := congrArg BitVec.toNat (mm.regs _ _ (hr (.rdx, .lit 720) (by simp)))
  have hat := at_call h fr1
  have hle : F + 0 ≤ N := N_ge
  have hO := local_out h hat hle (o := 136) (n := 720) (by native_decide) (by native_decide)
  have hpre : MemsetPre st1.data := by
    unfold MemsetPre
    rw [edi, edx]
    exact ⟨(ctx h N_ge).stackOk hat hle, hO.1, hO.2.1, by simpa [stackBelow] using hO.2.2.2.2.1⟩
  refine callLocal h hle (by decide : 136 + 720 ≤ 856) hset fr1 hpc1 hpre
    (fun m' hq ↦ ⟨fun q hq' ↦ hq.2.2.1 q fun hh ↦ hq' (.inl (by rwa [edi, edx] at hh)), hq.2.2.2⟩)
    fun m2 fr2 hq hs2 hcs2 ↦ ?_
  have hz := hq.2.1
  rw [edi, edx, esi] at hz
  have hpt : PtW m0 m2.dmem (chOf s) 3 := by
    intro i hl hu
    have hw := word_of_zero_fill (d := m2.dmem) (b := off (fb m0) 136) (n := 720)
      (by exact hz) (o := 8 * (i - 3)) (by omega)
    rw [off_off, show 136 + 8 * (i - 3) = 112 + 8 * i by omega] at hw
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 3 := ⟨i - 3, by omega⟩
    exact hw
  have hs : NativeRustcVm.SameOutside st.data.dmem m2.dmem (NativeRustcVm.InRange (stackBelow m0 N) N) :=
    (hs1.trans hs2).mono fun q hq ↦ by
      rcases hq with hq | hq | hq
      · exact frame_in h hq
      · exact callee_in h hat hle hq
      · exact local_in h (by native_decide) hq
  have hk := fun q hq' ↦ hq.2.2.2.2 q (mm.kept hwf q hq')
  refine placement hp h hplace hmle hpush (st := ⟨m2, _⟩) rfl fr2 ?_ ?_ ?_ ?_ hpt
    (claims_keep h hs (fun _ hq ↦ hq) hcl) (tstate_keep h hts hk hs fun _ hq ↦ .inl hq)
  · exact (hcs2 .rbx rfl).trans ((mm.regs _ _ (hr (.rbx, .reg .rbx) (by simp))).trans hbx)
  · exact (hcs2 .r14 rfl).trans ((mm.regs _ _ (hr (.r14, .reg .r14) (by simp))).trans h14)
  · exact (hcs2 .r15 rfl).trans ((mm.regs _ _ (hr (.r15, .reg .r15) (by simp))).trans h15)
  · refine NativeRustcVm.Layout.EWAt.of_same hch (n := 24) (fun j hj ↦ ?_) (by native_decide)
    rw [off_add]
    exact (by
      have hKeeps := local_keep h hat hle hs2 (o := 64) (n := 24) (by native_decide) (by native_decide)
        (fun q hq' hq'' ↦ NativeRustcVm.Apart.not_inRange
          (locals_apart h (by native_decide) (by native_decide) (.inr (by native_decide))) hO.2.1
          (local_out h hat hle (o := 64) (n := 24) (by native_decide) (by native_decide)).2.1 hq' hq'')
      simpa only [off_add] using hKeeps j hj : m2.dmem.get? (off (fb m0) (64 + j)) =
        st1.data.dmem.get? (off (fb m0) (64 + j))).trans
      (word_block_keep hwf mm (writesIn_of_mid hmid) (by unfold F; omega)
        fun w hw ↦ .inl ((hsmall w hw).2.trans (by omega)))

/-- The placed x64 `public_input_phase` meets its contract on every accepted context. -/
theorem publicInputPhase_spec (hp : Placed code k)
    (hsq : ∀ sp, Spec (Labels.label NativeRustcVmX64.Vm.SpongeWSqueeze.entryLabel) (SqueezePre sp) (SqueezePost sp))
    (hset : Spec (Labels.label NativeRustcVmX64.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    (hplace : ∀ L, Spec (Labels.label NativeRustcVmX64.Vm.LayoutWPlacement.entryLabel)
      (LayoutWPlacementPre L) (LayoutWPlacementPost L))
    (hmle : MleSpec) (hpush : PushSpec) :
    Spec (Labels.label entryLabel) (PublicInputPhasePre a s L pub cs) (PublicInputPhasePost a s L pub cs) := by
  intro m0 h
  rw [hp.label entry_at]
  have p := pre_parts h
  have c := ctx h N_ge
  have wf := frame_wf (m0 := m0) (d := m0) (F := F) (rest := []) (vars := fun _ ↦ 0)
    (ret := (Host.addrOf (k + b0Offset + b0.length)).toBitVec)
    ⟨frame_mapped p.1 N_ge, frame_noWrap p.1 N_ge⟩ (by simp) (List.pairwise_singleton _ _)
  have hm : Match (frameEnv m0 m0 F [] (fun _ ↦ 0) (Host.addrOf (k + b0Offset + b0.length)).toBitVec)
      (stO F) m0 :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨off_frame_F.symm.trans (eval_ptr0 F).symm, trivial⟩ trivial trivial trivial
  obtain ⟨hpro, h0, hr⟩ := after_eq run_b0 ▸ ok_b0
  refine exec_then (b0_in_code.trans hp.1 (by simp [b0])) run_b0 wf (fun _ _ ↦ rfl) hm
    fun st1 mm hpc1 ↦ ?_
  have fr1 : St m0 0 st1.data := Fr.of_prologue p.1 N_ge wf mm hpro slots_le slots_cs h0
  have hs1 : NativeRustcVm.SameOutside m0.dmem st1.data.dmem (NativeRustcVm.InRange (fb m0) F) := fun q hq ↦
    mm.get?_mem0 wf fun hw ↦ hq (written_fb p.1 N_ge (fun w hw ↦ ⟨h0 w hw,
      belowRet_spec (belowRet_of_pro hpro) w hw (h0 w hw)⟩) hw)
  have hts1 := tstate_keep h p.2.2.1 (mm.kept wf) hs1 fun _ hq ↦ .inl (frame_in h hq)
  have esi : reg st1.data .rsi = reg m0 .rdi := mm.regs _ _ (hr (.rsi, .reg .rdi) (by simp))
  have edi : reg st1.data .rdi = off (fb m0) 64 :=
    (mm.regs _ _ (hr (.rdi, .ptr 0 64) (by simp))).trans (eval_ptr0 64)
  have hle : F + squeezeStack ≤ N := by native_decide
  have hat := at_call h fr1
  have hO := local_out h hat hle (o := 64) (n := 24) (by native_decide) (by native_decide)
  have hTok := c.tstateOk hat hle
  have hsle : spongeBytes ≤ tstateBytes := by native_decide
  have hpre : SqueezePre s.sponge st1.data := by
    unfold SqueezePre SpongeOk
    rw [esi, edi]
    refine ⟨c.stackOk hat hle, c.rcAt hat hle, ⟨fun j hj ↦ hts1.footprint.1.1 j (lt_of_lt_of_le hj hsle),
      hts1.footprint.1.2.mono hsle, Apart.symm' (Apart.sub (Apart.symm' hTok.1) (Nat.le_refl _)
        (Nat.add_le_add_left hsle _)),
      Apart.symm' (Apart.sub (Apart.symm' hTok.2.2) (Nat.le_refl _) (Nat.add_le_add_left hsle _))⟩,
      hts1.sponge, hO.1, hO.2.1, Apart.sub hO.2.2.1 (Nat.le_refl _) (Nat.add_le_add_left hsle _),
      hO.2.2.2.2.2, hO.2.2.2.2.1, ?_⟩
    refine (got_call h fr1 hle (areas := [(reg m0 .rdi, spongeBytes), (off (fb m0) 64, 24), (rcAddr, 192)])
      (fun l hl b hb ↦ ?_)).symbols (by native_decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact Apart.sub (((got h).1 l hl).2.2.2 (reg m0 .rdi, tstateBytes) (by simp))
        (Nat.le_refl _) (Nat.add_le_add_left hsle _)
    · exact c.apart_of_stack ((got h).1 l hl).2.2.1 (by decide : 64 + 24 ≤ F)
    · exact ((got h).1 l hl).2.2.2 _ (by simp)
  refine Fr.call p.1 N_ge (c := 0) (lo := 64) (len := 24) (by omega) (by simpa using hle)
    (fun p hp ↦ ⟨Nat.zero_le _, Nat.le_trans (by native_decide) (slots_hi p hp), slots_le p hp⟩) (by native_decide)
    (fun _ hq ↦ outs_not_frame h hq)
    (X := fun q ↦ NativeRustcVm.InRange (reg m0 .rdi) spongeBytes q ∨ NativeRustcVm.InRange (off (fb m0) 64) 24 q)
    (fun _ hq ↦ hq.elim (fun hq ↦ .inl (.inl (inRange_mono hq hsle))) .inr)
    (hsq s.sponge) fr1 hpc1 hpre (fun m' hq ↦ ⟨NativeRustcVm.SameOutside.mono hq.2.2.1 (fun q hq' ↦ by
      rw [esi, edi] at hq'; rcases hq' with hq' | hq' | hq'; exacts [.inr (.inr hq'), .inr (.inl hq'), .inl hq']), hq.2.2.2⟩)
    fun m2 fr2 hpost hs2 hcs2 ↦ ?_
  have hch := hpost.1
  have hsp2 := hpost.2.1
  rw [edi] at hch
  rw [esi] at hsp2
  have hs2' : NativeRustcVm.SameOutside st1.data.dmem m2.dmem
      (fun q ↦ NativeRustcVm.InRange (reg m0 .rdi) spongeBytes q ∨ NativeRustcVm.InRange (stackBelow m0 N) N q) :=
    hs2.mono fun q hq ↦ by
      rcases hq with hq | hq | hq
      · exact .inr (callee_in h hat hle hq)
      · exact .inl hq
      · exact .inr (local_in h (by native_decide) hq)
  have hts2 := hts1.with_sponge hpost.2.2.2.2 (fun _ hq ↦ c.stack_not_t hq)
    (R := NativeRustcVm.InRange (stackBelow m0 N) N) (hs2'.mono fun q hq ↦ by
      rcases hq with hq | hq
      · obtain ⟨j, hj, hj', rfl⟩ := touch_of_inRange (o := 0) hts1.footprint.1.2 hsle (by rwa [off_zero])
        exact .inl ⟨j, hj, hj'.2, rfl⟩
      · exact .inr hq) hsp2
  have ho := p.2.2.2.2.1
  have hcl1 := claims_keep h hs1 (fun _ hq ↦ frame_in h hq) p.2.2.2.2.2.1
  have hcl2 : ClaimsWAt m2.dmem (reg m0 .rcx) cs := NativeRustcVm.Tables.ClaimsWAt.of_same hcl1 fun j hj ↦
    hs2' _ fun hq ↦ by
      rcases hq with hq | hq
      · exact NativeRustcVm.Apart.not_inRange_add ho.2.2.1 ho.2.1 hts1.footprint.1.2 hj
          (inRange_mono hq hsle)
      · exact NativeRustcVm.Apart.not_inRange_add ho.2.2.2.2.1 ho.2.1 c.noWrap_stack hj
          (inRange_mono hq (by omega))
  exact clearTail hp h hset hplace hmle hpush (st := ⟨m2, _⟩) rfl fr2
    ((hcs2 .rbx rfl).trans (mm.regs _ _ (hr (.rbx, .reg .rcx) (by simp))))
    ((hcs2 .r14 rfl).trans (mm.regs _ _ (hr (.r14, .reg .rsi) (by simp))))
    ((hcs2 .r15 rfl).trans (mm.regs _ _ (hr (.r15, .reg .rdx) (by simp)))) hch hcl2 hts2

end

end NativeRustcVmX64.Tables.PublicInputPhase
