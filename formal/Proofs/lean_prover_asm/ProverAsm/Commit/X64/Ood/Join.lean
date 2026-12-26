module

public import ProverAsm.Commit.X64.Ood.Mid
public import ProverAsm.Commit.X64.Ood.Stops
public meta import ProverAsm.Commit.X64.Ood.Walks

/-!
# `ood_sample` from `mle_eval_par`'s return to the store's join (`cM` to `cJ`)

The walk `wM` stops at `panic_fmt` (a grind's challenge waiting, `stop_leaf`), jumps to the join with fewer than
four scalars waiting (`PJ`, the count from the state), or calls `duplex` with four (`dup_call`, to `cD`); `wD` goes
from `cD` to the join, nothing waiting (`cD_step`).
-/

namespace ProverAsm.Commit.X64.Ood

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

public section

variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {sponge : Sponge} {proof : List UInt8} {buf : BitVec 64} {cap0 : Nat} {stack : List K}
  {m0 : MachineData}

/-- The regions of a cut whose one region is the frame (`rsF`): the frame's. -/
theorem env_regions {c : Cut2} (hc : c.rs = rsF) {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 8 Out H c P g st rel) (d : MachineData) :
    (c.envAt k g d).regions = oodRegions m0 := by
  show c.rs.map (fun r => (g r.1, r.2)) = _
  rw [hc]
  show [(g 17, 2896)] = _
  rw [Fragment.base17 hA]
  rfl

/-- **`wD` to the join**: nothing waiting, the count reloaded. -/
theorem cD_step (h : OodPre rt S σ0 T pool wp cell sc proveOodLoc sponge proof buf cap0 stack m0) (hS8 : 8 ≤ S)
    (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutO S σ0 pool wp T sc buf cap0 m0) (fun _ _ => False) cD
      (PD rt S σ0 T pool wp cell sc sponge proof buf cap0 stack m0) g st (rl0 σ0 T sc))
    {R : MachineState → Prop}
    (hJ : ∀ g' st', At2 k m0 8 (OutO S σ0 pool wp T sc buf cap0 m0) (fun _ _ => False) cJ
      (PJ rt S σ0 T pool wp cell sc sponge proof buf cap0 stack m0) g' st' (rl0 σ0 T sc) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  refine At2.walk (cuts := cuts) (jt := jt) hp hA wD ⟨trivial, trivial⟩ ⟨fun s ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨s0, ⟨σ, lines, p, zcap, zp, hrt, hD, hps, hrc, hz, hfr⟩, h0, hobs, hlimbs, hdf⟩ := hA.p
  have hb0 : (cD.envAt k g st.data).base 0 = Fragment.fragBase m0 :=
    Env.base_eq (Fragment.region0 hA (size := 2888) rfl st.data)
  have hcount : (cD.envAt k g st.data).load 0 1200 8 = BitVec.ofNat 64 s0.pending.length :=
    ProverAsm.Transcript.X64Tier.load_count_at (o := 968)
      (by rw [hb0, Fragment.fragBase_add m0 (j := 968) (by omega)]; exact hps.1)
  have hok := wD_ok
  simp only [edgeOk2, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, hw⟩, _⟩, _⟩ := hok
  have hk := hm.kept_ro hA.wf
  have hs := hm.sameOutside_within hA.wf hw
  have hlenN : ((cD.envAt k g st.data).load 0 1200 8).toNat = s0.pending.length := by
    rw [hcount, BitVec.toNat_ofNat]
    omega
  exact hJ _ _ (hA.next (B := cJ) hm hpc (σ := [(23, .load 0 1200 8)]) (p := 1) (lim := []) wD_ok
    (fresh2_none (by decide)) (fun q hq => by simp [cJ] at hq) (fun q hq => by simp [cJ] at hq)
    (fun a h => .inl (covered_all (fun _ _ => rfl)
      (by decide +kernel : (cD.dirty ++ []).all (covered [(23, .load 0 1200 8)] [] cD cJ) = true)
      (h.resolve_right id)))
    ⟨s0, Mid.keep h hS8 ⟨σ, lines, p, zcap, zp, hrt, hD, hps, hrc, hz, hfr⟩
      (ProverAsm.Transcript.X64Tier.FsAt.keep hps.1 hs fun _ _ hq => not_inLim_nil hq) hk hs
      (fun _ hq => (not_inLim_nil hq).elim), hlenN.symm,
      by show ((cD.envAt k g st.data).load 0 1200 8).toNat < 4; rw [hlenN, h0]; omega, hobs, hlimbs,
      hm.df.trans hdf⟩)

/-- **From `mle_eval_par`'s return to the store's join**: with a grind's challenge waiting the run stops
(`panic_fmt`); with fewer than four scalars waiting `wM` jumps to the join; with four it calls `duplex` (with
`duplexStack + 8 ≤ S` bytes of stack), its challenge at `480`, and `wD` reloads the count, nothing waiting. -/
theorem cM_step (hp : Placed code k)
    (h : OodPre rt S σ0 T pool wp cell sc proveOodLoc sponge proof buf cap0 stack m0) (hS8 : 8 ≤ S)
    {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 8 (OutO S σ0 pool wp T sc buf cap0 m0) (fun _ _ => False) cM
      (PM rt S σ0 T pool wp cell sc sponge proof buf cap0 stack m0) g st (rl0 σ0 T sc))
    (hDS : ProverAsm.Statement.TranscriptTier.duplexStack + 8 ≤ S)
    (hDup : ProverAsm.Statement.TranscriptTier.DuplexSpec)
    {R : MachineState → Prop} (hR : ∀ st, AtStop st → R st)
    (hJ : ∀ g' st', At2 k m0 8 (OutO S σ0 pool wp T sc buf cap0 m0) (fun _ _ => False) cJ
      (PJ rt S σ0 T pool wp cell sc sponge proof buf cap0 stack m0) g' st' (rl0 σ0 T sc) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hrs : cM.rs[0]? = some (17, 2896) := rfl
  refine At2.walk (cuts := cuts) (jt := jt) hp hA wM ⟨trivial, trivial, rfl, trivial⟩ ?_
  refine ⟨fun s h => (stop_leaf hp hA hrs h.1 wM_stop_rsp (by decide) h.2.2).mono fun _ h => hR _ h,
    fun s ⟨hm, hc, hpc⟩ => ?_, fun s hlf => ?_, trivial⟩
  · -- fewer than four scalars waiting: the join
    obtain ⟨⟨σ, lines, p, zcap, zp, hrt, hD, hps, hrc, hz, hfr⟩, hlimbs, hdf⟩ := hA.p
    have hb0 : (cM.envAt k g st.data).base 0 = Fragment.fragBase m0 :=
      Env.base_eq (Fragment.region0 hA (size := 2888) rfl st.data)
    have hcount : (cM.envAt k g st.data).load 0 1200 8 = BitVec.ofNat 64 (zOf sponge m0).2.pending.length :=
      ProverAsm.Transcript.X64Tier.load_count_at (o := 968)
        (by rw [hb0, Fragment.fragBase_add m0 (j := 968) (by omega)]; exact hps.1)
    have hle := ProverAsm.Transcript.X64Tier.FsAt.count_le hps.1
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, low_W64, hcount] at hc
    have hne : (zOf sponge m0).2.pending.length ≠ 4 := fun h4 => by
      rw [h4] at hc
      exact absurd hc.1 (by decide)
    have hok := wM_join_ok
    simp only [edgeOk2, Bool.and_eq_true] at hok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, hw⟩, _⟩, _⟩ := hok
    have hk := hm.kept_ro hA.wf
    have hs := hm.sameOutside_within hA.wf hw
    have hlenN : ((cM.envAt k g st.data).load 0 1200 8).toNat = (zOf sponge m0).2.pending.length := by
      rw [hcount, BitVec.toNat_ofNat]
      omega
    refine hJ _ _ (hA.next (B := cJ) hm hpc (σ := [(23, .load 0 1200 8)]) (p := 1) (lim := []) wM_join_ok
      (fresh2_none (by decide)) (fun q hq => by simp [cJ] at hq) (fun q hq => by simp [cJ] at hq)
      (fun a h => .inl (covered_all (fun _ _ => rfl)
        (by decide +kernel : (cM.dirty ++ []).all (covered [(23, .load 0 1200 8)] [] cM cJ) = true)
        (h.resolve_right id)))
      ⟨(zOf sponge m0).2, Mid.keep h hS8 ⟨σ, lines, p, zcap, zp, hrt, hD, hps, hrc, hz, hfr⟩
        (ProverAsm.Transcript.X64Tier.FsAt.keep hps.1 hs fun _ _ hq => not_inLim_nil hq) hk hs
        (fun _ hq => (not_inLim_nil hq).elim), hlenN.symm,
        by show ((cM.envAt k g st.data).load 0 1200 8).toNat < 4; rw [hlenN]; omega, rfl, hlimbs,
        hm.df.trans hdf⟩)
  · -- four scalars waiting: `duplex`, its challenge at `480`
    obtain ⟨hm, hc, hpc⟩ := hlf
    obtain ⟨hMid, hlimbs, hdf⟩ := hA.p
    obtain ⟨-, -, hF, hRt, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hapF, -, -,
      -⟩ := id h
    have hstk : StackOk m0 S := hRt.1
    have h8 := hF.1
    have hnwF : NoWrap (rspOf m0) 2888 := hF.2.1
    have hl := (rspOf m0).isLt
    have hfa : ∀ o, o < 2888 → (frameAt m0 o).toNat = (rspOf m0).toNat + o := fun o ho =>
      toNat_add_ofNat _ _ (by unfold NoWrap at hnwF; omega)
    have hpsN : (proveOodLoc.ps m0).toNat = (rspOf m0).toNat + 960 := hfa 960 (by decide)
    have h480N : (frameAt m0 480).toNat = (rspOf m0).toNat + 480 := hfa 480 (by decide)
    have hfb := Fragment.fragBase_toNat h8
    have hb0 : (cM.envAt k g st.data).base 0 = Fragment.fragBase m0 :=
      Env.base_eq (Fragment.region0 hA (size := 2888) rfl st.data)
    have h0 : (cM.envAt k g st.data).regions[0]? = some (Fragment.fragBase m0, 2896) :=
      Fragment.region0 hA (size := 2888) rfl st.data
    obtain ⟨rdi, rsi, rsp⟩ := wM_dup_regs
    obtain ⟨hok, hcov, hwr⟩ := wM_dup_ok
    have hrsp : rspOf s.data = Fragment.fragBase m0 := by
      have := hm.regs _ _ rsp
      simp only [Sym.eval] at this
      rw [hb0] at this
      exact this.trans (BitVec.add_zero _)
    have hrdi : reg s.data .rdi = frameAt m0 480 := by
      have := hm.regs _ _ rdi
      simp only [Sym.eval] at this
      rw [hb0] at this
      exact this.trans (Fragment.fragBase_add m0 (j := 488) (by omega))
    have hrsi : reg s.data .rsi = proveOodLoc.ps m0 := by
      have := hm.regs _ _ rsi
      simp only [Sym.eval] at this
      rw [hb0] at this
      exact this.trans (Fragment.fragBase_add m0 (j := 968) (by omega))
    have hretS : ∀ a, InRange (Fragment.fragBase m0) 8 a → scratchRet m0 S a := fun a ha => by
      have hsub := Fragment.sub_toNat hstk.1
      have := hstk.1
      have := hstk.2.1
      unfold scratchRet
      rw [inRange_iff (by rw [hfb]; omega), hfb] at ha
      rw [inRange_iff (by rw [hsub]; omega), hsub]
      omega
    have hk1 := hm.kept_ro hA.wf
    have hs1 : SameOutside st.data.dmem s.data.dmem (InRange (Fragment.fragBase m0) 8) :=
      (hm.sameOutside_within hA.wf hwr).mono fun a ha => retSlot_of_inLim hF.1 hF.2.1 h0 ha
    have hnotRet : ∀ {o n : Nat}, o + n ≤ 2888 → ∀ i < n,
        ¬ InRange (Fragment.fragBase m0) 8 (frameAt m0 o + BitVec.ofNat 64 i) := fun {o n} hon i hi hin => by
      have hnw : (frameAt m0 o).toNat + i < 2 ^ 64 := by
        rw [hfa o (by omega)]
        unfold NoWrap at hnwF
        omega
      rw [inRange_iff (by rw [hfb]; omega), hfb, toNat_add_ofNat _ _ hnw, hfa o (by omega)] at hin
      omega
    obtain ⟨σ, lines, p, zcap, zp, hrt, hD, hps, hrc, hz, hfr⟩ := hMid
    have hMid1 := Mid.keep h hS8 ⟨σ, lines, p, zcap, zp, hrt, hD, hps, hrc, hz, hfr⟩
      (ProverAsm.Transcript.X64Tier.FsAt.keep hps.1 hs1 fun i hi => hnotRet (o := 960) (n := 240) (by decide) i hi)
      hk1 hs1 fun q hq => .inl (hretS q hq)
    obtain ⟨σ1, lines1, p1, zcap1, zp1, hrt1, hD1, hps1, hrc1, hz1, hfr1⟩ := hMid1
    have hcount : (cM.envAt k g st.data).load 0 1200 8 = BitVec.ofNat 64 (zOf sponge m0).2.pending.length :=
      ProverAsm.Transcript.X64Tier.load_count_at (o := 968)
        (by rw [hb0, Fragment.fragBase_add m0 (j := 968) (by omega)]; exact hps.1)
    have hle := ProverAsm.Transcript.X64Tier.FsAt.count_le hps.1
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, low_W64, hcount] at hc
    have h4 : (zOf sponge m0).2.pending.length = 4 := by
      have := hc.1
      simp only [Bool.not_eq_false', beq_iff_eq] at this
      have := congrArg BitVec.toNat this
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      exact this
    have hkS : KeptRel (rl0 σ0 T sc) m0.dmem s.data.dmem := hA.kept.trans hk1
    have hoff0 := regionsOff_start h hS8
    -- the arguments' regions and the callee's stack
    have hDSv : ProverAsm.Statement.TranscriptTier.duplexStack = 296 := rfl
    have hrcM : rcR ∈ argRegions m0 buf cap0 stack.length (sc.tbs 0 + addrOf inTaskDtpoffLabel) (addrOf inTaskTlsIndexLabel) := by
      rw [argRegions_eq]
      exact List.mem_cons_of_mem _ (by simp)
    have hreg := ood_regs h
    have hrcOff := (hreg _ hrcM).1
    have hpsrc : Apart (proveOodLoc.ps m0) 288 rcR.1 rcR.2 := ps_apart h (r := rcR) (by simp)
    have h480rc : Apart (frameAt m0 480) 24 rcR.1 rcR.2 :=
      Fragment.apart_of_disjoint (show 0 < 24 by decide) (show 0 < 192 by decide)
        (by unfold NoWrap; rw [h480N]; unfold NoWrap at hnwF; omega)
        hrcOff.1 fun q h1 h2 => hapF q ⟨(frameAt m0 480, 40), by simp [proveOodLoc],
          ProverAsm.Transcript.X64Tier.InRange.mono h1 (show 24 ≤ 40 by decide)⟩ ⟨_, hrcM, h2⟩
    have hstkN : (rspOf s.data - BitVec.ofNat 64 ProverAsm.Statement.TranscriptTier.duplexStack).toNat =
        (rspOf m0).toNat - 8 - 296 := by
      rw [hrsp, hDSv, Fragment.sub_toNat (by rw [hfb]; have := hstk.1; omega), hfb]
    have hS := hstk.1
    have hrcN := hrcOff.1
    have hrcA := hrcOff.2
    unfold NoWrap at hrcN
    unfold Apart at hrcA hpsrc h480rc
    rw [Fragment.sub_toNat hS] at hrcA
    simp only [ProverAsm.Statement.TranscriptTier.rcSize] at hrcN hrcA hpsrc h480rc
    have hpre : ProverAsm.Statement.TranscriptTier.DuplexPre (zOf sponge m0).2 s.data := by
      refine ⟨hm.df.trans hdf, (callee_rtPreL h hDS hrsp hkS hrt1).1,
        hrc1, by rw [hrsi]; exact hps1.1, ?_, ?_⟩
      · rw [hrdi]
        intro i hi
        have hi' : i < 24 := hi
        have hfr : Fragment.InFrag m0 2888 (frameAt m0 480 + BitVec.ofNat 64 i) :=
          hF.inFrag_slot (o := 480) (n := 24) (by decide) (ProverAsm.Transcript.X64Tier.inRange_add _ hi')
        exact hkS.getRt (fun h0 => h0.elim (hF.byte hfr).1 fun hl => (hF.byte hfr).2 (blocks_regions hl)) (by
          rw [show frameAt m0 480 + BitVec.ofNat 64 i = rspOf m0 + BitVec.ofNat 64 (480 + i) from off_add _ _ _]
          exact hF.2.2.1 (480 + i) (show 480 + i < 2888 by omega))
      · rw [hrdi, hrsi]
        refine ⟨fun r hr => ?_, ?_⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl <;> unfold NoWrap
          · show (rspOf s.data - BitVec.ofNat 64 ProverAsm.Statement.TranscriptTier.duplexStack).toNat + (296 + 8) ≤ _
            rw [hstkN]
            omega
          · exact hrcN
          · rw [hpsN]; unfold NoWrap at hnwF; simp only [ProverAsm.Statement.Transcript.stateSize]; omega
          · rw [h480N]; unfold NoWrap at hnwF; simp only [ProverAsm.Statement.Transcript.scalarSize]; omega
        · simp only [ProverAsm.Statement.TranscriptTier.stackRegion, ProverAsm.Statement.Transcript.stateSize,
            ProverAsm.Statement.TranscriptTier.rcSize,
            ProverAsm.Statement.Transcript.scalarSize, List.pairwise_cons, List.mem_cons, List.not_mem_nil,
            or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
          unfold Apart
          rw [hstkN, hpsN, h480N]
          refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> omega
    have hregs := env_regions rfl hA st.data
    refine Eventually.bind (At2.call (B := cD) (H' := fun _ _ => False)
      (P' := PD rt S σ0 T pool wp cell sc sponge proof buf cap0 stack m0) (σ := []) (res := []) (resM := [])
      (p := 1) (lim := [(0, 0, 8)]) (clim := [(0, 488, 512), (0, 968, 1208)]) (cp := [])
      (Rc := scratch s.data ProverAsm.Statement.TranscriptTier.duplexStack)
      hA hm hpc (hDup (zOf sponge m0).2) hpre rfl hok fun st2 hq => ?_) fun st2 hA2 => cD_step h hS8 hp hA2 hJ
    obtain ⟨-, hfs2, hso2, hsv2, hdf2⟩ := hq
    have hW : ∀ q, (InRange (reg s.data .rsi) ProverAsm.Statement.Transcript.stateSize q ∨
        InRange (reg s.data .rdi) ProverAsm.Statement.Transcript.scalarSize q ∨
        scratch s.data ProverAsm.Statement.TranscriptTier.duplexStack q) →
        (InRange (proveOodLoc.ps m0) 240 q ∨ InRange (frameAt m0 480) 24 q ∨
          scratch s.data ProverAsm.Statement.TranscriptTier.duplexStack q) := fun q hq => by
      rw [hrsi, hrdi] at hq
      exact hq
    refine ⟨⟨(hso2.mono fun a ha => ?_), fun a ha => .inl (outO_of_outF (Fragment.outF_below hoff0
        (Fragment.callee_scratch hstk hDS hrsp ha).1)), fun r b n hr i hi hsc => ?_, Kept.toRel hsv2.2, hsv2.1⟩,
      fun c hc => absurd hc List.not_mem_nil, fresh2_none (by decide), fun q hq => by simp [cD] at hq,
      fun q hq => by simp [cD] at hq, fun a ha => .inl (covered_all (gC_gok [] [] [] _ st2.data)
        (by decide +kernel : (cM.dirty ++ [(0, 0, 8)] ++ [(0, 488, 512), (0, 968, 1208)]).all
          (covered [] (exOf [] []) cM cD) = true) (ha.resolve_right fun h => h)),
      ProverAsm.Statement.TranscriptTier.duplexed (zOf sponge m0).2, ?_,
      by simp [ProverAsm.Statement.TranscriptTier.duplexed, duplex],
      ProverAsm.Transcript.X64Tier.observed_duplexed h4 _, hlimbs, hdf2⟩
    · rcases hW a ha with h1 | h1 | h1
      · exact .inl (ProverAsm.Transcript.X64Tier.inLim_of_mem (q := (0, 968, 1208))
          (List.mem_cons_of_mem _ List.mem_cons_self) (inLim_slot hF.1 hF.2.1 h0 (o := 960) (n := 240) (by decide) h1))
      · exact .inl (ProverAsm.Transcript.X64Tier.inLim_of_mem (q := (0, 488, 512)) List.mem_cons_self
          (inLim_slot hF.1 hF.2.1 h0 (o := 480) (n := 24) (by decide) h1))
      · exact .inr (.inl h1)
    · rw [hregs] at hr
      match r, hr with
      | 0, hr =>
        cases hr
        exact (Fragment.callee_off hoff0 hstk hDS (σ := σ0) (fun _ h => .inl h) hrsp
          ⟨_, List.mem_singleton_self _, ProverAsm.Transcript.X64Tier.inRange_add _ hi⟩).2 hsc
    · rw [hrsi] at hfs2
      refine Mid.keep h hS8 ⟨σ1, lines1, p1, zcap1, zp1, hrt1, hD1, hps1, hrc1, hz1, hfr1⟩ hfs2 hsv2.2 hso2
        fun q hq => ?_
      rcases hW q hq with h1 | h1 | h1
      · exact .inr ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), h1⟩
      · exact .inr ⟨_, List.mem_cons_self, ProverAsm.Transcript.X64Tier.InRange.mono h1 (show 24 ≤ 40 by decide)⟩
      · exact .inl (Fragment.callee_scratchRet hstk hDS hrsp (ProverAsm.Transcript.X64Tier.InRange.mono h1
          (Nat.le_add_right _ _)))

end

end ProverAsm.Commit.X64.Ood
