module

public import ProverAsm.Commit.X64.Ood.Store
public import ProverAsm.Transcript.X64Tier.Grown
public meta import ProverAsm.Commit.X64.Ood.Walks

/-!
# `ood_sample`'s growth of the proof's block: `do_reserve_and_handle`'s call to `cR`

With fewer than 24 bytes free, a store's leaf calls `do_reserve_and_handle(&ps.proof.buf, len, 24)`
(`ResLeaf`). Its precondition holds there: the proof's `RawVecInner` is the frame's `1200(%rsp)`, none of the
runtime's and off its GOT slots; the stack the call takes is below the frame; the proof's block is apart from both
(`StackOffLive` at the start, `OffStack`). It returns (`ReserveSpec`) with the proof grown into a block with room
for the value: the cut `cR` with `PR` (`res_call`). The call writes the proof's `RawVecInner`, which is in the
frame (the callee's range `1208..1224` of region 0), and may free the proof's old block, which is the fragment's
outer memory (`CallEff.outO_old`). Its new block is made of what the runtime owned at the start, unmapped memory
or the old block (`ByteOk`), so it is apart from the frame, the stack, the bytes the pool reads and the runtime's
GOT slots (`byteOk_off`).
-/

namespace ProverAsm.Commit.X64.Ood

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.TranscriptTier (ProverStateAt FsAt VecHdr)
open ProverAsm.Statement.RawVec (RawVecAt ReservePreFor)
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {sponge : Sponge} {proof : List UInt8} {buf : BitVec 64} {cap0 : Nat} {stack : List K}
  {m0 : MachineData}

/-- **A call into the runtime that may free the proof's old block**: as `CallEff.outO`, its gift `G` in the callee's
ranges `clim` or the old block, which is the outer memory and off the frame. -/
theorem CallEff.outO_old (hoff : Fragment.RegionsOff (rtL σ0 T sc) S m0 (oodRegions m0)) (hstk : StackOk m0 S)
    (hSr : Sr + 8 ≤ S) {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState} {S' : SState}
    (hA : At2 k m0 8 (OutO S σ0 pool wp T sc buf cap0 m0) H A P g st (rl1 σ0 T sc buf cap0))
    (hreg : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.envAt k g st.data).regions[r]? = some (b, n) → ∀ i < n,
      InRegions (oodRegions m0) (b + BitVec.ofNat 64 i))
    (hm : Match (A.envAt k g st.data) S' st1.data) (hrsp : rspOf st1.data = Fragment.fragBase m0)
    {σ σ' : RtState} (hσ : ∀ a, σ.own a → (rtL σ0 T sc).own a ∨ Unm m0 a) {G : BitVec 64 → Prop}
    {clim : List (Nat × Nat × Nat)} (hG : ∀ a, G a → InLim (A.envAt k g st.data) clim a ∨ InRange buf cap0 a)
    (hbuf : ∀ a, InRange buf cap0 a → ¬ InRegions (oodRegions m0) a) {d2 : MachineData}
    {Gr : BitVec 64 → Prop} (hGr : ∀ a, Gr a → InRange buf cap0 a) (hpost : RtPostRel rt Sr σ σ' G Gr st1.data d2) {B : Cut2} {g' : Nat → BitVec 64} {p : Nat} :
    CallEff (A.envAt k g st.data) (OutO S σ0 pool wp T sc buf cap0 m0) m0 B g' p clim
      (fun a => (σ.own a ∨ scratch st1.data Sr a ∨ (st1.data.dmem.get? a).isNone) ∨ InRange buf cap0 a)
      st1.data d2 (rl1 σ0 T sc buf cap0) where
  frame := hpost.2.2.2.1.mono fun a h => by
    rcases h with h | h | h | h
    · exact .inr (.inl (.inl (.inl h)))
    · exact .inr (.inl (.inl (.inr (.inl h))))
    · exact (hG a h).elim .inl fun h => .inr (.inl (.inr h))
    · exact .inr (.inl (.inl (.inr (.inr h))))
  rc a h := by
    rcases h with (h | h | h) | h
    · exact ((hσ a h).imp_left (Fragment.outF_own hoff)).imp_left outO_of_outFL
    · exact .inl (outO_of_outFL (Fragment.outF_below hoff (Fragment.callee_scratch hstk hSr hrsp h).1))
    · exact ((hA.kept.trans (hm.kept_ro hA.wf)).isNoneRt h).elim (fun h1 => .inl (h1.elim
        (fun h2 => outO_of_outFL (Fragment.outF_own hoff h2)) fun h2 => ⟨.inr h2, hbuf a h2⟩)) .inr
    · exact .inl ⟨.inr h, hbuf a h⟩
  apart r b n hr i hi h := by
    rcases h with (h | h | h) | h
    · exact (Fragment.callee_off hoff hstk hSr hσ hrsp (hreg r b n hr i hi)).1 h
    · exact (Fragment.callee_off hoff hstk hSr hσ hrsp (hreg r b n hr i hi)).2 h
    · have := hm.kept_ro hA.wf _ (hA.wf.mapped r b n hr i hi)
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
    · exact hbuf _ h (hreg r b n hr i hi)
  kept := hpost.keepGive.map_rt (f := fun R a => ((σ.own a ∨ scratch st1.data Sr a ∨ (st1.data.dmem.get? a).isNone) ∨
      InRange buf cap0 a) ∧ (R a ∨ Unm m0 a)) fun a h => h.elim
    (fun h1 => ⟨.inl (.inl h1), (hσ a h1).imp_left .inl⟩) fun h1 => ⟨.inr (hGr a h1), .inl (.inr (hGr a h1))⟩
  saved := hpost.regs

end

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {sponge : Sponge} {proof : List UInt8} {buf : BitVec 64} {cap0 : Nat} {stack : List K}
  {m0 : MachineData}

/-- **Such a byte is off the frame and the start's stack.** -/
theorem byteOk_off (h : OodPre rt S σ0 T pool wp cell sc proveOodLoc sponge proof buf cap0 stack m0)
    (hS8 : 8 ≤ S) {q : BitVec 64} (hq : ByteOk (rtL σ0 T sc) buf cap0 m0 q) :
    ¬ Fragment.InFrag m0 2888 q ∧ ¬ scratchRet m0 S q := by
  obtain ⟨-, -, hF, hRt, -, -, -, -, -, -, -, -, -, -, -, -, hlive0, -, -, -, -, -, -, -, -,
    -, -⟩ := id h
  have hreg := ood_regs h
  have hstk : StackOk m0 S := hRt.1
  have hbufM : (buf, cap0) ∈ argRegions m0 buf cap0 stack.length (sc.tbs 0 + addrOf inTaskDtpoffLabel) (addrOf inTaskTlsIndexLabel) :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hnwB : NoWrap buf cap0 := (hRt.2.2.1.2.2 _ hlive0).2.1
  have hsub := Fragment.sub_toNat hstk.1
  have hnwS : NoWrap (rspOf m0 - BitVec.ofNat 64 S) (S + 8) := by
    unfold NoWrap; rw [hsub]; have := hstk.1; have := hstk.2.1; omega
  rcases hq with (ho | hl) | hn | hb
  · exact ⟨fun hfr => (hF.byte hfr).1 ho, fun hs => hRt.2.2.2.1 q hs ho⟩
  · exact ⟨fun hfr => (hF.byte hfr).2 (blocks_regions hl), fun hs => hF.stackScratch hs (blocks_regions hl)⟩
  · have hnone : m0.dmem.get? q = none := Option.isNone_iff_eq_none.mp hn
    refine ⟨fun hfr => ?_, fun hs => ?_⟩
    · have := hF.isSome hstk hS8 hfr
      rw [hnone] at this
      cases this
    · obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hnwS hs
      have := hstk.2.2 i hi
      rw [hnone] at this
      cases this
  · have hoff := (hreg _ hbufM).1
    exact ⟨fun hfr => Fragment.not_apart hnwB hF.noWrap hb hfr (hF.stackOffLive _ hlive0),
      fun hs => Fragment.not_apart hnwB hnwS hb hs hoff.2⟩

/-- **The bytes of `SharedApart` at the start are none of the runtime's along the fragment.** -/
theorem shared_not_own (h : OodPre rt S σ0 T pool wp cell sc proveOodLoc sponge proof buf cap0 stack m0)
    {σ : RtState} {d : MachineData} (hrt : Fragment.RtF rt (rtL σ0 T sc) T sc m0 σ d) {q : BitVec 64}
    (hq : DispatchReads pool wp T cell m0.dmem q ∨ WorkerMem σ0 wp T sc.tbs m0.dmem q) : ¬ σ.own q := fun ho => by
  obtain ⟨-, ho0, -, hin⟩ := h.2.2.1.sharedApart.2.2.2.1 q hq
  rcases hrt.2.2.2.1 q ho with (h0 | h0) | h0
  · exact ho0 h0
  · obtain ⟨r, hr, hin'⟩ := blocks_regions h0
    exact hin ⟨r, List.mem_append_left _ hr, hin'⟩
  · have := shared_mapped h hq
    unfold Unm at h0
    rw [Option.isNone_iff_eq_none.mp h0] at this
    cases this

/-- **A byte the pool reads at the start, or its threads may write, is none of the runtime's along the fragment**, after
code that dispatches: not what it owned at the start, nor a scratch's line (`SharedApart`), nor a scratch's cell
(`PoolReady`). -/
theorem poolReads_not_own (h : OodPre rt S σ0 T pool wp cell sc proveOodLoc sponge proof buf cap0 stack m0)
    {σ : RtState} {fr : List (BitVec 64 × Nat)} {lines : Nat → BitVec 64 × Nat} {d : MachineData}
    (hrt : Fragment.RtF rt (rtL σ0 T sc) T sc m0 σ d) (hD : DispatchRt rt σ0 σ pool wp cell T sc fr lines m0 d)
    {q : BitVec 64} (hq : PoolReads pool wp T cell sc.tbs sc.off m0.dmem q ∨ 2 ≤ T ∧ LateMem σ0 T sc.tbs q) :
    ¬ σ.own q := by
  rcases hq with (hs | ⟨i, hi, hc⟩) | hl
  · exact shared_not_own h hrt (.inl hs)
  · exact ((hD.2.2.1.1.2.2.2.1 i hi).2.2.2.1 q hc).1
  · exact shared_not_own h hrt (shared_of_pool (.inr hl))
end

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {sponge : Sponge} {proof : List UInt8} {buf : BitVec 64} {cap0 : Nat} {stack : List K}
  {m0 : MachineData}

omit [Host] in
/-- The proof's old block: none for capacity `0`, else `(buf, cap0)`. -/
theorem mem_proofBlock {p : Nat} {b : BitVec 64 × Nat} (hb : b ∈ (heap0 buf cap0 p).proof.block 1)
    (hc : cap0 < 2 ^ 63) : b = (buf, cap0) :=
  mem_heap0_blocks buf hc p (List.mem_append_left _ (List.mem_append_left _ hb))

/-- **`do_reserve_and_handle`'s call to `cR`**: from a store's leaf at the call (`ResLeaf`), its contract (with
`Sr + 8 ≤ S` bytes of stack) returns at `cR` with `PR`, or the run stops. -/
theorem res_call (h : OodPre rt S σ0 T pool wp cell sc proveOodLoc sponge proof buf cap0 stack m0) (hS8 : 8 ≤ S)
    (hSr : Sr + 8 ≤ S) (hRS : ProverAsm.Statement.TranscriptTier.ReserveSpec rt Sr)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutO S σ0 pool wp T sc buf cap0 m0) (fun _ _ => False) cJ
      (PJ rt S σ0 T pool wp cell sc sponge proof buf cap0 stack m0) g st (rl0 σ0 T sc))
    {S' : SState} {st1 : MachineState} (hlf : ResLeaf (cJ.envAt k g st.data) (g 23).toNat S')
    (hm : Match (cJ.envAt k g st.data) S' st1.data)
    (hpc : st1.pc = Kraken.Labels.label! ProverAsm.Statement.TranscriptTier.reserveSym)
    (hret : retOf st1.data = Host.addrOf (k + 7231)) :
    Eventually (step1 Host.exe) (fun st2 => At2 k m0 8 (OutO S σ0 pool wp T sc buf cap0 m0) (fun _ _ => False) cR
      (PR rt S σ0 T pool wp cell sc sponge proof buf cap0 stack m0)
      (gC [] [] [] (cJ.envAt k g st.data) st2.data) st2 (rl1 σ0 T sc buf cap0) ∨ AtStop st2) st1 := by
  obtain ⟨hst, hw, hok, -, rdi, rsi, rdx, rsp, -⟩ := hlf
  obtain ⟨-, -, hF, hRt, -, -, -, -, -, -, -, ⟨cap, hcap, -, -, -, hc63, -⟩, hcap0, -, -, -, hlive0, hle0, -,
    -, -, -, -, -, -, -, -, -, hsp, -, -⟩ := id h
  have hreg := ood_regs h
  have hcc : cap = cap0 :=
    (Bus.X64.wordAt_of_usizeAt hcap).2.symm.trans (Bus.X64.wordAt_of_usizeAt hcap0).2
  subst hcc
  have hstk : StackOk m0 S := hRt.1
  have h8 := hF.1
  have hnwF : NoWrap (rspOf m0) 2888 := hF.2.1
  have hl := (rspOf m0).isLt
  have hfb := Fragment.fragBase_toNat h8
  have hfa : ∀ o, o < 2888 → (frameAt m0 o).toNat = (rspOf m0).toNat + o := fun o ho =>
    toNat_add_ofNat _ _ (by unfold NoWrap at hnwF; omega)
  have hbufM : (buf, cap) ∈ argRegions m0 buf cap stack.length (sc.tbs 0 + addrOf inTaskDtpoffLabel) (addrOf inTaskTlsIndexLabel) :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hpsM : (proveOodLoc.ps m0, 288) ∈ argRegions m0 buf cap stack.length (sc.tbs 0 + addrOf inTaskDtpoffLabel) (addrOf inTaskTlsIndexLabel) :=
    List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)
  have hnwB : NoWrap buf cap := (hRt.2.2.1.2.2 _ hlive0).2.1
  have hbufF : Apart buf cap (Fragment.fragBase m0) 2896 := hF.stackOffLive _ hlive0
  obtain ⟨_, hMid0, -, -, -, hlimbs, hdf⟩ := hA.p
  obtain ⟨_, _, p0, _, _, -, -, hps0, -⟩ := id hMid0
  obtain ⟨σ, lines, p, zcap, zp, hrt, hD, hps, -, hz, hfr⟩ := store_mid h hS8 hA hm hw hst
  have hb0 : (cJ.envAt k g st.data).base 0 = Fragment.fragBase m0 :=
    Env.base_eq (Fragment.region0 hA (size := 2888) rfl st.data)
  obtain ⟨-, -, hlen⟩ := vec_loads hb0 hps0.2.1.1
  have hk : KeptRel (rl0 σ0 T sc) m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hrsp : rspOf st1.data = Fragment.fragBase m0 := by
    have := hm.regs _ _ rsp
    simp only [Sym.eval] at this
    rw [hb0] at this
    exact this.trans (BitVec.add_zero _)
  have h1200 : proveOodLoc.ps m0 + BitVec.ofNat 64 240 = frameAt m0 1200 := off_add _ _ _
  have hrdi : reg st1.data .rdi = proveOodLoc.ps m0 + BitVec.ofNat 64 240 := by
    have := hm.regs _ _ rdi
    simp only [Sym.eval] at this
    rw [hb0] at this
    exact this.trans (ps_add m0 240).symm
  have hcapN : (BitVec.ofNat 64 cap).toNat = cap := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlenN : (BitVec.ofNat 64 proof.length).toNat = proof.length := by rw [BitVec.toNat_ofNat]; omega
  have hrsi : (reg st1.data .rsi).toNat = proof.length := by
    rw [show reg st1.data .rsi = _ from hm.regs _ _ rsi]
    show ((cJ.envAt k g st.data).load 0 1224 8).toNat = _
    rw [hlen, hlenN]
  have hrdx : (reg st1.data .rdx).toNat = 24 := by
    rw [show reg st1.data .rdx = _ from hm.regs _ _ rdx]
    rfl
  have hpsN : (proveOodLoc.ps m0).toNat = (rspOf m0).toNat + 960 := hfa 960 (by decide)
  have hnwPs : NoWrap (proveOodLoc.ps m0) 288 := by unfold NoWrap; rw [hpsN]; unfold NoWrap at hnwF; omega
  have h240N : (proveOodLoc.ps m0 + BitVec.ofNat 64 240).toNat = (rspOf m0).toNat + 1200 := by
    rw [h1200]; exact hfa 1200 (by decide)
  -- the `RawVecInner`'s bytes: frame bytes
  have hslot : ∀ q, InRange (proveOodLoc.ps m0 + BitVec.ofNat 64 240) 16 q → Fragment.InFrag m0 2888 q :=
    fun q hq => hF.inFrag_slot (o := 1200) (n := 16) (by decide) (by rw [show off (rspOf m0) 1200 = proveOodLoc.ps m0 + BitVec.ofNat 64 240 from h1200.symm]; exact hq)
  have hnoF : ∀ q, Fragment.InFrag m0 2888 q → ¬ σ.own q := fun q hfr ho =>
    (hrt.2.2.2.1 q ho).elim (fun h0 => h0.elim (hF.byte hfr).1 fun hl => (hF.byte hfr).2 (blocks_regions hl)) fun hu => by
      have := hF.isSome hstk hS8 hfr
      unfold Unm at hu
      rw [Option.isNone_iff_eq_none.mp hu] at this
      cases this
  have hS1 : (rspOf st1.data - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - 8 - Sr := by
    rw [hrsp, Fragment.sub_toNat (by rw [hfb]; have := hstk.1; omega), hfb]
  have hoff1 : OffStack st1.data Sr buf cap := (hreg _ hbufM).1.callee hstk hSr hrsp
  have hob : ∀ b ∈ (heap0 buf cap p).proof.block 1, b = (buf, cap) := fun b hb => mem_proofBlock hb hc63
  -- `do_reserve_and_handle`'s precondition
  have hpre : ReservePreFor 1 1 false rt Sr σ (heap0 buf cap p).proof st1.data := by
    refine ⟨hm.df.trans hdf, callee_rtPreL h hSr hrsp hk hrt, ?_, ?_,
      hps.2.1.2.1, (fun h => nomatch h), ?_, ?_, ?_⟩
    · show RawVecAt _ (reg st1.data .rdi) _
      rw [hrdi]
      exact ⟨hps.2.1.1.1, hps.2.1.1.2.1⟩
    · rw [hrsi]
      show proof.length ≤ (BitVec.ofNat 64 cap).toNat
      rw [hcapN]
      exact hle0
    · show ProverAsm.Statement.TranscriptTier.Disjoint
        ((reg st1.data .rdi, 16) :: ProverAsm.Statement.TranscriptTier.stackRegion st1.data Sr ::
          (heap0 buf cap p).proof.block 1)
      rw [hrdi]
      have hap1 := hoff1.2
      have hS0 := hstk.1
      have hS2 := hstk.2.1
      unfold NoWrap at hnwF hnwB
      unfold Apart at hbufF hap1
      rw [hS1] at hap1
      rw [hfb] at hbufF
      have hblD : ProverAsm.Statement.TranscriptTier.Disjoint ((heap0 buf cap p).proof.block 1) := by
        exact ⟨fun r hr => by rw [hob r hr]; exact hnwB,
          ProverAsm.Transcript.X64Tier.VecHdr.block_pairwise _ _ _⟩
      refine ProverAsm.Transcript.X64Tier.Disjoint.cons ?_ (fun r hr => ?_)
        (ProverAsm.Transcript.X64Tier.Disjoint.cons ?_ (fun r hr => ?_) hblD)
      · show (proveOodLoc.ps m0 + BitVec.ofNat 64 240).toNat + 16 ≤ 2 ^ 64
        rw [h240N]; omega
      · rcases List.mem_cons.mp hr with rfl | hr
        · show _ ∨ _
          simp only [ProverAsm.Statement.TranscriptTier.stackRegion]
          rw [h240N, hS1]
          omega
        · rw [hob r hr]
          show _ ∨ _
          dsimp only
          rw [h240N]
          omega
      · show (rspOf st1.data - BitVec.ofNat 64 Sr).toNat + (Sr + 8) ≤ 2 ^ 64
        rw [hS1]; omega
      · rw [hob r hr]
        show _ ∨ _
        dsimp only
        simp only [ProverAsm.Statement.TranscriptTier.stackRegion]
        rw [hS1]
        omega
    · rintro q ⟨r, hr, hin⟩
      rw [List.mem_singleton] at hr
      subst hr
      rw [hrdi] at hin
      exact hnoF q (hslot q hin)
    · intro l hl i hi hin
      rw [hrdi] at hin
      exact hF.gotApart l hl i hi (hslot _ hin)
  have hregs := env_regions rfl hA st.data
  have hreg0 : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (cJ.envAt k g st.data).regions[r]? = some (b, n) →
      ∀ i < n, InRegions (oodRegions m0) (b + BitVec.ofNat 64 i) := by
    intro r b n hr i hi
    rw [hregs] at hr
    match r, hr with
    | 0, hr =>
      cases hr
      exact ⟨_, List.mem_singleton_self _, ProverAsm.Transcript.X64Tier.inRange_add _ hi⟩
  have h0 : (cJ.envAt k g st.data).regions[0]? = some (Fragment.fragBase m0, 2896) :=
    Fragment.region0 hA (size := 2888) rfl st.data
  refine At2.callS (σ := []) (res := []) (resM := []) (p := 1) (lim := limJ) (clim := [(0, 1208, 1224)]) (cp := [])
    (Rc := fun a => (σ.own a ∨ scratch st1.data Sr a ∨ (st1.data.dmem.get? a).isNone) ∨ InRange buf cap a)
    (cut_relax hA fun _ h0 => .inl h0) hm ⟨hpc, hret⟩ (hRS σ (heap0 buf cap p).proof) hpre rfl hok fun st2 hq => ?_
  obtain ⟨σ', h', hpost, hraw, hP, -, -, hbl', hby', hlive', hmoved, hvno, -, -, hdf'⟩ := hq
  rw [hrsi, hrdx] at hP
  rw [hrsi] at hby'
  have hso := hpost.2.2.2.1
  -- the new block: one block of room
  have hpvb : h'.block 1 = [(h'.ptr, 1 * h'.cap.toNat)] := ProverAsm.Transcript.X64Tier.VecHdr.block_of_lt (n := 0) (by omega)
  have hnbL := hbl' _ (by rw [hpvb]; exact List.mem_singleton_self _)
  rw [Nat.one_mul] at hnbL
  have hswap : ProverAsm.Statement.TranscriptTier.LiveSwap σ σ' ((heap0 buf cap p).proof.block 1) (h'.block 1) :=
    ProverAsm.Transcript.X64Tier.liveSwap_of_grown hrt.2.1.2.1 hlive'
  -- each byte of the new block is one a call may make a block of
  have hbyte : ∀ i < h'.cap.toNat, ByteOk (rtL σ0 T sc) buf cap m0 (h'.ptr + BitVec.ofNat 64 i) := by
    intro i hi
    rcases hmoved with heq | hh
    · have hm' : (h'.ptr, 1 * h'.cap.toNat) ∈ (heap0 buf cap p).proof.block 1 := by
        rw [← heq, hpvb]; exact List.mem_singleton_self _
      have he := hob _ hm'
      simp only [Prod.mk.injEq, Nat.one_mul] at he
      obtain ⟨hp, hc⟩ := he
      rw [hp]
      exact .inr (.inr (ProverAsm.Transcript.X64Tier.inRange_add _ (by omega)))
    · rcases ((hh _ (by rw [hpvb]; exact List.mem_singleton_self _)).2.2 i (by simp only; omega)).1 with
        ho | hn | ⟨r, hr, hin⟩
      · exact (hrt.2.2.2.1 _ ho).elim .inl fun hu => .inr (.inl hu)
      · exact (hk.isNoneRt hn).elim .inl fun h0 => .inr (.inl h0)
      · rw [hob r hr] at hin
        exact .inr (.inr hin)
  have hnew0 : 0 < h'.cap.toNat := by omega
  have hnbF : Apart h'.ptr h'.cap.toNat (Fragment.fragBase m0) 2896 :=
    Fragment.apart_of_disjoint hnew0 (by decide) hnbL.2.2 hF.noWrap fun q h1 h2 => by
      obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists h1
      exact (byteOk_off h hS8 (hbyte i hi)).1 h2
  -- the frame's bytes but the `RawVecInner`'s: kept
  have hfrW : ∀ q, Fragment.InFrag m0 2888 q → ¬ InRange (proveOodLoc.ps m0 + BitVec.ofNat 64 240) 16 q →
      ¬ (σ.own q ∨ scratch st1.data Sr q ∨ (InRange (reg st1.data .rdi) 16 q ∨
        InRegions ((heap0 buf cap p).proof.block 1) q) ∨ (st1.data.dmem.get? q).isNone) := fun q hfr hq hw' => by
    rcases hw' with ho | hs | hg | hn
    · exact hnoF q hfr ho
    · have := (Fragment.callee_scratch hstk hSr hrsp hs).2
      replace hfr := hF.inFrag_iff.mp hfr
      omega
    · rcases hg with hg | ⟨r, hr, hin⟩
      · rw [hrdi] at hg; exact hq hg
      · rw [hob r hr] at hin
        exact Fragment.not_apart hnwB hF.noWrap hin hfr hbufF
    · have := hk.getRt (fun h0 => h0.elim (hF.byte hfr).1 fun hl => (hF.byte hfr).2 (blocks_regions hl)) (hF.isSome hstk hS8 hfr)
      rw [Option.isNone_iff_eq_none.mp hn] at this
      cases this
  have hpsK : ∀ j < 288, (j < 240 ∨ 256 ≤ j) → ¬ (σ.own (proveOodLoc.ps m0 + BitVec.ofNat 64 j) ∨
      scratch st1.data Sr (proveOodLoc.ps m0 + BitVec.ofNat 64 j) ∨
      (InRange (reg st1.data .rdi) 16 (proveOodLoc.ps m0 + BitVec.ofNat 64 j) ∨
        InRegions ((heap0 buf cap p).proof.block 1) (proveOodLoc.ps m0 + BitVec.ofNat 64 j)) ∨
      (st1.data.dmem.get? (proveOodLoc.ps m0 + BitVec.ofNat 64 j)).isNone) := fun j hj hj' =>
    hfrW _ (hF.inFrag_slot (o := 960) (n := 288) (by decide) (ProverAsm.Transcript.X64Tier.inRange_add _ hj))
      (ProverAsm.Transcript.X64Tier.not_inRange_off hnwPs hj (by decide) (by omega))
  -- the point's block: live in `σ'`, apart from the new block, kept
  have hzpb : (BitVec.ofNat 64 zp, 24 * zcap) ∉ (heap0 buf cap p).proof.block 1 := fun hb =>
    hfr.2.2 (by rw [hob _ hb]; exact hlive0)
  have hzL' : (BitVec.ofNat 64 zp, 24 * zcap) ∈ σ'.live := (hswap _).mpr (.inl ⟨hfr.2.1, hzpb⟩)
  have hzRest : (BitVec.ofNat 64 zp, 24 * zcap) ∈ ((heap0 buf cap p).proof.block 1).foldl List.erase σ.live := by
    by_cases h0 : cap = 0
    · have : (heap0 buf cap p).proof.block 1 = [] := by subst h0; simp [heap0, VecHdr.block]
      rw [this]
      exact hfr.2.1
    · have := ProverAsm.Transcript.X64Tier.VecHdr.block_of_lt (hv := (heap0 buf cap p).proof) (size := 1) (n := 0)
        (by show 0 < (BitVec.ofNat 64 cap).toNat; rw [hcapN]; omega)
      rw [this] at hzpb ⊢
      exact (List.mem_erase_of_ne fun he => hzpb (by rw [he]; exact List.mem_singleton_self _)).mpr hfr.2.1
  have hzA : Apart h'.ptr h'.cap.toNat (BitVec.ofNat 64 zp) (24 * zcap) := by
    have hpw := hpost.2.2.1.2.1
    unfold LiveDisjoint at hpw
    rw [hlive', hpvb, List.singleton_append, List.pairwise_cons] at hpw
    simpa only [Nat.one_mul] using hpw.1 _ hzRest
  have hzW : ∀ i < 24 * zcap, ¬ (σ.own (BitVec.ofNat 64 zp + BitVec.ofNat 64 i) ∨
      scratch st1.data Sr (BitVec.ofNat 64 zp + BitVec.ofNat 64 i) ∨
      (InRange (reg st1.data .rdi) 16 (BitVec.ofNat 64 zp + BitVec.ofNat 64 i) ∨
        InRegions ((heap0 buf cap p).proof.block 1) (BitVec.ofNat 64 zp + BitVec.ofNat 64 i)) ∨
      (st1.data.dmem.get? (BitVec.ofNat 64 zp + BitVec.ofNat 64 i)).isNone) := fun i hi hw' => by
    obtain ⟨hzby, -, hzs⟩ := hfr.1.2.2 i hi
    have hzF : ¬ Fragment.InFrag m0 2888 (BitVec.ofNat 64 zp + BitVec.ofNat 64 i) := fun hfr' =>
      hzby.elim (hF.byte hfr').1 fun h => h.elim (fun hn => by
        have := hF.isSome hstk hS8 hfr'
        rw [Option.isNone_iff_eq_none.mp hn] at this
        cases this) id
    rcases hw' with ho | hs | hg | hn
    · exact hrt.2.1.1 _ hfr.2.1 i hi ho
    · exact hzs (Fragment.callee_scratchRet hstk hSr hrsp
        (ProverAsm.Transcript.X64Tier.InRange.mono hs (Nat.le_add_right _ _)))
    · rcases hg with hg | ⟨r, hr, hin⟩
      · rw [hrdi] at hg; exact hzF (hslot _ hg)
      · have hrL := (hps.2.1.2.1 r hr).1
        rw [hob r hr] at hin hrL
        have hne : (BitVec.ofNat 64 zp, 24 * zcap) ≠ (buf, cap) := fun he => hfr.2.2 (he ▸ hlive0)
        have hap : Apart (BitVec.ofNat 64 zp) (24 * zcap) buf cap :=
          @List.Pairwise.forall _ _ _ ⟨fun _ _ h ↦ Or.symm h⟩ hrt.2.1.2.1 _ hfr.2.1 _ hrL hne
        exact Fragment.not_apart hfr.1.2.1 hnwB (ProverAsm.Transcript.X64Tier.inRange_add _ hi) hin hap
    · have := hfr.1.1 i hi
      rw [Option.isNone_iff_eq_none.mp hn] at this
      cases this
  -- the runtime and the pool: the call is one that dispatches, freeing the old block
  have hD2 : DispatchRt rt σ σ' pool wp cell T { sc with lines := lines } ((heap0 buf cap p).proof.block 1) lines
      st1.data st2.data := by
    refine DispatchRt.of_rtPostRel hpost (fun _ h0 => h0) hD.2.2.1 (fun q hq _ hw' => ?_) (fun b hb hsb => ?_)
      (fun q hq ⟨r, hr, hin⟩ => ?_) (fun i h0' hi hb => ?_) (fun b hb hn => (hswap b).mpr (.inl ⟨hb, hn⟩))
      (fun b hb hnb q hq => ?_) (fun q hq => ?_)
    · have hq0 := poolReads_back hD hq
      have ho := reads_late_off h hq0
      rcases hw' with hw' | hw' | hw' | ⟨r, hr, hin⟩
      · exact poolReads_not_own h hrt hD hq0 hw'
      · exact ho.2.1 (Fragment.callee_scratchRet hstk hSr hrsp
          (ProverAsm.Transcript.X64Tier.InRange.mono hw' (Nat.le_add_right _ _)))
      · rw [hrdi] at hw'
        exact ho.2.2 ⟨_, List.mem_append_left _ hpsM,
          ProverAsm.Transcript.X64Tier.InRange.of_off (m := 288) hw' (by decide) hnwPs⟩
      · rw [hob r hr] at hin
        exact ho.2.2 ⟨_, List.mem_append_left _ hbufM, hin⟩
    · -- the old block is no scratch line: its first byte was none of the runtime's memory at the start
      rw [hob b hb] at hsb
      obtain ⟨i, hi, he⟩ := List.mem_map.mp hsb
      rw [List.mem_range] at hi
      have hc0 : 0 < cap := by
        have := ProverAsm.Transcript.X64Tier.VecHdr.pos_of_mem hb (by decide)
        rw [hob b hb] at this
        exact this
      have hin : InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 buf := by
        rw [he]
        have := ProverAsm.Transcript.X64Tier.inRange_add buf (show 0 < cap from hc0)
        rwa [BitVec.add_zero] at this
      rcases hD.2.2.2.2.1 i hi buf hin with ((ho | hn | ⟨j, hj, hj'⟩) | ⟨r, hr, _⟩)
      · have := (hreg _ hbufM).2.1 0 hc0
        rw [off, BitVec.add_zero] at this
        exact this ho
      · have := (hRt.2.2.1.2.2 _ hlive0).1 0 hc0
        rw [BitVec.add_zero, Option.isNone_iff_eq_none.mp hn] at this
        cases this
      · exact hsp buf ⟨_, List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj,
          List.mem_cons_of_mem _ List.mem_cons_self⟩, hj'⟩ ⟨_, List.mem_append_left _ hbufM,
          by have := ProverAsm.Transcript.X64Tier.inRange_add buf hc0; rwa [BitVec.add_zero] at this⟩
      · exact absurd hr List.not_mem_nil
    · rw [hob r hr] at hin
      rcases hq with hq | ⟨i, hi, hq | hq⟩
      · exact (reads_late_off h (poolReads_back hD (.inl (.inl hq)))).2.2 ⟨_, List.mem_append_left _ hbufM, hin⟩
      · exact hsp q ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hq⟩
          ⟨_, List.mem_append_left _ hbufM, hin⟩
      · -- a thread's words are the pool's threads'
        have hsh : DispatchReads pool wp T cell m0.dmem q ∨ WorkerMem σ0 wp T sc.tbs m0.dmem q := by
          rcases hq with hq | ⟨hi0, hq⟩
          · exact .inr (.inl ⟨i, hi, .inr hq⟩)
          · exact .inr (.inr ⟨by omega, .inl ⟨i, hi0, hi, .inr hq⟩⟩)
        exact (hF.sharedApart.2.2.2.1 q hsh).2.2.2
          ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ hbufM)), hin⟩
    · -- the old block is no thread's record: the record is off the arguments
      have he := Prod.mk.inj (hob _ hb)
      have hin : InRange (σ.thr i) threadBytes (σ.thr i) := inRange_self (by decide)
      refine (reads_late_off h (.inr ⟨by omega, lateMem_threads hD.2.2.2.2.2.2.2
        (.inl (.inl ⟨i, h0', hi, .inl hin⟩))⟩)).2.2 ⟨(buf, cap), List.mem_append_left _ hbufM, ?_⟩
      show InRange buf cap (σ.thr i)
      rw [he.1, he.2] at hin
      rw [he.1]
      exact hin
    · have hbn : b ∈ h'.block 1 := ((hswap b).mp hb).resolve_left fun h => hnb h.1
      rcases hmoved with heq | hh
      · exact .inr (.inr ⟨b, by rw [heq] at hbn; exact hbn, hq⟩)
      · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
        exact ((hh b hbn).2.2 i hi).1
    · rcases hpost.2.2.2.2.1 q hq with h1 | h1 | h1 | h1
      · exact .inl h1
      · exact .inr (.inl h1)
      · exact absurd hq (hvno q ⟨_, List.mem_singleton_self _, h1⟩)
      · exact .inr (.inr h1)
  have hDall : DispatchRt rt σ0 σ' pool wp cell T sc [(buf, cap)] lines m0 st2.data :=
    (hD.trans_live hD2 (hk.off.mono fun _ h0 => .inl (rtMem_of_rtL h0)) fun b hb hns hnf => (hswap b).mpr (.inl ⟨hD.2.1 b hb hns List.not_mem_nil,
      fun h => hnf (List.mem_append_right _ h)⟩)).freed_mono fun b hb => by
        rw [List.nil_append] at hb
        rw [hob b hb]
        exact List.mem_singleton_self _
  -- the cut `cR`
  refine ⟨CallEff.outO_old (regionsOffL h hS8) hstk hSr (cut_relax hA fun _ h0 => .inl h0) hreg0 hm hrsp hrt.2.2.2.1
      (fun a ha => ha.elim (fun ha => .inl (by
        rw [hrdi] at ha
        exact ProverAsm.Transcript.X64Tier.inLim_of_mem (q := (0, 1208, 1224)) (List.mem_singleton_self _)
          (inLim_slot hF.1 hF.2.1 h0 (o := 1200) (n := 16) (by decide) (by rw [← h1200]; exact ha))))
        fun ⟨r, hr, hin⟩ => .inr (by rw [hob r hr] at hin; exact hin))
      (fun a ha ⟨r, hr, hin⟩ => by
        rw [oodRegions, List.mem_singleton] at hr
        subst hr
        exact Fragment.not_apart hnwB hF.noWrap ha hin hbufF)
      (fun a ⟨r, hr, hin⟩ => by rw [hob r hr] at hin; exact hin) hpost,
    fun c hc => absurd hc List.not_mem_nil, fresh2_none (by decide), fun q hq => by simp [cR] at hq,
    fun q hq => by simp [cR] at hq, fun a ha => .inl (covered_all (gC_gok [] [] [] _ st2.data)
      (by decide +kernel : (cJ.dirty ++ limJ ++ [(0, 1208, 1224)]).all (covered [] (exOf [] []) cJ cR) = true)
      (ha.resolve_right fun h => h)),
    σ', lines, p, zcap, zp, h', ⟨hDall, ⟨?_, ?_, ?_, fun b hb => ?_, rfl, fun i hi => absurd hi (Nat.not_lt_zero _),
      ?_⟩, by omega, ⟨?_, fun _ => hnbL.1⟩, fun q hq => ⟨fun hz' => Fragment.not_apart hnbL.2.2
        hfr.1.2.1 hq hz' hzA, ?_⟩, fun q hq hr => ?_, ?_, ?_⟩, hlimbs, hdf'⟩
  · -- the sponge's state
    have hSS : ProverAsm.Statement.Transcript.stateSize = 240 := rfl
    exact ProverAsm.Transcript.X64Tier.FsAt.keep hps.1 hso fun i hi => hpsK i (by omega) (.inl (by omega))
  · -- the proof's `Vec`, grown
    have hw16 : WordAt st2.data.dmem (proveOodLoc.ps m0 + BitVec.ofNat 64 240 + 16#64) 8 proof.length := by
      refine ProverAsm.Transcript.X64Tier.WordAt.keep hps.2.1.1.2.2.1 hso fun i hi => ?_
      rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addr_add, addr_add]
      exact hpsK _ (by omega) (.inr (by omega))
    exact ProverAsm.Transcript.X64Tier.bytesVecAt_of_grown (by rw [← hrdi]; exact hraw) hbl' hby'
      hps.2.1.2.2 hw16 (by show proof.length ≤ h'.cap.toNat; omega)
  · -- the openings' `Vec`
    refine ProverAsm.Transcript.X64Tier.VecHdrAt.keep hps.2.2.1 hso fun i hi => ?_
    have hOO : ProverAsm.Statement.TranscriptTier.openingsOff = 264 := rfl
    have hVS : ProverAsm.Statement.TranscriptTier.vecSize = 24 := rfl
    rw [addr_add]
    exact hpsK _ (by omega) (.inr (by omega))
  · simp [heap0, VecHdr.block] at hb
  · -- the `ProverState` and its blocks
    have hblocks : ({ heap0 buf cap p with proof := h' } : ProverAsm.Statement.TranscriptTier.PsHeap).blocks =
        [(h'.ptr, 1 * h'.cap.toNat)] := by
      simp only [ProverAsm.Statement.TranscriptTier.PsHeap.blocks, hpvb]
      simp [heap0, VecHdr.block]
    rw [hblocks]
    refine ⟨fun r hr => ?_, List.pairwise_pair.mpr ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact hnwPs
      · simpa only [Nat.one_mul] using hnbL.2.2
    · rw [Nat.one_mul]
      dsimp only
      have hPS : ProverAsm.Statement.TranscriptTier.psSize = 288 := rfl
      have hrl := (rspOf m0).isLt
      unfold Apart at hnbF ⊢
      rw [hfb] at hnbF
      rw [hpsN]
      omega
  · -- the new block is the old or one handed out of it or of the runtime's memory
    by_cases heqn : (h'.ptr, h'.cap.toNat) = (buf, cap)
    · exact .inl (by rw [heqn])
    · refine .inr fun b hb => ?_
      rw [List.mem_singleton] at hb
      subst hb
      refine ⟨hnbL.2.1, hnbL.2.2, fun i hi => ⟨?_, hpost.2.2.1.1 _ hnbL.1 i hi,
        (byteOk_off h hS8 (hbyte i hi)).2⟩⟩
      rcases hbyte i hi with (h1 | h1) | h1 | h1
      · exact .inl h1
      · exact .inr (.inr (.inr (rtMem_of_blocks h1)))
      · exact .inr (.inl h1)
      · exact .inr (.inr (.inl ⟨_, List.mem_singleton_self _, h1⟩))
  · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
    exact hbyte i hi
  · -- no byte of the new block is one the pool read at the start
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
    have hbufOff : ¬ InRange buf cap (h'.ptr + BitVec.ofNat 64 i) := fun hin =>
      (reads_late_off h hr).2.2 ⟨_, List.mem_append_left _ hbufM, hin⟩
    rcases hmoved with heq | hh
    · have hm' : (h'.ptr, 1 * h'.cap.toNat) ∈ (heap0 buf cap p).proof.block 1 := by
        rw [← heq, hpvb]; exact List.mem_singleton_self _
      have he := hob _ hm'
      simp only [Prod.mk.injEq, Nat.one_mul] at he
      obtain ⟨hp', hc⟩ := he
      rw [hp'] at hbufOff
      exact hbufOff (ProverAsm.Transcript.X64Tier.inRange_add _ (by omega))
    · rcases ((hh _ (by rw [hpvb]; exact List.mem_singleton_self _)).2.2 i (by simp only; omega)).1 with
        ho | hn | ⟨r, hr', hin⟩
      · exact poolReads_not_own h hrt hD hr ho
      · have := hr.elim (PoolReady.reads_mapped h.2.2.2.2.1) fun hl => (pool_facts h (.inr hl)).1
        refine (hk.isNoneRt hn).elim (reads_not_rtL h hr) fun h0 => ?_
        rw [Option.isNone_iff_eq_none.mp h0] at this
        cases this
      · rw [hob r hr'] at hin
        exact hbufOff hin
  · -- the challenges, kept
    obtain ⟨dz, hv, hzc, hzp, hag⟩ := hz
    refine ⟨dz, hv, hzc, hzp, fun q hq => (hso q fun hw' => ?_).trans (hag q hq)⟩
    rcases hq with hq | hq
    · refine hfrW q (hF.inFrag_slot (o := 320) (n := 24) (by decide) hq) (fun h2 => ?_) hw'
      rw [inRange_iff (by rw [hfa 320 (by decide)]; unfold NoWrap at hnwF; omega), hfa 320 (by decide)] at hq
      rw [inRange_iff (by rw [h240N]; unfold NoWrap at hnwF; omega), h240N] at h2
      omega
    · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
      exact hzW i hi hw'
  · exact ⟨⟨(hpost.2.2.1.2.2 _ hzL').1, hfr.1.2.1, fun i hi => ⟨(hfr.1.2.2 i hi).1,
      hpost.2.2.1.1 _ hzL' i hi, (hfr.1.2.2 i hi).2.2⟩⟩, hzL', hfr.2.2⟩

end


section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {sponge : Sponge} {proof : List UInt8} {buf : BitVec 64} {cap0 : Nat} {stack : List K}
  {m0 : MachineData}

omit [Kraken.Labels] in
/-- A block handed out from `m` to `d` is one to `d'` with the same bytes, `d`'s memory kept. -/
theorem Handed.keep {S : Nat} {σ σ' : RtState} {G : BitVec 64 → Prop} {m d d' : MachineData} {p : BitVec 64}
    {n : Nat} (h : Handed S σ σ' G m d p n) (hk : Kept d.dmem d'.dmem) : Handed S σ σ' G m d' p n :=
  ⟨fun i hi => hk _ (h.1 i hi), h.2.1, h.2.2⟩

/-- **`Room` where memory did not change.** -/
theorem Room.keep {σ : RtState} {lines : Nat → BitVec 64 × Nat} {p zcap zp : Nat} {pv : VecHdr}
    {d d' : MachineData} (h : Room rt S σ0 T pool wp cell sc sponge proof buf cap0 stack m0 σ lines p zcap zp pv d)
    (hk : Kept d.dmem d'.dmem) (hs : ∀ q, d'.dmem.get? q = d.dmem.get? q) :
    Room rt S σ0 T pool wp cell sc sponge proof buf cap0 stack m0 σ lines p zcap zp pv d' := by
  obtain ⟨hD, hps, hroom, ⟨hmv, hlv⟩, hbo, hpr, ⟨dz, hv, hzc, hzp, hag⟩, hfr⟩ := h
  have hso : SameOutside d.dmem d'.dmem (fun _ => False) := fun q _ => hs q
  refine ⟨hD.keep hk hso (fun _ h => h.elim) (fun _ _ _ _ h => h),
    ProverAsm.Transcript.X64Tier.ProverStateAt.keep hps hk hso (fun _ h => h.elim) fun b hb => ?_, hroom,
    ⟨hmv.imp id fun hh b hb => Handed.keep (hh b hb) hk, hlv⟩, hbo, hpr,
    ⟨dz, hv, hzc, hzp, fun q hq => (hs q).trans (hag q hq)⟩, ⟨Handed.keep hfr.1 hk, hfr.2⟩⟩
  rcases List.mem_append.mp hb with hb | hb
  · rcases List.mem_append.mp hb with hb | hb
    · exact (hps.2.1.2.1 b hb).1
    · exact (hps.2.2.2.1 b hb).1
  · have h0 : ({ heap0 buf cap0 p with proof := pv } : ProverAsm.Statement.TranscriptTier.PsHeap).slots = [] :=
      List.eq_nil_of_length_eq_zero hps.2.2.2.2.1
    rw [h0] at hb
    exact absurd hb List.not_mem_nil

end


section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {sponge : Sponge} {proof : List UInt8} {buf : BitVec 64} {cap0 : Nat} {stack : List K}
  {m0 : MachineData}

/-- **A frame word no cut's write reaches** (`o + 8` off region 0's dirty ranges `dirty`): as at the start
(`frameWord`), at a cut of the fragment whose region 0 is the frame. -/
theorem load_frameWord {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} {rs ix : List (BitVec 64 × Nat)}
    (hF : FragmentFrame σ0 pool wp cell T sc S 2888 rs m0 ix)
    {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 8 (OutO S σ0 pool wp T sc buf cap0 m0) H c P g st rel) (hrs : c.rs = rsF)
    (hH : ∀ g a, ¬ H g a) {o : Nat} (ho : o + 8 ≤ 2888)
    (hdir : c.dirty.all (fun q => q.1 == 0 && (decide (q.2.2 ≤ o + 8) || decide (o + 16 ≤ q.2.1))) = true) :
    (c.envAt k g st.data).load 0 (o + 8) 8 = BitVec.ofNat 64 (frameWord m0 o) := by
  have h0 : (c.envAt k g st.data).regions[0]? = some (Fragment.fragBase m0, 2896) :=
    Fragment.region0 hA (size := 2888) (by rw [hrs]; rfl) st.data
  have hb0 : (c.envAt k g st.data).base 0 = Fragment.fragBase m0 := Env.base_eq h0
  have h8 := hF.1
  have hnwF : NoWrap (rspOf m0) 2888 := hF.2.1
  have hfb := Fragment.fragBase_toNat h8
  have ha : Fragment.fragBase m0 + BitVec.ofNat 64 (o + 8) = off (rspOf m0) o := by
    rw [Fragment.fragBase_add m0 (j := o + 8) (by omega), Nat.add_sub_cancel]
  have hbyte : ∀ i < 8, st.data.dmem.get? (off (rspOf m0) o + BitVec.ofNat 64 i) =
      m0.dmem.get? (off (rspOf m0) o + BitVec.ofNat 64 i) := fun i hi => by
    have hpN : (off (rspOf m0) o + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat + (o + i) := by
      rw [show off (rspOf m0) o + BitVec.ofNat 64 i = rspOf m0 + BitVec.ofNat 64 (o + i) from off_add _ _ _]
      exact toNat_add_ofNat _ _ (by unfold NoWrap at hnwF; omega)
    have hfr : InRange (Fragment.fragBase m0) 2896 (off (rspOf m0) o + BitVec.ofNat 64 i) := by
      unfold NoWrap at hnwF
      rw [inRange_iff (by rw [hfb]; omega), hfb, hpN]
      omega
    refine hA.frame _ fun hw => ?_
    rcases hw with ⟨q, hq, b, sz, hb, h1, h2⟩ | hw | hw | hw
    · simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at hdir
      obtain ⟨hq0, hq'⟩ := hdir q hq
      rw [hq0, h0, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, -⟩ := hb
      rw [hfb, hpN] at h1 h2
      omega
    · exact hH _ _ hw
    · exact hw.2 ⟨_, List.mem_singleton_self _, hfr⟩
    · have := hF.2.2.1 (o + i) (by omega)
      unfold Unm at hw
      rw [show off (rspOf m0) o + BitVec.ofNat 64 i = rspOf m0 + BitVec.ofNat 64 (o + i) from off_add _ _ _] at hw
      rw [Option.isNone_iff_eq_none.mp hw] at this
      cases this
  have hw : ProverAsm.Runtime.wordOf st.data.dmem (off (rspOf m0) o) 8 = frameWord m0 o := by
    unfold frameWord ProverAsm.Runtime.wordOf
    congr 1
    exact List.map_congr_left fun i hi => by rw [hbyte i (List.mem_range.mp hi)]
  have e : (c.envAt k g st.data).mem0 = st.data.dmem := rfl
  have hl := ((c.envAt k g st.data).load 0 (o + 8) 8).isLt
  rw [ProverAsm.Transcript.X64Tier.load_toNat_wordOf, hb0, ha, e] at hl
  apply BitVec.eq_of_toNat_eq
  rw [ProverAsm.Transcript.X64Tier.load_toNat_wordOf, hb0, ha, e, BitVec.toNat_ofNat, ← hw,
    Nat.mod_eq_of_lt hl]

/-- The ghosts of the append from `cR`: RBP and R13 reloaded from `1696(%rsp)` and `136(%rsp)`. -/
abbrev σR : List (Nat × Sym) := σW (.load 0 1704 8) (.load 0 144 8)

/-- **`wR` to the append**: from `cR`, RBP and R13 reloaded, the cut `cW` with `PW`, region 1 in the proof's new
block. -/
theorem cR_step (h : OodPre rt S σ0 T pool wp cell sc proveOodLoc sponge proof buf cap0 stack m0) (hS8 : 8 ≤ S)
    (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutO S σ0 pool wp T sc buf cap0 m0) (fun _ _ => False) cR
      (PR rt S σ0 T pool wp cell sc sponge proof buf cap0 stack m0) g st (rl1 σ0 T sc buf cap0))
    {R : MachineState → Prop}
    (hW : ∀ g' st', At2 k m0 8 (OutO S σ0 pool wp T sc buf cap0 m0) (fun _ _ => False) cW
      (PW rt S σ0 T pool wp cell sc sponge proof buf cap0 stack m0) g' st' (rl1 σ0 T sc buf cap0) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  refine At2.walk (cuts := cuts) (jt := jt) hp hA wR ⟨trivial, trivial⟩ ⟨fun s ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hF := h.2.2.1
  obtain ⟨σ, lines, p, zcap, zp, pv, hroom, hlimbs, hdf⟩ := hA.p
  have hb0 : (cR.envAt k g st.data).base 0 = Fragment.fragBase m0 :=
    Env.base_eq (Fragment.region0 hA (size := 2888) rfl st.data)
  have hok := wR_ok
  have hw : writesWithin wR.S0 [] = true := by
    have h2 := hok
    simp only [edgeOk2, Bool.and_eq_true] at h2
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, hw⟩, _⟩, _⟩ := h2
    exact hw
  have hk := hm.kept_ro hA.wf
  have hs := hm.sameOutside_within hA.wf hw
  have hroom' := Room.keep hroom hk fun q => hs q fun hq => not_inLim_nil hq
  obtain ⟨-, hps, hrm, -, hbo, -⟩ := hroom
  obtain ⟨-, hptr, hlen⟩ := vec_loads hb0 hps.2.1.1
  have hpvb : pv.block 1 = [(pv.ptr, 1 * pv.cap.toNat)] :=
    ProverAsm.Transcript.X64Tier.VecHdr.block_of_lt (n := 0) (by omega)
  have hbl := hroom'.2.1.2.1.2.1 _ (by rw [hpvb]; exact List.mem_singleton_self _)
  rw [Nat.one_mul] at hbl
  have hnwB : NoWrap pv.ptr pv.cap.toNat := hbl.2.2
  have hapB : Apart pv.ptr pv.cap.toNat (Fragment.fragBase m0) 2896 :=
    Fragment.apart_of_disjoint (by omega) (by decide) hnwB hF.noWrap fun q h1 h2 =>
      (byteOk_off h hS8 (hbo q h1).2).1 h2
  have hslotN : (pv.ptr + BitVec.ofNat 64 proof.length).toNat = pv.ptr.toNat + proof.length :=
    toNat_add_ofNat _ _ (by unfold NoWrap at hnwB; omega)
  have hapS : Apart (pv.ptr + BitVec.ofNat 64 proof.length) 24 (Fragment.fragBase m0) 2896 :=
    ProverAsm.Commit.X64.Apart.sub hapB (by omega) (by omega)
  have h27 : gOf σR (cR.envAt k g st.data) 27 = pv.ptr + BitVec.ofNat 64 proof.length := by
    show BinOp.apply .add .W64 ((cR.envAt k g st.data).load 0 1216 8) ((cR.envAt k g st.data).load 0 1224 8) = _
    rw [hptr, hlen]
    rfl
  have h24 : gOf σR (cR.envAt k g st.data) 24 = BitVec.ofNat 64 proof.length := hlen
  have h17 : gOf σR (cR.envAt k g st.data) 17 = Fragment.fragBase m0 := by
    show g 17 = _
    exact Fragment.base17 hA
  have hfr1 : Fresh2 m0 s.data (OutO S σ0 pool wp T sc buf cap0 m0) cW (gOf σR (cR.envAt k g st.data)) 1 := by
    intro r hr b n hb
    have hr1 : r = 1 := by
      by_contra hne
      rw [Cut.regions_get, List.getElem?_eq_none (by simp [cW, rsF]; omega)] at hb
      cases hb
    subst hr1
    have hb' : some (gOf σR (cR.envAt k g st.data) 27, 24) = some (b, n) := hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    rw [h27]
    refine ⟨fun i hi => ?_, by unfold NoWrap at hnwB ⊢; omega, fun r2 b2 n2 hne hb2 _ => ?_,
      fun hn => absurd (by decide) hn, fun _ i hi => ?_⟩
    · rw [addr_add]
      exact hbl.2.1 _ (by omega)
    · have hr2 : r2 = 0 := by
        by_contra hne2
        rw [Cut.regions_get, List.getElem?_eq_none (by simp [cW, rsF]; omega)] at hb2
        cases hb2
      subst hr2
      have hb2' : some (gOf σR (cR.envAt k g st.data) 17, 2896) = some (b2, n2) := hb2
      simp only [Option.some.injEq, Prod.mk.injEq] at hb2'
      obtain ⟨rfl, rfl⟩ := hb2'
      rw [h17]
      exact hapS
    · have hq : InRange pv.ptr pv.cap.toNat (pv.ptr + BitVec.ofNat 64 proof.length + BitVec.ofNat 64 i) := by
        rw [addr_add]
        exact ProverAsm.Transcript.X64Tier.inRange_add _ (by omega)
      have hnf : ¬ InRegions (oodRegions m0) (pv.ptr + BitVec.ofNat 64 proof.length + BitVec.ofNat 64 i) :=
        fun ⟨r, hr, hin⟩ => by
          rw [oodRegions, List.mem_singleton] at hr
          subst hr
          exact (byteOk_off h hS8 (hbo _ hq).2).1 hin
      rcases (hbo _ hq).2 with ho | hn | hb
      · exact .inl (outO_of_rtL ho hnf)
      · exact .inr (Option.isNone_iff_eq_none.mp hn)
      · exact .inl ⟨.inr hb, hnf⟩
  have hb0' : (cW.envAt k (gOf σR (cR.envAt k g st.data)) s.data).base 0 = Fragment.fragBase m0 := h17
  obtain ⟨-, hptr', -⟩ := vec_loads hb0' hroom'.2.1.2.1.1
  have hdF : ∀ {o : Nat}, o + 8 ≤ 2888 →
      cR.dirty.all (fun q => q.1 == 0 && (decide (q.2.2 ≤ o + 8) || decide (o + 16 ≤ q.2.1))) = true →
      (cR.envAt k g st.data).load 0 (o + 8) 8 = BitVec.ofNat 64 (frameWord m0 o) :=
    fun ho hd => load_frameWord hF hA rfl (fun _ _ h => h) ho hd
  refine hW _ _ (hA.next (B := cW) hm hpc (σ := σR) (p := 1) (lim := []) hok hfr1 (fun q hq => ?_)
    (fun q hq => absurd hq List.not_mem_nil)
    (fun a h => .inl (covered_all (fun _ _ => rfl)
      (by decide +kernel : (cR.dirty ++ []).all (covered σR [] cR cW) = true) (h.resolve_right id)))
    ⟨σ, lines, p, zcap, zp, pv, hroom', h24, h27, hdF (o := 1696) (by decide) (by decide),
      hdF (o := 136) (by decide) (by decide), hlimbs, hm.df.trans hdf⟩)
  simp only [cW, List.mem_singleton] at hq
  subst hq
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [hptr']
  show pv.ptr + gOf σR (cR.envAt k g st.data) 24 = gOf σR (cR.envAt k g st.data) 27 + BitVec.ofInt 64 0
  rw [h24, h27, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

end

end

end ProverAsm.Commit.X64.Ood
