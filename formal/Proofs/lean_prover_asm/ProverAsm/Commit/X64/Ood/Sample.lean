module

public import ProverAsm.Commit.X64.Ood.Inv
public import ProverAsm.Commit.X64.Ood.State
public import ProverAsm.Commit.X64.Ood.Walks
public import ProverAsm.Runtime.DispatchRt
public import ProverAsm.Transcript.X64Tier.Common
public import ProverAsm.Transcript.X64Tier.SampleVec.Contract
public meta import ProverAsm.Commit.X64.Ood.Walks

/-!
# `ood_sample` from its start to `sample_vec`'s return (`c0` to `cS`)

At `c0` the state is the start `m0` (`P0`). The walk `w0` writes the callees' return slot and calls
`ProverState::sample_vec(320(%rsp), 960(%rsp), log_n)` (`c0_step`). Its precondition holds there (`sv_pre`): the
runtime as at the start, the `ProverState` the transcript tier's (`ps_at`, kept across the walk by
`ProverStateAt.keep`), the round constants, the point's `Vec`, the `ProverState`, its proof's block and the round
constants apart from each other and from the callee's stack, and none of the runtime's, and what a call site adds to
`SampleVecPre` (`SampleVec.CallPre`): RSP `8` modulo `16`, `log_n < 2^58`, the point's `Vec` data memory, it and the
`ProverState` off the GOT slots. After it the cut is `cS`
with `PS` (`sv_call`): the runtime along the fragment and since the start as after a call that dispatches
(`DispatchRt.of_rtPost`, its pool-read bytes off the callee's footprint by `Fragment.poolReads_off`), the
`ProverState` holding the sponge after the `log_n` challenges, the challenges in the point's `Vec` and its new block.
-/

namespace ProverAsm.Commit.X64.Ood

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels]

/-- The facts at `c0`: the state is the start. -/
def P0 (m0 : MachineData) (_ : Nat → BitVec 64) (d : MachineData) : Prop := d = m0

/-- The `log_n` challenges the sponge draws from the start, and the sponge it leaves. -/
abbrev zOf (sponge : Sponge) (m0 : MachineData) : List E × Sponge := sampledN sponge (proveOodLoc.logN m0)

/-- **The facts at `cS`**: the direction flag clear; the runtime at some `σ`, along the fragment and since the start
as after a call that dispatches and frees nothing; the `ProverState` holding the sponge after the challenges, its
proof and heap as at the start (`heap0`, the openings' pointer `p`); the challenges in the point's `Vec` at
`320(%rsp)`, whose capacity `zcap` and pointer `zp` name the one block live since the start, each byte the
runtime's at the start or not data memory then; the proof's block as at the start. -/
def PS (rt : Runtime) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (sponge : Sponge)
    (proof : List UInt8) (buf : BitVec 64) (cap0 : Nat) (m0 : MachineData) (_ : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  d.df = false ∧ ∃ σ p zcap zp, Fragment.RtF rt σ0 T sc m0 σ d ∧
    DispatchRt rt σ0 σ pool wp cell T sc [] sc.lines m0 d ∧
    ProverStateAt σ d.dmem (proveOodLoc.ps m0) (zOf sponge m0).2 proof [] (heap0 buf cap0 p) ∧
    ProverAsm.Statement.VecEAt (fun _ ↦ True) d.dmem (frameAt m0 320) (zOf sponge m0).1 ∧
    WordAt d.dmem (frameAt m0 320) 8 zcap ∧ WordAt d.dmem (frameAt m0 320 + 8#64) 8 zp ∧
    σ.live = (BitVec.ofNat 64 zp, 24 * zcap) :: σ0.live ∧
    (∀ i < 24 * zcap, σ0.own (BitVec.ofNat 64 zp + BitVec.ofNat 64 i) ∨
      Unm m0 (BitVec.ofNat 64 zp + BitVec.ofNat 64 i)) ∧
    ∀ q, InRange buf cap0 q → d.dmem.get? q = m0.dmem.get? q

omit [Kraken.Labels] in
/-- A byte of the range `(0, 0, 8)` of the frame region is one of the callees' return slot. -/
theorem retSlot_of_inLim {m0 : MachineData} (h8 : 8 ≤ (rspOf m0).toNat) (hnw : NoWrap (rspOf m0) 2888)
    {env : Env} (h0 : env.regions[0]? = some (Fragment.fragBase m0, 2896)) {a : BitVec 64}
    (h : InLim env [(0, 0, 8)] a) : InRange (Fragment.fragBase m0) 8 a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  rw [List.mem_singleton] at hq
  subst hq
  rw [h0, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  have hfb := Fragment.fragBase_toNat h8
  unfold NoWrap at hnw
  rw [inRange_iff (by rw [hfb]; omega)]
  exact ⟨by simpa using h1, h2⟩

omit [Kraken.Labels] in
/-- A byte of a frame slot `(o, n)` is in the range `(0, o + 8, o + 8 + n)` of the frame region. -/
theorem inLim_slot {m0 : MachineData} (h8 : 8 ≤ (rspOf m0).toNat) (hnw : NoWrap (rspOf m0) 2888)
    {env : Env} (h0 : env.regions[0]? = some (Fragment.fragBase m0, 2896)) {o n : Nat} (hon : o + n ≤ 2888)
    {a : BitVec 64} (h : InRange (frameAt m0 o) n a) : InLim env [(0, o + 8, o + 8 + n)] a := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) h
  have hfb := Fragment.fragBase_toNat h8
  unfold NoWrap at hnw
  have hfa : (frameAt m0 o).toNat = (rspOf m0).toNat + o := toNat_add_ofNat _ _ (by omega)
  rw [inRange_iff (by rw [hfa]; omega), hfa] at h
  exact ⟨_, List.mem_singleton_self _, _, _, h0, by simp only; omega, by simp only; omega⟩

omit [Kraken.Labels] in
theorem apart_symm {a b : BitVec 64} {n m : Nat} (h : Apart a n b m) : Apart b m a n := by
  unfold Apart at *
  omega

variable {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {sponge : Sponge} {proof : List UInt8} {buf : BitVec 64} {cap0 : Nat} {stack : List K} {m0 : MachineData}

/-- **`sample_vec`'s precondition at its call** (`SampleVec.CallPre`) `d`, entered at the frame's base with `Sr + 8 ≤ S` bytes of
stack: the point's `Vec` at `320(%rsp)` (RDI), the `ProverState` (RSI), `log_n` (RDX); memory as at the start but
in the callees' return slot; the runtime as at the start. -/
theorem sv_pre (h : OodPre rt S σ0 T pool wp cell sc proveOodLoc sponge proof buf cap0 stack m0)
    (hSr : Sr + 8 ≤ S) {p : Nat} (hp : UsizeAt m0.dmem (off (proveOodLoc.ps m0) 272) p) {d : MachineData}
    (hrsp : rspOf d = Fragment.fragBase m0) (hrdi : reg d .rdi = frameAt m0 320)
    (hrsi : reg d .rsi = proveOodLoc.ps m0) (hrdx : (reg d .rdx).toNat = proveOodLoc.logN m0)
    (hdf : d.df = false) (hk : Kept m0.dmem d.dmem)
    (hs : SameOutside m0.dmem d.dmem (InRange (Fragment.fragBase m0) 8))
    (hrt : Fragment.RtF rt σ0 T sc m0 σ0 d) :
    ProverAsm.Transcript.X64Tier.SampleVec.CallPre rt Sr σ0 sponge proof [] (heap0 buf cap0 p) d := by
  have hS8 : 8 ≤ S := by omega
  obtain ⟨-, -, hF, hRt, -, -, -, -, hrc, -, -, ⟨cap, hcap, -, -, -, hc63, -⟩, hcap0, -, -, -, hlive, -, -, -, -, -,
    -, hL63, -, -, -, hapF, -, -, -⟩ := id h
  have hreg := ood_regs h
  have hcc : cap = cap0 :=
    (Bus.X64.wordAt_of_usizeAt hcap).2.symm.trans (Bus.X64.wordAt_of_usizeAt hcap0).2
  subst hcc
  have hstk := hRt.1
  have hnwF : NoWrap (rspOf m0) 2888 := hF.2.1
  have hpsM : (proveOodLoc.ps m0, 288) ∈ argRegions m0 buf cap stack.length (sc.tbs 0 + addrOf inTaskDtpoffLabel) (addrOf inTaskTlsIndexLabel) :=
    List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)
  have hbufM : (buf, cap) ∈ argRegions m0 buf cap stack.length (sc.tbs 0 + addrOf inTaskDtpoffLabel) (addrOf inTaskTlsIndexLabel) :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hrcM : rcR ∈ argRegions m0 buf cap stack.length (sc.tbs 0 + addrOf inTaskDtpoffLabel) (addrOf inTaskTlsIndexLabel) := rcR_mem ..
  have hoff : ∀ r ∈ argRegions m0 buf cap stack.length (sc.tbs 0 + addrOf inTaskDtpoffLabel) (addrOf inTaskTlsIndexLabel), OffStack d Sr r.1 r.2 :=
    fun r hr => (hreg r hr).1.callee hstk hSr hrsp
  have hF320 : OffStack d Sr (frameAt m0 320) 24 := hF.offStack hstk hSr hrsp (by decide) (by decide)
  have hrcl : ProverAsm.Statement.Keccak.rcBytes.length = 192 := rfl
  -- the point's `Vec` and the frame's other slots, apart from the arguments
  have hF320M : (frameAt m0 320, 24) ∈ proveOodLoc.frame m0 := List.mem_cons_self
  have hFapart : ∀ r ∈ argRegions m0 buf cap stack.length (sc.tbs 0 + addrOf inTaskDtpoffLabel) (addrOf inTaskTlsIndexLabel), 0 < r.2 → Apart (frameAt m0 320) 24 r.1 r.2 :=
    fun r hr hn => Fragment.apart_of_disjoint (by decide) hn hF320.1 (hoff r hr).1
      fun q h1 h2 => hapF q ⟨_, hF320M, h1⟩ ⟨_, hr, h2⟩
  have hFps : Apart (frameAt m0 320) 24 (proveOodLoc.ps m0) 288 := by
    have h1 : (frameAt m0 320).toNat = (rspOf m0).toNat + 320 := toNat_add_ofNat _ _ (by unfold NoWrap at hnwF; omega)
    have h2 : (proveOodLoc.ps m0).toNat = (rspOf m0).toNat + 960 :=
      toNat_add_ofNat _ _ (by unfold NoWrap at hnwF; omega)
    unfold Apart
    omega
  -- the `ProverState` apart from the others (`ps_apart`); the proof's block, writable, from the round constants,
  -- read-only (`OodPre`'s `RegionsRo`, its cross part)
  have hrcT : rcR ∈ restRegions m0 buf cap stack.length (sc.tbs 0 + addrOf inTaskDtpoffLabel) (addrOf inTaskTlsIndexLabel) :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))
  have hpsrc : Apart (proveOodLoc.ps m0) 288 rcR.1 rcR.2 := ps_apart h hrcT
  have hpsbuf : Apart (proveOodLoc.ps m0) 288 buf cap := ps_apart h (r := (buf, cap))
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ List.mem_cons_self)))))
  have hbufrc : Apart buf cap rcR.1 rcR.2 := (ood_ro h).cross' (r := (buf, cap))
    (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))
  have hstkNW : NoWrap (rspOf d - BitVec.ofNat 64 Sr) (Sr + 8) := by
    have hs1 := (Fragment.callee_rtPre hRt hSr hrsp hk hrt.1 hrt.2.1 hrt.2.2.1 fun _ h => .inl h).1
    unfold NoWrap
    rw [Fragment.sub_toNat hs1.1]
    have := hs1.1
    have := hs1.2.1
    omega
  have h16 : (rspOf d).toNat % 16 = 8 := by
    rw [hrsp, Fragment.fragBase_toNat hF.1]
    have := hF.1
    have := h.2.1
    omega
  have hn58 : (reg d .rdx).toNat < 2 ^ 58 := by
    rw [hrdx]
    exact Nat.lt_of_le_of_lt hL63 (by decide)
  have hgotV : GotApart (reg d .rdi) 24 := by
    rw [hrdi]
    exact Fragment.GotApart.sub hF.gotApart fun q hq => hF.inFrag_slot (o := 320) (n := 24) (by decide) hq
  have hmapV : Mapped d.dmem (reg d .rdi) 24 := by
    rw [hrdi]
    exact fun i hi => hk _ (hF.2.2.1.shift (o := 320) (n' := 24) (by decide) i hi)
  have hgotPs : GotApart (reg d .rsi) psSize := by
    rw [hrsi]
    exact (hreg _ hpsM).2.2
  refine ⟨⟨Fragment.callee_rtPre hRt hSr hrsp hk hrt.1 hrt.2.1 hrt.2.2.1 fun _ h => .inl h, hdf, ?_, ?_, ?_, ?_, ?_⟩,
    h16, hn58, hgotV, hmapV, hgotPs⟩
  · rw [hrsi]
    refine ProverAsm.Transcript.X64Tier.ProverStateAt.keep (ps_at h hp) hk hs
      (fun q hq => ⟨fun hin => retSlot_not h hS8 hpsM hin hq, fun ⟨b, hb, hin⟩ => ?_⟩)
      fun b hb => mem_heap0_blocks buf hc63 p hb ▸ hlive
    rw [mem_heap0_blocks buf hc63 p hb] at hin
    exact retSlot_not h hS8 hbufM hin hq
  · exact ProverAsm.Transcript.X64Tier.BytesAt.keep hrc hs fun i hi hq =>
      retSlot_not h hS8 hrcM (ProverAsm.Transcript.X64Tier.inRange_add rcR.1 (n := rcR.2)
        (by rw [hrcl] at hi; exact hi)) hq
  · rw [hrdx]
    exact Nat.lt_of_le_of_lt hL63 (by decide)
  · rw [hrdi, hrsi]
    have hblocks : (heap0 buf cap p).blocks = [] ∨ (heap0 buf cap p).blocks = [(buf, cap)] := by
      by_cases h0 : cap = 0
      · subst h0
        exact .inl (by simp [heap0, PsHeap.blocks, VecHdr.block])
      · exact .inr (heap0_blocks buf hc63 (Nat.pos_of_ne_zero h0) p)
    have hcap : (heap0 buf cap p).blocks = [(buf, cap)] → 0 < cap := fun hb => by
      by_cases h0 : cap = 0
      · subst h0
        simp [heap0, PsHeap.blocks, VecHdr.block] at hb
      · omega
    have hrcpos : 0 < rcR.2 := Nat.succ_pos 191
    rcases hblocks with hb | hb
    · rw [hb]
      refine ⟨fun r hr => ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact hstkNW
        · exact hF320.1
        · exact (hoff _ hrcM).1
        · exact (hoff _ hpsM).1
      · refine List.Pairwise.cons (fun b hb => ?_) (List.Pairwise.cons (fun b hb => ?_)
          (List.Pairwise.cons (fun b hb => ?_) (List.Pairwise.cons (fun b hb => ?_) List.Pairwise.nil)))
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl | rfl
          · exact apart_symm hF320.2
          · exact apart_symm (hoff _ hrcM).2
          · exact apart_symm (hoff _ hpsM).2
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl
          · exact hFapart _ hrcM hrcpos
          · exact hFps
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          subst hb
          exact apart_symm hpsrc
        · exact absurd hb List.not_mem_nil
    · rw [hb]
      have hc := hcap hb
      refine ⟨fun r hr => ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        · exact hstkNW
        · exact hF320.1
        · exact (hoff _ hrcM).1
        · exact (hoff _ hpsM).1
        · exact (hoff _ hbufM).1
      · refine List.Pairwise.cons (fun b hb => ?_) (List.Pairwise.cons (fun b hb => ?_)
          (List.Pairwise.cons (fun b hb => ?_) (List.Pairwise.cons (fun b hb => ?_)
            (List.Pairwise.cons (fun b hb => ?_) List.Pairwise.nil))))
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl | rfl | rfl
          · exact apart_symm hF320.2
          · exact apart_symm (hoff _ hrcM).2
          · exact apart_symm (hoff _ hpsM).2
          · exact apart_symm (hoff _ hbufM).2
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl | rfl
          · exact hFapart _ hrcM hrcpos
          · exact hFps
          · exact hFapart _ hbufM hc
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl
          · exact apart_symm hpsrc
          · exact apart_symm hbufrc
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          subst hb
          exact hpsbuf
        · exact absurd hb List.not_mem_nil
  · rw [hrdi, hrsi]
    rintro q ⟨r, hr, hin⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (hF.byte (hF.inFrag_slot (o := 320) (n := 24) (by decide) hin)).1
    · obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange (hoff _ hpsM).1 hin
      exact (hreg _ hpsM).2.1 i hi
    · obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange (hoff _ hrcM).1 hin
      exact (hreg _ hrcM).2.1 i hi

end

section
variable [Host] {k : Nat}

/-- **`w0` to `sample_vec`'s call.** -/
theorem c0_step (hp : Placed code k) {m0 : MachineData} {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 8 Out H c0 P g st rel) {R : MachineState → Prop}
    (hsv : ∀ st1 : MachineState, Match (c0.envAt k g st.data) w0.S0 st1.data →
      st1.pc = Kraken.Labels.label! sampleVecSym → retOf st1.data = Host.addrOf (k + 3681) →
      Eventually (step1 Host.exe) R st1) :
    Eventually (step1 Host.exe) R st :=
  At2.walk (cuts := cuts) (jt := jt) hp hA w0 ⟨rfl, trivial⟩
    ⟨fun s h => hsv s h.1 h.2.2.1 h.2.2.2, trivial⟩

variable {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {sponge : Sponge} {proof : List UInt8} {buf : BitVec 64} {cap0 : Nat} {stack : List K} {m0 : MachineData}

/-- **`sample_vec`'s call to `cS`**: from `w0`'s leaf at the call, `sample_vec`'s contract (with `Sr + 8 ≤ S` bytes
of stack) returns at `cS` with `PS`, or the run stops. -/
theorem sv_call (h : OodPre rt S σ0 T pool wp cell sc proveOodLoc sponge proof buf cap0 stack m0)
    (hSr : Sr + 8 ≤ S) (hsv : ProverAsm.Transcript.X64Tier.SampleVec.CallSpec rt Sr) {st st1 : MachineState}
    (hA : At2 k m0 8 (OutO S σ0 pool wp T sc buf cap0 m0) (fun _ _ => False) c0 (P0 m0) (startG m0) st)
    (hm : Match (c0.envAt k (startG m0) st.data) w0.S0 st1.data)
    (hpc : st1.pc = Kraken.Labels.label! sampleVecSym) (hret : retOf st1.data = Host.addrOf (k + 3681)) :
    Eventually (step1 Host.exe) (fun st2 => At2 k m0 8 (OutO S σ0 pool wp T sc buf cap0 m0) (fun _ _ => False) cS
      (PS rt σ0 T pool wp cell sc sponge proof buf cap0 m0) (gC [] [] [] (c0.envAt k (startG m0) st.data) st2.data)
        st2 (rl0 σ0 T sc) ∨ AtStop st2) st1 := by
  obtain ⟨d, pc⟩ := st
  have hd : m0 = d := hA.p.symm
  subst hd
  obtain ⟨-, -, hF, hRt, hready, -, -, -, -, -, -, -, -, -, ⟨p, hp⟩, -, hlive0, -, -, -, -, -, hL1, -, -, -, -, hapF, hsp, -,
    -⟩ := id h
  have hstk : StackOk m0 S := hRt.1
  have hS8 : 8 ≤ S := by omega
  have hk1 : Kept m0.dmem st1.data.dmem := hm.kept_ro hA.wf
  have h0 : (c0.envAt k (startG m0) m0).regions[0]? = some (Fragment.fragBase m0, 2896) :=
    Fragment.region0 hA (size := 2888) rfl m0
  have hb0 : (c0.envAt k (startG m0) m0).base 0 = Fragment.fragBase m0 := Fragment.base17 hA
  obtain ⟨rdi, rsi, rdx, rsp⟩ := w0_regs
  obtain ⟨hok, hcov, hwr⟩ := w0_ok
  have hrsp : rspOf st1.data = Fragment.fragBase m0 := by
    have := hm.regs _ _ rsp
    simp only [Sym.eval] at this
    rw [hb0] at this
    exact this.trans (BitVec.add_zero _)
  have hrdi : reg st1.data .rdi = frameAt m0 320 := by
    have := hm.regs _ _ rdi
    simp only [Sym.eval] at this
    rw [hb0] at this
    exact this.trans (Fragment.fragBase_add m0 (j := 328) (by omega))
  have hrsi : reg st1.data .rsi = proveOodLoc.ps m0 := by
    have := hm.regs _ _ rsi
    simp only [Sym.eval] at this
    rw [hb0] at this
    exact this.trans (Fragment.fragBase_add m0 (j := 968) (by omega))
  have hrdx : (reg st1.data .rdx).toNat = proveOodLoc.logN m0 := by
    have := hm.regs _ _ rdx
    simp only [Sym.eval] at this
    exact (congrArg BitVec.toNat this).trans (Keep.word_frameAt hF.2.2.1 (by omega))
  -- the walk wrote the callees' return slot only
  have hs1 : SameOutside m0.dmem st1.data.dmem (InRange (Fragment.fragBase m0) 8) :=
    (hm.sameOutside_within hA.wf hwr).mono fun a ha => retSlot_of_inLim hF.1 hF.2.1 h0 ha
  have hrt1 : Fragment.RtF rt σ0 T sc m0 σ0 st1.data :=
    Fragment.RtF.walk hF hstk hS8 hA rfl (Fragment.rtF_start hRt) hm (by decide) hwr
  have hpsM : (proveOodLoc.ps m0, 288) ∈ argRegions m0 buf cap0 stack.length (sc.tbs 0 + addrOf inTaskDtpoffLabel) (addrOf inTaskTlsIndexLabel) :=
    List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)
  -- the bytes the pool reads are off the callee's footprint and the walk's
  have hrdOff := fun q (hq : PoolReads pool wp T cell sc.tbs sc.off m0.dmem q) =>
    Fragment.poolReads_off (rs := argRegions m0 buf cap0 stack.length (sc.tbs 0 + addrOf inTaskDtpoffLabel) (addrOf inTaskTlsIndexLabel) ++ proveOodLoc.frame m0) hF hready hsp hq
  have hretS : ∀ a, InRange (Fragment.fragBase m0) 8 a → scratchRet m0 S a := fun a ha => by
    have hsub := Fragment.sub_toNat hstk.1
    have hfb := Fragment.fragBase_toNat hF.1
    have hl := (rspOf m0).isLt
    have := hstk.1
    have := hstk.2.1
    unfold scratchRet
    rw [inRange_iff (by rw [hfb]; omega), hfb] at ha
    rw [inRange_iff (by rw [hsub]; omega), hsub]
    omega
  have harr : 2 ≤ T → ∀ q, InRange wp (workerBytes * T) q → st1.data.dmem.get? q = m0.dmem.get? q := fun hT q hq =>
    hs1 q fun hr => (hrdOff q (.inl (.inl ⟨hT, .inr (.inl hq)⟩))).2.1 (hretS q hr)
  have hD1 : DispatchRt rt σ0 σ0 pool wp cell T sc [] sc.lines m0 st1.data :=
    DispatchRt.of_agree ⟨hrt1.1, hrt1.2.1, hrt1.2.2.1⟩ hready ⟨rfl, rfl⟩ (Kept.off hk1)
      (fun q hq _ => hs1 q fun hr => (hrdOff q hq).2.1 (hretS q hr)) rfl fun _ h => .inl h
  have hG : ∀ a, (InRange (reg st1.data .rdi) 24 a ∨ InRange (reg st1.data .rsi) psSize a) →
      InLim (c0.envAt k (startG m0) m0) [(0, 328, 352), (0, 968, 1256)] a := by
    rintro a (ha | ha)
    · rw [hrdi] at ha
      exact ProverAsm.Transcript.X64Tier.inLim_of_mem (q := (0, 328, 352)) List.mem_cons_self
        (inLim_slot hF.1 hF.2.1 h0 (o := 320) (n := 24) (by decide) ha)
    · rw [hrsi] at ha
      exact ProverAsm.Transcript.X64Tier.inLim_of_mem (q := (0, 968, 1256))
        (List.mem_cons_of_mem _ List.mem_cons_self) (inLim_slot hF.1 hF.2.1 h0 (o := 960) (n := 288) (by decide) ha)
  have hreg : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (c0.envAt k (startG m0) m0).regions[r]? = some (b, n) →
      ∀ i < n, ProverAsm.Statement.Commit.X64.InRegions (oodRegions m0) (b + BitVec.ofNat 64 i) := by
    intro r b n hr i hi
    rw [c0_env_regions] at hr
    match r, hr with
    | 0, hr =>
      cases hr
      exact ⟨_, List.mem_singleton_self _, ProverAsm.Transcript.X64Tier.inRange_add _ hi⟩
  have hpre := sv_pre h hSr hp hrsp hrdi hrsi hrdx (hm.df.trans h.1) hk1 hs1 hrt1
  refine At2.callS (σ := []) (res := []) (resM := []) (p := 1) (lim := [(0, 0, 8)])
    (clim := [(0, 328, 352), (0, 968, 1256)]) (cp := [])
    (Rc := fun a => σ0.own a ∨ scratch st1.data Sr a ∨ (st1.data.dmem.get? a).isNone)
    (hA.toRel (rel := rl0 σ0 T sc)) hm ⟨hpc, hret⟩ (hsv σ0 sponge proof [] (heap0 buf cap0 p)) hpre rfl hok fun st2 hq => ?_
  obtain ⟨⟨σ', hpost, hdf2, hown', hps', hvec, zcap, zp, hzc, hzp, hlv⟩, -⟩ := hq
  rw [hrdx, hrsi] at hps'
  rw [hrdx, hrdi] at hvec
  rw [hrdi] at hzc hzp
  rw [hrdx] at hlv
  obtain ⟨-, hlive', hbytes'⟩ := hlv.resolve_left fun h0 => absurd h0.1 (by omega)
  -- neither the walk nor the call writes the proof's block
  have hbufK : ∀ q, InRange buf cap0 q → st2.data.dmem.get? q = m0.dmem.get? q := fun q hq => by
    have hbufM : (buf, cap0) ∈ argRegions m0 buf cap0 stack.length (sc.tbs 0 + addrOf inTaskDtpoffLabel)
        (addrOf inTaskTlsIndexLabel) :=
      List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hL := hRt.2.2.1.2.2 _ hlive0
    obtain ⟨i, hi, he⟩ := Fragment.off_of_inRange hL.2.1 hq
    have hmq : (m0.dmem.get? q).isSome := by rw [he]; exact hL.1 i hi
    have hoff := (ood_regs h _ hbufM).1
    have hs : ¬ scratchRet m0 S q := Fragment.not_scratchRet_of_offStack hstk hoff hq
    refine (hpost.2.2.2.1 q fun hw => ?_).trans (hs1 q fun hr => hs (hretS q hr))
    rcases hw with hw | hw | (hw | hw) | hw
    · rw [he] at hw
      exact hRt.2.2.1.1 _ hlive0 i hi hw
    · exact hs (Fragment.callee_scratchRet hstk hSr hrsp
        (ProverAsm.Transcript.X64Tier.InRange.mono hw (Nat.le_add_right _ _)))
    · rw [hrdi] at hw
      exact hapF q ⟨(frameAt m0 320, 24), List.mem_map.mpr ⟨(320, 24), by decide, rfl⟩, hw⟩ ⟨_, hbufM, hq⟩
    · rw [hrsi] at hw
      exact Fragment.not_apart (ood_regs h _ hpsM).1.1 hoff.1 hw hq
        (ps_apart h (r := (buf, cap0)) (by simp [restRegions]))
    · have := hk1 q hmq
      rw [Option.isNone_iff_eq_none.mp hw] at this
      cases this
  have hkl : ∀ b ∈ σ0.live, b ∈ σ'.live := fun b hb => by rw [hlive']; exact List.mem_cons_of_mem _ hb
  refine ⟨CallEff.outO (regionsOff_start h hS8) (regionsOffL h hS8) hstk hSr hA.toRel hreg hm hrsp (fun _ h => .inl h) hG hpost,
    fun c hc => absurd hc List.not_mem_nil, fresh2_none (by decide), fun q hq => by simp [cS] at hq,
    fun q hq => by simp [cS] at hq, fun a ha => .inl (covered_all (gC_gok [] [] [] _ st2.data) hcov
      (ha.resolve_right fun h => h)),
    hdf2, σ', p, zcap, zp, Fragment.RtF.post hrt1 hk1 hpost hown' hkl, ?_, hps', hvec, hzc, hzp, hlive',
    fun i hi => (hbytes' _ (ProverAsm.Transcript.X64Tier.inRange_add _ hi)).imp_right (Fragment.unm_of_kept hk1), hbufK⟩
  -- the walk and the call, one call that dispatches with no new lines
  have hD2 : DispatchRt rt σ0 σ' pool wp cell T sc [] sc.lines st1.data st2.data :=
    DispatchRt.of_rtPost (freed := []) hpost hD1.2.2.1
      (fun q hq _ hw => by
        have ho := hrdOff q (hq.imp_left (Or.imp_left (ProverX64V3Clmul.Runtime.poolMem_congr_of harr q).mp))
        rcases hw with hw | hw | hw | hw
        · exact ho.1 hw
        · exact ho.2.1 (ProverAsm.Transcript.X64Tier.InRange.mono
            (Fragment.callee_scratch hstk hSr hrsp hw).1 (by omega))
        · rw [hrdi] at hw
          exact ho.2.2 ⟨_, List.mem_append_right _ List.mem_cons_self, hw⟩
        · rw [hrsi] at hw
          exact ho.2.2 ⟨_, List.mem_append_left _ hpsM, hw⟩)
      (fun _ h => absurd h List.not_mem_nil) (fun _ _ ⟨_, hr, _⟩ => absurd hr List.not_mem_nil)
      (fun _ _ _ h => absurd h List.not_mem_nil)
      (fun b hb _ => hkl b hb)
      (fun b hb hnb q hq => by
        rw [hlive'] at hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact (hbytes' q hq).elim .inl fun h => .inr (.inl h)
        · exact absurd hb hnb)
      fun q hq => (hown' q hq).elim .inl fun h => .inr (.inl h)
  exact hD1.trans_live hD2 (Kept.off hk1) fun b hb _ _ => hkl b hb

end

end

end ProverAsm.Commit.X64.Ood
