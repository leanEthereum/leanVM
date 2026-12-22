module

public import ProverX64V3Clmul.KeccakGkr.Prove.Shape
public import ProverX64V3Clmul.KeccakGkr.Prove.Callees
public import ProverX64V3Clmul.Runtime.Common
public import NativeProver.Transcript.Bytes

/-!
# `Witness::prove`'s segment: `sample_vec` (x86-64)

The segment's challenges, `ps.sample_vec(shape.seg_log())`, called from `c33` (`depth` above
`12`, no segment bit) or `c55`.

- `psAt_keep`: a transcript in memory survives writes off it and off its blocks;
- `seg_pre`: before the first call, with memory the entry's off the frame, `sample_vec`'s
  precondition holds with the callees' `S` bytes of stack;
- `seg_call`: the call, from `c33` or `c55`, to its return at `c64` (`P64`: the runtime, the
  transcript after the samples, the segment's `Vec`), or a stop;
- `c33_step`, `c55_step`, and `to_seg`: from the entry to `c64` or a stop.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier LeanVM.Protocol.Compile

/-! ## Memory that survives writes -/

public section

theorem bytesAt_agree {d d' : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs)
    (hag : ∀ i < bs.length, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    BytesAt d' a bs := fun i hi ↦ (hag i hi).trans (h i hi)

theorem blocksLive_keep {σ : RtState} {d d' : DataMem} {bs : List Region} (h : BlocksLive σ d bs)
    (hk : Kept d d') : BlocksLive σ d' bs :=
  fun b hb ↦ ⟨(h b hb).1, fun i hi ↦ hk _ ((h b hb).2.1 i hi), (h b hb).2.2⟩

theorem eq_add_of_inRange {a p : BitVec 64} {n : Nat} (h : InRange a n p) :
    ∃ j < n, p = a + BitVec.ofNat 64 j :=
  ⟨(p - a).toNat, h, by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩

theorem add_add_ofNat (a : BitVec 64) (o i : Nat) :
    a + BitVec.ofNat 64 o + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (o + i) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem vecHdrAt_agree {d d' : DataMem} {a : BitVec 64} {hh : VecHdr} {len : Nat}
    (h : VecHdrAt d a hh len)
    (hag : ∀ i < 24, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    VecHdrAt d' a hh len :=
  ⟨WordAt.of_agree h.1 fun i hi ↦ hag i (by omega),
    WordAt.of_agree h.2.1 fun i hi ↦ by
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat]
      exact hag _ (by omega),
    WordAt.of_agree h.2.2.1 fun i hi ↦ by
      rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_add_ofNat]
      exact hag _ (by omega),
    h.2.2.2⟩

theorem bytesVecAt_keep {σ : RtState} {d d' : DataMem} {a : BitVec 64} {hh : VecHdr}
    {bs : List UInt8} (h : BytesVecAt σ d a hh bs) (hk : Kept d d')
    (hag : ∀ i < 24, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i))
    (hblk : ∀ b ∈ hh.block 1, ∀ i < b.2,
      d'.get? (b.1 + BitVec.ofNat 64 i) = d.get? (b.1 + BitVec.ofNat 64 i)) :
    BytesVecAt σ d' a hh bs := by
  refine ⟨vecHdrAt_agree h.1 hag, blocksLive_keep h.2.1 hk, bytesAt_agree h.2.2 fun i hi ↦ ?_⟩
  have hle := h.1.2.2.2
  have hcap : hh.cap ≠ 0 := fun h0 ↦ by
    rw [h0, show (0 : BitVec 64).toNat = 0 from rfl] at hle; omega
  have hb1 : hh.block 1 = [(hh.ptr, 1 * hh.cap.toNat)] := by
    unfold VecHdr.block; split
    · exact absurd ‹_› hcap
    · rfl
  exact hblk (hh.ptr, 1 * hh.cap.toNat) (by rw [hb1]; exact List.mem_singleton_self _) i
    (by simp only; omega)

/-- **A transcript survives writes** that keep data memory mapped and miss it and its blocks. -/
theorem psAt_keep {σ : RtState} {d d' : DataMem} {a : BitVec 64} {sp : Sponge}
    {pf : List UInt8} {os : List (List UInt8)} {h : PsHeap} (hp : ProverStateAt σ d a sp pf os h)
    (hk : Kept d d') {W : BitVec 64 → Prop} (hs : SameOutside d d' W)
    (hW : ∀ p, W p → ¬InRange a psSize p ∧ ¬InRegions h.blocks p) :
    ProverStateAt σ d' a sp pf os h := by
  obtain ⟨⟨bytes, hsb, hb⟩, hpv, hov, hobl, hsl, hslots, hdis⟩ := hp
  have agA : ∀ i < psSize, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i) :=
    fun i hi ↦ hs _ fun hw ↦ (hW _ hw).1 (inRange_of_lt _ hi)
  have agB : ∀ b ∈ h.blocks, ∀ i < b.2,
      d'.get? (b.1 + BitVec.ofNat 64 i) = d.get? (b.1 + BitVec.ofNat 64 i) :=
    fun b hb i hi ↦ hs _ fun hw ↦ (hW _ hw).2 ⟨b, hb, inRange_of_lt _ hi⟩
  have hlen := NativeProver.Transcript.length_stateBytes hsb
  refine ⟨⟨bytes, hsb, bytesAt_agree hb fun i hi ↦ agA i (by
      rw [hlen] at hi; exact Nat.lt_of_lt_of_le hi (by decide))⟩,
    bytesVecAt_keep hpv hk (fun i hi ↦ by
        rw [add_add_ofNat]; exact agA _ (by simp only [proofOff, psSize]; omega))
      fun b hb ↦ agB b (by simp only [PsHeap.blocks, List.mem_append]; exact .inl (.inl hb)),
    vecHdrAt_agree hov fun i hi ↦ by
      rw [add_add_ofNat]; exact agA _ (by simp only [openingsOff, psSize]; omega),
    blocksLive_keep hobl hk, hsl, fun i hi hs' ↦ ?_, hdis⟩
  have hle := hov.2.2.2
  have hcap : h.openings.cap ≠ 0 := fun h0 ↦ by
    rw [h0, show (0 : BitVec 64).toNat = 0 from rfl] at hle; omega
  have hb1 : h.openings.block vecSize = [(h.openings.ptr, vecSize * h.openings.cap.toNat)] := by
    unfold VecHdr.block; split
    · exact absurd ‹_› hcap
    · rfl
  have hob : (h.openings.ptr, vecSize * h.openings.cap.toNat) ∈ h.blocks := by
    simp [PsHeap.blocks, hb1]
  refine bytesVecAt_keep (hslots i hi hs') hk (fun j hj ↦ ?_) fun b hb ↦ agB b ?_
  · rw [add_add_ofNat]
    exact agB _ hob _ (by simp only [vecSize] at *; omega)
  · simp only [PsHeap.blocks, List.mem_append, List.mem_flatMap]
    exact .inr ⟨_, List.getElem_mem hs', hb⟩

end

/-! ## `sample_vec`'s precondition -/

theorem rcBytes_length : ProverAsm.Statement.Keccak.rcBytes.length = rcSize := by
  rw [ProverAsm.Statement.Keccak.rcBytes, List.length_flatMap]
  simp [LeanVM.Protocol.KeccakHash.wordBytes]
  rfl

public section

variable [Kraken.Labels] {c : Call}

namespace ProvePre

variable (he : Entry c)
include he

/-- The frame's bytes are on the call's stack. -/
theorem frame_stack' {p : BitVec 64} (hp : InFrame c p) : scratchRet c.m0 c.n p := by
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  have hsub : (rspOf c.m0 - BitVec.ofNat 64 2000).toNat = (rspOf c.m0).toNat - 2000 := by
    rw [toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]
  unfold InFrame at hp
  rw [inRange_iff (by rw [hsub]; omega), hsub] at hp
  rw [he.stack_iff]
  omega

/-- The pairwise facts of `ProvePre.apart` past the opening: the round constants, the transcript
and its blocks. -/
theorem apartRest :
    let L := (rcAddr, rcSize) :: (reg c.m0 .rdx, psSize) :: c.h.blocks
    (∀ r ∈ L, NoWrap r.1 r.2) ∧ (∀ r ∈ L, Apart c.lo (c.n + 8) r.1 r.2) ∧
      (∀ r ∈ L, Apart (reg c.m0 .rdi) 48 r.1 r.2) ∧ L.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2 := by
  intro L
  obtain ⟨hnw, hpw⟩ := he.apart
  rw [stackRegion_eq] at hnw hpw
  have h1 := List.pairwise_cons.mp hpw
  have h2 := List.pairwise_cons.mp h1.2
  exact ⟨fun r hr ↦ hnw r (.tail _ (.tail _ hr)), fun r hr ↦ h1.1 r (.tail _ hr), h2.1, h2.2⟩

/-- A byte of a region apart from the call's stack is no frame byte. -/
theorem notFrame {b : BitVec 64} {n : Nat} (hnw : NoWrap b n) (ha : Apart c.lo (c.n + 8) b n)
    {p : BitVec 64} (hp : InRange b n p) : ¬InFrame c p := fun hf ↦ by
  obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hp
  exact he.notStack_of_apart hnw ha hi (he.frame_stack' hf)


/-- **`sample_vec`'s precondition before the first call**: memory the entry's off the frame, RSP
`2000` below the entry's (the call pushed its return address), `out` the segment's `Vec` in the
frame (code offset `472`), the transcript at RSI, `n` below `2^59`; with the callees' `S` bytes of
stack. -/
theorem seg_pre {m : MachineData} (hk : Kept c.m0.dmem m.dmem)
    (hs : SameOutside c.m0.dmem m.dmem (InFrame c))
    (hr : rspOf m = rspOf c.m0 - BitVec.ofNat 64 2000)
    (hdi : reg m .rdi = c.base + BitVec.ofNat 64 488) (hsi : reg m .rsi = reg c.m0 .rdx)
    (hdx : (reg m .rdx).toNat < 2 ^ 59) (hdf : m.df = false) :
    SampleVecPre c.rt c.S c.σ c.sp c.pf c.os c.h m := by
  obtain ⟨hnwL, hstkL, -, hpwL⟩ := he.apartRest
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  have hnotF : ∀ r ∈ (rcAddr, rcSize) :: (reg c.m0 .rdx, psSize) :: c.h.blocks, ∀ p,
      InRange r.1 r.2 p → ¬InFrame c p :=
    fun r hr p hp ↦ he.notFrame (hnwL r hr) (hstkL r hr) hp
  have hlo : rspOf m - BitVec.ofNat 64 c.S = c.lo := by
    show _ = rspOf c.m0 - BitVec.ofNat 64 (c.S + 2000)
    rw [hr, BitVec.sub_sub, ← BitVec.ofNat_add, Nat.add_comm]
  have hb488 : (c.base + BitVec.ofNat 64 488).toNat = c.base.toNat + 488 :=
    toNat_add_ofNat _ _ (by omega)
  refine ⟨ProverX64V3Clmul.Runtime.RtPre.of_push (j := 2000) he.rt hr hk hs, hdf, ?_, ?_, hdx,
    ?_, ?_⟩
  · rw [hsi]
    exact psAt_keep he.ps hk hs fun p hp ↦
      ⟨fun hin ↦ hnotF _ (.tail _ (.head _)) p hin hp,
        fun ⟨r, hr, hin⟩ ↦ hnotF r (.tail _ (.tail _ hr)) p hin hp⟩
  · exact bytesAt_agree he.rc fun i hi ↦ hs _
      (hnotF _ (.head _) _ (inRange_of_lt _ (by rw [rcBytes_length] at hi; exact hi)))
  · rw [hdi, hsi]
    refine ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr ↦ ?_,
      List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, hpwL⟩⟩⟩
    · rcases List.mem_cons.mp hr with rfl | hr
      · show NoWrap (rspOf m - BitVec.ofNat 64 c.S) (c.S + 8)
        rw [hlo]; unfold NoWrap; omega
      rcases List.mem_cons.mp hr with rfl | hr
      · unfold NoWrap; simp only; omega
      · exact hnwL r hr
    · show Apart (rspOf m - BitVec.ofNat 64 c.S) (c.S + 8) r.1 r.2
      rw [hlo]
      rcases List.mem_cons.mp hr with rfl | hr
      · unfold Apart; simp only; omega
      · exact Apart.sub (o := 0) (hstkL r hr) (by omega) (by omega)
    · exact Apart.sub (o := c.n - 2008 + 488) (hstkL r hr) (by simp only; omega) (by omega)
  · rintro p ⟨r, hr, hin⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> simp only at hin
    · rw [hdi] at hin
      rw [inRange_iff (by omega), hb488] at hin
      exact he.rt.2.2.2.1 p (by rw [he.stack_iff]; omega)
    · rw [hsi] at hin
      exact he.outOwn p (.inr (.inr hin))
    · exact he.outOwn p (.inr (.inl hin))

end ProvePre


/-! ## The call -/

/-- The segment's challenges: `shape.seg_log()`. -/
def segN (c : Call) : Nat :=
  (⟨c.w.shape.nLog, c.w.shape.depth⟩ : ProverAsm.Model.KeccakGkr.Shape).segLog

/-- **After `sample_vec`** (`c64`): the direction flag clear, `depth` and `n_log`; the runtime at
some `σ'` owning only what it owned or what was not data memory at the entry, its live blocks the
entry's and maybe the segment's; the transcript after `segN c` samples; the segment's `Vec` at
code offset `472`. -/
structure P64 (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  df : d.df = false
  g30 : g 30 = BitVec.ofNat 64 c.w.shape.depth
  g31 : g 31 = BitVec.ofNat 64 c.w.shape.nLog
  rt : ∃ σ', RtAt c.rt σ' d.dmem ∧ (∀ p, σ'.own p → c.σ.own p ∨ Unm c.m0 p) ∧
    (σ'.live = c.σ.live ∨ ∃ b : Region, σ'.live = b :: c.σ.live ∧
      ∀ i < b.2, c.σ.own (b.1 + BitVec.ofNat 64 i) ∨ Unm c.m0 (b.1 + BitVec.ofNat 64 i)) ∧
    ProverStateAt σ' d.dmem (reg c.m0 .rdx)
      (ProverAsm.Statement.Commit.X64.sampledN c.sp (segN c)).2
      c.pf c.os c.h
  seg : ProverAsm.Statement.VecEAt (fun _ ↦ True) d.dmem (c.base + BitVec.ofNat 64 488)
    (ProverAsm.Statement.Commit.X64.sampledN c.sp (segN c)).1

omit [Kraken.Labels] in
theorem unm_of_kept {d0 d1 : DataMem} (hk : Kept d0 d1) {a : BitVec 64}
    (h : (d1.get? a).isNone) : (d0.get? a).isNone := by
  cases h0 : d0.get? a with
  | none => rfl
  | some _ =>
    have := hk a (by rw [h0]; rfl)
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this

omit [Kraken.Labels] in
theorem sub_add_8 (x : BitVec 64) : x - BitVec.ofNat 64 2008 + BitVec.ofInt 64 8 =
    x - BitVec.ofNat 64 2000 := by
  rw [show BitVec.ofNat 64 2008 = BitVec.ofNat 64 2000 + BitVec.ofInt 64 8 from rfl,
    ← BitVec.sub_sub, BitVec.sub_add_cancel]

end

public section

variable [Host] {k : Nat} {c : Call}

/-- **The segment's `sample_vec` call**, from a cut `A` over the entry's regions before any call:
its return at `c64`, or a stop. -/
theorem seg_call (he : Entry c)
    (hsv : SampleVecSpec c.rt c.S) {A : Cut2} {PA : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH A PA g st) (hA0 : A.rs[0]? = some (17, 2016))
    (hA3 : A.rs[3]? = some (Reg64.rdx.idx, 288)) (hborn : A.born = []) (hPS : PS c g st.data)
    {S : SState}
    (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call sampleVecSym 64))
    (hW : writesWithin S lim0 = true) (hrsp : S.reg .rsp = some (.ptr 0 8))
    (hrdi : S.reg .rdi = some (.ptr 0 488)) (hrsi : S.reg .rsi = some (.ptr 3 0))
    (hdx : (reg st1.data .rdx).toNat = segN c)
    (hok : callOk2 [] [] segRes A c64 8 S lim0 segClim [] = true)
    (hcv : (A.dirty ++ lim0 ++ segClim).all (covered [] (exOf [] segRes) A c64) = true) :
    Eventually (step1 Host.exe) (fun st2 ↦
      (∃ g', At2 k c.m0 2008 (Out c) NoH c64 (P64 c) g' st2) ∨ AtStop st2) st1 := by
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  have hb0 := region0 hA hA0
  have hb3 : (A.envAt k g st.data).regions[3]? = some (reg c.m0 .rdx, 288) := by
    show (A.regions g)[3]? = _
    rw [Cut.regions_get, hA3]
    simp only [Option.map_some]
    rw [hA.fixed.regs .rdx]
  have hk1 : Kept c.m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hs1 := keep_leaf he hA hA0 hm hW hPS.keep
  have hr1 : rspOf st1.data = rspOf c.m0 - BitVec.ofNat 64 2000 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ hrsp]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = _
    rw [Env.base_eq hb0]
    exact sub_add_8 _
  have hdi1 : reg st1.data .rdi = c.base + BitVec.ofNat 64 488 := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 488 = _
    rw [Env.base_eq hb0]
    rfl
  have hsi1 : reg st1.data .rsi = reg c.m0 .rdx := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hrsi]
    show (A.envAt k g st.data).base 3 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hb3]
    exact BitVec.add_zero _
  have hseg5 : segN c ≤ 5 := by
    obtain ⟨hd0, hd24, hdvd⟩ := depth_facts he
    unfold segN ProverAsm.Model.KeccakGkr.Shape.segLog ProverAsm.Model.KeccakGkr.Shape.segments
    simp only
    generalize c.w.shape.depth = d at hd0 hd24 hdvd
    interval_cases d <;> first | (exfalso; revert hdvd; decide) | decide
  have hpre := he.seg_pre hk1 hs1 hr1 hdi1 hsi1 (by rw [hdx]; omega) (hm.df.trans hPS.df)
  let env := A.envAt k g st.data
  let Rc : BitVec 64 → Prop := fun a ↦
    c.σ.own a ∨ InRange c.lo (c.S - 8) a ∨ (st1.data.dmem.get? a).isNone
  refine (At2.callS (Stp := AtStop) (B := c64) (P' := P64 c) (H' := NoH) hA hm hpc
    (hsv c.σ c.sp c.pf c.os c.h) hpre rfl (σ := []) (res := []) (resM := segRes) (p := 8)
    (lim := lim0) (clim := segClim) (cp := []) (Rc := Rc) hok fun st2 hpost ↦ ?_).mono
    fun st2 h ↦ h.elim (fun h ↦ .inl ⟨_, h⟩) .inr
  obtain ⟨σ', hrp, hdf2, hno, hps2, hvec, cap, ptr, -, -, hlive⟩ := hpost
  rw [hsi1, hdx] at hps2
  rw [hdi1, hdx] at hvec
  have hlo : rspOf st1.data - BitVec.ofNat 64 c.S = c.lo := by
    show _ = rspOf c.m0 - BitVec.ofNat 64 (c.S + 2000)
    rw [hr1, BitVec.sub_sub, ← BitVec.ofNat_add, Nat.add_comm]
  have hb488 : (c.base + BitVec.ofNat 64 488).toNat = c.base.toNat + 488 :=
    toNat_add_ofNat _ _ (by omega)
  have hpsw : NoWrap (reg c.m0 .rdx) psSize := he.apart3.2.1
  unfold NoWrap at hpsw
  have hmap1 : ∀ r b n, env.regions[r]? = some (b, n) → ∀ i < n,
      (st1.data.dmem.get? (b + BitVec.ofNat 64 i)).isSome :=
    fun r b n hr i hi ↦ hm.kept_ro hA.wf _ (hA.wf.mapped r b n hr i hi)
  refine ⟨⟨(hrp.2.2.2.1).mono fun a h ↦ ?_, fun a h ↦ ?_, fun r b n hr i hi h ↦ ?_, hrp.1.2,
      hrp.1.1⟩, fun q hq ↦ (by cases hq), fresh2_none (Nat.le_refl _), fun q hq ↦ (by cases hq),
    fun q hq ↦ ?_, fun a h ↦ (covered_cov (gC_gok [] [] segRes env st2.data) hcv
      (H' := NoH (gC [] [] segRes env st2.data)) (fun a h ↦ h) a h).elim .inl fun h ↦ .inr (.inl h),
    ?_⟩
  · -- the callee's writes
    rcases h with h | h | h | h
    · exact .inr (.inl (.inl h))
    · unfold scratch at h
      rw [hlo, inRange_iff (by omega)] at h
      by_cases hlt : a.toNat < c.lo.toNat + (c.S - 8)
      · exact .inr (.inl (.inr (.inl (by rw [inRange_iff (by omega)]; omega))))
      · exact .inl ⟨cstk, by simp [segClim], c.base, 2016, hb0, by simp only [cstk]; omega,
          by simp only [cstk]; omega⟩
    · rcases h with h | h
      · rw [hdi1, inRange_iff (by omega), hb488] at h
        exact .inl ⟨(0, 488, 512), by simp [segClim], c.base, 2016, hb0, by simp only; omega,
          by simp only; omega⟩
      · rw [hsi1, inRange_iff (by omega)] at h
        exact .inl ⟨(3, 0, 288), by simp [segClim], _, 288, hb3, by simp only; omega,
          by simp only [psSize] at h ⊢; omega⟩
    · exact .inr (.inl (.inr (.inr h)))
  · rcases h with h | h | h
    · exact .inl (.inl h)
    · exact .inl (.inr h)
    · exact .inr (unm_of_kept hk1 h)
  · have hout := hA.outer r b n hr (by rw [hborn]; exact List.not_mem_nil) i hi
    rcases h with h | h | h
    · exact hout (.inl h)
    · exact hout (.inr h)
    · have := hmap1 r b n hr i hi
      rw [Option.isNone_iff_eq_none.mp h] at this
      simp at this
  · simp only [c64, base, List.mem_singleton] at hq
    subst hq
    refine align0 he ?_
    show (c64.regions (gC [] [] segRes env st2.data))[0]? = _
    rw [Cut.regions_get]
    show some (g 17, 2016) = _
    rw [hA.fixed.base_eq]
  · refine ⟨hdf2, hPS.g30, hPS.g31, ⟨σ', ⟨hrp.2.1, hrp.2.2.1, hrp.2.2.2.2.2⟩, fun p ho ↦ ?_, ?_,
      hps2⟩, hvec⟩
    · exact (hno p ho).imp id (unm_of_kept hk1)
    · rcases hlive with ⟨-, h⟩ | ⟨-, h, hb⟩
      · exact .inl h
      · exact .inr ⟨_, h, fun i hi ↦ (hb _ (inRange_of_lt _ hi)).imp id (unm_of_kept hk1)⟩


omit [Host] in
theorem segN_24 (h : c.w.shape.depth = 24) : segN c = 0 := by
  simp [segN, ProverAsm.Model.KeccakGkr.Shape.segLog, ProverAsm.Model.KeccakGkr.Shape.segments, h,
    LeanVM.log2Ceil, LeanVM.bitLength]

/-- The code's `seg_log` after the second division. -/
theorem segS_eval {env : Env} (he : Entry c) (h12 : c.w.shape.depth ≤ 12)
    (hq : env.vars 34 = BitVec.ofNat 64 (24 / c.w.shape.depth)) :
    (segS.eval env).toNat = segN c := by
  obtain ⟨hd0, -, hdvd⟩ := depth_facts he
  unfold segN ProverAsm.Model.KeccakGkr.Shape.segLog ProverAsm.Model.KeccakGkr.Shape.segments
  simp only [segS, Sym.eval, hq]
  generalize c.w.shape.depth = d at hd0 h12 hdvd
  interval_cases d <;> first | (exfalso; revert hdvd; decide) | decide

variable (hp : Placed WitnessProve.code k) (he : Entry c) (hsv : SampleVecSpec c.rt c.S)
include hp he hsv

/-- **From `c33`**: a stop, the second division (`depth` at most `12`), or, with one segment,
`sample_vec`'s return. -/
theorem c33_step {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c33 (P33 c) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      (∃ g', At2 k c.m0 2008 (Out c) NoH c54 (P54 c) g' st') ∨
      ∃ g', At2 k c.m0 2008 (Out c) NoH c64 (P64 c) g' st') st := by
  obtain ⟨hP, -⟩ := hA.p
  obtain ⟨hd0, hd24, hdvd⟩ := depth_facts he
  obtain ⟨r0, hW1, hz⟩ := w33_ok
  obtain ⟨c1, c2, c3, c4, cW⟩ := w33_call
  have hle : (SBool.or (.cmp .ult .W64 (.var 30) (.lit 12))
      (.cmp .eq .W64 (.var 30) (.lit 12))).eval (c33.envAt k g st.data) =
      decide (c.w.shape.depth ≤ 12) :=
    le_cond hP.g30 (by omega) (by decide)
  refine At2.walk hp hA w33 ⟨trivial, trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ ↦ (stop_leaf hp hA rfl hm r0 (by decide) hpc).mono fun _ h ↦ .inl h,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have h1 : (SBool.or (.cmp .ult .W64 (.var 30) (.lit 12))
        (.cmp .eq .W64 (.var 30) (.lit 12))).eval (c33.envAt k g st.data) = true := hc.1
    rw [hle, decide_eq_true_eq] at h1
    refine .done _ (.inr (.inl ⟨_, At2.nextF (B := c54) (P' := P54 c) (H' := NoH) hA hm hpc e54
      (fresh2_none (Nat.le_refl _)) (fun q hq ↦ by cases hq) (fun q hq ↦ ?_)
      (covered_cov (fun _ _ ↦ rfl) e54_cov fun a h ↦ h) ?_⟩))
    · simp only [c54, base, List.mem_singleton] at hq
      subst hq
      refine align0 he ?_
      show (c54.regions (gOf σ54 (c33.envAt k g st.data)))[0]? = _
      rw [Cut.regions_get]
      show some (g 17, 2016) = _
      rw [hA.fixed.base_eq]
    · exact ⟨⟨hm.df.trans hP.df, hP.g30, hP.g31, keep_leaf he hA rfl hm hW1 hP.keep⟩, h1,
        quotS_eval hP.g30 hdvd hd0, isZ24_eval hz⟩
  · have h1 : (SBool.or (.cmp .ult .W64 (.var 30) (.lit 12))
        (.cmp .eq .W64 (.var 30) (.lit 12))).eval (c33.envAt k g st.data) = false := hc.1
    rw [hle, decide_eq_false_iff_not] at h1
    have h24 : c.w.shape.depth = 24 := by
      revert hdvd h1 hd24
      generalize c.w.shape.depth = d
      intro hd24 hdvd h1
      interval_cases d <;> first | rfl | (exfalso; revert hdvd; decide)
    refine (seg_call he hsv hA rfl rfl rfl hP hm hpc cW c1 c2 c3 ?_ e64a e64a_cov).mono
      fun _ h ↦ h.elim (fun h ↦ .inr (.inr h)) .inl
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ c4, segN_24 h24]
    rfl

/-- **From `c55`**: `sample_vec`'s return, or a stop. -/
theorem c55_step {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c55 (P55 c) g st) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', At2 k c.m0 2008 (Out c) NoH c64 (P64 c) g' st') ∨ AtStop st') st := by
  obtain ⟨hP, h12, h34⟩ := hA.p
  obtain ⟨c1, c2, c3, c4, cW⟩ := w55_call
  refine At2.walk hp hA w55 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦
    seg_call he hsv hA rfl rfl rfl hP hm hpc cW c1 c2 c3 ?_ e64b e64b_cov, trivial⟩
  rw [show reg st1.data .rdx = _ from hm.regs .rdx _ c4]
  exact segS_eval he h12 h34


/-- **From the entry to the segment**: a stop, or `sample_vec`'s return at `c64`. -/
theorem to_seg :
    Eventually (step1 Host.exe) (fun st ↦ AtStop st ∨
      ∃ g, At2 k c.m0 2008 (Out c) NoH c64 (P64 c) g st) ⟨c.m0, Host.addrOf k⟩ := by
  refine (entry_step hp he).bind fun st h ↦ ?_
  rcases h with h | ⟨g, hA⟩
  · exact .done _ (.inl h)
  refine (c32_step hp he hA).bind fun st hA ↦ ?_
  refine (c33_step hp he hsv hA).bind fun st h ↦ ?_
  rcases h with h | ⟨g, hA⟩ | ⟨g, hA⟩
  · exact .done _ (.inl h)
  · refine (c54_step hp he hA).bind fun st hA ↦ ?_
    exact (c55_step hp he hsv hA).mono fun _ h ↦ h.elim .inr .inl
  · exact .done _ (.inr ⟨g, hA⟩)

end

end ProverX64V3Clmul.KeccakGkr.Prove
