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
  precondition holds with the callees' `S` bytes of stack.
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
  refine ⟨ProverX64V3Clmul.Runtime.RtPre.of_push (j := 2000) he.rt hr hk hs, hdf, ?_, ?_, hdx, ?_, ?_⟩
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

end

end ProverX64V3Clmul.KeccakGkr.Prove
