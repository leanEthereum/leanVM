module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.AddRun
public import ProverX64V3Clmul.KeccakGkr.Prove.TailOpenStep
public import ProverAsm.Transcript.X64Tier.Grown

/-!
# `Witness::prove`'s run across `do_reserve_and_handle` on the proof (x86-64)

`add_scalar`'s growth path calls `do_reserve_and_handle(&proof, len, 24)` (`ReserveSpec`), from
the run before the proof grew (`RunAt`). Its postcondition (`RawVec.GrownPost`) gives the proof a
new block `pv`, the old one given back: the run becomes `RunT` with the proof's block `pv`
(`RunAt.grow`).

- `Src`: a byte the new block may come from: the runtime's or unmapped before the call, or the
  proof's old block's (`Moved`); each is one the run may hand out (`Src.prov`);
- `Frame.giftW`: a gift the runtime does not own after the call is a write;
- `disj_swapProof`: the transcript's blocks with the proof's new block in place of the old one.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier LeanVM.Protocol.Compile
open ProverAsm.Statement.RawVec (ReservePostFor RawVecAt)
open ProverAsm.Statement.Transcript (stateSize)
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt)
open ProverX64V3Clmul.Runtime (not_inRange_of_apart)
open ProverAsm.Transcript.X64Tier (liveSwap_of_grown bytesVecAt_of_grown)

/-! ## Facts -/

public section

/-- **A gift the runtime does not own after the call is a write.** -/
theorem Frame.giftW [Kraken.Labels] {rt : Runtime} {σ σ' : RtState} {W G1 G2 : BitVec 64 → Prop}
    {m m' : MachineData} (hf : ProverX64V3Clmul.KeccakGkr.Frame rt σ σ' W (fun p ↦ G1 p ∨ G2 p) m m')
    (hno : ∀ p, G1 p → ¬σ'.own p) (hmap : ∀ p, G1 p → (m'.dmem.get? p).isSome) :
    ProverX64V3Clmul.KeccakGkr.Frame rt σ σ' (fun p ↦ W p ∨ G1 p) G2 m m' := by
  obtain ⟨hk, hinv, hla, hs, ho, hgs⟩ := hf
  refine ⟨fun p hp hm ↦ ?_, hinv, hla, fun p hp ↦ hs p fun h ↦ hp ?_, fun p hp ↦ ?_, hgs⟩
  · by_cases h1 : G1 p
    · exact hmap p h1
    · exact hk p (fun h ↦ h.elim (fun h ↦ hp (.inl h)) fun h ↦ h.elim h1 fun h ↦ hp (.inr h)) hm
  · rcases h with h | h | (h | h) | h
    · exact .inl h
    · exact .inr (.inl (.inl h))
    · exact .inr (.inl (.inr h))
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
  · rcases ho p hp with h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact absurd hp (hno p h)
    · exact .inr (.inr h)

/-- **The transcript's blocks with the proof's block swapped**: the new block, of pairwise apart
regions not wrapping, apart from the head and the rest. -/
theorem disj_swapProof {a : Region} {old new rest : List Region}
    (h : Disjoint (a :: (old ++ rest)))
    (hnew : new.Pairwise fun x y ↦ Apart x.1 x.2 y.1 y.2) (hnw : ∀ b ∈ new, NoWrap b.1 b.2)
    (ha : ∀ b ∈ new, Apart a.1 a.2 b.1 b.2) (hr : ∀ b ∈ new, ∀ q ∈ rest, Apart b.1 b.2 q.1 q.2) :
    Disjoint (a :: (new ++ rest)) := by
  obtain ⟨hnw0, hp⟩ := h
  refine ⟨fun r hr' ↦ ?_, ?_⟩
  · simp only [List.mem_cons, List.mem_append] at hr'
    rcases hr' with rfl | hr' | hr'
    · exact hnw0 _ List.mem_cons_self
    · exact hnw _ hr'
    · exact hnw0 _ (List.mem_cons_of_mem _ (List.mem_append_right _ hr'))
  · rw [List.pairwise_cons, List.pairwise_append] at hp ⊢
    obtain ⟨hpa, -, hpr, -⟩ := hp
    refine ⟨fun r hr' ↦ ?_, hnew, hpr, hr⟩
    rcases List.mem_append.mp hr' with hr' | hr'
    · exact ha r hr'
    · exact hpa r (List.mem_append_right _ hr')

/-- The `16` bytes of the proof's `RawVecInner` are transcript bytes, apart from its others. -/
theorem proofVec_off {T p : BitVec 64} (hnw : NoWrap T psSize)
    (h : InRange (T + BitVec.ofNat 64 proofOff) 16 p) :
    InRange T psSize p ∧ ∀ i < psSize, (i < proofOff ∨ proofOff + 16 ≤ i) →
      p ≠ T + BitVec.ofNat 64 i := by
  unfold NoWrap at hnw
  simp only [psSize, proofOff] at hnw ⊢
  have hA : (T + BitVec.ofNat 64 240).toNat = T.toNat + 240 := toNat_add_ofNat _ _ (by omega)
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hA]; omega), hA] at h
  refine ⟨by rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]; omega, fun i hi hi' he ↦ ?_⟩
  rw [he, toNat_add_ofNat _ _ (by omega)] at h
  omega

end

/-! ## The run across the growth -/

public section

variable [Kraken.Labels] {c : Call} {lines : Nat → BitVec 64 × Nat} {bl : List Region}
  {sp : Sponge} {σc : RtState} {d d' : MachineData}

/-- A byte the proof's new block may come from: the runtime's or unmapped at `d`, or the proof's
old block's. -/
def Src (c : Call) (σc : RtState) (d : MachineData) (p : BitVec 64) : Prop :=
  σc.own p ∨ (d.dmem.get? p).isNone ∨ ProofB c p

omit [Kraken.Labels] in
/-- A byte the runtime gave, unmapped or an old line's at the entry is one the run may hand out. -/
theorem prov_of_born {p : BitVec 64} (h : c.σ.own p ∨ Unm c.m0 p ∨ oldLine c p) : Prov c p := by
  rcases h with h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))

/-- **A byte the new block may come from** is one the run may hand out. -/
theorem RunAt.src_prov (h : RunAt c lines bl sp σc d) {p : BitVec 64} (hp : Src c σc d p) :
    Prov c p := by
  rcases hp with hp | hp | hp
  · exact prov_of_born (h.born (.inl hp))
  · exact prov_of_born (h.born (.inr hp))
  · exact .inr (.inr (.inr hp))

/-- A byte of a live block of the run, not the proof's old block's, is none a new block comes
from. -/
theorem RunAt.live_not_src (h : RunAt c lines bl sp σc d) {b : Region} (hb : b ∈ σc.live)
    {p : BitVec 64} (hp : InRange b.1 b.2 p) (hpb : ¬ProofB c p) : ¬Src c σc d p := by
  rintro (h' | h' | h')
  · exact live_not_own h.frame.2.2.1 hb hp h'
  · exact not_isNone_of_isSome (live_mapped h.frame.2.2.1 hb hp) h'
  · exact hpb h'

/-- A shared byte of the dispatch is none a new block comes from. -/
theorem RunAt.shared_not_src (h : RunAt c lines bl sp σc d) {p : BitVec 64}
    (hs : c.X.Shared lines d.dmem p) : ¬Src c σc d p := by
  rintro (h' | h' | h')
  · exact (h.disp.own p hs).1 h'
  · exact not_isNone_of_isSome (h.disp.mapped p hs) h'
  · exact h.stackX p (.inr (proofB_ps h')) hs

/-- **The run across `do_reserve_and_handle` on the proof** (`RawVecInner` at the transcript's
`240`, length `c.pf`), called from `d` (RSP `2000` below the entry's): the run once the proof grew
to the block `pv`, of room for `len + additional` bytes. -/
theorem RunAt.grow (he : Entry c) (h : RunAt c lines bl sp σc d)
    (hr : rspOf d = rspOf c.m0 - BitVec.ofNat 64 2000) (hpos : ∀ b ∈ bl, 0 < b.2)
    (hrdi : reg d .rdi = reg c.m0 .rdx + BitVec.ofNat 64 proofOff)
    (hrsi : (reg d .rsi).toNat = c.pf.length)
    (hpost : ReservePostFor 1 1 c.rt c.S σc c.h.proof d d') :
    ∃ σ' pv, RunT c lines bl sp c.pf pv σ' d' ∧
      c.pf.length + (reg d .rdx).toNat ≤ pv.cap.toNat := by
  obtain ⟨σ', pv, hrp, hraw, hcap, -, -, hbl', hby', hlv, hmv, hno, -, -⟩ := hpost
  rw [hrsi] at hcap hby'
  set T := reg c.m0 .rdx with hTe
  obtain ⟨hfs, hpv, hov, hobl, hsl, hslots, hdis⟩ := h.ps
  have hnwT : NoWrap T psSize := he.apart3.2.1
  have hla := h.frame.2.2.1
  -- the call's frame: its gift on the `RawVecInner` a write
  have hf0 := Frame.giftW (G1 := InRange (reg d .rdi) 16) (G2 := ProofB c) (Frame.of_postRel hrp fun _ h ↦ .inr h)
    (fun p hp ho ↦ hno p ⟨_, List.mem_singleton_self _, hp⟩ ho) fun p hp ↦ by
      obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hp
      by_cases h8 : i < 8
      · exact hraw.1.1 i h8
      · have := hraw.2.1 (i - 8) (by omega)
        rwa [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat,
          show 8 + (i - 8) = i by omega] at this
  have hsame := hf0.2.2.2.1
  -- what the call writes: a new block's bytes, its stack, the `RawVecInner`
  have hW : ∀ p, (σc.own p ∨ (scratch d c.S p ∨ InRange (reg d .rdi) 16 p) ∨ ProofB c p ∨
      (d.dmem.get? p).isNone) → Src c σc d p ∨ scratchRet c.m0 c.n p ∨
      InRange (T + BitVec.ofNat 64 proofOff) 16 p := fun p hp ↦ by
    rcases hp with hp | (hp | hp) | hp | hp
    · exact .inl (.inl hp)
    · exact .inr (.inl (he.scratch_call hr hp))
    · exact .inr (.inr (by rw [← hrdi]; exact hp))
    · exact .inl (.inr (.inr hp))
    · exact .inl (.inr (.inl hp))
  -- the shared bytes, unchanged
  have hnS : ∀ q, c.X.Shared lines d.dmem q →
      d'.dmem.get? q = d.dmem.get? q := fun q hq ↦ hsame q fun hw ↦ by
    rcases hW q hw with h' | h' | h'
    · exact h.shared_not_src hq h'
    · exact h.stackX q (.inl h') hq
    · exact h.stackX q (.inr (.inl (proofVec_off hnwT h').1)) hq
  have hsh : ∀ q, c.X.Shared lines d'.dmem q ↔ c.X.Shared lines d.dmem q :=
    Disp.shared_congr fun hT' q hq ↦ hnS q (Disp.shared_of_array hT' hq)
  -- the new block's bytes
  have hsrc : ∀ p, InRegions (pv.block 1) p → Src c σc d p := fun p ⟨b, hb, hin⟩ ↦ by
    rcases hmv with heq | hh
    · exact .inr (.inr ⟨b, by rw [← heq]; exact hb, hin⟩)
    · obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hin
      rcases ((hh b hb).2.2 i hi).1 with h' | h' | h'
      · exact .inl h'
      · exact .inr (.inl h')
      · exact .inr (.inr h')
  -- the live blocks after the call
  have hswap := liveSwap_of_grown (h := c.h.proof) hla.2.1 hlv
  have hlive : ∀ b ∈ σc.live, 0 < b.2 → ¬ProofB c b.1 → b ∈ σ'.live := fun b hb hb0 hpb ↦
    (hswap b).mpr (.inl ⟨hb, fun hm ↦ hpb ⟨b, hm, inRange_first hb0⟩⟩)
  -- the transcript's bytes but the `RawVecInner`'s, unchanged
  have agA : ∀ i < psSize, (i < proofOff ∨ proofOff + 16 ≤ i) →
      d'.dmem.get? (T + BitVec.ofNat 64 i) = d.dmem.get? (T + BitVec.ofNat 64 i) :=
    fun i hi hi' ↦ hsame _ fun hw ↦ by
      have hin := inRange_of_lt T hi
      rcases hW _ hw with h' | h' | h'
      · exact he.ps_not_prov hin (h.src_prov h')
      · exact (he.psBytes_off (.inl hin)).1 h'
      · exact (proofVec_off hnwT h').2 i hi hi' rfl
  -- the openings' and the slots' blocks
  have hrest : ∀ q ∈ c.h.openings.block vecSize ++ c.h.slots.flatMap (·.block 1),
      q ∈ c.h.blocks := fun q hq ↦ by
    simp only [PsHeap.blocks, List.mem_append] at hq ⊢
    rcases hq with hq | hq
    · exact .inl (.inr hq)
    · exact .inr hq
  have hrestPos : ∀ q ∈ c.h.openings.block vecSize ++ c.h.slots.flatMap (·.block 1), 0 < q.2 :=
    fun q hq ↦ psBlocks_pos (hrest q hq)
  have hdis' : Disjoint ((T, psSize) :: (c.h.proof.block 1 ++
      (c.h.openings.block vecSize ++ c.h.slots.flatMap (·.block 1)))) := by
    have e : c.h.blocks = c.h.proof.block 1 ++
        (c.h.openings.block vecSize ++ c.h.slots.flatMap (·.block 1)) := by
      simp only [PsHeap.blocks, List.append_assoc]
    rw [← e]; exact hdis
  have hrestPB : ∀ q ∈ c.h.openings.block vecSize ++ c.h.slots.flatMap (·.block 1), ∀ p,
      InRange q.1 q.2 p → ¬ProofB c p := fun q hq p hp ⟨b, hb, hin⟩ ↦ by
    have hpw := (List.pairwise_append.mp (List.pairwise_cons.mp hdis'.2).2).2.2 b hb q hq
    exact not_inRange_of_apart hpw (hdis'.1 b (.tail _ (List.mem_append_left _ hb)))
      (hdis'.1 q (.tail _ (List.mem_append_right _ hq))) hp hin
  have hrestLive : ∀ q ∈ c.h.openings.block vecSize ++ c.h.slots.flatMap (·.block 1),
      q ∈ σ'.live := fun q hq ↦
    hlive q (h.psLive he q (hrest q hq)) (hrestPos q hq)
      (hrestPB q hq _ (inRange_first (hrestPos q hq)))
  have agB : ∀ q ∈ c.h.openings.block vecSize ++ c.h.slots.flatMap (·.block 1), ∀ i < q.2,
      d'.dmem.get? (q.1 + BitVec.ofNat 64 i) = d.dmem.get? (q.1 + BitVec.ofNat 64 i) :=
    fun q hq i hi ↦ hsame _ fun hw ↦ by
      have hin := inRange_of_lt q.1 hi
      have hps : PsBytes c (q.1 + BitVec.ofNat 64 i) := .inr ⟨q, hrest q hq, hin⟩
      rcases hW _ hw with h' | h' | h'
      · exact h.live_not_src (h.psLive he q (hrest q hq)) hin (hrestPB q hq _ hin) h'
      · exact (he.psBytes_off hps).1 h'
      · obtain ⟨hT1, -⟩ := proofVec_off hnwT h'
        exact not_inRange_of_apart ((List.pairwise_cons.mp hdis'.2).1 q
          (List.mem_append_right _ hq)) hnwT (hdis'.1 q (.tail _ (List.mem_append_right _ hq)))
          hin hT1
  -- the new block, apart from the transcript and its other blocks
  have hpvPos : ∀ b ∈ pv.block 1, 0 < b.2 := fun b hb ↦ vecBlock_pos (by decide) hb
  have hpvNw : ∀ b ∈ pv.block 1, NoWrap b.1 b.2 := fun b hb ↦ (hbl' b hb).2.2
  have hapT : ∀ b ∈ pv.block 1, Apart T psSize b.1 b.2 := fun b hb ↦
    apart_symm (apart_of_class (P := Src c σc d) (r := b) (s := (T, psSize)) (hpvPos b hb)
      (show 0 < psSize by decide) (fun p hp ↦ hsrc p ⟨b, hb, hp⟩)
      fun p hp hs ↦ he.ps_not_prov hp (h.src_prov hs))
  have hapR : ∀ b ∈ pv.block 1, ∀ q ∈ c.h.openings.block vecSize ++ c.h.slots.flatMap (·.block 1),
      Apart b.1 b.2 q.1 q.2 := fun b hb q hq ↦
    apart_of_class (P := Src c σc d) (hpvPos b hb) (hrestPos q hq)
      (fun p hp ↦ hsrc p ⟨b, hb, hp⟩)
      fun p hp ↦ h.live_not_src (h.psLive he q (hrest q hq)) hp (hrestPB q hq p hp)
  have hTblocks : (hT c pv).blocks = pv.block 1 ++
      (c.h.openings.block vecSize ++ c.h.slots.flatMap (·.block 1)) := by
    simp only [hT, PsHeap.blocks, List.append_assoc]
  -- the transcript with the new block
  have hps' : ProverStateAt σ' d'.dmem T sp c.pf c.os (hT c pv) := by
    obtain ⟨bytes, hsb, hb⟩ := hfs
    have hlen := NativeProver.Transcript.length_stateBytes hsb
    have hpv' : BytesVecAt σ' d'.dmem (T + BitVec.ofNat 64 proofOff) pv c.pf := by
      refine bytesVecAt_of_grown (by rw [← hrdi]; exact hraw) hbl' hby' hpv.2.2
        (WordAt.of_agree hpv.1.2.2.1 fun i hi ↦ ?_) (by omega)
      rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_add_ofNat, add_add_ofNat]
      exact agA _ (by simp only [proofOff, psSize]; omega) (.inr (by simp only [proofOff]; omega))
    refine ⟨⟨bytes, hsb, bytesAt_agree hb fun i hi ↦ agA i (by
        rw [hlen] at hi; exact Nat.lt_of_lt_of_le hi (by decide))
        (.inl (by rw [hlen] at hi; simp only [stateSize, proofOff] at hi ⊢; omega))⟩,
      hpv',
      vecHdrAt_agree hov fun i hi ↦ by
        rw [add_add_ofNat]
        exact agA _ (by simp only [openingsOff, psSize]; omega)
          (.inr (by simp only [openingsOff, proofOff]; omega)),
      blocksLive_keep hobl (fun b hb ↦ agB b (List.mem_append_left _ hb)) fun b hb ↦
        hrestLive b (List.mem_append_left _ hb),
      hsl, fun i hi hs' ↦ ?_, ?_⟩
    · have hle := hov.2.2.2
      have hcap0 : c.h.openings.cap ≠ 0 := fun h0 ↦ by
        rw [h0, show (0 : BitVec 64).toNat = 0 from rfl] at hle; omega
      have hb1 : c.h.openings.block vecSize =
          [(c.h.openings.ptr, vecSize * c.h.openings.cap.toNat)] := by
        unfold VecHdr.block; split
        · exact absurd ‹_› hcap0
        · rfl
      have hob : (c.h.openings.ptr, vecSize * c.h.openings.cap.toNat) ∈
          c.h.openings.block vecSize ++ c.h.slots.flatMap (·.block 1) := by
        simp [hb1]
      have hsb' : ∀ b ∈ c.h.slots[i].block 1,
          b ∈ c.h.openings.block vecSize ++ c.h.slots.flatMap (·.block 1) := fun b hb ↦ by
        simp only [List.mem_append, List.mem_flatMap]
        exact .inr ⟨_, List.getElem_mem hs', hb⟩
      refine bytesVecAt_keep (hslots i hi hs') (fun j hj ↦ ?_) (fun b hb ↦ agB b (hsb' b hb))
        fun b hb ↦ hrestLive b (hsb' b hb)
      rw [add_add_ofNat]
      exact agB _ hob _ (by simp only [vecSize] at *; omega)
    · rw [hTblocks]
      exact disj_swapProof hdis' (by unfold VecHdr.block; split <;> simp) hpvNw hapT hapR
  have hpb_b : ∀ b ∈ bl, ∀ p, InRange b.1 b.2 p → ¬ProofB c p := fun b hb p hp hpb ↦
    (h.blOff b hb p hp).2 (proofB_ps hpb)
  refine ⟨σ', pv, ⟨(h.frame.trans hf0).mono (fun p hp ↦ ?_) fun _ hp ↦ hp,
    fun b hb hpos' hpf hnl ↦ hlive b (h.keep b hb hpos' hnl) hpos' fun ⟨q, hq, hin⟩ ↦ ?_,
    fun b hb ↦ ⟨hlive b (h.blocks b hb).1 (hpos b hb) (hpb_b b hb _ (inRange_first (hpos b hb))),
      fun p hp ↦ prov_of_born ((h.blocks b hb).2 p hp)⟩,
    fun b hb p hp ↦ ⟨by rw [hsh]; exact (h.blOff b hb p hp).1,
      fun hin ↦ (h.blOff b hb p hp).2 (.inl hin), fun ⟨q, hq, hin⟩ ↦ ?_⟩,
    h.disp.of_run hf0 hnS (fun q hq hs ↦ h.shared_not_src hs (.inr (.inr hq))) (fun i hi hpos' ↦ hlive _ ((h.disp.tls i hi).2.1 hpos') (Nat.mul_pos (by decide) hpos')
        fun hpb ↦ h.stackX _ (.inr (proofB_ps hpb))
          (.inl (.inr (.inr ⟨i, hi, inRange_first (Nat.mul_pos (by decide) hpos')⟩))))
      fun b hb ↦ ((hswap b).mp hb).imp And.left fun hb q hq hs ↦ h.shared_not_src hs (hsrc q ⟨b, hb, hq⟩),
    fun i hi p hp ↦ prov_of_born (h.linesFrom i hi p hp),
    fun q hq ↦ ?_, hps', fun p hp ↦ h.src_prov (hsrc p hp),
    fun hT' ↦ started_trans (h.started hT') (.of_eq fun q hq ↦ hnS q (Disp.shared_of_array hT' hq))⟩, hcap⟩
  · -- the frame's writes
    rcases hp with hp | hp | hp
    · exact .inl hp
    · exact .inl (.inl (he.scratch_call hr hp))
    · rw [hrdi] at hp
      exact .inl (.inr (.inl (proofVec_off hnwT hp).1))
  · -- a live block of the entry other than the proof's is none of its bytes
    have hql : q ∈ c.σ.live := he.psBlocks_live q (by
      simp only [PsHeap.blocks, List.mem_append]; exact .inl (.inl hq))
    exact live_disj he.rt.2.2.1 hb hql (fun he' ↦ hpf (he' ▸ hq)) (inRange_first hpos') hin
  · rw [hTblocks] at hq
    rcases List.mem_append.mp hq with hq | hq
    · exact h.live_not_src (h.blocks b hb).1 hp (hpb_b b hb p hp) (hsrc p ⟨q, hq, hin⟩)
    · exact (h.blOff b hb p hp).2 (.inr ⟨q, hrest q hq, hin⟩)
  · rw [hsh]
    rcases hq with hq | hq | ⟨b, hb, hin⟩
    · exact h.stackX q (.inl hq)
    · exact h.stackX q (.inr (.inl hq))
    · rw [hTblocks] at hb
      rcases List.mem_append.mp hb with hb | hb
      · exact fun hs ↦ h.shared_not_src hs (hsrc q ⟨b, hb, hin⟩)
      · exact h.stackX q (.inr (.inr ⟨b, hrest b hb, hin⟩))

end

end ProverX64V3Clmul.KeccakGkr.Prove
