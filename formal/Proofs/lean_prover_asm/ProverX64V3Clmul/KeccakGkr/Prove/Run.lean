module

public import ProverX64V3Clmul.KeccakGkr.Prove.Facts
public import ProverX64V3Clmul.KeccakGkr.PolyEval.Rt
public import ProverX64V3Clmul.KeccakGkr.SlotWeights.Run
public import ProverX64V3Clmul.Mle.FillTab.Disp
public import NativeProver.Transcript.Bytes
public import ProverAsm.Runtime.Word

/-!
# `Witness::prove`'s effect on the runtime, from its entry (x86-64)

From the entry to each later state `d`, `prove` keeps `RunAt c G lines bl sp' σc d`: a `Frame`
from the entry to the runtime's state `σc` that writes the call's stack and the transcript's 288
bytes (`Wr`) and gives the runtime `G`; the entry's live blocks still live; the blocks `bl` (the
run's: the segment's, the point's, ...) live, their bytes the runtime's, unmapped or `G`'s at the
entry; the dispatch's shared memory, with the workers' scratches `lines`, off the stack and the
transcript; the transcript, its sponge `sp'`.

- `psAt_keep`: a transcript in memory survives writes off it and off its blocks, to a runtime state
  that keeps its blocks live;
- `RunAt.entry`: at the entry;
- `RunAt.rtPre`: the runtime's precondition at a call from the frame;
- `RunAt.write`: the function's own writes, on the stack or in its blocks, or a callee's that
  writes only there (`memcpy`);
- `RunAt.call`: a call into the runtime, as a `Frame` from the call.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier LeanVM.Protocol.Compile
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt)
open ProverX64V3Clmul.KeccakGkr.SlotWeights (Frame.drop_born Frame.drop_gift)

/-! ## Memory that survives writes -/

public section

theorem bytesAt_agree {d d' : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs)
    (hag : ∀ i < bs.length, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    BytesAt d' a bs := fun i hi ↦ (hag i hi).trans (h i hi)

theorem blocksLive_keep {σ σ' : RtState} {d d' : DataMem} {bs : List Region}
    (h : BlocksLive σ d bs) (hk : Kept d d') (hl : ∀ b ∈ bs, b ∈ σ'.live) : BlocksLive σ' d' bs :=
  fun b hb ↦ ⟨hl b hb, fun i hi ↦ hk _ ((h b hb).2.1 i hi), (h b hb).2.2⟩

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

theorem bytesVecAt_keep {σ σ' : RtState} {d d' : DataMem} {a : BitVec 64} {hh : VecHdr}
    {bs : List UInt8} (h : BytesVecAt σ d a hh bs) (hk : Kept d d')
    (hag : ∀ i < 24, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i))
    (hblk : ∀ b ∈ hh.block 1, ∀ i < b.2,
      d'.get? (b.1 + BitVec.ofNat 64 i) = d.get? (b.1 + BitVec.ofNat 64 i))
    (hl : ∀ b ∈ hh.block 1, b ∈ σ'.live) :
    BytesVecAt σ' d' a hh bs := by
  refine ⟨vecHdrAt_agree h.1 hag, blocksLive_keep h.2.1 hk hl, bytesAt_agree h.2.2 fun i hi ↦ ?_⟩
  have hle := h.1.2.2.2
  have hcap : hh.cap ≠ 0 := fun h0 ↦ by
    rw [h0, show (0 : BitVec 64).toNat = 0 from rfl] at hle; omega
  have hb1 : hh.block 1 = [(hh.ptr, 1 * hh.cap.toNat)] := by
    unfold VecHdr.block; split
    · exact absurd ‹_› hcap
    · rfl
  exact hblk (hh.ptr, 1 * hh.cap.toNat) (by rw [hb1]; exact List.mem_singleton_self _) i
    (by simp only; omega)

/-- **A transcript survives writes** that keep data memory mapped and miss it and its blocks, to a
runtime state that keeps its blocks live. -/
theorem psAt_keep {σ σ' : RtState} {d d' : DataMem} {a : BitVec 64} {sp : Sponge}
    {pf : List UInt8} {os : List (List UInt8)} {h : PsHeap} (hp : ProverStateAt σ d a sp pf os h)
    (hk : Kept d d') {W : BitVec 64 → Prop} (hs : SameOutside d d' W)
    (hW : ∀ p, W p → ¬InRange a psSize p ∧ ¬InRegions h.blocks p)
    (hl : ∀ b ∈ h.blocks, b ∈ σ'.live) :
    ProverStateAt σ' d' a sp pf os h := by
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
      (fun b hb ↦ agB b (by simp only [PsHeap.blocks, List.mem_append]; exact .inl (.inl hb)))
      fun b hb ↦ hl b (by simp only [PsHeap.blocks, List.mem_append]; exact .inl (.inl hb)),
    vecHdrAt_agree hov fun i hi ↦ by
      rw [add_add_ofNat]; exact agA _ (by simp only [openingsOff, psSize]; omega),
    blocksLive_keep hobl hk fun b hb ↦ hl b (by
      simp only [PsHeap.blocks, List.mem_append]; exact .inl (.inr hb)),
    hsl, fun i hi hs' ↦ ?_, hdis⟩
  have hle := hov.2.2.2
  have hcap : h.openings.cap ≠ 0 := fun h0 ↦ by
    rw [h0, show (0 : BitVec 64).toNat = 0 from rfl] at hle; omega
  have hb1 : h.openings.block vecSize = [(h.openings.ptr, vecSize * h.openings.cap.toNat)] := by
    unfold VecHdr.block; split
    · exact absurd ‹_› hcap
    · rfl
  have hob : (h.openings.ptr, vecSize * h.openings.cap.toNat) ∈ h.blocks := by
    simp [PsHeap.blocks, hb1]
  have hsb : ∀ b ∈ h.slots[i].block 1, b ∈ h.blocks := fun b hb ↦ by
    simp only [PsHeap.blocks, List.mem_append, List.mem_flatMap]
    exact .inr ⟨_, List.getElem_mem hs', hb⟩
  refine bytesVecAt_keep (hslots i hi hs') hk (fun j hj ↦ ?_) (fun b hb ↦ agB b (hsb b hb))
    fun b hb ↦ hl b (hsb b hb)
  rw [add_add_ofNat]
  exact agB _ hob _ (by simp only [vecSize] at *; omega)

end

/-! ## The run -/

@[expose] public section

variable [Kraken.Labels]

/-- What `prove`'s run writes itself or lets a callee write, besides the heap: the call's stack and
its return address, and the transcript's `288` bytes. -/
def Wr (c : Call) (p : BitVec 64) : Prop :=
  scratchRet c.m0 c.n p ∨ InRange (reg c.m0 .rdx) psSize p

/-- The bytes no write of the run's own may touch: the transcript and its blocks. -/
def PsBytes (c : Call) (p : BitVec 64) : Prop :=
  InRange (reg c.m0 .rdx) psSize p ∨ InRegions c.h.blocks p

/-- **The run so far**, from the entry to `d`, the runtime at `σc`: a `Frame` that writes `Wr c` and
gives `G`; the entry's live blocks live; the run's blocks `bl` live, their bytes the runtime's,
unmapped or `G`'s at the entry; the dispatch's shared memory with the scratches `lines`, none of it
on the stack or in the transcript; the transcript, its sponge `sp'`. -/
structure RunAt (c : Call) (G : BitVec 64 → Prop) (lines : Nat → BitVec 64 × Nat)
    (bl : List Region) (sp' : Sponge) (σc : RtState) (d : MachineData) : Prop where
  frame : Frame c.rt c.σ σc (Wr c) G c.m0 d
  keep : ∀ b ∈ c.σ.live, b ∈ σc.live
  blocks : ∀ b ∈ bl, b ∈ σc.live ∧ ∀ p, InRange b.1 b.2 p → c.σ.own p ∨ Unm c.m0 p ∨ G p
  blOff : ∀ b ∈ bl, ∀ p, InRange b.1 b.2 p → ¬c.X.Shared lines d.dmem p ∧ ¬PsBytes c p
  disp : DispAt c.X σc lines d.dmem
  stackX : ∀ q, scratchRet c.m0 c.n q ∨ PsBytes c q → ¬ c.X.Shared lines d.dmem q
  ps : ProverStateAt σc d.dmem (reg c.m0 .rdx) sp' c.pf c.os c.h

/-- `RunAt` at some runtime state. -/
def Run (c : Call) (G : BitVec 64 → Prop) (lines : Nat → BitVec 64 × Nat) (bl : List Region)
    (sp' : Sponge) (d : MachineData) : Prop :=
  ∃ σc, RunAt c G lines bl sp' σc d

end

public section

variable [Kraken.Labels] {c : Call} {G : BitVec 64 → Prop} {lines : Nat → BitVec 64 × Nat}
  {bl : List Region} {sp' : Sponge} {σc : RtState} {d d' : MachineData}

namespace ProvePre

variable (he : Entry c)
include he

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

/-- **A callee's stack** from the frame (RSP `2000` below the entry's): on the call's stack. -/
theorem scratch_call {d : MachineData} (hr : rspOf d = rspOf c.m0 - BitVec.ofNat 64 2000)
    {p : BitVec 64} (hp : scratch d c.S p) : scratchRet c.m0 c.n p := by
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  have hd : (rspOf d).toNat = (rspOf c.m0).toNat - 2000 := by
    rw [hr, NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat]; omega),
      BitVec.toNat_ofNat]
  rw [ProverX64V3Clmul.KeccakGkr.scratch_iff (by omega)] at hp
  rw [he.stack_iff]
  omega

/-- The transcript's blocks were live at the entry. -/
theorem psBlocks_live : ∀ b ∈ c.h.blocks, b ∈ c.σ.live := by
  intro b hb
  obtain ⟨-, hpv, -, hobl, -, hslots, -⟩ := he.ps
  simp only [PsHeap.blocks, List.mem_append, List.mem_flatMap] at hb
  rcases hb with (hb | hb) | ⟨s, hs, hb⟩
  · exact (hpv.2.1 b hb).1
  · exact (hobl b hb).1
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
    obtain ⟨-, -, -, -, hsl, -, -⟩ := he.ps
    have := hslots i (by rw [← hsl]; exact hi) hi
    exact (this.2.1 b hb).1

/-- The transcript and its blocks are none of the stack's bytes, none of the runtime's, and data
memory at the entry. -/
theorem psBytes_off {p : BitVec 64} (hp : PsBytes c p) :
    ¬scratchRet c.m0 c.n p ∧ ¬c.σ.own p ∧ ¬Unm c.m0 p := by
  obtain ⟨hnwL, hstkL, -, -⟩ := he.apartRest
  have hla := he.rt.2.2.1
  rcases hp with hp | ⟨b, hb, hp⟩
  · obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hp
    refine ⟨he.notStack_of_apart he.apart3.2.1 he.apart3.2.2.2.1 hi,
      he.outOwn _ (.inr (.inr (inRange_of_lt _ hi))), fun hu ↦ ?_⟩
    have := he.psMap i hi
    unfold Unm at hu
    rw [Option.isNone_iff_eq_none.mp hu] at this
    cases this
  · obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hp
    have hbl := he.psBlocks_live b hb
    refine ⟨he.notStack_of_apart (hnwL b (.tail _ (.tail _ hb))) (hstkL b (.tail _ (.tail _ hb))) hi,
      hla.1 b hbl i hi, fun hu ↦ ?_⟩
    have := (hla.2.2 b hbl).1 i hi
    unfold Unm at hu
    rw [Option.isNone_iff_eq_none.mp hu] at this
    cases this

end ProvePre

omit [Kraken.Labels] in
theorem not_unm_of_isSome {m : MachineData} {p : BitVec 64} (h : (m.dmem.get? p).isSome = true) :
    ¬Unm m p := fun hu ↦ by
  unfold Unm at hu
  cases hp : m.dmem.get? p <;> simp_all

/-- **At the entry**: the run's own state, nothing given, no block. -/
theorem RunAt.entry (he : Entry c) : RunAt c (fun _ ↦ False) c.lines [] c.sp c.σ c.m0 :=
  ⟨Frame.refl he.rt, fun _ h ↦ h, fun _ h ↦ absurd h (List.not_mem_nil),
    fun _ h ↦ absurd h (List.not_mem_nil), he.disp,
    fun q hq ↦ hq.elim (he.stackX q) fun h ↦ he.objX q (.inr (.inr h)), he.ps⟩

/-- **The runtime's precondition at a call from the frame** (RSP `2000` below the entry's: the
call pushed its return address), with the callees' `S` bytes, where the gifts miss the stack. -/
theorem RunAt.rtPre (he : Entry c) (h : RunAt c G lines bl sp' σc d)
    (hG : ∀ p, G p → ¬scratchRet c.m0 c.n p) (hr : rspOf d = rspOf c.m0 - BitVec.ofNat 64 2000) :
    RtPre c.rt c.S σc d :=
  RtPre.at_frame (j := 2000) he.rt h.frame hG hr

/-- A byte the runtime owns now, or that is unmapped now, was the runtime's, unmapped or given at
the entry. -/
theorem RunAt.born (h : RunAt c G lines bl sp' σc d) {p : BitVec 64}
    (hp : σc.own p ∨ (d.dmem.get? p).isNone) : c.σ.own p ∨ Unm c.m0 p ∨ G p := by
  rcases hp with hp | hp
  · rcases h.frame.2.2.2.2.1 p hp with h' | h' | h'
    · exact .inl h'
    · exact .inr (.inl h')
    · exact .inr (.inr h')
  · exact .inr (.inl (isNone_of_kept h.frame.1 hp))

/-- A byte the runtime owns now, or that is unmapped now, is none of the dispatch's shared bytes
and not in the transcript, where the gifts miss the transcript. -/
theorem RunAt.off_of_born (he : Entry c) (h : RunAt c G lines bl sp' σc d)
    (hG : ∀ p, G p → ¬PsBytes c p) {p : BitVec 64}
    (hp : σc.own p ∨ (d.dmem.get? p).isNone) : ¬c.X.Shared lines d.dmem p ∧ ¬PsBytes c p := by
  refine ⟨fun hs ↦ ?_, fun hps ↦ ?_⟩
  · rcases hp with hp | hp
    · exact (h.disp.own p hs).1 hp
    · have := h.disp.mapped p hs
      rw [Option.isNone_iff_eq_none.mp hp] at this
      cases this
  · obtain ⟨-, ho, hu⟩ := he.psBytes_off hps
    rcases h.born hp with h' | h' | h'
    · exact ho h'
    · exact hu h'
    · exact hG p h' hps

/-- **Writes on the stack or in the run's blocks** (the function's own, or a callee's that writes
only there): the run's state is kept, where the gifts miss the stack and the blocks are none of the
dispatch's shared bytes and miss the transcript. -/
theorem RunAt.write (he : Entry c) (h : RunAt c G lines bl sp' σc d)
    (hG : ∀ p, G p → ¬scratchRet c.m0 c.n p) (hk : Kept d.dmem d'.dmem) {Wk : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem Wk)
    (hW : ∀ p, Wk p → scratchRet c.m0 c.n p ∨ ∃ b ∈ bl, InRange b.1 b.2 p) :
    RunAt c G lines bl sp' σc d' := by
  have hrt : RtAt c.rt σc d.dmem := ⟨h.frame.2.1, h.frame.2.2.1, h.frame.2.2.2.2.2⟩
  have f2 : Frame c.rt σc σc Wk (fun _ ↦ False) d d' := by
    refine Frame.of_same hrt hk hs (fun p hp ↦ ?_) fun l hl i hi hp ↦ ?_
    · rcases hW p hp with hst | ⟨b, hbm, hin⟩
      · exact Frame.not_own he.rt h.frame hG hst
      · exact (Frame.live_off h.frame (h.blocks b hbm).1 hin).1
    · rcases hW _ hp with hst | ⟨b, hbm, hin⟩
      · exact he.rt.2.2.2.2.2 l hl i hi hst
      · exact (Frame.live_off h.frame (h.blocks b hbm).1 hin).2 l hl i hi rfl
  -- A shared byte, or a byte of the transcript, is not written.
  have hnW : ∀ q, (c.X.Shared lines d.dmem q ∨ PsBytes c q) → ¬Wk q := fun q hq hw ↦ by
    rcases hW q hw with hst | ⟨b, hbm, hin⟩
    · rcases hq with hq | hq
      · exact h.stackX q (.inl hst) hq
      · exact (he.psBytes_off hq).1 hst
    · exact hq.elim (h.blOff b hbm q hin).1 (h.blOff b hbm q hin).2
  have hsh : ∀ q, c.X.Shared lines d'.dmem q ↔ c.X.Shared lines d.dmem q :=
    ProverX64V3Clmul.Mle.FillTab.Disp.shared_congr fun hT q hq ↦
      hs q (hnW q (.inl (ProverX64V3Clmul.Mle.FillTab.Disp.shared_of_array hT hq)))
  refine ⟨Frame.drop_born ((h.frame.trans f2).mono (fun _ h ↦ h) fun _ h ↦ h.elim id False.elim)
      fun p hp ↦ ?_, h.keep, h.blocks,
    fun b hb p hp ↦ by rw [hsh]; exact h.blOff b hb p hp,
    ProverX64V3Clmul.Mle.FillTab.DispAt.of_agree h.disp hk (fun q hq ↦ hs q (hnW q (.inl hq)))
      (fun q hq ↦ (h.disp.own q hq).1) fun i hi ↦ (h.disp.tls i hi).2.1,
    fun q hq ↦ by rw [hsh]; exact h.stackX q hq,
    psAt_keep h.ps hk hs (fun p hp ↦ ⟨fun h1 ↦ hnW p (.inr (.inl h1)) hp,
      fun h1 ↦ hnW p (.inr (.inr h1)) hp⟩) fun b hb ↦ h.keep b (he.psBlocks_live b hb)⟩
  rcases hW p hp with hst | ⟨b, hbm, hin⟩
  · exact .inl (.inl hst)
  · exact .inr ((h.blocks b hbm).2 p hin)

/-- The entry's live blocks stay live across a call that keeps every live block but blocks of the
run's given back. -/
theorem RunAt.keep_call (he : Entry c) (h : RunAt c G lines bl sp' σc d) {σ2 : RtState}
    {G' : BitVec 64 → Prop}
    (hlive : ∀ b ∈ σc.live, b ∈ σ2.live ∨ (b.2 ≠ 0 ∧ ∀ p, InRange b.1 b.2 p → G' p ∧
      (c.σ.own p ∨ Unm c.m0 p))) :
    ∀ b ∈ c.σ.live, b ∈ σ2.live := fun b hb ↦ by
  rcases hlive b (h.keep b hb) with h' | ⟨hne, hg⟩
  · exact h'
  · have hla := he.rt.2.2.1
    have h0 : InRange b.1 b.2 b.1 := by
      unfold InRange
      rw [BitVec.sub_self]; exact Nat.pos_of_ne_zero hne
    have hm := (hla.2.2 b hb).1 0 (Nat.pos_of_ne_zero hne)
    have ho := hla.1 b hb 0 (Nat.pos_of_ne_zero hne)
    rw [BitVec.add_zero] at hm ho
    rcases (hg b.1 h0).2 with h' | h'
    · exact absurd h' ho
    · exact absurd h' (not_unm_of_isSome hm)

/-- **A call into the runtime** from a state `d` at RSP `2000` below the entry's: its effect a
`Frame` from the call that writes `W'` (bytes the run writes, `Wr`) and gives `G'` (bytes the
runtime's, unmapped or given at the entry, none shared); each live block still live but blocks of
the run's given back; the new blocks `bl'` live, their bytes the runtime's, unmapped or given at
the entry; the transcript after the call, its sponge `sp''`. -/
theorem RunAt.call (he : Entry c) (h : RunAt c G lines bl sp' σc d) {σ2 : RtState}
    {W' G' : BitVec 64 → Prop} (hf : Frame c.rt σc σ2 W' G' d d') (hW' : ∀ p, W' p → Wr c p)
    (hG' : ∀ p, G' p → (c.σ.own p ∨ Unm c.m0 p ∨ G p) ∧ ¬c.X.Shared lines d.dmem p)
    (hlive : ∀ b ∈ σc.live, b ∈ σ2.live ∨ (b.2 ≠ 0 ∧ ∀ p, InRange b.1 b.2 p → G' p ∧
      (c.σ.own p ∨ Unm c.m0 p)))
    {bl' : List Region}
    (hbl' : ∀ b ∈ bl', b ∈ σ2.live ∧ ∀ p, InRange b.1 b.2 p → (c.σ.own p ∨ Unm c.m0 p ∨ G p) ∧
      ¬c.X.Shared lines d.dmem p ∧ ¬PsBytes c p)
    {sp'' : Sponge} (hps : ProverStateAt σ2 d'.dmem (reg c.m0 .rdx) sp'' c.pf c.os c.h) :
    RunAt c G lines bl' sp'' σ2 d' := by
  -- What the call changes is none of the shared bytes.
  have hnS : ∀ q, (σc.own q ∨ W' q ∨ G' q ∨ (d.dmem.get? q).isNone) →
      ¬c.X.Shared lines d.dmem q := fun q hq hs ↦ by
    rcases hq with hq | hq | hq | hq
    · exact (h.disp.own q hs).1 hq
    · rcases hW' q hq with hw | hw
      · exact h.stackX q (.inl hw) hs
      · exact h.stackX q (.inr (.inl hw)) hs
    · exact (hG' q hq).2 hs
    · have := h.disp.mapped q hs
      rw [Option.isNone_iff_eq_none.mp hq] at this
      cases this
  have hsame := hf.2.2.2.1
  have hsh : ∀ q, c.X.Shared lines d'.dmem q ↔ c.X.Shared lines d.dmem q :=
    ProverX64V3Clmul.Mle.FillTab.Disp.shared_congr fun hT q hq ↦
      hsame q fun hc ↦ hnS q hc (ProverX64V3Clmul.Mle.FillTab.Disp.shared_of_array hT hq)
  refine ⟨Frame.drop_gift ((h.frame.trans hf).mono (fun p hp ↦ hp.elim id (hW' p)) fun _ h ↦ h)
      fun p hp ↦ ?_, h.keep_call he hlive,
    fun b hb ↦ ⟨(hbl' b hb).1, fun p hp ↦ ((hbl' b hb).2 p hp).1⟩,
    fun b hb p hp ↦ by rw [hsh]; exact ((hbl' b hb).2 p hp).2,
    ProverX64V3Clmul.Mle.FillTab.DispAt.of_agree h.disp hf.1 (fun q hq ↦ hsame q fun hc ↦ hnS q hc hq)
      (fun q hq ho ↦ ?_) fun i hi hpos ↦ ?_,
    fun q hq ↦ by rw [hsh]; exact h.stackX q hq, hps⟩
  · rcases (hG' p hp).1 with h' | h' | h'
    · exact .inl h'
    · exact .inr (.inl h')
    · exact .inr (.inr h')
  · rcases hf.2.2.2.2.1 q ho with h' | h' | h'
    · exact hnS q (.inl h') hq
    · exact hnS q (.inr (.inr (.inr h'))) hq
    · exact hnS q (.inr (.inr (.inl h'))) hq
  · have hb := (h.disp.tls i hi).2.1 hpos
    rcases hlive _ hb with h' | ⟨hne, hg⟩
    · exact h'
    · exfalso
      have h0 : InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2
          (lineBlock (lines i)).1 := by
        unfold InRange
        rw [BitVec.sub_self]; exact Nat.pos_of_ne_zero hne
      exact (hG' _ (hg _ h0).1).2 (.inl (.inr (.inr ⟨i, hi, h0⟩)))

/-- **The transcript across a call** whose writes and gifts miss it and its blocks. -/
theorem RunAt.ps_call (he : Entry c) (h : RunAt c G lines bl sp' σc d) {σ2 : RtState}
    {W' G' : BitVec 64 → Prop} (hf : Frame c.rt σc σ2 W' G' d d')
    (hW' : ∀ p, W' p → ¬PsBytes c p) (hG' : ∀ p, G' p → ¬PsBytes c p)
    (hGp : ∀ p, G p → ¬PsBytes c p) (hl : ∀ b ∈ c.σ.live, b ∈ σ2.live) :
    ProverStateAt σ2 d'.dmem (reg c.m0 .rdx) sp' c.pf c.os c.h := by
  refine psAt_keep h.ps hf.1 hf.2.2.2.1 (fun p hp ↦ ?_) fun b hb ↦ hl b (he.psBlocks_live b hb)
  have : ¬PsBytes c p := by
    rcases hp with hp | hp | hp | hp
    · exact (h.off_of_born he hGp (.inl hp)).2
    · exact hW' p hp
    · exact hG' p hp
    · exact (h.off_of_born he hGp (.inr hp)).2
  exact ⟨fun h1 ↦ this (.inl h1), fun h1 ↦ this (.inr h1)⟩

end

end ProverX64V3Clmul.KeccakGkr.Prove
