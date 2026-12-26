module

public import ProverX64V3Clmul.KeccakGkr.Prove.Facts
public import ProverX64V3Clmul.KeccakGkr.PolyEval.Rt
public import ProverX64V3Clmul.KeccakGkr.SlotWeights.Run
public import ProverX64V3Clmul.Mle.FillTab.There
public import ProverX64V3Clmul.Mle.FillTab.Disp
public import NativeProver.Transcript.Bytes
public import ProverAsm.Runtime.Word

/-!
# `Witness::prove`'s effect on the runtime, from its entry (x86-64)

From the entry to each later state `d`, `prove` keeps `RunAt c lines bl sp' σc d`: a `Frame` from
the entry to the runtime's state `σc` that writes the call's stack, the transcript's 288 bytes and
the dispatches' bytes (`X.W` of the entry's lines, in the entry's memory: `Wr`), and gives the
runtime the entry's scratch lines (`oldLine`); the entry's live blocks of positive size still live
but the old lines; the blocks `bl` (the run's: the segment's, the point's, ...) live, their bytes the
runtime's, unmapped or old lines' at the entry; the dispatch's shared memory, with the workers'
scratches now `lines` (from the same bytes), off the stack and the transcript; the transcript, its
sponge `sp'`; the workers' array the entry's.

- `psAt_keep`: a transcript in memory survives writes off it and off its blocks, to a runtime state
  that keeps its blocks live;
- `RunAt.entry`: at the entry;
- `RunAt.rtPre`: the runtime's precondition at a call from the frame;
- `RunAt.write`: the function's own writes, on the stack or in its blocks, or a callee's that
  writes only there (`memcpy`);
- `RunAt.call`: a call into the runtime, as a `Frame` from the call;
- `RunAt.dispatch`: a call that dispatches on the pool (`eq_table`, `slot_weights`), which may
  regrow the scratches' lines.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp
open ProverAsm.Statement.TranscriptTier LeanVM.Protocol.Compile
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt)
open ProverX64V3Clmul.Runtime (not_inRange_of_apart)
open ProverX64V3Clmul.KeccakGkr.SlotWeights (Frame.drop_born Frame.drop_gift since_give)
export ProverX64V3Clmul.KeccakGkr.SlotWeights (inRange_first line_pos live_disj)

/-! ## Memory that survives writes -/

public section

theorem bytesAt_agree {d d' : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs)
    (hag : ∀ i < bs.length, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    BytesAt d' a bs := fun i hi ↦ (hag i hi).trans (h i hi)

theorem blocksLive_keep {σ σ' : RtState} {d d' : DataMem} {bs : List Region}
    (h : BlocksLive σ d bs) (hag : ∀ b ∈ bs, ∀ i < b.2,
      d'.get? (b.1 + BitVec.ofNat 64 i) = d.get? (b.1 + BitVec.ofNat 64 i))
    (hl : ∀ b ∈ bs, b ∈ σ'.live) : BlocksLive σ' d' bs :=
  fun b hb ↦ ⟨hl b hb, fun i hi ↦ by rw [hag b hb i hi]; exact (h b hb).2.1 i hi, (h b hb).2.2⟩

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
    {bs : List UInt8} (h : BytesVecAt σ d a hh bs)
    (hag : ∀ i < 24, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i))
    (hblk : ∀ b ∈ hh.block 1, ∀ i < b.2,
      d'.get? (b.1 + BitVec.ofNat 64 i) = d.get? (b.1 + BitVec.ofNat 64 i))
    (hl : ∀ b ∈ hh.block 1, b ∈ σ'.live) :
    BytesVecAt σ' d' a hh bs := by
  refine ⟨vecHdrAt_agree h.1 hag, blocksLive_keep h.2.1 hblk hl, bytesAt_agree h.2.2 fun i hi ↦ ?_⟩
  have hle := h.1.2.2.2
  have hcap : hh.cap ≠ 0 := fun h0 ↦ by
    rw [h0, show (0 : BitVec 64).toNat = 0 from rfl] at hle; omega
  have hb1 : hh.block 1 = [(hh.ptr, 1 * hh.cap.toNat)] := by
    unfold VecHdr.block; split
    · exact absurd ‹_› hcap
    · rfl
  exact hblk (hh.ptr, 1 * hh.cap.toNat) (by rw [hb1]; exact List.mem_singleton_self _) i
    (by simp only; omega)

/-- **A transcript survives writes** that miss it and its blocks, to a
runtime state that keeps its blocks live. -/
theorem psAt_keep {σ σ' : RtState} {d d' : DataMem} {a : BitVec 64} {sp : Sponge}
    {pf : List UInt8} {os : List (List UInt8)} {h : PsHeap} (hp : ProverStateAt σ d a sp pf os h)
    {W : BitVec 64 → Prop} (hs : SameOutside d d' W)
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
    bytesVecAt_keep hpv (fun i hi ↦ by
        rw [add_add_ofNat]; exact agA _ (by simp only [proofOff, psSize]; omega))
      (fun b hb ↦ agB b (by simp only [PsHeap.blocks, List.mem_append]; exact .inl (.inl hb)))
      fun b hb ↦ hl b (by simp only [PsHeap.blocks, List.mem_append]; exact .inl (.inl hb)),
    vecHdrAt_agree hov fun i hi ↦ by
      rw [add_add_ofNat]; exact agA _ (by simp only [openingsOff, psSize]; omega),
    blocksLive_keep hobl (fun b hb ↦ agB b (by
      simp only [PsHeap.blocks, List.mem_append]; exact .inl (.inr hb))) fun b hb ↦ hl b (by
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
  refine bytesVecAt_keep (hslots i hi hs') (fun j hj ↦ ?_) (fun b hb ↦ agB b (hsb b hb))
    fun b hb ↦ hl b (hsb b hb)
  rw [add_add_ofNat]
  exact agB _ hob _ (by simp only [vecSize] at *; omega)

end

/-! ## Blocks and lines -/

public section

/-- A block of a `Vec` of elements of positive size has positive size. -/
theorem vecBlock_pos {hh : VecHdr} {n : Nat} (hn : 0 < n) {b : Region} (hb : b ∈ hh.block n) :
    0 < b.2 := by
  unfold VecHdr.block at hb
  split at hb
  · exact absurd hb List.not_mem_nil
  · rename_i hc
    rw [List.mem_singleton] at hb
    subst hb
    have : hh.cap.toNat ≠ 0 := fun h0 ↦ hc (BitVec.eq_of_toNat_eq h0)
    exact Nat.mul_pos hn (Nat.pos_of_ne_zero this)

/-- The transcript's blocks have positive size. -/
theorem psBlocks_pos {h : PsHeap} {b : Region} (hb : b ∈ h.blocks) : 0 < b.2 := by
  simp only [PsHeap.blocks, List.mem_append, List.mem_flatMap] at hb
  rcases hb with (hb | hb) | ⟨s, -, hb⟩
  · exact vecBlock_pos (by decide) hb
  · exact vecBlock_pos (by decide) hb
  · exact vecBlock_pos (by decide) hb

/-- A block of positive size whose first byte is none of the dispatch's shared bytes is no scratch
line. -/
theorem ne_line [Kraken.Labels] {X : Disp} {lines : Nat → BitVec 64 × Nat} {d : DataMem}
    {b : Region} (hpos : 0 < b.2) (hb : ¬X.Shared lines d b.1) :
    ∀ i < X.T, b ≠ lineBlock (lines i) := fun i hi he ↦
  hb (.inl (.inr (.inr ⟨i, hi, by rw [← he]; exact inRange_first hpos⟩)))

end

/-! ## The run -/

@[expose] public section

variable [Kraken.Labels]

/-- What `prove`'s run writes itself or lets a callee write, besides the heap: the call's stack and
its return address, the transcript's `288` bytes, and the dispatches' bytes (`X.W` of the entry's
lines, in the entry's memory). -/
def Wr (c : Call) (p : BitVec 64) : Prop :=
  scratchRet c.m0 c.n p ∨ InRange (reg c.m0 .rdx) psSize p ∨ c.X.W c.lines c.m0.dmem p

/-- The bytes no write of the run's own may touch: the transcript and its blocks. -/
def PsBytes (c : Call) (p : BitVec 64) : Prop :=
  InRange (reg c.m0 .rdx) psSize p ∨ InRegions c.h.blocks p

/-- **The run so far**, from the entry to `d`, the runtime at `σc`: a `Frame` that writes `Wr c` and
gives the old lines (`oldLine c`); the entry's live blocks of positive size live but the old lines;
the run's blocks `bl` live, their bytes the runtime's, unmapped or old lines' at the entry; the
dispatch's shared memory with the scratches `lines`, from the same bytes, none of it on the stack
or in the transcript; the transcript, its sponge `sp'`; the workers' array the entry's. -/
structure RunAt (c : Call) (lines : Nat → BitVec 64 × Nat) (bl : List Region) (sp' : Sponge)
    (σc : RtState) (d : MachineData) : Prop where
  frame : Frame c.rt c.σ σc (Wr c) (oldLine c) c.m0 d
  keep : ∀ b ∈ c.σ.live, 0 < b.2 → (∀ i < c.X.T, b ≠ lineBlock (c.lines i)) → b ∈ σc.live
  blocks : ∀ b ∈ bl, b ∈ σc.live ∧ ∀ p, InRange b.1 b.2 p → c.σ.own p ∨ Unm c.m0 p ∨ oldLine c p
  blOff : ∀ b ∈ bl, ∀ p, InRange b.1 b.2 p → ¬c.X.Shared lines d.dmem p ∧ ¬PsBytes c p
  disp : DispAt c.X σc lines d.dmem
  linesFrom : ∀ i < c.X.T, ∀ p, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 p →
    c.σ.own p ∨ Unm c.m0 p ∨ oldLine c p
  stackX : ∀ q, scratchRet c.m0 c.n q ∨ PsBytes c q → ¬ c.X.Shared lines d.dmem q
  ps : ProverStateAt σc d.dmem (reg c.m0 .rdx) sp' c.pf c.os c.h
  since : 2 ≤ c.X.T → CallSince c.X.T c.X.p c.X.wp [] c.σ c.lines c.m0.dmem σc lines d.dmem

/-- `RunAt` at some runtime state. -/
def Run (c : Call) (lines : Nat → BitVec 64 × Nat) (bl : List Region) (sp' : Sponge)
    (d : MachineData) : Prop :=
  ∃ σc, RunAt c lines bl sp' σc d

end

public section

variable [Kraken.Labels] {c : Call} {lines : Nat → BitVec 64 × Nat}
  {bl : List Region} {sp' : Sponge} {σc : RtState} {d d' : MachineData}

omit [Kraken.Labels] in
theorem not_unm_of_isSome {m : MachineData} {p : BitVec 64} (h : (m.dmem.get? p).isSome = true) :
    ¬Unm m p := fun hu ↦ by
  unfold Unm at hu
  cases hp : m.dmem.get? p <;> simp_all

omit [Kraken.Labels] in
/-- The proof's block is one of the transcript's. -/
theorem proofB_ps {p : BitVec 64} (hp : ProofB c p) : PsBytes c p := by
  obtain ⟨b, hb, hin⟩ := hp
  exact .inr ⟨b, by simp only [PsHeap.blocks, List.mem_append]; exact .inl (.inl hb), hin⟩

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

omit he in
/-- An old line's byte is one of the entry's shared bytes. -/
theorem oldLine_shared {p : BitVec 64} (hp : oldLine c p) : c.X.Shared c.lines c.m0.dmem p :=
  .inl (.inr (.inr hp))

/-- **An old line's byte** is none of the stack's, the transcript's, the read bytes, the runtime's,
and was data memory at the entry. -/
theorem oldLine_off {p : BitVec 64} (hp : oldLine c p) :
    ¬scratchRet c.m0 c.n p ∧ ¬PsBytes c p ∧ ¬c.Rd p ∧ ¬c.σ.own p ∧ ¬Unm c.m0 p := by
  have hs := oldLine_shared hp
  refine ⟨fun h ↦ he.stackX p h hs, fun h ↦ ?_, fun h ↦ (he.rdX p h).1 hs, (he.disp.own p hs).1,
    not_unm_of_isSome (he.disp.mapped p hs)⟩
  rcases h with h | h
  · exact he.objX p (.inr (.inr (.inl h))) hs
  · exact he.objX p (.inr (.inr (.inr h))) hs

/-- A byte of a live block at the entry other than the old lines is no old line's. -/
theorem not_oldLine_of_live {b : Region} (hb : b ∈ c.σ.live)
    (hnl : ∀ i < c.X.T, b ≠ lineBlock (c.lines i)) {p : BitVec 64} (hp : InRange b.1 b.2 p) :
    ¬oldLine c p := fun ⟨i, hi, hin⟩ ↦
  live_disj he.rt.2.2.1 hb ((he.disp.tls i hi).2.1 (line_pos hin)) (hnl i hi) hp hin

/-- A byte the runtime's, unmapped or an old line's at the entry is none of the stack's and none of
the transcript's. -/
theorem born_off {p : BitVec 64} (hp : c.σ.own p ∨ Unm c.m0 p ∨ oldLine c p) :
    ¬scratchRet c.m0 c.n p ∧ ¬PsBytes c p := by
  have hst := he.rt.2.2.2.1
  rcases hp with hp | hp | hp
  · exact ⟨fun h ↦ hst p h hp, fun h ↦ (he.psBytes_off h).2.1 hp⟩
  · exact ⟨fun h ↦ not_unm_of_isSome (he.stack_mapped h) hp, fun h ↦ (he.psBytes_off h).2.2 hp⟩
  · exact ⟨(he.oldLine_off hp).1, (he.oldLine_off hp).2.1⟩

/-- The run releases none of the bytes it reads. -/
theorem rd_not_rel {p : BitVec 64} (hp : c.Rd p) : ¬RelC c p := fun h ↦ by
  obtain ⟨ho, -, -, hps, hbl⟩ := he.rd p hp
  rcases h with h | h | h
  · exact ho h
  · exact (he.oldLine_off h).2.2.1 hp
  · exact (proofB_ps h).elim hps hbl

/-- The run releases no byte of a runtime function's GOT slot. -/
theorem got_not_rel {l : Label} (hl : l ∈ runtimeSyms) {i : Nat} (hi : i < 8) :
    ¬RelC c (gotAddr l + BitVec.ofNat 64 i) := fun h ↦ by
  rcases h with h | h | h
  · exact (he.got_clean hl).2.2 i hi (.inl h)
  · exact (he.got_clean hl).2.2 i hi (.inr (.inr (.inr (.inr h))))
  · rcases proofB_ps h with h | ⟨b, hb, h⟩
    · exact he.gotApart.2 l hl i hi h
    · exact he.rt.2.2.2.2.1.2.1 b (he.psBlocks_live b hb) l hl i hi h

/-- The run releases none of the stack. -/
theorem stack_not_rel {p : BitVec 64} (hp : scratchRet c.m0 c.n p) : ¬RelC c p := fun h ↦ by
  rcases h with h | h | h
  · exact he.rt.2.2.2.1 p hp h
  · exact (he.oldLine_off h).1 hp
  · exact (he.psBytes_off (proofB_ps h)).1 hp

end ProvePre

/-- **At the entry**: the run's own state, the entry's lines, no block. -/
theorem RunAt.entry (he : Entry c) : RunAt c c.lines [] c.sp c.σ c.m0 :=
  ⟨Frame.refl he.rt, fun _ h _ _ ↦ h, fun _ h ↦ absurd h List.not_mem_nil,
    fun _ h ↦ absurd h List.not_mem_nil, he.disp, fun i hi _ hp ↦ .inr (.inr ⟨i, hi, hp⟩),
    fun q hq ↦ hq.elim (he.stackX q) fun h ↦ he.objX q (.inr (.inr h)), he.ps, fun _ ↦ .refl⟩

/-- **The workers started since the entry**, among those whose records the dispatch names. -/
theorem RunAt.started (h : RunAt c lines bl sp' σc d) : 2 ≤ c.X.T → c.X.Started c.m0.dmem d.dmem := fun hT ↦
  .of_since (h.since hT) ((h.since hT).threads.2.symm.trans h.disp.thr)

/-- **The pool's threads are ready for a dispatch along the run**: the run writes none of the words that only the
threads' code reads. -/
theorem RunAt.there (he : Entry c) (h : RunAt c lines bl sp' σc d) (hT : 2 ≤ c.X.T) : c.X.There σc lines d.dmem := by
  have h0 := he.there hT
  refine h0.next (h0.entryOk he.rt he.disp he.stackX (he.disp.vtOk he.stackX)) hT (h.since hT) h.disp h.keep fun q hq ↦ ?_
  have hs : c.X.Shared c.lines c.m0.dmem q := Mle.FillTab.Disp.shared_of_ro hT hq
  have hW := h0.ro_not_W he.disp hT hq
  refine h.frame.2.2.2.1 q fun hx ↦ ?_
  rcases hx with hx | (hx | hx | hx) | hx | hx
  · exact (he.disp.own q hs).1 hx
  · exact he.stackX q hx hs
  · exact he.objX q (.inr (.inr (.inl hx))) hs
  · exact hW hx
  · exact hW (.inr (.inr hx))
  · exact not_isNone_of_isSome (he.disp.mapped q hs) hx

omit [Kraken.Labels] in
/-- `Disp.Started` across a second stretch. -/
theorem started_trans {X : Disp} {e e1 e2 : DataMem} (h : X.Started e e1) (h' : X.Started e1 e2) : X.Started e e2 :=
  fun i hi hs ↦ by
    rcases h' i hi hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases h i hi h1 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact .inl ⟨h3, h2.trans h4⟩
      · exact .inr ⟨h3, h2.trans h4⟩
    · exact .inr ⟨h1, h2⟩

/-- The transcript's blocks are live along the run. -/
theorem RunAt.psLive (he : Entry c) (h : RunAt c lines bl sp' σc d) :
    ∀ b ∈ c.h.blocks, b ∈ σc.live := fun b hb ↦
  h.keep b (he.psBlocks_live b hb) (psBlocks_pos hb) (ne_line (psBlocks_pos hb) fun hs ↦
    he.objX b.1 (.inr (.inr (.inr ⟨b, hb, inRange_first (psBlocks_pos hb)⟩))) hs)

/-- The call's stack stays data memory. -/
theorem RunAt.stackMapped (he : Entry c) (h : RunAt c lines bl sp' σc d) {p : BitVec 64}
    (hp : scratchRet c.m0 c.n p) : (d.dmem.get? p).isSome :=
  h.frame.1 p (fun h' ↦ h'.elim (he.rt.2.2.2.1 p hp) fun h' ↦ (he.oldLine_off h').1 hp) (he.stack_mapped hp)

/-- **The runtime's precondition at a call from the frame** (RSP `2000` below the entry's: the
call pushed its return address), with the callees' `S` bytes. -/
theorem RunAt.rtPre (he : Entry c) (h : RunAt c lines bl sp' σc d)
    (hr : rspOf d = rspOf c.m0 - BitVec.ofNat 64 2000) : RtPre c.rt c.S σc d :=
  RtPre.at_frame (j := 2000) he.rt h.frame (fun _ hp ↦ (he.oldLine_off hp).1) hr

/-- `free`'s condition on a block of the run: none of its bytes is on `free`'s stack. -/
theorem free_off (he : Entry c) (hr : rspOf d = rspOf c.m0 - BitVec.ofNat 64 2000) {b : Region}
    (hb : ∀ p, InRange b.1 b.2 p → ¬scratchRet c.m0 c.n p) :
    ∀ i < b.2, ¬scratchRet d c.S (b.1 + BitVec.ofNat 64 i) := fun i hi hp ↦ by
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  have hd : (rspOf d).toNat = (rspOf c.m0).toNat - 2000 := by
    rw [hr, NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]
  refine hb _ (inRange_of_lt b.1 hi) ?_
  rw [ProverX64V3Clmul.KeccakGkr.scratchRet_iff (by omega) (by omega)] at hp
  rw [he.stack_iff]
  omega

/-- A byte the runtime owns now, or that is unmapped now, was the runtime's, unmapped or an old
line's at the entry. -/
theorem RunAt.born (h : RunAt c lines bl sp' σc d) {p : BitVec 64}
    (hp : σc.own p ∨ (d.dmem.get? p).isNone) : c.σ.own p ∨ Unm c.m0 p ∨ oldLine c p := by
  rcases hp with hp | hp
  · exact h.frame.2.2.2.2.1 p hp
  · rcases h.frame.1.rel.isNoneRt hp with (h' | h') | h'
    · exact .inl h'
    · exact .inr (.inr h')
    · exact .inr (.inl h')

/-- A byte the runtime owns now, or that is unmapped now, is none of the dispatch's shared bytes
and not in the transcript. -/
theorem RunAt.off_of_born (he : Entry c) (h : RunAt c lines bl sp' σc d) {p : BitVec 64}
    (hp : σc.own p ∨ (d.dmem.get? p).isNone) : ¬c.X.Shared lines d.dmem p ∧ ¬PsBytes c p := by
  refine ⟨fun hs ↦ ?_, (he.born_off (h.born hp)).2⟩
  rcases hp with hp | hp
  · exact (h.disp.own p hs).1 hp
  · exact not_isNone_of_isSome (h.disp.mapped p hs) hp

/-- A block of the run is live, so none of its bytes is the runtime's, and each is data memory. -/
theorem RunAt.block_off (h : RunAt c lines bl sp' σc d) {b : Region} (hb : b ∈ bl) {p : BitVec 64}
    (hp : InRange b.1 b.2 p) : ¬σc.own p ∧ (d.dmem.get? p).isSome := by
  have hl := (h.blocks b hb).1
  obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hp
  exact ⟨h.frame.2.2.1.1 b hl j hj, (h.frame.2.2.1.2.2 b hl).1 j hj⟩

/-- **Writes on the stack or in the run's blocks** (the function's own, or a callee's that writes
only there): the run's state is kept, the blocks being none of the dispatch's shared bytes and
missing the transcript. -/
theorem RunAt.write (he : Entry c) (h : RunAt c lines bl sp' σc d) (hk : Kept d.dmem d'.dmem)
    {Wk : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem Wk)
    (hW : ∀ p, Wk p → scratchRet c.m0 c.n p ∨ ∃ b ∈ bl, InRange b.1 b.2 p) :
    RunAt c lines bl sp' σc d' := by
  have hrt : RtAt c.rt σc d.dmem := h.frame.rtAt
  have hG : ∀ p, oldLine c p → ¬scratchRet c.m0 c.n p := fun _ hp ↦ (he.oldLine_off hp).1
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
    Disp.shared_congr fun hT q hq ↦ hs q (hnW q (.inl (Disp.shared_of_array hT hq)))
  refine ⟨Frame.drop_born ((h.frame.trans f2).mono (fun _ h ↦ h) fun _ h ↦ h.elim id False.elim)
      fun p hp ↦ ?_, h.keep, h.blocks,
    fun b hb p hp ↦ by rw [hsh]; exact h.blOff b hb p hp,
    h.disp.of_kept hk fun q hq ↦ hs q (hnW q (.inl hq)),
    h.linesFrom, fun q hq ↦ by rw [hsh]; exact h.stackX q hq,
    psAt_keep h.ps hs (fun p hp ↦ ⟨fun h1 ↦ hnW p (.inr (.inl h1)) hp,
      fun h1 ↦ hnW p (.inr (.inr h1)) hp⟩) (h.psLive he),
    fun hT ↦ (h.since hT).trans (h.disp.since_write hT hk fun q hq ↦ hs q (hnW q (.inl hq)))⟩
  rcases hW p hp with hst | ⟨b, hbm, hin⟩
  · exact .inl (.inl hst)
  · exact .inr ((h.blocks b hbm).2 p hin)

/-- The entry's live blocks of positive size but the old lines stay live across a call that keeps
every live block but blocks given back, whose bytes were the runtime's, unmapped or old lines'. -/
theorem RunAt.keep_call (he : Entry c) (h : RunAt c lines bl sp' σc d) {σ2 : RtState}
    {G' : BitVec 64 → Prop}
    (hlive : ∀ b ∈ σc.live, b ∈ σ2.live ∨ (b.2 ≠ 0 ∧ ∀ p, InRange b.1 b.2 p → G' p ∧
      (c.σ.own p ∨ Unm c.m0 p ∨ oldLine c p))) :
    ∀ b ∈ c.σ.live, 0 < b.2 → (∀ i < c.X.T, b ≠ lineBlock (c.lines i)) → b ∈ σ2.live :=
  fun b hb hpos hnl ↦ by
  rcases hlive b (h.keep b hb hpos hnl) with h' | ⟨-, hg⟩
  · exact h'
  · exfalso
    have hla := he.rt.2.2.1
    have hm := (hla.2.2 b hb).1 0 hpos
    have ho := hla.1 b hb 0 hpos
    rw [BitVec.add_zero] at hm ho
    rcases (hg b.1 (inRange_first hpos)).2 with h' | h' | h'
    · exact ho h'
    · exact not_unm_of_isSome hm h'
    · exact he.not_oldLine_of_live hb hnl (inRange_first hpos) h'

/-- **A call into the runtime** from a state `d` at RSP `2000` below the entry's: its effect a
`Frame` from the call that writes `W'` (the stack or the transcript) and gives `G'` (bytes the
runtime's, unmapped or old lines' at the entry, none shared); each live block still live but blocks
given back, no new one with a shared byte (`hnew`); the new blocks `bl'` live, their bytes the runtime's, unmapped or old lines' at the
entry; the transcript after the call, its sponge `sp''`. -/
theorem RunAt.call (he : Entry c) (h : RunAt c lines bl sp' σc d) {σ2 : RtState}
    {W' G' : BitVec 64 → Prop} (hf : Frame c.rt σc σ2 W' G' d d')
    (hW' : ∀ p, W' p → scratchRet c.m0 c.n p ∨ InRange (reg c.m0 .rdx) psSize p)
    (hG' : ∀ p, G' p → (c.σ.own p ∨ Unm c.m0 p ∨ oldLine c p) ∧ ¬c.X.Shared lines d.dmem p)
    (hlive : ∀ b ∈ σc.live, b ∈ σ2.live ∨ (b.2 ≠ 0 ∧ ∀ p, InRange b.1 b.2 p → G' p ∧
      (c.σ.own p ∨ Unm c.m0 p ∨ oldLine c p)))
    (hnew : ∀ b ∈ σ2.live, b ∈ σc.live ∨ ∀ p, InRange b.1 b.2 p → ¬c.X.Shared lines d.dmem p)
    {bl' : List Region}
    (hbl' : ∀ b ∈ bl', b ∈ σ2.live ∧ ∀ p, InRange b.1 b.2 p →
      (c.σ.own p ∨ Unm c.m0 p ∨ oldLine c p) ∧ ¬c.X.Shared lines d.dmem p ∧ ¬PsBytes c p)
    {sp'' : Sponge} (hps : ProverStateAt σ2 d'.dmem (reg c.m0 .rdx) sp'' c.pf c.os c.h) :
    RunAt c lines bl' sp'' σ2 d' := by
  -- What the call changes is none of the shared bytes.
  have hnS : ∀ q, (σc.own q ∨ W' q ∨ G' q ∨ (d.dmem.get? q).isNone) →
      ¬c.X.Shared lines d.dmem q := fun q hq hs ↦ by
    rcases hq with hq | hq | hq | hq
    · exact (h.disp.own q hs).1 hq
    · rcases hW' q hq with hw | hw
      · exact h.stackX q (.inl hw) hs
      · exact h.stackX q (.inr (.inl hw)) hs
    · exact (hG' q hq).2 hs
    · exact not_isNone_of_isSome (h.disp.mapped q hs) hq
  have hsame := hf.2.2.2.1
  have hsh : ∀ q, c.X.Shared lines d'.dmem q ↔ c.X.Shared lines d.dmem q :=
    Disp.shared_congr fun hT q hq ↦
      hsame q fun hc ↦ hnS q hc (Disp.shared_of_array hT hq)
  refine ⟨Frame.drop_gift ((h.frame.trans hf).mono
      (fun p hp ↦ hp.elim id fun hw ↦ (hW' p hw).elim .inl fun h ↦ .inr (.inl h)) fun _ h ↦ h)
      fun p hp ↦ (hG' p hp).1, h.keep_call he hlive,
    fun b hb ↦ ⟨(hbl' b hb).1, fun p hp ↦ ((hbl' b hb).2 p hp).1⟩,
    fun b hb p hp ↦ by rw [hsh]; exact ((hbl' b hb).2 p hp).2,
    h.disp.of_run hf (fun q hq ↦ hsame q fun hc ↦ hnS q hc hq) (fun q hq ↦ (hG' q hq).2) (fun i hi hpos ↦ ?_) hnew,
    h.linesFrom, fun q hq ↦ by rw [hsh]; exact h.stackX q hq, hps,
    fun hT ↦ since_give (h.since hT) hf (fun q hq ↦ .inl (hG' q hq).1) (ProverX64V3Clmul.Runtime.PoolAt.array (h.disp.pool hT).pool).2
      fun q hq ↦ hsame q fun hc ↦ hnS q hc (Disp.shared_of_workers hT hq)⟩
  · have hb := (h.disp.tls i hi).2.1 hpos
    rcases hlive _ hb with h' | ⟨hne, hg⟩
    · exact h'
    · exfalso
      have h0 : InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2
          (lineBlock (lines i)).1 := inRange_first (Nat.pos_of_ne_zero hne)
      exact (hG' _ (hg _ h0).1).2 (.inl (.inr (.inr ⟨i, hi, h0⟩)))

/-- **The transcript across a call** whose writes and gifts miss it and its blocks, and that keeps
its blocks live. -/
theorem RunAt.ps_call (he : Entry c) (h : RunAt c lines bl sp' σc d) {σ2 : RtState}
    {W' G' : BitVec 64 → Prop} (hf : Frame c.rt σc σ2 W' G' d d')
    (hW' : ∀ p, W' p → ¬PsBytes c p) (hG' : ∀ p, G' p → ¬PsBytes c p)
    (hl : ∀ b ∈ c.h.blocks, b ∈ σ2.live) :
    ProverStateAt σ2 d'.dmem (reg c.m0 .rdx) sp' c.pf c.os c.h := by
  refine psAt_keep h.ps hf.2.2.2.1 (fun p hp ↦ ?_) hl
  have : ¬PsBytes c p := by
    rcases hp with hp | hp | hp | hp
    · exact (h.off_of_born he (.inl hp)).2
    · exact hW' p hp
    · exact hG' p hp
    · exact (h.off_of_born he (.inr hp)).2
  exact ⟨fun h1 ↦ this (.inl h1), fun h1 ↦ this (.inr h1)⟩

/-- **A dispatch** (`eq_table`, `slot_weights`) called from `d`: its effect a `Frame` from the call
that writes the stack and the bytes the dispatch may write (`X.W lines`), and gives back the current
scratch lines; the live blocks of positive size kept but those lines; the dispatch's shared memory
again with the lines `lines'`, from the runtime's memory, unmapped memory or `X.W lines`; the
pool's threads as `CallSince` says (`hsi`). The run's blocks, of positive size, stay; the new blocks `nb`, live, their
bytes the runtime's, unmapped or the lines' at the call and none of the new lines', join them. -/
theorem RunAt.dispatch (he : Entry c) (h : RunAt c lines bl sp' σc d) {σ2 : RtState}
    {W' : BitVec 64 → Prop}
    (hf : Frame c.rt σc σ2 W'
      (fun p ↦ ∃ i < c.X.T, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 p) d d')
    (hW' : ∀ p, W' p → scratchRet c.m0 c.n p ∨ c.X.W lines d.dmem p)
    (hkeep : ∀ b ∈ σc.live, 0 < b.2 → (∀ i < c.X.T, b ≠ lineBlock (lines i)) → b ∈ σ2.live)
    {lines' : Nat → BitVec 64 × Nat} (hdisp : DispAt c.X σ2 lines' d'.dmem)
    (hnew : ∀ i < c.X.T, ∀ p, InRange (lineBlock (lines' i)).1 (lineBlock (lines' i)).2 p →
      σc.own p ∨ (d.dmem.get? p).isNone ∨ c.X.W lines d.dmem p)
    (hsi : 2 ≤ c.X.T → CallSince c.X.T c.X.p c.X.wp [] σc lines d.dmem σ2 lines' d'.dmem)
    (hpos : ∀ b ∈ bl, 0 < b.2) {nb : List Region}
    (hnb : ∀ b ∈ nb, b ∈ σ2.live ∧ ∀ p, InRange b.1 b.2 p →
      (σc.own p ∨ (d.dmem.get? p).isNone ∨
        ∃ i < c.X.T, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 p) ∧
        ∀ i < c.X.T, ¬InRange (lineBlock (lines' i)).1 (lineBlock (lines' i)).2 p) :
    RunAt c lines' (nb ++ bl) sp' σ2 d' := by
  have hfc : ∀ q, c.X.Fixed d'.dmem q → c.X.Fixed d.dmem q := fun _ ↦
    Disp.fixed_since fun hT ↦ .of_since (hsi hT) h.disp.thr
  have hfix : ∀ q, c.X.Fixed d.dmem q → c.X.Shared lines d.dmem q :=
    fun q hq ↦ Disp.shared_iff.mpr (.inl hq)
  have hwS : ∀ q, c.X.W lines d.dmem q → c.X.Shared lines d.dmem q := fun q hq ↦ .inl hq
  -- The bytes the dispatch may write: the entry's pool memory and `IN_TASK`, or a current line.
  have hWsplit : ∀ p, c.X.W lines d.dmem p → c.X.W c.lines c.m0.dmem p ∨
      ∃ i < c.X.T, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 p := fun p hp ↦ by
    rcases Disp.W_since h.started hp with hp | hp | hp
    · exact .inl (.inl hp)
    · exact .inl (.inr (.inl hp))
    · exact .inr hp
  -- A shared byte now is a fixed one, or a new line's.
  have hsh' : ∀ q, c.X.Shared lines' d'.dmem q → c.X.Shared lines d.dmem q ∨
      ∃ i < c.X.T, InRange (lineBlock (lines' i)).1 (lineBlock (lines' i)).2 q := fun q hq ↦ by
    rcases Disp.shared_iff.mp hq with hq | hq
    · exact .inl (hfix q (hfc q hq))
    · exact .inr hq
  -- A new line's byte: the runtime's or unmapped at the call, or a current line's.
  have hnew' : ∀ i < c.X.T, ∀ p, InRange (lineBlock (lines' i)).1 (lineBlock (lines' i)).2 p →
      σc.own p ∨ (d.dmem.get? p).isNone ∨
        ∃ j < c.X.T, InRange (lineBlock (lines j)).1 (lineBlock (lines j)).2 p :=
    fun i hi p hp ↦ by
    by_cases hT : 2 ≤ c.X.T
    · exact ((hsi hT).lines i hi p hp).elim id fun ⟨_, hb, _⟩ ↦ absurd hb List.not_mem_nil
    rcases hnew i hi p hp with h' | h' | h'
    · exact .inl h'
    · exact .inr (.inl h')
    · rcases Disp.shared_iff.mp (hwS p h') with hfx | hl
      · exact absurd ((Disp.fixed_congr (fun h ↦ absurd h hT) p).mpr hfx) (hdisp.linesApart i hi p hp)
      · exact .inr (.inr hl)
  have hcur : ∀ p, (∃ i < c.X.T, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 p) →
      c.σ.own p ∨ Unm c.m0 p ∨ oldLine c p := fun p ⟨i, hi, hin⟩ ↦ h.linesFrom i hi p hin
  have hcurS : ∀ p, (∃ i < c.X.T, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 p) →
      c.X.Shared lines d.dmem p := fun p hp ↦ .inl (.inr (.inr hp))
  -- A byte of a run block: off the new shared bytes.
  have hblS : ∀ b ∈ bl, ∀ p, InRange b.1 b.2 p → ¬c.X.Shared lines' d'.dmem p := fun b hb p hp hs ↦ by
    obtain ⟨hno, hmap⟩ := h.block_off hb hp
    rcases hsh' p hs with hs | ⟨i, hi, hin⟩
    · exact (h.blOff b hb p hp).1 hs
    · rcases hnew' i hi p hin with h' | h' | h'
      · exact hno h'
      · exact not_isNone_of_isSome hmap h'
      · exact (h.blOff b hb p hp).1 (hcurS p h')
  -- A run block is no current line.
  have hblL : ∀ b ∈ bl, ∀ i < c.X.T, b ≠ lineBlock (lines i) := fun b hb ↦
    ne_line (hpos b hb) (h.blOff b hb b.1 (inRange_first (hpos b hb))).1
  refine ⟨Frame.drop_gift (Frame.drop_born ((h.frame.trans hf).mono
      (W' := fun p ↦ Wr c p ∨
        ∃ i < c.X.T, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 p)
      (fun p hp ↦ ?_) fun _ h ↦ h) fun p hp ↦ .inr (.inr (.inr (.inr hp)))) hcur,
    fun b hb hp hnl ↦ hkeep b (h.keep b hb hp hnl) hp fun i hi he' ↦ ?_,
    fun b hb ↦ ?_, fun b hb p hp ↦ ?_, hdisp, fun i hi p hp ↦ ?_, fun q hq hs ↦ ?_, ?_,
    fun hT ↦ (h.since hT).trans (hsi hT)⟩
  · -- the writes
    rcases hp with hp | hp
    · exact .inl hp
    · rcases hW' p hp with hp | hp
      · exact .inl (.inl hp)
      · rcases hWsplit p hp with hp | hp
        · exact .inl (.inr (.inr hp))
        · exact .inr hp
  · -- an entry block is no current line
    have hla := he.rt.2.2.1
    have hm := (hla.2.2 b hb).1 0 hp
    have ho := hla.1 b hb 0 hp
    rw [BitVec.add_zero] at hm ho
    have h0 : InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 b.1 := by
      rw [← he']; exact inRange_first hp
    rcases h.linesFrom i hi b.1 h0 with h' | h' | h'
    · exact ho h'
    · exact not_unm_of_isSome hm h'
    · exact he.not_oldLine_of_live hb hnl (inRange_first hp) h'
  · -- the blocks
    rcases List.mem_append.mp hb with hb | hb
    · refine ⟨(hnb b hb).1, fun p hp ↦ ?_⟩
      rcases ((hnb b hb).2 p hp).1 with h' | h' | h'
      · exact h.born (.inl h')
      · exact h.born (.inr h')
      · exact hcur p h'
    · exact ⟨hkeep b (h.blocks b hb).1 (hpos b hb) (hblL b hb), (h.blocks b hb).2⟩
  · -- the blocks are off the shared bytes and the transcript
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨hbp, hnl⟩ := (hnb b hb).2 p hp
      rcases hbp with hbp | hbp | hbp
      · refine ⟨fun hs ↦ ?_, (h.off_of_born he (.inl hbp)).2⟩
        rcases hsh' p hs with hs | ⟨i, hi, hin⟩
        · exact (h.off_of_born he (.inl hbp)).1 hs
        · exact hnl i hi hin
      · refine ⟨fun hs ↦ ?_, (h.off_of_born he (.inr hbp)).2⟩
        rcases hsh' p hs with hs | ⟨i, hi, hin⟩
        · exact (h.off_of_born he (.inr hbp)).1 hs
        · exact hnl i hi hin
      · obtain ⟨i, hi, hin⟩ := hbp
        refine ⟨fun hs ↦ ?_, fun hps ↦ h.stackX p (.inr hps) (hcurS p ⟨i, hi, hin⟩)⟩
        rcases Disp.shared_iff.mp hs with hs | ⟨j, hj, hjn⟩
        · exact h.disp.linesApart i hi p hin (hfc p hs)
        · exact hnl j hj hjn
    · exact ⟨hblS b hb p hp, (h.blOff b hb p hp).2⟩
  · -- the new lines' bytes
    rcases hnew' i hi p hp with h' | h' | h'
    · exact h.born (.inl h')
    · exact h.born (.inr h')
    · exact hcur p h'
  · -- the stack and the transcript are off the new shared bytes
    rcases hsh' q hs with hs | ⟨i, hi, hin⟩
    · exact h.stackX q hq hs
    · rcases hnew' i hi q hin with h' | h' | h'
      · have := he.born_off (h.born (.inl h'))
        exact hq.elim this.1 this.2
      · have := he.born_off (h.born (.inr h'))
        exact hq.elim this.1 this.2
      · exact h.stackX q hq (hcurS q h')
  · -- the transcript
    refine psAt_keep h.ps hf.2.2.2.1 (fun p hp ↦ ?_) fun b hb ↦
      hkeep b (h.psLive he b hb) (psBlocks_pos hb) (ne_line (psBlocks_pos hb)
        (h.stackX b.1 (.inr (.inr ⟨b, hb, inRange_first (psBlocks_pos hb)⟩))))
    have : ¬PsBytes c p := by
      rcases hp with hp | hp | hp | hp
      · exact (h.off_of_born he (.inl hp)).2
      · rcases hW' p hp with hw | hw
        · exact fun hps ↦ (he.psBytes_off hps).1 hw
        · exact fun hps ↦ h.stackX p (.inr hps) (hwS p hw)
      · exact fun hps ↦ h.stackX p (.inr hps) (hcurS p hp)
      · exact (h.off_of_born he (.inr hp)).2
    exact ⟨fun h1 ↦ this (.inl h1), fun h1 ↦ this (.inr h1)⟩

end

end ProverX64V3Clmul.KeccakGkr.Prove
