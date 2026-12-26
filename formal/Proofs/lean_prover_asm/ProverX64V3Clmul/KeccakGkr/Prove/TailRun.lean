module

public import ProverX64V3Clmul.KeccakGkr.Prove.Point

/-!
# `Witness::prove`'s run once the transcript's proof grew (x86-64)

`add_scalar` moves the transcript's proof to a new block `pv`, and the runtime may take the entry's
proof block (`ProofB`) back. From there the run's facts are `RunT`'s: `RunAt`'s with that block
among the bytes written and given back, the transcript with its new proof, the new block's bytes
from the runtime's memory, unmapped memory, the old lines or the old proof block (`Prov`).

- `RunT.same`: across a stretch that changes no byte;
- `RunT.rtPre`: the runtime's precondition at a call from the frame;
- `RunT.free`: across `free` of one of the run's blocks.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier LeanVM.Protocol.Compile
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt)
open ProverX64V3Clmul.Runtime (not_inRange_of_apart)
open ProverX64V3Clmul.KeccakGkr.SlotWeights (Frame.drop_gift)

@[expose] public section

variable [Kraken.Labels]

/-- The transcript's heap with its proof's block `pv`. -/
def hT (c : Call) (pv : VecHdr) : PsHeap := { c.h with proof := pv }

/-- A byte the run may hand out: the runtime's, unmapped, an old line's or the proof's old
block's at the entry. -/
def Prov (c : Call) (p : BitVec 64) : Prop :=
  c.σ.own p ∨ Unm c.m0 p ∨ oldLine c p ∨ ProofB c p

/-- **The run once the transcript's proof grew** to the block `pv`, its bytes `pf'`: as `RunAt`,
the frame also writing and giving back the proof's old block; the new block's bytes `Prov`. -/
structure RunT (c : Call) (lines : Nat → BitVec 64 × Nat) (bl : List Region) (sp' : Sponge)
    (pf' : List UInt8) (pv : VecHdr) (σc : RtState) (d : MachineData) : Prop where
  frame : ProverX64V3Clmul.KeccakGkr.Frame c.rt c.σ σc
    (fun p ↦ Wr c p ∨ ProofB c p ∨ InRange (reg c.m0 .rdi) 48 p)
    (fun p ↦ oldLine c p ∨ ProofB c p) c.m0 d
  keep : ∀ b ∈ c.σ.live, 0 < b.2 → b ∉ c.h.proof.block 1 →
    (∀ i < c.X.T, b ≠ lineBlock (c.lines i)) → b ∈ σc.live
  blocks : ∀ b ∈ bl, b ∈ σc.live ∧ ∀ p, InRange b.1 b.2 p → Prov c p
  blOff : ∀ b ∈ bl, ∀ p, InRange b.1 b.2 p → ¬c.X.Shared lines d.dmem p ∧
    ¬InRange (reg c.m0 .rdx) psSize p ∧ ¬InRegions (hT c pv).blocks p
  disp : DispAt c.X σc lines d.dmem
  linesFrom : ∀ i < c.X.T, ∀ p, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 p →
    Prov c p
  stackX : ∀ q, scratchRet c.m0 c.n q ∨ InRange (reg c.m0 .rdx) psSize q ∨
    InRegions (hT c pv).blocks q → ¬c.X.Shared lines d.dmem q
  ps : ProverStateAt σc d.dmem (reg c.m0 .rdx) sp' pf' c.os (hT c pv)
  pvFrom : ∀ p, InRegions (pv.block 1) p → Prov c p
  started : 2 ≤ c.X.T → c.X.Started c.m0.dmem d.dmem

end

/-! ## Facts -/

public section

/-- A transcript's blocks are live. -/
theorem psAt_live {σ : RtState} {d : DataMem} {a : BitVec 64} {sp : Sponge} {pf : List UInt8}
    {os : List (List UInt8)} {h : PsHeap} (hp : ProverStateAt σ d a sp pf os h) :
    ∀ b ∈ h.blocks, b ∈ σ.live := by
  intro b hb
  obtain ⟨-, hpv, -, hobl, hsl, hslots, -⟩ := hp
  simp only [PsHeap.blocks, List.mem_append, List.mem_flatMap] at hb
  rcases hb with (hb | hb) | ⟨s, hs, hb⟩
  · exact (hpv.2.1 b hb).1
  · exact (hobl b hb).1
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
    exact ((hslots i (by rw [← hsl]; exact hi) hi).2.1 b hb).1

theorem not_apart_self {b : Region} (h : 0 < b.2) : ¬Apart b.1 b.2 b.1 b.2 := by
  unfold Apart; omega

/-- A live block's bytes are not the runtime's. -/
theorem live_not_own {σ : RtState} {d : DataMem} (h : LiveApart σ d) {b : Region}
    (hb : b ∈ σ.live) {p : BitVec 64} (hp : InRange b.1 b.2 p) : ¬σ.own p := by
  obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hp
  exact h.1 b hb j hj

/-- A live block's bytes are data memory. -/
theorem live_mapped {σ : RtState} {d : DataMem} (h : LiveApart σ d) {b : Region}
    (hb : b ∈ σ.live) {p : BitVec 64} (hp : InRange b.1 b.2 p) : (d.get? p).isSome := by
  obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hp
  exact (h.2.2 b hb).1 j hj

/-- The blocks of the transcript with its proof's block `pv`: `pv`'s or the entry's. -/
theorem hT_blocks [Kraken.Labels] {c : Call} {pv : VecHdr} {p : BitVec 64}
    (hp : InRegions (hT c pv).blocks p) : InRegions (pv.block 1) p ∨ InRegions c.h.blocks p := by
  obtain ⟨b, hb, hin⟩ := hp
  simp only [hT, PsHeap.blocks, List.mem_append] at hb
  rcases hb with (hb | hb) | hb
  · exact .inl ⟨b, hb, hin⟩
  · exact .inr ⟨b, by simp only [PsHeap.blocks, List.mem_append]; exact .inl (.inr hb), hin⟩
  · exact .inr ⟨b, by simp only [PsHeap.blocks, List.mem_append]; exact .inr hb, hin⟩

variable [Kraken.Labels] {c : Call}

namespace ProvePre

variable (he : Entry c)
include he

/-- A byte the run may hand out is none of the stack's. -/
theorem prov_off {p : BitVec 64} (hp : Prov c p) : ¬scratchRet c.m0 c.n p := by
  rcases hp with hp | hp | hp | hp
  · exact (he.born_off (.inl hp)).1
  · exact (he.born_off (.inr (.inl hp))).1
  · exact (he.born_off (.inr (.inr hp))).1
  · exact (he.psBytes_off (proofB_ps hp)).1

/-- The transcript's 288 bytes are none the run may hand out. -/
theorem ps_not_prov {p : BitVec 64} (hp : InRange (reg c.m0 .rdx) psSize p) : ¬Prov c p := by
  obtain ⟨-, ho, hu⟩ := he.psBytes_off (.inl hp)
  rintro (h | h | h | ⟨b, hb, hin⟩)
  · exact ho h
  · exact hu h
  · exact (he.oldLine_off h).2.1 (.inl hp)
  · obtain ⟨hnw, -, -, hpw⟩ := he.apartRest
    have hbb : b ∈ c.h.blocks := by
      simp only [PsHeap.blocks, List.mem_append]; exact .inl (.inl hb)
    have hap : Apart (reg c.m0 .rdx) psSize b.1 b.2 :=
      (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 b hbb
    exact not_inRange_of_apart hap (hnw _ (.tail _ (.head _))) (hnw b (.tail _ (.tail _ hbb))) hin hp

/-- An entry live block other than the proof's and the old lines, of positive size, holds no byte
the run may hand out. -/
theorem live_not_prov {b : Region} (hb : b ∈ c.σ.live) (hpos : 0 < b.2)
    (hpf : b ∉ c.h.proof.block 1) (hnl : ∀ i < c.X.T, b ≠ lineBlock (c.lines i)) :
    ¬Prov c b.1 := by
  have h0 := inRange_first hpos
  have hla := he.rt.2.2.1
  rintro (h | h | h | ⟨q, hq, hin⟩)
  · exact live_not_own hla hb h0 h
  · exact not_unm_of_isSome (live_mapped hla hb h0) h
  · exact he.not_oldLine_of_live hb hnl h0 h
  · have hqb : q ∈ c.h.blocks := by
      simp only [PsHeap.blocks, List.mem_append]; exact .inl (.inl hq)
    exact live_disj hla hb (he.psBlocks_live q hqb) (fun he' ↦ hpf (he' ▸ hq)) h0 hin

end ProvePre

variable {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8}
  {pv : VecHdr} {σc : RtState} {d d' : MachineData}

/-- A byte the runtime owns now, or that is unmapped now, is one the run may hand out. -/
theorem RunT.born (h : RunT c lines bl sp' pf' pv σc d) {p : BitVec 64}
    (hp : σc.own p ∨ (d.dmem.get? p).isNone) : Prov c p := by
  rcases hp with hp | hp
  · rcases h.frame.2.2.2.2.1 p hp with h' | h' | h' | h'
    · exact .inl h'
    · exact .inr (.inl h')
    · exact .inr (.inr (.inl h'))
    · exact .inr (.inr (.inr h'))
  · rcases h.frame.1.rel.isNoneRt hp with (h' | h') | h'
    · exact .inl h'
    · exact .inr (.inr h')
    · exact .inr (.inl h')

omit [Kraken.Labels] in
/-- What the run releases it may hand out. -/
theorem prov_of_rel {p : BitVec 64} : RelC c p → Prov c p := fun h ↦ h.elim .inl fun h ↦ .inr (.inr h)

omit [Kraken.Labels] in
/-- What the run may hand out it may release, or it was unmapped at the entry. -/
theorem rel_of_prov {p : BitVec 64} (h : Prov c p) : RelC c p ∨ Unm c.m0 p :=
  h.elim (fun h ↦ .inl (.inl h)) fun h ↦ h.elim .inr fun h ↦ .inl (.inr h)

/-- Memory the run may not hand out stays data memory. -/
theorem RunT.mapped (h : RunT c lines bl sp' pf' pv σc d) {p : BitVec 64} (hp : ¬Prov c p)
    (hm : (c.m0.dmem.get? p).isSome) : (d.dmem.get? p).isSome :=
  h.frame.1 p (fun h' ↦ hp (prov_of_rel h')) hm

/-- The call's stack stays data memory. -/
theorem RunT.stackMapped (he : Entry c) (h : RunT c lines bl sp' pf' pv σc d) {p : BitVec 64}
    (hp : scratchRet c.m0 c.n p) : (d.dmem.get? p).isSome :=
  h.mapped (fun h' ↦ he.prov_off h' hp) (he.stack_mapped hp)

/-- **The run across a stretch that changes no byte.** -/
theorem RunT.same (h : RunT c lines bl sp' pf' pv σc d) (hk : Kept d.dmem d'.dmem)
    (hag : ∀ p, d'.dmem.get? p = d.dmem.get? p) : RunT c lines bl sp' pf' pv σc d' := by
  have hrt : RtAt c.rt σc d.dmem := h.frame.rtAt
  have f2 : ProverX64V3Clmul.KeccakGkr.Frame c.rt σc σc (fun _ ↦ False) (fun _ ↦ False) d d' :=
    Frame.of_same hrt hk (fun p _ ↦ hag p) (fun _ h ↦ h.elim) fun _ _ _ _ h ↦ h
  have hsh : ∀ q, c.X.Shared lines d'.dmem q ↔ c.X.Shared lines d.dmem q :=
    Disp.shared_congr fun _ q _ ↦ hag q
  refine ⟨(h.frame.trans f2).mono (fun _ h ↦ h.elim id False.elim)
      (fun _ h ↦ h.elim id False.elim), h.keep, h.blocks,
    fun b hb p hp ↦ by rw [hsh]; exact h.blOff b hb p hp,
    h.disp.of_kept hk fun q _ ↦ hag q,
    h.linesFrom, fun q hq ↦ by rw [hsh]; exact h.stackX q hq,
    psAt_keep h.ps (W := fun _ ↦ False) (fun p _ ↦ hag p) (fun _ h ↦ h.elim) (psAt_live h.ps),
    h.pvFrom, fun hT ↦ started_trans (h.started hT) (.of_eq fun q _ ↦ hag q)⟩

/-- **The run across writes on the stack** (the function's own, a call's return address). -/
theorem RunT.stackWrite (he : Entry c) (h : RunT c lines bl sp' pf' pv σc d)
    (hk : Kept d.dmem d'.dmem) {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ p, W p → scratchRet c.m0 c.n p) : RunT c lines bl sp' pf' pv σc d' := by
  have hrt : RtAt c.rt σc d.dmem := h.frame.rtAt
  have f2 : ProverX64V3Clmul.KeccakGkr.Frame c.rt σc σc W (fun _ ↦ False) d d' :=
    Frame.of_same hrt hk hs (fun p hp ho ↦ he.prov_off (h.born (.inl ho)) (hW p hp))
      fun l hl i hi hp ↦ he.rt.2.2.2.2.2 l hl i hi (hW _ hp)
  have hla := h.frame.2.2.1
  have hsh : ∀ q, c.X.Shared lines d'.dmem q ↔ c.X.Shared lines d.dmem q :=
    Disp.shared_congr fun hT q hq ↦ hs q fun hw ↦
      h.stackX q (.inl (hW q hw)) (Disp.shared_of_array hT hq)
  refine ⟨(h.frame.trans f2).mono (fun p hp ↦ hp.elim id fun hw ↦ .inl (.inl (hW p hw)))
      (fun _ h ↦ h.elim id False.elim), h.keep, h.blocks,
    fun b hb p hp ↦ by rw [hsh]; exact h.blOff b hb p hp,
    h.disp.of_kept hk fun q hq ↦ hs q fun hw ↦ h.stackX q (.inl (hW q hw)) hq,
    h.linesFrom, fun q hq ↦ by rw [hsh]; exact h.stackX q hq,
    psAt_keep h.ps hs (fun p hp ↦ ⟨fun hin ↦ (he.psBytes_off (.inl hin)).1 (hW p hp),
      fun hin ↦ ?_⟩) (psAt_live h.ps), h.pvFrom,
    fun hT ↦ started_trans (h.started hT) (.of_eq fun q hq ↦ hs q fun hw ↦ h.stackX q (.inl (hW q hw))
      (Disp.shared_of_array hT hq))⟩
  rcases hT_blocks hin with h' | h'
  · exact he.prov_off (h.pvFrom p h') (hW p hp)
  · exact (he.psBytes_off (.inr h')).1 (hW p hp)

/-- **The runtime's precondition at a call from the frame** (RSP `2000` below the entry's). -/
theorem RunT.rtPre (he : Entry c) (h : RunT c lines bl sp' pf' pv σc d)
    (hr : rspOf d = rspOf c.m0 - BitVec.ofNat 64 2000) : RtPre c.rt c.S σc d :=
  RtPre.at_frame (j := 2000) he.rt h.frame
    (fun _ hp ↦ hp.elim (fun h ↦ (he.oldLine_off h).1) fun h ↦ (he.psBytes_off (proofB_ps h)).1) hr

/-- **`free` of one of the run's blocks** `b`, called from `d` (RSP `2000` below the entry's): the
run without it, where the run's blocks are of positive size and apart. -/
theorem RunT.free (he : Entry c) {b : Region} (h : RunT c lines (b :: bl) sp' pf' pv σc d)
    (hr : rspOf d = rspOf c.m0 - BitVec.ofNat 64 2000) (hpos : ∀ q ∈ b :: bl, 0 < q.2)
    (hdisj : (b :: bl).Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2) {σ2 : RtState}
    (hpost : RtPostFree c.rt c.S σc σ2 (InRange b.1 b.2) d d') (hl : σ2.live = σc.live.erase b) :
    RunT c lines bl sp' pf' pv σ2 d' := by
  have hb := h.blocks b List.mem_cons_self
  have hboff := h.blOff b List.mem_cons_self
  have hf := Frame.of_postRel hpost fun _ h ↦ h
  have hla := h.frame.2.2.1
  have hmem : ∀ q ∈ σc.live, q ≠ b → q ∈ σ2.live := fun q hq hne ↦ by
    rw [hl]; exact (List.mem_erase_of_ne hne).mpr hq
  -- A block whose first byte is none of `b`'s is not `b`.
  have hneb : ∀ q : Region, 0 < q.2 → ¬InRange b.1 b.2 q.1 → q ≠ b := fun q hq hn he' ↦
    hn (he' ▸ inRange_first hq)
  have hnS : ∀ q, (σc.own q ∨ scratch d c.S q ∨ InRange b.1 b.2 q ∨ (d.dmem.get? q).isNone) →
      ¬c.X.Shared lines d.dmem q := fun q hq hs ↦ by
    rcases hq with hq | hq | hq | hq
    · exact (h.disp.own q hs).1 hq
    · exact h.stackX q (.inl (he.scratch_call hr hq)) hs
    · exact (hboff q hq).1 hs
    · exact not_isNone_of_isSome (h.disp.mapped q hs) hq
  have hsame := hf.2.2.2.1
  have hsh : ∀ q, c.X.Shared lines d'.dmem q ↔ c.X.Shared lines d.dmem q :=
    Disp.shared_congr fun hT q hq ↦ hsame q fun hc ↦ hnS q hc (Disp.shared_of_array hT hq)
  -- The transcript's bytes and blocks: none the call changes.
  have hpsW : ∀ p, (σc.own p ∨ scratch d c.S p ∨ InRange b.1 b.2 p ∨ (d.dmem.get? p).isNone) →
      ¬InRange (reg c.m0 .rdx) psSize p ∧ ¬InRegions (hT c pv).blocks p := fun p hp ↦ by
    refine ⟨fun hin ↦ ?_, fun hin ↦ ?_⟩
    · rcases hp with hp | hp | hp | hp
      · exact he.ps_not_prov hin (h.born (.inl hp))
      · exact (he.psBytes_off (.inl hin)).1 (he.scratch_call hr hp)
      · exact (hboff p hp).2.1 hin
      · exact he.ps_not_prov hin (h.born (.inr hp))
    · obtain ⟨q, hq, hqin⟩ := hin
      have hql := psAt_live h.ps q hq
      rcases hp with hp | hp | hp | hp
      · exact live_not_own hla hql hqin hp
      · rcases hT_blocks ⟨q, hq, hqin⟩ with h' | h'
        · exact he.prov_off (h.pvFrom p h') (he.scratch_call hr hp)
        · exact (he.psBytes_off (.inr h')).1 (he.scratch_call hr hp)
      · exact (hboff p hp).2.2 ⟨q, hq, hqin⟩
      · exact not_isNone_of_isSome (live_mapped hla hql hqin) hp
  refine ⟨Frame.drop_gift ((h.frame.trans hf).mono
      (fun p hp ↦ hp.elim id fun hs ↦ .inl (.inl (he.scratch_call hr hs))) fun _ h ↦ h)
      (fun p hp ↦ ?_), fun q hq hpos' hpf hnl ↦ ?_, fun q hq ↦ ?_,
    fun q hq p hp ↦ by rw [hsh]; exact h.blOff q (.tail _ hq) p hp,
    h.disp.of_run hf (fun q hq ↦ hsame q fun hc ↦ hnS q hc hq) (fun q hq ↦ (hboff q hq).1) (fun i hi hpos' ↦ ?_)
      fun q hq ↦ .inl (by rw [hl] at hq; exact List.mem_of_mem_erase hq),
    h.linesFrom, fun q hq ↦ by rw [hsh]; exact h.stackX q hq,
    psAt_keep h.ps hsame (fun p hp ↦ hpsW p hp) fun q hq ↦ ?_, h.pvFrom,
    fun hT ↦ started_trans (h.started hT) (.of_eq fun q hq ↦ hsame q fun hc ↦ hnS q hc (Disp.shared_of_array hT hq))⟩
  · -- `b`'s bytes, given back, were the runtime's, unmapped or given at the entry.
    rcases hb.2 p hp with h' | h' | h' | h'
    · exact .inl h'
    · exact .inr (.inl h')
    · exact .inr (.inr (.inl h'))
    · exact .inr (.inr (.inr h'))
  · refine hmem q (h.keep q hq hpos' hpf hnl) (hneb q hpos' fun hin ↦ ?_)
    exact he.live_not_prov hq hpos' hpf hnl (hb.2 _ hin)
  · have hq' := (h.blocks q (.tail _ hq))
    refine ⟨hmem q hq'.1 fun he' ↦ ?_, hq'.2⟩
    have hap := (List.pairwise_cons.mp hdisj).1 q hq
    rw [he'] at hap
    exact not_apart_self (hpos b List.mem_cons_self) hap
  · refine hmem _ ((h.disp.tls i hi).2.1 hpos') fun he' ↦ ?_
    have h0 := inRange_first (hpos b List.mem_cons_self)
    exact (hboff b.1 h0).1 (.inl (.inr (.inr ⟨i, hi, by rw [he']; exact h0⟩)))
  · have hql := psAt_live h.ps q hq
    have hqp : 0 < q.2 := by
      rcases List.mem_append.mp hq with hq | hq
      · rcases List.mem_append.mp hq with hq | hq
        · exact vecBlock_pos (by decide) hq
        · exact vecBlock_pos (by decide) hq
      · obtain ⟨s, -, hs⟩ := List.mem_flatMap.mp hq
        exact vecBlock_pos (by decide) hs
    exact hmem q hql (hneb q hqp fun hin ↦ (hboff _ hin).2.2 ⟨q, hq, inRange_first hqp⟩)

end

end ProverX64V3Clmul.KeccakGkr.Prove
