module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.Seams

/-!
# `Witness::prove`'s run across a `free` of one of its blocks (x86-64)

`RunAt.free`: `free(b)` of a block `b` of the run, called from the frame (RSP `2000` below the
entry's), leaves the run without `b`, where the run's blocks are of positive size and apart. As
`RunT.free` (`TailRun`), before the transcript's proof grew. `MidRun.free` is the same for the
seams' `MidRun`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier LeanVM.Protocol.Compile
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt)

public section

variable [Kraken.Labels] {c : Call} {lines : Nat → BitVec 64 × Nat}
  {bl : List Region} {sp' : Sponge} {σc : RtState} {d d' : MachineData}

/-- **`free` of one of the run's blocks** `b`, called from `d` (RSP `2000` below the entry's): the
run without it, where the run's blocks are of positive size and apart. -/
theorem RunAt.free (he : Entry c) {b : Region} (h : RunAt c lines (b :: bl) sp' σc d)
    (hr : rspOf d = rspOf c.m0 - BitVec.ofNat 64 2000) (hpos : ∀ q ∈ b :: bl, 0 < q.2)
    (hdisj : (b :: bl).Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2) {σ2 : RtState}
    (hpost : RtPostFree c.rt c.S σc σ2 (InRange b.1 b.2) d d') (hl : σ2.live = σc.live.erase b) :
    RunAt c lines bl sp' σ2 d' := by
  have hb := h.blocks b List.mem_cons_self
  have hboff := h.blOff b List.mem_cons_self
  have hf := ProverX64V3Clmul.KeccakGkr.Frame.of_postRel hpost fun _ h ↦ h
  have hmem : ∀ q ∈ σc.live, q ≠ b → q ∈ σ2.live := fun q hq hne ↦ by
    rw [hl]; exact (List.mem_erase_of_ne hne).mpr hq
  have hb0 : 0 < b.2 := hpos b List.mem_cons_self
  -- A block whose first byte is none of `b`'s is not `b`.
  have hneb : ∀ q : Region, 0 < q.2 → ¬InRange b.1 b.2 q.1 → q ≠ b := fun q hq hn he' ↦
    hn (he' ▸ inRange_first hq)
  refine h.call he hf (fun p hp ↦ .inl (he.scratch_call hr hp))
    (fun p hp ↦ ⟨hb.2 p hp, (hboff p hp).1⟩) (fun q hq ↦ ?_)
    (fun q hq ↦ .inl (by rw [hl] at hq; exact List.mem_of_mem_erase hq)) (fun q hq ↦ ?_)
    (h.ps_call he hf (fun p hp hps ↦ (he.psBytes_off hps).1 (he.scratch_call hr hp))
      (fun p hp ↦ (hboff p hp).2) fun q hq ↦ hmem q (h.psLive he q hq)
        (hneb q (psBlocks_pos hq) fun hin ↦ (hboff _ hin).2
          (.inr ⟨q, hq, inRange_first (psBlocks_pos hq)⟩)))
  · by_cases hqb : q = b
    · subst hqb
      exact .inr ⟨Nat.pos_iff_ne_zero.mp hb0, fun p hp ↦ ⟨hp, hb.2 p hp⟩⟩
    · exact .inl (hmem q hq hqb)
  · have hq' := h.blocks q (.tail _ hq)
    have hap : Apart b.1 b.2 q.1 q.2 := List.rel_of_pairwise_cons hdisj hq
    refine ⟨hmem q hq'.1 fun he' ↦ ?_, fun p hp ↦ ⟨hq'.2 p hp, h.blOff q (.tail _ hq) p hp⟩⟩
    subst he'
    unfold Apart at hap
    omega

/-- **`free` of one of the run's blocks**, for `MidRun`. -/
theorem MidRun.free (he : Entry c) {b : Region} (h : MidRun c (b :: bl) d)
    (hr : rspOf d = rspOf c.m0 - BitVec.ofNat 64 2000) {σc σ2 : RtState}
    (hrun : RunAt c lines (b :: bl) (sp1 c) σc d)
    (hpost : RtPostFree c.rt c.S σc σ2 (InRange b.1 b.2) d d') (hl : σ2.live = σc.live.erase b) :
    MidRun c bl d' :=
  ⟨⟨lines, σ2, hrun.free he hr h.2.1 h.2.2 hpost hl⟩, fun q hq ↦ h.2.1 q (.tail _ hq),
    (List.pairwise_cons.mp h.2.2).2⟩

end

end ProverX64V3Clmul.KeccakGkr.Prove
