/-
  Rv64mc.Proof.Transcript.NextScalarsP.Model

  The Model's side of `next_scalars`' partial proof: `Model.TM.nextScalars` unfolded one scalar at a time against
  the code's loop, with the scalars read so far `xs` prepended to what is left (`ext`); the transcript states the loop
  passes through differ from the entry's only in the sponge and the stream offset (`Like`); and a transcript in a
  caller's frame read back through a frame that writes at most the slot, the sponge and the stream offset
  (`tr_frame`, as `TranscriptAt.through` but for the stream offset too).

  ## Main definitions

  * `ext`, `Like`

  ## Main results

  * `ext_zero`, `ext_nil`, `ext_step`, `ext_fail`, `like_refl`, `like_step`, `tr_frame`
-/

import Rv64mc.Spec.Transcript.NextScalars
import Rv64mc.Proof.Transcript.Common

namespace Rv64mc.Proof.Transcript.NextScalarsP

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript

/-- The run of the scalars left, the scalars `xs` already read prepended. -/
def ext (xs : List E) (r : Option (List E × Model.TState)) : Option (List E × Model.TState) :=
  r.map fun q => (xs ++ q.1, q.2)

theorem ext_zero (xs : List E) (t : Model.TState) : ext xs ((Model.TM.nextScalars 0).run t) = some (xs, t) := by
  simp [ext, Model.TM.nextScalars, StateT.run, Pure.pure, StateT.pure]

theorem ext_nil (r : Option (List E × Model.TState)) : ext [] r = r := by
  cases r <;> simp [ext]

theorem run_succ (n : Nat) (t : Model.TState) : (Model.TM.nextScalars (n + 1)).run t =
    match Model.TM.nextScalar.run t with
    | none => none
    | some (x, t') => ((Model.TM.nextScalars n).run t').map fun q => (x :: q.1, q.2) := by
  simp only [Model.TM.nextScalars, StateT.run_bind]
  cases h1 : Model.TM.nextScalar.run t with
  | none => rfl
  | some p =>
    obtain ⟨x, t'⟩ := p
    simp only [Option.bind_eq_bind, Option.bind_some]
    cases (Model.TM.nextScalars n).run t' with
    | none => simp [StateT.run]
    | some q => simp [StateT.run, Pure.pure, StateT.pure]

theorem ext_step {xs : List E} {n : Nat} {t t' : Model.TState} {x : E}
    (h : Model.TM.nextScalar.run t = some (x, t')) :
    ext xs ((Model.TM.nextScalars (n + 1)).run t) = ext (xs ++ [x]) ((Model.TM.nextScalars n).run t') := by
  rw [run_succ, h]
  cases h2 : (Model.TM.nextScalars n).run t' <;> simp [ext, h2]

theorem ext_fail {xs : List E} {n : Nat} {t : Model.TState} (h : Model.TM.nextScalar.run t = none) :
    ext xs ((Model.TM.nextScalars (n + 1)).run t) = none := by
  rw [run_succ, h]; rfl

/-- **`t` differs from `t0` only in its sponge and stream offset.** -/
def Like (t0 t : Model.TState) : Prop := t = { t0 with sponge := t.sponge, streamOffset := t.streamOffset }

theorem like_refl (t0 : Model.TState) : Like t0 t0 := rfl

theorem like_step {t0 t t' : Model.TState} {x : E} (hl : Like t0 t) (h : Model.TM.nextScalar.run t = some (x, t')) :
    Like t0 t' := by
  obtain ⟨s, -, -, rfl⟩ := Model.nextScalar_some h
  rw [hl]; rfl

theorem like_proof {t0 t : Model.TState} (hl : Like t0 t) : t.proof = t0.proof := by rw [hl]

variable {env : Env}

/-- **A transcript in a caller's frame through a frame writing at most the slot, the sponge and the stream
    offset**, the sponge and the stream offset the new state's, which differs from the entry's only there. -/
theorem tr_frame {m M : MachineState} {top : Word} {regs : Reg → Word} {t0 t : Model.TState}
    (ht : TranscriptAt env m (regs .x11) t0) (hl : Like t0 t)
    (hF : env.Frame top (NextScalar.Out Layouts.ResultVecE.byteSize regs m) m M)
    (hs : SpongeAt M (regs .x11 + BitVec.ofNat 64 Layouts.Transcript.sponge) t.sponge)
    (ho : M.getMem (regs .x11 + BitVec.ofNat 64 Layouts.Transcript.stream_offset) = BitVec.ofNat 64 t.streamOffset)
    (hle : t.streamOffset ≤ t.proof.stream.length)
    (hT : InFrame top (regs .x11) Layouts.Transcript.byteSize) (hS : top.toNat ≤ (regs .x10).toNat)
    (hq : ProofSafe env m top (regs .x11))
    (hST : Apart (regs .x10) Layouts.ResultVecE.byteSize (regs .x11) Layouts.Transcript.byteSize)
    (hSP : Apart (regs .x10) Layouts.ResultVecE.byteSize (proofAddr m (regs .x11)) Layouts.Proof.byteSize)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hlim : env.stackLimit.toNat ≤ top.toNat) :
    TranscriptAt env M (regs .x11) t := by
  have hlay := env.layout
  obtain ⟨hTt, hTl⟩ := hT
  unfold Apart at hST hSP
  unfold ProofSafe proofAddr at hq
  unfold proofAddr at hSP
  simp only [Layouts.Transcript.byteSize, Layouts.ResultVecE.byteSize, Layouts.Proof.byteSize,
    Layouts.Transcript.proof] at hTl hST hSP hq
  have hk' : ∀ k, 328 ≤ k → k < 360 → k ≠ 336 →
      M.getMem (regs .x11 + BitVec.ofNat 64 k) = m.getMem (regs .x11 + BitVec.ofNat 64 k) := fun k h1 h2 h3 =>
    hF.getMem_above hlim (by rw [toNat_add_ofNat (by omega)]; omega) fun h => by
      simp only [NextScalar.Out, InRange, Layouts.ResultVecE.byteSize, Layouts.Sponge.byteSize,
        Layouts.Transcript.stream_offset] at h
      rcases h with h | h | h
      · rw [toNat_add_ofNat (by omega)] at h; omega
      · rw [toNat_add_ofNat (by omega)] at h; omega
      · have := congrArg BitVec.toNat h
        rw [toNat_add_ofNat (by omega), toNat_add_ofNat (by omega)] at this; omega
  have hheap : HeapKept env m M := HeapKept.of_frame hF hnx fun b hb => by
    simp only [NextScalar.Out, InRange, Layouts.ResultVecE.byteSize, Layouts.Sponge.byteSize,
      Layouts.Transcript.stream_offset] at hb
    rcases hb with hb | hb | hb
    · omega
    · omega
    · rw [hb, toNat_add_ofNat (by omega)]; omega
  have hpf := like_proof hl
  obtain ⟨-, hb2, -, hp, hap, -, h2, h3⟩ := ht
  simp only [Layouts.Transcript.proof, Layouts.Transcript.opening_offset, Layouts.Transcript.checked] at hp hap h2 h3
  have e328 := hk' 328 (by decide) (by decide) (by decide)
  rw [hl] at hs ho hle ⊢
  refine ⟨hle, hb2, hs, ?_, ?_, ho, by rw [hk' 344 (by decide) (by decide) (by decide)]; exact h2, ?_⟩
  · simp only [Layouts.Transcript.proof]
    rw [e328]
    refine hp.keep hheap fun b hb => ?_
    simp only [Layouts.Proof.byteSize, InRange] at hb
    unfold Apart at hap; simp only [Layouts.Proof.byteSize, Layouts.Transcript.byteSize] at hap
    rcases hq with hq | hq
    · unfold Env.Live at hq; exact hheap.2 b (by omega)
    · refine hF.getMem_above hlim (by omega) fun h => ?_
      simp only [NextScalar.Out, InRange, Layouts.ResultVecE.byteSize, Layouts.Sponge.byteSize,
        Layouts.Transcript.stream_offset] at h
      rcases h with h | h | h
      · omega
      · omega
      · rw [h, toNat_add_ofNat (by omega)] at hb; omega
  · simp only [Layouts.Transcript.proof]; rw [e328]; exact hap
  · simp only [Layouts.Transcript.checked]
    rw [getByte_congr]; exact h3
    have h352 : (regs .x11 + 352#64).toNat = (regs .x11).toNat + 352 := toNat_add_ofNat (by omega)
    have ha' : alignToDword (regs .x11 + 352#64) =
        regs .x11 + BitVec.ofNat 64 (352 - ((regs .x11).toNat + 352) % 8) := by
      apply BitVec.eq_of_toNat_eq; rw [toNat_alignToDword, h352, toNat_add_ofNat (by omega)]; omega
    rw [ha']
    exact hk' _ (by omega) (by omega) (by omega)

end Rv64mc.Proof.Transcript.NextScalarsP
