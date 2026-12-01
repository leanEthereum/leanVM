/-
  Rv64mcFaithful.ProofF.RingSwitch.Step

  What the challenges' steps share: `Kept` and `HeapS` carried across a `duplex` call (its stack and the transcript)
  and the stores into the challenges' buffer and the transcript's pending word (`step_keep`).

  ## Main results

  * `step_keep`
-/

import Rv64mcFaithful.ProofF.RingSwitch.Alloc0

namespace Rv64mc.ProofF.RingSwitch

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap

/-- **`Kept` and `HeapS` across a step**: a frame writing the stack below `top`, the transcript and the buffer
`P`, with the transcript well formed after it. -/
theorem step_keep {env : EnvH} {Tr : Word → MachineState → Prop} {live own : List Hole} {τ : Nat}
    {ret : Word} {regs : Reg → Word} {m M X : MachineState} {P : Word}
    (hlim : env.stackLimit.toNat + 656 ≤ (regs .x2).toNat) (hT : (regs .x2).toNat ≤ (regs .x14).toNat)
    (hK : Kept env Tr live own ret (regs .x2) regs m M) (hH : HeapS env live own τ P M)
    (hX : FrameW (fun a => StackW env (regs .x2 + 18446744073709550960#64) (TrOut (regs .x14)) a ∨
      (P.toNat ≤ a.toNat ∧ a.toNat < P.toNat + 256)) M X)
    (hc : X.code = m.code) (hs : env.Static X) (hTX : Tr (regs .x14) X) :
    Kept env Tr live own ret (regs .x2) regs m X ∧ HeapS env live own τ P X := by
  obtain ⟨hS, hF, -, -, -⟩ := hK
  obtain ⟨h1, hA, ho, hhi, hPR, hfr, hPb, hPt, hP8⟩ := hH
  have e : (regs .x2 + 18446744073709550960#64).toNat = (regs .x2).toNat - 656 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hst := env.stat_le_stack
  have hly := env.layout
  have hok := env.alloc_ok.2.2.1
  have hdS := fresh_disj hA.1.2.2.1
  refine ⟨⟨saved_frame hS hX fun c hc' hw => ?_, hF.trans hX fun a ha => ?_, hs, hc, hTX⟩,
    ⟨h1, allocAt_keep' hA hX fun a ha => ⟨?_, fun g hg hgm => ?_⟩, ho, hhi, hPR, hfr, hPb, hPt, hP8⟩⟩
  · have := slot_toNat (top := regs .x2) (by omega) hc'
    rcases hw with (h | h) | h
    · rw [e] at h; omega
    · unfold TrOut at h; omega
    · omega
  · rcases ha with (h | h) | h
    · rw [e] at h; exact HeapW.stack h.1 (by omega)
    · exact HeapW.out (.inr h)
    · exact HeapW.free (by omega) (by omega) fun b hb hm => (hdS b hb).not_mem
        (by simp only [Hole.Mem, Hole.stop]; omega) hm
  · rcases ha with (h | h) | h
    · rw [e] at h; omega
    · unfold TrOut at h; omega
    · omega
  · have hk := hA.1.2.2.1.hole g hg
    rw [hA.1.1, hA.1.2.1] at hk
    simp only [Hole.Mem, Hole.stop] at hgm hk
    rcases ha with (h | h) | h
    · rw [e] at h; omega
    · unfold TrOut at h; omega
    · exact (Canon.hole_live hA.1.2.2.1 hg (List.mem_cons_self ..)).not_mem (by
        simp only [Hole.Mem, Hole.stop]; omega) (by simp only [Hole.Mem, Hole.stop]; omega)

end Rv64mc.ProofF.RingSwitch

/-- info: 'Rv64mc.ProofF.RingSwitch.step_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.RingSwitch.step_keep
