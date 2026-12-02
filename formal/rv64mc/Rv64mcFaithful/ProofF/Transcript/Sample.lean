/-
  Rv64mcFaithful.ProofF.Transcript.Sample

  **`verifier::transcript::Transcript::sample` keeps its contract** (`SampleC`, `Shared/Contracts/Transcript.lean`)
  on any program holding its faithful template (19 instructions at `0x80011084`, a frame of 16 bytes), from
  `Sponge::duplex`'s (`DuplexC`). The ground challenge's tag is cleared on both paths; with a ground challenge it is
  returned, without one the sponge is permuted and its first two lanes returned. The legacy `Proof/Transcript/Sample`'s
  Env-free lemmas (`ground_tag`, `sample_some`, `sample_none`, `with_none`, `challenge_at`) and `SpongeAt.clearGround`
  are reused.

  ## Main results

  * `total`
-/

import Rv64mcFaithful.ProofF.Shared.Contracts.Transcript
import Rv64mc.GenF.Tmpl.Verifier.Transcript.Transcript.Sample
import Rv64mc.Proof.Transcript.Sample
import Rv64mc.Proof.Transcript.SpongeMem
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Transcript.Sample

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.Spec.Transcript (SpongeAt)
open Rv64mc.Proof.Transcript.Sample (ground_tag sample_none sample_some with_none challenge_at)
open Rv64mc.ProofF.Shared (DuplexC SampleC DstOk)
open Rv64mc.GenF.Verifier.Transcript.Transcript.Sample (Link tmpl)

set_option rv_sym.heap true in
/-- **`Transcript::sample` keeps its contract**, with `16` bytes of frame above `duplex`'s need. -/
theorem total {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {needD need : Nat} (hdup : DuplexC env p L.duplex.idx needD) (hneed : 16 + needD ≤ need) :
    SampleC env p i need := by
  intro r Q ret top rest regs m hpre hstop hk
  obtain ⟨⟨⟨h1, h2⟩, hstk, hst, ⟨hs, hdst⟩, hal⟩, hW⟩ := hpre
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hsa := hs.aligned
  simp only [Layouts.Sponge.byteAlign] at hsa
  rw [h2] at hdst
  have hA : (top.toNat ≤ (regs .x10).toNat ∨ (regs .x10).toNat + 328 ≤ env.stackLimit.toNat) ∧
      (regs .x10).toNat + 328 ≤ 0xc0000000 ∧ (top.toNat ≤ (regs .x10).toNat ∨
      (0x10000000 ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 328 ≤ 0x78000000 ∧
        (regs .x10).toNat + 328 ≤ env.staticLo.toNat)) := by
    have := env.layout
    unfold DstOk at hdst
    simp only [GenF.Layouts.Sponge.byteSize] at hdst
    omega
  have hD16 : DstOk env (top + 18446744073709551600#64) (regs .x10) GenF.Layouts.Sponge.byteSize := by
    have e16 : (top + 18446744073709551600#64).toNat = top.toNat - 16 :=
      Proof.Transcript.slot_toNat (by decide) (by omega) (by decide)
    unfold DstOk at hdst ⊢
    rw [e16]
    omega
  clear hwf hdst
  have hR : regs .x1 = ret ∧ regs .x2 = top := ⟨h1, h2⟩
  rv_introT hR
  have e8 : (top + 18446744073709551608#64).toNat = top.toNat - 8 :=
    Proof.Transcript.slot_toNat (by decide) (by omega) (by decide)
  have e16 : (top + 18446744073709551600#64).toNat = top.toNat - 16 :=
    Proof.Transcript.slot_toNat (by decide) (by omega) (by decide)
  have hM0 : ∀ b : Word, (top.toNat ≤ b.toNat ∨ b.toNat < top.toNat - 16) →
      ((m.setMem (top + 18446744073709551608#64) ret).setMem (top + 18446744073709551600#64) (regs .x8)).getMem b =
        m.getMem b := fun b hb => by
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  have hS0 : SpongeAt ((m.setMem (top + 18446744073709551608#64) ret).setMem (top + 18446744073709551600#64)
      (regs .x8)) (regs .x10) r :=
    hs.keep (by simp only [Layouts.Sponge.byteSize]; omega) fun b hb => hM0 b (by
      unfold InRange at hb; simp only [Layouts.Sponge.byteSize] at hb; omega)
  have hx10 := hM0 (regs .x10) (by omega)
  rv_symTH hp with [hL] using [hdup r]
  -- a ground challenge: taken
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rcases ground_tag hs with ⟨h0, -⟩ | ⟨e, -, hg, he0, -⟩
    · exact absurd h0 hc
    · rw [sample_some hg]; exact he0
  · rcases ground_tag hs with ⟨h0, -⟩ | ⟨e, -, hg, -, he1⟩
    · exact absurd h0 hc
    · rw [sample_some hg]; exact he1
  · rcases ground_tag hs with ⟨h0, -⟩ | ⟨e, -, hg, -, -⟩
    · exact absurd h0 hc
    · rw [sample_some hg]; exact hS0.clearGround (by omega)
  -- none: permuted, lanes `0` and `1`
  · rcases ground_tag hs with ⟨-, hg⟩ | ⟨e, h1, -⟩
    · rw [← with_none hg]; exact hS0.clearGround (by omega)
    · exact absurd hc h1
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro a ha
    simp only [StackW, GenF.Layouts.Sponge.byteSize, h2, e16, not_or, not_and, not_lt] at ha hret1_14
    rw [hret1_14 a ⟨fun h => by omega, fun h => by omega⟩,
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), hM0 a (by omega)]
  all_goals
    rcases ground_tag hs with ⟨-, hg⟩ | ⟨e, h1, -⟩
    rotate_left
    · exact absurd hc h1
  · rw [sample_none hg]; exact (challenge_at hret1_16).1
  · rw [sample_none hg]; exact (challenge_at hret1_16).2
  · rw [sample_none hg]; exact hret1_16

end Rv64mc.ProofF.Transcript.Sample

/-- info: 'Rv64mc.ProofF.Transcript.Sample.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Transcript.Sample.total
