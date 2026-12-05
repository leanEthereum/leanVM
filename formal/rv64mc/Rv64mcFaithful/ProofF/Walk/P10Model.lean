/-
  Rv64mcFaithful.ProofF.Walk.P10Model

  **The Model's facts part P10 reads** (labels 908 to 997, 1033 to 1052): `walkFail` past step 6 is its tail
  (`RunK.walkFail_tail10`); step 7's `none` (`ring_switch`'s `none`, or `committed(QKECCAK)`'s) ends the run with no
  `walkFail` disjunct (`RunK.errFin_ring10`, `RunK.errFin_q10`); the record past step 7 (`RunK.runR10`), and
  `extend_desugared`'s and `verify_stacked_opening`'s `Fail` as `walkFail` disjuncts past it (`RunR.walkFail_ext10`,
  `RunR.walkFail_vso10`).

  ## Main definitions

  * `V.r10`, `tail10`

  ## Main results

  * `RunK.walkFail_tail10`, `RunK.errFin_ring10`, `run_ofOption_none10`, `RunK.errFin_q10`, `RunK.r10`, `RunK.runR10`,
    `RunR.walkFail_ext10`, `RunR.walkFail_vso10`
  * `RunR.walkFail_of10`
-/

import Rv64mcFaithful.ProofF.Walk.P9Model

namespace Rv64mc.ProofF.Walk.Cut

open RiscvZkvm.Rv64 LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Rv64mc.ProofF.Shared
  Rv64mc.ProofF.Walk Rv64mc.ProofF.Shared.Contracts
open Rv64mc.Heap.Llff
open Rv64mc.ProofF.Bus.VerifyBusBalance (Then)
open Rv64mc.ProofF.Whir.StackedOpening (vsoFail)

variable {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {v : V}

/-- **`walkFail`'s tail past step 6**: `ring_switch`'s panic, or past it `QKECCAK`'s placement with
`extend_desugared`'s or `verify_stacked_opening`'s. -/
def tail10 (v : V) : Prop :=
  grindFail 13 v.t7 ∨ Then (Model.ringSwitchRust v.ko.inputs.1 v.ko.inputs.2) v.t7 fun rs t8 =>
    ∃ q, v.l.committed 4 = some q ∧
      (ExtendClaimsFail v.claims v.l ∨
        vsoFail t8 v.root (stackClaimsOf v.l q rs.2 rs.1 v.claims v.ood.1 v.ood.2) (vsoRegs v.l.stackLog v.rate))

/-- **`walkFail` past step 6 is its tail.** -/
theorem RunK.walkFail_tail10 (h : RunK bc pi pf v) (hw : walkFail bc pi pf) : tail10 v := by
  have hb := h.p.c.g.b
  have htp := h.p.c.tablePhase_eq
  rcases hw with h1 | ⟨a, t1, h2, h3⟩
  · exact absurd h1 hb.a.ns8F
  rw [hb.a.ann_eq] at h2
  simp only [Option.some.injEq, Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  rcases h3 with h3 | ⟨r', t2', h4, h5⟩
  · exact absurd h3 hb.ns2F
  have e := h4.symm.trans hb.commit
  simp only [Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  rcases h5 with h5 | ⟨o', t3', h6, h7⟩
  · exact absurd h5 hb.oodF
  have e := h6.symm.trans hb.ood
  simp only [Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  rcases h7 with h7 | ⟨b', t4', h8, h9⟩
  · exact absurd h7 hb.vbbF
  have e := h8.symm.trans hb.vbb
  simp only [Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  rcases h9 with h9 | ⟨evs', t5', h10, h11⟩
  · exact absurd h9 h.p.c.not_tp8
  have e := h10.symm.trans htp
  simp only [Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  rcases h11 with h11 | ⟨pcs', t6', h12, h13⟩
  · exact absurd h11 (fun ⟨_, _, _, m0, hm, h0⟩ => by rw [h.p.m0] at hm; cases hm; have := h.p.vars; omega)
  have e := h12.symm.trans h.p.pub
  simp only [Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  rcases h13 with h13 | ⟨ko', t7', h14, h15⟩
  · exact absurd h13 h.kF
  have e := h14.symm.trans h.keccak
  simp only [Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  exact h15

/-- **Step 7's `none` from `ring_switch`**, past step 6 and its `¬ Fail`: the Model's `none` and no `walkFail`
disjunct. -/
theorem RunK.errFin_ring10 (h : RunK bc pi pf v) (hF : ¬ grindFail 13 v.t7)
    (hn : (Model.ringSwitchRust v.ko.inputs.1 v.ko.inputs.2).run v.t7 = none) :
    Model.verifyExecutionRust bc pi pf = none ∧ ¬ walkFail bc pi pf := by
  have hb := h.p.c.g.b
  refine ⟨by
    rw [verifyExecutionRust_eq]
    simp [Model.walkRust, Model.walkBodyRust, StateT.run_bind, hb.a.ann_eq, hb.commit, hb.ood, hb.vbb,
      h.p.c.tablePhase_eq, h.p.pub, h.keccak, hn], fun hw => ?_⟩
  rcases h.walkFail_tail10 hw with h1 | ⟨_, _, h2, -⟩
  · exact hF h1
  · rw [hn] at h2; cases h2

/-- `ofOption` of nothing fails. -/
theorem run_ofOption_none10 {α : Type} (t : Model.TState) : (Model.TM.ofOption (none : Option α)).run t = none :=
  rfl

/-- **Step 7's `none` from `committed(QKECCAK)`**, past step 6 and `ring_switch`'s `¬ Fail`. -/
theorem RunK.errFin_q10 (h : RunK bc pi pf v) (hF : ¬ grindFail 13 v.t7) (hq : v.l.committed 4 = none) :
    Model.verifyExecutionRust bc pi pf = none ∧ ¬ walkFail bc pi pf := by
  have hb := h.p.c.g.b
  refine ⟨by
    rw [verifyExecutionRust_eq]
    simp [Model.walkRust, Model.walkBodyRust, StateT.run_bind, hb.a.ann_eq, hb.commit, hq, run_ofOption_none10],
    fun hw => ?_⟩
  rcases h.walkFail_tail10 hw with h1 | ⟨_, _, -, q, hq', -⟩
  · exact hF h1
  · rw [hq] at hq'; cases hq'

/-- **The values past step 7**: the ring switch's result, the transcript after it, `QKECCAK`'s placement. -/
def V.r10 (v : V) (rs : E × Model.RingWeightRust) (t : Model.TState) (q : Model.PlacementRust) : V :=
  { v with rs := rs, t8 := t, q := q }

/-- **Steps 1 to 6 do not read step 7's values.** -/
theorem RunK.r10 (h : RunK bc pi pf v) (rs : E × Model.RingWeightRust) (t : Model.TState)
    (q : Model.PlacementRust) : RunK bc pi pf (v.r10 rs t q) :=
  ⟨⟨⟨⟨⟨⟨h.p.c.g.b.a.ns, h.p.c.g.b.a.checks, h.p.c.g.b.a.built, h.p.c.g.b.a.stk, h.p.c.g.b.a.ns8F⟩,
    h.p.c.g.b.commit, h.p.c.g.b.ood, h.p.c.g.b.vbb, h.p.c.g.b.ns2F, h.p.c.g.b.oodF, h.p.c.g.b.vbbF⟩,
    h.p.c.g.grind, h.p.c.g.sample, h.p.c.g.dot, h.p.c.g.grindF⟩, h.p.c.ts, h.p.c.tsF, h.p.c.evsLen⟩, h.p.pub,
    h.p.sample, h.p.m0, h.p.vars, h.p.pcsEq⟩, h.keccak, h.kF⟩

/-- **The record past step 7**, from `ring_switch`'s `some` and `QKECCAK`'s placement. -/
theorem RunK.runR10 (h : RunK bc pi pf v) (hF : ¬ grindFail 13 v.t7) {rs : E × Model.RingWeightRust}
    {t8 : Model.TState} (hr : (Model.ringSwitchRust v.ko.inputs.1 v.ko.inputs.2).run v.t7 = some (rs, t8))
    {q : Model.PlacementRust} (hq : v.l.committed 4 = some q) : RunR bc pi pf (v.r10 rs t8 q) :=
  ⟨h.r10 rs t8 q, hr, hF, hq⟩

/-- The tail past step 7, as `walkFail` reads it. -/
private theorem RunR.walkFail_of10 (h : RunR bc pi pf v) (ht : tail10 v) : walkFail bc pi pf := by
  have hk := h.k
  have hb := hk.p.c.g.b
  exact .inr ⟨_, _, hb.a.ann_eq, .inr ⟨_, _, hb.commit, .inr ⟨_, _, hb.ood, .inr ⟨_, _, hb.vbb,
    .inr ⟨_, _, hk.p.c.tablePhase_eq, .inr ⟨_, _, hk.p.pub, .inr ⟨_, _, hk.keccak, ht⟩⟩⟩⟩⟩⟩⟩

/-- **`extend_desugared`'s panic** is `walkFail`'s, past step 7. -/
theorem RunR.walkFail_ext10 (h : RunR bc pi pf v) (hf : ExtendClaimsFail v.claims v.l) : walkFail bc pi pf :=
  h.walkFail_of10 (.inr ⟨_, _, h.ring, _, h.q, .inl hf⟩)

/-- **`verify_stacked_opening`'s panic** is `walkFail`'s, past step 7. -/
theorem RunR.walkFail_vso10 (h : RunR bc pi pf v) (hf : vsoFail v.t8 v.root v.scs (vsoRegs v.l.stackLog v.rate)) :
    walkFail bc pi pf :=
  h.walkFail_of10 (.inr ⟨_, _, h.ring, _, h.q, .inr hf⟩)

end Rv64mc.ProofF.Walk.Cut

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.Cut.RunK.walkFail_tail10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.RunK.walkFail_tail10

/-- info: 'Rv64mc.ProofF.Walk.Cut.RunK.errFin_ring10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.RunK.errFin_ring10

/-- info: 'Rv64mc.ProofF.Walk.Cut.run_ofOption_none10' depends on axioms: [propext] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.run_ofOption_none10

/-- info: 'Rv64mc.ProofF.Walk.Cut.RunK.errFin_q10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.RunK.errFin_q10

/-- info: 'Rv64mc.ProofF.Walk.Cut.RunK.r10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.RunK.r10

/-- info: 'Rv64mc.ProofF.Walk.Cut.RunK.runR10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.RunK.runR10

/-- info: 'Rv64mc.ProofF.Walk.Cut.RunR.walkFail_ext10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.RunR.walkFail_ext10

/-- info: 'Rv64mc.ProofF.Walk.Cut.RunR.walkFail_vso10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.RunR.walkFail_vso10

/-- info: '_private.Rv64mcFaithful.ProofF.Walk.P10Model.0.Rv64mc.ProofF.Walk.Cut.RunR.walkFail_of10' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Rv64mc.ProofF.Walk.Cut.RunR.walkFail_of10
