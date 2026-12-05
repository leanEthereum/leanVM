/-
  Rv64mcFaithful.ProofF.Walk.P9Model

  **The Model's facts part P9 reads** (labels 840 to 907, 1003 to 1009): step 6 (`keccakPhaseRust`) from its
  pieces, the `KECCAK` row read off the evaluations (`evaluations[OP_KECCAK]`, the output lanes), `verify_keccak`
  between two reads of the stream's position; its Rust-only panics and `verify_keccak`'s `Fail` as `walkFail`
  disjuncts past step 5 (`RunP.walkFail_k9`), `ring_switch`'s past step 6 (`RunK.walkFail_ring9`), and step 6's
  `none` without a panic (`RunP.errFin_k9`); the record past step 6 (`RunP.runK9`).

  ## Main definitions

  * `V.k9`, `out9`

  ## Main results

  * `keccakPhase_some9`, `keccakPhase_none9`, `not_keccakFail9`, `shape9`
  * `RunP.k9`, `RunP.depth9`, `RunP.runK9`, `RunK.ringF9`, `RunP.walkFail_k9`, `RunK.walkFail_ring9`,
    `RunP.errFin_k9`
  * `elist_slice9`
-/

import Rv64mcFaithful.ProofF.Walk.P8Model
import Rv64mcFaithful.ProofF.Walk.Obligations.Safe
import Rv64mcFaithful.ProofF.Walk.Obligations.Ground
import Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.Fail

namespace Rv64mc.ProofF.Walk.Cut

open RiscvZkvm.Rv64 LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Rv64mc.ProofF.Shared
  Rv64mc.ProofF.Walk Rv64mc.ProofF.Shared.Contracts
open Rv64mc.Heap.Llff
open Rv64mc.ProofF.Bus.VerifyBusBalance (Then)
open Rv64mc.ProofF.Keccak.VerifyKeccak (vkFail shapeOf not_vkFail)

variable {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {v : V}

/-- The output lanes `verify_keccak` gets: `&values[KECCAK_OUT..][..STATE_LANES]`. -/
abbrev out9 (vs : List E) : List E := (vs.drop Model.keccakOutRust).take Model.stateLanesRust

/-- **Step 6 from its pieces**: the row, the lanes, `verify_keccak`'s `some`, the stream's positions around it. -/
theorem keccakPhase_some9 {l : Model.LayoutRust} {evs : List (List E × List E)} {t t' : Model.TState}
    {pv : List E × List E} {o : Model.KeccakOpenings} (hpv : evs[Model.opKeccakRust]? = some pv)
    (hl : Model.keccakOutRust + Model.stateLanesRust ≤ pv.2.length)
    (h : (Model.verifyKeccakRust l.keccak pv.1 (out9 pv.2)).run t = some (o, t')) :
    (Model.keccakPhaseRust l evs).run t = some ((o, t.streamOffset, t'.streamOffset), t') := by
  unfold Model.keccakPhaseRust
  simp only [out9, StateT.run] at h
  simp [hpv, hl, Model.TM.ofOption, Model.TM.streamPosition, StateT.run, Pure.pure, StateT.pure, h, StateT.bind,
    Bind.bind, Option.bind]

/-- **Step 6 fails with `verify_keccak`**, past the row and the lanes. -/
theorem keccakPhase_none9 {l : Model.LayoutRust} {evs : List (List E × List E)} {t : Model.TState}
    {pv : List E × List E} (hpv : evs[Model.opKeccakRust]? = some pv)
    (hl : Model.keccakOutRust + Model.stateLanesRust ≤ pv.2.length)
    (h : (Model.verifyKeccakRust l.keccak pv.1 (out9 pv.2)).run t = none) :
    (Model.keccakPhaseRust l evs).run t = none := by
  unfold Model.keccakPhaseRust
  simp only [out9, StateT.run] at h
  simp [hpv, hl, Model.TM.ofOption, Model.TM.streamPosition, StateT.run, Pure.pure, StateT.pure, h, StateT.bind,
    Bind.bind, Option.bind]

/-- **Step 6 does not panic** where the row and the lanes exist and `verify_keccak` does not panic. -/
theorem not_keccakFail9 {l : Model.LayoutRust} {evs : List (List E × List E)} {t : Model.TState}
    {pv : List E × List E} (hlen : evs.length = 6) (hpv : evs[Model.opKeccakRust]? = some pv)
    (hl : Model.keccakOutRust + Model.stateLanesRust ≤ pv.2.length) (hv : ¬ vkFail l.keccak pv.1 (out9 pv.2) t) :
    ¬ keccakFail l evs t := by
  rintro (h | ⟨pv', hpv', h | ⟨-, h⟩⟩)
  · rw [hlen] at h; exact absurd h (by decide)
  · rw [hpv] at hpv'; cases hpv'; omega
  · rw [hpv] at hpv'; cases hpv'; exact hv h

/-- **The shape `verify_keccak` reads** off its registers is the layout's, at depth `12`. -/
theorem shape9 {l : Model.LayoutRust} {regs : Reg → Word} (h12 : regs .x12 = BitVec.ofNat 64 l.keccak.logSteps)
    (h13 : regs .x13 = 12#64) (hd : l.keccak.depth = 12) (hlt : l.keccak.logSteps < 2 ^ 64) :
    shapeOf regs = l.keccak := by
  unfold shapeOf
  rw [h12, h13, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  cases hk : l.keccak
  rw [hk] at hd
  simp only at hd
  subst hd
  rfl

/-- **The values past step 6**: the openings, the stream's positions, the transcript after `verify_keccak`. -/
def V.k9 (v : V) (o : Model.KeccakOpenings) (kS kE : Nat) (t : Model.TState) : V :=
  { v with ko := o, kS := kS, kE := kE, t7 := t }

/-- **Steps 1 to 5 do not read step 6's values.** -/
theorem RunP.k9 (h : RunP bc pi pf v) (o : Model.KeccakOpenings) (kS kE : Nat) (t : Model.TState) :
    RunP bc pi pf (v.k9 o kS kE t) :=
  ⟨⟨⟨⟨⟨h.c.g.b.a.ns, h.c.g.b.a.checks, h.c.g.b.a.built, h.c.g.b.a.stk, h.c.g.b.a.ns8F⟩, h.c.g.b.commit,
    h.c.g.b.ood, h.c.g.b.vbb, h.c.g.b.ns2F, h.c.g.b.oodF, h.c.g.b.vbbF⟩, h.c.g.grind, h.c.g.sample, h.c.g.dot,
    h.c.g.grindF⟩, h.c.ts, h.c.tsF, h.c.evsLen⟩, h.pub, h.sample, h.m0, h.vars, h.pcsEq⟩

/-- **`verify_keccak`'s depth** on the run's layout: `12` (`keccak_depth`). -/
theorem RunP.depth9 (h : RunP bc pi pf v) : v.l.keccak.depth = 12 :=
  Obligations.keccak_depth ⟨_, _, by simp [rowsOf, h.c.g.b.a.checks.1], h.c.g.b.a.built⟩

/-- **The record past step 6**, from `verify_keccak`'s `some` (which does not panic at depth `12`). -/
theorem RunP.runK9 (h : RunP bc pi pf v) {pv : List E × List E} (hpv : v.evs[Model.opKeccakRust]? = some pv)
    (hl : Model.keccakOutRust + Model.stateLanesRust ≤ pv.2.length) {o : Model.KeccakOpenings} {t : Model.TState}
    (hk : (Model.verifyKeccakRust v.l.keccak pv.1 (out9 pv.2)).run v.t6 = some (o, t)) :
    RunK bc pi pf (v.k9 o v.t6.streamOffset t.streamOffset t) :=
  ⟨h.k9 _ _ _ _, keccakPhase_some9 hpv hl hk, not_keccakFail9 h.c.evsLen hpv hl (not_vkFail h.depth9)⟩

/-- **`ring_switch` does not panic** past step 6: the Keccak phase leaves no ground. -/
theorem RunK.ringF9 (h : RunK bc pi pf v) : ¬ grindFail 13 v.t7 :=
  not_grindFail (Obligations.keccakPhase_endsG _ _ _ _ _ h.keccak)

/-- **Step 6's panics** are `walkFail`'s, past step 5. -/
theorem RunP.walkFail_k9 (h : RunP bc pi pf v) (hf : keccakFail v.l v.evs v.t6) : walkFail bc pi pf :=
  .inr ⟨_, _, h.c.g.b.a.ann_eq, .inr ⟨_, _, h.c.g.b.commit, .inr ⟨_, _, h.c.g.b.ood, .inr ⟨_, _, h.c.g.b.vbb,
    .inr ⟨_, _, h.c.tablePhase_eq, .inr ⟨_, _, h.pub, .inl hf⟩⟩⟩⟩⟩⟩

/-- **`ring_switch`'s panic** is `walkFail`'s, past step 6. -/
theorem RunK.walkFail_ring9 (h : RunK bc pi pf v) (hf : grindFail 13 v.t7) : walkFail bc pi pf :=
  .inr ⟨_, _, h.p.c.g.b.a.ann_eq, .inr ⟨_, _, h.p.c.g.b.commit, .inr ⟨_, _, h.p.c.g.b.ood,
    .inr ⟨_, _, h.p.c.g.b.vbb, .inr ⟨_, _, h.p.c.tablePhase_eq, .inr ⟨_, _, h.p.pub,
      .inr ⟨_, _, h.keccak, .inl hf⟩⟩⟩⟩⟩⟩⟩

/-- **Step 6 fails without a panic**, past step 5: the Model's `none` and no `walkFail` disjunct. -/
theorem RunP.errFin_k9 (h : RunP bc pi pf v) (hn : ¬ keccakFail v.l v.evs v.t6)
    (hp : (Model.keccakPhaseRust v.l v.evs).run v.t6 = none) :
    Model.verifyExecutionRust bc pi pf = none ∧ ¬ walkFail bc pi pf := by
  have hc := h.c
  have hb := hc.g.b
  have htp := hc.tablePhase_eq
  have hpub := h.pub
  refine ⟨by
    rw [verifyExecutionRust_eq]
    simp [Model.walkRust, Model.walkBodyRust, StateT.run_bind, hb.a.ann_eq, hb.commit, hb.ood, hb.vbb, htp, hpub,
      hp], ?_⟩
  rintro (h1 | ⟨a, t1, h2, h3⟩)
  · exact hb.a.ns8F h1
  · rw [hb.a.ann_eq] at h2
    simp only [Option.some.injEq, Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    rcases h3 with h3 | ⟨r', t2', h4, h5⟩
    · exact hb.ns2F h3
    · have e := h4.symm.trans hb.commit
      simp only [Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      rcases h5 with h5 | ⟨o', t3', h6, h7⟩
      · exact hb.oodF h5
      · have e := h6.symm.trans hb.ood
        simp only [Option.some.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        rcases h7 with h7 | ⟨b', t4', h8, h9⟩
        · exact hb.vbbF h7
        · have e := h8.symm.trans hb.vbb
          simp only [Option.some.injEq, Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          rcases h9 with h9 | ⟨evs', t5', h10, h11⟩
          · exact hc.not_tp8 h9
          · have e := h10.symm.trans htp
            simp only [Option.some.injEq, Prod.mk.injEq] at e
            obtain ⟨rfl, rfl⟩ := e
            rcases h11 with h11 | ⟨pcs', t6', h12, h13⟩
            · exact (fun ⟨_, _, hs, m0, hm, h0⟩ => by
                rw [h.m0] at hm; cases hm; have := h.vars; omega : ¬ publicFail v.l v.t5) h11
            · have e := h12.symm.trans hpub
              simp only [Option.some.injEq, Prod.mk.injEq] at e
              obtain ⟨rfl, rfl⟩ := e
              rcases h13 with h13 | ⟨_, _, h14, -⟩
              · exact hn h13
              · rw [hp] at h14; cases h14

/-- **A run of `n` elements from `k`** of the limbs at `p`. -/
theorem elist_slice9 {m : MachineState} {p : Word} {es : List (Word × Word)} (h : EListAtH m p es) {k n : Nat}
    (hk : k + n ≤ es.length) :
    EListAtH m (p + BitVec.ofNat 64 (16 * k)) ((es.drop k).take n) := by
  obtain ⟨hlt, hE⟩ := h
  simp only [GenF.Layouts.E.byteSize] at hlt hE ⊢
  have hl : ((es.drop k).take n).length = n := by simp; omega
  have hkn : 16 * k ≤ 16 * es.length := by omega
  refine ⟨by rw [hl, toNat_add_ofNat (by omega)]; simp only [GenF.Layouts.E.byteSize]; omega, fun j hj => ?_⟩
  rw [hl] at hj
  have := hE (k + j) (by omega)
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, show 16 * k + 16 * j = 16 * (k + j) by ring]
  simpa [List.getElem_take, List.getElem_drop] using this

end Rv64mc.ProofF.Walk.Cut

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.Cut.keccakPhase_some9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.keccakPhase_some9

/-- info: 'Rv64mc.ProofF.Walk.Cut.keccakPhase_none9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.keccakPhase_none9

/-- info: 'Rv64mc.ProofF.Walk.Cut.not_keccakFail9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.not_keccakFail9

/-- info: 'Rv64mc.ProofF.Walk.Cut.shape9' depends on axioms: [propext] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.shape9

/-- info: 'Rv64mc.ProofF.Walk.Cut.RunP.k9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.RunP.k9

/-- info: 'Rv64mc.ProofF.Walk.Cut.RunP.depth9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.RunP.depth9

/-- info: 'Rv64mc.ProofF.Walk.Cut.RunP.runK9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.RunP.runK9

/-- info: 'Rv64mc.ProofF.Walk.Cut.RunK.ringF9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.RunK.ringF9

/-- info: 'Rv64mc.ProofF.Walk.Cut.RunP.walkFail_k9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.RunP.walkFail_k9

/-- info: 'Rv64mc.ProofF.Walk.Cut.RunK.walkFail_ring9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.RunK.walkFail_ring9

/-- info: 'Rv64mc.ProofF.Walk.Cut.RunP.errFin_k9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.RunP.errFin_k9

/-- info: 'Rv64mc.ProofF.Walk.Cut.elist_slice9' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.elist_slice9
