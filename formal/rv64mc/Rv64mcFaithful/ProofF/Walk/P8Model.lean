/-
  Rv64mcFaithful.ProofF.Walk.P8Model

  **The Model's facts part P8 reads** (labels 709 to 840, 811 to 822, 1010 to 1032): step 5 (`publicInputRust`) at
  the run's values. Its two evaluations always succeed (two values, one variable), so each public claim is the
  half's value at the challenge (`pubV8`); with `MEMORY_0`'s placement and a variable the step returns the two
  claims and the record past it (`RunC.runP8`); with no variables it is `publicFail`, a `walkFail` disjunct
  (`RunC.walkFail_pub8`); without the placement it fails without a panic (`RunC.errFin_m08`).

  ## Main definitions

  * `pubV8`, `V.pub8`

  ## Main results

  * `run_ofOption8`, `mle_eq8`, `pubClaim_eq8`, `pcs_eq8`, `pcs_take8`, `pcs_length8`
  * `pub_eq8`, `RunC.pub8`, `RunC.runP8`, `RunC.walkFail_pub8`, `RunC.not_tp8`, `RunC.errFin_m08`
  * `pushesB_mono8`, `RunA.vc_le8`, `RunC.ocPub_le8`
  * `RunC.errFin_pub8`
-/

import Rv64mcFaithful.ProofF.Walk.P6Model
import Rv64mcFaithful.ProofF.Walk.Obligations.CutCharges

namespace Rv64mc.ProofF.Walk.Cut

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Rv64mc.ProofF.Shared Rv64mc.ProofF.Walk
open Rv64mc.Heap.Llff
open Rv64mc.ProofF.Bus.VerifyBusBalance (Then)
open Rv64mc.ProofF.Bus.TableSumcheck (TableSumcheckFail)

variable {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {v : V}

/-- `ofOption` of a value returns it and keeps the transcript. -/
theorem run_ofOption8 {α : Type} (a : α) (t : Model.TState) :
    (Model.TM.ofOption (some a)).run t = some (a, t) := rfl

/-- More pushes allocate at least as much. -/
theorem pushesB_mono8 (sz : Nat) : ∀ {p p' : Nat} (cap len : Nat), p ≤ p' →
    pushesB sz p cap len ≤ pushesB sz p' cap len
  | 0, _, _, _, _ => Nat.zero_le _
  | _ + 1, 0, _, _, h => absurd h (by omega)
  | p + 1, p' + 1, cap, len, h => by
    simp only [pushesB]
    split
    · exact pushesB_mono8 sz cap (len + 1) (by omega)
    · exact Nat.add_le_add_left (pushesB_mono8 sz _ (len + 1) (by omega)) _

/-- **The public input's claim `k`'s value**: the half `(word k, word k + 2)` at the challenge. -/
def pubV8 (pi : List (BitVec 8)) (pc : E) (k : Nat) : E :=
  (Model.multilinearEvalRust [Model.eNew (pw pi k), Model.eNew (pw pi (k + 2))] [pc]).getD 0

/-- **A two-value evaluation at one point succeeds.** -/
theorem mle_eq8 (pi : List (BitVec 8)) (pc : E) (k : Nat) :
    Model.multilinearEvalRust [Model.eNew (pw pi k), Model.eNew (pw pi (k + 2))] [pc] = some (pubV8 pi pc k) := by
  simp [pubV8, Model.multilinearEvalRust]

/-- **The public input's claim `k < 2`.** -/
theorem pubClaim_eq8 (pi : List (BitVec 8)) (pc : E) (pt : List E) {k : Nat} (hk : k < 2) :
    pubClaim pi pc pt k = some ⟨k, pt, pubV8 pi pc k⟩ := by
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · simp only [pubClaim, ↓reduceIte, Model.digestHalvesRust]
    rw [show (Model.digestWordsRust pi).getD 0 0 = pw pi 0 from rfl,
      show (Model.digestWordsRust pi).getD 2 0 = pw pi (0 + 2) from rfl, mle_eq8]
    rfl
  · simp only [pubClaim, one_ne_zero, ↓reduceIte, Model.digestHalvesRust]
    rw [show (Model.digestWordsRust pi).getD 1 0 = pw pi 1 from rfl,
      show (Model.digestWordsRust pi).getD 3 0 = pw pi (1 + 2) from rfl, mle_eq8]
    rfl

/-- **The public input's two claims.** -/
theorem pcs_eq8 (pi : List (BitVec 8)) (pc : E) (pt : List E) :
    [0, 1].filterMap (pubClaim pi pc pt) = [⟨0, pt, pubV8 pi pc 0⟩, ⟨1, pt, pubV8 pi pc 1⟩] := by
  simp [pubClaim_eq8]

/-- The record's public claims number two. -/
theorem RunP.pcs_length8 (h : RunP bc pi pf v) : v.pcs.length = 2 := by
  rw [h.pcsEq, pcs_eq8]; rfl

/-- **The first `n + 1` public claims**: the first `n`, then claim `n`. -/
theorem RunP.pcs_take8 (h : RunP bc pi pf v) {n : Nat} (hn : n < 2) :
    v.pcs.take (n + 1) = v.pcs.take n ++
      [⟨n, pubPoint v.m0p.variableCount v.pc, pubV8 pi v.pc n⟩] := by
  rw [h.pcsEq, pcs_eq8]
  rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> rfl

/-- **Step 5 at the challenge `pc`**, `MEMORY_0`'s placement with a variable: the two claims. -/
theorem pub_eq8 {l : Model.LayoutRust} {t t' : Model.TState} {pc : E} {m0 : Model.PlacementRust}
    (hs : Model.TM.sample.run t = some (pc, t')) (hm : l.committed 0 = some m0) (hv : 0 < m0.variableCount) :
    (Model.publicInputRust l pi).run t =
      some ([0, 1].filterMap (pubClaim pi pc (pubPoint m0.variableCount pc)), t') := by
  rw [pcs_eq8]
  have h0 := mle_eq8 pi pc 0
  have h1 := mle_eq8 pi pc 1
  unfold Model.publicInputRust
  simp only [Model.digestHalvesRust, StateT.run_bind, hs, Option.bind_eq_bind, Option.bind_some, hm, run_ofOption8,
    hv, ↓reduceIte]
  rw [show (Model.digestWordsRust pi).getD 0 0 = pw pi 0 from rfl,
    show (Model.digestWordsRust pi).getD 2 0 = pw pi (0 + 2) from rfl,
    show (Model.digestWordsRust pi).getD 1 0 = pw pi 1 from rfl,
    show (Model.digestWordsRust pi).getD 3 0 = pw pi (1 + 2) from rfl, h0, h1]
  simp only [run_ofOption8, Option.bind_some]
  rfl

/-- **The values past step 5**: the challenge `pc`, `MEMORY_0`'s placement `m0`, the two claims, the transcript `t`
after the sample. -/
def V.pub8 (v : V) (pi : List (BitVec 8)) (pc : E) (m0 : Model.PlacementRust) (t : Model.TState) : V :=
  { v with
    pc := pc
    m0p := m0
    pcs := [0, 1].filterMap (pubClaim pi pc (pubPoint m0.variableCount pc))
    t6 := t }

/-- **Steps 1 to 4 do not read step 5's values.** -/
theorem RunC.pub8 (h : RunC bc pi pf v) (pi' : List (BitVec 8)) (pc : E) (m0 : Model.PlacementRust)
    (t : Model.TState) : RunC bc pi pf (v.pub8 pi' pc m0 t) :=
  ⟨⟨⟨⟨h.g.b.a.ns, h.g.b.a.checks, h.g.b.a.built, h.g.b.a.stk, h.g.b.a.ns8F⟩, h.g.b.commit, h.g.b.ood, h.g.b.vbb,
    h.g.b.ns2F, h.g.b.oodF, h.g.b.vbbF⟩, h.g.grind, h.g.sample, h.g.dot, h.g.grindF⟩, h.ts, h.tsF, h.evsLen⟩

/-- **The record past step 5** from the challenge, `MEMORY_0`'s placement and a variable. -/
theorem RunC.runP8 (h : RunC bc pi pf v) {pc : E} {t : Model.TState}
    (hs : Model.TM.sample.run v.t5 = some (pc, t)) {m0 : Model.PlacementRust} (hm : v.l.committed 0 = some m0)
    (hv : 0 < m0.variableCount) : RunP bc pi pf (v.pub8 pi pc m0 t) :=
  ⟨h.pub8 pi pc m0 t, pub_eq8 hs hm hv, ⟨t, hs⟩, hm, hv, rfl⟩

/-- **`public_point[0]`'s panic** (label 727) is `walkFail`'s, past step 4. -/
theorem RunC.walkFail_pub8 (h : RunC bc pi pf v) (hf : publicFail v.l v.t5) : walkFail bc pi pf :=
  .inr ⟨_, _, h.g.b.a.ann_eq, .inr ⟨_, _, h.g.b.commit, .inr ⟨_, _, h.g.b.ood, .inr ⟨_, _, h.g.b.vbb,
    .inr ⟨_, _, h.tablePhase_eq, .inl hf⟩⟩⟩⟩⟩

/-- **Step 4 does not panic** past it. -/
theorem RunC.not_tp8 (h : RunC bc pi pf v) : ¬ tablePhaseFail v.l v.bus v.t4 := by
  rintro (h9 | ⟨u, tg', hg', xi', tx', hs', h11⟩)
  · exact h.g.grindF h9
  · have e := hg'.symm.trans h.g.grind
    simp only [Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨-, rfl⟩ := e
    have e := hs'.symm.trans h.g.sample
    simp only [Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    have hd := h.g.dot
    have hn := h.tsF
    simp only [xiPowers, nConstraintsOf] at hd hn
    dsimp only at h11
    simp only [nConstraintsOf] at h11
    rcases h11 with h11 | ⟨tgt, h12, h13⟩
    · rw [hd] at h11; cases h11
    · rw [hd, Option.some.injEq] at h12
      subst h12
      exact hn h13

/-- **Step 5 fails without a panic**, past step 4: the Model's `none` and no `walkFail` disjunct. -/
theorem RunC.errFin_pub8 (h : RunC bc pi pf v) (hn : ¬ publicFail v.l v.t5)
    (hp : (Model.publicInputRust v.l pi).run v.t5 = none) :
    Model.verifyExecutionRust bc pi pf = none ∧ ¬ walkFail bc pi pf := by
  have hb := h.g.b
  have htp := h.tablePhase_eq
  refine ⟨by
    rw [verifyExecutionRust_eq]
    simp [Model.walkRust, Model.walkBodyRust, StateT.run_bind, hb.a.ann_eq, hb.commit, hb.ood, hb.vbb, htp, hp], ?_⟩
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
          · exact h.not_tp8 h9
          · have e := h10.symm.trans htp
            simp only [Option.some.injEq, Prod.mk.injEq] at e
            obtain ⟨rfl, rfl⟩ := e
            rcases h11 with h11 | ⟨_, _, h12, -⟩
            · exact hn h11
            · rw [hp] at h12; cases h12

/-- **`committed(0)`'s `None`** (labels 715, 720 to 811): step 5 fails without a panic. -/
theorem RunC.errFin_m08 (h : RunC bc pi pf v) (hm : v.l.committed 0 = none) :
    Model.verifyExecutionRust bc pi pf = none ∧ ¬ walkFail bc pi pf := by
  refine h.errFin_pub8 (fun ⟨_, _, _, m0, hm', _⟩ => by rw [hm] at hm'; cases hm') ?_
  unfold Model.publicInputRust
  simp only [StateT.run_bind, Option.bind_eq_bind, hm]
  rfl

/-- **`MEMORY_0`'s variables** fit the stack (`stack_log ≤ 30`), on a layout `build_layout` made. -/
theorem RunA.vc_le8 (h : RunA bc pi pf v) {m0 : Model.PlacementRust} (hm : v.l.committed 0 = some m0) :
    m0.variableCount ≤ 30 := by
  have hl := h.layoutOk
  have := hl.place 0 m0 hm
  have := hl.le 0
  have := h.stk
  omega

/-- **The public phase's charge** (`C8` before the bounds check) within `walk`'s own buffers, from `MEMORY_0`'s
placement alone. -/
theorem RunC.ocPub_le8 (h : RunC bc pi pf v) {m0 : Model.PlacementRust} (hm : v.l.committed 0 = some m0)
    {k p : Nat} (hk : k ≤ 2) (hp : p ≤ 3) :
    ocPub v.bus v.evs m0.variableCount k p ≤ walkOwnP bc pi pf := by
  have hA : 3 * allocP (GenF.Layouts.E.byteSize * m0.variableCount) +
      (alignSize 48 + alignSize GenF.Layouts.StackClaim.byteSize + claimsB v.bus v.evs) ≤
      walkOwnP bc pi pf := by
    unfold walkOwnP
    rw [h.g.b.a.stA_eq, h.stC_eq]
    simp only [Option.map_some, Option.getD_some, hm]
    omega
  have hm' := Nat.mul_le_mul_right (allocP (GenF.Layouts.E.byteSize * m0.variableCount)) hk
  have hpu := pushesB_mono8 GenF.Layouts.ColumnClaim.byteSize (capT v.bus v.evs) (lenT v.bus v.evs) hp
  simp only [claimsB] at hA
  simp only [ocPub, ocTables, ↓reduceIte, Nat.add_zero, List.take_length, capT, lenT] at hpu ⊢
  omega

end Rv64mc.ProofF.Walk.Cut

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.Cut.run_ofOption8' depends on axioms: [propext] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.run_ofOption8

/-- info: 'Rv64mc.ProofF.Walk.Cut.pushesB_mono8' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.pushesB_mono8

/-- info: 'Rv64mc.ProofF.Walk.Cut.RunA.vc_le8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.RunA.vc_le8

/-- info: 'Rv64mc.ProofF.Walk.Cut.RunC.ocPub_le8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.RunC.ocPub_le8

/-- info: 'Rv64mc.ProofF.Walk.Cut.mle_eq8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.mle_eq8

/-- info: 'Rv64mc.ProofF.Walk.Cut.pubClaim_eq8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.pubClaim_eq8

/-- info: 'Rv64mc.ProofF.Walk.Cut.pcs_eq8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.pcs_eq8

/-- info: 'Rv64mc.ProofF.Walk.Cut.RunP.pcs_length8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.RunP.pcs_length8

/-- info: 'Rv64mc.ProofF.Walk.Cut.RunP.pcs_take8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.RunP.pcs_take8

/-- info: 'Rv64mc.ProofF.Walk.Cut.pub_eq8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.pub_eq8

/-- info: 'Rv64mc.ProofF.Walk.Cut.RunC.pub8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.RunC.pub8

/-- info: 'Rv64mc.ProofF.Walk.Cut.RunC.runP8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.RunC.runP8

/-- info: 'Rv64mc.ProofF.Walk.Cut.RunC.walkFail_pub8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.RunC.walkFail_pub8

/-- info: 'Rv64mc.ProofF.Walk.Cut.RunC.not_tp8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.RunC.not_tp8

/-- info: 'Rv64mc.ProofF.Walk.Cut.RunC.errFin_pub8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.RunC.errFin_pub8

/-- info: 'Rv64mc.ProofF.Walk.Cut.RunC.errFin_m08' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.RunC.errFin_m08
