/-
  Rv64mcFaithful.ProofF.Walk.P11Model

  **The Model's facts part P11 reads** (labels 998 to 1197, 1271 to 1291): past step 7, `verify_execution`'s Model is
  `verify_stacked_opening`'s run, then `finish`, then the `Summary` (`RunR.walk11`); `walkFail` does not hold where
  neither `extend_desugared` nor `verify_stacked_opening` panics (`RunR.noFail11`). So the opening's `none` and
  `finish`'s `none` end the run with no `walkFail` disjunct (`RunR.errVso11`, `RunR.errFin11`), and `finish`'s
  `some` is `verify_execution`'s `some` (`RunR.ok11`). `finish` at a transcript in memory is its two offsets'
  comparisons (`finish_eq11`).

  ## Main definitions

  * `sum11`: the `Summary` the run returns

  ## Main results

  * `vsoRegs_x12`, `vsoRegs_x13`, `RunR.walk11`, `RunR.noFail11`, `RunR.errVso11`, `RunR.errFin11`, `RunR.ok11`,
    `finish_eq11`
-/

import Rv64mcFaithful.ProofF.Walk.P10Model
import Rv64mcFaithful.ProofF.Walk.P11Fail

namespace Rv64mc.ProofF.Walk.Cut

open RiscvZkvm.Rv64 LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Rv64mc.ProofF.Shared
  Rv64mc.ProofF.Walk Rv64mc.ProofF.Shared.Contracts
open Rv64mc.Heap.Llff
open Rv64mc.ProofF.Bus.VerifyBusBalance (Then)
open Rv64mc.ProofF.Whir.StackedOpening (vsoFail vsoRun)

variable {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {v : V}

/-- **The `Summary` the run returns**: the layout's `log_memory`, `table_rows`, the rate, the bus's
`bytecode_point`, the stream's positions around `verify_keccak`. -/
def sum11 (v : V) : Model.SummaryRust :=
  ⟨v.l.logMemory, rowsOf v.ann, v.rate, v.bus.bytecodePoint, (v.kS, v.kE)⟩

theorem vsoRegs_x12 {n r : Nat} (h : n < 2 ^ 64) : (vsoRegs n r .x12).toNat = n := by
  simp only [vsoRegs, ite_true, BitVec.toNat_ofNat]; omega

theorem vsoRegs_x13 {n r : Nat} (h : r < 2 ^ 64) : (vsoRegs n r .x13).toNat = r := by
  simp only [vsoRegs, reduceCtorEq, ite_false, ite_true, BitVec.toNat_ofNat]; omega

/-- **`verify_execution`'s Model past step 7**: the opening's run, then `finish`, then the `Summary`. -/
theorem RunR.walk11 (h : RunR bc pi pf v) :
    Model.verifyExecutionRust bc pi pf =
      ((vsoRun v.t8 v.root v.scs (vsoRegs v.l.stackLog v.rate)).bind fun x => Model.TM.finish.run x.2).map
        fun _ => sum11 v := by
  have hk := h.k
  have hb := hk.p.c.g.b
  have h12 := vsoRegs_x12 (r := v.rate) (n := v.l.stackLog) (by have := hb.a.stk.2; omega)
  have h13 := vsoRegs_x13 (n := v.l.stackLog) (r := v.rate) (BitVec.isLt _)
  rw [verifyExecutionRust_eq]
  simp only [vsoRun, h12, h13]
  simp only [Model.walkRust, Model.walkBodyRust, StateT.run_bind, hb.a.ann_eq, hb.commit, hb.ood, hb.vbb,
    hk.p.c.tablePhase_eq, hk.p.pub, hk.keccak, h.ring, h.q, Option.bind_eq_bind, Option.bind_some]
  simp only [V.scs, stackClaimsOf, claimsOf, V.claims, V.rate, StateT.run, Model.TM.ofOption,
    Option.bind]
  have e1 : (Pure.pure v.q : Model.TM Model.PlacementRust) v.t8 = some (v.q, v.t8) := rfl
  rw [e1]
  dsimp only
  generalize Model.verifyStackedOpeningRust v.root v.l.stackLog (rateOf v.ann).toNat _ v.t8 = o
  rcases o with _ | ⟨u, t9⟩
  · rfl
  · have e2 : (Pure.pure (sum11 v) : Model.TM Model.SummaryRust) t9 = some (sum11 v, t9) := rfl
    rw [show (⟨v.l.logMemory, rowsOf v.ann, (rateOf v.ann).toNat, v.bus.bytecodePoint, (v.kS, v.kE)⟩ :
      Model.SummaryRust) = sum11 v from rfl]
    dsimp only
    rw [e2]
    dsimp only
    rcases Model.TM.finish t9 with _ | ⟨u2, t10⟩
    · rfl
    · rfl

/-- **No `walkFail` disjunct past step 7** where neither `extend_desugared` nor `verify_stacked_opening` panics. -/
theorem RunR.noFail11 (h : RunR bc pi pf v) (he : ¬ ExtendClaimsFail v.claims v.l)
    (hv : ¬ vsoFail v.t8 v.root v.scs (vsoRegs v.l.stackLog v.rate)) : ¬ walkFail bc pi pf := by
  intro hw
  rcases h.k.walkFail_tail10 hw with h1 | ⟨rs, t8, h2, q, hq, h3⟩
  · exact h.ringF h1
  rw [h.ring] at h2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h2)
  rw [h.q] at hq
  cases hq
  rcases h3 with h3 | h3
  · exact he h3
  · exact hv h3

/-- **The opening's `none`** ends the run with no `walkFail` disjunct. -/
theorem RunR.errVso11 (h : RunR bc pi pf v) (he : ¬ ExtendClaimsFail v.claims v.l)
    (hn : vsoRun v.t8 v.root v.scs (vsoRegs v.l.stackLog v.rate) = none)
    (hv : ¬ vsoFail v.t8 v.root v.scs (vsoRegs v.l.stackLog v.rate)) :
    Model.verifyExecutionRust bc pi pf = none ∧ ¬ walkFail bc pi pf :=
  ⟨by rw [h.walk11, hn]; rfl, h.noFail11 he hv⟩

/-- **`finish`'s `none`** after the opening's `some` ends the run with no `walkFail` disjunct. -/
theorem RunR.errFin11 (h : RunR bc pi pf v) (he : ¬ ExtendClaimsFail v.claims v.l) {t9 : Model.TState}
    (hs : vsoRun v.t8 v.root v.scs (vsoRegs v.l.stackLog v.rate) = some ((), t9))
    (hf : Model.TM.finish.run t9 = none) :
    Model.verifyExecutionRust bc pi pf = none ∧ ¬ walkFail bc pi pf :=
  ⟨by rw [h.walk11, hs]; simp only [Option.bind_some, hf, Option.map_none], h.noFail11 he (not_vsoFail11 hs)⟩

/-- **`finish`'s `some`** after the opening's: `verify_execution`'s `some`, the `Summary` `sum11`. -/
theorem RunR.ok11 (h : RunR bc pi pf v) (he : ¬ ExtendClaimsFail v.claims v.l) {t9 t10 : Model.TState}
    (hs : vsoRun v.t8 v.root v.scs (vsoRegs v.l.stackLog v.rate) = some ((), t9))
    (hf : Model.TM.finish.run t9 = some ((), t10)) :
    Model.verifyExecutionRust bc pi pf = some (sum11 v) ∧ ¬ walkFail bc pi pf :=
  ⟨by rw [h.walk11, hs]; simp only [Option.bind_some, hf, Option.map_some], h.noFail11 he (not_vsoFail11 hs)⟩

/-- **`finish` at a transcript in memory** (labels 1138 to 1145): the stream offset against the stream's length word,
then the opening offset against the openings' length word. -/
theorem finish_eq11 {env : EnvH} {M : MachineState} {a : Word} {t : Model.TState} {bs : List Hole}
    (h : TranscriptAtH env M a t bs) :
    Model.TM.finish.run t =
      if M.getMem (a + 336#64) = M.getMem (proofAddr M a + 16#64) then
        (if M.getMem (a + 344#64) = M.getMem (proofAddr M a + 40#64) then some ((), t) else none)
      else none := by
  obtain ⟨bst, bop, hst, hop, -⟩ := h.proof.parts
  obtain ⟨c1, -, -, -, -, -, l1, le1, lt1, -⟩ := hst
  obtain ⟨c2, -, -, -, -, -, l2, le2, lt2, -⟩ := hop
  have e1 : M.getMem (proofAddr M a + 16#64) = BitVec.ofNat 64 t.proof.stream.length := by
    rw [← List.length_map (f := Model.limbs), ← l1]; simp [GenF.Layouts.Proof.stream, GenF.Layouts.Vec.len]
  have e2 : M.getMem (proofAddr M a + 40#64) = BitVec.ofNat 64 t.proof.openings.length := by
    rw [← l2, BitVec.add_assoc]; rfl
  have s1 : M.getMem (a + 336#64) = BitVec.ofNat 64 t.streamOffset := h.streamOffset
  have s2 : M.getMem (a + 344#64) = BitVec.ofNat 64 t.openingOffset := h.openingOffset
  have hs := h.stream_le
  have ho := h.opening_le
  simp only [List.length_map] at le1
  rw [e1, e2, s1, s2]
  simp only [Model.TM.finish, StateT.run]
  have k1 : (BitVec.ofNat 64 t.streamOffset = BitVec.ofNat 64 t.proof.stream.length) ↔
      t.streamOffset = t.proof.stream.length := by
    constructor
    · intro e; have := congrArg BitVec.toNat e; simp only [BitVec.toNat_ofNat] at this; omega
    · intro e; rw [e]
  have k2 : (BitVec.ofNat 64 t.openingOffset = BitVec.ofNat 64 t.proof.openings.length) ↔
      t.openingOffset = t.proof.openings.length := by
    constructor
    · intro e; have := congrArg BitVec.toNat e; simp only [BitVec.toNat_ofNat] at this; omega
    · intro e; rw [e]
  simp only [k1, k2]

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.Cut.vsoRegs_x12' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms vsoRegs_x12

/-- info: 'Rv64mc.ProofF.Walk.Cut.vsoRegs_x13' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms vsoRegs_x13

/-- info: 'Rv64mc.ProofF.Walk.Cut.RunR.walk11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RunR.walk11

/-- info: 'Rv64mc.ProofF.Walk.Cut.RunR.noFail11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RunR.noFail11

/-- info: 'Rv64mc.ProofF.Walk.Cut.RunR.errVso11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RunR.errVso11

/-- info: 'Rv64mc.ProofF.Walk.Cut.RunR.errFin11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RunR.errFin11

/-- info: 'Rv64mc.ProofF.Walk.Cut.RunR.ok11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RunR.ok11

/-- info: 'Rv64mc.ProofF.Walk.Cut.finish_eq11' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms finish_eq11

end Rv64mc.ProofF.Walk.Cut
