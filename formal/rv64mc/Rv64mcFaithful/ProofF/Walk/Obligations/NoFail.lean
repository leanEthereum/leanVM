/-
  Rv64mcFaithful.ProofF.Walk.Obligations.NoFail

  **`walk` does not panic on a bytecode `Bytecode::new` made** (E's `WalkNoFailObligation`), with its pieces
  `Memory0VarsObligation`, `EvalsShapeObligation` and `ExtendColumnsObligation`. A `BoolVerdict` fact only: no `Ok`
  or safety module imports it, and it imports no completeness module (`Rv64mc/Model/Complete`).

  `walkFail`'s disjuncts and what excludes each:
  * the transcript calls' panics (`nextScalarsFail 8`, `nextScalarsFail 2`, `readOodFail`, the table phase's grind,
    `ring_switch`'s `grindFail 13`): the sponge holds no ground at each call (`Ground0`). The fresh sponge has none;
    `announced` and `commit` keep none; `read_ood` and `verify_bus_balance` end with a `next_scalar`, and the Keccak
    phase with `next_scalars(64)`, so they leave none;
  * `VerifyBusBalanceFail`: `not_vbbFail` (`BusNoFail.lean`), at the ground `read_ood` leaves;
  * `tablePhaseFail`: the grind's as above, `dot`'s at `powers`' length (three powers past the constraints against
    the bus's three totals), `TableSumcheckFail`'s: the sumcheck and the rows after a `sample`, the terminal's
    `JUMP` index at width `14`, its form indices by `formsIndex`, its forms' `dot` at three forms per table;
  * `publicFail`: `MEMORY_0`'s placement has `log_memory ≥ 1` variables (`memory0Vars`);
  * `keccakFail`: six rows, the `KECCAK` row `92` values long (`evalsShape`), then `not_vkFail` at depth `12`;
  * `ExtendClaimsFail`: every claim's column is below the `158` placements (`extendColumns`);
  * `vsoFail`: W's `not_vsoFail'`.

  `walkFail` and `walk`'s stages are E's (`Walk/Stages.lean`), the four obligations E's
  (`Walk/Obligations/Bool.lean`), the layout's facts and the `Returns` facts of `walk`'s steps
  `LayoutColumns.lean`'s, the steps that leave no ground `Ground.lean`'s.

  ## Main results

  * `memory0Vars`, `evalsShape`, `extendColumns`, `walkNoFail`
-/

import Rv64mcFaithful.ProofF.Walk.Obligations.BusNoFail
import Rv64mcFaithful.ProofF.Whir.StackedOpening.Obligations.NotVsoFail
import Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.Fail
import Rv64mcFaithful.ProofF.Shared.Lemmas.LayoutBuild
import Rv64mcFaithful.ProofF.Walk.Obligations.Bool

namespace Rv64mc.ProofF.Walk.Obligations.NoFail

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Shared.Contracts (ExtendClaimsFail)
open Rv64mc.ProofF.Bus.VerifyBusBalance (Then VerifyBusBalanceFail)
open Rv64mc.ProofF.Bus.TableSumcheck (TableSumcheckFail rowsFail termsFail rowStep maxHeight)
open Rv64mc.ProofF.Keccak.VerifyKeccak (vkFail not_vkFail)
open Rv64mc.ProofF.Whir.StackedOpening (vsoFail)
open Rv64mc.ProofF.Whir.StackedOpening.Obligations (not_vsoFail')
open Rv64mc.ProofF.Layout (layoutOk returns_announced returns_tablePhase)

/-! ## The table phase -/

theorem not_rowsFail : ∀ (tbs : List Model.TableRust) {t : Model.TState}, Ground0 t → ¬ rowsFail tbs t
  | [], _, _, h => h
  | _ :: rest, _, h0, h => by
    rcases h with h | ⟨_, _, h1, h2⟩
    · exact not_nextScalarsFail h0 h
    · exact not_rowsFail rest (nextScalars_ground0 h0 h1) h2

/-- **Each row holds its table's `width` evaluations.** -/
theorem rows_shape (p : List E) : ∀ (xs : List (Model.TableRust × Nat)) {t t' : Model.TState}
    {rws : List (List E × List E)}, (xs.mapM (rowStep p)).run t = some (rws, t') →
      rws.length = xs.length ∧ ∀ i (h1 : i < rws.length) (h2 : i < xs.length), rws[i].2.length = xs[i].1.width
  | [], t, t', rws, h => by
    simp only [List.mapM_nil, StateT.run, Pure.pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    simp
  | x :: xs, t, t', rws, h => by
    rw [List.mapM_cons] at h
    obtain ⟨r, t1, h1, h⟩ := bind_some_inv h
    obtain ⟨rs, t2, h2, h⟩ := bind_some_inv h
    simp only [StateT.run, Pure.pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    have ih := rows_shape p xs h2
    unfold rowStep at h1
    obtain ⟨vs, t3, h3, h4⟩ := bind_some_inv h1
    simp only [StateT.run, Pure.pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h4
    obtain ⟨rfl, -⟩ := h4
    refine ⟨by simp [ih.1], fun i h1 h2 => ?_⟩
    cases i with
    | zero => exact Model.Returns.nextScalars _ _ _ _ h3
    | succ i => exact ih.2 i (by simpa using h1) (by simpa using h2)

/-- **Step 4 does not panic**, at a bus result of three totals and six rows of three forms whose indices are below
their tables' widths, with no ground at entry. -/
theorem not_tablePhaseFail {l : Model.LayoutRust} {bus : Model.BusResultRust} {t : Model.TState}
    (htab : l.tables = Model.tablesRust) (hH : l.tableLogHeights.length = 6) (hg : Ground0 t)
    (htot : bus.totals.length = 3) (hrow : ∀ row ∈ bus.forms, row.length = 3)
    (hfi : ∀ k (h : k < bus.forms.length), ∀ f ∈ bus.forms[k], ∀ tm ∈ f.terms, ∀ i ∈ tm.1,
      i < (Model.tablesRust.getD k default).width) : ¬ tablePhaseFail l bus t := by
  rintro (h | ⟨_, t1, -, xi, t2, hs, h⟩)
  · exact not_grindFail hg h
  have g2 := sample_ground0 hs
  have hlen : (((Model.powersM (Model.limbs xi) (nConstraintsOf l + 3)).map Model.ofLimbsW).drop
      (nConstraintsOf l)).length = 3 := by simp [Layout.powersM_length]
  rcases h with h | ⟨target, -, h | ⟨ch, c, t₁, hsc, h | ⟨rws, t₃, hrws, -, x, hx, h⟩⟩⟩
  · rw [Model.dotRust_eq (hlen.trans htot.symm)] at h
    cases h
  · exact not_sumcheckFail g2 h
  · exact not_rowsFail _ (sumcheck_ground0 g2 hsc) h
  · obtain ⟨hrl, hrw⟩ := rows_shape _ _ hrws
    rw [htab] at hx hrl hrw
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
    have hT : Model.tablesRust.length = 6 := rfl
    simp only [List.length_zip, List.length_zip, hT, hH] at hi hrl
    have hw := hrw i (by omega) (by simp [hT, hH]; omega)
    simp only [List.getElem_zip] at hw h
    rcases h with ⟨hop, hle⟩ | ⟨f, hf, tm, htm, j, hj, hle⟩ | hne
    · rw [hw, Model.TableRust.width, hop] at hle
      exact absurd hle (by decide)
    · have := hfi i (by omega) f hf tm htm j hj
      rw [hw] at hle
      rw [List.getD_eq_getElem _ _ (by omega)] at this
      omega
    · exact hne (by rw [hlen, hrow _ (List.getElem_mem _)])

/-! ## The public input -/

/-- **`MEMORY_0`'s placement has `log_memory ≥ 1` variables.** -/
theorem memory0Vars : Memory0VarsObligation := by
  rintro n l ⟨lm, rows, hrows, hb⟩ m0 hm0
  have hl := layoutOk hb hrows
  have hv := hl.place 0 m0 hm0
  rw [hl.bus.1] at hv
  have := (Model.buildLayoutRust_bounds hb hrows).logMemory1
  omega

theorem not_publicFail {n : Nat} {l : Model.LayoutRust} {t : Model.TState} (hb : BuiltFor n l) :
    ¬ publicFail l t := by
  rintro ⟨_, _, -, m0, hm0, h0⟩
  exact absurd h0 (Nat.pos_iff_ne_zero.1 (memory0Vars n l hb m0 hm0))

/-! ## The Keccak phase -/

private theorem tablesRust_widths : Model.tablesRust.map (·.width) = [13, 13, 7, 14, 14, 92] := by decide +kernel

/-- **Six rows, row `i` of `TABLE_WIDTHS[i]` values**, from the rows' widths. -/
private theorem evals_shape {evs : List (List E × List E)} (hew : evs.map (·.2.length) = Model.tableWidthsRust) :
    evs.length = 6 ∧ ∀ i (h : i < evs.length), evs[i].2.length = [13, 13, 7, 14, 14, 92].getD i 0 := by
  rw [show Model.tableWidthsRust = [13, 13, 7, 14, 14, 92] by decide +kernel] at hew
  refine ⟨by simpa using congrArg List.length hew, fun i hi => ?_⟩
  rw [List.getD_eq_getElem?_getD, ← hew, List.getElem?_map, List.getElem?_eq_getElem hi]
  rfl

/-- **Six rows, the `KECCAK` row `92` values long.** -/
theorem evalsShape : EvalsShapeObligation := by
  rintro n l bus t t' evs ⟨lm, rows, hrows, hb⟩ h
  obtain ⟨hl6, hw⟩ := evals_shape (returns_tablePhase (layoutOk hb hrows) bus t evs t' h).1
  refine ⟨by rw [hl6]; decide, fun pv hpv => ?_⟩
  rw [List.getElem?_eq_getElem (by rw [hl6]; decide), Option.some.injEq] at hpv
  subst hpv
  rw [hw]
  decide

theorem not_keccakFail {n : Nat} {l : Model.LayoutRust} {bus : Model.BusResultRust} {t t' t6 : Model.TState}
    {evs : List (List E × List E)} (hb : BuiltFor n l) (hevs : (Model.tablePhaseRust l bus).run t = some (evs, t')) :
    ¬ keccakFail l evs t6 := by
  obtain ⟨h1, h2⟩ := evalsShape n l bus t t' evs hb hevs
  rintro (h | ⟨pv, hpv, h | ⟨-, h⟩⟩)
  · omega
  · have := h2 pv hpv
    omega
  · obtain ⟨_, _, -, hb⟩ := hb
    exact not_vkFail (Layout.buildLayoutRust_depth hb) h

/-! ## The column claims -/

theorem foldl_kappas_length (hs : List Nat) : ∀ (ts : List Model.TableRust) (init : List Nat),
    (ts.foldl (fun kappas t => kappas ++ List.replicate t.width (hs.getD t.opcode 0)) init).length =
      init.length + (ts.map (·.width)).sum
  | [], _ => by simp
  | t :: ts, init => by
    rw [List.foldl_cons, foldl_kappas_length hs ts]
    simp
    omega

/-- **A layout `build_layout` made has `158` placements**, one per column. -/
theorem placements_length {len : Nat} {lm : BitVec 64} {rows : List (BitVec 64)} {l : Model.LayoutRust}
    (h : Model.buildLayoutRust len lm rows = some l) : l.placements.length = 158 := by
  obtain ⟨logLength, ps, -, hps, rfl⟩ := Layout.buildLayoutRust_open h
  rw [Layout.mapM_length hps, List.length_zipIdx, Model.columnKappasRust, foldl_kappas_length, tablesRust_widths]
  rfl

theorem busCols (l : Model.LayoutRust) (bc : Model.BytecodeRust) :
    Model.Returns (Model.verifyBusBalanceRust l bc) fun bus => ∀ c ∈ bus.claims, c.column < 4 := by
  unfold Model.verifyBusBalanceRust
  refine Model.Returns.bindAll fun _ => Model.Returns.bindAll fun _ => Model.Returns.bindAll fun _ => ?_
  refine Model.Returns.bindAll fun _ => ?_
  refine Model.Returns.bindAll fun g => ?_
  obtain ⟨countRoot, point, treeValues⟩ := g
  refine Model.Returns.bindAll fun _ => Model.Returns.bindAll fun _ => Model.Returns.bindAll fun _ => ?_
  refine Model.Returns.bindAll fun _ => Model.Returns.bindAll fun _ => Model.Returns.bindAll fun ⟨_, _⟩ => ?_
  refine Model.Returns.bindAll fun _ => Model.Returns.bindAll fun _ => Model.Returns.bindAll fun _ => ?_
  refine Model.Returns.bindAll fun _ => Model.Returns.bindAll fun ⟨_, _⟩ =>
    Model.Returns.bindAll fun ⟨_, _⟩ => ?_
  refine Model.Returns.bindAll fun ⟨_, _⟩ => Model.Returns.pure ?_
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false]
  rintro c (rfl | rfl | rfl | rfl) <;> simp

theorem publicCols (l : Model.LayoutRust) (pi : List (BitVec 8)) :
    Model.Returns (Model.publicInputRust l pi) fun pcs => ∀ c ∈ pcs, c.column < 2 := by
  unfold Model.publicInputRust
  refine Model.Returns.bindAll fun _ => Model.Returns.bindAll fun _ => Model.Returns.bindAll fun _ => ?_
  refine Model.Returns.bindAll fun _ => Model.Returns.bindAll fun _ => Model.Returns.pure ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro c (rfl | rfl) <;> simp

/-- **Every column claim is on a placement**, at the stages `walk` runs. -/
theorem not_extend_of {len : Nat} {lm : BitVec 64} {rows : List (BitVec 64)} {l : Model.LayoutRust}
    {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {t3 t4 t5 t6 : Model.TState} {bus : Model.BusResultRust}
    {evs : List (List E × List E)} {pcs : List ColumnClaim} (hrows : rows.length = 6)
    (hb : Model.buildLayoutRust len lm rows = some l)
    (hbus : (Model.verifyBusBalanceRust l bc).run t3 = some (bus, t4))
    (hevs : (Model.tablePhaseRust l bus).run t4 = some (evs, t5))
    (hpcs : (Model.publicInputRust l pi).run t5 = some (pcs, t6)) (ko : Model.KeccakOpenings) :
    ¬ ExtendClaimsFail (claimsOf bus evs pcs ko) l := by
  rintro ⟨c, hc, hle⟩
  rw [placements_length hb] at hle
  simp only [claimsOf, List.mem_append, List.mem_map] at hc
  rcases hc with ((h | h) | h) | ⟨pw, -, rfl⟩
  · have := busCols l bc _ _ _ hbus c h
    omega
  · obtain ⟨hl6, hw⟩ := evals_shape (returns_tablePhase (layoutOk hb hrows) bus _ _ _ hevs).1
    unfold Model.tableClaimsRust at h
    obtain ⟨x, hx, hc⟩ := List.mem_flatMap.1 h
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
    have hB : Model.globalColumnBasesRust = [5, 18, 31, 38, 52, 66] := by decide +kernel
    simp only [List.length_zip, hB, hl6] at hi
    simp only [List.getElem_zip] at hc
    obtain ⟨⟨v, j⟩, hj, rfl⟩ := List.mem_map.1 hc
    have hjl := List.snd_lt_of_mem_zipIdx hj
    rw [hw i (by omega)] at hjl
    simp only [hB] at hle
    have hi6 : i < 6 := by omega
    interval_cases i <;> simp at hle hjl <;> omega
  · have := publicCols l pi _ _ _ hpcs c h
    omega
  · simp at hle

/-- **Every column claim is on a placement at `extend_desugared`'s call.** -/
theorem extendColumns : ExtendColumnsObligation := by
  intro words bc pi pf l rate claims cs _ h
  unfold stE at h
  obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨y, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨q, -, h⟩ := Option.map_eq_some_iff.1 h
  unfold stD at hx
  obtain ⟨xc, hxc, hx⟩ := Option.bind_eq_some_iff.1 hx
  obtain ⟨⟨pcs, t6⟩, hpcs, hx⟩ := Option.bind_eq_some_iff.1 hx
  obtain ⟨⟨ko, t7⟩, -, hx⟩ := Option.map_eq_some_iff.1 hx
  unfold stC at hxc
  obtain ⟨xb, hxb, hxc⟩ := Option.bind_eq_some_iff.1 hxc
  obtain ⟨⟨evs, t5⟩, hevs, hxc⟩ := Option.map_eq_some_iff.1 hxc
  unfold stB at hxb
  obtain ⟨⟨a, t1⟩, ha, hxb⟩ := Option.bind_eq_some_iff.1 hxb
  obtain ⟨⟨root, t2⟩, -, hxb⟩ := Option.bind_eq_some_iff.1 hxb
  obtain ⟨⟨ood, t3⟩, -, hxb⟩ := Option.bind_eq_some_iff.1 hxb
  obtain ⟨⟨bus, t4⟩, hbus, hxb⟩ := Option.map_eq_some_iff.1 hxb
  subst hxb hxc hx
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, -, rfl, -⟩ := h
  obtain ⟨⟨lm, hbl⟩, hrows, -⟩ := returns_announced bc _ _ _ ha
  exact not_extend_of hrows hbl hbus hevs hpcs ko.1

/-! ## `walk` -/

/-- **`walk` does not panic on a bytecode `Bytecode::new` made.** -/
theorem walkNoFail : WalkNoFailObligation := by
  intro words bc pi pf _ hn hw
  dsimp only [walkFail] at hw
  rcases hw with h | ⟨a, t1, ha, h⟩
  · exact not_nextScalarsFail (walkT0_ground0 bc pi pf) h
  obtain ⟨⟨lm, hbl⟩, hrows, h16, -⟩ := returns_announced bc _ _ _ ha
  have g1 : Ground0 t1 := announced_keepsG bc _ _ _ (walkT0_ground0 bc pi pf) ha
  rcases h with h | ⟨root, t2, hroot, h⟩
  · exact not_nextScalarsFail g1 h
  have g2 := commit_keepsG _ _ _ _ _ g1 hroot
  rcases h with h | ⟨ood, t3, hood, h⟩
  · exact not_readOodFail g2 (by omega) h
  have g3 := readOod_endsG _ _ _ _ _ hood
  rcases h with h | ⟨bus, t4, hbus, h⟩
  · exact not_vbbFail hrows hbl hn g3 h
  have hbuilt : BuiltFor bc.len a.1 := ⟨lm, a.2.1, hrows, hbl⟩
  have htab := Bus.Obligations.buildLayoutRust_tables hbl
  obtain ⟨htot, -, hrow⟩ := returns_busShape htab bc _ _ _ hbus
  rcases h with h | ⟨evs, t5, hevs, h⟩
  · exact not_tablePhaseFail htab (Model.buildLayoutRust_bounds hbl hrows).heights (vbb_ground0 hbus) htot hrow
      (fun k hk => formsIndex _ _ _ _ _ _ _ _ hrows hbl hbus k hk) h
  rcases h with h | ⟨pcs, t6, hpcs, h⟩
  · exact not_publicFail hbuilt h
  rcases h with h | ⟨ko, t7, hko, h⟩
  · exact not_keccakFail hbuilt hevs h
  rcases h with h | ⟨rs, t8, hrs, q, hq, h | h⟩
  · exact not_grindFail (keccakPhase_endsG _ _ _ _ _ hko) h
  · exact not_extend_of hrows hbl hbus hevs hpcs ko.1 h
  · exact not_vsoFail' bc pi ha hroot hood hbus hevs hpcs hko hrs hq h

/-! ## E's propositions -/

example : Rv64mc.ProofF.Walk.Obligations.Memory0VarsObligation := memory0Vars
example : Rv64mc.ProofF.Walk.Obligations.EvalsShapeObligation := evalsShape
example : Rv64mc.ProofF.Walk.Obligations.ExtendColumnsObligation := extendColumns
example : Rv64mc.ProofF.Walk.Obligations.WalkNoFailObligation := walkNoFail

/-! ## Axioms -/

/--
info: 'Rv64mc.ProofF.Walk.Obligations.NoFail.memory0Vars' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms memory0Vars

/--
info: 'Rv64mc.ProofF.Walk.Obligations.NoFail.evalsShape' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms evalsShape

/--
info: 'Rv64mc.ProofF.Walk.Obligations.NoFail.extendColumns' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms extendColumns

/--
info: 'Rv64mc.ProofF.Walk.Obligations.NoFail.walkNoFail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms walkNoFail

end Rv64mc.ProofF.Walk.Obligations.NoFail
