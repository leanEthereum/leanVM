/-
  LeanVM.Guest.B1.Tables.VtC.AHon

  `verify_tables`' honest data: the specification's accepting run of what it mirrors, and the
  values the run fixes.
-/

module

public import LeanVM.Protocol.Verifier.Claims
public import LeanVM.Guest.B1.Tables.VtC.ZDefs
public import LeanVM.Guest.B1.Tables.Vt.SpecPhase
public import LeanVM.Guest.B1.Tables.Vt.SpecBus
public import LeanVM.Guest.B1.Tables.RunF
import LeanVM.Guest.B1.Sumcheck.Run
import LeanVM.Guest.B1.Gkr.Spec
import LeanVM.Guest.B1.Common.Run

/-!
# The honest run

`VtHonest`: the bytecode, the memory's log-size, the public input, the slot point, the bus
point, GKR values and `β`, the tables' row counts, the state `S` the pointer `fs0` names, the
evaluator `ev`, the stream words (the five framework words `xs5`, the bytecode's value `bv`, the
table sumcheck's `xsR`), the tables' evaluations `evsT` (every column, sent in turn: `sentW`) and
the result of the run. `VtHonest.Ok`: the specification's `tablesSeg` accepts them from
`⟨S, []⟩` (`hrun`).

The values the run fixes, explicitly: the slot weights `eq(slots, ·)`, `busH`, the sponge `sB`
after the bytecode's value, the batching challenge `ξ` (a plain squeeze), the state `Sz` after it,
the table sumcheck's target, challenges `pts` and final claim `claimN` (`zcRec`), the sponge `s3`
after the evaluations, the public input's challenge `rm`.

`vt_spec`: an accepting run is this one: the table sumcheck's final check (`terms.1 = claimN`), its
result and final state's capacity. The run splits at known runs (`RunsG.unbind_known`, which ends
at a sponge `Sim` to the known run's); what is not known (the table sumcheck's final check, the
claims) is read off the parts in between (`RunsG.unbind`, `RunsG.require_inv`, `RunsG.ret_inv`).
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Complete (termsPure)

@[expose] public section

/-! ## Determinism -/

/-- **Runs of one program from one sponge on one stream agree.** -/
theorem runsTo_det {α : Type} {p : VerifierProgram α} {s t1 t2 : Fs} {xs1 xs2 r1 r2 : List E}
    {a b : α}
    (h1 : RunsTo p s xs1 a t1) (h2 : RunsTo p s xs2 b t2) (hc : ∃ sp, s.Carries sp)
    (he : xs1 ++ r1 = xs2 ++ r2) : a = b ∧ t1.Sim t2 ∧ r1 = r2 := by
  obtain ⟨ea, et, -, er⟩ := runsToX_det (g := none) h1 h2 hc he
  exact ⟨ea, et, er⟩

/-! ## Runs between grounds, split at known runs -/

/-- Every sponge is carried, with any ground challenge. -/
theorem tcar_self (s : Fs) (g : Option E) : ∃ sp, TCar s g sp := ⟨⟨s.state, s.pend, g⟩, rfl, rfl, rfl⟩

/-- A run between grounds from a sponge is one from any `Sim` sponge, to any `Sim` sponge. -/
theorem RunsG.sim {α : Type} {p : VerifierProgram α} {s s0 t t0 : Fs} {g g' : Option E}
    {xs : List E} {a : α} (h : RunsG p s g xs a t g') (hs : s0.Sim s) (ht : t.Sim t0) :
    RunsG p s0 g xs a t0 g' := by
  intro sp hsp rest os R
  obtain ⟨sp', h1, h2⟩ := h sp ⟨hsp.1.trans hs.1, hsp.2.1.trans hs.2, hsp.2.2⟩ rest os R
  exact ⟨sp', ⟨h1.1.trans ht.1, h1.2.1.trans ht.2, h1.2.2⟩, h2⟩

/-- **An accepting run of a sequence splits at a known run of its first part**, from a `Sim`
sponge: the words agree up to the rests `R1` (what the run leaves unread) and `R2` (what the known
run leaves). -/
theorem RunsG.unbind_known {α β : Type} {p : VerifierProgram α} {f : α → VerifierProgram β}
    {s s0 s'' t : Fs} {g'' : Option E} {xs ys R1 R2 : List E} {a : α} {b : β}
    (h : RunsG (p >>= f) s0 none xs b s'' g'') (hp : RunsTo p s ys a t) (hs : s0.Sim s)
    (he : xs ++ R1 = ys ++ R2) :
    ∃ xs2, xs = ys ++ xs2 ∧ xs2 ++ R1 = R2 ∧ RunsG (f a) t none xs2 b s'' g'' := by
  obtain ⟨a1, xs1, xs2, s1, g1, hx, r1, k1⟩ := RunsG.unbind h (tcar_self _ _)
  obtain ⟨ea, es, eg, er⟩ := RunsG.det r1 (RunsTo.toG (hp.sim hs (Fs.Sim.refl t)))
    (tcar_self _ _) (r1 := xs2 ++ R1) (r2 := R2) (by rw [← List.append_assoc, ← hx, he])
  subst ea eg
  have e1 : xs1 = ys := by
    have e := he
    rw [hx, List.append_assoc, er] at e
    exact List.append_cancel_right e
  subst e1
  exact ⟨xs2, hx, er, RunsG.sim k1 es.symm (Fs.Sim.refl _)⟩

/-! ## The honest data -/

/-- **`verify_tables`' honest data.** -/
structure VtHonest where
  /-- The guest's bytecode. -/
  bc : List K
  /-- The memory's log-size. -/
  lm : ℕ
  /-- The public input. -/
  pi : Digest256
  /-- The slot point. -/
  slots : List E
  /-- The bus point. -/
  point : List E
  /-- The GKR leaf values. -/
  values : List E
  /-- The bus's `β`. -/
  beta : E
  /-- The tables' row counts. -/
  rows : List ℕ
  /-- The state the pointer `fs0` names. -/
  S : KeccakState
  /-- The evaluator. -/
  ev : List K → List E → E → VerifierProgram Unit
  /-- The five framework words. -/
  xs5 : List E
  /-- The bytecode's value at the slot point. -/
  bv : E
  /-- The table sumcheck's round words. -/
  xsR : List E
  /-- The tables' evaluations, table by table. -/
  evsT : List (List E)
  /-- The run's bus result. -/
  bus : BusResult
  /-- The run's claims. -/
  claims : List ColumnClaim
  /-- The state after the run. -/
  S' : KeccakState

namespace VtHonest

variable (H : VtHonest)

/-- The layout. -/
noncomputable def L : Layout := layoutOf H.bc H.lm H.rows

/-- The table sumcheck's rounds: the largest height. -/
def n : ℕ := (tableHeightsOf H.rows).foldl max 0

/-- The sponge at the start. -/
def s0 : Fs := ⟨H.S, []⟩

/-- The sponge after the framework words. -/
def s1 : Fs := H.s0.absorbAll H.xs5 dsObserve

/-- The slot weights. -/
noncomputable def weights : List E := eqKernel H.slots

/-- The sponge after the bytecode's value. -/
def sB : Fs := H.s1.absorb H.bv dsObserve

/-- The bus result. -/
noncomputable def busH : BusResult :=
  vtBus H.L H.weights H.beta H.point H.values (H.xs5.take 3) (H.xs5.getD 3 0) (H.xs5.getD 4 0)
    H.slots H.bv

/-- The batching challenge, a plain squeeze. -/
def ξ : E := H.sB.squeeze.1

/-- The table sumcheck's target. -/
noncomputable def target : E := dot (powers H.ξ nTrees) H.busH.totals

/-- The state the rounds start from. -/
def Sz : KeccakState := H.sB.squeeze.2.state

/-- The rounds' challenges. -/
noncomputable def pts : List E := (List.range H.n).map (zcCh H.Sz H.target H.xsR)

/-- The final claim. -/
noncomputable def claimN : E := (zcRec H.Sz H.target H.xsR H.n).2

/-- The sponge after the rounds. -/
noncomputable def s2 : Fs := ⟨(zcRec H.Sz H.target H.xsR H.n).1, []⟩

/-- The table loop's rows. -/
noncomputable def rowsT : List (Table × ℕ × List Form × E) :=
  vtRows H.L.tableLogHeights H.busH.forms H.busH.point H.pts

/-- The evaluations the proof sends: every table's, table by table. -/
noncomputable def sentW : List E := (List.zip H.rowsT H.evsT).flatMap (·.2)

/-- The sponge after the evaluations. -/
noncomputable def s3 : Fs := H.s2.absorbAll H.sentW dsObserve

/-- The public input's challenge. -/
noncomputable def rm : E := H.s3.squeeze.1

/-- The table loop's result. -/
noncomputable def terms : E × List ColumnClaim :=
  termsPure (powers H.ξ nTrees) H.pts.reverse (List.zip H.rowsT H.evsT) 0 []

/-- The public input's claims. -/
noncomputable def pclaims : List ColumnClaim :=
  List.zipWith (fun column value ↦ ⟨column, H.rm ::
    List.replicate ((H.L.placement memory0).variableCount - 1) 0, value⟩)
    [memory0, memory1, memory2] (([0, 1, 2] : List (Fin 3)).map fun limb ↦
      multilinearEval [ofK ((digestHalves H.pi).1.limb limb),
        ofK ((digestHalves H.pi).2.limb limb)] [H.rm])

/-- The words the run reads. -/
noncomputable def words : List E := H.xs5 ++ [H.bv] ++ H.xsR ++ H.sentW

/-- **The specification's run on the honest data**, its final state aside: what `vt_specR`
reads. -/
structure OkR : Prop where
  hrun : RunsTo (tablesSeg H.ev H.L H.pi H.slots H.beta H.point H.values) H.s0 H.words
    (H.bus, H.claims) ⟨H.S', []⟩
  hx5 : H.xs5.length = 5
  hxR : H.xsR.length = 3 * H.n
  hevl : H.evsT.length = H.rowsT.length
  hevw : ∀ p ∈ List.zip H.rowsT H.evsT, p.2.length = p.1.1.width
  hbv : BytecodeAt H.ev H.L.bytecode (H.point.take H.L.logBytecode ++ H.slots) H.bv

/-- **The specification accepts the honest data.** -/
structure Ok : Prop where
  hrun : RunsTo (tablesSeg H.ev H.L H.pi H.slots H.beta H.point H.values) H.s0 H.words
    (H.bus, H.claims) ⟨H.S', []⟩
  hx5 : H.xs5.length = 5
  hxR : H.xsR.length = 3 * H.n
  hevl : H.evsT.length = H.rowsT.length
  hevw : ∀ p ∈ List.zip H.rowsT H.evsT, p.2.length = p.1.1.width
  hbv : BytecodeAt H.ev H.L.bytecode (H.point.take H.L.logBytecode ++ H.slots) H.bv
  /-- The state after the run is the public input's challenge's permutation, whose run the
  function returns (the run fixes its capacity alone). -/
  hS' : H.S' = H.s3.squeeze.2.state

theorem Ok.toR {H : VtHonest} (h : H.Ok) : H.OkR := ⟨h.hrun, h.hx5, h.hxR, h.hevl, h.hevw, h.hbv⟩

end VtHonest

/-! ## The run is the honest one -/

theorem vt_xs5_split {xs5 : List E} (h : xs5.length = 5) :
    xs5 = xs5.take 3 ++ [xs5.getD 3 0, xs5.getD 4 0] := by
  match xs5, h with
  | [a, b, c, d, e], _ => rfl

/-- The sponge after the five framework words, read as three, one and one. -/
theorem vt_s1_eq {H : VtHonest} (hx5 : H.xs5.length = 5) :
    ((H.s0.absorbAll (H.xs5.take 3) dsObserve).absorb (H.xs5.getD 3 0) dsObserve).absorb
      (H.xs5.getD 4 0) dsObserve = H.s1 := by
  unfold VtHonest.s1
  conv_rhs => rw [vt_xs5_split hx5]
  simp [Fs.absorbAll, List.foldl_append]

/-- The sponge after the five framework words and the bytecode's value. -/
theorem vt_sB_eq {H : VtHonest} (hx5 : H.xs5.length = 5) :
    H.s0.absorbAll (H.xs5.take 3 ++ [H.xs5.getD 3 0, H.xs5.getD 4 0, H.bv]) dsObserve = H.sB := by
  unfold VtHonest.sB VtHonest.s1
  rw [show H.xs5.take 3 ++ [H.xs5.getD 3 0, H.xs5.getD 4 0, H.bv] =
      (H.xs5.take 3 ++ [H.xs5.getD 3 0, H.xs5.getD 4 0]) ++ [H.bv] by simp,
    ← vt_xs5_split hx5]
  simp [Fs.absorbAll, List.foldl_append]

/-- **An accepting run is the honest one**: the table sumcheck's final check, the bus result, the
claims and the final state's capacity. -/
theorem vt_specR {H : VtHonest} (h : H.OkR) :
    H.terms.1 = H.claimN ∧ H.bus = H.busH ∧
      H.claims = H.busH.claims ++ H.terms.2 ++ H.pclaims ∧ capOf H.S' = capOf H.s3.squeeze.2.state := by
  obtain ⟨hrun, hx5, hxR, hevl, hevw, hbv⟩ := h
  -- the bus
  have hb := (vt_busRest_run H.ev H.L H.slots H.beta H.point H.values (H.xs5.take 3)
    (by simp [hx5]) (H.xs5.getD 3 0) (H.xs5.getD 4 0) H.bv H.s0 hbv).of_eq rfl rfl rfl
      (vt_sB_eq hx5)
  unfold tablesSeg at hrun
  obtain ⟨x1, -, ex1, k1⟩ := RunsG.unbind_known (RunsTo.toG hrun) hb (Fs.Sim.refl _)
    (R1 := []) (R2 := H.xsR ++ H.sentW)
    (by unfold VtHonest.words; conv_lhs => rw [vt_xs5_split hx5]
        simp)
  rw [List.append_nil] at ex1
  subst ex1
  -- the table phase: a plain squeeze
  obtain ⟨a2, xs3, xs4', q1, g1, hx3, r2, k2⟩ := RunsG.unbind k1 (tcar_self _ _)
  simp only [tablePhaseClaims] at r2
  obtain ⟨y1, -, ey1, r4⟩ := RunsG.unbind_known r2 (runsTo_sampleE H.sB) (Fs.Sim.refl _)
    (R1 := xs4') (R2 := H.xsR ++ H.sentW) (by rw [List.nil_append, hx3])
  obtain ⟨tc, z1, z2, q2, g2, hz, w1, w2⟩ := RunsG.unbind r4 (tcar_self _ _)
  obtain ⟨ea2, es1, eg1, ez2⟩ := RunsG.ret_inv w2 (tcar_self _ _)
  subst ez2
  rw [List.append_nil] at hz
  subst hz
  -- the table sumcheck
  simp only [tableSumcheckClaims] at w1
  obtain ⟨v1, -, ev1, w3⟩ := RunsG.unbind_known w1 (zc_run H.Sz H.target hxR) (Fs.Sim.refl _)
    (R1 := xs4') (R2 := H.sentW) ey1
  -- the table loop
  have hfst : (List.zip H.rowsT H.evsT).map (·.1) = H.rowsT := List.map_fst_zip (by omega)
  have ht := vt_runsTo_tableTerms (powers H.ξ nTrees) H.pts.reverse (List.zip H.rowsT H.evsT)
    0 [] H.s2 hevw
  rw [hfst] at ht
  obtain ⟨v2, -, ev2, w4⟩ := RunsG.unbind_known w3 ht (Fs.Sim.refl _) (R1 := xs4') (R2 := [])
    (by rw [ev1, List.append_nil]; rfl)
  obtain ⟨-, rfl⟩ := List.append_eq_nil_iff.mp ev2
  obtain ⟨u, o1s, o2s, t6, g6, -, o1, o2⟩ := RunsG.unbind w4 (tcar_self _ _)
  have hreq2 := RunsG.require_inv o1 (tcar_self _ _)
  obtain ⟨-, et6, eg6, -⟩ := RunsG.det o1 (RunsTo.toG (tb_runsTo_require hreq2 H.s3))
    (tcar_self _ _) (r1 := []) (r2 := o1s) (by simp)
  obtain ⟨erc, et7, eg7, -⟩ := RunsG.ret_inv o2 (tcar_self _ _)
  -- the public input
  rw [eg1, eg7, eg6] at k2
  obtain ⟨p1, -, -, k3⟩ := RunsG.unbind_known k2 (vt_publicInputPhase_run H.L H.pi H.s3)
    (es1.trans (et7.trans et6)) (R1 := []) (R2 := []) rfl
  obtain ⟨eres, et9, -, -⟩ := RunsG.ret_inv k3 (tcar_self _ _)
  simp only [Prod.mk.injEq] at eres
  refine ⟨hreq2, eres.1, ?_, et9.1⟩
  rw [eres.2, ea2, erc]
  rfl

/-- `vt_specR` on accepted honest data. -/
theorem vt_spec {H : VtHonest} (h : H.Ok) :
    H.terms.1 = H.claimN ∧ H.bus = H.busH ∧
      H.claims = H.busH.claims ++ H.terms.2 ++ H.pclaims ∧ capOf H.S' = capOf H.s3.squeeze.2.state :=
  vt_specR h.toR

end
end LeanVM.Guest.B1.Tables
