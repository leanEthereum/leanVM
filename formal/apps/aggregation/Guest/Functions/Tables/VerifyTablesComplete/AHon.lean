/-
  Guest.Functions.Tables.VerifyTablesComplete.AHon

  `verify_tables`' honest data: the specification's accepting run of what it mirrors, and the
  values the run fixes.
-/

module

public import Zkvm.Verifier.Claims
public import Guest.Functions.Tables.VerifyTablesComplete.ZDefs
public import Guest.Functions.Tables.VerifyTables.SpecPhase
public import Guest.Functions.Tables.VerifyTables.SpecBus
public import Guest.Functions.Tables.RunF
public import Zkvm.FiatShamir.WithHash
import Guest.Functions.Sumcheck.Run
import Guest.Functions.Gkr.Spec
import Guest.Functions.Common.Run

/-!
# The honest run

`VtHonest`: the bytecode, the memory's log-size, the public input, the slot weights, the bus
point, GKR values and `β`, the tables' row counts, the state `S` the pointer `fs0` names, the
evaluator `ev`, the stream words (the four framework words `xs4`, the bytecode share's ten `bcW`:
the share, the slot sumcheck's eight, the value; the table sumcheck's `xsR`), the tables'
evaluations `evsT` (every column, sent in turn: `sentW`) and the result of the run. `VtHonest.Ok`: the specification's `tablesSeg` accepts them from
`⟨S, []⟩` (`hrun`).

The values the run fixes, explicitly: the slot sumcheck's rounds (`bcRec`, `bcCh`: the sponge and
claim before each round of a plain degree-3 sumcheck, its challenges), the slot point `slots`,
`busH`, the sponge `sB` after the share's value, the batching challenge `ξ` (a plain squeeze), the
state `Sz` after it, the table sumcheck's target, challenges `pts` and final claim `claimN`
(`zcRec`), the sponge `s3` after the evaluations, the public input's challenge `rm`.

`vt_spec`: an accepting run is this one: the slot sumcheck's final check (`bcClaim`), the table
sumcheck's final check (`terms.1 = claimN`), its result and final
state's capacity. The run splits at known runs (`RunsG.unbind_known`, which ends at a sponge
`Sim` to the known run's); what is not known (the share's and the table sumcheck's final checks,
the claims) is read off the parts in between (`RunsG.unbind`, `RunsG.require_inv`,
`RunsG.ret_inv`).
-/

namespace LeanVM.Guest.Functions.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value Common.Parameters
open LeanVM.Protocol Iop Snark Common.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  Common Common.Grinding Common.Transcript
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

/-! ## Runs as equations of the carried run -/

/-- A run is an equation of the carried run, on any rest of the stream, up to the end state's
capacity. -/
theorem RunsTo.runT_eq {α : Type} {p : VerifierProgram α} {s s' : Fs} {xs : List E} {a : α}
    (h : RunsTo p s xs a s') (hc : ∃ sp, s.Carries sp) (rest : List E)
    (os : List (List Opening)) (R : List (Digest256 × ℕ × ℕ × ℕ)) :
    ∃ s'', s''.Sim s' ∧ runT p ⟨s, none, xs ++ rest, os, R⟩ = some (a, ⟨s'', none, rest, os, R⟩) := by
  obtain ⟨sp, hsp⟩ := hc
  obtain ⟨sp', hc', he⟩ := h sp hsp rest os R
  obtain ⟨s'', hr, hc''⟩ := runT_of_runId p ⟨s, none, xs ++ rest, os, R⟩ sp hsp a _ he
  refine ⟨s'', ⟨hc''.1.symm.trans hc'.1, hc''.2.1.symm.trans hc'.2.1⟩, ?_⟩
  rw [hr]
  simp [hc'.2.2]

theorem runT_bind' {α β : Type} (p : VerifierProgram α) (f : α → VerifierProgram β) (st : TSt) :
    runT (p >>= f) st = (runT p st).bind (fun r ↦ runT (f r.1) r.2) := runT_bind p f st

theorem runT_require {c : Prop} [Decidable c] (st : TSt) :
    runT (VerifierProgram.require c) st = if c then some ((), st) else none := by
  unfold VerifierProgram.require
  split <;> rfl

/-! ## The slot sumcheck, honestly -/

/-- The sponge and the claim before round `j` of the plain degree-3 sumcheck from the sponge `s`
and the claim `cl`, round `j` reading `ws[2j], ws[2j+1]` (`c0, c2`). -/
def bcRec (s : Fs) (cl : E) (ws : List E) : ℕ → Fs × E
  | 0 => (s, cl)
  | j + 1 =>
    let r := bcRec s cl ws j
    let c0 := ws.getD (2 * j) 0
    let c2 := ws.getD (2 * j + 1) 0
    let t := (r.1.absorbAll [c0, c2] dsObserve).squeeze
    (t.2, polyEval [c0, r.2 + sumE [c2], c2] t.1)

/-- Round `j`'s challenge. -/
def bcCh (s : Fs) (cl : E) (ws : List E) (j : ℕ) : E :=
  ((bcRec s cl ws j).1.absorbAll [ws.getD (2 * j) 0, ws.getD (2 * j + 1) 0] dsObserve).squeeze.1

theorem bc_slice {ws : List E} {j k : ℕ} (h : 2 * (j + k + 1) ≤ ws.length) :
    (ws.drop (2 * j)).take (2 * (k + 1)) =
      [ws.getD (2 * j) 0, ws.getD (2 * j + 1) 0] ++ (ws.drop (2 * (j + 1))).take (2 * k) := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.getElem_take, List.getElem_drop]
    rcases Nat.lt_or_ge i 2 with hi | hi
    · rw [List.getElem_append_left (by simpa using hi)]
      interval_cases i <;> simp <;> rw [List.getElem?_eq_getElem (by omega)] <;> rfl
    · rw [List.getElem_append_right (by simpa using hi)]
      simp only [List.length_cons, List.length_nil, List.getElem_take, List.getElem_drop]
      congr 1; omega

/-- **The honest rounds are the specification's degree-3 sumcheck.** -/
theorem bc_run (s : Fs) (cl : E) {ws : List E} {n : ℕ} (hl : ws.length = 2 * n) :
    RunsTo (sumcheck cl 3 (List.replicate n none)) s ws
      ((List.range n).map (bcCh s cl ws), (bcRec s cl ws n).2) (bcRec s cl ws n).1 := by
  have key : ∀ k j, j + k = n → RunsTo (sumcheck (bcRec s cl ws j).2 3 (List.replicate k none))
      (bcRec s cl ws j).1 ((ws.drop (2 * j)).take (2 * k))
      ((List.range k).map (fun i ↦ bcCh s cl ws (j + i)), (bcRec s cl ws n).2)
      (bcRec s cl ws n).1 := by
    intro k
    induction k with
    | zero =>
      intro j hj
      obtain rfl : j = n := by omega
      exact runsTo_sumcheck_nil _ _ _
    | succ k ih =>
      intro j hj
      have h1 := runsTo_roundPolyNone (bcRec s cl ws j).1 (bcRec s cl ws j).2
        (ws.getD (2 * j) 0) [ws.getD (2 * j + 1) 0] 3 rfl (by decide)
      have h2 := ih (j + 1) (by omega)
      have e : ((bcRec s cl ws j).1.absorb (ws.getD (2 * j) 0) dsObserve).absorbAll
          [ws.getD (2 * j + 1) 0] dsObserve =
          (bcRec s cl ws j).1.absorbAll [ws.getD (2 * j) 0, ws.getD (2 * j + 1) 0] dsObserve := rfl
      rw [e] at h1
      have h := runsTo_sumcheck_cons h1 h2
      rw [List.replicate_succ, bc_slice (by omega), List.range_succ_eq_map, List.map_cons,
        List.map_map]
      refine h.of_eq rfl rfl ?_ rfl
      rw [Nat.add_zero]
      refine Prod.ext (congrArg₂ List.cons rfl (List.map_congr_left fun i _ => ?_)) rfl
      simp only [Function.comp_apply]
      rw [show j + 1 + i = j + (i + 1) by omega]
  have := key n 0 (by omega)
  simp only [Nat.mul_zero, List.drop_zero, Nat.zero_add] at this
  rw [← hl, List.take_length] at this
  exact this

/-- The bytecode share's words `[S] ++ ws ++ [v]`. -/
theorem bcW_split {bcW : List E} (h : bcW.length = 10) :
    bcW = [bcW.getD 0 0] ++ ((bcW.drop 1).take 8 ++ [bcW.getD 9 0]) := by
  match bcW, h with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9], _ => rfl

theorem bcW_eq {bcW : List E} (h : bcW.length = 10) :
    [bcW.getD 0 0] ++ ((bcW.drop 1).take 8 ++ ([bcW.getD 9 0] ++ ([] ++ []))) = bcW := by
  match bcW, h with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9], _ => rfl

/-- The slot sumcheck's sponge before its rounds: the share absorbed. -/
def bcS0 (s : Fs) (bcW : List E) : Fs := s.absorb (bcW.getD 0 0) dsObserve

/-- The slot sumcheck's rounds' words. -/
def bcWs (bcW : List E) : List E := (bcW.drop 1).take 8

/-- The slot point. -/
def bcSlots (s : Fs) (bcW : List E) : List E :=
  (List.range busBits).map (bcCh (bcS0 s bcW) (bcW.getD 0 0) (bcWs bcW))

/-- The slot sumcheck's final claim. -/
def bcClaim (s : Fs) (bcW : List E) : E := (bcRec (bcS0 s bcW) (bcW.getD 0 0) (bcWs bcW) busBits).2

/-- The sponge after the share's value. -/
def bcEnd (s : Fs) (bcW : List E) : Fs :=
  (bcRec (bcS0 s bcW) (bcW.getD 0 0) (bcWs bcW) busBits).1.absorb (bcW.getD 9 0) dsObserve

theorem bcWs_length {bcW : List E} (h : bcW.length = 10) : (bcWs bcW).length = 2 * busBits := by
  simp [bcWs, h, busBits]

/-- **The bytecode share, honestly**: when its final check holds. -/
theorem bcShare_run (weights low : List E) (s : Fs) {bcW : List E} (hl : bcW.length = 10)
    (hreq : bcClaim s bcW = dot (eqKernel (bcSlots s bcW)) weights * bcW.getD 9 0) :
    RunsTo (bytecodeShare weights low) s bcW (bcW.getD 0 0, low ++ bcSlots s bcW, bcW.getD 9 0)
      (bcEnd s bcW) := by
  have h1 := runsTo_readE s (bcW.getD 0 0)
  have h2 := bc_run (bcS0 s bcW) (bcW.getD 0 0) (bcWs_length hl)
  have h3 := runsTo_readE (bcRec (bcS0 s bcW) (bcW.getD 0 0) (bcWs bcW) busBits).1 (bcW.getD 9 0)
  have h4 := tb_runsTo_require hreq (bcEnd s bcW)
  have h5 := runsTo_ret (bcW.getD 0 0, low ++ bcSlots s bcW, bcW.getD 9 0) (bcEnd s bcW)
  unfold bytecodeShare
  exact RunsTo.of_eq (h1.bind (h2.bind (h3.bind (h4.bind h5)))) rfl (bcW_eq hl) rfl rfl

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

/-- **The bytecode share's final check**, from an accepting run from a sponge `Sim` to `s`. -/
theorem bcShare_inv (weights low : List E) {s s0 : Fs} (hs : s0.Sim s) {bcW : List E}
    (hl : bcW.length = 10) {xs R1 R2 : List E} (he : xs ++ R1 = bcW ++ R2) {r : E × List E × E}
    {st : Fs} {g : Option E} (h : RunsG (bytecodeShare weights low) s0 none xs r st g) :
    bcClaim s bcW = dot (eqKernel (bcSlots s bcW)) weights * bcW.getD 9 0 := by
  have e : bcW ++ R2 = [bcW.getD 0 0] ++ (bcWs bcW ++ ([bcW.getD 9 0] ++ R2)) := by
    conv_lhs => rw [bcW_split hl]
    simp [bcWs]
  rw [e] at he
  unfold bytecodeShare at h
  obtain ⟨x1, -, he1, h1⟩ := RunsG.unbind_known h (runsTo_readE s (bcW.getD 0 0)) hs he
  obtain ⟨x2, -, he2, h2⟩ := RunsG.unbind_known h1
    (bc_run (bcS0 s bcW) (bcW.getD 0 0) (bcWs_length hl)) (Fs.Sim.refl _) he1
  obtain ⟨x3, -, -, h3⟩ := RunsG.unbind_known h2 (runsTo_readE _ (bcW.getD 9 0)) (Fs.Sim.refl _)
    he2
  obtain ⟨u, y1, y2, t4, g4, -, o1, -⟩ := RunsG.unbind h3 (tcar_self _ _)
  exact RunsG.require_inv o1 (tcar_self _ _)

/-! ## The honest data -/

/-- **`verify_tables`' honest data.** -/
structure VtHonest where
  /-- The guest's bytecode. -/
  bc : List K
  /-- The memory's log-size. -/
  lm : ℕ
  /-- The public input. -/
  pi : Digest256
  /-- The slot weights. -/
  weights : List E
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
  /-- The four framework words. -/
  xs4 : List E
  /-- The bytecode share's ten words. -/
  bcW : List E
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

theorem s0_car : ∃ sp, H.s0.Carries sp := ⟨⟨H.S, [], none⟩, rfl, rfl, rfl⟩

/-- The sponge after the framework words. -/
def s1 : Fs := H.s0.absorbAll H.xs4 dsObserve

/-- The share. -/
def share : E := H.bcW.getD 0 0

/-- The bytecode's value. -/
def bv : E := H.bcW.getD 9 0

/-- The slot point. -/
def slots : List E := bcSlots H.s1 H.bcW

/-- The sponge after the share's value. -/
def sB : Fs := bcEnd H.s1 H.bcW

/-- The bus result. -/
noncomputable def busH : BusResult :=
  vtBus H.L H.weights H.beta H.point H.values (H.xs4.take 2) (H.xs4.getD 2 0) (H.xs4.getD 3 0)
    H.share H.slots H.bv

/-- The constraints' count. -/
abbrev nC : ℕ := (tables.map Table.nConstraints).sum

/-- The batching challenge, a plain squeeze (`vtXiBits = 0`). -/
def ξ : E := H.sB.squeeze.1

/-- The table sumcheck's target. -/
noncomputable def target : E := dot ((powers H.ξ (nC + nTrees)).drop nC) H.busH.totals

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
  termsPure ((powers H.ξ (nC + nTrees)).take nC) ((powers H.ξ (nC + nTrees)).drop nC)
    H.pts.reverse (List.zip H.rowsT H.evsT) 0 0 []

/-- The public input's claims. -/
noncomputable def pclaims : List ColumnClaim :=
  List.zipWith (fun column value ↦ ⟨column, H.rm ::
    List.replicate ((H.L.placement memory0).variableCount - 1) 0, value⟩)
    [memory0, memory1] (([0, 1] : List (Fin 2)).map fun limb ↦
      multilinearEval [ofK ((digestHalves H.pi).1.limb limb),
        ofK ((digestHalves H.pi).2.limb limb)] [H.rm])

/-- The words the run reads. -/
noncomputable def words : List E := H.xs4 ++ H.bcW ++ H.xsR ++ H.sentW

/-- **The specification's run on the honest data**, its final state aside: what `vt_bcReqR` and `vt_specR` read. -/
structure OkR : Prop where
  hrun : RunsTo (tablesSeg H.ev H.L H.pi H.weights H.beta H.point H.values) H.s0 H.words
    (H.bus, H.claims) ⟨H.S', []⟩
  hx4 : H.xs4.length = 4
  hbcW : H.bcW.length = 10
  hxR : H.xsR.length = 3 * H.n
  hevl : H.evsT.length = H.rowsT.length
  hevw : ∀ p ∈ List.zip H.rowsT H.evsT, p.2.length = p.1.1.width
  hbv : BytecodeAt H.ev H.L.bytecode (H.point.take H.L.logBytecode ++ H.slots) H.bv

/-- **The specification accepts the honest data.** -/
structure Ok : Prop where
  hrun : RunsTo (tablesSeg H.ev H.L H.pi H.weights H.beta H.point H.values) H.s0 H.words
    (H.bus, H.claims) ⟨H.S', []⟩
  hx4 : H.xs4.length = 4
  hbcW : H.bcW.length = 10
  hxR : H.xsR.length = 3 * H.n
  hevl : H.evsT.length = H.rowsT.length
  hevw : ∀ p ∈ List.zip H.rowsT H.evsT, p.2.length = p.1.1.width
  hbv : BytecodeAt H.ev H.L.bytecode (H.point.take H.L.logBytecode ++ H.slots) H.bv
  /-- The state after the run is the public input's challenge's permutation, whose run the
  function returns (the run fixes its capacity alone). -/
  hS' : H.S' = H.s3.squeeze.2.state

theorem Ok.toR {H : VtHonest} (h : H.Ok) : H.OkR := ⟨h.hrun, h.hx4, h.hbcW, h.hxR, h.hevl, h.hevw, h.hbv⟩

end VtHonest

/-! ## The run is the honest one -/

theorem vt_xs4_split {xs4 : List E} (h : xs4.length = 4) :
    xs4 = xs4.take 2 ++ [xs4.getD 2 0, xs4.getD 3 0] := by
  match xs4, h with
  | [a, b, c, d], _ => rfl

/-- The sponge after the four framework words, read as two, one and one. -/
theorem vt_s1_eq {H : VtHonest} (hx4 : H.xs4.length = 4) :
    ((H.s0.absorbAll (H.xs4.take 2) dsObserve).absorb (H.xs4.getD 2 0) dsObserve).absorb
      (H.xs4.getD 3 0) dsObserve = H.s1 := by
  unfold VtHonest.s1
  conv_rhs => rw [vt_xs4_split hx4]
  simp [Fs.absorbAll, List.foldl_append]

/-- **The share's final check holds** on an accepting run. -/
theorem vt_bcReqR {H : VtHonest} (h : H.OkR) :
    bcClaim H.s1 H.bcW = dot (eqKernel H.slots) H.weights * H.bv := by
  obtain ⟨hrun, hx4, hbcW, -, -, -, -⟩ := h
  unfold tablesSeg at hrun
  obtain ⟨a, xs1, xs2, q1, g1, hx, r1, -⟩ := RunsG.unbind (RunsTo.toG hrun) (tcar_self _ _)
  have he : xs1 ++ xs2 = H.xs4.take 2 ++
      ([H.xs4.getD 2 0] ++ ([H.xs4.getD 3 0] ++ (H.bcW ++ (H.xsR ++ H.sentW)))) := by
    rw [← hx]
    unfold VtHonest.words
    conv_lhs => rw [vt_xs4_split hx4]
    simp
  have r0 := runsTo_readN H.s0 (H.xs4.take 2)
  rw [show (H.xs4.take 2).length = 2 by simp [hx4]] at r0
  unfold busRest at r1
  obtain ⟨y1, -, he1, k1⟩ := RunsG.unbind_known r1 r0 (Fs.Sim.refl _) he
  obtain ⟨y2, -, he2, k2⟩ := RunsG.unbind_known k1 (runsTo_readE _ (H.xs4.getD 2 0))
    (Fs.Sim.refl _) he1
  obtain ⟨y3, -, he3, k3⟩ := RunsG.unbind_known k2 (runsTo_readE _ (H.xs4.getD 3 0))
    (Fs.Sim.refl _) he2
  obtain ⟨b, z1, z2, t4, g4, hz, k4, -⟩ := RunsG.unbind k3 (tcar_self _ _)
  have hs : (((H.s0.absorbAll (H.xs4.take 2) dsObserve).absorb (H.xs4.getD 2 0) dsObserve).absorb
      (H.xs4.getD 3 0) dsObserve).Sim H.s1 := by
    rw [vt_s1_eq hx4]; exact Fs.Sim.refl _
  exact bcShare_inv H.weights _ hs hbcW (R1 := z2 ++ xs2) (R2 := H.xsR ++ H.sentW)
    (by rw [← List.append_assoc, ← hz, he3]) k4

/-- **An accepting run is the honest one**: the slot sumcheck's final check, the
table sumcheck's final check, the bus result, the claims and the final state's capacity. -/
theorem vt_specR {H : VtHonest} (h : H.OkR) :
    bcClaim H.s1 H.bcW = dot (eqKernel H.slots) H.weights * H.bv ∧ H.terms.1 = H.claimN ∧ H.bus = H.busH ∧
      H.claims = H.busH.claims ++ H.terms.2 ++ H.pclaims ∧ capOf H.S' = capOf H.s3.squeeze.2.state := by
  have hreq := vt_bcReqR h
  obtain ⟨hrun, hx4, hbcW, hxR, hevl, hevw, hbv⟩ := h
  -- the bus
  have hsh := RunsTo.of_eq (bcShare_run H.weights (H.point.take H.L.logBytecode) H.s1 hbcW hreq)
    (show H.s1 = H.s0.absorbAll (H.xs4.take 2 ++ [H.xs4.getD 2 0, H.xs4.getD 3 0]) dsObserve by
      unfold VtHonest.s1; rw [← vt_xs4_split hx4]) rfl rfl rfl
  have hb := vt_busRest_run H.ev H.L H.weights H.beta H.point H.values (H.xs4.take 2)
    (by simp [hx4]) (H.xs4.getD 2 0) (H.xs4.getD 3 0) H.share H.bv H.slots H.bcW H.s0 H.sB hsh hbv
  unfold tablesSeg at hrun
  obtain ⟨x1, -, ex1, k1⟩ := RunsG.unbind_known (RunsTo.toG hrun) hb (Fs.Sim.refl _)
    (R1 := []) (R2 := H.xsR ++ H.sentW)
    (by unfold VtHonest.words; rw [← vt_xs4_split hx4]; simp)
  rw [List.append_nil] at ex1
  subst ex1
  -- the table phase: no grind, a plain squeeze
  obtain ⟨a2, xs3, xs4', q1, g1, hx3, r2, k2⟩ := RunsG.unbind k1 (tcar_self _ _)
  have hg : VerifierProgram.grindProofOfWork
      (grindingBits ((tables.map Table.nConstraints).sum + nTrees - 1)) = pure () := by
    rw [VerifierProgram.grindProofOfWork, ite_eq_left vtXiBits_eq]; rfl
  simp only [tablePhaseClaims, hg] at r2
  obtain ⟨y0, -, ey0, r3⟩ := RunsG.unbind_known r2 (runsTo_ret () H.sB) (Fs.Sim.refl _)
    (R1 := xs4') (R2 := H.xsR ++ H.sentW) (by rw [List.nil_append, hx3])
  obtain ⟨y1, -, ey1, r4⟩ := RunsG.unbind_known r3 (runsTo_sampleE H.sB) (Fs.Sim.refl _)
    (R1 := xs4') (R2 := H.xsR ++ H.sentW) (by rw [List.nil_append]; exact ey0)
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
  have ht := vt_runsTo_tableTerms ((powers H.ξ (VtHonest.nC + nTrees)).take VtHonest.nC)
    ((powers H.ξ (VtHonest.nC + nTrees)).drop VtHonest.nC) H.pts.reverse (List.zip H.rowsT H.evsT)
    0 0 [] H.s2 hevw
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
  refine ⟨hreq, hreq2, eres.1, ?_, et9.1⟩
  rw [eres.2, ea2, erc]
  rfl

/-- `vt_bcReqR` on accepted honest data. -/
theorem vt_bcReq {H : VtHonest} (h : H.Ok) : bcClaim H.s1 H.bcW = dot (eqKernel H.slots) H.weights * H.bv :=
  vt_bcReqR h.toR

/-- `vt_specR` on accepted honest data. -/
theorem vt_spec {H : VtHonest} (h : H.Ok) :
    bcClaim H.s1 H.bcW = dot (eqKernel H.slots) H.weights * H.bv ∧ H.terms.1 = H.claimN ∧ H.bus = H.busH ∧
      H.claims = H.busH.claims ++ H.terms.2 ++ H.pclaims ∧ capOf H.S' = capOf H.s3.squeeze.2.state :=
  vt_specR h.toR

end
end LeanVM.Guest.Functions.Tables
