/-
  Guest.Functions.Whir.CRecLevels

  The stacked opening's query steps are its honest run's levels, and their Merkle hints are, stream by stream, what each level's `level_queries` pops at the honest witness, level 0 first.
-/

module

public import Guest.Functions.Whir.Config
public import Guest.Hints
import Guest.Functions.Whir.CStepsAgree
public import Guest.Functions.Whir.CHonFields4
import Guest.Functions.Whir.CCapsHints
import Guest.Functions.Merkle.LevelPopsP
public import Guest.Functions.Whir.CStepsEq
import Guest.Functions.Whir.CHonBodyRun0
public import Guest.Functions.Place.LqAtOP
public import Guest.Functions.Whir.CompleteIface
import Guest.Functions.Whir.CHonFields0
import Guest.Functions.VerifySub.RunId
import Guest.Functions.Whir.FactsAll
import Mathlib.Data.List.GetD

/-!
## Every level's cap depth (`LIG_CAP_DEPTH`) is the hint generator's (`Hints.capDepthOf` of its query count and depth), at every size and rate.
-/

namespace LeanVM.Guest.Functions.Whir

@[expose] public section

/-- Every level's cap depth is the generator's, at every size and rate. -/
def capDepthB : Bool :=
  (List.range ligNSizes).all fun m => (List.range 4).all fun ri =>
    (osLevelsR m ri).all fun lv => lv.capDepth == Hints.capDepthOf lv.queries lv.depth

theorem capDepthB_ok : capDepthB = true := by decide +kernel

/-- **A level's cap depth is the generator's.** -/
theorem capDepth_eq {m ri : ℕ} (hm : m < ligNSizes) (hr : ri < 4) {lv : OsLv} (hl : lv ∈ osLevelsR m ri) :
    lv.capDepth = Hints.capDepthOf lv.queries lv.depth := by
  have h := capDepthB_ok
  simp only [capDepthB, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h m hm ri hr lv hl

end
end LeanVM.Guest.Functions.Whir

/-!
## The openings a typed run reads are its query steps' phases (`Limits.queryStepsOf`), so a child's Merkle hints (`Hints.merkleHints` of its openings) are its query steps' levels.
-/

/-!
# The openings read are the query steps'

* `queryStepsOf_openings`: on a run of `p` from `st` to `st'`, `st`'s openings are the query steps' phases, then `st'`'s;
* `stepsHints`: `Hints.merkleHints` of the steps' phases;
* `childMerkleHints_eq`: a child's Merkle hints are `stepsHints true` of its query steps.
-/

namespace LeanVM.Guest.Functions.Whir

open Common LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.Functions
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.Functions.VerifySub (runId_query runId_query_none queryStepsOf_query)
open LeanVM.Node
open Common.Transcript
open Iop

@[expose] public section

variable {α : Type}

/-- **A run's openings are its query steps' phases**, then the openings left. -/
theorem queryStepsOf_openings : ∀ (p : VerifierProgram α) (st : TypedState) (a : α)
    (st' : TypedState), runId p st = some (a, st') →
    st.openings = (Limits.queryStepsOf p st).map (fun s => s.2.map Prod.snd) ++ st'.openings
  | .ret b, st, a, st', h => by
    have e : runId (VerifierProgram.ret b) st = some (b, st) := rfl
    rw [e, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | .fail, _, _, _, h => absurd h (by rintro ⟨⟩)
  | .read k, ⟨⟨S0, P0, g⟩, stream, os, R⟩, a, st', h => by
    match stream, g, h with
    | [], _, h => exact absurd h (by rintro ⟨⟩)
    | _ :: _, some _, h => exact absurd h (by rintro ⟨⟩)
    | x :: xs, none, h => exact queryStepsOf_openings (k x) _ a st' h
  | .sample k, st, a, st', h => queryStepsOf_openings (k _) _ a st' h
  | .grind bits k, ⟨⟨S0, P0, g⟩, stream, os, R⟩, a, st', h => by
    match stream, g, h with
    | [], _, h => exact absurd h (by rintro ⟨⟩)
    | _ :: _, some _, h => exact absurd h (by rintro ⟨⟩)
    | n :: xs, none, h =>
      simp only [runId, runTyped] at h
      simp only [Limits.queryStepsOf]
      generalize absorbNonce (m := Id) keccakF1600 ⟨S0, P0, none⟩ n = N at h ⊢
      obtain ⟨pw, sp'⟩ := N
      change (if powOk bits pw = true then _ else _) = _ at h
      split at h
      · rename_i hp
        have h4 := queryStepsOf_openings k _ a st' h
        change _ = List.map _ (if powOk bits pw = true then _ else _) ++ _
        simp only [hp, ↓reduceIte]
        exact h4
      · exact absurd h (by rintro ⟨⟩)
  | .commit hh ww rr k, ⟨⟨S0, P0, g⟩, stream, os, R⟩, a, st', h => by
    match stream, g, h with
    | [], _, h => exact absurd h (by rintro ⟨⟩)
    | [_], _, h => exact absurd h (by rintro ⟨⟩)
    | _ :: _ :: _, some _, h => exact absurd h (by rintro ⟨⟩)
    | x0 :: x1 :: xs, none, h => exact queryStepsOf_openings k _ a st' h
  | .query i ps k, ⟨sp, stream, os, R⟩, a, st', h => by
    cases hR : R[i]? with
    | none =>
      rw [runId_query_none _ _ _ _ (Or.inl hR)] at h
      exact absurd h (by rintro ⟨⟩)
    | some v =>
      obtain ⟨root, height, width, row⟩ := v
      cases os with
      | nil =>
        rw [runId_query_none _ _ _ _ (Or.inr rfl)] at h
        exact absurd h (by rintro ⟨⟩)
      | cons phase rest =>
        rw [runId_query _ _ _ _ _ _ _ _ hR] at h
        rw [queryStepsOf_query _ _ _ _ _ _ _ _ hR]
        split at h
        · rename_i rows hrows
          have h4 := queryStepsOf_openings (k rows) _ a st' h
          obtain ⟨hlen, -, -, -, -⟩ := phase_of_some hrows
          simp only at h4 ⊢
          rw [List.map_cons, List.cons_append, ← h4, List.map_snd_zip (by omega)]
        · exact absurd h (by rintro ⟨⟩)

/-- The Merkle hints of query steps: each step's phase's level (`Hints.merkleHints`), the first
`first`, its leaves led by `zeros` zero words. -/
def stepsHints (first : Bool) (zeros : ℕ) (steps : List (ℕ × List (ℕ × Opening))) :
    List (String × Hints.Entry) :=
  Hints.merkleHints first zeros (steps.map fun s => s.2.map Prod.snd)

/-- **A child's Merkle hints are its query steps' levels**, on a run that reads every opening. -/
theorem childMerkleHints_eq {bytecode : List K} {iv : Digest256} {c : Child} {a : Bool}
    {st' : TypedState} (zeros : ℕ)
    (h : runId (deferringVerifierProgram c.freshClaim bytecode (statementDigest iv c.statement))
      (Coverage.childVerifierStart bytecode iv c) = some (a, st')) (hst : st'.openings = []) :
    Hints.merkleHints true zeros (Coverage.childOpenings bytecode iv c) =
      stepsHints true zeros (Limits.queryStepsOf (deferringVerifierProgram c.freshClaim bytecode
        (statementDigest iv c.statement)) (Coverage.childVerifierStart bytecode iv c)) := by
  have h4 := queryStepsOf_openings _ _ _ _ h
  have ho : Coverage.childOpenings bytecode iv c =
      (Coverage.childVerifierStart bytecode iv c).openings := rfl
  rw [ho, h4, hst, List.append_nil, stepsHints]

end
end LeanVM.Guest.Functions.Whir

/-!
## On the honest run, each level's hinted cap and flags (`capW`, `flW`) are the hint generator's (`Hints.capPushes`) for its opened positions.
-/

/-!
# The honest run's caps are the generator's

* `HonRun.capDepth_hints`: the level's cap depth is `Hints.capDepthOf` of its query count and depth;
* `HonRun.capHints`: `capW` and `flW` are `Hints.capPushes` of the level's depth, cap depth and opened positions.
-/

namespace LeanVM.Guest.Functions.Whir

open Common LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.Functions
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Iop
open Common.Transcript

@[expose] public section

namespace HonRun

variable {μ r lanes : ℕ} {target : E} {S : KeccakState} {root : Digest256} {xs : List E}
  {os : List (List Opening)} {w : WhirEnd} {cfg : List Pcs.Parameters.Whir.Level} {Ls : List LvAt}
  (hR : HonRun μ r lanes target S root xs os w cfg Ls)
include hR

/-- **Level `l`'s cap depth is the generator's** for its query count. -/
theorem capDepth_hints {l : ℕ} (hl : l < (osCfgR (μ - minOpenLog) (r - 1)).levels.length) :
    ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).capDepth =
      Hints.capDepthOf ((Ls.getD l default).qs μ).length ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).depth := by
  have hmem : (osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default ∈ osLevelsR (μ - minOpenLog) (r - 1) := by
    rw [List.getD_eq_getElem _ _ hl]; exact List.getElem_mem hl
  have hcd := capDepth_eq (by have := hR.m11; unfold ligNSizes; omega) (by have := hR.r4; omega) hmem
  rw [← (hR.lvb hl).q, ← LvAt.qs_length] at hcd
  exact hcd

/-- **Level `l`'s hinted cap and flags are the generator's.** -/
theorem capHints {l : ℕ} (hl : l < (osCfgR (μ - minOpenLog) (r - 1)).levels.length) :
    [("merkle_caps", capW Ls μ r l), ("merkle_cap_active", flW Ls μ r l)] =
      Hints.capPushes ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).depth
        (Hints.capDepthOf ((Ls.getD l default).qs μ).length ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).depth)
        ((Hints.openedPositions (Ls.getD l default).phase).map (·.1)) := by
  obtain ⟨hcv, hfv⟩ : (hdOf μ r 0 Ls).cv l = _ ∧ (hdOf μ r 0 Ls).fv l = _ := hR.cv_eq hl
  rw [opened_capPushes (hR.phase_opens hl) (hR.agreeAt hl), ← hR.capDepth_hints hl, capW, flW, hcv, hfv]

end HonRun

end
end LeanVM.Guest.Functions.Whir

/-!
# The levels' steps and their hints

* `honRunS_of`: every accepting run with agreeing caps has honest data, with the run's query steps `lvSteps μ 0 Ls` of its levels;
* `lvSteps_eq_range`: the steps level by level;
* `lvZeros lanes l`: the zero words leading level `l`'s leaves;
* `lvPops Ls μ r lanes l`: level `l`'s `level_queries` entries at the honest witness (`osHonest`'s);
* `HonRun.sameStreams`: they are `Hints.levelHintsAt (l = 0)` of the level's zeros, depth, query count and phase, stream by stream (`lq_sameStreams`);
* `HonRun.levelHints_eq`: a level's hints, its depth and query count named;
* `HonRun.steps_sameStreams`: `stepsHints true` of the levels' steps is, stream by stream, their entries in order.
-/

namespace LeanVM.Guest.Functions.Whir

open LeanVM.Guest.Memory LeanVM.Parameters Common.Parameters Pcs.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest
  LeanVM.Guest.Functions LeanVM.Guest.Memory Common Common.Parameters
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  Common Common.Transcript
open Iop

@[expose] public section

/-- **The levels' steps, level by level.** -/
theorem lvSteps_eq_range (logN : ℕ) : ∀ (Ls : List LvAt) (index : ℕ),
    lvSteps logN index Ls = (List.range Ls.length).map fun l =>
      (((Ls.getD l default).R.getD (index + l) default).2.1,
        ((Ls.getD l default).qs logN).zip (Ls.getD l default).phase)
  | [], _ => rfl
  | L :: Ls, index => by
    rw [lvSteps, lvSteps_eq_range logN Ls (index + 1), List.length_cons, List.range_succ_eq_map, List.map_cons,
      List.map_map]
    simp only [List.getD_cons_zero, Nat.add_zero, List.cons.injEq, true_and]
    refine List.map_congr_left fun l _ ↦ ?_
    simp only [Function.comp_apply, List.getD_cons_succ, show index + 1 + l = index + (l + 1) by omega]

/-- **Every accepting run has its honest data, its query steps its levels'.** -/
theorem honRunS_of {μ r lanes : ℕ} (h1 : minOpenLog ≤ μ) (h2 : μ ≤ 30) (h3 : 1 ≤ r) (h4 : r ≤ 4)
    (hlanes : lanes ≤ 2 ^ Whir.initialFold) {S : KeccakState}
    {root : Digest256} {target : E} {xs : List E} {os : List (List Opening)} {w : WhirEnd} {s' : Fs}
    {roots' : List (Digest256 × ℕ × ℕ × ℕ)}
    (hrun : RunsWith (whirOpen μ r target) ⟨S, []⟩ xs os [(root, stackRow μ r lanes)] w s' roots')
    (hca : StepsAgree μ r lanes target S xs os root) :
    ∃ cfg Ls, HonRun μ r lanes target S root xs os w cfg Ls ∧
      Limits.queryStepsOf (whirOpen μ r target) ⟨⟨S, [], none⟩, xs, os, [(root, stackRow μ r lanes)]⟩ =
        lvSteps μ 0 Ls := by
  obtain ⟨cfg, hcfg, hL⟩ := whirOpen_honest h1 h2 h3 h4 hlanes hrun
  obtain ⟨ds, hD⟩ := LvsRun.data _ _ _ _ _ _ _ _ _ _ hL
  obtain ⟨cfg', hcfg', hC⟩ := candB_sound (candB_all (μ - minOpenLog) (r - 1)
    (by unfold ligNSizes minOpenLog at *; omega) (by omega))
  rw [show μ - minOpenLog + minOpenLog = μ by omega, show r - 1 + 1 = r by omega, hcfg] at hcfg'
  rw [show μ - minOpenLog + minOpenLog = μ by omega, show r - 1 + 1 = r by omega] at hC
  cases hcfg'
  have hsteps : Limits.queryStepsOf (whirOpen μ r target)
      ⟨⟨S, [], none⟩, xs, os, [(root, stackRow μ r lanes)]⟩ =
      lvSteps μ 0 (lvsAt μ 0 cfg ⟨target, [], []⟩ S [(root, stackRow μ r lanes)] xs os ds) := by
    obtain ⟨_, -, e⟩ := runT_of_runsWith hrun (carries_state S) [] []
    simp only [List.append_nil] at e
    refine (qstT_eq _ ⟨⟨S, []⟩, none, xs, os, [(root, stackRow μ r lanes)]⟩ ⟨S, [], none⟩
      ⟨rfl, rfl, rfl⟩).trans ?_
    unfold whirOpen at e ⊢
    obtain ⟨cfg', hc', e⟩ := rT_liftOption e
    rw [hcfg, Option.some.injEq] at hc'
    subst hc'
    rw [hcfg]
    exact lvSteps_of_run μ _ cfg 0 _ _ _ xs os w ds _ (carries_state S) (ladderOk_of h1 h2 h3 h4 cfg hcfg) hD e
  set Ls := lvsAt μ 0 cfg ⟨target, [], []⟩ S [(root, stackRow μ r lanes)] xs os ds
  refine ⟨cfg, Ls, ⟨by unfold minOpenLog at *; omega, by omega, hcfg, hC, lvsAt_run _ _ _ _ _ _ _ _ _ _ _ hD,
    fun i hi root height width row hR ↦ ?_⟩, hsteps⟩
  -- level `i`'s step is among the run's, whose openings all agree
  have hmem : (((Ls.getD i default).R.getD (0 + i) default).2.1,
      ((Ls.getD i default).qs μ).zip (Ls.getD i default).phase) ∈ lvSteps μ 0 Ls := by
    rw [lvSteps_eq_range]
    exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
  have hm := hca _ (hsteps ▸ hmem)
  rwa [Nat.zero_add, List.getD_eq_getElem?_getD, hR] at hm

/-- The zero words leading level `l`'s leaves: at level 0, the lanes the stack's commitment leaves
out of its `lanes`. -/
def lvZeros (lanes l : ℕ) : ℕ := if l = 0 then 2 ^ Whir.initialFold - lanes else 0

/-- The Merkle hints of steps `g k`, `g (k + 1)`, …: each one's level. -/
theorem stepsHints_range' (lanes : ℕ) (g : ℕ → ℕ × List (ℕ × Opening)) : ∀ (n k : ℕ),
    stepsHints (decide (k = 0)) (lvZeros lanes k) ((List.range' k n).map g) =
      (List.range' k n).flatMap fun l ↦ Hints.levelHints (decide (l = 0)) (lvZeros lanes l)
        ((g l).2.map Prod.snd)
  | 0, _ => rfl
  | n + 1, k => by
    have ih := stepsHints_range' lanes g n (k + 1)
    rw [show decide (k + 1 = 0) = false by simp, show lvZeros lanes (k + 1) = 0 by simp [lvZeros]] at ih
    unfold stepsHints at ih ⊢
    rw [List.range'_succ, List.map_cons, List.map_cons, List.flatMap_cons, Hints.merkleHints, ih]

theorem sameStreams_flatMap' {β : Type} {f g : β → List Pop} :
    ∀ {l : List β}, (∀ x ∈ l, SameStreams (f x) (g x)) → SameStreams (l.flatMap f) (l.flatMap g)
  | [], _ => SameStreams.refl _
  | x :: l, h => by
      rw [List.flatMap_cons, List.flatMap_cons]
      exact (h x List.mem_cons_self).append (sameStreams_flatMap' fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- **Level `l`'s `level_queries` entries at the honest witness**: its cap, flags and distinct
positions' count, its opened positions' walks, their rows past the `lvZeros lanes l` leading zeros,
then its repeats. -/
noncomputable def lvPops (Ls : List LvAt) (μ r lanes l : ℕ) : List Pop :=
  lqPopsE (oqSA (osCfgR (μ - minOpenLog) (r - 1)) l) ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).queries
    (lvZeros lanes l) (HonRun.capW Ls μ r l) (HonRun.flW Ls μ r l) (HonRun.ndW Ls l)
    (opSlot (Ls.getD l default).phase) (opTie (Ls.getD l default).phase (oqSA (osCfgR (μ - minOpenLog) (r - 1)) l).pd)
    (opPos (Ls.getD l default).phase) (opRow (Ls.getD l default).phase) (HonRun.sibsW Ls μ r l)
    (fun q ↦ (opRep (Ls.getD l default).phase q).1) (fun q ↦ (opRep (Ls.getD l default).phase q).2)

namespace HonRun

variable {μ r lanes : ℕ} {target : E} {S : KeccakState} {root : Digest256} {xs : List E}
  {os : List (List Opening)} {w : WhirEnd} {cfg : List Whir.Level} {Ls : List LvAt}

/-- **A level's hints, its depth and its query count named.** -/
theorem levelHints_eq (hR : HonRun μ r lanes target S root xs os w cfg Ls) {l : ℕ}
    (hl : l < (osCfgR (μ - minOpenLog) (r - 1)).levels.length) (first : Bool) (zeros : ℕ) :
    Hints.levelHints first zeros (Ls.getD l default).phase =
      Hints.levelHintsAt first zeros ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).depth
        ((Ls.getD l default).qs μ).length (Ls.getD l default).phase := by
  have hplen : (Ls.getD l default).phase.length = ((Ls.getD l default).qs μ).length := by
    rw [← hR.idx hl, List.length_map]
  have hq0 := hR.br_q0 l hl
  have hpo := hR.phase_opens hl
  obtain ⟨o, ph, hph⟩ : ∃ o ph, (Ls.getD l default).phase = o :: ph :=
    List.exists_cons_of_ne_nil fun h ↦ by rw [h, List.length_nil] at hplen; omega
  unfold Hints.levelHints
  rw [hplen]
  rw [hph] at hpo ⊢
  simp only [List.head?_cons, Option.map_some, Option.getD_some, (hpo o List.mem_cons_self).2]

/-- **Level `l`'s entries at the honest witness are the generator's**, stream by stream. -/
theorem sameStreams (hR : HonRun μ r lanes target S root xs os w cfg Ls) {l : ℕ}
    (hl : l < (osCfgR (μ - minOpenLog) (r - 1)).levels.length) :
    SameStreams (lvPops Ls μ r lanes l)
      (Hints.levelHintsAt (decide (l = 0)) (lvZeros lanes l)
        ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).depth
        ((Ls.getD l default).qs μ).length (Ls.getD l default).phase) := by
  obtain ⟨hpd, -, hcdd, hbase⟩ := hR.cdpd hl
  have hsib : sibsW Ls μ r l = fun j ↦ (opPath (Ls.getD l default).phase j).take (oqSA (osCfgR (μ - minOpenLog) (r - 1)) l).pd := by
    funext j; rw [sibsW, hpd]
  rw [lvPops, hsib]
  refine lq_sameStreams (oqSA (osCfgR (μ - minOpenLog) (r - 1)) l) ?_ ?_ (fun hb ↦ ?_) ?_ (hR.nd_reps hl)
    (fun j hj ↦ (hR.fld_op hl hj).2.2.2) (fun j hj ↦ ?_) (hR.capHints hl)
  · rw [hbase]
    by_cases h : l = 0 <;> simp [lvBase, h]
  · rw [hbase, lvBase]
    split <;> omega
  · rw [hbase] at hb
    by_cases h : l = 0
    · exact absurd (by simp [lvBase, h]) hb
    · simp [lvZeros, h]
  · rw [← hR.capDepth_hints hl, hpd]
  · obtain ⟨o, ho, -, -, -, -, e3⟩ := hR.opAt hl hj
    rw [← e3, (hR.phase_opens hl o ho).2, hpd]
    omega

/-- **The levels' steps' Merkle hints are their entries**, stream by stream, level 0 first. -/
theorem steps_sameStreams (hR : HonRun μ r lanes target S root xs os w cfg Ls) :
    SameStreams ((List.range (osCfgR (μ - minOpenLog) (r - 1)).levels.length).flatMap (lvPops Ls μ r lanes))
      (stepsHints true (2 ^ Whir.initialFold - lanes) (lvSteps μ 0 Ls)) := by
  rw [lvSteps_eq_range, hR.len, List.range_eq_range']
  rw [show stepsHints true (2 ^ Whir.initialFold - lanes) _ = _ from stepsHints_range' lanes _ _ 0]
  refine sameStreams_flatMap' fun l hl ↦ ?_
  have hl' : l < (osCfgR (μ - minOpenLog) (r - 1)).levels.length := by
    rw [List.mem_range'] at hl; omega
  have hplen : (Ls.getD l default).phase.length = ((Ls.getD l default).qs μ).length := by
    rw [← hR.idx hl', List.length_map]
  simp only
  rw [List.map_snd_zip (by omega), hR.levelHints_eq hl']
  exact hR.sameStreams hl'

end HonRun

end
end LeanVM.Guest.Functions.Whir
