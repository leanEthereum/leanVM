/-
  LeanVM.Guest.B1.Whir.CRecLevels

  The stacked opening's query steps are its honest run's levels, and their Merkle hints are, stream by stream, what each level's `level_queries` pops at the honest witness, level 0 first.
-/

module

public import LeanVM.Guest.B1.Whir.Config
public import LeanVM.Guest.Hints
public import LeanVM.Guest.B1.Whir.CCapsRun
public import LeanVM.Guest.B1.Whir.CHonFields4
public import LeanVM.Guest.B1.Whir.CCapsHints
public import LeanVM.Guest.B1.Whir.CHonFields5
public import LeanVM.Guest.B1.Merkle.LevelPopsP
public import LeanVM.Guest.B1.Whir.CStepsEq

/-!
## Every level's cap depth (`LIG_CAP_DEPTH`) is the hint generator's (`Hints.capDepthOf` of its query count and depth), at every size and rate.
-/

namespace LeanVM.Guest.B1.Whir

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
end LeanVM.Guest.B1.Whir

/-!
## The queries `Hints.recordQueries` records on an accepting run are the run's query steps (`Limits.queryStepsOf`), so a child's Merkle hints (`Hints.merkleHints` of `Hints.childQueries`) are `Hints.levelHints` of its query steps, one level per step.
-/

/-!
# The recorded queries are the query steps

* `RecOk`, `runId_recordQueries`: on a run of `p` to `(a, st')`, `recordQueries p` runs to `(a, Q)` and `st'`, the roots only grow, `Q`'s heights at the final roots and positions are the query steps' (`stepQ`), and the steps' phases are the openings consumed;
* `childQueries_eq`: a child's queries are its deferring verifier's query steps;
* `stepsHints`, `merkleHints_steps`: `Hints.merkleHints` over the steps and the openings they consume is `Hints.levelHints` per step, the first `first`;
* `childMerkleHints_eq`: a child's Merkle hints are `stepsHints true` of its query steps; `levelHints_zip`: a step's level is its phase's.
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.VerifySub (runId_query runId_query_none queryStepsOf_query)
open LeanVM.Node

@[expose] public section

variable {α : Type}

/-- A query step's height and positions. -/
def stepQ (s : ℕ × List (ℕ × Opening)) : ℕ × List ℕ := (s.1, s.2.map Prod.fst)

/-- Recorded queries with their commitments' heights at the roots `R`. -/
def heightsAt (R : List (Digest256 × ℕ × ℕ)) (Q : List (ℕ × List ℕ)) : List (ℕ × List ℕ) :=
  Q.map fun q => ((R[q.1]?.map (·.2.1)).getD 0, q.2)

/-- **What `recordQueries` records on a run of `p` from `st` to `(a, st')`.** -/
def RecOk (p : VerifierProgram α) (st : VerifierProgramState) (a : α) (st' : VerifierProgramState) : Prop :=
  ∃ Q, runId (Hints.recordQueries p) st = some ((a, Q), st') ∧ st.roots <+: st'.roots ∧
    heightsAt st'.roots Q = (Limits.queryStepsOf p st).map stepQ ∧
    st.openings = (Limits.queryStepsOf p st).map (fun s => s.2.map Prod.snd) ++ st'.openings

/-- **`recordQueries` records the run's query steps.** -/
theorem runId_recordQueries : ∀ (p : VerifierProgram α) (st : VerifierProgramState) (a : α)
    (st' : VerifierProgramState), runId p st = some (a, st') → RecOk p st a st'
  | .ret b, st, a, st', h => by
    have e : runId (VerifierProgram.ret b) st = some (b, st) := rfl
    rw [e, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], rfl, List.prefix_refl _, rfl, rfl⟩
  | .fail, _, _, _, h => absurd h (by rintro ⟨⟩)
  | .read k, ⟨⟨S0, P0, g⟩, stream, os, R⟩, a, st', h => by
    match stream, g, h with
    | [], _, h => exact absurd h (by rintro ⟨⟩)
    | _ :: _, some _, h => exact absurd h (by rintro ⟨⟩)
    | x :: xs, none, h => exact runId_recordQueries (k x) _ a st' h
  | .sample k, st, a, st', h => runId_recordQueries (k _) _ a st' h
  | .grind bits k, ⟨⟨S0, P0, g⟩, stream, os, R⟩, a, st', h => by
    match stream, g, h with
    | [], _, h => exact absurd h (by rintro ⟨⟩)
    | _ :: _, some _, h => exact absurd h (by rintro ⟨⟩)
    | n :: xs, none, h =>
      simp only [runId, Compile.runWithHash] at h
      unfold RecOk
      simp only [Hints.recordQueries, runId, Compile.runWithHash, Limits.queryStepsOf]
      generalize absorbNonce (m := Id) keccakF1600 ⟨S0, P0, none⟩ n = N at h ⊢
      obtain ⟨pw, sp'⟩ := N
      change (if powOk bits pw = true then _ else _) = _ at h
      split at h
      · rename_i hp
        obtain ⟨Q, h1, h2, h3, h4⟩ := runId_recordQueries k _ a st' h
        refine ⟨Q, ?_, h2, ?_, ?_⟩
        · change (if powOk bits pw = true then _ else _) = _
          simp only [hp, ↓reduceIte]
          exact h1
        · change _ = List.map stepQ (if powOk bits pw = true then _ else _)
          simp only [hp, ↓reduceIte]
          exact h3
        · change _ = List.map _ (if powOk bits pw = true then _ else _) ++ _
          simp only [hp, ↓reduceIte]
          exact h4
      · exact absurd h (by rintro ⟨⟩)
  | .commit hh ww k, ⟨⟨S0, P0, g⟩, stream, os, R⟩, a, st', h => by
    match stream, g, h with
    | [], _, h => exact absurd h (by rintro ⟨⟩)
    | [_], _, h => exact absurd h (by rintro ⟨⟩)
    | _ :: _ :: _, some _, h => exact absurd h (by rintro ⟨⟩)
    | x0 :: x1 :: xs, none, h =>
      obtain ⟨Q, h1, h2, h3, h4⟩ := runId_recordQueries k _ a st' h
      exact ⟨Q, h1, (List.prefix_append _ _).trans h2, h3, h4⟩
  | .query i ps k, ⟨sp, stream, os, R⟩, a, st', h => by
    cases hR : R[i]? with
    | none =>
      rw [runId_query_none _ _ _ _ (Or.inl hR)] at h
      exact absurd h (by rintro ⟨⟩)
    | some v =>
      obtain ⟨root, height, width⟩ := v
      cases os with
      | nil =>
        rw [runId_query_none _ _ _ _ (Or.inr rfl)] at h
        exact absurd h (by rintro ⟨⟩)
      | cons phase rest =>
        rw [runId_query _ _ _ _ _ _ _ _ hR] at h
        unfold RecOk
        rw [show Hints.recordQueries (VerifierProgram.query i ps k) = VerifierProgram.query i ps fun rows ↦
            (Hints.recordQueries (k rows)).bind fun r ↦ .ret (r.1, (i, ps) :: r.2) from rfl,
          runId_query _ _ _ _ _ _ _ _ hR, queryStepsOf_query _ _ _ _ _ _ _ _ hR]
        split at h
        · rename_i rows hrows
          obtain ⟨Q, h1, h2, h3, h4⟩ := runId_recordQueries (k rows) _ a st' h
          obtain ⟨hlen, -, -, -⟩ := phase_of_some hrows
          obtain ⟨t, ht⟩ := h2
          have hi : i < R.length := (List.getElem?_eq_some_iff.mp hR).1
          refine ⟨(i, ps) :: Q, ?_, ⟨t, ht⟩, ?_, ?_⟩
          · rw [run_bind, h1]; rfl
          · simp only [heightsAt, List.map_cons] at h3 ⊢
            rw [h3, ← ht, List.getElem?_append_left hi, hR, stepQ, List.map_fst_zip (by omega)]
            rfl
          · simp only at h4 ⊢
            rw [List.map_cons, List.cons_append, ← h4, List.map_snd_zip (by omega)]
        · exact absurd h (by rintro ⟨⟩)

/-- **A child's queries are its deferring verifier's query steps**, on an accepting run. -/
theorem childQueries_eq {bytecode : List K} {iv : Digest256} {c : Child} {a : Bool}
    {st' : VerifierProgramState}
    (h : runId (deferringVerifierProgram c.freshClaim bytecode (statementDigest iv c.statement))
      (Coverage.childVerifierStart iv c) = some (a, st')) :
    Hints.childQueries bytecode iv c = (Limits.queryStepsOf (deferringVerifierProgram c.freshClaim bytecode
      (statementDigest iv c.statement)) (Coverage.childVerifierStart iv c)).map stepQ := by
  obtain ⟨Q, h1, -, h3, -⟩ := runId_recordQueries _ _ _ _ h
  unfold Hints.childQueries
  rw [Compile.run_eq_withHash, keccak256With_keccakF1600]
  have h1' : Id.run (Compile.runWithHash (m := Id) keccak256 keccakF1600 (Hints.recordQueries
      (deferringVerifierProgram c.freshClaim bytecode (statementDigest iv c.statement)))
      (Coverage.childVerifierStart iv c)) = some ((a, Q), st') := h1
  rw [h1']
  exact h3

/-- The Merkle hints of query steps: `Hints.levelHints` per step, at its height, query count and phase, the first
`first`. -/
def stepsHints : Bool → List (ℕ × List (ℕ × Opening)) → List (String × Hints.Entry)
  | _, [] => []
  | first, s :: ss => Hints.levelHints first s.1 s.2.length (s.2.map Prod.snd) ++ stepsHints false ss

/-- **`Hints.merkleHints` over query steps and the openings they consume** is `stepsHints`. -/
theorem merkleHints_steps : ∀ (first : Bool) (steps : List (ℕ × List (ℕ × Opening))) (rest : List (List Opening)),
    Hints.merkleHints first (steps.map stepQ) (steps.map (fun s => s.2.map Prod.snd) ++ rest) = stepsHints first steps
  | _, [], _ => by simp [Hints.merkleHints, stepsHints]
  | first, s :: ss, rest => by
    rw [List.map_cons, List.map_cons, List.cons_append, Hints.merkleHints, merkleHints_steps false ss rest, stepsHints,
      stepQ, List.length_map]


/-- **A child's Merkle hints are its query steps' levels**, on an accepting run. -/
theorem childMerkleHints_eq {bytecode : List K} {iv : Digest256} {c : Child} {a : Bool}
    {st' : VerifierProgramState}
    (h : runId (deferringVerifierProgram c.freshClaim bytecode (statementDigest iv c.statement))
      (Coverage.childVerifierStart iv c) = some (a, st')) :
    Hints.merkleHints true (Hints.childQueries bytecode iv c) c.proof.openings =
      stepsHints true (Limits.queryStepsOf (deferringVerifierProgram c.freshClaim bytecode
        (statementDigest iv c.statement)) (Coverage.childVerifierStart iv c)) := by
  obtain ⟨-, -, -, -, h4⟩ := runId_recordQueries _ _ _ _ h
  have ho : c.proof.openings = (Coverage.childVerifierStart iv c).openings := rfl
  rw [childQueries_eq h, ho, h4, merkleHints_steps]

/-- A step at the positions `ps` of the phase `phase`, as long, is the level of `phase`. -/
theorem levelHints_zip (first : Bool) (depth : ℕ) {ps : List ℕ} {phase : List Opening}
    (hlen : phase.length = ps.length) :
    Hints.levelHints first depth (ps.zip phase).length ((ps.zip phase).map Prod.snd) =
      Hints.levelHints first depth ps.length phase := by
  rw [List.length_zip, List.map_snd_zip (by omega), hlen, Nat.min_self]
end
end LeanVM.Guest.B1.Whir

/-!
## On the honest run, each level's hinted cap and flags (`capW`, `flW`) are the hint generator's (`levelCapPushes`) for its phase.
-/

/-!
# The honest run's caps are the generator's

* `HonRun.idx`: a level's openings sit at its positions;
* `HonRun.phase_opens`: each opening's leaf index is below `2^depth` and its path `depth` long;
* `HonRun.capDepth_hints`: the level's cap depth is `Hints.capDepthOf` of its query count and depth;
* `HonRun.capHints`: `capW` and `flW` are `levelCapPushes` of the level's depth, query count and phase.
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

namespace HonRun

variable {μ r : ℕ} {target : E} {S : KeccakState} {root : Digest256} {xs : List E}
  {os : List (List Opening)} {w : WhirEnd} {cfg : List Whir.Level} {Ls : List LvAt}
  (hR : HonRun μ r target S root xs os w cfg Ls)
include hR

/-- **Level `l`'s openings sit at its positions.** -/
theorem idx {l : ℕ} (hl : l < (osCfgR (μ - minOpenLog) (r - 1)).levels.length) :
    (Ls.getD l default).phase.map Opening.leafIndex = (Ls.getD l default).qs μ := by
  have hy := hR.yr
  by_cases hlt : l < (osCfgR (μ - minOpenLog) (r - 1)).yrLevel
  · obtain ⟨rw, W, hd, -, -, -, -, hnext, -⟩ := hR.step hlt
    have hrw : (Ls.getD l default).rw = rw := by unfold LvAt.rw; rw [hd]
    have hqs : (Ls.getD l default).qs μ = W.qs (rsF (Ls.getD l default).level (Ls.getD l default).cap rw)
        (μ - (rsSt (Ls.getD l default).level (Ls.getD l default).s (Ls.getD l default).cap rw).alphas.length)
        (μ - (rsSt (Ls.getD l default).level (Ls.getD l default).s (Ls.getD l default).cap rw).alphas.length +
          (Ls.getD l default).level.logInvRate) (Ls.getD l default).level.queries := by
      unfold LvAt.qs; rw [hd]; simp only [LvAt.F, LvAt.mu, LvAt.dp, LvAt.s1, hrw]
    have hph : (Ls.getD l default).phase = W.phase := by unfold LvAt.phase; rw [hd]
    rw [hqs, hph]
    exact hnext.idx
  · have he : l = (osCfgR (μ - minOpenLog) (r - 1)).yrLevel := by omega
    subst he
    obtain ⟨rw, W, hd, -, -, -, -, hfin, -⟩ := hR.last
    have hrw : (Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).rw = rw := by unfold LvAt.rw; rw [hd]
    have hqs : (Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).qs μ =
        W.qs (rsF (Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).level
          (Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).cap rw)
        (μ - (rsSt (Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).level
          (Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).s
          (Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).cap rw).alphas.length +
          (Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).level.logInvRate)
        (Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).level.queries := by
      unfold LvAt.qs; rw [hd]; simp only [LvAt.F, LvAt.mu, LvAt.dp, LvAt.s1, hrw]
    have hph : (Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).phase = W.phase := by
      unfold LvAt.phase; rw [hd]
    rw [hqs, hph]
    exact hfin.idx

/-- **Level `l`'s openings climb from below `2^depth`, by `depth` siblings.** -/
theorem phase_opens {l : ℕ} (hl : l < (osCfgR (μ - minOpenLog) (r - 1)).levels.length) :
    ∀ o ∈ (Ls.getD l default).phase, o.leafIndex < 2 ^ ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).depth ∧
      o.path.length = ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).depth := by
  obtain ⟨qs, ph, hq, hp, hlen, hok⟩ := hR.opens hl
  have hidx := hR.idx hl
  have hps := hR.qs_lt hl
  rw [hq, hp] at hidx
  rw [hq] at hps
  rw [hp]
  intro o ho
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ho
  have hkq : k < qs.length := by omega
  have hi : ph[k].leafIndex = qs[k] := by
    have := congrArg (·[k]?) hidx
    simp only [List.getElem?_map, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hkq,
      Option.map_some, Option.some.injEq] at this
    exact this
  obtain ⟨-, h2, -⟩ := openOne_facts (hok k hkq hk)
  exact ⟨by rw [hi]; exact hps _ (List.getElem_mem hkq), h2⟩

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
      levelCapPushes ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).depth
        ((Ls.getD l default).qs μ).length (Ls.getD l default).phase := by
  obtain ⟨hcdq, -, -, -, -⟩ := hR.cdpd hl
  have hidx := hR.idx hl
  have hag := hR.agree l (by rw [hR.len]; exact hl) _ _ _ (hR.roots l hl).2
  rw [← hidx, ← List.map_prod_right_eq_zip] at hag
  have hcd := hR.capDepth_hints hl
  rw [levelCapPushes_eq (hR.phase_opens hl) hag, ← hcd, ← hcdq]
  have hcv : (hdOf μ r Ls).cv l = capCell ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).depth
      (atIdx (Ls.getD l default).phase) := by
    show capCellH (heightAt Ls l) _ _ = _
    rw [hR.height_eq hl, capCellH, ← hidx, ← List.map_prod_right_eq_zip]
    rfl
  have hfv : (hdOf μ r Ls).fv l = capFl ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).depth
      (atIdx (Ls.getD l default).phase) (osLvA (osCfgR (μ - minOpenLog) (r - 1)) l).capDepth := by
    show capFlH (heightAt Ls l) _ _ _ = _
    rw [hR.height_eq hl, capFlH, ← hidx, ← List.map_prod_right_eq_zip, hcdq]
    rfl
  rw [capW, flW, hcv, hfv]

end HonRun

end
end LeanVM.Guest.B1.Whir

/-!
## On the honest run, `level_queries`' entries at each level's honest witness are `Hints.levelHints`' for the level's phase, stream by stream.
-/

/-!
# The honest run's levels pop the generator's hints

`HonRun.sameStreams`: `lq_sameStreams` at the honest witness (`capW`, `flW`, the positions, rows and siblings of `osHonest`): level `l`'s entries are `Hints.levelHints (l = 0)` of its depth, its query count and its phase.
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1 LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

namespace HonRun

variable {μ r : ℕ} {target : E} {S : KeccakState} {root : Digest256} {xs : List E}
  {os : List (List Opening)} {w : WhirEnd} {cfg : List Whir.Level} {Ls : List LvAt}
  (hR : HonRun μ r target S root xs os w cfg Ls)
include hR

/-- **Level `l`'s entries at the honest witness are the generator's**, stream by stream. -/
theorem sameStreams {l : ℕ} (hl : l < (osCfgR (μ - minOpenLog) (r - 1)).levels.length) :
    SameStreams (lqCapE (capW Ls μ r l) (flW Ls μ r l) ++
      oqPops (oqSA (osCfgR (μ - minOpenLog) (r - 1)) l)
        (oqW (fun k ↦ ((Ls.getD l default).qs μ).getD k 0)
          (fun k ↦ ((Ls.getD l default).phase.map (·.leaf)).getD k [])
          (fun k ↦ ((Ls.getD l default).phase.map (fun o ↦ o.path.take
            (((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).depth -
              ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).capDepth))).getD k []))
        (oqQA (osCfgR (μ - minOpenLog) (r - 1)) l))
      (Hints.levelHints (decide (l = 0)) ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).depth
        ((Ls.getD l default).qs μ).length (Ls.getD l default).phase) := by
  obtain ⟨hcdq, hpdq, -, hcdd, hQ⟩ := hR.cdpd hl
  obtain ⟨-, hbase, -⟩ := (hR.lvb hl).qsh
  have hidx := hR.idx hl
  have hop := hR.phase_opens hl
  have hst := hR.fld_static l hl
  have hplen : (Ls.getD l default).phase.length = ((Ls.getD l default).qs μ).length := by
    rw [← hidx, List.length_map]
  rw [hQ, ← hplen] at hst
  rw [show oqQA (osCfgR (μ - minOpenLog) (r - 1)) l = (Ls.getD l default).phase.length by rw [hQ, hplen]]
  refine lq_sameStreams (oqSA (osCfgR (μ - minOpenLog) (r - 1)) l)
    (cd := ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).capDepth) ?_ (by omega)
    (by rw [← hR.capDepth_hints hl, hpdq]) (fun k hk => ?_) (fun o ho => ?_) (fun o ho => ?_) (hR.capHints hl)
  · rw [oqSA, oq_base, hbase]
    by_cases h : l = 0 <;> simp [h]
  · have hk' : k < ((Ls.getD l default).qs μ).length := by omega
    have hi : ((Ls.getD l default).qs μ).getD k 0 = ((Ls.getD l default).phase[k]).leafIndex := by
      rw [← hidx, map_getD_eq _ _ _ hk]
    simp only [oqW]
    rw [hi, map_getD_eq _ _ _ hk, map_getD_eq _ _ _ hk, hpdq]
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ho
    have := (hst k hk).2.1
    simp only at this
    rwa [map_getD_eq _ _ _ hk] at this
  · rw [(hop o ho).2, hpdq]
    omega

end HonRun

end
end LeanVM.Guest.B1.Whir

/-!
# The levels' steps and their hints

* `honRunS_of`: every accepting run with agreeing caps has honest data, with the run's query steps `lvSteps μ 0 Ls` of its levels;
* `lvSteps_eq_range`: the steps level by level;
* `lvPops Ls μ r l`: level `l`'s `level_queries` entries at the honest witness (`osHonest`'s);
* `HonRun.steps_sameStreams`: `stepsHints true` of the levels' steps is, stream by stream, their entries in order.
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1 LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- **Every accepting run has its honest data, its query steps its levels'.** -/
theorem honRunS_of {μ r : ℕ} (h1 : minOpenLog ≤ μ) (h2 : μ ≤ 30) (h3 : 1 ≤ r) (h4 : r ≤ 4) {S : KeccakState}
    {root : Digest256} {target : E} {xs : List E} {os : List (List Opening)} {w : WhirEnd} {s' : Fs}
    {roots' : List (Digest256 × ℕ × ℕ)}
    (hrun : RunsWith (whirOpen μ r target) ⟨capOf S, []⟩ xs os [(root, stackShape μ r)] w s' roots')
    (hca : CapsAgree μ r target S xs os root) :
    ∃ cfg Ls, HonRun μ r target S root xs os w cfg Ls ∧
      Limits.queryStepsOf (whirOpen μ r target) ⟨⟨S, [], none⟩, xs, os, [(root, stackShape μ r)]⟩ =
        lvSteps μ 0 Ls := by
  obtain ⟨cfg, hcfg, hL⟩ := whirOpen_honest h1 h2 h3 h4 hrun
  obtain ⟨ds, hD⟩ := LvsRun.data _ _ _ _ _ _ _ _ _ _ hL
  obtain ⟨cfg', hcfg', hC⟩ := candB_sound (candB_all (μ - minOpenLog) (r - 1)
    (by unfold ligNSizes minOpenLog at *; omega) (by omega))
  rw [show μ - minOpenLog + minOpenLog = μ by omega, show r - 1 + 1 = r by omega, hcfg] at hcfg'
  rw [show μ - minOpenLog + minOpenLog = μ by omega, show r - 1 + 1 = r by omega] at hC
  cases hcfg'
  have hA := whirOpen_agree (ladderOk_of h1 h2 h3 h4) hcfg hD hrun hca
  refine ⟨cfg, _, ⟨by unfold minOpenLog at *; omega, by omega, hcfg, hC, lvsAt_run _ _ _ _ _ _ _ _ _ _ _ hD,
    fun i hi ↦ ?_⟩, ?_⟩
  · have := lvsAt_agree _ _ _ _ _ _ _ _ _ _ _ hD hA i hi
    simpa using this
  · have e := runT_of_runsWith hrun (carries_capOf S) [] []
    simp only [List.append_nil] at e
    refine (qstT_eq _ ⟨⟨capOf S, []⟩, none, xs, os, [(root, stackShape μ r)]⟩ ⟨S, [], none⟩
      ⟨rfl, rfl, rfl⟩).trans ?_
    unfold whirOpen at e ⊢
    obtain ⟨cfg', hc', e⟩ := rT_liftOption e
    rw [hcfg, Option.some.injEq] at hc'
    subst hc'
    rw [hcfg]
    exact lvSteps_of_run μ _ cfg 0 _ _ _ xs os w ds _ (carries_capOf S) (ladderOk_of h1 h2 h3 h4 cfg hcfg) hD e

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

/-- The Merkle hints of steps `g k`, `g (k + 1)`, …: each one's level. -/
theorem stepsHints_range' (g : ℕ → ℕ × List (ℕ × Opening)) : ∀ (n k : ℕ),
    stepsHints (decide (k = 0)) ((List.range' k n).map g) =
      (List.range' k n).flatMap fun l ↦ Hints.levelHints (decide (l = 0)) (g l).1 (g l).2.length
        ((g l).2.map Prod.snd)
  | 0, _ => rfl
  | n + 1, k => by
    have ih := stepsHints_range' g n (k + 1)
    rw [show decide (k + 1 = 0) = false by simp] at ih
    rw [List.range'_succ, List.map_cons, List.flatMap_cons, stepsHints, ih]

theorem sameStreams_flatMap' {β : Type} {f g : β → List Pop} :
    ∀ {l : List β}, (∀ x ∈ l, SameStreams (f x) (g x)) → SameStreams (l.flatMap f) (l.flatMap g)
  | [], _ => SameStreams.refl _
  | x :: l, h => by
      rw [List.flatMap_cons, List.flatMap_cons]
      exact (h x List.mem_cons_self).append (sameStreams_flatMap' fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- **Level `l`'s `level_queries` entries at the honest witness**: its cap and flags, then its queries' rows and
walks' children. -/
noncomputable def lvPops (Ls : List LvAt) (μ r l : ℕ) : List Pop :=
  lqCapE (HonRun.capW Ls μ r l) (HonRun.flW Ls μ r l) ++
    oqPops (oqSA (osCfgR (μ - minOpenLog) (r - 1)) l)
      (oqW (fun k ↦ ((Ls.getD l default).qs μ).getD k 0)
        (fun k ↦ ((Ls.getD l default).phase.map (·.leaf)).getD k [])
        (fun k ↦ ((Ls.getD l default).phase.map (fun o ↦ o.path.take
          (((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).depth -
            ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).capDepth))).getD k []))
      (oqQA (osCfgR (μ - minOpenLog) (r - 1)) l)

namespace HonRun

variable {μ r : ℕ} {target : E} {S : KeccakState} {root : Digest256} {xs : List E}
  {os : List (List Opening)} {w : WhirEnd} {cfg : List Whir.Level} {Ls : List LvAt}

/-- **The levels' steps' Merkle hints are their entries**, stream by stream, level 0 first. -/
theorem steps_sameStreams (hR : HonRun μ r target S root xs os w cfg Ls) :
    SameStreams ((List.range (osCfgR (μ - minOpenLog) (r - 1)).levels.length).flatMap (lvPops Ls μ r))
      (stepsHints true (lvSteps μ 0 Ls)) := by
  rw [lvSteps_eq_range, hR.len, List.range_eq_range']
  rw [show stepsHints true _ = _ from stepsHints_range' _ _ 0]
  refine sameStreams_flatMap' fun l hl ↦ ?_
  have hl' : l < (osCfgR (μ - minOpenLog) (r - 1)).levels.length := by
    rw [List.mem_range'] at hl; omega
  have hidx := hR.idx hl'
  have hplen : (Ls.getD l default).phase.length = ((Ls.getD l default).qs μ).length := by
    rw [← hidx, List.length_map]
  have hh : ((Ls.getD l default).R.getD (0 + l) default).2.1 =
      ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).depth := by
    rw [Nat.zero_add]; exact hR.height_eq hl'
  simp only
  rw [hh, levelHints_zip _ _ hplen]
  exact hR.sameStreams hl'

end HonRun

end
end LeanVM.Guest.B1.Whir
