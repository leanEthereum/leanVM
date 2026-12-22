/-
  LeanVM.Guest.B1.Whir.CInvLevel

  A non-final level after its folds (`levelNext`), read backwards from an accepting run.
-/

module

public import LeanVM.Protocol.KeccakHash
import LeanVM.Guest.B1.Whir.CInvRound
public import LeanVM.Guest.B1.Whir.CInv
public import LeanVM.Guest.B1.Whir.Squeezes
public import LeanVM.Guest.B1.Whir.Commit
public import LeanVM.Guest.B1.Whir.LevelSpec
import LeanVM.Guest.B1.Common.Phase
import LeanVM.Protocol.Compile.Prog

/-!
# A non-final level, backwards

`NextW`: what a non-final level reads after its folds: the next root's halves `x0, x1`, the OOD
value `y0`, the query nonce `nq` and its phase of openings; `NextW.ood`, `NextW.qS`, `NextW.qs`,
`NextW.F3`, `NextW.lam`: the OOD point, the query grind's permutation, the positions, the sponge
after the positions' squeezes, `λ` (`levelNext_run`'s vocabulary).

`levelNext_inv`: an accepting run of `levelNext` from a carried sponge read a `NextW` with
`NextOk` (the halves' zero top limbs, the query grind passing, the phase opening at the
positions); it returns the glued state and roots `levelNext_run` names, its sponge `Sim` to that
run's.
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Tables (TSt runT TCar runT_of_runId runId_of_runT tcar_none)

@[expose] public section

variable {α : Type}

/-! ## More primitives -/

theorem runTc_commitB {hh ww rr : ℕ} {f : Unit → VerifierProgram α} {st : TSt} {r : α × TSt}
    (h : runTc ((VerifierProgram.readCommitment hh ww rr).bind f) st = some r) :
    ∃ x0 x1 xs, st.stream = x0 :: x1 :: xs ∧ st.ground = none ∧ (x0.limb 2 = 0 ∧ x1.limb 2 = 0) ∧
      runTc (f ()) ⟨(st.sponge.absorb x0 dsObserve).absorb x1 dsObserve, none, xs, st.openings,
        st.roots ++ [(digestFromHalves (x0, x1), hh, ww, rr)]⟩ = some r :=
  runTc_commit (k := f ()) h

theorem runTc_queryB {i : ℕ} {ps : List ℕ} {f : List (List K) → VerifierProgram α} {st : TSt}
    {r : α × TSt} (h : runTc ((VerifierProgram.queryOpenings i ps).bind f) st = some r) :
    ∃ root height width row phase rest rows, st.roots[i]? = some (root, height, width, row) ∧
      st.openings = phase :: rest ∧
      Id.run (openPhaseWithHash (m := Id) keccak256 root height width row ps phase) = some rows ∧
      runTc (f rows) ⟨st.sponge, st.ground, st.stream, rest, st.roots⟩ = some r :=
  runTc_query (k := f) h

/-- **A forward run from a grind's ground challenge is the carried run** on any rest, to a
sponge `Sim` to the forward run's. -/
theorem runT_of_runsFromG {p : VerifierProgram α} {S : KeccakState} {c : E} {F' : Fs} {xs : List E}
    {a : α} (h : RunsFromG p S c xs a F') (hc : ∃ sp, Fs.CarriesGround S c sp)
    (rest : List E) (os : List (List Opening)) (R : List (Digest256 × ℕ × ℕ × ℕ)) :
    ∃ F'', F''.Sim F' ∧
      runT p ⟨⟨S, []⟩, some c, xs ++ rest, os, R⟩ = some (a, ⟨F'', none, rest, os, R⟩) := by
  obtain ⟨sp, hsp⟩ := hc
  obtain ⟨sp', hc', e⟩ := h sp hsp rest os R
  obtain ⟨F'', e1, e2⟩ := runT_of_runId p ⟨⟨S, []⟩, some c, xs ++ rest, os, R⟩ sp hsp a _ e
  have hg : sp'.ground = none := hc'.2.2
  simp only [hg] at e1
  exact ⟨F'', ⟨e2.1.symm.trans hc'.1, e2.2.1.symm.trans hc'.2.1⟩, e1⟩

/-- An accepted phase: one opening per position, each leading with the commitment's zeros and
accepted at its position, at the positions, its leaves the rows. -/
theorem phase_of_some {root : Digest256} {height width row : ℕ} {ps : List ℕ}
    {phase : List Opening} {rows : List (List K)}
    (h : Id.run (openPhaseWithHash (m := Id) keccak256 root height width row ps phase) =
      some rows) :
    phase.length = ps.length ∧ (∀ o ∈ phase, LeafShaped width row o.leaf) ∧
      (∀ k (hk : k < ps.length) (ho : k < phase.length),
        Id.run (Compile.openOneWithHash (m := Id) keccak256 root height (width - row + row) ps[k]
          phase[k]) = true) ∧
      phase.map Opening.leafIndex = ps ∧ rows = phase.map (·.leaf) := by
  obtain ⟨hshape, hidx, hall⟩ := openPhase_some keccak256 h
  have hl := (openAll_length keccak256 ps phase rows [] hall)
  have hlen : phase.length = ps.length := by simpa using hl.1
  have hok := openAll_openOne keccak256 ps phase rows [] hall
  refine ⟨hlen, fun o ho ↦ (hshape o ho).1, hok, hidx, ?_⟩
  have := openPhase_eq_leaves keccak256 hlen (fun o ho ↦ (hshape o ho).1.2) hok hidx
  rw [h] at this
  exact Option.some.inj this

/-! ## What a non-final level reads -/

/-- **A non-final level's reads after its folds.** -/
structure NextW where
  x0 : E
  x1 : E
  y0 : E
  nq : E
  phase : List Opening

namespace NextW

variable (W : NextW) (F : Fs) (mu d Q : ℕ)

/-- Its words, in stream order. -/
def words : List E := [W.x0, W.x1, W.y0, W.nq]

/-- The out-of-domain point. -/
def ood : List E := (oodPt F W.x0 W.x1 mu).1

/-- The query grind's permutation. -/
def qS : KeccakState := oodQ F W.x0 W.x1 mu W.y0 W.nq

/-- The positions, at the depth `d`, `Q` of them. -/
def qs : List ℕ := sqPositions d (sqSample (challengeOf (W.qS F mu)) (W.qS F mu)) Q

/-- The sponge after the positions' squeezes. -/
def F3 : Fs :=
  ((⟨W.qS F mu, []⟩ : Fs).squeezeN (sqCount (192 / d) Q - 1)).2

/-- `λ`. -/
def lam : E := (W.F3 F mu d Q).squeeze.1

end NextW

/-- **What a non-final level's run checks of its reads**: the root's halves have zero top limbs,
the phase opens at the positions against commitment `index`'s root, its leaves leading with the
commitment's zeros, and the query grind passes. -/
structure NextOk (logN index : ℕ) (level : Whir.Level) (s : WhirState) (F : Fs)
    (R : List (Digest256 × ℕ × ℕ × ℕ)) (W : NextW) : Prop where
  top : W.x0.limb 2 = 0 ∧ W.x1.limb 2 = 0
  root : ∃ root height width row, R[index]? = some (root, height, width, row) ∧ row ≤ width ∧
    (∀ o ∈ W.phase, o.leaf.take (width - row) = List.replicate (width - row) 0) ∧
    (∀ k (hk : k < (W.qs F (logN - s.alphas.length) (logN - s.alphas.length + level.logInvRate)
        level.queries).length) (ho : k < W.phase.length),
      Id.run (Compile.openOneWithHash (m := Id) keccak256 root height width
        (W.qs F (logN - s.alphas.length) (logN - s.alphas.length + level.logInvRate)
          level.queries)[k] W.phase[k]) = true)
  ok1 : powOk Whir.queryGrindingBits (Keccak.lane (W.qS F (logN - s.alphas.length)) 3) = true
  plen : W.phase.length = (W.qs F (logN - s.alphas.length)
    (logN - s.alphas.length + level.logInvRate) level.queries).length
  idx : W.phase.map Opening.leafIndex = W.qs F (logN - s.alphas.length)
    (logN - s.alphas.length + level.logInvRate) level.queries

/-- What `levelNext` returns, after the fold rounds' alphas `alphas`. -/
def NextW.glued (W : NextW) (logN index : ℕ) (level : Whir.Level) (s : WhirState) (F : Fs)
    (alphas : List E) : WhirState :=
  let mu := logN - s.alphas.length
  let d := mu + level.logInvRate
  glueLevel s (W.lam F mu d level.queries) mu (W.ood F mu) W.y0 (W.qs F mu d level.queries)
    (powers (W.lam F mu d level.queries) (W.qs F mu d level.queries).length)
    (levelBatched index alphas (W.phase.map (·.leaf)) (W.lam F mu d level.queries)
      (W.qs F mu d level.queries).length)

/-- The roots after a non-final level. -/
def NextW.roots (W : NextW) (mu : ℕ) (next : Whir.Level) (R : List (Digest256 × ℕ × ℕ × ℕ)) :
    List (Digest256 × ℕ × ℕ × ℕ) :=
  R ++ [(digestFromHalves (W.x0, W.x1), (levelHeight mu next, 3 * 2 ^ next.fold, 3 * 2 ^ next.fold))]

/-- **A non-final level after its folds, backwards.** -/
theorem levelNext_inv {logN index : ℕ} {level next : Whir.Level} {s : WhirState}
    {alphas : List E} {F G : Fs} {xs : List E} {os : List (List Opening)}
    {R : List (Digest256 × ℕ × ℕ × ℕ)} {a : WhirState} {st1 : TSt}
    (hF : F.Sim G) (hR : index < R.length)
    (hrow : ∀ root height width row, R[index]? = some (root, height, width, row) → row ≤ width)
    (hP : 1 ≤ 192 / (logN - s.alphas.length + level.logInvRate)) (hQ : 0 < level.queries)
    (h : runTc (levelNext logN index level next s alphas) ⟨F, none, xs, os, R⟩ = some (a, st1)) :
    ∃ (W : NextW) (xs' : List E) (orest : List (List Opening)),
      xs = W.words ++ xs' ∧ os = W.phase :: orest ∧ NextOk logN index level s G R W ∧
      a = W.glued logN index level s G alphas ∧
      st1.sponge.Sim (W.F3 G (logN - s.alphas.length) (logN - s.alphas.length + level.logInvRate)
        level.queries).squeeze.2 ∧
      st1 = ⟨st1.sponge, none, xs', orest, W.roots (logN - s.alphas.length) next R⟩ := by
  set mu := logN - s.alphas.length with hmud
  set d := mu + level.logInvRate with hd
  unfold levelNext at h
  simp only [VerifierProgram.bind_eq] at h
  obtain ⟨x0, x1, xs1, hs1, -, htop, h⟩ := runTc_commitB h
  have h := runTc_sampleChallenges mu _ _ rfl h
  obtain ⟨y0, xs2, hs2, -, h⟩ := runTc_readE h
  obtain ⟨nq, xs3, hs3, -, hp1, h⟩ := runTc_grindPoW (by native_decide) h
  simp only at hs1 hs2 hs3
  have hFa := (hF.absorb x0 dsObserve).absorb x1 dsObserve
  have hFo := hFa.squeezeN mu
  rw [(hFo.2.absorb y0 dsObserve).nonceState nq] at hp1 h
  rw [hFo.1] at h
  set W0 : NextW := ⟨x0, x1, y0, nq, []⟩ with hW0
  have eS : ((((G.absorb x0 dsObserve).absorb x1 dsObserve).squeezeN mu).2.absorb y0
      dsObserve).nonceState nq = W0.qS G mu := rfl
  rw [eS] at hp1 h
  obtain ⟨qs', st2, hq1, h⟩ := runTc_bind_some h
  have hq2 := runTc_runT _ _ _ hq1
  rw [show xs3 = [] ++ xs3 from rfl] at hq2
  set R' := R ++ [(digestFromHalves (x0, x1),
    (levelHeight mu next, 3 * 2 ^ next.fold, 3 * 2 ^ next.fold))] with hR'
  obtain ⟨F2, hsimq, hfq⟩ := runT_of_runsFromG (sampleQueries_runG d level.queries hP hQ (W0.qS G mu)
    (challengeOf (W0.qS G mu))) ⟨⟨W0.qS G mu, [], some (challengeOf (W0.qS G mu))⟩, rfl, rfl, rfl⟩
    xs3 os R'
  rw [hq2] at hfq
  simp only [Option.some.injEq, Prod.mk.injEq] at hfq
  obtain ⟨eqs, est2⟩ := hfq
  subst eqs est2
  have h := runTc_sampleE_none h rfl
  obtain ⟨root, height, width, row, phase, orest, rows, hroot, hos, hop, h⟩ := runTc_queryB h
  simp only at hos hroot
  set W : NextW := ⟨x0, x1, y0, nq, phase⟩ with hW
  have hqs : sqPositions d (fun j ↦ if j = 0 then challengeOf (W0.qS G mu) else
      ((⟨W0.qS G mu, []⟩ : Fs).squeezeN (j - 1)).2.squeeze.1) level.queries =
      W.qs G mu d level.queries := rfl
  rw [hqs] at hop h
  obtain ⟨hl, hshape, hopen, hidx, hrows⟩ := phase_of_some hop
  have hroot' : R[index]? = some (root, height, width, row) := by
    rw [List.getElem?_append_left hR] at hroot; exact hroot
  have hrw : row ≤ width := hrow _ _ _ _ hroot'
  have hopen' : ∀ k (hk : k < (W.qs G mu d level.queries).length) (ho : k < phase.length),
      Id.run (Compile.openOneWithHash (m := Id) keccak256 root height width
        (W.qs G mu d level.queries)[k] phase[k]) = true := fun k hk ho ↦ by
    have := hopen k hk ho
    rwa [Nat.sub_add_cancel hrw] at this
  have hsq : F2.squeeze = (W.F3 G mu d level.queries).squeeze := hsimq.squeeze
  rw [hsq, hrows] at h
  have e := runTc_ret_inv h
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  have hxs : xs = W.words ++ xs3 := by
    rw [hs1, hs2, hs3]; rfl
  exact ⟨W, xs3, orest, hxs, hos, ⟨htop, ⟨root, height, width, row, hroot', hrw,
    fun o ho ↦ (hshape o ho).2, hopen'⟩, hp1, hl, hidx⟩, rfl, Fs.Sim.refl _, rfl⟩

end
end LeanVM.Guest.B1.Whir
