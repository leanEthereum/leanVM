/-
  Guest.Functions.Whir.CInvLast

  The final level after its folds (`levelLast`) and its closing rounds, read backwards from an
  accepting run.
-/

module

import Guest.Functions.Whir.CInvLevel
import Guest.Functions.Whir.LastRun
public import Guest.Functions.Whir.CInv
public import Guest.Functions.Whir.TailRun
public import Guest.Functions.Whir.Squeezes
public import Guest.Functions.Whir.LevelSpec
import Guest.Functions.Whir.CInvRound
import Guest.Functions.FiatShamir.TailRoundP
import Guest.Functions.Sumcheck.Run

/-!
# The final level, backwards

`sumcheck_inv`: `n` plain rounds of `sumcheck _ 3` read their words `tailWords pairs`; they return `tailRun`'s.

`FinW`: what the final level reads after its folds: the lane, the query nonce, the phase, the
closing rounds' words; `FinW.qS`, `qs`, `F3`, `tail`, `wend`. `FinOk`: `levelLast_run`'s
hypotheses at it. `levelLast_inv`: an accepting run of `levelLast` read a `FinW` with `FinOk`, and
returns `levelLast_run`'s.
-/

namespace LeanVM.Guest.Functions.Whir

open LeanVM.Parameters Pcs.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest
  LeanVM.Guest.Functions Common Common.Parameters
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Iop
  Pcs.Verifier Common Common.KeccakHash Common.Transcript
open LeanVM.Guest.Functions.Tables (TSt runT TCar runT_of_runId runId_of_runT tcar_none)

@[expose] public section

/-! ## The closing rounds -/

theorem tailRun_cons (c0 c2 : E) (rest : List (E × E)) (S : KeccakState) (claim : E) :
    tailRun ((c0, c2) :: rest) S claim =
      let s := (⟨S, []⟩ : Fs).absorbAll [c0, c2] dsObserve
      let t := tailRun rest s.squeeze.2.state (c0 + s.squeeze.1 * (claim + (1 + s.squeeze.1) * c2))
      (s.squeeze.1 :: t.1, t.2.1, t.2.2) := rfl

/-- **`n` plain closing rounds, backwards.** -/
theorem sumcheck_inv : ∀ (n : ℕ) {claim : E} {S : KeccakState} {F : Fs} {xs : List E}
    {os : List (List Opening)} {R : List (Digest256 × ℕ × ℕ × ℕ)} {a : List E × E} {st1 : TSt},
    F.Sim ⟨S, []⟩ → (∃ sp, F.Carries sp) →
    runTc (sumcheck claim 3 (List.replicate n none)) ⟨F, none, xs, os, R⟩ = some (a, st1) →
    ∃ pairs xs', pairs.length = n ∧ xs = tailWords pairs ++ xs' ∧
      a = ((tailRun pairs S claim).1, (tailRun pairs S claim).2.1) ∧
      st1.sponge.Sim ⟨(tailRun pairs S claim).2.2, []⟩ ∧ st1 = ⟨st1.sponge, none, xs', os, R⟩
  | 0, claim, S, F, xs, os, R, a, st1, hF, _, h => by
    have e := runTc_ret_inv (α := List E × E) h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨[], xs, rfl, rfl, rfl, hF, rfl⟩
  | n + 1, claim, S, F, xs, os, R, a, st1, hF, hc, h => by
    rw [List.replicate_succ] at h
    unfold sumcheck at h
    obtain ⟨msg, st2, h1, h2⟩ := runTc_bind_some h
    have h1c := h1
    unfold sumcheckRoundPoly at h1
    obtain ⟨c0, xs1, hs1, -, h1⟩ := runTc_readE h1
    obtain ⟨tl, xs2, htl, hs2, -⟩ := runTc_readScalars (3 - 2) _ _ rfl h1
    obtain ⟨c2, rfl⟩ : ∃ c2, tl = [c2] := by
      match tl, htl with
      | [c2], _ => exact ⟨c2, rfl⟩
    simp only at hs1 hs2
    have hxs : xs = [c0, c2] ++ xs2 := by rw [hs1, hs2]; rfl
    rw [hxs] at h1c
    have hf := (runsTo_roundPolyNone ⟨S, []⟩ claim c0 [c2] 3 rfl (by decide)).sim hF (Fs.Sim.refl _)
    obtain ⟨emsg, hsim2, est2⟩ := runTc_detTo h1c hf hc
    subst emsg
    rw [est2] at h2
    set s := (⟨S, []⟩ : Fs).absorbAll [c0, c2] dsObserve with hs
    have es : ((⟨S, []⟩ : Fs).absorb c0 dsObserve).absorbAll [c2] dsObserve = s := rfl
    rw [es] at hsim2
    have h3 := runTc_sampleE_none h2 rfl
    rw [hsim2.squeeze] at h3
    obtain ⟨p, st3, h4, h5⟩ := runTc_bind_some h3
    have hc1 : ∃ sp, (⟨s.squeeze.2.state, []⟩ : Fs).Carries sp := ⟨⟨s.perm, [], none⟩, rfl, rfl, rfl⟩
    have h4' : runTc (sumcheck (polyEval [c0, claim + sumE [c2], c2] s.squeeze.1) 3
        (List.replicate n none)) ⟨⟨s.squeeze.2.state, []⟩, none, xs2, os, R⟩ = some (p, st3) := h4
    rw [← tail_eval] at h4'
    obtain ⟨pairs, xs', hl, hx, ea, hsim, est⟩ := sumcheck_inv n (Fs.Sim.refl _) hc1 h4'
    subst ea
    have e := runTc_ret_inv h5
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    refine ⟨(c0, c2) :: pairs, xs', by simp [hl], by rw [hxs, hx]; rfl, ?_, ?_, est⟩
    · rw [tailRun_cons]
    · exact hsim


/-! ## What the final level reads -/

/-- **The final level's reads after its folds**: the lane, the query nonce, the phase of openings,
the closing rounds' words. -/
structure FinW where
  fold : List E
  nn : E
  phase : List Opening
  pairs : List (E × E)

namespace FinW

variable (W : FinW) (F : Fs) (d Q : ℕ)

/-- Its words, in stream order. -/
def words : List E := W.fold ++ [W.nn] ++ tailWords W.pairs

/-- The query grind's permutation. -/
def qS : KeccakState := (F.absorbAll W.fold dsObserve).nonceState W.nn

/-- The positions. -/
def qs : List ℕ := sqPositions d (sqSample (challengeOf (W.qS F)) (W.qS F)) Q

/-- The sponge after the positions' squeezes. -/
def F3 : Fs := ((⟨W.qS F, []⟩ : Fs).squeezeN (sqCount (128 / d) Q - 1)).2

/-- The closing rounds from the claim `claim`: challenges, final claim, state. -/
def tail (claim : E) : List E × E × KeccakState := tailRun W.pairs (W.F3 F d Q).state claim

end FinW

/-- What `levelLast_run` returns. -/
def FinW.wend (W : FinW) (logN laneFolds : ℕ) (level : Whir.Level) (s : WhirState) (F : Fs) :
    WhirEnd :=
  let mu := logN - s.alphas.length
  let T := W.tail F (mu + level.logInvRate) level.queries s.claim
  ⟨(s.alphas ++ T.1).drop laneFolds ++ (s.alphas ++ T.1).take laneFolds,
    s.glued.foldl (fun weight glued ↦ weight + glued.scalar *
      glued.weightAt ((s.alphas ++ T.1).drop glued.foldStart)) 0,
    multilinearEval (W.fold.take (2 ^ mu)) T.1, T.2.1⟩

/-- **`levelLast_run`'s hypotheses at what the final level read.** -/
structure FinOk (logN index : ℕ) (level : Whir.Level) (s : WhirState) (rounds : List FoldRound)
    (F : Fs) (R : List (Digest256 × ℕ × ℕ × ℕ)) (W : FinW) : Prop where
  root : ∃ root height width row, R[index]? = some (root, height, width, row) ∧ row ≤ width ∧
    (∀ o ∈ W.phase, o.leaf.take (width - row) = List.replicate (width - row) 0) ∧
    (∀ k (hk : k < (W.qs F (logN - s.alphas.length + level.logInvRate) level.queries).length)
        (ho : k < W.phase.length),
      Id.run (Snark.openOneWithHash (m := Id) keccak256 root height width
        (W.qs F (logN - s.alphas.length + level.logInvRate) level.queries)[k] W.phase[k]) = true)
  flen : W.fold.length = 2 ^ (logN - s.alphas.length) + level.fold
  ok1 : powOk Whir.queryGrindingBits (Keccak.lane (W.qS F) 2) = true
  plen : W.phase.length = (W.qs F (logN - s.alphas.length + level.logInvRate) level.queries).length
  idx : W.phase.map Opening.leafIndex = W.qs F (logN - s.alphas.length + level.logInvRate)
    level.queries
  req : ∀ k (hk : k < (W.qs F (logN - s.alphas.length + level.logInvRate) level.queries).length)
      (ho : k < W.phase.length),
    foldRow (specLanes index W.phase[k].leaf)
        (K.ofBits (W.qs F (logN - s.alphas.length + level.logInvRate) level.queries)[k]) rounds =
      novelEval W.fold (subspaceAt (logN - s.alphas.length)
        (K.ofBits (W.qs F (logN - s.alphas.length + level.logInvRate) level.queries)[k]))
  plen2 : W.pairs.length = logN - s.alphas.length

/-- The checks of an accepted `require` over the zipped queries, pointwise. -/
theorem zip_all_get {qs : List ℕ} {rows : List (List K)} {P : ℕ × List K → Bool}
    (h : (List.zip qs rows).all P = true) :
    ∀ k (hk : k < qs.length) (ho : k < rows.length), P (qs[k], rows[k]) = true := by
  intro k hk ho
  have hz : k < (List.zip qs rows).length := by simp [hk, ho]
  have := List.all_eq_true.mp h _ (List.getElem_mem hz)
  simpa [List.getElem_zip] using this

/-- **The final level after its folds, backwards.** -/
theorem levelLast_inv {logN laneFolds index : ℕ} {level : Whir.Level} {s : WhirState}
    {rounds : List FoldRound} {F G : Fs} {xs : List E} {os : List (List Opening)}
    {R : List (Digest256 × ℕ × ℕ × ℕ)} {a : WhirEnd} {st1 : TSt}
    (hF : F.Sim G) (hc : ∃ sp, F.Carries sp)
    (hrow : ∀ root height width row, R[index]? = some (root, height, width, row) → row ≤ width)
    (hP : 1 ≤ 128 / (logN - s.alphas.length + level.logInvRate)) (hQ : 0 < level.queries)
    (h : runTc (levelLast logN laneFolds index level s rounds) ⟨F, none, xs, os, R⟩ = some (a, st1)) :
    ∃ (W : FinW) (xs' : List E) (orest : List (List Opening)),
      xs = W.words ++ xs' ∧ os = W.phase :: orest ∧ FinOk logN index level s rounds G R W ∧
      a = W.wend logN laneFolds level s G ∧
      st1.sponge.Sim
        ⟨(W.tail G (logN - s.alphas.length + level.logInvRate) level.queries s.claim).2.2, []⟩ ∧
      st1 = ⟨st1.sponge, none, xs', orest, R⟩ := by
  have h0 := h
  set mu := logN - s.alphas.length with hmu
  set d := mu + level.logInvRate with hd
  unfold levelLast at h
  obtain ⟨fold, xs1, hfl, hs1, h⟩ := runTc_readScalars (2 ^ mu + level.fold) _ _ rfl h
  obtain ⟨nn, xs2, hs2, -, hp1, h⟩ := runTc_grindPoW (by decide) h
  rw [(hF.absorbAll fold dsObserve).nonceState nn] at hp1 h
  obtain ⟨qs', st2, hq1, h⟩ := runTc_bind_some h
  simp only at hs1 hs2
  set W0 : FinW := ⟨fold, nn, [], []⟩ with hW0
  have eS : (G.absorbAll fold dsObserve).nonceState nn = W0.qS G := rfl
  have hq2 := runTc_runT _ _ _ hq1
  rw [show xs2 = [] ++ xs2 from rfl] at hq2
  have hcq : ∃ sp, Fs.CarriesGround (W0.qS G) (challengeOf (W0.qS G)) sp :=
    ⟨⟨W0.qS G, [], some (challengeOf (W0.qS G))⟩, rfl, rfl, rfl⟩
  obtain ⟨F2, hsimq, hfq⟩ := runT_of_runsFromG (sampleQueries_runG d level.queries hP hQ (W0.qS G)
    (challengeOf (W0.qS G))) hcq xs2 os R
  rw [eS] at hq2
  rw [hq2] at hfq
  simp only [Option.some.injEq, Prod.mk.injEq] at hfq
  obtain ⟨eqs, est2⟩ := hfq
  subst eqs est2
  have hqs : sqPositions d (fun j ↦ if j = 0 then challengeOf (W0.qS G) else
      ((⟨W0.qS G, []⟩ : Fs).squeezeN (j - 1)).2.squeeze.1) level.queries =
      W0.qs G d level.queries := rfl
  rw [hqs] at h
  obtain ⟨root, height, width, row, phase, orest, rows, hroot, hos, hop, h⟩ := runTc_queryB h
  simp only at hos hroot
  obtain ⟨hl, hshape, hopen, hidx, hrows⟩ := phase_of_some hop
  have hrw : row ≤ width := hrow _ _ _ _ hroot
  have hz : ∀ o ∈ phase, o.leaf.take (width - row) = List.replicate (width - row) 0 :=
    fun o ho ↦ (hshape o ho).2
  have hopen' : ∀ k (hk : k < (W0.qs G d level.queries).length) (ho : k < phase.length),
      Id.run (Snark.openOneWithHash (m := Id) keccak256 root height width
        (W0.qs G d level.queries)[k] phase[k]) = true := fun k hk ho ↦ by
    have := hopen k hk ho
    rwa [Nat.sub_add_cancel hrw] at this
  obtain ⟨hreq0, h⟩ := runTc_require h
  obtain ⟨p, st3, h4, -⟩ := runTc_bind_some h
  have e3 := squeezeN_mk (W0.qS G) (sqCount (128 / d) level.queries - 1)
  have hc3 : ∃ sp, F2.Carries sp := by
    rw [eS] at hq1
    obtain ⟨sp, hsp⟩ := runTc_carries hq1
      ⟨⟨W0.qS G, [], some (challengeOf (W0.qS G))⟩, rfl, rfl, rfl⟩
    exact ⟨sp, tcar_none.mp hsp⟩
  rw [e3] at hsimq
  obtain ⟨pairs, xs', hpl, hx, -, -⟩ := sumcheck_inv mu hsimq hc3 h4
  set W : FinW := ⟨fold, nn, phase, pairs⟩ with hW
  have hxs : xs = W.words ++ xs' := by
    rw [hs1, hs2, show xs2 = tailWords pairs ++ xs' from hx]; simp [FinW.words, hW]
  have hreq : ∀ k (hk : k < (W.qs G d level.queries).length) (ho : k < phase.length),
      foldRow (specLanes index phase[k].leaf) (K.ofBits (W.qs G d level.queries)[k]) rounds =
        novelEval fold (subspaceAt mu (K.ofBits (W.qs G d level.queries)[k])) := by
    intro k hk ho
    have hr := zip_all_get (rows := rows) hreq0 k hk (by rw [hrows, List.length_map]; exact ho)
    simp only [hrows, List.getElem_map, decide_eq_true_eq] at hr
    exact hr
  have hfw := levelLast_run logN laneFolds index level s rounds G R hroot fold hfl nn (by decide) hP hQ
    hp1 (W.qs G d level.queries) rfl (W.F3 G d level.queries) rfl phase hl hrw hz hopen' hidx hreq
    pairs hpl
  rw [hxs, hos, show phase :: orest = [phase] ++ orest from rfl] at h0
  obtain ⟨ea, hsim, est⟩ := runTc_det h0 (hfw.sim hF (Fs.Sim.refl _)) hc
  exact ⟨W, xs', orest, hxs, hos, ⟨⟨root, height, width, row, hroot, hrw, hz, hopen'⟩, hfl, hp1, hl,
    hidx, hreq, hpl⟩, ea, hsim, est⟩

end
end LeanVM.Guest.Functions.Whir
