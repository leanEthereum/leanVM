/-
  LeanVM.Guest.B1.Whir.CHonLvCM

  A non-final level's MidC at the honest data, from `OsHA`.
-/

module

public import LeanVM.Guest.B1.Whir.CHonLvC
import LeanVM.Guest.B1.Whir.CHonMemFin
public import LeanVM.Guest.B1.Whir.CHonNames
import LeanVM.Guest.B1.Whir.CHonMemLv
public import LeanVM.Guest.B1.Whir.CHonLvP

/-!
# `MidC` from `OsHA`

`midC_of`: on every call relation and memory satisfying `OsHA` at the honest buffers and a sponge's
data `Sp` naming the run's state at level `l < yr` (`osLvStA`), its words the level's
(`MidW.SameWords`), level `l`'s calls and memory at the honest data (`LvAt.midW` with the level's
root's cells and `Sp`'s pointers), from the run's step (`LvAt.NextStep`), the configuration's
facts and the run facts named as hypotheses. The fold rounds' calls come from `plain_round`'s
meaning through the sponge's pointers (`roundC_of`, also the final level's); the dispatches into
`level_positions` and `level_queries` hold under `OsHA` at any returns. `spMid`: the runs the
sponge's memory holds at level `l`.
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-! ## The rounds and the commitment's sponges -/

theorem tailWords_seg : ∀ (pairs : List (E × E)) (j : ℕ), j < pairs.length →
    ((tailWords pairs).drop (2 * j)).take 2 = [(pairs.getD j (0, 0)).1, (pairs.getD j (0, 0)).2]
  | [], _, h => absurd h (by simp)
  | (a, b) :: rest, 0, _ => by simp [tailWords]
  | (a, b) :: rest, j + 1, h => by
    have := tailWords_seg rest j (by simp at h; omega)
    simp only [tailWords, List.flatMap_cons, List.getD_cons_succ] at this ⊢
    rw [show 2 * (j + 1) = 2 + 2 * j by ring, ← List.drop_drop, List.drop_left' (by simp)]
    exact this

theorem tailWords_length (pairs : List (E × E)) : (tailWords pairs).length = 2 * pairs.length := by
  induction pairs with
  | nil => rfl
  | cons p rest ih => simp only [tailWords, List.flatMap_cons, List.length_append] at ih ⊢; simp [ih]; ring

/-- The rounds' state, a fold of `tailState`. -/
theorem tailRun_st : ∀ (pairs : List (E × E)) (S : KeccakState) (cl : E),
    (tailRun pairs S cl).2.2 = pairs.foldl tailState S
  | [], _, _ => rfl
  | (c0, c2) :: rest, S, cl => by
    rw [tailRun_cons, List.foldl_cons]
    exact tailRun_st rest _ _

theorem osRndStA_succ {pairs : List (E × E)} {S : KeccakState} {j : ℕ} (hj : j < pairs.length) :
    osRndStA pairs S (j + 1) = tailState (osRndStA pairs S j) (pairs.getD j (0, 0)) := by
  simp only [osRndStA, List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.foldl_append,
    List.foldl_cons, List.foldl_nil, List.getD_eq_getElem _ _ hj]

/-- The OOD point from a state: the halves' permutation's challenge, then its squeezes. -/
theorem oodPt_succ (S : KeccakState) (x0 x1 : E) (m : ℕ) :
    oodPt ⟨S, []⟩ x0 x1 (m + 1) = (challengeOf (commitP1 S x0 x1) ::
      ((⟨commitP1 S x0 x1, []⟩ : Fs).squeezeN m).1, ((⟨commitP1 S x0 x1, []⟩ : Fs).squeezeN m).2) := by
  have hF1e : (⟨S, []⟩ : Fs).absorbAll [x0, x1] dsObserve = ⟨S, [(x0, dsObserve), (x1, dsObserve)]⟩ := by
    simp [Fs.absorbAll, Fs.absorb, rateScalars]
  rw [oodPt, hF1e]; rfl

/-- **A level's rounds' calls**, from `plain_round`'s meaning through the sponge's pointers: the
first round's pointer `sp`, each round's returned run `ts` holding the state after it, on every
memory holding the caller's words; the rounds' words at the cursor `cur`. -/
theorem roundC_of {C : CallRel} {rd : Reader} {c : OsCfg} {b : ℕ} {own : List (List E)} {cur0 tabs : E}
    {xs : List E} {Sp : OsSpD} (hH : OsHA C rd c b own cur0 tabs xs Sp)
    (hk : osKindOf fn_idx% «plain_round» = some .plain)
    {pairs : List (E × E)} {S : KeccakState} {sp cl cur : E} {ts : List E}
    (hsp : ∀ rd', OsMemQ c b own cur0 tabs xs Sp rd' → PtrAt rd' sp S)
    (hts : ∀ rd', OsMemQ c b own cur0 tabs xs Sp rd' → ∀ j < pairs.length,
      RunHeld rd' (ts.getD j 0) (osRndStA pairs S (j + 1)))
    (hrd : ∀ j < pairs.length, ReadsAt rd (cur * gen ^ (2 * j)) [(pairs.getD j (0, 0)).1, (pairs.getD j (0, 0)).2])
    (hfx : ∀ j < pairs.length, FixedAtS c b own cur0 tabs xs Sp (cur * gen ^ (2 * j)) 2) :
    ∀ j < pairs.length, C fn_idx% «plain_round»
      [(sp :: ts).getD j 0, cur * gen ^ (2 * j), (tailRun (pairs.take j) S cl).2.1]
      (tailRets (tailRun (pairs.take j) S cl).2.2 (cur * gen ^ (2 * j)) (tailRun (pairs.take j) S cl).2.1
        (pairs.getD j (0, 0)) (ts.getD j 0)) := by
  intro j hj
  have hst : (tailRun (pairs.take j) S cl).2.2 = osRndStA pairs S j := tailRun_st _ _ _
  have hp : ∀ rd', OsMemQ c b own cur0 tabs xs Sp rd' → PtrAt rd' ((sp :: ts).getD j 0) (osRndStA pairs S j) := by
    intro rd' hm
    rcases j with _ | j
    · exact hsp rd' hm
    · exact (hts rd' hm j (by omega)).ptrAt
  rw [hst]
  refine osH_named hH hk (tail_pre (hp rd hH.1) (hrd j hj) ?_) ?_ ?_
  · rw [← osRndStA_succ hj]; exact (hts rd hH.1 j hj).stateAt
  · intro q hq
    simp only [OsKind.spec, List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    exact hfx j hj
  · intro i hi
    simp only [OsKind.capArgs, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    exact capAtS_ptr hp

/-! ## A non-final level's sponge -/

/-- Two levels' guest data with the same words. -/
def MidW.SameWords (W' W : MidW) : Prop :=
  W'.pairs = W.pairs ∧ W'.x0 = W.x0 ∧ W'.x1 = W.x1 ∧ W'.y0 = W.y0 ∧ W'.nq = W.nq

theorem MidW.S1_cl (W : MidW) (S : KeccakState) (cl cl' : E) : W.S1 S cl = W.S1 S cl' :=
  (tailRun_claim W.pairs S cl' cl).2

/-- **The states of two levels' data with the same words**, at any claims. -/
theorem MidW.SameWords.st {W' W : MidW} (h : W'.SameWords W) (lv : OsLv) (S : KeccakState) (cl cl' : E) :
    W'.S1 S cl = W.S1 S cl' ∧ W'.P1 S cl = W.P1 S cl' ∧ W'.S2s lv S cl = W.S2s lv S cl' ∧
      W'.S2 lv S cl = W.S2 lv S cl' ∧ W'.S3 lv S cl = W.S3 lv S cl' ∧ W'.SL lv S cl = W.SL lv S cl' ∧
      W'.lam lv S cl = W.lam lv S cl' := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := h
  have h1 : W'.S1 S cl = W.S1 S cl' := by rw [MidW.S1_cl W' S cl cl']; simp only [MidW.S1, e1]
  have h2 : W'.P1 S cl = W.P1 S cl' := by simp only [MidW.P1, h1, e2, e3]
  have h3 : W'.S2s lv S cl = W.S2s lv S cl' := by simp only [MidW.S2s, h1, e2, e3]
  have h4 : W'.S2 lv S cl = W.S2 lv S cl' := by simp only [MidW.S2, h3, e4, e5]
  have h5 : W'.S3 lv S cl = W.S3 lv S cl' := by simp only [MidW.S3, h4]
  have h6 : W'.SL lv S cl = W.SL lv S cl' := by simp only [MidW.SL, h5]
  exact ⟨h1, h2, h3, h4, h5, h6, by simp only [MidW.lam, h6]⟩

/-- The level's guest data with `P`'s pointers has `P`'s words when they are the level's. -/
theorem LvAt.midW_words (L : LvAt) (r0 r1 : E) {P : MidW}
    (hw : P.SameWords (L.midW r0 r1 P)) : (L.midW r0 r1 P).SameWords P :=
  let ⟨a, b, c, d, e⟩ := hw; ⟨a.symm, b.symm, c.symm, d.symm, e.symm⟩

/-- **The runs the sponge's memory holds at a non-final level**, at a level's guest data `W` with
`Sp`'s words and pointers, from the state `S` and any claim. -/
theorem spMid {rd : Reader} {c : OsCfg} {Sp : OsSpD} {l : ℕ} (hl : l < c.yrLevel) {S : KeccakState}
    (hst : osLvStA c Sp l = S) {W : MidW} (hW : W.SameWords (Sp.mid l)) (hts : W.ts = (Sp.mid l).ts)
    (haR : W.aR = (Sp.mid l).aR) (ht1 : W.t1 = (Sp.mid l).t1) (ht2 : W.t2 = (Sp.mid l).t2)
    (haP : W.aP = (Sp.mid l).aP) (htq : W.tq = (Sp.mid l).tq) (cl : E) (hm : OsSpMemA rd c Sp) :
    (∀ j < W.pairs.length, RunHeld rd (W.ts.getD j 0) (osRndStA W.pairs S (j + 1))) ∧
      (0 < l → RunHeld rd W.aR S) ∧
      RunHeld rd W.t1 (W.P1 S cl) ∧ RunHeld rd W.t2 (W.S2s (osLvA c l) S cl) ∧
      RunHeld rd W.aP (W.S2 (osLvA c l) S cl) ∧ PtrAt rd W.tq (W.S3 (osLvA c l) S cl) := by
  obtain ⟨-, e2, e3, e4, e5, -, -⟩ := hW.st (osLvA c l) S cl 0
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hm.2.1 l hl
  rw [hst] at h0 h1 h2 h3 h4 h5
  refine ⟨fun j hj ↦ ?_, fun h ↦ by rw [haR]; exact h5 h, ?_, ?_, ?_, ?_⟩
  · rw [hts, hW.1]; exact h0 j (by rw [← hW.1]; exact hj)
  · rw [ht1, e2]; exact h1
  · rw [ht2, e3]; exact h2
  · rw [haP, e4]; exact h3
  · rw [htq, e5]; exact h4

/-! ## A non-final level's calls -/

/-- **A non-final level's calls and memory**, honestly. -/
theorem midC_of {h : OsHD} {b : ℕ} {cur tabs : E} {xs : List E} {l : ℕ} {Sp : OsSpD}
    (hS : HonStatic h.c) (hNm : HonNames h.c) (hl : l < h.c.yrLevel) {σ : Val}
    (hp : ∀ i < 7, σ (.n (osB h.c + 12 + 2 * i)) = osPtrA h.c b i) (ht : σ (.n osTabs) = tabs)
    (hN : LvAt.NextStep h.logN l (h.L l) (h.L (l + 1)))
    (hmu : (h.L l).mu h.logN = (h.c.levels.getD l default).logCols) (hlc : 1 ≤ (h.c.levels.getD l default).logCols)
    (hdep : (h.c.levels.getD l default).depth = (h.L l).dp h.logN)
    (hq : (h.L l).level.queries = (h.c.levels.getD l default).queries)
    (hsq : (h.c.levels.getD l default).squeezes =
      sqCount (192 / (h.c.levels.getD l default).depth) (h.c.levels.getD l default).queries)
    (hsuf : (h.L l).xs <:+ xs)
    (hR : digestHalves (h.root (l + 1)) = ((h.L l).nw.x0, (h.L l).nw.x1))
    (hG : ∀ j < (h.L l).pairs.length, h.G.getD ((h.c.levels.getD l default).foldsOff + j) 0 =
      (h.L l).alphas.getD j 0)
    (hpl : (h.L l).pairs.length = (h.c.levels.getD l default).folds)
    (hz0 : ((h.L l).osRec h.logN).z0.length = (h.c.levels.getD l default).logCols)
    (hst : osLvStA h.c Sp l = h.SAt l)
    (hw : (Sp.mid l).SameWords ((h.L l).midW (digestHalves (h.root l)).1 (digestHalves (h.root l)).2 (Sp.mid l)))
    (haR0 : l = 0 → (Sp.mid l).aR = Sp.fs0 ∧ osLvStA h.c Sp l = Sp.S0) :
    ∀ C rd, OsHA C rd h.c b h.own cur tabs xs Sp →
      MidC C rd σ h.c l (h.c.levels.getD l default) (h.SAt l) (h.claimAt l)
        (cur * gen ^ (xs.length - (h.xsAt l).length))
        ((h.L l).midW (digestHalves (h.root l)).1 (digestHalves (h.root l)).2 (Sp.mid l)) := by
  intro C rd hH
  set W := (h.L l).midW (digestHalves (h.root l)).1 (digestHalves (h.root l)).2 (Sp.mid l) with hWd
  have hWw : W.SameWords (Sp.mid l) := LvAt.midW_words _ _ _ hw
  have hsp := fun rd' (hm' : OsMemQ h.c b h.own cur tabs xs Sp rd') ↦
    spMid hl hst hWw rfl rfl rfl rfl rfl rfl (h.claimAt l) hm'.2.2.2
  have hyr := hS.yr
  have hln : l < h.c.levels.length := by omega
  have hrdx : ReadsAt rd cur xs := hH.1.1
  have hwt : WinTabs rd tabs := hH.1.2.1
  have hm : OsMemA rd h.c b h.own := hH.1.2.2.1
  obtain ⟨hts, -, h1, h2, hP, hQ⟩ := hsp rd hH.1
  obtain ⟨pairs, W', hd, -, hxsL, -, hok, -, -, -⟩ := id hN
  have hLp : (h.L l).pairs = pairs := by unfold LvAt.pairs; rw [hd]
  have hLnw : (h.L l).nw = W' := by unfold LvAt.nw; rw [hd]
  have hWp : W.pairs = pairs := hLp
  have hxa : h.xsAt l = (h.L l).xs := by
    simp only [OsHD.xsAt, show l ≤ h.c.yrLevel by omega, ↓reduceIte]
  have hca : h.SAt l = (h.L l).S := by
    simp only [OsHD.SAt, show l ≤ h.c.yrLevel by omega, ↓reduceIte]
  rw [hxa, hca]
  rw [hca] at hts h1 h2 hP hQ
  have hE := midEqs hN hmu hlc hdep hq hsq (digestHalves (h.root l)).1 (digestHalves (h.root l)).2
    (h.claimAt l) (Sp.mid l)
  -- the head's pointers
  have p3 : σ (.n (osRoots h.c)) = osPtrA h.c b 1 := hp 1 (by norm_num)
  have p4 : σ (.n (osFch h.c)) = osPtrA h.c b 2 := hp 2 (by norm_num)
  have p6 : σ (.n (osBetas h.c)) = osPtrA h.c b 3 := hp 3 (by norm_num)
  have p7 : σ (.n (osMus h.c)) = osPtrA h.c b 4 := hp 4 (by norm_num)
  have p9 : σ (.n (osOodz h.c)) = osPtrA h.c b 5 := hp 5 (by norm_num)
  have p10 : σ (.n (osOodSc h.c)) = osPtrA h.c b 6 := hp 6 (by norm_num)
  -- the level's words at the cursor
  have hxs' : (h.L l).xs = tailWords pairs ++ ([W'.x0, W'.x1, W'.y0, W'.nq] ++ (h.L (l + 1)).xs) := by
    rw [hxsL]; simp [NextW.words]
  have htw := tailWords_length pairs
  have hlen : (h.L l).xs.length = 2 * pairs.length + 4 + (h.L (l + 1)).xs.length := by
    rw [hxs']; simp [htw]; omega
  set cu := cur * gen ^ (xs.length - (h.L l).xs.length) with hcu
  have rdj : ∀ j < pairs.length, ReadsAt rd (cu * gen ^ (2 * j))
      [(pairs.getD j (0, 0)).1, (pairs.getD j (0, 0)).2] := fun j hj ↦ by
    have := segR hrdx hsuf (k := 2 * j) (m := 2) (by omega)
    have e : (((h.L l).xs.drop (2 * j)).take 2) = [(pairs.getD j (0, 0)).1, (pairs.getD j (0, 0)).2] := by
      rw [hxs', List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
      exact tailWords_seg pairs j hj
    rw [e, ← mul_gen_pow_add] at this
    exact this
  have r2 : ReadsAt rd (cu * gen ^ (2 * pairs.length)) [W'.x0, W'.x1, W'.y0, W'.nq] := by
    have := segR hrdx hsuf (k := 2 * pairs.length) (m := 4) (by omega)
    have e : (((h.L l).xs.drop (2 * pairs.length)).take 4) = [W'.x0, W'.x1, W'.y0, W'.nq] := by
      rw [hxs', ← htw, List.drop_left, List.take_left' rfl]
    rw [e, ← mul_gen_pow_add] at this
    exact this
  -- sizes
  have h9 : (osSizesL h.c).getD 5 0 = h.c.levels.length * 24 := by
    rw [hS.head (j := 5) (by omega)]; rfl
  have hmid := hS.mid hl
  have hfe := h.folds_le hS hln
  have hcur1 : MidW.cur1 (h.c.levels.getD l default) cu = cu * gen ^ (2 * pairs.length) := by
    rw [MidW.cur1, ← hpl, hLp]
  refine ⟨?f_rounds, ?f_sp1, by rw [ht]; exact hwt, ?f_reads, ?f_top, ?f_root2, h1.stateAt, ?f_spf,
    h2.ptrAt, ?f_g17, hP, ?f_lp, hQ, ?f_q, ?f_roots, ?f_glue⟩
  case f_rounds =>
    rw [p4, hWp]
    refine tailC_of pairs _ _ _ _ _ _ (roundC_of hH hNm.1 ?_ ?_ rdj ?_) (fun j hj ↦ ?_)
    · intro rd' hm'
      rcases Nat.eq_zero_or_pos l with h0 | h0
      · obtain ⟨e1, e2⟩ := haR0 h0
        show PtrAt rd' (Sp.mid l).aR _
        rw [e1, ← hca, ← hst, e2]
        exact hm'.2.2.2.fs0
      · have := (hsp rd' hm').2.1 h0
        rw [hca] at this
        exact this.ptrAt
    · intro rd' hm' j hj
      have := (hsp rd' hm').1 j (by rw [hWp]; exact hj)
      rwa [hWp, hca] at this
    · intro j hj
      rw [mul_gen_pow_add]
      exact (segF hsuf (by omega)).toS
    · have := h.fch_load hS hm (i := (h.c.levels.getD l default).foldsOff + j) (by omega)
      rw [hG j (by rw [hLp]; exact hj)] at this
      rw [(tailRun_claim pairs (h.L l).S (h.L l).s.claim (h.claimAt l)).1]
      rwa [LvAt.alphas, hLp] at this
  case f_sp1 =>
    intro hne
    rw [hWp]
    have hp0 := List.length_pos_iff.mpr hne
    have := hts (pairs.length - 1) (by rw [hWp]; omega)
    rw [hWp, Nat.sub_add_cancel hp0, osRndStA, List.take_length,
      ← tailRun_st pairs _ (h.claimAt l)] at this
    exact this.ptrAt
  case f_reads =>
    rw [hcur1]
    simpa [hWd, LvAt.midW, hLnw] using r2
  case f_top =>
    simpa [hWd, LvAt.midW, hLnw] using hok.top
  case f_root2 =>
    rw [p3]
    simpa [hWd, LvAt.midW] using h.mid_root2 hS hm hl hR
  case f_spf =>
    have hk := (hNm.2.2.2.1 l hl).1
    have hz := h.ood_rows hS hm hl hz0
    rw [← hE.z0] at hz
    obtain ⟨m, hm1⟩ : ∃ m, (h.c.levels.getD l default).logCols = m + 1 :=
      ⟨_ - 1, (Nat.sub_add_cancel hlc).symm⟩
    have hP1 : W.P1 (h.L l).S (h.claimAt l) = commitP1 (h.L l).S1 W.x0 W.x1 := by rw [MidW.P1, hE.S1]
    rw [hm1, oodPt_succ, ← hP1] at hz
    have hs2 : W.S2s (h.c.levels.getD l default) (h.L l).S (h.claimAt l) =
        ((⟨W.P1 (h.L l).S (h.claimAt l), []⟩ : Fs).squeezeN m).2.state := by
      rw [MidW.S2s, hE.S1, hm1, oodPt_succ, ← hP1]
    rw [p9]
    refine osH_named hH hk (spf_pre (spf_two hk) h1.ptrAt (by rw [hm1, Nat.add_sub_cancel]; exact hz)
      (by rw [hm1, Nat.add_sub_cancel, ← hs2]; exact h2.stateAt)) ?_ ?_
    · intro q hq
      simp only [OsKind.spec, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact fixedAtS_run fun rd' hm' ↦ by have := (hsp rd' hm').2.2.1; rwa [hca] at this
      · simp only [List.getD_cons_succ, List.getD_cons_zero]
        exact (h.fixedAt_own (hS.headLt (j := 5) (by omega)) (by unfold osIxQposA; omega)
          (by rw [h9]; show (l + 1) * 24 + _ ≤ _; have : (l + 2) * 24 ≤ h.c.levels.length * 24 :=
            Nat.mul_le_mul_right _ (by omega); unfold ligColsCap at hmid; omega)).toS
    · intro i hi; simp [OsKind.capArgs] at hi
  case f_g17 =>
    rw [hE.S2]
    have hqS : (h.L l).qS h.logN = W'.qS (h.L l).F ((h.L l).mu h.logN) := by unfold LvAt.qS; rw [hd]
    rw [hqS]
    have := hok.ok1
    simp only [LvAt.mu, LvAt.s1, LvAt.F, hLp] at this ⊢
    exact grind_lane this
  case f_lp => exact osH_special hH (hNm.2.2.2.2.1 l hln).1 _ _
  case f_q => exact osH_special hH (hNm.2.2.2.2.1 l hln).2 _ _
  case f_roots =>
    rw [p3]
    simpa [hWd, LvAt.midW] using h.mid_roots hS hm hln
  case f_glue =>
    rw [p10, p6, p7, hE.lam]
    exact h.mid_glue hS hm hl

end
end LeanVM.Guest.B1.Whir
