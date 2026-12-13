/-
  Guest.Functions.Whir.CHonLvCM

  A non-final level's MidC at the honest data, from `OsHA`.
-/

module

public import Guest.Functions.Whir.CHonLvC
import Guest.Functions.Whir.CHonMemFin
public import Guest.Functions.Whir.CHonNames
import Guest.Functions.Whir.CHonMemLv
import Guest.Functions.Whir.CHonLvP

/-!
# `MidC` from `OsHA`

`midC_of`: on every call relation and memory satisfying `OsHA` at the honest buffers and a
sponge's data `Sp` naming the run's state at level `l < yr` (`osLvStA`) with the level's words and
pointers `p` (`LvAt.midW`), level `l`'s calls and memory at the honest data (`LvAt.midW` with the
level's root's cells, its `sent` and `p`), from
the run's step (`LvAt.NextStep`), the configuration's facts and the run facts named as
hypotheses: the row against the Spec's level, the level's words a suffix of the cursor's, the next root, the fold challenges, the rounds' counts, the out-of-domain
points' lengths. The dispatches into `level_positions` and `level_queries` hold under `OsHA` at
any returns. `spMid`: the runs the sponge's memory holds at level `l`, in the level's guest data.
-/

namespace LeanVM.Guest.Functions.Whir

open LeanVM.Guest.Functions LeanVM.Parameters Common.Parameters Pcs.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest
  LeanVM.Guest.Functions Common Common.Parameters
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  Common.KeccakHash Common.Parameters Common.Transcript

@[expose] public section

theorem seg_eq {A B C : List E} {k : ℕ} (hk : k = A.length) : ((A ++ (B ++ C)).drop k).take B.length = B := by
  subst hk; simp

theorem MidW.S1_cl (W : MidW) (lv : OsLv) (S : KeccakState) (cl cl' : E) : W.S1 lv S cl = W.S1 lv S cl' := by
  simp only [MidW.S1, roundsTr_cap]

/-- Two levels' guest data with the same words and pointers (any `sent`, roots). -/
def MidW.SameSp (W' W : MidW) : Prop :=
  W'.rw = W.rw ∧ W'.x0 = W.x0 ∧ W'.x1 = W.x1 ∧ W'.high = W.high ∧ W'.n1 = W.n1 ∧ W'.y0 = W.y0 ∧
    W'.nq = W.nq ∧ W'.aC = W.aC ∧ W'.t1 = W.t1 ∧ W'.t2 = W.t2 ∧ W'.aP = W.aP ∧ W'.tq = W.tq

theorem LvAt.midW_sameSp (L : LvAt) (r0 r1 pS pS' : E) (p : E × E × E × E × E) :
    (L.midW r0 r1 pS p).SameSp (L.midW r0 r1 pS' p) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The runs the sponge's memory holds at a non-final level**, at the level's guest data `W`,
from the state `S` and any claim. -/
theorem spMid {rd : Reader} {c : OsCfg} {Sp : OsSpD} {l : ℕ} (hl : l < c.yrLevel) {S : KeccakState}
    (hst : osLvStA c Sp l = S) {W : MidW} (hW : (Sp.mid l).SameSp W) (cl : E) (hm : OsSpMemA rd c Sp) :
    RunHeld rd W.aC (W.S1 (osLvA c l) S cl) ∧
      RunHeld rd W.t1 (omState ⟨W.S1 (osLvA c l) S cl, []⟩ W.msg (some W.n1)) ∧
      RunHeld rd W.t2 (spfState (W.S1 (osLvA c l) S cl) W.msg W.n1 (osLvA c l).logCols) ∧
      RunHeld rd W.aP (W.S2 (osLvA c l) S cl) ∧ RunHeld rd W.tq (W.S3 (osLvA c l) S cl) := by
  have hne : l ≠ c.yrLevel := by omega
  obtain ⟨erw, ex0, ex1, ehi, en1, ey0, enq, eaC, et1, et2, eaP, etq⟩ := hW
  have e1 : ∀ cl', (Sp.mid l).S1 (osLvA c l) S cl' = W.S1 (osLvA c l) S cl := fun cl' ↦ by
    simp only [MidW.S1, roundsTr_cap, erw]
  have emsg : (Sp.mid l).msg = W.msg := by simp only [MidW.msg, ex0, ex1, ehi]
  have e2 : ∀ cl', (Sp.mid l).S2 (osLvA c l) S cl' = W.S2 (osLvA c l) S cl := fun cl' ↦ by
    simp only [MidW.S2, e1, emsg, en1, ey0, enq]
  have e3 : ∀ cl', (Sp.mid l).S3 (osLvA c l) S cl' = W.S3 (osLvA c l) S cl := fun cl' ↦ by
    simp only [MidW.S3, e2]
  have eIn : osMsgInA c Sp l = W.S1 (osLvA c l) S cl := by
    simp only [osMsgInA, hne, ↓reduceIte, hst, e1]
  have eM : osMsgA c Sp l = (W.msg, W.n1) := by simp only [osMsgA, hne, ↓reduceIte, emsg, en1]
  obtain ⟨h1, h2, h3, h4, h5⟩ := hm.2.1 l hl
  rw [eaC, eIn] at h1
  rw [et1, osMsgOutA, eIn, eM] at h2
  rw [et2, eIn, emsg, en1] at h3
  rw [eaP, hst, e2] at h4
  rw [etq, hst, e3] at h5
  exact ⟨h1, h2, h3, h4, h5⟩

/-- **A non-final level's calls and memory**, honestly. -/
theorem midC_of {h : OsHD} {b : ℕ} {cur tabs : E} {xs : List E} {l : ℕ} {Sp : OsSpD}
    {p : E × E × E × E × E} (hS : HonStatic h.c) (hNm : HonNames h.c) (hl : l < h.c.yrLevel) {σ : Val}
    (hp : ∀ i < 9, σ (.n (osB h.c + 12 + 2 * i)) = osPtrA h.c b i) (ht : σ (.n osTabs) = tabs)
    (hN : LvAt.NextStep h.logN l (h.L l) (h.L (l + 1)))
    (hfold : (h.L l).level.fold = ((h.c.levels.getD l default)).folds) (hmu : (h.L l).mu h.logN = ((h.c.levels.getD l default)).logCols)
    (hdep : ((h.c.levels.getD l default)).depth = (h.L l).dp h.logN) (hq : (h.L l).level.queries = ((h.c.levels.getD l default)).queries)
    (hsq : ((h.c.levels.getD l default)).squeezes = sqCount (128 / ((h.c.levels.getD l default)).depth) ((h.c.levels.getD l default)).queries)
    (hsuf : (h.L l).xs <:+ xs)
    (hR : digestHalves (h.root (l + 1)) = ((h.L l).nw.x0, (h.L l).nw.x1))
    (hG : ∀ j < ((h.c.levels.getD l default)).folds, h.G.getD (((h.c.levels.getD l default)).foldsOff + j) 0 =
      (roundsSpec ((h.c.levels.getD l default)).folds (h.L l).s (h.L l).S (h.L l).rw).1.alphas.getD
        ((h.L l).s.alphas.length + j) 0)
    (hL : h.Ls.length = h.c.levels.length)
    (hrl : ∀ i < h.c.levels.length, (h.L i).rounds.length = ((h.c.levels.getD i default)).folds)
    (hz0 : ((h.L l).osRec h.logN).z0.length = ((h.c.levels.getD l default)).logCols)
    (hst : osLvStA h.c Sp l = h.SAt l)
    (hmid : (Sp.mid l).SameSp ((h.L l).midW (digestHalves (h.root l)).1 (digestHalves (h.root l)).2
      (osPtrA h.c b (11 + l)) p)) :
    ∀ C rd, OsHA C rd h.c b h.own cur tabs xs Sp →
      MidC C rd σ h.c l ((h.c.levels.getD l default)) (h.SAt l) (h.claimAt l)
        (cur * gen ^ (xs.length - (h.xsAt l).length))
        ((h.L l).midW (digestHalves (h.root l)).1 (digestHalves (h.root l)).2
          (osPtrA h.c b (11 + l)) p) := by
  intro C rd hH
  have hsp := fun rd' (hm' : OsMemQ h.c b h.own cur tabs xs Sp rd') ↦
    spMid hl hst hmid (h.claimAt l) hm'.2.2.2
  have hyr := hS.yr
  have hln : l < h.c.levels.length := by omega
  have hrdx : ReadsAt rd cur xs := hH.1.1
  have hwt : WinTabs rd tabs := hH.1.2.1
  have hm : OsMemA rd h.c b h.own := hH.1.2.2.1
  obtain ⟨hC, h1, h2, hP, hQ⟩ := hsp rd hH.1
  obtain ⟨rw, W', hd, hrl7, hrok, hxsL, -, hnext, -, -, -⟩ := id hN
  have hLrw : (h.L l).rw = rw := by simp only [LvAt.rw, hd]
  have hLnw : (h.L l).nw = W' := by simp only [LvAt.nw, hd]
  have hxa : h.xsAt l = (h.L l).xs := by
    simp only [OsHD.xsAt, show l ≤ h.c.yrLevel by omega, ↓reduceIte]
  have hca : h.SAt l = (h.L l).S := by
    simp only [OsHD.SAt, show l ≤ h.c.yrLevel by omega, ↓reduceIte]
  rw [hxa, hca]
  rw [hca] at hC h1 h2 hP hQ
  have hE := midEqs hN hfold hmu hdep hq hsq (digestHalves (h.root l)).1 (digestHalves (h.root l)).2
    (osPtrA h.c b (11 + l)) (h.claimAt l) p
  have hW := lvAt_words (h.L l) h.logN hdep hq hsq
  -- the head's pointers
  have p3 : σ (.n (osRoots h.c)) = osPtrA h.c b 1 := hp 1 (by norm_num)
  have p4 : σ (.n (osFch h.c)) = osPtrA h.c b 2 := hp 2 (by norm_num)
  have p5 : σ (.n (osCoefs h.c)) = osPtrA h.c b 3 := hp 3 (by norm_num)
  have p6 : σ (.n (osBetas h.c)) = osPtrA h.c b 4 := hp 4 (by norm_num)
  have p7 : σ (.n (osMus h.c)) = osPtrA h.c b 5 := hp 5 (by norm_num)
  have p8 : σ (.n (osHs h.c)) = osPtrA h.c b 6 := hp 6 (by norm_num)
  have p9 : σ (.n (osOodz h.c)) = osPtrA h.c b 7 := hp 7 (by norm_num)
  have p10 : σ (.n (osOodSc h.c)) = osPtrA h.c b 8 := hp 8 (by norm_num)
  -- the level's words
  have hrwl : rw.length = 5 * ((h.c.levels.getD l default)).folds := by rw [hrl7, hfold]
  have hhl : W'.high.length = ((h.c.levels.getD l default)).folds := by rw [hnext.hlen, hfold]
  have hxs' : (h.L l).xs = rw ++ ((W'.x0 :: W'.x1 :: W'.high) ++
      ([W'.n1] ++ ([W'.y0, W'.nn] ++ (h.L (l + 1)).xs))) := by
    rw [hxsL]; simp [NextW.words]
  have hlen : (h.L l).xs.length = 5 * ((h.c.levels.getD l default)).folds + (2 + ((h.c.levels.getD l default)).folds) + 1 + 2 +
      (h.L (l + 1)).xs.length := by
    rw [hxs']; simp [hrwl, hhl]; omega
  have e0 : (((h.L l).xs.drop 0).take rw.length) = rw := by
    rw [hxs', List.drop_zero, List.take_left' rfl]
  have e1 : (((h.L l).xs.drop (5 * ((h.c.levels.getD l default)).folds)).take (W'.x0 :: W'.x1 :: W'.high).length) =
      W'.x0 :: W'.x1 :: W'.high := by
    rw [hxs']; exact seg_eq hrwl.symm
  have e1n : (((h.L l).xs.drop (5 * ((h.c.levels.getD l default)).folds + (2 + ((h.c.levels.getD l default)).folds))).take 1) =
      [W'.n1] := by
    rw [hxs', ← List.append_assoc]
    exact seg_eq (B := [W'.n1]) (by simp [hrwl, hhl]; omega)
  have e2 : (((h.L l).xs.drop (5 * ((h.c.levels.getD l default)).folds + (2 + ((h.c.levels.getD l default)).folds) + 1)).take 2) =
      [W'.y0, W'.nn] := by
    rw [hxs', ← List.append_assoc, ← List.append_assoc]
    exact seg_eq (B := [W'.y0, W'.nn]) (by simp [hrwl, hhl]; omega)
  have hml : (W'.x0 :: W'.x1 :: W'.high).length = 2 + ((h.c.levels.getD l default)).folds := by simp [hhl]; omega
  -- the reads at the cursor
  have r0 := segR hrdx hsuf (k := 0) (m := rw.length) (by omega)
  rw [e0, Nat.add_zero] at r0
  have r1 := segR hrdx hsuf (k := 5 * ((h.c.levels.getD l default)).folds) (m := (W'.x0 :: W'.x1 :: W'.high).length)
    (by rw [hml]; omega)
  rw [e1] at r1
  have r1n := segR hrdx hsuf (k := 5 * ((h.c.levels.getD l default)).folds + (2 + ((h.c.levels.getD l default)).folds)) (m := 1)
    (by omega)
  rw [e1n] at r1n
  have r2 := segR hrdx hsuf (k := 5 * ((h.c.levels.getD l default)).folds + (2 + ((h.c.levels.getD l default)).folds) + 1) (m := 2)
    (by omega)
  rw [e2] at r2
  -- the level's Spec values
  have hqS : (h.L l).qS h.logN = W'.qS (rsF (h.L l).level (h.L l).S rw)
      (h.logN - (rsSt (h.L l).level (h.L l).s (h.L l).S rw).alphas.length) := by
    simp only [LvAt.qS, hd, LvAt.F, LvAt.mu, LvAt.s1, hLrw]
  -- sizes
  have h9 : (osSizesL h.c).getD 7 0 = h.c.levels.length * 24 := by
    rw [hS.head (j := 7) (by omega)]; rfl
  have hmid := hS.mid hl
  have hsz0 := hS.sent hl
  have hfe := h.foldsEnd_le hS hln
  have h4 : (osSizesL h.c).getD 2 0 = h.c.nFolds := by rw [hS.head (j := 2) (by omega)]; rfl
  have h5 : (osSizesL h.c).getD 3 0 = 2 * h.c.nFolds := by rw [hS.head (j := 3) (by omega)]; rfl
  refine ⟨?f_rounds, ?f_om, ?f_g0, by rw [ht]; exact hwt, ?f_sent, ?f_spf, h2.ptrAt, ?f_ys, ?f_g17, hP,
    ?f_lp, hQ.ptrAt, ?f_hs, ?f_q, ?f_roots, ?f_glue⟩
  case f_rounds =>
    rw [p4, p5, ht]
    change RoundsH rd (osPtrA h.c b 2) (osPtrA h.c b 3) tabs _ _ _ _ _ (h.L l).rw
    rw [hLrw]
    refine roundsH_of hwt ((h.c.levels.getD l default)).folds
      ((h.c.levels.getD l default)).foldsOff (h.L l).S (h.claimAt l) _ rw hrwl r0 ?_
    rw [← hfold]
    refine roundsMem_of _ _ (h.L l).s (h.L l).S (h.claimAt l) rw hrok (fun j hj ↦ ?_) (fun j hj ↦ ?_)
    · rw [hfold] at hj ⊢
      have := h.fch_load hS hm (i := ((h.c.levels.getD l default)).foldsOff + j) (by omega)
      rw [hG j hj, hLrw] at this
      exact this
    · rw [hfold] at hj ⊢
      obtain ⟨a0, a1⟩ := h.coefs_load hS hm (i := ((h.c.levels.getD l default)).foldsOff + j) (by omega)
      rw [h.allRounds_getD hS hL hrl hln hj] at a0 a1
      simp only [LvAt.rounds, rsRounds, hLrw, hfold] at a0 a1
      exact ⟨a0, a1⟩
  case f_om =>
    have hk := (hNm.2.2.2.1 l hl).1
    have hw0 := h.ownW_sent hl
    have hrd := h.reads hm (hS.sentLt (le_of_lt hl)) (by unfold osIxQposA; omega)
      (by rw [hw0, hsz0]; simp only [OsHD.sentC, hLnw, List.length_cons, hhl]; omega)
    rw [hw0] at hrd
    refine osH_named hH hk ?_ ?_
    · refine omN_pre hC.ptrAt ?_ ?_ ?_ ?_ h1.stateAt
      · simp only [MidW.msg, LvAt.midW, hLnw]; exact hml
      · simp only [MidW.msg, LvAt.midW, hLnw, MidW.cur1, mul_gen_pow_add]; exact r1
      · simp only [LvAt.midW, hLnw, MidW.cur1, mul_gen_pow_add]
        have := r1n 0 (by simp)
        rw [loadHolds_mul_gen_pow] at this ⊢
        rw [show xs.length - (h.L l).xs.length + 5 * ((h.c.levels.getD l default)).folds +
            (2 + ((h.c.levels.getD l default)).folds) =
          xs.length - (h.L l).xs.length + (5 * ((h.c.levels.getD l default)).folds +
            (2 + ((h.c.levels.getD l default)).folds)) + 0 by omega]
        exact this
      · exact hrd
    · intro q hq
      simp only [OsKind.spec, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact fixedAtS_run fun rd' hm' ↦ (hsp rd' hm').1
      · simp only [List.getD_cons_succ, List.getD_cons_zero, MidW.cur1, mul_gen_pow_add]
        exact (segF hsuf (by rw [hlen]; omega)).toS
      · simp only [List.getD_cons_succ, List.getD_cons_zero]
        exact (h.fixedAt_own0 (hS.sentLt (le_of_lt hl)) (by unfold osIxQposA; omega) (by rw [hsz0])).toS
  case f_g0 =>
    have hlane := grind_lane (by decide) (hnext.ok0.resolve_left (by decide))
    simp only [NextW.F1] at hlane
    rw [hE.S1]
    simp only [LvAt.midW, hLnw, MidW.msg, omState]
    unfold LvAt.S1
    rw [hLrw]
    exact hlane
  case f_sent =>
    rw [p3]
    exact h.mid_sent hS hm hl hR
  case f_spf =>
    have hk := (hNm.2.2.2.1 l hl).2.1
    have hz := h.ood_rows hS hm hl hz0
    rw [← hE.z0] at hz hz0
    rw [p9]
    refine osH_named hH hk (spf_pre (spf_two hk) h1.ptrAt ?_ h2.stateAt) ?_
    · rw [hE.S1]; exact hz
    · intro q hq
      simp only [OsKind.spec, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact fixedAtS_run fun rd' hm' ↦ (hsp rd' hm').2.1
      · simp only [List.getD_cons_succ, List.getD_cons_zero]
        have hc24 : ((h.c.levels.getD l default)).logCols ≤ 24 := hmid.1
        exact (h.fixedAt_own (hS.headLt (j := 7) (by omega)) (by unfold osIxQposA; omega)
          (by rw [h9]; show (l + 1) * 24 + _ ≤ _; omega)).toS
  case f_ys =>
    simp only [LvAt.midW, hLnw, MidW.cur1, mul_gen_pow_add, Nat.add_assoc]
    exact r2
  case f_g17 =>
    rw [hE.S2, hqS]
    exact grind_lane (bits := Whir.queryGrindingBits) (n := W'.nn)
      (s := (oodPt (rsF (h.L l).level (h.L l).S rw) (W'.x0 :: W'.x1 :: W'.high) W'.n1
        (h.logN - (rsSt (h.L l).level (h.L l).s (h.L l).S rw).alphas.length)).2.absorbAll [W'.y0]
          dsObserve) (by decide) hnext.ok1
  case f_lp =>
    exact osH_special hH (hNm.2.2.2.2.1 l hln).1 _ _
  case f_roots =>
    rw [p3]
    exact h.mid_roots hS hm hln
  case f_hs =>
    intro j hj
    rw [p8]
    exact h.mid_hs hS hm hl hj
  case f_q => exact osH_special hH (hNm.2.2.2.2.1 l hln).2 _ _
  case f_glue =>
    rw [p10, p6, p7, hE.lam]
    exact h.mid_glue hS hm hl
end
end LeanVM.Guest.Functions.Whir
