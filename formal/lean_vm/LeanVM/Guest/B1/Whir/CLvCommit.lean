/-
  LeanVM.Guest.B1.Whir.CLvCommit

  A non-final level's next commitment honestly: the message and its OOD nonce, the OOD grind,
  point and value, and the query nonce.
-/

module

public import LeanVM.Guest.B1.Whir.CLvMsg
import LeanVM.Guest.B1.Whir.CAtoms
import LeanVM.Guest.B1.Whir.CRoundsA
public import LeanVM.Guest.B1.Whir.CLow
public import LeanVM.Guest.B1.Whir.RoundComplete
public import LeanVM.Guest.B1.Whir.OsSites
import LeanVM.Guest.B1.Whir.RoundSound
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.Ring

/-!
# A non-final level's message, honestly

`osCommit_complete`: `sent` allocated at a given pointer; `opening_message` reads the next root's
two cells, the high part and the OOD nonce (`omRets`), the root stored in `sent` and
`level_roots`; the OOD grind's check; the OOD point (`squeeze_point_from`, its state `spfState`);
the value and the query nonce read and permuted (`commitS`), the permutation writing its sponge's
words (`osCommitSite`). Its calls' values: `commitCV`.
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Guest.Value LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {M : Reader → Prop} {H : CallRel → Reader → Prop} {c : OsCfg}

/-- The state after the OOD point's squeezes (`squeeze_point_from`), from the state `S`. -/
def spfState (S : KeccakState) (msg : List E) (n1 : E) (n : ℕ) : KeccakState :=
  ((⟨omState S msg (some n1), []⟩ : Fs).squeezeN (n - 1)).2.state

/-- The query nonce's permutation after the OOD value. -/
def commitS (S : KeccakState) (msg : List E) (n1 : E) (n : ℕ) (y0 nq : E) : KeccakState :=
  ((⟨spfState S msg n1 n, []⟩ : Fs).absorbAll [y0] dsObserve).nonceState nq

/-- The query nonce's permutation takes the OOD value and the nonce together. -/
theorem commitS_eq (S : KeccakState) (msg : List E) (n1 : E) (n : ℕ) (y0 nq : E) :
    commitS S msg n1 n y0 nq = (⟨spfState S msg n1 n, [(y0, dsObserve), (nq, dsPowNonce)]⟩ : Fs).perm := by
  simp [commitS, Fs.absorbAll, Fs.nonceState, Fs.absorb, rateScalars]

/-- The cells the OOD value and the query nonce take: the value and the nonce with their tags. -/
def oodVals (y0 nq : E) : List E := [y0, y0, word 0 1, nq, nq, word 0 4]

/-- The message's calls' values: `opening_message` at the token, the cursor and `sent`, and
`squeeze_point_from` at the message's token and challenge and the OOD point's slot `oz`. -/
def commitCV (S : KeccakState) (msg : List E) (tok n1 cur pS oz : E) (folds : ℕ) : List (List E) :=
  [[tok, cur, pS] ++ omRets S msg (some n1) cur (2 + folds + 1),
    [0, challengeOf (omState S msg (some n1)), oz, 0]]

/-- **A non-final level's message, honestly**, from the sponge's state `S`. -/
theorem osCommit_complete {c : OsCfg} {lvl : ℕ} {lv : OsLv} {st : OsSt} (σ : Val) (hsf : st.Sf c)
    (hok : ∀ C rd, HM M H C rd → st.Ok c σ) (S : KeccakState) (x0 x1 : E) (high : List E)
    (n1 y0 nq pS : E) (hoff : (lvl + 1) * ligColsCap < u128Bound)
    (hom : ∀ C rd, HM M H C rd → C (omName (2 + lv.folds, 1)) [σ (.n st.tok), st.cur σ, pS]
      (omRets S (x0 :: x1 :: high) (some n1) (st.cur σ) (2 + lv.folds + 1)))
    (rd0 : Reader) (hl0 : LowDef 11 rd0)
    (hlowg : ((powCell (omState S (x0 :: x1 :: high) (some n1))).limb 0).lane.toNat %
      2 ^ levelOodGrind = 0)
    (htab : ∀ C rd, H C rd → LowAgree rd rd0) (hfr : FreeHM M H)
    (htW : ∀ C rd, HM M H C rd → WinTabs rd (σ (.n osTabs)))
    (hsent : ∀ C rd, HM M H C rd → LoadHolds rd pS 0 x0 ∧ LoadHolds rd pS 1 x1 ∧
      LoadHolds rd (σ (.n (osRoots c))) (2 * lvl + 2) x0 ∧ LoadHolds rd (σ (.n (osRoots c))) (2 * lvl + 3) x1)
    (hspf : ∀ C rd, HM M H C rd → C (spfName lv.logCols)
      [0, challengeOf (omState S (x0 :: x1 :: high) (some n1)),
        σ (.n (osOodz c)) * gen ^ ((lvl + 1) * ligColsCap)] [0])
    (hys : ∀ C rd, HM M H C rd → ReadsAt rd (st.cur σ * gen ^ (2 + lv.folds + 1)) [y0, nq]) :
    BlkA M H σ st.k (osCommit c lvl lv st).2.k (osCommit c lvl lv st).1 (fun σ' ↦
      OsStep c σ σ' st (osCommit c lvl lv st).2 ∧
      σ' (.n (osCommit c lvl lv st).2.word0) =
        challengeOf (commitS S (x0 :: x1 :: high) n1 lv.logCols y0 nq) ∧
      σ' (.n (osCommit c lvl lv st).2.pow0) =
        powCell (commitS S (x0 :: x1 :: high) n1 lv.logCols y0 nq) ∧
      (osCommit c lvl lv st).2.ys = [(osCommit c lvl lv st).2.ys.getD 0 0] ∧
      σ' (.n ((osCommit c lvl lv st).2.ys.getD 0 0)) = y0 ∧
      σ' (.n (osCommit c lvl lv st).2.sent) = pS ∧ σ' (.n st.k) = gw (2 + lv.folds) ∧
      (osCommit c lvl lv st).2.cur σ' = st.cur σ * gen ^ (2 + lv.folds) * gen ^ 3 ∧
      (osCommit c lvl lv st).2.claim = st.claim ∧
      cvOf (osCommit c lvl lv st).1 σ' = commitCV S (x0 :: x1 :: high) (σ (.n st.tok)) n1 (st.cur σ) pS
        (σ (.n (osOodz c)) * gen ^ ((lvl + 1) * ligColsCap)) lv.folds ∧
      σ' (.n (osCommit c lvl lv st).2.tok) = 0 ∧
      ∀ d : OsLvSp, d.P = spfState S (x0 :: x1 :: high) n1 lv.logCols → d.y0 = y0 → d.nq = nq →
        PermD σ' (osCommitSite c lvl st d)) := by
  set k := st.k with hk
  set msg := x0 :: x1 :: high with hmsg
  set cur := st.cur σ with hcur
  set s0 : OsSt := { st with k := k + 2 } with hs0
  set cu := osCurS s0 with hcu
  set r := cu.2.2.k with hr
  set g := r + 4 + gcLen levelOodGrind - 2 with hgd
  have hgl : 3 ≤ gcLen levelOodGrind := by unfold gcLen; omega
  have hg' : g = r + 4 + (gcLen levelOodGrind - 2) := by omega
  set s1 : OsSt := { cu.2.2 with k := g + 2 } with hs1
  set row0 := (lvl + 1) * ligColsCap with hrow0
  set o0 := osMatS c.plan (osOodz c) row0 s1 with ho0
  set q := o0.2.2.k with hq
  set b := q + 1 with hbd
  set S1 := omState S msg (some n1) with hS1
  set S' := commitS S msg n1 lv.logCols y0 nq with hS
  have kB : osB c + 39 ≤ k := hsf.kB
  have kr : k + 2 ≤ r := osCurS_k s0
  have kq : g + 2 ≤ q := osMatS_k c.plan (osOodz c) row0 s1
  have pcu : cu.2.1 < r := osMat_ptr_lt _ _ _ (show st.cb < k + 2 by have := hsf.below.cb; omega)
  have po0 : o0.2.1 < q := osMatS_ptr_lt _ _ _ _ (show osB c + 26 < g + 2 by omega)
  have hmb1 : MatsBelow s1.k s1.mats := show MatsBelow (g + 2) st.mats from fun m hm ↦ by
    obtain ⟨a, b, d⟩ := hsf.below.mats m hm; exact ⟨by omega, by omega, by omega⟩
  have htk : st.tok < k := hsf.below.tok
  -- the heap and the cursor
  have b1 := BlkA.seq (M := M) (H := H) (show k ≤ k + 2 by omega) kr (heap_blk σ (2 + lv.folds) k pS)
    (B := cu.1) (OutB := fun σ' ↦ σ' (.n cu.2.1) = σ (.n st.cb) * gen ^ st.co) fun σ1 ha1 _ ↦ by
      have hc := osCurS_blkA (M := M) (H := H) (st := s0) σ1 (show st.cb < k + 2 by have := hsf.below.cb; omega)
        hsf.co
      rw [ha1 st.cb hsf.below.cb] at hc
      exact hc
  -- the message, its grind and the root
  have b2 := BlkA.seq (M := M) (H := H) (le_trans (by omega) kr) (show r ≤ r + 4 by omega) b1
    (B := [.call (omName (2 + lv.folds, 1)) ([st.tok, cu.2.1, k + 1].map V.n) (osRun r 4)])
    (OutB := fun σ' ↦ ∀ j < 4, σ' (.n (r + j)) =
      (omRets S msg (some n1) cur (2 + lv.folds + 1)).getD j 0)
    fun σ1 ha1 ho1 ↦ by
      refine call_blk _ (omRets_length _ _ _ _ _) (fun i hi ↦ ?_) fun C rd hH ↦ ?_
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl
        · omega
        · exact pcu
        · omega
      · obtain ⟨⟨-, e1⟩, ecu⟩ := ho1 C rd hH
        have hargs : [st.tok, cu.2.1, k + 1].map (fun i ↦ σ1 (.n i)) = [σ (.n st.tok), cur, pS] := by
          simp only [List.map_cons, List.map_nil]
          rw [ecu, e1, ha1 _ htk]
          rfl
        rw [hargs]
        exact hom C rd hH
  have b2g := BlkA.seq (M := M) (H := H) (show k ≤ r + 4 by omega)
    (show r + 4 ≤ r + 4 + (gcLen levelOodGrind - 2) by omega) b2
    (B := gcInlineT levelOodGrind (r + 4) (.n (r + 1)) (.n osTabs)) (OutB := fun _ ↦ True)
    fun σ1 ha1 ho1 ↦ BlkA.of_ne fun ⟨C0, rd1, hH1⟩ ↦ by
      obtain ⟨-, e2⟩ := ho1 C0 rd1 hH1
      have e1 : σ1 (.n (r + 1)) = powCell S1 := by
        rw [e2 1 (by omega)]; rfl
      refine gc_blk (b := levelOodGrind) (o := r + 4) (wi := r + 1) (ti := osTabs) rd0 hl0 (by decide)
        (by omega) (by simp only [osTabs]; omega) (by rw [e1]; exact hlowg) htab hfr fun C rd hH ↦ ?_
      rw [ha1 _ (by simp only [osTabs]; omega)]
      exact htW C rd hH
  rw [← hg'] at b2g
  have b3 := BlkA.seq (M := M) (H := H) (show k ≤ g by omega) (show g ≤ g + 2 by omega) b2g
    (B := [osLd g (k + 1) 0, osLd g (osRoots c) (2 * lvl + 2), osLd (g + 1) (k + 1) 1,
      osLd (g + 1) (osRoots c) (2 * lvl + 3)])
    (OutB := fun σ' ↦ σ' (.n g) = x0 ∧ σ' (.n (g + 1)) = x1) fun σ1 ha1 ho1 ↦ by
      refine BlkA.ofHM (lstF g [x0, x1]) fun C rd hH σ' ha hr' ↦ ?_
      have v0 := lstF_at hr' (by simp) 0 (by simp)
      have v1 := lstF_at hr' (by simp) 1 (by simp)
      simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero] at v0 v1
      obtain ⟨⟨⟨⟨-, e1⟩, -⟩, -⟩, -⟩ := ho1 C rd hH
      obtain ⟨l0, l1, l2, l3⟩ := hsent C rd hH
      have ep : σ' (.n (k + 1)) = pS := by rw [ha _ (by omega), e1]
      have er : σ' (.n (osRoots c)) = σ (.n (osRoots c)) := by
        rw [ha _ (show osB c + 14 < g by omega), ha1 _ (by show osB c + 14 < k; omega)]
      refine ⟨?_, v0, v1⟩
      simp only [allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_load, osLd, ep, er, v0, v1]
      exact ⟨l0, l2, l1, l3⟩
  -- the OOD point
  have b4 := BlkA.seq (M := M) (H := H) (show k ≤ g + 2 by omega) kq b3 (B := o0.1)
    (OutB := fun σ' ↦ σ' (.n o0.2.1) = σ (.n (osOodz c)) * gen ^ row0 ∧ MatsOk σ' o0.2.2.mats ∧
      MatsBelow o0.2.2.k o0.2.2.mats) fun σ1 ha1 _ ↦ by
      have h := osMatS_blkA (M := M) (H := H) (P := c.plan) (base := (osOodz c)) (off := row0) (s := s1) σ1
        (show osB c + 26 < g + 2 by omega) hmb1 (fun C rd hH ↦
          matsOk_agree (hok C rd hH).mats hsf.below.mats fun i hi ↦ ha1 i hi) hoff
      rw [ha1 (osOodz c) (by show osB c + 26 < k; omega)] at h
      exact h
  have b5 := BlkA.seq (M := M) (H := H) (show k ≤ q by omega) (show q ≤ q + 1 by omega) b4
    (B := [.call (spfName lv.logCols) ([r + 2, r, o0.2.1].map V.n) (osRun q 1)])
    (OutB := fun σ' ↦ ∀ j < 1, σ' (.n (q + j)) = [(0 : E)].getD j 0) fun σ1 ha1 ho1 ↦ by
      refine call_blk _ rfl (fun i hi ↦ ?_) fun C rd hH ↦ ?_
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl <;> omega
      · obtain ⟨⟨⟨⟨-, e2⟩, -⟩, -⟩, eo, -⟩ := ho1 C rd hH
        have hargs : [r + 2, r, o0.2.1].map (fun i ↦ σ1 (.n i)) =
            [0, challengeOf S1, σ (.n (osOodz c)) * gen ^ row0] := by
          simp only [List.map_cons, List.map_nil]
          rw [e2 2 (by omega), show r = r + 0 from rfl, e2 0 (by omega), eo]
          rfl
        rw [hargs]
        exact hspf C rd hH
  -- the value and the query nonce
  have b8 := BlkA.seq (M := M) (H := H) (show k ≤ q + 1 by omega) (show q + 1 ≤ b + 6 by omega) b5
    (B := [osLd b (r + 3) 0, osCp (b + 1) b, osCst (b + 2) (word 0 1),
        osLd (b + 3) (r + 3) 1, osCp (b + 4) (b + 3), osCst (b + 5) (word 0 4)])
    (OutB := fun σ' ↦ ∀ j < 6, σ' (.n (b + j)) = (oodVals y0 nq).getD j 0)
    fun σ1 ha1 ho1 ↦ by
      refine BlkA.ofHM (lstF b (oodVals y0 nq)) fun C rd hH σ' ha hr' ↦ ?_
      have hv : ∀ j < 6, σ' (.n (b + j)) = (oodVals y0 nq).getD j 0 := fun j hj ↦
        lstF_at hr' (by simp [oodVals, hbd]) j (by simp [oodVals]; omega)
      refine ⟨?_, hv⟩
      obtain ⟨⟨⟨⟨⟨⟨-, -⟩, e2⟩, -⟩, -⟩, -⟩, -⟩ := ho1 C rd hH
      have hcb : σ' (.n (r + 3)) = cur * gen ^ (2 + lv.folds + 1) := by
        rw [ha _ (by omega), e2 3 (by omega)]; rfl
      have hys' := hys C rd hH
      have l0 : LoadHolds rd (σ' (.n (r + 3))) 0 y0 := by rw [hcb]; exact hys' 0 (by simp)
      have l1 : LoadHolds rd (σ' (.n (r + 3))) 1 nq := by rw [hcb]; exact hys' 1 (by simp)
      have v0 := hv 0 (by omega); have v1 := hv 1 (by omega); have v2 := hv 2 (by omega)
      have v3 := hv 3 (by omega); have v4 := hv 4 (by omega); have v5 := hv 5 (by omega)
      simp only [oodVals, List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero] at v0 v1 v2 v3 v4 v5
      simp only [allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_copy, holds_load, holds_const, osCp,
        osLd, osCst, v0, v1, v2, v3, v4, v5, true_and, and_true]
      exact ⟨l0, l1⟩
  -- the permutation
  have b9 := BlkA.seq (M := M) (H := H) (show k ≤ b + 6 by omega) (show b + 6 ≤ b + 6 + 3 by omega) b8
    (B := [osKeccak (osMsg [b + 1, b + 2, b + 4, b + 5] (osZ c)) q (b + 6)])
    (OutB := fun σ' ↦ ∀ i < 3, σ' (.n (b + 6 + i)) = [challengeOf S', powCell S', 0].getD i 0)
    fun _ _ _ ↦ keccak_blk _ (osMsg_length _ _) hfr
  have ek : (osCommit c lvl lv st).2.k = b + 6 + 3 := rfl
  rw [ek]
  refine BlkA.congr (BlkA.monoH b9.agree fun C rd hH σ' ha ⟨ho, hag⟩ ↦ ?_) (by
    simp only [osCommit, List.append_assoc, List.cons_append, List.nil_append]; rfl)
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨eh0, eh1⟩, ecu⟩, e2⟩, -⟩, -⟩, eo, hm1, hb1⟩, espf⟩, e8⟩, e9⟩ := ho
  have hok' := hok C rd hH
  refine ⟨⟨⟨⟨⟨?_, ?_, ?_, ?_⟩, by show 2 < u128Bound; unfold u128Bound; omega, ?_⟩, hm1,
    (hok'.agree fun i hi ↦ hag i hi).pad⟩, by omega, hag⟩, ?_, ?_, rfl, ?_, eh1, eh0, ?_, rfl, ?_,
    by show σ' (.n (b + 6 + 2)) = 0; simpa using e9 2 (by omega), ?_⟩
  · show b + 8 < b + 6 + 3; omega
  · show r + 3 < b + 6 + 3; omega
  · show st.claim < b + 6 + 3; have := hsf.below.claim; omega
  · intro m hm; obtain ⟨a, b', d⟩ := hb1 m hm
    exact ⟨by have : m.out < q := a; show _ < b + 6 + 3; omega,
      by have : m.src < q := b'; show _ < b + 6 + 3; omega,
      by have : m.base < q := d; show _ < b + 6 + 3; omega⟩
  · show osZ c + 2 ≤ b + 6 + 3; have := hsf.k; omega
  · show σ' (.n (b + 6)) = _
    simpa using e9 0 (by omega)
  · show σ' (.n (b + 6 + 1)) = _
    exact e9 1 (by omega)
  · show σ' (.n b) = y0
    simpa [oodVals] using e8 0 (by omega)
  · simp only [OsSt.cur]
    show σ' (.n (r + 3)) * gen ^ 2 = _
    rw [e2 3 (by omega)]
    simp only [omRets, List.getD_cons_succ, List.getD_cons_zero, hcur, OsSt.cur]
    ring
  · have hcalls : (osCommit c lvl lv st).1.filterMap callVs =
        [[st.tok, cu.2.1, k + 1].map V.n ++ osRun r 4, [r + 2, r, o0.2.1].map V.n ++ osRun q 1] := by
      unfold osCommit
      dsimp only
      simp only [calls_append, osHeap_calls, osCurS_calls, gcInlineT_calls, osMatS_calls, List.nil_append]
      rfl
    have e2' : ∀ j < 4, σ' (.n (r + j)) = (omRets S msg (some n1) cur (2 + lv.folds + 1)).getD j 0 := e2
    rw [cvOf_of_calls hcalls]
    simp only [List.map_cons, List.map_nil, List.map_append]
    rw [osRun_vals (omRets_length _ _ _ _ _) e2', osRun_vals (n := 1) (rets := [0]) rfl espf]
    rw [ecu, eh1, eo, ha _ htk, e2' 2 (by omega), show r = r + 0 from rfl, e2' 0 (by omega)]
    rfl
  · intro d hP hy hn
    have hz := (hok'.agree fun i hi ↦ hag i hi).pad
    show PermD σ' ⟨osMsg [b + 1, b + 2, b + 4, b + 5] (osZ c), q, b + 6,
      ⟨d.P, [(d.y0, dsObserve), (d.nq, dsPowNonce)]⟩, true⟩
    have v1 := e8 1 (by omega); have v2 := e8 2 (by omega)
    have v4 := e8 4 (by omega); have v5 := e8 5 (by omega)
    have w0 := e9 0 (by omega); have w1 := e9 1 (by omega)
    simp only [oodVals, List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero] at v1 v2 v4 v5 w0 w1
    unfold PermD
    dsimp only
    rw [hP, hy, hn, ← commitS_eq]
    exact ⟨osMsg_tag hz.1 hz.2 (ps := [(y0, dsObserve), (nq, dsPowNonce)]) rfl (by simp)
      (by simp only [List.map_cons, List.map_nil, v1, v2, v4, v5]; rfl), w0, w1⟩

end
end LeanVM.Guest.B1.Whir
