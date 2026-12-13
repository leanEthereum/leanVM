/-
  Guest.Functions.Whir.CLvCommit

  A non-final level's next commitment honestly: the message and its OOD nonce, the OOD grind,
  point and value, and the query nonce.
-/

module

public import Guest.Functions.Whir.CLvMsg
import Guest.Functions.Whir.CAtoms
import Guest.Functions.Whir.CRoundsA
public import Guest.Functions.Whir.CLow
public import Guest.Functions.Whir.RoundComplete
import Guest.Functions.Whir.RoundSound
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.Ring

/-!
# A non-final level's message, honestly

`osCommit_complete`: `sent` allocated at a given pointer; `opening_message` reads the next root's
two cells, the high part and the OOD nonce (`omRets`), the root stored in `sent` and
`level_roots`; the OOD grind's check; the OOD point (`squeeze_point_from`, its state `spfState`);
the value and the query nonce read and permuted from the state loaded through
`squeeze_point_from`'s pointer (`commitS`), the sponge then its output run. Its calls' values:
`commitCV`.
-/

namespace LeanVM.Guest.Functions.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.Functions Common
  Common.Parameters
open LeanVM.Guest.Value LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  Common.Parameters Common.Transcript

@[expose] public section

variable {M : Reader → Prop} {H : CallRel → Reader → Prop} {c : OsCfg}

/-- The state after the OOD point's squeezes (`squeeze_point_from`), from the state `S`. -/
def spfState (S : KeccakState) (msg : List E) (n1 : E) (n : ℕ) : KeccakState :=
  ((⟨omState ⟨S, []⟩ msg (some n1), []⟩ : Fs).squeezeN (n - 1)).2.state

/-- The query nonce's permutation after the OOD value. -/
def commitS (S : KeccakState) (msg : List E) (n1 : E) (n : ℕ) (y0 nq : E) : KeccakState :=
  ((⟨spfState S msg n1 n, []⟩ : Fs).absorbAll [y0] dsObserve).nonceState nq

/-- The query nonce's permutation takes the OOD value and the nonce together. -/
theorem commitS_eq (S : KeccakState) (msg : List E) (n1 : E) (n : ℕ) (y0 nq : E) :
    commitS S msg n1 n y0 nq = (⟨spfState S msg n1 n, [(y0, dsObserve), (nq, dsPowNonce)]⟩ : Fs).perm := by
  simp [commitS, Fs.absorbAll, Fs.nonceState, Fs.absorb, rateScalars]

/-- The cells the OOD value and the query nonce take: the value and the nonce with their tags. -/
def oodVals (y0 nq : E) : List E := [y0, y0, word 0 1, nq, nq, word 0 4]

/-- The message's calls' values: `opening_message` at the pointer, the cursor and `sent`, its
output run at `t1`; `squeeze_point_from` at that pointer, the message's challenge and the OOD
point's slot `oz`, its last output run at `t2`. -/
def commitCV (S : KeccakState) (msg : List E) (sp n1 cur pS oz : E) (folds : ℕ) (t1 t2 : E) :
    List (List E) :=
  [[sp, cur, pS] ++ omRets S msg (some n1) cur (2 + folds + 1) t1,
    [t1, challengeOf (omState ⟨S, []⟩ msg (some n1)), oz, t2]]

/-- **A non-final level's message, honestly**, from the sponge holding the state `S`, its pointer
value `a0`: `opening_message`'s output run at `t1`, `squeeze_point_from`'s at `t2`; the sponge
then the query nonce's permutation's output run. -/
theorem osCommit_complete {c : OsCfg} {lvl : ℕ} {lv : OsLv} {st : OsSt} (σ : Val) (hsf : st.Sf c)
    (hok : ∀ C rd, HM M H C rd → st.Ok c σ) (S : KeccakState) (x0 x1 : E) (high : List E)
    (n1 y0 nq pS t1 t2 a0 : E) (hoff : (lvl + 1) * ligColsCap < u128Bound)
    (hsp : ∀ C rd, HM M H C rd → SpHeld rd σ st.run st.sp S)
    (ha0 : ∀ C rd, HM M H C rd → if st.run then RunHeld rd a0 S else a0 = σ (.n st.sp))
    (hom : ∀ C rd, HM M H C rd → C (omName (2 + lv.folds, 1)) [a0, st.cur σ, pS]
      (omRets S (x0 :: x1 :: high) (some n1) (st.cur σ) (2 + lv.folds + 1) t1))
    (rd0 : Reader) (hl0 : LowDef 11 rd0)
    (hlowg : ((powCell (omState ⟨S, []⟩ (x0 :: x1 :: high) (some n1))).limb 0).lane.toNat %
      2 ^ levelOodGrind = 0)
    (htab : ∀ C rd, H C rd → LowAgree rd rd0)
    (htW : ∀ C rd, HM M H C rd → WinTabs rd (σ (.n osTabs)))
    (hsent : ∀ C rd, HM M H C rd → LoadHolds rd pS 0 x0 ∧ LoadHolds rd pS 1 x1 ∧
      LoadHolds rd (σ (.n (osRoots c))) (2 * lvl + 2) x0 ∧ LoadHolds rd (σ (.n (osRoots c))) (2 * lvl + 3) x1)
    (hspf : ∀ C rd, HM M H C rd → C (spfName lv.logCols)
      [t1, challengeOf (omState ⟨S, []⟩ (x0 :: x1 :: high) (some n1)),
        σ (.n (osOodz c)) * gen ^ ((lvl + 1) * ligColsCap)] [t2])
    (ht2 : ∀ C rd, HM M H C rd → PtrAt rd t2 (spfState S (x0 :: x1 :: high) n1 lv.logCols))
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
      cvOf (osCommit c lvl lv st).1 σ' = commitCV S (x0 :: x1 :: high) a0 n1 (st.cur σ) pS
        (σ (.n (osOodz c)) * gen ^ ((lvl + 1) * ligColsCap)) lv.folds t1 t2 ∧
      (osCommit c lvl lv st).2.run = true ∧
      RunOf σ' (osRun (osCommit c lvl lv st).2.sp 13) (commitS S (x0 :: x1 :: high) n1 lv.logCols y0 nq)) := by
  refine BlkA.of_ne fun ⟨C0, rd1, hH1⟩ ↦ ?_
  set k := st.k with hk
  set msg := x0 :: x1 :: high with hmsg
  set cur := st.cur σ with hcur
  set s0 : OsSt := { st with k := k + 2 } with hs0
  set m := osPtr s0 with hm
  have hb0 : s0.Below := ⟨by show st.sp < k + 2; have := hsf.below.sp; omega,
    fun h ↦ by have := hsf.below.run h; show st.sp + 13 ≤ k + 2; omega,
    by show st.cb < k + 2; have := hsf.below.cb; omega, by show st.claim < k + 2; have := hsf.below.claim; omega,
    fun p hp ↦ by have := hsf.below.pad p hp; show p + 5 ≤ k + 2; omega,
    show MatsBelow (k + 2) st.mats from fun q hq ↦ by
      obtain ⟨a1, a2, a3⟩ := hsf.below.mats q hq; exact ⟨by omega, by omega, by omega⟩⟩
  obtain ⟨mb, mk0, -, -, -, -, -, mrun⟩ := osPtr_facts hb0
  rw [← hm] at mb mk0 mrun
  have mk : k + 2 ≤ m.2.k := mk0
  set cu := osCurS m.2 with hcu
  set r := cu.2.2.k with hr
  set g := r + 4 + gcLen levelOodGrind - 2 with hgd
  have hgl : 3 ≤ gcLen levelOodGrind := by unfold gcLen; omega
  have hg' : g = r + 4 + (gcLen levelOodGrind - 2) := by omega
  set s1 : OsSt := { cu.2.2 with k := g + 2 } with hs1
  set row0 := (lvl + 1) * ligColsCap with hrow0
  set o0 := osMatS c.plan (osOodz c) row0 s1 with ho0
  set q := o0.2.2.k with hq
  set b := q + 1 with hbd
  set S1 := omState ⟨S, []⟩ msg (some n1) with hS1
  set S2 := spfState S msg n1 lv.logCols with hS2
  set S' := commitS S msg n1 lv.logCols y0 nq with hS
  have kB : osB c + 39 ≤ k := hsf.kB
  have kr : k + 2 ≤ r := le_trans mk (osCurS_k m.2)
  have kmr : m.2.k ≤ r := osCurS_k m.2
  have kq : g + 2 ≤ q := osMatS_k c.plan (osOodz c) row0 s1
  have pcu : cu.2.1 < r := osMat_ptr_lt _ _ _ (show st.cb < m.2.k by have := hsf.below.cb; omega)
  have po0 : o0.2.1 < q := osMatS_ptr_lt _ _ _ _ (show osB c + 26 < g + 2 by omega)
  have hmb1 : MatsBelow s1.k s1.mats := show MatsBelow (g + 2) st.mats from fun m hm ↦ by
    obtain ⟨a, b, d⟩ := hsf.below.mats m hm; exact ⟨by omega, by omega, by omega⟩
  have hspk : st.sp < k := hsf.below.sp
  have hpad0 : o0.2.2.pad = st.pad := rfl
  obtain ⟨ss, p, j, e⟩ : ∃ ss p j, osPad o0.2.2.pad (b + 11) = (ss, p, j) := ⟨_, _, _, rfl⟩
  have hpj : b + 11 ≤ j ∧ p + 5 ≤ j := by
    rw [hpad0] at e
    cases hpad : st.pad with
    | none =>
      rw [hpad] at e
      simp only [osPad, Prod.mk.injEq] at e
      obtain ⟨-, h1, h2⟩ := e
      omega
    | some p0 =>
      have := hsf.below.pad p0 hpad
      rw [hpad] at e
      simp only [osPad, Prod.mk.injEq] at e
      obtain ⟨-, h1, h2⟩ := e
      omega
  -- the heap, the sponge's pointer and the cursor
  have b0 := BlkA.seq (M := M) (H := H) (show k ≤ k + 2 by omega) mk (heap_blk σ (2 + lv.folds) k pS)
    (B := m.1) (OutB := fun σ' ↦ σ' (.n m.2.sp) = a0 ∧ m.2.run = false) fun σ1 ha1 _ ↦
    osPtr_blk (S := S) hb0
      (fun C rd hC hr ↦ (OsSt.spHeld_agree hsf.below (fun i hi ↦ ha1 i hi) (hsp C rd hC)).runOf hr)
      fun C rd hC ↦ by
        have h := ha0 C rd hC
        show if st.run then RunHeld rd a0 S else a0 = σ1 (.n st.sp)
        rw [ha1 _ hspk]; exact h
  have b1 := BlkA.seq (M := M) (H := H) (show k ≤ m.2.k by omega) kmr b0
    (B := cu.1) (OutB := fun σ' ↦ σ' (.n cu.2.1) = σ (.n st.cb) * gen ^ st.co) fun σ1 ha1 _ ↦ by
      have hc := osCurS_blkA (M := M) (H := H) (st := m.2) σ1
        (show st.cb < m.2.k by have := hsf.below.cb; omega) hsf.co
      rw [show m.2.cb = st.cb from rfl, show m.2.co = st.co from rfl, ha1 st.cb hsf.below.cb] at hc
      exact hc
  -- the message, its grind and the root
  have b2 := BlkA.seq (M := M) (H := H) (le_trans (by omega) kr) (show r ≤ r + 4 by omega) b1
    (B := [.call (omName (2 + lv.folds, 1)) ([m.2.sp, cu.2.1, k + 1].map V.n) (osRun r 4)])
    (OutB := fun σ' ↦ ∀ j < 4, σ' (.n (r + j)) =
      (omRets S msg (some n1) cur (2 + lv.folds + 1) t1).getD j 0)
    fun σ1 ha1 ho1 ↦ by
      refine call_blk _ (omRets_length _ _ _ _ _ _) (fun i hi ↦ ?_) fun C rd hH ↦ ?_
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl
        · have := mb.sp; omega
        · exact pcu
        · omega
      · obtain ⟨⟨⟨-, e1⟩, ep, -⟩, ecu⟩ := ho1 C rd hH
        have hargs : [m.2.sp, cu.2.1, k + 1].map (fun i ↦ σ1 (.n i)) = [a0, cur, pS] := by
          simp only [List.map_cons, List.map_nil]
          rw [ecu, e1, ep]
          rfl
        rw [hargs]
        exact hom C rd hH
  have b2g := BlkA.seq (M := M) (H := H) (show k ≤ r + 4 by omega)
    (show r + 4 ≤ r + 4 + (gcLen levelOodGrind - 2) by omega) b2
    (B := gcInlineT levelOodGrind (r + 4) (.n (r + 1)) (.n osTabs)) (OutB := fun _ ↦ True)
    fun σ1 ha1 ho1 ↦ by
      obtain ⟨-, e2⟩ := ho1 C0 rd1 hH1
      have e1 : σ1 (.n (r + 1)) = powCell S1 := by
        rw [e2 1 (by omega)]; rfl
      refine gc_blk (b := levelOodGrind) (o := r + 4) (wi := r + 1) (ti := osTabs) rd0 hl0 (by decide)
        (by omega) (by simp only [osTabs]; omega) (by rw [e1]; exact hlowg) htab fun C rd hH ↦ ?_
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
      obtain ⟨⟨⟨⟨⟨-, e1⟩, -⟩, -⟩, -⟩, -⟩ := ho1 C rd hH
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
    (OutB := fun σ' ↦ ∀ j < 1, σ' (.n (q + j)) = [t2].getD j 0) fun σ1 ha1 ho1 ↦ by
      refine call_blk _ rfl (fun i hi ↦ ?_) fun C rd hH ↦ ?_
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl <;> omega
      · obtain ⟨⟨⟨⟨-, e2⟩, -⟩, -⟩, eo, -⟩ := ho1 C rd hH
        have hargs : [r + 2, r, o0.2.1].map (fun i ↦ σ1 (.n i)) =
            [t1, challengeOf S1, σ (.n (osOodz c)) * gen ^ row0] := by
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
  -- the five words through `squeeze_point_from`'s pointer, the padding run, the permutation
  have b9 := BlkA.seq (M := M) (H := H) (show k ≤ b + 6 by omega) (show b + 6 ≤ b + 6 + 5 by omega) b8
    (B := stLoadT (.n q) (b + 6)) (OutB := fun σ' ↦ (osRun (b + 6) 5).map σ' = capOf S2)
    fun σ1 _ ho1 ↦ stLoad_blk (by omega) fun C rd hH ↦ by
      obtain ⟨⟨_, e5⟩, _⟩ := ho1 C rd hH
      have := e5 0 (by omega)
      simp only [Nat.add_zero, List.getD_cons_zero] at this
      rw [this]; exact ht2 C rd hH
  have b10 := BlkA.seq (M := M) (H := H) (show k ≤ b + 6 + 5 by omega) (show b + 11 ≤ j by omega) b9
    (B := ss) (OutB := fun σ' ↦ PadRunOk σ' p) fun σ1 ha1 _ ↦ by
      have h := osPad_blk (M := M) (H := H) (σ := σ1) (k := b + 11) (pad := o0.2.2.pad)
        (fun p0 h ↦ by rw [hpad0] at h; have := hsf.below.pad p0 h; omega)
        (fun C rd hC ↦ by rw [hpad0]; exact OsSt.padOk_agree hsf.below ha1 (hok C rd hC).pad)
      rw [e] at h
      exact h
  have b11 := BlkA.seq (M := M) (H := H) (show k ≤ j by omega) (show j ≤ j + 13 by omega) b10
    (B := [osPerm 2 [b + 1, b + 2, b + 4, b + 5] (p + 1) (b + 6) j])
    (OutB := fun σ' ↦ RunOf σ' (osRun j 13) S') fun σ1 _ ho1 ↦ by
      obtain ⟨⟨⟨_, e8⟩, hc⟩, hz⟩ := ho1 C0 rd1 hH1
      have v1 := e8 1 (by omega); have v2 := e8 2 (by omega)
      have v4 := e8 4 (by omega); have v5 := e8 5 (by omega)
      simp only [oodVals, List.getD_cons_zero, List.getD_cons_succ] at v1 v2 v4 v5
      have hx : [b + 1, b + 2, b + 4, b + 5].map (fun j ↦ σ1 (.n j)) =
          [(y0, dsObserve), (nq, dsPowNonce)].flatMap fun p ↦ [p.1, word 0 p.2] := by
        simp only [List.map_cons, List.map_nil, v1, v2, v4, v5, List.flatMap_cons, List.flatMap_nil,
          List.cons_append, List.nil_append, List.append_nil]
        rfl
      have h := permS_blk (M := M) (H := H) (σ := σ1) (k := 2) (xs := [b + 1, b + 2, b + 4, b + 5])
        (z := p + 1) (cap := b + 6) (out := j) (S := S2)
        (ps := [(y0, dsObserve), (nq, dsPowNonce)]) rfl (by simp)
        (by simp) rfl (fun i hi ↦ by
          have := hpj.1
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl | rfl | rfl <;> omega)
        (by omega) (by omega) hx (by simpa using hz)
        (by omega) hc
      rw [← commitS_eq] at h
      exact h
  have hst2 : (osCommit c lvl lv st).2 =
      { o0.2.2 with
        k := j + 13
        sp := j
        run := true
        cb := r + 3
        co := 2
        pad := some p
        word0 := j
        pow0 := j + 1
        sent := k + 1
        ys := [b] } := by
    have h : (osCommit c lvl lv st).2 =
        { o0.2.2 with
          k := (osPad o0.2.2.pad (b + 11)).2.2 + 13
          sp := (osPad o0.2.2.pad (b + 11)).2.2
          run := true
          cb := r + 3
          co := 2
          pad := some (osPad o0.2.2.pad (b + 11)).2.1
          word0 := (osPad o0.2.2.pad (b + 11)).2.2
          pow0 := (osPad o0.2.2.pad (b + 11)).2.2 + 1
          sent := k + 1
          ys := [b] } := rfl
    rw [h, e]
  have hstm : (osCommit c lvl lv st).1 = osHeap (2 + lv.folds) k ++ m.1 ++ cu.1 ++
      [.call (omName (2 + lv.folds, 1)) ([m.2.sp, cu.2.1, k + 1].map V.n) (osRun r 4)] ++
      gcInlineT levelOodGrind (r + 4) (.n (r + 1)) (.n osTabs) ++
      [osLd g (k + 1) 0, osLd g (osRoots c) (2 * lvl + 2), osLd (g + 1) (k + 1) 1,
        osLd (g + 1) (osRoots c) (2 * lvl + 3)] ++ o0.1 ++
      [.call (spfName lv.logCols) ([r + 2, r, o0.2.1].map V.n) (osRun q 1)] ++
      [osLd b (r + 3) 0, osCp (b + 1) b, osCst (b + 2) (word 0 1),
        osLd (b + 3) (r + 3) 1, osCp (b + 4) (b + 3), osCst (b + 5) (word 0 4)] ++
      stLoadT (.n q) (b + 6) ++ ss ++ [osPerm 2 [b + 1, b + 2, b + 4, b + 5] (p + 1) (b + 6) j] := by
    have h : (osCommit c lvl lv st).1 = osHeap (2 + lv.folds) k ++ m.1 ++ cu.1 ++
        [.call (omName (2 + lv.folds, 1)) ([m.2.sp, cu.2.1, k + 1].map V.n) (osRun r 4)] ++
        gcInlineT levelOodGrind (r + 4) (.n (r + 1)) (.n osTabs) ++
        [osLd g (k + 1) 0, osLd g (osRoots c) (2 * lvl + 2), osLd (g + 1) (k + 1) 1,
          osLd (g + 1) (osRoots c) (2 * lvl + 3)] ++ o0.1 ++
        [.call (spfName lv.logCols) ([r + 2, r, o0.2.1].map V.n) (osRun q 1)] ++
        [osLd b (r + 3) 0, osCp (b + 1) b, osCst (b + 2) (word 0 1),
          osLd (b + 3) (r + 3) 1, osCp (b + 4) (b + 3), osCst (b + 5) (word 0 4)] ++
        stLoadT (.n q) (b + 6) ++ (osPad o0.2.2.pad (b + 11)).1 ++
        [osPerm 2 [b + 1, b + 2, b + 4, b + 5] ((osPad o0.2.2.pad (b + 11)).2.1 + 1) (b + 6)
          (osPad o0.2.2.pad (b + 11)).2.2] := by
      simp only [osCommit, List.append_assoc, List.cons_append, List.nil_append]
      rfl
    rw [h, e]
  rw [hst2, hstm]
  refine BlkA.monoH b11.agree fun C rd hH σ' ha ⟨ho, hag⟩ ↦ ?_
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨eh0, eh1⟩, ep, -⟩, ecu⟩, e2⟩, -⟩, -⟩, eo, hm1, hb1⟩, espf⟩, e8⟩, _⟩, hpad⟩, rS⟩ := ho
  have hok' := hok C rd hH
  refine ⟨⟨⟨⟨⟨?_, fun _ ↦ ?_, ?_, ?_, fun p0 hp0 ↦ ?_, ?_⟩, by show 2 < u128Bound; unfold u128Bound; omega,
    ?_⟩, hm1, fun p0 hp0 ↦ ?_⟩, by show k ≤ j + 13; omega, hag⟩, ?_, ?_, rfl, ?_, eh1, eh0, ?_, rfl, ?_,
    rfl, rS⟩
  · show j < j + 13; omega
  · show j + 13 ≤ j + 13; omega
  · show r + 3 < j + 13; omega
  · show st.claim < j + 13; have := hsf.below.claim; omega
  · cases Option.some.inj hp0; show p + 5 ≤ j + 13; omega
  · intro m hm; obtain ⟨a, b', d⟩ := hb1 m hm
    exact ⟨by have : m.out < q := a; show _ < j + 13; omega,
      by have : m.src < q := b'; show _ < j + 13; omega,
      by have : m.base < q := d; show _ < j + 13; omega⟩
  · show osHeadK c ≤ j + 13; have := hsf.k; omega
  · cases Option.some.inj hp0; exact hpad
  · show σ' (.n j) = _
    exact (runOf_osRun rS 0 (by omega)).trans (cellsOfState_zero _)
  · show σ' (.n (j + 1)) = _
    exact (runOf_osRun rS 1 (by omega)).trans (cellsOfState_one _)
  · show σ' (.n b) = y0
    simpa [oodVals] using e8 0 (by omega)
  · simp only [OsSt.cur]
    show σ' (.n (r + 3)) * gen ^ 2 = _
    rw [e2 3 (by omega)]
    simp only [omRets, List.getD_cons_succ, List.getD_cons_zero, hcur, OsSt.cur]
    ring
  · have hcalls : (osHeap (2 + lv.folds) k ++ m.1 ++ cu.1 ++
        [Stmt.call (omName (2 + lv.folds, 1)) ([m.2.sp, cu.2.1, k + 1].map V.n) (osRun r 4)] ++
        gcInlineT levelOodGrind (r + 4) (.n (r + 1)) (.n osTabs) ++
        [osLd g (k + 1) 0, osLd g (osRoots c) (2 * lvl + 2), osLd (g + 1) (k + 1) 1,
          osLd (g + 1) (osRoots c) (2 * lvl + 3)] ++ o0.1 ++
        [Stmt.call (spfName lv.logCols) ([r + 2, r, o0.2.1].map V.n) (osRun q 1)] ++
        [osLd b (r + 3) 0, osCp (b + 1) b, osCst (b + 2) (word 0 1),
          osLd (b + 3) (r + 3) 1, osCp (b + 4) (b + 3), osCst (b + 5) (word 0 4)] ++
        stLoadT (.n q) (b + 6) ++ ss ++
        [osPerm 2 [b + 1, b + 2, b + 4, b + 5] (p + 1) (b + 6) j]).filterMap callVs =
        [[m.2.sp, cu.2.1, k + 1].map V.n ++ osRun r 4, [r + 2, r, o0.2.1].map V.n ++ osRun q 1] := by
      have hss : ss.filterMap callVs = [] := by
        have := osPad_calls o0.2.2.pad (b + 11)
        rw [e] at this
        exact this
      have hm1 : m.1.filterMap callVs = [] := osPtr_calls _
      have hcu1 : cu.1.filterMap callVs = [] := osCurS_calls _
      have ho01 : o0.1.filterMap callVs = [] := osMatS_calls _ _ _ _
      simp only [calls_append, osHeap_calls, hm1, hcu1, gcInlineT_calls, ho01, hss,
        List.nil_append, List.append_nil]
      rfl
    have e2' : ∀ j < 4, σ' (.n (r + j)) = (omRets S msg (some n1) cur (2 + lv.folds + 1) t1).getD j 0 := e2
    rw [cvOf_of_calls hcalls]
    simp only [List.map_cons, List.map_nil, List.map_append]
    rw [osRun_vals (omRets_length _ _ _ _ _ _) e2', osRun_vals (n := 1) (rets := [t2]) rfl espf]
    rw [ecu, eh1, eo, ep, e2' 2 (by omega), show r = r + 0 from rfl, e2' 0 (by omega)]
    rfl

end
end LeanVM.Guest.Functions.Whir
