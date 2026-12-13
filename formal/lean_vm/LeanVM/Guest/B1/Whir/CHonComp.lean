/-
  LeanVM.Guest.B1.Whir.CHonComp

  open_stacked's body at the honest data, its blocks composed: the head, the levels, the closing
  rounds and the finish.
-/

module

public import LeanVM.Guest.B1.Whir.CHonStep
public import LeanVM.Guest.B1.Whir.CTail
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.open_stacked__L
import LeanVM.Guest.B1.Whir.LevelLast

/-!
# The body, composed

`body_of`: from the levels in sequence (`QAt 0` to `QAt n`, each level's `RAt`), the closing
rounds' calls and zeroed entries, and the finish's block (its allocations, returns and its
dispatches into `level_residual`), the body before its return holds at values fixed before the
call relation and the memory, with `OsOutA`'s outcome at the helpers' data `D` and the body's
calls' values: the levels', the closing rounds' (`tailCV`) and the finish's, each block's apart; a fact `P` the
levels' block leaves holds at the end.
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Guest.Value LeanVM.Guest.Memory LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakHash

@[expose] public section

theorem allocsAt_flatten (σ : Val) : ∀ L : List (List Stmt), AllocsAt σ L.flatten = (L.map (AllocsAt σ)).flatten
  | [] => rfl
  | a :: L => by rw [List.flatten_cons, allocsAt_append, allocsAt_flatten σ L]; rfl

theorem bufsAt_seq (c : OsCfg) (b j : ℕ) : ∀ n : ℕ,
    ((List.range n).map fun l ↦ bufsAt c b (j + l) 1).flatten = bufsAt c b j n
  | 0 => by simp [bufsAt]
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.flatten_append, bufsAt_seq c b j n]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
    rw [bufsAt_add]

theorem cvOf_flatten (σ : Val) : ∀ L : List (List Stmt), cvOf L.flatten σ = (L.map (cvOf · σ)).flatten
  | [] => rfl
  | a :: L => by rw [List.flatten_cons, cvOf_append, cvOf_flatten σ L]; rfl

/-- The head's allocations. -/
theorem head_allocs {c : OsCfg} (hS : BodyStatic c) {σ' : Val} {P : ℕ → E} {ri : ℕ}
    (hpt : c.posTotal.getD ri 0 = osPosTotal c)
    {ov : E} (hv : ∀ j < 25, σ' (.n (osB c + 11 + j)) =
      (headVals c P (gen ^ ri) (gw (c.posTotal.getD ri 0)) ov).getD j 0) :
    AllocsAt σ' (osHead c).1 = (List.range 9).map fun i ↦ (P i, (osSizesL c).getD i 0) := by
  obtain ⟨hH, -, -, hlen, -, hHs, -, -, -, -, -, -, -, -, hlt⟩ := hS
  simp only [AllocsAt, hH, headAllocsV, List.map_append, List.map_map]
  rw [show List.range 9 = List.range 7 ++ [7, 8] from rfl, List.map_append]
  refine congrArg₂ (· ++ ·) ?_ ?_
  · refine List.map_congr_left fun i hi ↦ ?_
    have hi' := List.mem_range.mp hi
    obtain ⟨e1, e2⟩ := headVals_at (qt := osPosTotal c) hv i hi'
    simp only [Function.comp_apply, Sum.elim_inr, e1, e2, hHs i (by omega)]
    rw [logG_gw (by have := hlt i (by omega); rwa [hHs i (by omega)] at this)]
  · have v14 := hv 14 (by omega)
    have v22 := hv 22 (by omega)
    have v23 := hv 23 (by omega)
    simp only [headVals, ligNRates, List.range_succ, List.range_zero, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero] at v14 v22 v23
    have h7 := hHs 7 (by omega)
    have h8 := hHs 8 (by omega)
    simp only [headSizes, List.getD_cons_succ, List.getD_cons_zero] at h7 h8
    simp only [List.map_cons, List.map_nil, Sum.elim_inl, Sum.elim_inr]
    rw [show osB c + 11 + 14 = osPosTab c by show _ = osB c + 25; omega] at v14
    rw [show osB c + 11 + 23 = osQpos c by show _ = osB c + 26 + 4 + 4; omega] at v23
    have hlt8 : osPosTotal c + qFold < 2 ^ 64 - 1 := by
      have := hlt 8 (by omega); rwa [h8] at this
    have hsz : logG (gw (c.posTotal.getD ri 0) * gw qFold) = osPosTotal c + qFold := by
      rw [hpt, gw_eq (by unfold u128Bound; omega), gw_eq (by decide), ← pow_add, logG_gen_pow hlt8]
    rw [show osB c + 29 + ligNRates = osB c + 11 + 22 by show osB c + 29 + 4 = _; omega, v14, v22,
      v23, h7, h8, hsz]
    rfl

/-- Only the final level allocates: its normalized polynomial. -/
theorem flatten_last {α : Type*} (y : ℕ) (x : List α) :
    ((List.range (y + 1)).map fun l ↦ if l = y then x else []).flatten = x := by
  rw [List.range_succ, List.map_append, List.flatten_append]
  have : ((List.range y).map fun l ↦ if l = y then x else []).flatten = [] := by
    simp only [List.flatten_eq_nil_iff, List.mem_map, List.mem_range]
    rintro _ ⟨l, hl, rfl⟩
    simp [show l ≠ y by omega]
  simp [this]

/-- The finish's state and tail challenges' value after the levels and the closing rounds. -/
abbrev osFinSt (c : OsCfg) : OsSt := (osTail c (osLvsEnd c)).2.1
abbrev osFinTch (c : OsCfg) : ℕ := (osTail c (osLvsEnd c)).2.2

variable {M : Reader → Prop} {H : CallRel → Reader → Prop}

/-- What the closing rounds leave. -/
def OutT (h : OsHD) (b : ℕ) (tabs cur : E) (xs : List E) (a0 : E) (ts : List E) (σ' : Val) : Prop :=
  let c := h.c
  let s := osLvsEnd c
  let t := (osTail c s).2.1
  t.Ok c σ' ∧ s.k ≤ t.k ∧ (∀ i < 7, σ' (.n (osB c + 12 + 2 * i)) = osPtrA c b i) ∧
    σ' (.n (osQpos c)) = osPtrA c b osIxQposA ∧ σ' (.n osTabs) = tabs ∧
    σ' (.n s.k) = gw yrLogCap ∧ σ' (.n (osTail c s).2.2) = osPtrA c b osIxTchA ∧
    σ' (.n t.claim) = (tailRun h.Lf.fw.pairs (h.SAt c.levels.length) (h.claimAt c.levels.length)).2.1 ∧
    t.cur σ' = cur * gen ^ (xs.length - (h.xsAt c.levels.length).length + 2 * c.yrLog) ∧
    (∀ l < c.levels.length, RtVals σ' t.rts t.k l (c.levels.getD l default)) ∧
    cvOf (osTail c s).1 σ' = tailCV h.Lf.fw.pairs (h.SAt c.levels.length) a0 (h.claimAt c.levels.length)
      (cur * gen ^ (xs.length - (h.xsAt c.levels.length).length)) ts

/-- **The body, composed.** -/
theorem body_of {h : OsHD} {Sp : OsSpD} {b : ℕ} {args : List E} {cur tabs : E}
    {xs : List E}
    {tgt inn res : E} {own : List (List E)} {D : ℕ → OsLvData} {CVL : ℕ → E → List (List E)}
    {CVF : List (List E)} {P : Val → Prop} (hS : BodyStatic h.c) {ri placed nl e e' : ℕ}
    (hsel : args.getD 0 0 = gen ^ ri) (hri : ri < ligNRates) (hpt : h.c.posTotal.getD ri 0 = osPosTotal h.c)
    (ha1 : args.getD 1 0 = Sp.fs0) (hS0 : Sp.S0 = h.SAt 0)
    (ha2 : args.getD 2 0 = h.claimAt 0) (hg : args.getD 5 0 = gen ^ placed)
    (ha6 : args.getD 6 0 = cur) (ha7 : args.getD 7 0 = tabs)
    (hLn : LanesH h.c placed nl e e') (hzn : h.z = lanes0 - nl)
    (rd0 : Reader) (hl0 : LowDef 11 rd0) (hag0 : ∀ C rd, H C rd → LowAgree rd rd0)
    (hx0 : (h.xsAt 0).length = xs.length)
    (hrate : ∀ l < h.c.levels.length, LvRate (Val.ofArgs args) h.c l (h.c.levels.getD l default))
    (hroot : ∀ C rd, HM M H C rd → LoadHolds rd (osPtrA h.c b 1) 0 (args.getD 3 0) ∧
      LoadHolds rd (osPtrA h.c b 1) 1 (args.getD 4 0) ∧
      (∀ r < ligNRates, LoadHolds rd (osPtrA h.c b 7) r (gw (h.c.posTotal.getD r 0))) ∧
      C fn_idx% «assert_small_g_power» [gen ^ e, args.getD 8 0] [] ∧
      C fn_idx% «assert_small_g_power» [gen ^ e', args.getD 8 0] [])
    (hlvs : ∀ st σ, QAt h Sp b tabs cur xs 0 st σ →
      BlkA M H σ st.k (osLevels h.c 0 h.c.levels st).2.k (osLevels h.c 0 h.c.levels st).1 (fun σ' ↦
        st.k ≤ (osLevels h.c 0 h.c.levels st).2.k ∧
        QAt h Sp b tabs cur xs h.c.levels.length (osLevels h.c 0 h.c.levels st).2 σ' ∧
        (∀ i < h.c.levels.length, RAt h b tabs i (D i).ptr (D i).ret σ' ∧
          cvOf (osLevel h.c i (h.c.levels.getD i default) (osStAt h.c i)).1 σ' = CVL i (σ' (.n osRate))) ∧
        P σ'))
    (hD : ∀ l < h.c.levels.length, (D l).w0 = h.word l 0 ∧ (l ≠ h.c.yrLevel → (D l).lam = h.lamAt l))
    (hrootA : ∀ l < h.c.levels.length, osRootA own l = digestHalves (h.root l))
    (hpl : h.Lf.fw.pairs.length = h.c.yrLog)
    (hT : ∀ C rd, HM M H C rd → TailC C rd (osPtrA h.c b osIxTchA) 0 h.Lf.fw.pairs
      (h.SAt h.c.levels.length) Sp.fin.tq (h.claimAt h.c.levels.length)
      (cur * gen ^ (xs.length - (h.xsAt h.c.levels.length).length)) Sp.ts)
    (hz : ∀ C rd, HM M H C rd → ∀ i < yrLogCap - h.c.yrLog,
      LoadHolds rd (osPtrA h.c b osIxTchA) (h.c.yrLog + i) 0)
    (hfin : ∀ σ, (osLvsEnd h.c).Sf h.c → (osFinSt h.c).Ok h.c σ →
      (∀ l < h.c.levels.length, RtVals σ (osFinSt h.c).rts (osFinSt h.c).k l (h.c.levels.getD l default)) →
      (∀ i < 7, σ (.n (osB h.c + 12 + 2 * i)) = osPtrA h.c b i) → σ (.n (osQpos h.c)) = osPtrA h.c b osIxQposA →
      σ (.n osTabs) = tabs → σ (.n (osFinTch h.c)) = osPtrA h.c b osIxTchA →
      σ (.n (osFinSt h.c).claim) = (tailRun h.Lf.fw.pairs (h.SAt h.c.levels.length)
        (h.claimAt h.c.levels.length)).2.1 →
      BlkA M H σ (osFinSt h.c).k (finEnd h.c (osFinSt h.c) (osFinTch h.c)) (osFinishA h.c (osFinSt h.c) (osFinTch h.c)).1
        (fun σ' ↦ (osFinSt h.c).k ≤ finEnd h.c (osFinSt h.c) (osFinTch h.c) ∧
          AllocsAt σ' (osFinishA h.c (osFinSt h.c) (osFinTch h.c)).1 = bufsAt h.c b osIxPtA 6 ∧
          (osFinishA h.c (osFinSt h.c) (osFinTch h.c)).2.map σ' =
            [tgt, osPtrA h.c b osIxPtA, osPtrA h.c b osIxPt1A, inn, res] ∧
          (∀ l < h.c.yrLevel,
            ((osLrCalls h.c).getD l ([], [])).1.map σ' =
              [osPtrA h.c b osIxQposA * gen ^ (osLvA h.c l).posOff,
                osPtrA h.c b osIxBdA * gen ^ (l * ligColsCap), (D l).mu,
                gen ^ ((osLvA h.c l).queries / resBatch), gen ^ ((osLvA h.c l).queries % resBatch)] ∧
            ((osLrCalls h.c).getD l ([], [])).2.map σ' =
              [(osLrRetA h.c own l (D l).mu).1, (osLrRetA h.c own l (D l).mu).2] ∧
            ((osSlowCalls h.c).getD l ([], [])).1.map σ' =
              [osPtrA h.c b osIxQposA * gen ^ (osLvA h.c l).posOff,
                osPtrA h.c b osIxFchA * gen ^ (osLvA h.c l).resFoldOff, osPtrA h.c b osIxTchA,
                (D l).lam, osZA own l, gen ^ ((osLvA h.c l).queries / resBatch),
                gen ^ ((osLvA h.c l).queries % resBatch)] ∧
            ((osSlowCalls h.c).getD l ([], [])).2.map σ' = [osSlowRetA h.c own l (D l).lam (osZA own l)]) ∧
          cvOf (osFinishA h.c (osFinSt h.c) (osFinTch h.c)).1 σ' = CVF)) :
    ∃ kEnd, BlkA M H (Val.ofArgs args) 9 kEnd (osBodyA h.c) (fun σ' ↦
      OsOutA h.c b tabs tgt inn res own D h.z e e' σ' ∧
      cvOf (osBodyA h.c) σ' = [[gen ^ e, args.getD 8 0], [gen ^ e', args.getD 8 0]] ++
        (List.range h.c.levels.length).flatMap (fun i ↦ CVL i (Val.ofArgs args (.n osRate))) ++
        tailCV h.Lf.fw.pairs (h.SAt h.c.levels.length) Sp.fin.tq (h.claimAt h.c.levels.length)
          (cur * gen ^ (xs.length - (h.xsAt h.c.levels.length).length)) Sp.ts ++ CVF ∧ P σ' ∧
      (∀ i < h.c.levels.length,
        cvOf (osLevel h.c i (h.c.levels.getD i default) (osStAt h.c i)).1 σ' = CVL i (σ' (.n osRate))) ∧
      cvOf (osTail h.c (osLvsEnd h.c)).1 σ' = tailCV h.Lf.fw.pairs (h.SAt h.c.levels.length) Sp.fin.tq
        (h.claimAt h.c.levels.length) (cur * gen ^ (xs.length - (h.xsAt h.c.levels.length).length)) Sp.ts) := by
  set c := h.c with hc
  set n := c.levels.length with hn
  have hS' := hS
  obtain ⟨-, -, hTl, hlen, hyr, -, -, hs10, -, -, -, -, -, -, -⟩ := hS
  have hyr' : c.yrLevel + 1 = n := hyr
  have hlen' : (osSizesL c).length = 17 := hlen
  have hs10' : (osSizesL c).getD 10 0 = yrLogCap := hs10
  set σ0 := Val.ofArgs args with hσ0
  -- the head
  have b0 := osHead_complete (M := M) (H := H) c σ0 (osPtrA c b) (ri := ri) (by exact hsel) hri
    (by exact hg) hLn rd0 hl0 hag0 fun C rd hH ↦ hroot C rd hH
  -- the levels
  have bL := fun σ1 (ha : AgreeBelow 9 σ0 σ1) (ho : ∀ C rd, HM M H C rd → (osHead c).2.Ok c σ1 ∧
      (∀ j < 25, σ1 (.n (osB c + 11 + j)) = (headVals c (osPtrA c b) (gen ^ ri)
        (gw (c.posTotal.getD ri 0)) (gen ^ e')).getD j 0) ∧
      σ1 (.n (osZeros c)) = gen ^ (lanes0 - nl) ∧ σ1 (.n (osRest c)) = gen ^ e ∧
      AgreeBelow 9 σ0 σ1) ↦
    BlkA.of_ne (M := M) (H := H) fun ⟨C0, rd0, hH0⟩ ↦ by
      obtain ⟨hok, hv, hzv, -, -⟩ := ho C0 rd0 hH0
      have v23 := hv 23 (by omega)
      simp only [headVals, ligNRates, List.range_succ, List.range_zero, List.map_cons, List.map_nil,
        List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero] at v23
      have hq : QAt h Sp b tabs cur xs 0 (osHead c).2 σ1 := by
        refine ⟨(osStFrom_zero c 0 c.levels _).symm, hok, fun i hi ↦ (headVals_at (qt := 0) hv i hi).2, v23,
          ?_, by rw [hzv, hzn], fun l hl ↦ ?_, ?_, ?_, by show 0 ≤ 0; omega, fun rd hm ↦ ?_,
          fun h0 ↦ absurd rfl h0, fun h0 ↦ ⟨rfl, ?_⟩, fun h0 ↦ absurd h0 (by omega), rfl,
          fun l hl ↦ absurd hl (by omega)⟩
        · rw [ha _ (by show 7 < 9; omega)]; exact ha7
        · obtain ⟨ri, hri, hx, hlen, hlv⟩ := hrate l hl
          exact ⟨ri, hri, by rw [ha _ (show 0 < 9 by omega)]; exact hx, hlen, hlv⟩
        · show σ1 (.n 2) = _
          rw [ha 2 (by omega)]; exact ha2
        · show σ1 (.n 6) * gen ^ 0 = _
          rw [ha 6 (by omega), hx0, Nat.sub_self, pow_zero, mul_one, mul_one]; exact ha6
        · show PtrAt rd (σ1 (.n 1)) (h.SAt 0)
          rw [ha 1 (by omega), hσ0, ofArgs_n, ha1, ← hS0]
          exact hm.1
        · show σ1 (.n 1) = _
          rw [ha 1 (by omega), hσ0, ofArgs_n, ha1]
      exact hlvs (osHead c).2 σ1 hq
  have h13 : 9 ≤ (osHead c).2.k := by show 9 ≤ osHeadK c; simp only [osHeadK, ligNRates]; omega
  have b1 := BlkA.seqK b0 (fun _ _ ↦ h13) bL (fun σ' ho ↦ ho.1)
  -- the closing rounds
  have bT := fun σ2 (_ : AgreeBelow 9 σ0 σ2) (ho : ∀ C rd, HM M H C rd →
      ((osHead c).2.Ok c σ2 ∧ (∀ j < 25, σ2 (.n (osB c + 11 + j)) = (headVals c (osPtrA c b) (gen ^ ri)
        (gw (c.posTotal.getD ri 0)) (gen ^ e')).getD j 0) ∧
        σ2 (.n (osZeros c)) = gen ^ (lanes0 - nl) ∧ σ2 (.n (osRest c)) = gen ^ e ∧
        AgreeBelow 9 σ0 σ2) ∧ ((osHead c).2.k ≤ (osLevels c 0 c.levels (osHead c).2).2.k ∧
        QAt h Sp b tabs cur xs c.levels.length (osLevels c 0 c.levels (osHead c).2).2 σ2 ∧
        (∀ i < c.levels.length, RAt h b tabs i (D i).ptr (D i).ret σ2 ∧
          cvOf (osLevel c i (c.levels.getD i default) (osStAt c i)).1 σ2 = CVL i (σ2 (.n osRate))) ∧
        P σ2)) ↦
    show BlkA M H σ2 (osLevels c 0 c.levels (osHead c).2).2.k (osTail c (osLvsEnd c)).2.1.k
      (osTail c (osLvsEnd c)).1 (OutT h b tabs cur xs Sp.fin.tq Sp.ts) from
    BlkA.of_ne (M := M) (H := H) fun ⟨C0, rd0, hH0⟩ ↦ by
      have hq : QAt h Sp b tabs cur xs n (osLevels c 0 c.levels (osHead c).2).2 σ2 := (ho C0 rd0 hH0).2.2.1
      obtain ⟨hrn, hsv⟩ := hq.last (by show n = c.yrLevel + 1; omega)
      have hcl := hq.claim
      have hcu := hq.cur
      have h0 := osTail_complete (M := M) (H := H) (c := c) (st := (osLevels c 0 c.levels (osHead c).2).2) σ2
        hq.ok.sf (fun _ _ _ ↦ hq.ok) (osPtrA c b osIxTchA) (h.SAt n) h.Lf.fw.pairs Sp.fin.tq Sp.ts hpl
        (fun _ _ _ h1 ↦ absurd h1 (by rw [hrn]; decide))
        (fun _ _ _ ↦ by rw [hrn]; exact hsv.symm)
        (fun C rd hH ↦ by rw [hcl, hcu]; exact hT C rd hH) hz
      refine h0.monoH fun C rd hH σ' _ ⟨hstep, e0, e1, e2, ecl, ecur, ecv⟩ ↦ ?_
      rw [hcl] at ecl
      rw [hcu] at ecur
      rw [hcl, hcu] at ecv
      have k43 : osB c + 36 ≤ (osLevels c 0 c.levels (osHead c).2).2.k := hq.ok.sf.kB
      refine ⟨hstep.ok, hstep.le, fun i hi ↦ ?_, ?_, ?_, e1, ?_, ecl, ?_, fun l hl ↦ ?_, ecv⟩
      · rw [hstep.agree _ (by show osB c + 12 + 2 * i < _; omega)]; exact hq.ptr i hi
      · rw [hstep.agree _ (by show osB c + 34 < _; omega)]; exact hq.qp
      · rw [hstep.agree _ (by show 7 < _; simp only [osB] at k43; omega)]; exact hq.tabs
      · exact (congrArg (fun k ↦ σ' (.n k)) e0).trans e2
      · exact ecur.trans (by rw [mul_assoc, ← pow_add])
      · have := (hq.rts l hl).agree hstep.le hstep.agree
        rwa [← osTail_rts c (osLevels c 0 c.levels (osHead c).2).2] at this
  have b2 := BlkA.seqK b1 (fun σ' ho ↦ le_trans h13 ho.2.1) bT (fun σ' ho ↦ ho.2.1)
  -- the finish
  have b3 := BlkA.seqK b2 (fun σ' ho ↦ le_trans (le_trans h13 ho.1.2.1) ho.2.2.1) (fun σ3 _ ho ↦ BlkA.of_ne (M := M) (H := H) fun ⟨C0, rd0, hH0⟩ ↦ by
      obtain ⟨hok3, -, hp, hqp, ht, -, htc, hcl, -, hrv, -⟩ := (ho C0 rd0 hH0).2
      exact hfin σ3 (ho C0 rd0 hH0).1.2.2.1.ok.sf hok3 hrv hp hqp ht htc hcl) (fun σ' ho ↦ by exact ho.1)
  have eB : (osHead c).1 ++ (osLevels c 0 c.levels (osHead c).2).1 ++ (osTail c (osLvsEnd c)).1 ++
      (osFinishA c (osFinSt c) (osFinTch c)).1 = osBodyA c := by
    simp only [osBodyA, osLvsEnd, osFinSt, osFinTch, List.append_assoc]
  rw [eB] at b3
  refine ⟨_, BlkA.mono b3 fun σ' ⟨⟨⟨⟨_, hv, hzv, hRest, hag0⟩, _, hqn, hR, hP⟩, hOT⟩, _, hFA, hFR, hFC, hCF⟩ ↦ ?_⟩
  have hOver : σ' (.n (osOver c)) = gen ^ e' := by
    have := hv 24 (by omega)
    simp only [headVals, ligNRates, List.range_succ, List.range_zero, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero] at this
    rw [show osOver c = osB c + 11 + 24 by show osB c + 26 + 4 + 5 = _; omega]
    exact this
  refine ⟨?_, ?_, hP, fun i hi ↦ (hR i hi).2, hOT.2.2.2.2.2.2.2.2.2.2⟩
  have hal : AllocsAt σ' (osBodyA c) = bufsAt c b 0 (osSizesL c).length := by
    rw [← eB, allocsAt_append, allocsAt_append, allocsAt_append, hFA, head_allocs hS' hpt hv,
      osLevels_split c 0 c.levels (osHead c).2, allocsAt_flatten, List.map_map]
    have hlv' : ((List.range c.levels.length).map ((AllocsAt σ') ∘ fun i ↦
        (osLevel c (0 + i) (c.levels.getD i default) (osStFrom c 0 c.levels (osHead c).2 i)).1)) =
        (List.range (c.yrLevel + 1)).map fun l ↦ if l = c.yrLevel then bufsAt c b 9 1 else [] := by
      rw [← hn, ← hyr']
      refine List.map_congr_left fun i hi ↦ ?_
      have := (hR i (by have := List.mem_range.mp hi; omega)).1.1
      simp only [Function.comp_apply, Nat.zero_add] at this ⊢
      exact this
    have htl : AllocsAt σ' (osTail c (osLvsEnd c)).1 = bufsAt c b 10 1 := by
      obtain ⟨-, -, -, -, -, e1, e2, -⟩ := hOT
      simp only [AllocsAt, hTl, List.map_cons, List.map_nil, Sum.elim_inr]
      rw [bufsAt_one, hs10', ← e2, e1, logG_gw (by norm_num)]
      rfl
    have hb0 : (List.range 9).map (fun i ↦ (osPtrA c b i, (osSizesL c).getD i 0)) = bufsAt c b 0 9 := by
      simp [bufsAt]
    have a1 := bufsAt_add c b 0 9 1
    have a2 := bufsAt_add c b 0 10 1
    have a3 := bufsAt_add c b 0 11 6
    simp only [Nat.zero_add] at a1 a2 a3
    rw [hlv', flatten_last, htl, hlen', hb0, a1, a2, show osIxPtA = 11 from rfl, a3]
  obtain ⟨hsz, hpt'⟩ := bufsAt_out c b
  refine ⟨hFR, ?_, ?_, fun l hl ↦ ?_, hRest, hOver⟩
  · rw [← hsz, ← hal]; simp [AllocsAt, List.map_map]
  · rw [← hpt', ← hal]; simp [AllocsAt, List.map_map]
  · obtain ⟨-, pa, pr, qa, qr⟩ := (hR l hl).1
    obtain ⟨dw, dl⟩ := hD l hl
    refine ⟨by rw [pa, dw], pr, ?_, ?_, fun hly ↦ hFC l hly⟩
    · rw [qa, ← hc]
      by_cases hy : l = c.yrLevel
      · simp only [hy, ↓reduceIte, osLvA]
      · simp only [hy, ↓reduceIte, dl hy, osLvA]
    · rw [qr, hrootA l hl, ← hc]
      by_cases hy : l = c.yrLevel
      · simp only [hy, ↓reduceIte, osLvA]
      · simp only [hy, ↓reduceIte, dl hy, osLvA]
  · have e0 : σ' (.n osRate) = Val.ofArgs args (.n osRate) := hag0 _ (by show 0 < 9; omega)
    have e12 : σ' (.n osGSq) = args.getD 8 0 := hag0 _ (by show 8 < 9; omega)
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hTcv⟩ := hOT
    have hL : cvOf (osLevels c 0 c.levels (osHead c).2).1 σ' =
        (List.range n).flatMap (fun i ↦ CVL i (Val.ofArgs args (.n osRate))) := by
      rw [osLevels_split c 0 c.levels (osHead c).2, cvOf_flatten, List.map_map]
      unfold List.flatMap
      congr 1
      refine List.map_congr_left fun i hi ↦ ?_
      have := (hR i (List.mem_range.mp hi)).2
      rw [← e0]
      simp only [Function.comp_apply, Nat.zero_add]
      exact this
    rw [← eB, cvOf_append, cvOf_append, cvOf_append, cvOf_of_calls (osHead_calls c), hL, hTcv, hCF]
    simp only [List.map_cons, List.map_nil, hRest, hOver, e12]
    rfl

end
end LeanVM.Guest.B1.Whir
