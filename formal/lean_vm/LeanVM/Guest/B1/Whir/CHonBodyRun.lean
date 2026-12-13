/-
  LeanVM.Guest.B1.Whir.CHonBodyRun

  open_stacked's body at the honest data, from the honest data's facts.
-/

module

public import LeanVM.Guest.B1.Whir.CHonLvCM
public import LeanVM.Guest.B1.Whir.CHonStep
import LeanVM.Guest.B1.Whir.CHonLvP
public import LeanVM.Guest.B1.Whir.Facts
import LeanVM.Guest.B1.Whir.CHonLvs
import LeanVM.Guest.B1.Whir.CHonComp
public import LeanVM.Guest.B1.Whir.CHonFin
import LeanVM.Guest.B1.Whir.CHonRes
import LeanVM.Guest.B1.Whir.CHonFields4
import LeanVM.Guest.B1.Whir.CHonMemFin
import LeanVM.Guest.B1.Whir.CHonMemLv
import Mathlib.Data.List.GetD

/-!
## The final level's FinC and the closing rounds' TailC at the honest data, from `OsHA`.
-/

/-!
# `FinC` and `TailC` from `OsHA`

`finC_of`: on every call relation and memory satisfying `OsHA` at the honest buffers and a
sponge's data `Sp` naming the run's state at the final level with its words and pointers, the final
level's calls and memory at the honest data (`LvAt.finWD` with the level's root's cells), from
its end (`LvAt.FinStep`) and the run facts named as hypotheses. `tailC_from`: the closing rounds'
calls and challenges (`TailC`) through the sponge's pointers, as `body_of` takes them;
`tail_zero`: `tail_challenges`' unused entries.
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- Two final levels' guest data with the same words. -/
def FinWD.SameWords (W' W : FinWD) : Prop := W'.pairs = W.pairs ∧ W'.poly = W.poly ∧ W'.nq = W.nq

/-- **The states of two final levels' data with the same words**, at any claims. -/
theorem FinWD.SameWords.st {W' W : FinWD} (h : W'.SameWords W) (lv : OsLv) (S : KeccakState) (cl cl' : E) :
    W'.S1 S cl = W.S1 S cl' ∧ W'.S2 S cl = W.S2 S cl' ∧ W'.S3 lv S cl = W.S3 lv S cl' := by
  obtain ⟨e1, e2, e3⟩ := h
  have h1 : W'.S1 S cl = W.S1 S cl' := by
    simp only [FinWD.S1, e1]; exact (tailRun_claim W.pairs S cl' cl).2
  have h2 : W'.S2 S cl = W.S2 S cl' := by simp only [FinWD.S2, h1, e2, e3]
  exact ⟨h1, h2, by simp only [FinWD.S3, h2]⟩

/-- **The runs the sponge's memory holds at the final level**, at a guest data `W` with `Sp`'s words
and pointers, from the state `S` and any claim. -/
theorem spFin {rd : Reader} {c : OsCfg} {Sp : OsSpD} {S : KeccakState}
    (hst : osLvStA c Sp c.yrLevel = S) {W : FinWD} (hW : W.SameWords Sp.fin) (hts : W.ts = Sp.fin.ts)
    (haR : W.aR = Sp.fin.aR) (ht : W.t = Sp.fin.t) (htq : W.tq = Sp.fin.tq) (cl : E) (hm : OsSpMemA rd c Sp) :
    (∀ j < W.pairs.length, RunHeld rd (W.ts.getD j 0) (osRndStA W.pairs S (j + 1))) ∧
      (0 < c.yrLevel → RunHeld rd W.aR S) ∧
      RunHeld rd W.t (W.S2 S cl) ∧ PtrAt rd W.tq (W.S3 (osLvA c c.yrLevel) S cl) := by
  obtain ⟨-, e2, e3⟩ := hW.st (osLvA c c.yrLevel) S cl 0
  obtain ⟨-, -, h0, h1, h2, h3, -⟩ := hm
  simp only [osMsgOutA, hst] at h0 h1 h2 h3
  refine ⟨fun j hj ↦ ?_, fun h ↦ by rw [haR]; exact h1 h, ?_, ?_⟩
  · rw [hts, hW.1]; exact h0 j (by rw [← hW.1]; exact hj)
  · rw [ht, e2]; exact h2
  · rw [htq, e3]; exact h3

/-- **The final level's calls and memory**, honestly. -/
theorem finC_of {h : OsHD} {Sp : OsSpD} {b : ℕ} {cur tabs : E} {xs : List E} {lane : ℕ}
    {w : WhirEnd} (hS : HonStatic h.c) (hNm : HonNames h.c) {σ : Val}
    (hp : ∀ i < 7, σ (.n (osB h.c + 12 + 2 * i)) = osPtrA h.c b i) (ht : σ (.n osTabs) = tabs)
    (hF : LvAt.FinStep h.logN lane h.c.yrLevel h.Lf w)
    (hdep : (h.c.levels.getD h.c.yrLevel default).depth = h.Lf.dp h.logN)
    (hq : h.Lf.level.queries = (h.c.levels.getD h.c.yrLevel default).queries)
    (hsq : (h.c.levels.getD h.c.yrLevel default).squeezes =
      sqCount (192 / (h.c.levels.getD h.c.yrLevel default).depth) (h.c.levels.getD h.c.yrLevel default).queries)
    (hsuf : h.Lf.xs <:+ xs) (hpoly : h.Lf.fw.poly.length = h.c.yrLen)
    (hG : ∀ j < h.Lf.pairs.length, h.G.getD ((h.c.levels.getD h.c.yrLevel default).foldsOff + j) 0 =
      h.Lf.alphas.getD j 0)
    (hpl : h.Lf.pairs.length = (h.c.levels.getD h.c.yrLevel default).folds)
    (hf1 : 1 ≤ (h.c.levels.getD h.c.yrLevel default).folds) (hy0 : h.c.yrLevel ≠ 0)
    (hst : osLvStA h.c Sp h.c.yrLevel = h.SAt h.c.yrLevel)
    (hw : Sp.fin.SameWords (h.Lf.finWD (digestHalves (h.root h.c.yrLevel)).1 (digestHalves (h.root h.c.yrLevel)).2
      (osPtrA h.c b osIxLaneA) Sp.fin))
    (haF : Sp.fin.aF = (Sp.fin.aR :: Sp.fin.ts).getD Sp.fin.pairs.length 0) :
    ∀ C rd, OsHA C rd h.c b h.own cur tabs xs Sp →
      FinC C rd σ h.c h.c.yrLevel (h.c.levels.getD h.c.yrLevel default) (h.SAt h.c.yrLevel)
        (h.claimAt h.c.yrLevel) (cur * gen ^ (xs.length - (h.xsAt h.c.yrLevel).length))
        (h.Lf.finWD (digestHalves (h.root h.c.yrLevel)).1 (digestHalves (h.root h.c.yrLevel)).2
          (osPtrA h.c b osIxLaneA) Sp.fin) := by
  intro C rd hH
  set W := h.Lf.finWD (digestHalves (h.root h.c.yrLevel)).1 (digestHalves (h.root h.c.yrLevel)).2
    (osPtrA h.c b osIxLaneA) Sp.fin with hWd
  have hWw : W.SameWords Sp.fin := let ⟨a, b, c⟩ := hw; ⟨a.symm, b.symm, c.symm⟩
  have hsp := fun rd' (hm' : OsMemQ h.c b h.own cur tabs xs Sp rd') ↦
    spFin hst hWw rfl rfl rfl rfl (h.claimAt h.c.yrLevel) hm'.2.2.2
  have hyr := hS.yr
  have hln : h.c.yrLevel < h.c.levels.length := by omega
  have hrdx : ReadsAt rd cur xs := hH.1.1
  have hwt : WinTabs rd tabs := hH.1.2.1
  have hm : OsMemA rd h.c b h.own := hH.1.2.2.1
  obtain ⟨pairs, W', hd, -, hxsL, -, hok, -⟩ := id hF
  have hLp : h.Lf.pairs = pairs := by unfold LvAt.pairs; rw [hd]
  have hLfw : h.Lf.fw = W' := by unfold LvAt.fw; rw [hd]
  have hWp : W.pairs = pairs := hLp
  have hpl' : pairs.length = (h.c.levels.getD h.c.yrLevel default).folds := hLp ▸ hpl
  have hxa : h.xsAt h.c.yrLevel = h.Lf.xs := by simp only [OsHD.xsAt, le_refl, ↓reduceIte]
  have hca : h.SAt h.c.yrLevel = h.Lf.S := by simp only [OsHD.SAt, le_refl, ↓reduceIte]
  rw [hxa, hca]
  have hsp' : ∀ rd', OsMemQ h.c b h.own cur tabs xs Sp rd' →
      (∀ j < W.pairs.length, RunHeld rd' (W.ts.getD j 0) (osRndStA W.pairs h.Lf.S (j + 1))) ∧
        RunHeld rd' W.aR h.Lf.S ∧ RunHeld rd' W.t (W.S2 h.Lf.S (h.claimAt h.c.yrLevel)) ∧
        PtrAt rd' W.tq (W.S3 (osLvA h.c h.c.yrLevel) h.Lf.S (h.claimAt h.c.yrLevel)) := fun rd' hm' ↦ by
    obtain ⟨a, b, c, d⟩ := hsp rd' hm'
    rw [hca] at a b c d
    exact ⟨a, b (by omega), c, d⟩
  obtain ⟨hts, -, h1, -⟩ := hsp' rd hH.1
  have hE := finEqs hF hdep hq hsq (digestHalves (h.root h.c.yrLevel)).1 (digestHalves (h.root h.c.yrLevel)).2
    (osPtrA h.c b osIxLaneA) (h.claimAt h.c.yrLevel) Sp.fin
  have p2 : σ (.n (osFmsg h.c)) = osPtrA h.c b 0 := hp 0 (by norm_num)
  have p3 : σ (.n (osRoots h.c)) = osPtrA h.c b 1 := hp 1 (by norm_num)
  have p4 : σ (.n (osFch h.c)) = osPtrA h.c b 2 := hp 2 (by norm_num)
  -- the level's words at the cursor
  have hxs' : h.Lf.xs = tailWords pairs ++ (W'.poly ++ ([W'.nq] ++ tailWords W'.pairs)) := by
    rw [hxsL]; simp [FinW.words]
  have hfl : W'.poly.length = h.c.yrLen := by rw [← hLfw]; exact hpoly
  have htw := tailWords_length pairs
  have hlen : h.Lf.xs.length = 2 * pairs.length + h.c.yrLen + 1 + (tailWords W'.pairs).length := by
    rw [hxs']; simp [htw, hfl]; omega
  set cu := cur * gen ^ (xs.length - h.Lf.xs.length) with hcu
  have rdj : ∀ j < pairs.length, ReadsAt rd (cu * gen ^ (2 * j))
      [(pairs.getD j (0, 0)).1, (pairs.getD j (0, 0)).2] := fun j hj ↦ by
    have := segR hrdx hsuf (k := 2 * j) (m := 2) (by omega)
    have e : (((h.Lf.xs).drop (2 * j)).take 2) = [(pairs.getD j (0, 0)).1, (pairs.getD j (0, 0)).2] := by
      rw [hxs', List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
      exact tailWords_seg pairs j hj
    rw [e, ← mul_gen_pow_add] at this
    exact this
  have r12 : ReadsAt rd (cu * gen ^ (2 * pairs.length)) (W'.poly ++ [W'.nq]) := by
    have := segR hrdx hsuf (k := 2 * pairs.length) (m := h.c.yrLen + 1) (by omega)
    have e : (h.Lf.xs.drop (2 * pairs.length)).take (h.c.yrLen + 1) = W'.poly ++ [W'.nq] := by
      rw [hxs', ← htw, List.drop_left, ← List.append_assoc, List.take_left' (by simp [hfl])]
    rw [e, ← mul_gen_pow_add] at this
    exact this
  have r1 : ReadsAt rd (cu * gen ^ (2 * pairs.length)) W'.poly := fun k hk ↦ by
    have := r12 k (by simp; omega)
    rwa [List.getElem_append_left hk] at this
  have r2 : LoadHolds rd (cu * gen ^ (2 * pairs.length)) h.c.yrLen W'.nq := by
    have := r12 h.c.yrLen (by simp [hfl])
    simpa [← hfl] using this
  have hcur1 : MidW.cur1 (h.c.levels.getD h.c.yrLevel default) cu = cu * gen ^ (2 * pairs.length) := by
    rw [MidW.cur1, ← hpl']
  have hfe := h.folds_le hS hln
  have hp0 : 0 < pairs.length := by omega
  have haF' : W.aF = W.ts.getD (pairs.length - 1) 0 := by
    show Sp.fin.aF = Sp.fin.ts.getD (pairs.length - 1) 0
    rw [haF, hw.1, hWp, show pairs.length = pairs.length - 1 + 1 by omega, List.getD_cons_succ,
      Nat.add_sub_cancel]
  have hS1 : ∀ rd', OsMemQ h.c b h.own cur tabs xs Sp rd' →
      RunHeld rd' W.aF (W.S1 h.Lf.S (h.claimAt h.c.yrLevel)) := fun rd' hm' ↦ by
    have := (hsp' rd' hm').1 (pairs.length - 1) (by rw [hWp]; omega)
    rw [hWp, Nat.sub_add_cancel hp0, osRndStA, List.take_length,
      ← tailRun_st pairs _ (h.claimAt h.c.yrLevel)] at this
    rw [haF']
    simpa only [FinWD.S1, hWp] using this
  have h2 : (osSizesL h.c).getD 0 0 = h.c.yrLen := by rw [hS.head (j := 0) (by omega)]; rfl
  refine ⟨?f_rounds, ?f_sp1, ?f_om, by rw [ht]; exact hwt, ?f_g17, ?f_lp, ?f_hs, ?f_q, ?f_roots⟩
  case f_rounds =>
    rw [p4, hWp]
    refine tailC_of pairs _ _ _ _ _ _ (roundC_of hH hNm.1 ?_ ?_ rdj ?_) (fun j hj ↦ ?_)
    · intro rd' hm'
      exact (hsp' rd' hm').2.1.ptrAt
    · intro rd' hm' j hj
      have := (hsp' rd' hm').1 j (by rw [hWp]; exact hj)
      rwa [hWp] at this
    · intro j hj
      rw [mul_gen_pow_add]
      exact (segF hsuf (by omega)).toS
    · have := h.fch_load hS hm (i := (h.c.levels.getD h.c.yrLevel default).foldsOff + j) (by omega)
      rw [hG j (by rw [hLp]; exact hj)] at this
      rw [(tailRun_claim pairs h.Lf.S h.Lf.s.claim (h.claimAt h.c.yrLevel)).1]
      rwa [LvAt.alphas, hLp] at this
  case f_sp1 =>
    intro _
    rw [hWp]
    rw [← haF']
    exact (hS1 rd hH.1).ptrAt
  case f_om =>
    have hk := hNm.2.2.1
    rw [p2]
    have hpre : (OsKind.msg h.c.yrLen 1).Pre rd [W.aF, MidW.cur1 (h.c.levels.getD h.c.yrLevel default) cu,
        osPtrA h.c b 0]
        (omRets (W.S1 h.Lf.S (h.claimAt h.c.yrLevel)) W.poly (some W.nq)
          (MidW.cur1 (h.c.levels.getD h.c.yrLevel default) cu) (h.c.yrLen + 1) W.t) := by
      refine omN_pre (hS1 rd hH.1).ptrAt hpoly ?_ ?_ ?_ h1.stateAt
      · show ReadsAt rd _ h.Lf.fw.poly
        rw [hcur1, hLfw]; exact r1
      · show LoadHolds rd _ _ h.Lf.fw.nq
        rw [hcur1, hLfw]; exact r2
      · show ReadsAt rd _ h.Lf.fw.poly
        intro k hk
        have := (h.fin_hs hS hm (j := k) (by rw [← hpoly]; exact hk)).1
        rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at this
    refine osH_named hH hk hpre (fun q hq ↦ ?_) fun i hi ↦ by simp [OsKind.capArgs] at hi
    simp only [OsKind.spec, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact fixedAtS_run hS1
    · simp only [List.getD_cons_succ, List.getD_cons_zero, hcur1]
      rw [mul_gen_pow_add]
      exact (segF hsuf (by omega)).toS
    · simp only [List.getD_cons_succ, List.getD_cons_zero]
      exact (h.fixedAt_own0 (hS.headLt (j := 0) (by omega)) (by unfold osIxQposA; omega) (by rw [h2])).toS
  case f_g17 =>
    rw [hE.S2]
    have hqS : h.Lf.qS h.logN = W'.qS h.Lf.F := by unfold LvAt.qS; rw [hd]
    rw [hqS]
    have := hok.ok1
    simp only [LvAt.F, hLp] at this ⊢
    exact grind_lane this
  case f_lp => exact osH_special hH (hNm.2.2.2.2.1 h.c.yrLevel hln).1 _ _
  case f_hs =>
    intro j hj
    rw [p2]
    exact h.fin_hs hS hm hj
  case f_q => exact osH_special hH (hNm.2.2.2.2.1 h.c.yrLevel hln).2 _ _
  case f_roots =>
    rw [p3]
    exact h.mid_roots hS hm hln

/-! ## The closing rounds -/

/-- **The closing rounds' calls and challenges**, through the sponge's pointers, as `body_of` takes
them. -/
theorem tailC_from {h : OsHD} {Sp : OsSpD} {b : ℕ} {cur tabs : E} {xs : List E} (hS : HonStatic h.c)
    (hNm : HonNames h.c) (hsuf : tailWords h.Lf.fw.pairs <:+ xs) (hpl : h.Lf.fw.pairs.length = h.c.yrLog)
    (htw : Sp.tw = h.Lf.fw.pairs)
    (hS3 : Sp.fin.S3 (osLvA h.c h.c.yrLevel) (osLvStA h.c Sp h.c.yrLevel) 0 = h.SAt h.c.levels.length) :
    ∀ C rd, OsHA C rd h.c b h.own cur tabs xs Sp →
      TailC C rd (osPtrA h.c b osIxTchA) 0 h.Lf.fw.pairs
        (h.SAt h.c.levels.length) Sp.fin.tq (h.claimAt h.c.levels.length)
        (cur * gen ^ (xs.length - (h.xsAt h.c.levels.length).length)) Sp.ts := by
  intro C rd hH
  have hyr := hS.yr
  have hn : ¬ h.c.levels.length ≤ h.c.yrLevel := by omega
  have hxa : h.xsAt h.c.levels.length = tailWords h.Lf.fw.pairs := by simp only [OsHD.xsAt, hn, ↓reduceIte]
  have hTl : h.T.length = h.c.yrLog := by rw [OsHD.T, OsHD.tr, tailRun_length, hpl]
  have hrT := h.tail_reads hS hH.1.2.2.1 (by rw [hTl]; exact hS.ylog)
  have hst : ∀ j, osRndStA h.Lf.fw.pairs (h.SAt h.c.levels.length) j = osTailStA h.c Sp j := fun j ↦ by
    rw [osRndStA, osTailStA, htw, hS3]; rfl
  rw [hxa]
  have hTr : h.T = (tailRun h.Lf.fw.pairs (h.SAt h.c.levels.length) (h.claimAt h.c.levels.length)).1 := by
    have hca : h.SAt h.c.levels.length = (h.Lf.F3 h.logN).state := by simp only [OsHD.SAt, hn, ↓reduceIte]
    have hcl : h.claimAt h.c.levels.length = h.cl1F := by simp only [OsHD.claimAt, hn, ↓reduceIte]
    rw [hca, hcl]; rfl
  refine tailC_of _ 0 _ _ _ _ _ (roundC_of hH hNm.1 (fun rd' hm' ↦ ?_) (fun rd' hm' j hj ↦ ?_)
    (fun j hj ↦ ?_) (fun j hj ↦ ?_)) (fun j hj ↦ ?_)
  · obtain ⟨-, -, -, -, -, htq, -⟩ := hm'.2.2.2
    rwa [hS3] at htq
  · obtain ⟨-, -, -, -, -, -, hts⟩ := hm'.2.2.2
    rw [hst]
    exact hts j (by omega)
  · have := segR hH.1.1 hsuf (k := 2 * j) (m := 2) (by rw [tailWords_length]; omega)
    rw [tailWords_seg _ _ hj] at this
    rw [mul_gen_pow_add]
    exact this
  · rw [mul_gen_pow_add]
    exact (segF hsuf (by rw [tailWords_length]; omega)).toS
  · have := hrT j (by rw [hTl, ← hpl]; exact hj)
    rw [Nat.zero_add, ← hTr]
    rw [← List.getD_eq_getElem _ 0] at this
    exact this

/-- **`tail_challenges`' unused entries are zero.** -/
theorem tail_zero {h : OsHD} {b : ℕ} {rd : Reader} (hS : HonStatic h.c) (hm : OsMemA rd h.c b h.own)
    (hpl : h.Lf.fw.pairs.length = h.c.yrLog) :
    ∀ i < yrLogCap - h.c.yrLog, LoadHolds rd (osPtrA h.c b osIxTchA) (h.c.yrLog + i) 0 := by
  intro i hi
  have hTl : h.T.length = h.c.yrLog := by rw [OsHD.T, OsHD.tr, tailRun_length, hpl]
  have hsz := hS.fin (k := 0) (by omega)
  have a := h.load hm (hS.finLt (k := 0) (by omega)) (by unfold osIxQposA; omega) (e := h.c.yrLog + i)
    (by rw [hsz]; simp; omega)
  rw [h.ownW_fin (by omega)] at a
  simpa [List.getD_eq_getElem?_getD, hTl] using a

end
end LeanVM.Guest.B1.Whir

/-!
## The final level's step of open_stacked's body at an accepting run's honest data.
-/

/-!
# The final level's step on a run

`lvFin_gen`: the final level's step from its calls and memory (`FinC`) at the honest data, every
other hypothesis of `lvFin_step` discharged from the final level's run facts (`FinStep`, `FinOkF`,
the challenges before it).
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {M : Reader → Prop} {H : CallRel → Reader → Prop}

/-- **The final level's step**, from the run's facts at the level, at its guest data with the
sponge's pointers of `P`. -/
theorem lvFin_gen {h : OsHD} {Sp : OsSpD} {P : FinWD} {xs : List E} {b : ℕ} {tabs cur : E} {lane : ℕ}
    {w : WhirEnd} (hS : BodyStatic h.c)
    (hF : LvAt.FinStep h.logN lane h.c.yrLevel h.Lf w)
    (hfo : FinOkF h.c h.logN h.c.yrLevel (h.c.levels.getD h.c.yrLevel default) h.Lf.level)
    (hg : h.Lf.s.alphas.length = (h.c.levels.getD h.c.yrLevel default).foldsOff)
    (hsuf : ∃ p, xs = p ++ h.Lf.xs)
    (hy0 : h.c.yrLevel ≠ 0) {st : OsSt} {σ : Val} (hq : QAt h Sp b tabs cur xs h.c.yrLevel st σ) (rd0 : Reader)
    (hl0 : LowDef 11 rd0) (hM : ∀ C rd, HM M H C rd → OsSpMemA rd h.c Sp)
    (haR : ∀ C rd, HM M H C rd → RunHeld rd P.aR (h.SAt h.c.yrLevel))
    (haF : P.aF = P.ts.getD (h.Lf.pairs.length - 1) 0)
    (htq : ∀ rd, OsSpMemA rd h.c Sp → PtrAt rd P.tq (h.SAt (h.c.yrLevel + 1))) (hWtq : P.tq = Sp.fin.tq)
    (hFC : ∀ C rd, HM M H C rd → FinC C rd σ h.c h.c.yrLevel (h.c.levels.getD h.c.yrLevel default)
      (h.SAt h.c.yrLevel) (h.claimAt h.c.yrLevel) (cur * gen ^ (xs.length - (h.xsAt h.c.yrLevel).length))
      (h.Lf.finWD (digestHalves (h.root h.c.yrLevel)).1 (digestHalves (h.root h.c.yrLevel)).2
        (osPtrA h.c b osIxLaneA) P))
    (hag0 : ∀ C rd, H C rd → LowAgree rd rd0) :
    BlkA M H σ st.k (osLevel h.c h.c.yrLevel (h.c.levels.getD h.c.yrLevel default) st).2.k
      (osLevel h.c h.c.yrLevel (h.c.levels.getD h.c.yrLevel default) st).1 (fun σ' ↦
      st.k ≤ (osLevel h.c h.c.yrLevel (h.c.levels.getD h.c.yrLevel default) st).2.k ∧
      QAt h Sp b tabs cur xs (h.c.yrLevel + 1)
        (osLevel h.c h.c.yrLevel (h.c.levels.getD h.c.yrLevel default) st).2 σ' ∧
      RAt h b tabs h.c.yrLevel P.t P.tq σ' ∧
      cvOf (osLevel h.c h.c.yrLevel (h.c.levels.getD h.c.yrLevel default) st).1 σ' =
        cvFin h.c (h.c.levels.getD h.c.yrLevel default) (h.SAt h.c.yrLevel) (h.claimAt h.c.yrLevel)
          (cur * gen ^ (xs.length - (h.xsAt h.c.yrLevel).length))
          (h.Lf.finWD (digestHalves (h.root h.c.yrLevel)).1 (digestHalves (h.root h.c.yrLevel)).2
            (osPtrA h.c b osIxLaneA) P) (σ' (.n osRate))
          (osPtrA h.c b 0) (osPtrA h.c b 2) (osPtrA h.c b osIxQposA) tabs (gen ^ h.z)) := by
  obtain ⟨-, hfold, hlog, hylen, hdepth, hqueries, -, hqu, -, hsq, -, hpo, -, -, hS5, hr3, -, -, -, -, -, -, -, -,
    -, -, -, -, -, hf1, -⟩ := hfo
  obtain ⟨pairs, W', hd, hpl', hxs, -, hok, -⟩ := id hF
  have hpl : h.Lf.pairs.length = (h.c.levels.getD h.c.yrLevel default).folds := by
    unfold LvAt.pairs; rw [hd, hpl', hfold]
  have hmu : h.Lf.mu h.logN = h.c.yrLog := by
    show h.logN - h.Lf.s1.alphas.length = _
    rw [LvAt.s1, rsSt_alphas_length, hg, hpl]; exact hlog
  have hdep : (h.c.levels.getD h.c.yrLevel default).depth = h.Lf.dp h.logN := by
    rw [hdepth]; show _ = h.Lf.mu h.logN + _; rw [hmu]
  have E := finEqs hF hdep hqueries hsq (digestHalves (h.root h.c.yrLevel)).1
    (digestHalves (h.root h.c.yrLevel)).2 (osPtrA h.c b osIxLaneA) (h.claimAt h.c.yrLevel) P
  have i0 : h.c.yrLevel ≤ h.c.yrLevel := le_rfl
  have i1 : ¬ h.c.yrLevel + 1 ≤ h.c.yrLevel := by omega
  have hcap0 : h.SAt h.c.yrLevel = h.Lf.S := by unfold OsHD.SAt; simp only [i0, ↓reduceIte]
  have hcl1 : h.claimAt (h.c.yrLevel + 1) = h.cl1F := by unfold OsHD.claimAt; simp only [i1, ↓reduceIte]
  have hcl0 : h.claimAt h.c.yrLevel = h.gclAt h.c.yrLevel := by
    unfold OsHD.claimAt; simp only [i0, ↓reduceIte]
  have hx0 : h.xsAt h.c.yrLevel = h.Lf.xs := by unfold OsHD.xsAt; simp only [i0, ↓reduceIte]
  have hx1 : h.xsAt (h.c.yrLevel + 1) = tailWords h.Lf.fw.pairs := by
    unfold OsHD.xsAt; simp only [i1, ↓reduceIte]
  have hne : (h.Lf.finWD (digestHalves (h.root h.c.yrLevel)).1 (digestHalves (h.root h.c.yrLevel)).2
      (osPtrA h.c b osIxLaneA) P).pairs ≠ [] := by
    show h.Lf.pairs ≠ []
    intro h0
    have := congrArg List.length h0
    simp only [List.length_nil] at this
    omega
  refine lvFin_step (M := M) (H := H) (h := h) hS hq _ rd0 hl0 hpl rfl hpo (by omega) hqu (by omega) hM
    (fun C rd hH ↦ by simp only [hq.run hy0 le_rfl, ↓reduceIte]; exact haR C rd hH)
    (fun _ _ _ ↦ by simp only [hne, ↓reduceIte]; exact haF) hFC hag0 ?_ ?_ ?_ htq hWtq rfl rfl
  · rw [hcl1, hcap0, hcl0]
    rfl
  · rw [hx0, hx1]
    obtain ⟨p, hp⟩ := hsuf
    have hfl : W'.poly.length = h.c.yrLen := by
      rw [hok.flen, rsSt_alphas_length, hg, hpl', hfold, hlog, hylen]
    have e1 := congrArg List.length hxs
    have e2 := congrArg List.length hp
    simp only [List.length_append, FinW.words, List.length_singleton, tailWords_length] at e1 e2
    have hLfw : h.Lf.fw = W' := by unfold LvAt.fw; rw [hd]
    rw [hLfw, tailWords_length]
    omega
  · rw [hcap0, E.S2]
    exact ((lvAt_words _ h.logN hdep hqueries hsq).1).symm

end
end LeanVM.Guest.B1.Whir

/-!
## open_stacked's levels in sequence at an accepting run's honest data.
-/

/-!
# The levels, honestly

`LvFacts h xs lane w`: what the levels' completeness takes of the honest data: the
configuration's facts (`BodyStatic`, `HonStatic`, `HonNames`), each level's step of the run and
checked facts, the challenges and words before it, the carried capacities' lengths, the next
roots, the rounds' counts and the out-of-domain points' lengths.

`LvFacts.lv`: a level's step from `QAt l` to `QAt (l + 1)` and `RAt l` under `OsHA` (`lvMid_gen`
with `midC_of`, `lvFin_gen` with `finC_of`). `LvFacts.levels`: the levels in sequence
(`osLevels_complete`), every level's `RAt` and calls' values at the honest data (`RCvAt`,
`OsHD.cvLv`). `LvFacts.dA`: the helpers' data at the run's.
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Guest.Value LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier

@[expose] public section

/-- **What the levels' completeness takes of the honest data.** -/
structure LvFacts (h : OsHD) (xs : List E) (lane : ℕ) (w : WhirEnd) : Prop where
  bs : BodyStatic h.c
  hs : HonStatic h.c
  nm : HonNames h.c
  len : h.Ls.length = h.c.levels.length
  step : ∀ l < h.c.yrLevel, LvAt.NextStep h.logN l (h.L l) (h.L (l + 1))
  ix : ∀ l < h.c.yrLevel, (h.L l).ix = l
  mid : ∀ l < h.c.yrLevel, MidOk h.c h.logN l (h.c.levels.getD l default) (h.L l).level (h.L (l + 1)).level
    (h.c.levels.getD (l + 1) default)
  last : LvAt.FinStep h.logN lane h.c.yrLevel h.Lf w
  fin : FinOkF h.c h.logN h.c.yrLevel (h.c.levels.getD h.c.yrLevel default) h.Lf.level
  gam : ∀ l < h.c.levels.length, (h.L l).s.alphas.length = (h.c.levels.getD l default).foldsOff
  recF : ∀ l < h.c.levels.length, ∀ q ∈ lvsRecs h.logN h.Ls l, q.F ≤ (h.L l).s.alphas.length
  suf : ∀ l < h.c.levels.length, ∃ p, xs = p ++ (h.L l).xs
  rootN : ∀ l < h.c.yrLevel, digestHalves (h.root (l + 1)) = ((h.L l).nw.x0, (h.L l).nw.x1)
  G : ∀ l < h.c.levels.length, ∀ j < (h.c.levels.getD l default).folds,
    h.G.getD ((h.c.levels.getD l default).foldsOff + j) 0 = (h.L l).alphas.getD j 0
  rl : ∀ i < h.c.levels.length, (h.L i).pairs.length = (h.c.levels.getD i default).folds
  z0 : ∀ l < h.c.yrLevel, ((h.L l).osRec h.logN).z0.length = (h.c.levels.getD l default).logCols
  poly : h.Lf.fw.poly.length = h.c.yrLen
  y0 : h.c.yrLevel ≠ 0

/-- **The sponge's data on the run**: the state entering each level the run's, each level's words
the run's, level `0`'s first round at the parameter pointer, the final level's message after its
last round, the closing rounds' start and words. -/
structure SpFacts (h : OsHD) (Sp : OsSpD) : Prop where
  st : ∀ l ≤ h.c.yrLevel, osLvStA h.c Sp l = h.SAt l
  mid : ∀ l < h.c.yrLevel,
    (Sp.mid l).SameWords ((h.L l).midW (digestHalves (h.root l)).1 (digestHalves (h.root l)).2 (Sp.mid l))
  fin : Sp.fin.SameWords
    (h.Lf.finWD (digestHalves (h.root h.c.yrLevel)).1 (digestHalves (h.root h.c.yrLevel)).2 0 Sp.fin)
  aR0 : (Sp.mid 0).aR = Sp.fs0
  aF : Sp.fin.aF = (Sp.fin.aR :: Sp.fin.ts).getD Sp.fin.pairs.length 0
  S3 : Sp.fin.S3 (osLvA h.c h.c.yrLevel) (osLvStA h.c Sp h.c.yrLevel) 0 = h.SAt h.c.levels.length
  tw : Sp.tw = h.Lf.fw.pairs

/-- **Level `l`'s calls' values** at the honest data and the sponge's pointers, the rate's selector
`x` (`cvMid`, `cvFin`). -/
noncomputable def OsHD.cvLv (h : OsHD) (Sp : OsSpD) (b : ℕ) (tabs cur : E) (xs : List E) (l : ℕ) (x : E) :
    List (List E) :=
  if l = h.c.yrLevel then
    cvFin h.c (h.c.levels.getD l default) (h.SAt l) (h.claimAt l) (cur * gen ^ (xs.length - (h.xsAt l).length))
      ((h.Ls.getD l default).finWD (digestHalves (h.root l)).1 (digestHalves (h.root l)).2
        (osPtrA h.c b osIxLaneA) Sp.fin) x (osPtrA h.c b 0) (osPtrA h.c b 2) (osPtrA h.c b osIxQposA)
      tabs (gen ^ h.z)
  else
    cvMid l (h.c.levels.getD l default) (h.SAt l) (h.claimAt l) (cur * gen ^ (xs.length - (h.xsAt l).length))
      ((h.Ls.getD l default).midW (digestHalves (h.root l)).1 (digestHalves (h.root l)).2 (Sp.mid l)) x
      (osPtrA h.c b 5) (osPtrA h.c b 2) (osPtrA h.c b osIxQposA) tabs (gen ^ h.z)

/-- Level `l`'s allocation, dispatches and calls' values. -/
def RCvAt (h : OsHD) (Sp : OsSpD) (b : ℕ) (tabs cur : E) (xs : List E) (l : ℕ) (σ' : Val) : Prop :=
  RAt h b tabs l (osLvDA h.c Sp l).ptr (osLvDA h.c Sp l).ret σ' ∧
    cvOf (osLevel h.c l (h.c.levels.getD l default) (osStAt h.c l)).1 σ' =
      h.cvLv Sp b tabs cur xs l (σ' (.n osRate))

namespace SpFacts

variable {h : OsHD} {Sp : OsSpD} (G : SpFacts h Sp)
include G

/-- The final level's words at any normalized polynomial's pointer. -/
theorem finW (pH : E) : (h.Lf.finWD (digestHalves (h.root h.c.yrLevel)).1 (digestHalves (h.root h.c.yrLevel)).2
    pH Sp.fin).SameWords Sp.fin :=
  let ⟨a, b, c⟩ := G.fin; ⟨a.symm, b.symm, c.symm⟩

end SpFacts

namespace LvFacts

variable {h : OsHD} {xs : List E} {lane : ℕ} {w : WhirEnd} (F : LvFacts h xs lane w)
include F

theorem yrE : h.c.yrLevel + 1 = h.c.levels.length := F.hs.yr

/-- **A level's step**, from its calls and memory by `midC_of` and `finC_of`. -/
theorem lv {Sp : OsSpD} (G : SpFacts h Sp) {b : ℕ} {cur tabs : E} (rd0 : Reader) (hl0 : LowDef 11 rd0) :
    ∀ l < h.c.levels.length, ∀ st σ, QAt h Sp b tabs cur xs l st σ →
      BlkA (OsM h.c b h.own cur tabs xs Sp) (fun C rd ↦ OsHA C rd h.c b h.own cur tabs xs Sp ∧ LowAgree rd rd0) σ
        st.k
        (osLevel h.c l (h.c.levels.getD l default) st).2.k (osLevel h.c l (h.c.levels.getD l default) st).1
        (fun σ' ↦ st.k ≤ (osLevel h.c l (h.c.levels.getD l default) st).2.k ∧
          QAt h Sp b tabs cur xs (l + 1) (osLevel h.c l (h.c.levels.getD l default) st).2 σ' ∧
          RCvAt h Sp b tabs cur xs l σ') := by
  intro l hl st σ hq
  have hst := hq.eq
  have hy := F.yrE
  have hsfx : (h.L l).xs <:+ xs := by obtain ⟨p, hp⟩ := F.suf l hl; exact ⟨p, hp.symm⟩
  have hHA : ∀ C rd, HM (OsM h.c b h.own cur tabs xs Sp)
      (fun C rd ↦ OsHA C rd h.c b h.own cur tabs xs Sp ∧ LowAgree rd rd0) C rd →
      OsHA C rd h.c b h.own cur tabs xs Sp := fun C rd hH ↦ osHA_of_hm (fun _ _ h ↦ h.1) hH
  by_cases hfin : l = h.c.yrLevel
  · subst hfin
    obtain ⟨-, hfold, hlog, -, hdepth, hqueries, -, -, -, hsq, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, -, hf1, -⟩ := F.fin
    have hpl : h.Lf.pairs.length = (h.c.levels.getD h.c.yrLevel default).folds := F.rl _ hl
    have hy0 := F.y0
    have hdep : (h.c.levels.getD h.c.yrLevel default).depth = h.Lf.dp h.logN := by
      rw [hdepth]
      show _ = h.logN - h.Lf.s1.alphas.length + _
      rw [LvAt.s1, rsSt_alphas_length, F.gam _ hl, hpl, hlog]
    have hp1 : h.Lf.pairs.length - 1 + 1 = h.Lf.pairs.length := by omega
    have haF : Sp.fin.aF = Sp.fin.ts.getD (h.Lf.pairs.length - 1) 0 := by
      rw [G.aF, G.fin.1]
      show (Sp.fin.aR :: Sp.fin.ts).getD h.Lf.pairs.length 0 = _
      rw [← hp1, List.getD_cons_succ, Nat.add_sub_cancel]
    refine (lvFin_gen (P := Sp.fin) F.bs F.last F.fin (F.gam _ hl) (F.suf _ hl) F.y0 hq rd0 hl0
      (fun C rd hH ↦ (hHA C rd hH).1.2.2.2)
      (fun C rd hH ↦ by
        have := (hHA C rd hH).1.2.2.2.2.2.2.1 (by omega)
        rwa [G.st _ le_rfl] at this)
      haF (fun rd hm ↦ by
        have := hm.2.2.2.2.2.1
        rwa [G.S3, ← hy] at this) rfl
      (fun C rd hH ↦ finC_of F.hs F.nm hq.ptr hq.tabs F.last hdep hqueries hsq hsfx F.poly
        (fun j hj ↦ F.G _ hl j (by rw [← hpl]; exact hj)) hpl hf1 F.y0 (G.st _ le_rfl) G.fin G.aF C rd
        (hHA C rd hH)) fun _ _ h ↦ h.2).mono
      fun σ' ⟨a1, a2, a3, a4⟩ ↦ ⟨a1, a2, ?_, ?_⟩
    · unfold osLvDA; simp only [↓reduceIte]; exact a3
    · rw [← hst, a4, OsHD.cvLv]; simp only [↓reduceIte]
  · have hl' : l < h.c.yrLevel := by omega
    obtain ⟨-, -, hcols, hcols1, hdepth, hqueries, -, -, -, hsq, -⟩ := F.mid l hl'
    have hmu : (h.L l).mu h.logN = (h.c.levels.getD l default).logCols := by
      show h.logN - (h.L l).s1.alphas.length = _
      rw [LvAt.s1, rsSt_alphas_length, F.gam l hl, F.rl l hl]; exact hcols
    have hdep : (h.c.levels.getD l default).depth = (h.L l).dp h.logN := by
      rw [hdepth]; show _ = (h.L l).mu h.logN + _; rw [hmu]
    have haR : ∀ C rd, HM (OsM h.c b h.own cur tabs xs Sp)
        (fun C rd ↦ OsHA C rd h.c b h.own cur tabs xs Sp ∧ LowAgree rd rd0) C rd →
        if st.run then RunHeld rd (Sp.mid l).aR (h.SAt l) else (Sp.mid l).aR = σ (.n st.sp) := fun C rd hH ↦ by
      rcases Nat.eq_zero_or_pos l with h0 | h0
      · subst h0
        obtain ⟨e1, e2⟩ := hq.first rfl
        simp only [e1, Bool.false_eq_true, ↓reduceIte]
        rw [e2, G.aR0]
      · simp only [hq.run (by omega) (by omega), ↓reduceIte]
        have := ((hHA C rd hH).1.2.2.2.2.1 l hl').2.2.2.2.2 h0
        rwa [G.st l (by omega)] at this
    refine (lvMid_gen (P := Sp.mid l) F.bs hl' hy (by rw [F.len]; omega) (F.step l hl') (F.ix l hl') (F.mid l hl') (F.gam l hl)
      (F.recF l hl) (F.suf l hl) hq (osHA_izHM fun _ _ h ↦ h.1) (fun C rd hH ↦ (hHA C rd hH).1.2.2.2) haR rd0 hl0
      (fun C rd hH ↦ midC_of F.hs F.nm hl' hq.ptr hq.tabs (F.step l hl') hmu (by omega) hdep hqueries hsq
        hsfx (F.rootN l hl') (fun j hj ↦ F.G l hl j (by rw [← F.rl l hl]; exact hj)) (F.rl l hl) (F.z0 l hl')
        (G.st l (by omega)) (G.mid l hl') (fun h0 ↦ by subst h0; exact ⟨G.aR0, rfl⟩) C rd (hHA C rd hH))
      fun _ _ h ↦ h.2).mono
      fun σ' ⟨a1, a2, a3, a4⟩ ↦ ⟨a1, a2, ?_, ?_⟩
    · unfold osLvDA; simp only [hfin, ↓reduceIte]; exact a3
    · rw [← hst, a4, OsHD.cvLv]; simp only [hfin, ↓reduceIte]

/-- **The levels in sequence**, every level's allocation and dispatches. -/
theorem levels {Sp : OsSpD} (G : SpFacts h Sp) {b : ℕ} {cur tabs : E} (rd0 : Reader) (hl0 : LowDef 11 rd0)
    (st : OsSt) (σ : Val) (hq : QAt h Sp b tabs cur xs 0 st σ) :
    BlkA (OsM h.c b h.own cur tabs xs Sp) (fun C rd ↦ OsHA C rd h.c b h.own cur tabs xs Sp ∧ LowAgree rd rd0) σ st.k
      (osLevels h.c 0 h.c.levels st).2.k
      (osLevels h.c 0 h.c.levels st).1 (fun σ' ↦ st.k ≤ (osLevels h.c 0 h.c.levels st).2.k ∧
        QAt h Sp b tabs cur xs h.c.levels.length (osLevels h.c 0 h.c.levels st).2 σ' ∧
        ∀ i < h.c.levels.length, RCvAt h Sp b tabs cur xs i σ') := by
  have key := osLevels_complete (M := OsM h.c b h.own cur tabs xs Sp)
    (H := fun C rd ↦ OsHA C rd h.c b h.own cur tabs xs Sp ∧ LowAgree rd rd0) h.c
    (fun l st σ ↦ QAt h Sp b tabs cur xs l st σ) (fun l σ' ↦ RCvAt h Sp b tabs cur xs l σ')
    (fun _ _ _ _ hq ha ↦ hq.agree ha) h.c.levels 0 (fun i hi st σ hq ↦ by
      rw [Nat.zero_add] at hq ⊢
      rw [show h.c.levels[i] = h.c.levels.getD i default from (List.getD_eq_getElem _ _ hi).symm]
      exact F.lv G rd0 hl0 i hi st σ hq) st σ hq
  refine key.mono fun σ' ⟨k1, k2, k3⟩ ↦ ⟨k1, by rwa [Nat.zero_add] at k2, fun i hi ↦ ?_⟩
  have := k3 i hi
  rwa [Nat.zero_add] at this

/-- **The helpers' data at the run's**: each level's first sample, and `λ` at a non-final one. -/
theorem dA {Sp : OsSpD} (G : SpFacts h Sp) : ∀ l < h.c.levels.length,
    (osLvDA h.c Sp l).w0 = h.word l 0 ∧ (l ≠ h.c.yrLevel → (osLvDA h.c Sp l).lam = h.lamAt l) := by
  intro l hl
  have hy := F.yrE
  by_cases hfin : l = h.c.yrLevel
  · subst hfin
    obtain ⟨-, -, hlog, -, hdepth, hqueries, -, -, -, hsq, -⟩ := F.fin
    have hdep : (h.c.levels.getD h.c.yrLevel default).depth = h.Lf.dp h.logN := by
      rw [hdepth]
      show _ = h.logN - h.Lf.s1.alphas.length + _
      rw [LvAt.s1, rsSt_alphas_length, F.gam _ hl, F.rl _ hl, hlog]
    have E := finEqs F.last hdep hqueries hsq (digestHalves (h.root h.c.yrLevel)).1
      (digestHalves (h.root h.c.yrLevel)).2 0 0 Sp.fin
    refine ⟨?_, fun h0 ↦ absurd rfl h0⟩
    unfold osLvDA; simp only [↓reduceIte]
    rw [G.st _ le_rfl, h.SAt_of le_rfl, (G.fin.st (osLvA h.c h.c.yrLevel) _ 0 0).2.1, E.S2]
    exact ((lvAt_words _ h.logN hdep hqueries hsq).1).symm
  · have hl' : l < h.c.yrLevel := by omega
    obtain ⟨-, -, hcols, hcols1, hdepth, hqueries, -, -, -, hsq, -⟩ := F.mid l hl'
    have hmu : (h.L l).mu h.logN = (h.c.levels.getD l default).logCols := by
      show h.logN - (h.L l).s1.alphas.length = _
      rw [LvAt.s1, rsSt_alphas_length, F.gam l hl, F.rl l hl]; exact hcols
    have hdep : (h.c.levels.getD l default).depth = (h.L l).dp h.logN := by
      rw [hdepth]; show _ = (h.L l).mu h.logN + _; rw [hmu]
    have E := midEqs (F.step l hl') hmu (by omega) hdep hqueries hsq (digestHalves (h.root l)).1
      (digestHalves (h.root l)).2 0 (Sp.mid l)
    have S := (G.mid l hl').st (osLvA h.c l) (h.SAt l) 0 0
    unfold osLvDA; simp only [hfin, ↓reduceIte]
    rw [G.st l (by omega), h.SAt_of (by omega)]
    rw [h.SAt_of (by omega)] at S
    refine ⟨?_, fun _ ↦ ?_⟩
    · rw [S.2.2.2.1, E.S2]
      exact ((lvAt_words _ h.logN hdep hqueries hsq).1).symm
    · rw [S.2.2.2.2.2.2, E.lam]; rfl

end LvFacts

end
end LeanVM.Guest.B1.Whir

/-!
# The body at the honest data

`BodyFacts h args xs lane w`: what the body's completeness takes of the honest data `h`: the
levels' facts (`LvFacts`), the closing rounds' and the finish's, the residual chains equal to
`level_residual`'s over the buffers (`OsHD.finRes_eq`), the arguments' values and the rate's
selector. `body_gen`: the body before its return holds under `OsHA` and gives `OsOutA` (`body_of`, the
levels by `LvFacts.levels`, the closing rounds by `tailC_from`, `tail_zero`, the finish by `fin_of`),
its calls' values `OsHD.cvBody` (each level's `cvLv` and the closing rounds' `tailCV` apart).
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Guest.Value LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier

@[expose] public section

/-- **What the body's completeness takes of the honest data.** -/
structure BodyFacts (h : OsHD) (args xs : List E) (lane : ℕ) (w : WhirEnd) : Prop where
  lv : LvFacts h xs lane w
  tsuf : tailWords h.Lf.fw.pairs <:+ xs
  pl : h.Lf.fw.pairs.length = h.c.yrLog
  finS : FinStatic h.c h.G h.T h.recs
  rrun : ∀ i < h.c.yrLevel, RecRun h i
  ylen : 2 ^ h.c.yrLog = h.c.yrLen
  ffm : osKindOf (foldFinalMsgName h.c.yrLog) = some (.ffm h.c.yrLog)
  res : ∀ l < h.c.yrLevel, finRes h.c h.G h.T h.recs h.li l = osLrRetA h.c h.own l (h.li l)
  slow : ∀ l < h.c.yrLevel, h.lamAt l = (h.recs.getD l default).lam ∧
    finZ h.c h.G h.T h.recs l = osZA h.own l ∧
    finSlow h.c h.G h.T h.recs l = osSlowRetA h.c h.own l (h.lamAt l) (osZA h.own l)
  a2 : args.getD 2 0 = h.claimAt 0
  x0 : (h.xsAt 0).length = xs.length
  r0 : (args.getD 3 0, args.getD 4 0) = digestHalves (h.root 0)
  rate : ∀ l < h.c.levels.length, LvRate (Val.ofArgs args) h.c l (h.c.levels.getD l default)
  sel : ∃ ri < ligNRates, args.getD 0 0 = gen ^ ri ∧ h.c.posTotal.getD ri 0 = osPosTotal h.c

namespace OsHD

variable (h : OsHD)

/-- **`pos_totals`' words** in memory. -/
theorem posTot_load (hHS : HonStatic h.c) {rd : Reader} {b : ℕ} (hm : OsMemA rd h.c b h.own) {r : ℕ}
    (hr : r < ligNRates) : LoadHolds rd (osPtrA h.c b 7) r (gw (h.c.posTotal.getD r 0)) := by
  have h7 := hHS.head (j := 7) (by omega)
  simp only [headSizes, List.getD_cons_succ, List.getD_cons_zero] at h7
  have a := h.load hm (hHS.headLt (j := 7) (by omega)) (by unfold osIxQposA; omega) (e := r) (by rw [h7]; exact hr)
  rwa [ownW_posTot, posTotC, getD_mapRange _ hr] at a

/-- **The body's calls' values** at the honest data and the sponge's pointers: the lane count's two
bounds' (the small exponents `e`, `e'`), the levels' (`cvLv`), the closing rounds' (`tailCV`) and
the finish's (`finCV`), the levels' at the arguments' rate selector. -/
noncomputable def cvBody (Sp : OsSpD) (b : ℕ) (tabs cur : E) (xs args : List E) (e e' : ℕ) : List (List E) :=
  [[gen ^ e, args.getD 8 0], [gen ^ e', args.getD 8 0]] ++
    (List.range h.c.levels.length).flatMap (fun i ↦ h.cvLv Sp b tabs cur xs i (Val.ofArgs args (.n osRate))) ++
    tailCV h.Lf.fw.pairs (h.SAt h.c.levels.length) Sp.fin.tq (h.claimAt h.c.levels.length)
      (cur * gen ^ (xs.length - (h.xsAt h.c.levels.length).length)) Sp.ts ++
    finCV h.c h.G h.T h.recs h.li (osPtrA h.c b 0) (osPtrA h.c b osIxTchA) (osPtrA h.c b osIxQposA)
      (osPtrA h.c b osIxFchA) (multilinearEval h.Lf.fw.poly h.T) (osPtrA h.c b osIxBdA)

end OsHD

/-- **The body at the honest data**, from its facts and the sponge's data `Sp` on the run, its
pointer the second argument. -/
theorem body_gen {h : OsHD} {Sp : OsSpD} {args xs : List E} {lane : ℕ} {w : WhirEnd} {cur tabs : E}
    (F : BodyFacts h args xs lane w) (G : SpFacts h Sp) (ha1 : args.getD 1 0 = Sp.fs0) {placed n e e' : ℕ}
    (hg : args.getD 5 0 = gen ^ placed)
    (hLn : LanesH h.c placed n e e') (hzn : h.z = lanes0 - n)
    (ha6 : args.getD 6 0 = cur) (ha7 : args.getD 7 0 = tabs) (b : ℕ)
    (rd0 : Reader) (hl0 : LowDef 11 rd0) :
    ∃ (kEnd : ℕ) (f : ℕ → E), ∀ (C : CallRel) (rd : Reader), OsHA C rd h.c b h.own cur tabs xs Sp →
      LowAgree rd rd0 →
      BlkF C rd (Val.ofArgs args) 9 kEnd f (osBodyA h.c)
        (fun σ' ↦ OsOutA h.c b tabs (h.tr.2.1 + h.T.prod * recsDeficit h.recs h.G)
          ((h.recs.flatMap recGlued).foldl (fun w g ↦ w + g.scalar * g.weightAt ((h.G ++ h.T).drop g.foldStart)) 0)
          (multilinearEval h.Lf.fw.poly h.T) h.own (osLvDA h.c Sp) h.z e e' σ' ∧
          cvOf (osBodyA h.c) σ' = h.cvBody Sp b tabs cur xs args e e' ∧
          LoadsIn (OsM h.c b h.own cur tabs xs Sp) (osBodyA h.c) σ' ∧ WinEx (osBodyA h.c) σ' ∧
          (∀ i < h.c.levels.length, cvOf (osLevel h.c i (h.c.levels.getD i default) (osStAt h.c i)).1 σ' =
            h.cvLv Sp b tabs cur xs i (σ' (.n osRate))) ∧
          cvOf (osTail h.c (osLvsEnd h.c)).1 σ' = tailCV h.Lf.fw.pairs (h.SAt h.c.levels.length) Sp.fin.tq
            (h.claimAt h.c.levels.length) (cur * gen ^ (xs.length - (h.xsAt h.c.levels.length).length)) Sp.ts) := by
  have hy := F.lv.yrE
  obtain ⟨ri, hri, hsel, hpt⟩ := F.sel
  have hHA : ∀ C rd, HM (OsM h.c b h.own cur tabs xs Sp)
      (fun C rd ↦ OsHA C rd h.c b h.own cur tabs xs Sp ∧ LowAgree rd rd0) C rd →
      OsHA C rd h.c b h.own cur tabs xs Sp := fun C rd hH ↦ osHA_of_hm (fun _ _ h ↦ h.1) hH
  have hdl : ∀ l < h.c.yrLevel, (osLvDA h.c Sp l).lam = h.lamAt l := fun l hl ↦
    (F.lv.dA G l (by omega)).2 (by omega)
  obtain ⟨kEnd, f, hf⟩ := body_of (H := fun C rd ↦ OsHA C rd h.c b h.own cur tabs xs Sp ∧ LowAgree rd rd0)
    (h := h) (Sp := Sp) (b := b) (args := args) (cur := cur) (tabs := tabs) (xs := xs) (own := h.own)
    (D := osLvDA h.c Sp)
    (CVL := h.cvLv Sp b tabs cur xs) (CVF := finCV h.c h.G h.T h.recs h.li (osPtrA h.c b 0)
      (osPtrA h.c b osIxTchA) (osPtrA h.c b osIxQposA) (osPtrA h.c b osIxFchA)
      (multilinearEval h.Lf.fw.poly h.T) (osPtrA h.c b osIxBdA))
    (P := fun _ ↦ True) F.lv.bs
    hsel hri hpt ha1 (G.st 0 (Nat.zero_le _)) F.a2 hg ha6 ha7 hLn hzn rd0 hl0 (fun _ _ h ↦ h.2)
    F.x0 F.rate
    (fun C rd hH ↦ by
      replace hH := hHA C rd hH
      obtain ⟨r0, r1⟩ := h.mid_roots F.lv.hs hH.1.2.2.1 (l := 0) (by omega)
      have e1 : args.getD 3 0 = (digestHalves (h.root 0)).1 := congrArg Prod.fst F.r0
      have e2 : args.getD 4 0 = (digestHalves (h.root 0)).2 := congrArg Prod.snd F.r0
      rw [e1, e2]
      exact ⟨r0, r1, fun r hr ↦ h.posTot_load F.lv.hs hH.1.2.2.1 hr,
        osH_special hH F.lv.nm.2.2.2.2.2 _ _, osH_special hH F.lv.nm.2.2.2.2.2 _ _⟩)
    (fun st σ hq ↦ (F.lv.levels G rd0 hl0 st σ hq).mono fun σ' ⟨k1, k2, k3⟩ ↦
      ⟨k1, k2, fun i hi ↦ ⟨(k3 i hi).1, (k3 i hi).2⟩, trivial⟩) (fun l hl ↦ F.lv.dA G l hl)
    (fun l hl ↦ h.rootA F.lv.hs hl) F.pl
    (fun C rd hH ↦ tailC_from F.lv.hs F.lv.nm F.tsuf F.pl G.tw G.S3 C rd (hHA C rd hH))
    (fun C rd hH ↦ tail_zero F.lv.hs (hHA C rd hH).1.2.2.1 F.pl)
    (fun σ hsf hok hrv hp hqp ht htc hcl ↦ (fin_of F.lv.hs F.lv.nm F.finS F.lv.len F.rrun F.ylen F.lv.poly
      F.ffm (Sp := Sp) (b := b) (cur := cur) (tabs := tabs) (xs := xs) (D := osLvDA h.c Sp)
      (fun l hl ↦ by
        have e : (osLvDA h.c Sp l).mu = h.li l := by
          rw [show (osLvDA h.c Sp l).mu = lamInvOf (osLvDA h.c Sp l).lam by
            unfold osLvDA; simp only [show l ≠ h.c.yrLevel by omega, ↓reduceIte], hdl l hl]; rfl
        exact ⟨e, by rw [e]; exact F.res l hl⟩)
      (fun l hl ↦ by
        obtain ⟨a, b', c'⟩ := F.slow l hl
        exact ⟨by rw [hdl l hl]; exact a, b', by rw [hdl l hl]; exact c'⟩) σ hsf hok
      hrv hp hqp ht htc hcl).weaken fun C rd hH ↦ hH.1)
  exact ⟨kEnd, f, fun C rd hH hag ↦ (hf C rd ⟨hH, hag⟩).mono fun σ' ⟨l, o, cv, _, lv, tl⟩ ↦
    ⟨o, cv, l.1, l.2, lv, tl⟩⟩

end
end LeanVM.Guest.B1.Whir
