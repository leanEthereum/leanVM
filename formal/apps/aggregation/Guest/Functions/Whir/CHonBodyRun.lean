/-
  Guest.Functions.Whir.CHonBodyRun

  open_stacked's body at the honest data, from the honest data's facts.
-/

module

public import Guest.Functions.Whir.CHonLvCM
public import Guest.Functions.Whir.CHonStep
import Guest.Functions.Whir.CHonLvP
public import Guest.Functions.Whir.Facts
import Guest.Functions.Whir.CHonLvs
import Guest.Functions.Whir.CHonComp
public import Guest.Functions.Whir.CHonFin
import Guest.Functions.Whir.CHonRes
import Guest.Functions.Whir.CHonFields4
import Guest.Functions.Whir.CHonMemFin
import Guest.Functions.Whir.CHonMemLv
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

namespace LeanVM.Guest.Functions.Whir

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.Functions
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Common.KeccakHash
open Common

@[expose] public section

/-- Two final levels' guest data with the same words and pointers (any lane pointer, roots). -/
def FinWD.SameSp (W' W : FinWD) : Prop :=
  W'.rw = W.rw ∧ W'.lane = W.lane ∧ W'.nq = W.nq ∧ W'.aF = W.aF ∧ W'.t = W.t ∧ W'.tq = W.tq

theorem LvAt.finWD_sameSp (L : LvAt) (r0 r1 pH pH' : E) (p : E × E × E) :
    (L.finWD r0 r1 pH p).SameSp (L.finWD r0 r1 pH' p) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The runs the sponge's memory holds at the final level**, at its guest data `W`, from the
state `S` and any claim. -/
theorem spFin {rd : Reader} {c : OsCfg} {Sp : OsSpD} {S : KeccakState}
    (hst : osLvStA c Sp c.yrLevel = S) {W : FinWD} (hW : Sp.fin.SameSp W) (cl : E) (hm : OsSpMemA rd c Sp) :
    RunHeld rd W.aF (W.S1 (osLvA c c.yrLevel) S cl) ∧
      RunHeld rd W.t (omState ⟨W.S1 (osLvA c c.yrLevel) S cl, []⟩ W.lane (some W.nq)) ∧
      RunHeld rd W.tq (W.S3 (osLvA c c.yrLevel) S cl) := by
  obtain ⟨erw, ela, enq, eaF, et, etq⟩ := hW
  have e1 : ∀ cl', Sp.fin.S1 (osLvA c c.yrLevel) S cl' = W.S1 (osLvA c c.yrLevel) S cl := fun cl' ↦ by
    simp only [FinWD.S1, roundsTr_cap, erw]
  have eIn : osMsgInA c Sp c.yrLevel = W.S1 (osLvA c c.yrLevel) S cl := by
    simp only [osMsgInA, ↓reduceIte, hst, e1]
  have eM : osMsgA c Sp c.yrLevel = (W.lane, W.nq) := by simp only [osMsgA, ↓reduceIte, ela, enq]
  have e3 : Sp.fin.S3 (osLvA c c.yrLevel) S 0 = W.S3 (osLvA c c.yrLevel) S cl := by
    simp only [FinWD.S3, FinWD.S2, e1, ela, enq]
  obtain ⟨-, -, h1, h2, h3, -⟩ := hm
  rw [eaF, eIn] at h1
  rw [et, osMsgOutA, eIn, eM] at h2
  rw [etq, hst, e3] at h3
  exact ⟨h1, h2, h3⟩

/-- **The final level's calls and memory**, honestly. -/
theorem finC_of {h : OsHD} {Sp : OsSpD} {p : E × E × E} {b : ℕ} {cur tabs : E} {xs : List E} {lane : ℕ}
    {w : WhirEnd} (hS : HonStatic h.c) (hNm : HonNames h.c) {σ : Val}
    (hp : ∀ i < 9, σ (.n (osB h.c + 12 + 2 * i)) = osPtrA h.c b i) (ht : σ (.n osTabs) = tabs)
    (hF : LvAt.FinStep h.logN lane h.c.yrLevel h.Lf w)
    (hfold : h.Lf.level.fold = ((h.c.levels.getD h.c.yrLevel default)).folds)
    (hdep : ((h.c.levels.getD h.c.yrLevel default)).depth = h.Lf.dp h.logN)
    (hq : h.Lf.level.queries = ((h.c.levels.getD h.c.yrLevel default)).queries)
    (hsq : ((h.c.levels.getD h.c.yrLevel default)).squeezes =
      sqCount (128 / ((h.c.levels.getD h.c.yrLevel default)).depth) ((h.c.levels.getD h.c.yrLevel default)).queries)
    (hsuf : h.Lf.xs <:+ xs)
    (hlane : h.Lf.fw.fold.length = h.c.yrLen + ((h.c.levels.getD h.c.yrLevel default)).folds)
    (hG : ∀ j < ((h.c.levels.getD h.c.yrLevel default)).folds, h.G.getD (((h.c.levels.getD h.c.yrLevel default)).foldsOff + j) 0 =
      (roundsSpec ((h.c.levels.getD h.c.yrLevel default)).folds h.Lf.s h.Lf.S h.Lf.rw).1.alphas.getD
        (h.Lf.s.alphas.length + j) 0)
    (hL : h.Ls.length = h.c.levels.length)
    (hrl : ∀ i < h.c.levels.length, (h.L i).rounds.length = ((h.c.levels.getD i default)).folds)
    (hst : osLvStA h.c Sp h.c.yrLevel = h.SAt h.c.yrLevel)
    (hfw : Sp.fin.SameSp (h.Lf.finWD (digestHalves (h.root h.c.yrLevel)).1 (digestHalves (h.root h.c.yrLevel)).2
      (osPtrA h.c b (11 + h.c.yrLevel)) p)) :
    ∀ C rd, OsHA C rd h.c b h.own cur tabs xs Sp →
      FinC C rd σ h.c h.c.yrLevel ((h.c.levels.getD h.c.yrLevel default)) (h.SAt h.c.yrLevel) (h.claimAt h.c.yrLevel)
        (cur * gen ^ (xs.length - (h.xsAt h.c.yrLevel).length))
        (h.Lf.finWD (digestHalves (h.root h.c.yrLevel)).1 (digestHalves (h.root h.c.yrLevel)).2
          (osPtrA h.c b (11 + h.c.yrLevel)) p) := by
  intro C rd hH
  have hsp := fun rd' (hm' : OsMemQ h.c b h.own cur tabs xs Sp rd') ↦
    spFin hst hfw (h.claimAt h.c.yrLevel) hm'.2.2.2
  have hyr := hS.yr
  have hln : h.c.yrLevel < h.c.levels.length := by omega
  have hrdx : ReadsAt rd cur xs := hH.1.1
  have hwt : WinTabs rd tabs := hH.1.2.1
  have hm : OsMemA rd h.c b h.own := hH.1.2.2.1
  obtain ⟨hC, h1, -⟩ := hsp rd hH.1
  obtain ⟨rw, W', hd, hrl7, hrok, hxsL, -, hfin, -⟩ := id hF
  have hLrw : h.Lf.rw = rw := by simp only [LvAt.rw, hd]
  have hLfw : h.Lf.fw = W' := by simp only [LvAt.fw, hd]
  have hxa : h.xsAt h.c.yrLevel = h.Lf.xs := by simp only [OsHD.xsAt, le_refl, ↓reduceIte]
  have hca : h.SAt h.c.yrLevel = h.Lf.S := by simp only [OsHD.SAt, le_refl, ↓reduceIte]
  rw [hxa, hca]
  rw [hca] at hC h1
  have hE := finEqs hF hfold hdep hq hsq (digestHalves (h.root h.c.yrLevel)).1
    (digestHalves (h.root h.c.yrLevel)).2 (osPtrA h.c b (11 + h.c.yrLevel)) (h.claimAt h.c.yrLevel) p
  have hW := lvAt_words h.Lf h.logN hdep hq hsq
  have p2 : σ (.n (osFmsg h.c)) = osPtrA h.c b 0 := hp 0 (by norm_num)
  have p3 : σ (.n (osRoots h.c)) = osPtrA h.c b 1 := hp 1 (by norm_num)
  have p4 : σ (.n (osFch h.c)) = osPtrA h.c b 2 := hp 2 (by norm_num)
  have p5 : σ (.n (osCoefs h.c)) = osPtrA h.c b 3 := hp 3 (by norm_num)
  -- the level's words
  have hrwl : rw.length = 5 * ((h.c.levels.getD h.c.yrLevel default)).folds := by rw [hrl7, hfold]
  have hfl : W'.fold.length = h.c.yrLen + ((h.c.levels.getD h.c.yrLevel default)).folds := by rw [← hLfw]; exact hlane
  have hxs' : h.Lf.xs = rw ++ (W'.fold ++ ([W'.nn] ++ tailWords W'.pairs)) := by
    rw [hxsL]; simp [FinW.words]
  have hlen : h.Lf.xs.length = 5 * ((h.c.levels.getD h.c.yrLevel default)).folds +
      (h.c.yrLen + ((h.c.levels.getD h.c.yrLevel default)).folds) + 1 + (tailWords W'.pairs).length := by
    rw [hxs']; simp [hrwl, hfl]; omega
  have e0 : ((h.Lf.xs.drop 0).take rw.length) = rw := by
    rw [hxs', List.drop_zero, List.take_left' rfl]
  have e1 : ((h.Lf.xs.drop (5 * ((h.c.levels.getD h.c.yrLevel default)).folds)).take W'.fold.length) = W'.fold := by
    rw [hxs']; exact seg_eq hrwl.symm
  have e2 : ((h.Lf.xs.drop (5 * ((h.c.levels.getD h.c.yrLevel default)).folds + W'.fold.length)).take 1) = [W'.nn] := by
    rw [hxs', ← List.append_assoc]
    exact seg_eq (B := [W'.nn]) (by simp [hrwl])
  have r0 := segR hrdx hsuf (k := 0) (m := rw.length) (by omega)
  rw [e0, Nat.add_zero] at r0
  have r1 := segR hrdx hsuf (k := 5 * ((h.c.levels.getD h.c.yrLevel default)).folds) (m := W'.fold.length) (by omega)
  rw [e1] at r1
  have r2 := segR hrdx hsuf (k := 5 * ((h.c.levels.getD h.c.yrLevel default)).folds + W'.fold.length) (m := 1) (by omega)
  rw [e2] at r2
  have hqS : h.Lf.qS h.logN = W'.qS (rsF h.Lf.level h.Lf.S rw) := by
    simp only [LvAt.qS, hd, LvAt.F, hLrw]
  have hfe := h.foldsEnd_le hS hln
  have h2 : (osSizesL h.c).getD 0 0 = h.c.yrLen + ((h.c.levels.getD h.c.yrLevel default)).folds := by
    rw [hS.head (j := 0) (by omega)]; rfl
  have h4 : (osSizesL h.c).getD 2 0 = h.c.nFolds := by rw [hS.head (j := 2) (by omega)]; rfl
  have h5 : (osSizesL h.c).getD 3 0 = 2 * h.c.nFolds := by rw [hS.head (j := 3) (by omega)]; rfl
  refine ⟨?f_rounds, ?f_om, by rw [ht]; exact hwt, ?f_g17, ?f_lp, ?f_hs, ?f_q, ?f_roots⟩
  case f_rounds =>
    rw [p4, p5, ht]
    change RoundsH rd (osPtrA h.c b 2) (osPtrA h.c b 3) tabs _ _ _ _ _ h.Lf.rw
    rw [hLrw]
    refine roundsH_of hwt ((h.c.levels.getD h.c.yrLevel default)).folds
      ((h.c.levels.getD h.c.yrLevel default)).foldsOff h.Lf.S (h.claimAt h.c.yrLevel) _ rw hrwl r0 ?_
    rw [← hfold]
    refine roundsMem_of _ _ h.Lf.s h.Lf.S (h.claimAt h.c.yrLevel) rw hrok (fun j hj ↦ ?_) (fun j hj ↦ ?_)
    · rw [hfold] at hj ⊢
      have := h.fch_load hS hm (i := ((h.c.levels.getD h.c.yrLevel default)).foldsOff + j) (by omega)
      rw [hG j hj, hLrw] at this
      exact this
    · rw [hfold] at hj ⊢
      obtain ⟨a0, a1⟩ := h.coefs_load hS hm (i := ((h.c.levels.getD h.c.yrLevel default)).foldsOff + j) (by omega)
      rw [h.allRounds_getD hS hL hrl hln hj] at a0 a1
      simp only [LvAt.rounds, rsRounds, hLrw, hfold] at a0 a1
      exact ⟨a0, a1⟩
  case f_om =>
    have hk := hNm.2.2.1
    have hrd := h.reads hm (hS.headLt (j := 0) (by omega)) (by unfold osIxQposA; omega)
      (by rw [h.ownW_fmsg, h2, OsHD.fmsgC, hLfw, hfl])
    rw [h.ownW_fmsg, OsHD.fmsgC] at hrd
    rw [p2]
    refine osH_named hH hk ?_ ?_
    · refine omN_pre hC.ptrAt ?_ ?_ ?_ hrd h1.stateAt
      · simp only [LvAt.finWD]; exact hlane
      · simp only [LvAt.finWD, hLfw, MidW.cur1, mul_gen_pow_add]; exact r1
      · simp only [LvAt.finWD, hLfw, MidW.cur1, mul_gen_pow_add]
        have := r2 0 (by simp)
        simp only [List.getElem_cons_zero] at this
        rw [← Nat.add_assoc, ← mul_gen_pow_add, loadHolds_mul_gen_pow, Nat.add_zero] at this
        rw [← hfl]
        exact this
    · intro q hq
      simp only [OsKind.spec, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact fixedAtS_run fun rd' hm' ↦ (hsp rd' hm').1
      · simp only [List.getD_cons_succ, List.getD_cons_zero, MidW.cur1, mul_gen_pow_add]
        exact (segF hsuf (by rw [hlen]; omega)).toS
      · simp only [List.getD_cons_succ, List.getD_cons_zero]
        exact (h.fixedAt_own0 (hS.headLt (j := 0) (by omega)) (by unfold osIxQposA; omega) (by rw [h2])).toS
  case f_g17 =>
    rw [hE.S2, hqS]
    exact grind_lane (by decide) hfin.ok1
  case f_lp => exact osH_special hH (hNm.2.2.2.2.1 h.c.yrLevel hln).1 _ _
  case f_roots =>
    rw [p3]
    exact h.mid_roots hS hm hln
  case f_hs =>
    intro j hj
    rw [p2]
    have := h.fin_hs hS hm hj
    simp only [LvAt.finWD]
    exact this
  case f_q => exact osH_special hH (hNm.2.2.2.2.1 h.c.yrLevel hln).2 _ _

/-! ## The closing rounds -/

theorem tailWords_seg : ∀ (pairs : List (E × E)) (j : ℕ), j < pairs.length →
    ((tailWords pairs).drop (2 * j)).take 2 = [(pairs.getD j (0, 0)).1, (pairs.getD j (0, 0)).2]
  | [], _, h => absurd h (by simp)
  | (a, b) :: rest, 0, _ => by simp [tailWords]
  | (a, b) :: rest, j + 1, h => by
    have := tailWords_seg rest j (by simp at h; omega)
    simp only [tailWords, List.flatMap_cons, List.getD_cons_succ] at this ⊢
    rw [show 2 * (j + 1) = 2 + 2 * j by ring, ← List.drop_drop, List.drop_left' (by simp)]
    exact this

/-- The closing rounds' state, a fold of `tailState`. -/
theorem tailRun_state : ∀ (pairs : List (E × E)) (S : KeccakState) (cl : E),
    (tailRun pairs S cl).2.2 = pairs.foldl osTailStepA S
  | [], _, _ => rfl
  | (c0, c2) :: rest, S, cl => by
    rw [tailRun_cons, List.foldl_cons]
    exact tailRun_state rest _ _

theorem osTailStA_succ {c : OsCfg} {Sp : OsSpD} {j : ℕ} (hj : j < Sp.tw.length) :
    osTailStA c Sp (j + 1) = osTailStepA (osTailStA c Sp j) (Sp.tw.getD j (0, 0)) := by
  simp only [osTailStA, List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.foldl_append,
    List.foldl_cons, List.foldl_nil, List.getD_eq_getElem _ _ hj]

/-- **The runs the sponge's memory holds before each closing round.** -/
theorem spTail {rd : Reader} {c : OsCfg} {Sp : OsSpD} (hm : OsSpMemA rd c Sp) :
    ∀ j ≤ c.yrLog, RunHeld rd ((Sp.fin.tq :: Sp.ts).getD j 0) (osTailStA c Sp j)
  | 0, _ => hm.2.2.2.2.1
  | j + 1, hj => by
    simpa only [List.getD_cons_succ] using hm.2.2.2.2.2 j (by omega)

/-- **The closing rounds' calls and challenges**, through the sponge's pointers, as `body_of` takes
them. -/
theorem tailC_from {h : OsHD} {Sp : OsSpD} {b : ℕ} {cur tabs : E} {xs : List E} (hS : HonStatic h.c)
    (hNm : HonNames h.c) (hsuf : tailWords h.Lf.fw.pairs <:+ xs) (hpl : h.Lf.fw.pairs.length = h.c.yrLog)
    (htw : Sp.tw = h.Lf.fw.pairs)
    (hS3 : Sp.fin.S3 (osLvA h.c h.c.yrLevel) (osLvStA h.c Sp h.c.yrLevel) 0 = h.SAt h.c.levels.length) :
    ∀ C rd, OsHA C rd h.c b h.own cur tabs xs Sp →
      TailC C rd (osPtrA h.c b (12 + h.c.yrLevel)) tabs 0 h.Lf.fw.pairs
        (h.SAt h.c.levels.length) Sp.fin.tq (h.claimAt h.c.levels.length)
        (cur * gen ^ (xs.length - (h.xsAt h.c.levels.length).length)) Sp.ts := by
  intro C rd hH
  have hyr := hS.yr
  have hn : ¬ h.c.levels.length ≤ h.c.yrLevel := by omega
  have hxa : h.xsAt h.c.levels.length = tailWords h.Lf.fw.pairs := by simp only [OsHD.xsAt, hn, ↓reduceIte]
  have hTl : h.T.length = h.c.yrLog := by rw [OsHD.T, OsHD.tr, tailRun_length, hpl]
  have hrT := h.tail_reads hS hH.1.2.2.1 (by rw [hTl]; exact hS.ylog)
  have hst : ∀ j ≤ h.c.yrLog, (tailRun (h.Lf.fw.pairs.take j) (h.SAt h.c.levels.length)
      (h.claimAt h.c.levels.length)).2.2 = osTailStA h.c Sp j := fun j _ ↦ by
    rw [tailRun_state, osTailStA, htw, hS3]
  rw [hxa]
  have hTr : h.T = (tailRun h.Lf.fw.pairs (h.SAt h.c.levels.length) (h.claimAt h.c.levels.length)).1 := by
    have hca : h.SAt h.c.levels.length = (h.Lf.F3 h.logN).state := by simp only [OsHD.SAt, hn, ↓reduceIte]
    have hcl : h.claimAt h.c.levels.length = h.cl1F := by simp only [OsHD.claimAt, hn, ↓reduceIte]
    rw [hca, hcl]; rfl
  refine tailC_of _ 0 _ _ _ _ _ (fun j hj ↦ ?_) (fun j hj ↦ ?_)
  · have hj' : j < h.c.yrLog := by rw [← hpl]; exact hj
    have hp := (spTail hH.1.2.2.2 j hj'.le).ptrAt
    rw [← hst j hj'.le] at hp
    have ht := (spTail hH.1.2.2.2 (j + 1) hj').stateAt
    rw [osTailStA_succ (by rw [htw]; exact hj), ← hst j hj'.le, htw] at ht
    refine osH_named hH hNm.1 (tail_pre (x := tabs) hp ?_ (by simp only [List.getD_cons_succ] at ht; exact ht)) ?_
    · have := segR hH.1.1 hsuf (k := 2 * j) (m := 2) (by rw [tailWords_length]; omega)
      rw [tailWords_seg _ _ hj] at this
      rw [mul_gen_pow_add]
      exact this
    · intro q hq
      simp only [OsKind.spec, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact fixedAtS_run fun rd' hm' ↦ spTail hm'.2.2.2 j hj'.le
      · show FixedAtS _ _ _ _ _ _ _ (cur * gen ^ (xs.length - (tailWords h.Lf.fw.pairs).length) * gen ^ (2 * j)) 2
        rw [mul_gen_pow_add]
        exact (segF hsuf (by rw [tailWords_length]; omega)).toS
  · have := hrT j (by rw [hTl, ← hpl]; exact hj)
    rw [Nat.zero_add, ← hTr]
    rw [← List.getD_eq_getElem _ 0] at this
    exact this

/-- **`tail_challenges`' unused entries are zero.** -/
theorem tail_zero {h : OsHD} {b : ℕ} {rd : Reader} (hS : HonStatic h.c) (hm : OsMemA rd h.c b h.own)
    (hpl : h.Lf.fw.pairs.length = h.c.yrLog) :
    ∀ i < yrLogCap - h.c.yrLog, LoadHolds rd (osPtrA h.c b (12 + h.c.yrLevel)) (h.c.yrLog + i) 0 := by
  intro i hi
  have hTl : h.T.length = h.c.yrLog := by rw [OsHD.T, OsHD.tr, tailRun_length, hpl]
  have hsz := hS.fin (k := 0) (by omega)
  have a := h.load hm (hS.finLt (k := 0) (by omega)) (by unfold osIxQposA; omega) (e := h.c.yrLog + i)
    (by rw [Nat.add_zero] at hsz ⊢; rw [hsz]; simp; omega)
  rw [h.ownW_fin (by omega), Nat.add_zero] at a
  simpa [List.getD_eq_getElem?_getD, hTl] using a

end
end LeanVM.Guest.Functions.Whir

/-!
## The final level's step of open_stacked's body at an accepting run's honest data.
-/

/-!
# The final level's step on a run

`lvFin_gen`: the final level's step from its calls and memory (`FinC`) at the honest data, every
other hypothesis of `lvFin_step` discharged from the final level's run facts (`FinStep`, `FinOkF`,
the challenges before it).
-/

namespace LeanVM.Guest.Functions.Whir

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.Functions
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Common.KeccakHash
open Common

@[expose] public section

variable {M : Reader → Prop} {H : CallRel → Reader → Prop}

/-- **The final level's step**, from the run's facts at the level. -/
theorem lvFin_gen {h : OsHD} {Sp : OsSpD} {p : E × E × E} {xs : List E} {b : ℕ} {tabs cur : E} {lane : ℕ}
    {w : WhirEnd} (hS : BodyStatic h.c)
    (hF : LvAt.FinStep h.logN lane h.c.yrLevel (h.Ls.getD h.c.yrLevel default) w)
    (hfo : FinOkF h.c h.logN h.c.yrLevel ((h.c.levels.getD h.c.yrLevel default)) (h.Ls.getD h.c.yrLevel default).level)
    (hg : (h.Ls.getD h.c.yrLevel default).s.alphas.length = ((h.c.levels.getD h.c.yrLevel default)).foldsOff)
    (hsuf : ∃ p, xs = p ++ (h.Ls.getD h.c.yrLevel default).xs)
    (hy0 : h.c.yrLevel ≠ 0) {st : OsSt} {σ : Val} (hq : QAt h Sp b tabs cur xs h.c.yrLevel st σ) (rd0 : Reader)
    (hl0 : LowDef 11 rd0) (hM : ∀ C rd, HM M H C rd → OsSpMemA rd h.c Sp)
    (haF : ∀ C rd, HM M H C rd → RunHeld rd p.1 (((h.Ls.getD h.c.yrLevel default).finWD
      (digestHalves (h.root h.c.yrLevel)).1 (digestHalves (h.root h.c.yrLevel)).2 (osPtrA h.c b (11 + h.c.yrLevel))
        p).S1 (h.c.levels.getD h.c.yrLevel default) (h.SAt h.c.yrLevel) (h.claimAt h.c.yrLevel)))
    (htq : ∀ rd, OsSpMemA rd h.c Sp → RunHeld rd p.2.2 (((h.Ls.getD h.c.yrLevel default).finWD
      (digestHalves (h.root h.c.yrLevel)).1 (digestHalves (h.root h.c.yrLevel)).2 (osPtrA h.c b (11 + h.c.yrLevel))
        p).S3 (h.c.levels.getD h.c.yrLevel default) (h.SAt h.c.yrLevel) (h.claimAt h.c.yrLevel)))
    (hWtq : p.2.2 = Sp.fin.tq)
    (hFC : ∀ C rd, HM M H C rd → FinC C rd σ h.c h.c.yrLevel ((h.c.levels.getD h.c.yrLevel default)) (h.SAt h.c.yrLevel)
      (h.claimAt h.c.yrLevel) (cur * gen ^ (xs.length - (h.xsAt h.c.yrLevel).length))
      ((h.Ls.getD h.c.yrLevel default).finWD (digestHalves (h.root h.c.yrLevel)).1
        (digestHalves (h.root h.c.yrLevel)).2 (osPtrA h.c b (11 + h.c.yrLevel)) p))
    (hag0 : ∀ C rd, H C rd → LowAgree rd rd0) :
    BlkA M H σ st.k (osLevel h.c h.c.yrLevel ((h.c.levels.getD h.c.yrLevel default)) st).2.k
      (osLevel h.c h.c.yrLevel ((h.c.levels.getD h.c.yrLevel default)) st).1 (fun σ' ↦
      st.k ≤ (osLevel h.c h.c.yrLevel ((h.c.levels.getD h.c.yrLevel default)) st).2.k ∧
      QAt h Sp b tabs cur xs (h.c.yrLevel + 1) (osLevel h.c h.c.yrLevel ((h.c.levels.getD h.c.yrLevel default)) st).2 σ' ∧
      RAt h b tabs h.c.yrLevel p.2.1 p.2.2 σ' ∧
      cvOf (osLevel h.c h.c.yrLevel (h.c.levels.getD h.c.yrLevel default) st).1 σ' =
        cvFin h.c (h.c.levels.getD h.c.yrLevel default) (h.SAt h.c.yrLevel) (h.claimAt h.c.yrLevel)
          (cur * gen ^ (xs.length - (h.xsAt h.c.yrLevel).length))
          ((h.Ls.getD h.c.yrLevel default).finWD (digestHalves (h.root h.c.yrLevel)).1
            (digestHalves (h.root h.c.yrLevel)).2 (osPtrA h.c b (11 + h.c.yrLevel)) p) (σ' (.n osRate))
          (osPtrA h.c b 0) (osPtrA h.c b 3) (osPtrA h.c b osIxQposA) tabs (gen ^ h.z)) := by
  obtain ⟨-, hfold, hlog, hylen, hdepth, hqueries, -, hqu, -, hsq, -, hpo, -, -, hS5, hr3, hf5, hh8, -⟩ := hfo
  set L := h.Ls.getD h.c.yrLevel default with hL
  have hmu : L.mu h.logN = h.c.yrLog := by
    show h.logN - L.s1.alphas.length = _
    rw [LvAt.s1, roundsSpec_alphas_length, hg, hfold]; exact hlog
  have hdep : ((h.c.levels.getD h.c.yrLevel default)).depth = L.dp h.logN := by
    rw [hdepth]; show _ = L.mu h.logN + _; rw [hmu]
  have E := finEqs hF hfold hdep hqueries hsq (digestHalves (h.root h.c.yrLevel)).1
    (digestHalves (h.root h.c.yrLevel)).2 (osPtrA h.c b (11 + h.c.yrLevel)) (h.claimAt h.c.yrLevel) p
  have i0 : h.c.yrLevel ≤ h.c.yrLevel := le_rfl
  have i1 : ¬ h.c.yrLevel + 1 ≤ h.c.yrLevel := by omega
  have hcap0 : h.SAt h.c.yrLevel = L.S := by unfold OsHD.SAt; simp only [i0, ↓reduceIte]; rfl
  have hcl1 : h.claimAt (h.c.yrLevel + 1) = h.cl1F := by unfold OsHD.claimAt; simp only [i1, ↓reduceIte]
  have hcl0 : h.claimAt h.c.yrLevel = h.gclAt h.c.yrLevel := by
    unfold OsHD.claimAt; simp only [i0, ↓reduceIte]
  have hx0 : h.xsAt h.c.yrLevel = L.xs := by unfold OsHD.xsAt; simp only [i0, ↓reduceIte]; rfl
  have hx1 : h.xsAt (h.c.yrLevel + 1) = tailWords L.fw.pairs := by
    unfold OsHD.xsAt; simp only [i1, ↓reduceIte]; rfl
  have hrwl : ((h.Ls.getD h.c.yrLevel default).finWD (digestHalves (h.root h.c.yrLevel)).1
      (digestHalves (h.root h.c.yrLevel)).2 (osPtrA h.c b (11 + h.c.yrLevel)) p).rw.length =
      5 * (h.c.levels.getD h.c.yrLevel default).folds := by
    obtain ⟨rw, W, hd, hrl, -⟩ := hF
    show L.rw.length = _
    unfold LvAt.rw; rw [hd, hrl, hfold]
  have hS1 : h.SAt (h.c.yrLevel + 1) = (L.F3 h.logN).state := by
    unfold OsHD.SAt; simp only [i1, ↓reduceIte]; rfl
  refine lvFin_step (M := M) (H := H) (h := h) hS hy0 hq _ rd0 hl0 hrwl rfl hf5 hpo (by omega) hqu (by omega) hh8
    hM haF hFC hag0 ?_ ?_ ?_ (fun rd hm ↦ ?_) hWtq rfl rfl
  rotate_left 3
  · have := (htq rd hm).ptrAt
    rwa [hcap0, E.S3, ← hS1] at this
  · rw [hcl1, hcap0, hcl0]
    rfl
  · rw [hx0, hx1]
    obtain ⟨rw, W, hd, hrl, -, hxs, -, hok, -⟩ := hF
    have hrw : L.rw = rw := by unfold LvAt.rw; rw [hd]
    have hfw : L.fw = W := by unfold LvAt.fw; rw [hd]
    have hfl := hok.flen
    rw [← hrw] at hfl
    have e0 : W.fold.length = h.c.yrLen + ((h.c.levels.getD h.c.yrLevel default)).folds := by
      rw [hfl, show h.logN - L.s1.alphas.length = h.c.yrLog from hmu, hylen, hfold]
    obtain ⟨p, hp⟩ := hsuf
    have e1 := congrArg List.length hxs
    have e2 := congrArg List.length hp
    rw [hfw]
    simp only [List.length_append, FinW.words, List.length_singleton] at e1 e2
    rw [hrl, hfold, e0] at e1
    omega
  · rw [hcap0, E.S2]
    exact ((lvAt_words _ h.logN hdep hqueries hsq).1).symm

end
end LeanVM.Guest.Functions.Whir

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

namespace LeanVM.Guest.Functions.Whir

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.Functions
open LeanVM.Guest.Value LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier
open Common.KeccakHash
open Common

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
    h.G.getD ((h.c.levels.getD l default).foldsOff + j) 0 =
      (roundsSpec (h.c.levels.getD l default).folds (h.L l).s (h.L l).S (h.L l).rw).1.alphas.getD
        ((h.L l).s.alphas.length + j) 0
  rl : ∀ i < h.c.levels.length, (h.L i).rounds.length = (h.c.levels.getD i default).folds
  z0 : ∀ l < h.c.yrLevel, ((h.L l).osRec h.logN).z0.length = (h.c.levels.getD l default).logCols
  lane : h.Lf.fw.fold.length = h.c.yrLen + (h.c.levels.getD h.c.yrLevel default).folds
  y0 : h.c.yrLevel ≠ 0

/-- A non-final level's sponge pointers. -/
def midPtrs (W : MidW) : E × E × E × E × E := (W.aC, W.t1, W.t2, W.aP, W.tq)

/-- The final level's sponge pointers. -/
def finPtrs (W : FinWD) : E × E × E := (W.aF, W.t, W.tq)

/-- **The sponge's data on the run**: the state entering each level the run's, each level's words
the run's, the closing rounds' start and words. -/
structure SpFacts (h : OsHD) (Sp : OsSpD) : Prop where
  st : ∀ l ≤ h.c.yrLevel, osLvStA h.c Sp l = h.SAt l
  mid : ∀ l < h.c.yrLevel, ∀ pS, (Sp.mid l).SameSp
    ((h.L l).midW (digestHalves (h.root l)).1 (digestHalves (h.root l)).2 pS (midPtrs (Sp.mid l)))
  fin : ∀ pH, Sp.fin.SameSp
    (h.Lf.finWD (digestHalves (h.root h.c.yrLevel)).1 (digestHalves (h.root h.c.yrLevel)).2 pH (finPtrs Sp.fin))
  S3 : Sp.fin.S3 (osLvA h.c h.c.yrLevel) (osLvStA h.c Sp h.c.yrLevel) 0 = h.SAt h.c.levels.length
  tw : Sp.tw = h.Lf.fw.pairs

/-- **Level `l`'s calls' values** at the honest data and the sponge's pointers, the rate's selector
`x` (`cvMid`, `cvFin`). -/
noncomputable def OsHD.cvLv (h : OsHD) (Sp : OsSpD) (b : ℕ) (tabs cur : E) (xs : List E) (l : ℕ) (x : E) :
    List (List E) :=
  if l = h.c.yrLevel then
    cvFin h.c (h.c.levels.getD l default) (h.SAt l) (h.claimAt l) (cur * gen ^ (xs.length - (h.xsAt l).length))
      ((h.Ls.getD l default).finWD (digestHalves (h.root l)).1 (digestHalves (h.root l)).2
        (osPtrA h.c b (11 + l)) (finPtrs Sp.fin)) x (osPtrA h.c b 0) (osPtrA h.c b 3) (osPtrA h.c b osIxQposA)
      tabs (gen ^ h.z)
  else
    cvMid l (h.c.levels.getD l default) (h.SAt l) (h.claimAt l) (cur * gen ^ (xs.length - (h.xsAt l).length))
      ((h.Ls.getD l default).midW (digestHalves (h.root l)).1 (digestHalves (h.root l)).2
        (osPtrA h.c b (11 + l)) (midPtrs (Sp.mid l))) x (osPtrA h.c b 7) (osPtrA h.c b 3) (osPtrA h.c b 6)
      (osPtrA h.c b osIxQposA) tabs (gen ^ h.z)

/-- Level `l`'s allocation, dispatches and calls' values. -/
def RCvAt (h : OsHD) (Sp : OsSpD) (b : ℕ) (tabs cur : E) (xs : List E) (l : ℕ) (σ' : Val) : Prop :=
  RAt h b tabs l (osLvDA h.c Sp l).ptr (osLvDA h.c Sp l).ret σ' ∧
    cvOf (osLevel h.c l (h.c.levels.getD l default) (osStAt h.c l)).1 σ' =
      h.cvLv Sp b tabs cur xs l (σ' (.n osRate))

theorem MidW.SameSp.s2 {W' W : MidW} (hW : W'.SameSp W) (lv : OsLv) (S : KeccakState) (cl cl' : E) :
    W'.S2 lv S cl = W.S2 lv S cl' := by
  obtain ⟨erw, ex0, ex1, ehi, en1, ey0, enq, -⟩ := hW
  simp only [MidW.S2, MidW.S1, roundsTr_cap, MidW.msg, erw, ex0, ex1, ehi, en1, ey0, enq]

theorem MidW.SameSp.lam {W' W : MidW} (hW : W'.SameSp W) (lv : OsLv) (S : KeccakState) (cl cl' : E) :
    W'.lam lv S cl = W.lam lv S cl' := by
  simp only [MidW.lam, MidW.SL, MidW.S3, hW.s2 lv S cl cl']

theorem FinWD.SameSp.s2 {W' W : FinWD} (hW : W'.SameSp W) (lv : OsLv) (S : KeccakState) (cl cl' : E) :
    W'.S2 lv S cl = W.S2 lv S cl' := by
  obtain ⟨erw, ela, enq, -⟩ := hW
  simp only [FinWD.S2, FinWD.S1, roundsTr_cap, erw, ela, enq]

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
    obtain ⟨-, hfold, hlog, -, hdepth, hqueries, -, -, -, hsq, -⟩ := F.fin
    have hdep : (h.c.levels.getD h.c.yrLevel default).depth = h.Lf.dp h.logN := by
      rw [hdepth]
      show _ = h.logN - h.Lf.s1.alphas.length + _
      rw [LvAt.s1, roundsSpec_alphas_length, F.gam _ hl, hfold, hlog]
    have hsp := fun rd (hm : OsSpMemA rd h.c Sp) ↦ spFin (G.st _ le_rfl) (G.fin (osPtrA h.c b (11 + h.c.yrLevel)))
      (h.claimAt h.c.yrLevel) hm
    refine (lvFin_gen (p := finPtrs Sp.fin) F.bs F.last F.fin (F.gam _ hl) (F.suf _ hl) F.y0 hq rd0 hl0
      (fun C rd hH ↦ (hHA C rd hH).1.2.2.2) (fun C rd hH ↦ (hsp rd (hHA C rd hH).1.2.2.2).1)
      (fun rd hm ↦ (hsp rd hm).2.2) rfl (fun C rd hH ↦
      finC_of F.hs F.nm hq.ptr hq.tabs F.last hfold hdep hqueries hsq
        hsfx F.lane (F.G _ hl) F.len F.rl (G.st _ le_rfl) (G.fin _) C rd (hHA C rd hH)) fun _ _ h ↦ h.2).mono
      fun σ' ⟨a1, a2, a3, a4⟩ ↦ ⟨a1, a2, ?_, ?_⟩
    · unfold osLvDA; simp only [↓reduceIte]; exact a3
    · rw [← hst, a4, OsHD.cvLv]; simp only [↓reduceIte]
  · have hl' : l < h.c.yrLevel := by omega
    obtain ⟨-, hfold, hcols, hcols1, hdepth, hqueries, -, -, -, hsq, -⟩ := F.mid l hl'
    have hmu : (h.L l).mu h.logN = (h.c.levels.getD l default).logCols := by
      show h.logN - (h.L l).s1.alphas.length = _
      rw [LvAt.s1, roundsSpec_alphas_length, F.gam l hl, hfold]; exact hcols
    have hdep : (h.c.levels.getD l default).depth = (h.L l).dp h.logN := by
      rw [hdepth]; show _ = (h.L l).mu h.logN + _; rw [hmu]
    have hsp := fun rd (hm : OsSpMemA rd h.c Sp) ↦ spMid hl' (G.st l (by omega))
      (G.mid l hl' (osPtrA h.c b (11 + l))) (h.claimAt l) hm
    refine (lvMid_gen (p := midPtrs (Sp.mid l)) F.bs hl' hy (by rw [F.len]; omega) (F.step l hl') (F.ix l hl')
      (F.mid l hl') (F.gam l hl) (F.recF l hl) (F.suf l hl) hq (osHA_izHM fun _ _ h ↦ h.1)
      (fun C rd hH ↦ (hHA C rd hH).1.2.2.2) (fun C rd hH ↦ (hsp rd (hHA C rd hH).1.2.2.2).1) rd0 hl0
      (fun C rd hH ↦ midC_of F.hs F.nm hl' hq.ptr hq.tabs (F.step l hl') hfold hmu hdep hqueries hsq
        hsfx (F.rootN l hl') (F.G l hl) F.len F.rl (F.z0 l hl') (G.st l (by omega)) (G.mid l hl' _) C rd
        (hHA C rd hH)) fun _ _ h ↦ h.2).mono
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
    obtain ⟨-, hfold, hlog, -, hdepth, hqueries, -, -, -, hsq, -⟩ := F.fin
    have hdep : (h.c.levels.getD h.c.yrLevel default).depth = h.Lf.dp h.logN := by
      rw [hdepth]
      show _ = h.logN - h.Lf.s1.alphas.length + _
      rw [LvAt.s1, roundsSpec_alphas_length, F.gam _ hl, hfold, hlog]
    have E := finEqs F.last hfold hdep hqueries hsq (digestHalves (h.root h.c.yrLevel)).1
      (digestHalves (h.root h.c.yrLevel)).2 0 0 (finPtrs Sp.fin)
    refine ⟨?_, fun h0 ↦ absurd rfl h0⟩
    unfold osLvDA; simp only [↓reduceIte]
    rw [G.st _ le_rfl, h.SAt_of le_rfl, (G.fin 0).s2 _ _ 0 0, E.S2]
    exact ((lvAt_words _ h.logN hdep hqueries hsq).1).symm
  · have hl' : l < h.c.yrLevel := by omega
    obtain ⟨-, hfold, hcols, -, hdepth, hqueries, -, -, -, hsq, -⟩ := F.mid l hl'
    have hmu : (h.L l).mu h.logN = (h.c.levels.getD l default).logCols := by
      show h.logN - (h.L l).s1.alphas.length = _
      rw [LvAt.s1, roundsSpec_alphas_length, F.gam l hl, hfold]; exact hcols
    have hdep : (h.c.levels.getD l default).depth = (h.L l).dp h.logN := by
      rw [hdepth]; show _ = (h.L l).mu h.logN + _; rw [hmu]
    have E := midEqs (F.step l hl') hfold hmu hdep hqueries hsq (digestHalves (h.root l)).1
      (digestHalves (h.root l)).2 0 0 (midPtrs (Sp.mid l))
    unfold osLvDA; simp only [hfin, ↓reduceIte]
    rw [G.st l (by omega), h.SAt_of (by omega)]
    refine ⟨?_, fun _ ↦ ?_⟩
    · rw [(G.mid l hl' 0).s2 _ _ 0 0, E.S2]
      exact ((lvAt_words _ h.logN hdep hqueries hsq).1).symm
    · rw [(G.mid l hl' 0).lam _ _ 0 0, E.lam]; rfl

end LvFacts

end
end LeanVM.Guest.Functions.Whir

/-!
# The body at the honest data

`BodyFacts h args xs lane w`: what the body's completeness takes of the honest data `h`: the
levels' facts (`LvFacts`), the closing rounds' and the finish's, the residual chains equal to
`level_residual`'s over the buffers (`OsHD.finRes_eq`), the arguments' values and the rate's
selector. `body_gen`: the body before its return holds under `OsHA` and gives `OsOutA` (`body_of`, the
levels by `LvFacts.levels`, the closing rounds by `tailC_from`, `tail_zero`, the finish by `fin_of`),
its calls' values `OsHD.cvBody` (each level's `cvLv` and the closing rounds' `tailCV` apart).
-/

namespace LeanVM.Guest.Functions.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Guest.Value LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
  Common.KeccakHash
open LeanVM.Protocol.Verifier Iop Common.Parameters
open Common

@[expose] public section

/-- **What the body's completeness takes of the honest data.** -/
structure BodyFacts (h : OsHD) (args xs : List E) (lane : ℕ) (w : WhirEnd) : Prop where
  lv : LvFacts h xs lane w
  tsuf : tailWords h.Lf.fw.pairs <:+ xs
  pl : h.Lf.fw.pairs.length = h.c.yrLog
  finS : FinStatic h.c h.G h.T h.recs
  rrun : ∀ i < h.c.yrLevel, RecRun h i
  ylen : 2 ^ h.c.yrLog = h.c.yrLen
  fold : h.c.yrLen ≤ h.Lf.fw.fold.length
  ffm : osKindOf (foldFinalMsgName h.c.yrLog) = some (.ffm h.c.yrLog)
  res : ∀ l < h.c.yrLevel, finRes h.c h.G h.T h.recs h.li l = osLrRetA h.c h.own l (h.li l)
  slow : ∀ l < h.c.yrLevel, h.lamAt l = (h.recs.getD l default).lam ∧
    finZ h.c h.G h.T h.recs l = osZA h.c h.own l ∧
    finSlow h.c h.G h.T h.recs l = osSlowRetA h.c h.own l (h.lamAt l) (osZA h.c h.own l)
  a2 : args.getD 2 0 = h.claimAt 0
  x0 : (h.xsAt 0).length = xs.length
  r0 : (args.getD 3 0, args.getD 4 0) = digestHalves (h.root 0)
  rate : ∀ l < h.c.levels.length, LvRate (Val.ofArgs args) h.c l (h.c.levels.getD l default)
  sel : ∃ ri < ligNRates, args.getD 0 0 = gen ^ ri ∧ h.c.posTotal.getD ri 0 = osPosTotal h.c

namespace OsHD

variable (h : OsHD)

/-- **`pos_totals`' words** in memory. -/
theorem posTot_load (hHS : HonStatic h.c) {rd : Reader} {b : ℕ} (hm : OsMemA rd h.c b h.own) {r : ℕ}
    (hr : r < ligNRates) : LoadHolds rd (osPtrA h.c b 9) r (gw (h.c.posTotal.getD r 0)) := by
  have h9 := hHS.head (j := 9) (by omega)
  simp only [headSizes, List.getD_cons_succ, List.getD_cons_zero] at h9
  have a := h.load hm (hHS.headLt (j := 9) (by omega)) (by unfold osIxQposA; omega) (e := r) (by rw [h9]; exact hr)
  rwa [ownW_posTot, posTotC, getD_mapRange _ hr] at a

/-- **The body's calls' values** at the honest data and the sponge's pointers: the lane count's two
bounds' (the small exponents `e`, `e'`), the levels' (`cvLv`), the closing rounds' (`tailCV`) and
the finish's (`finCV`), the levels' at the arguments' rate selector. -/
noncomputable def cvBody (Sp : OsSpD) (b : ℕ) (tabs cur : E) (xs args : List E) (e e' : ℕ) : List (List E) :=
  [[gen ^ e, args.getD 8 0], [gen ^ e', args.getD 8 0]] ++
    (List.range h.c.levels.length).flatMap (fun i ↦ h.cvLv Sp b tabs cur xs i (Val.ofArgs args (.n osRate))) ++
    tailCV tabs h.Lf.fw.pairs (h.SAt h.c.levels.length) Sp.fin.tq (h.claimAt h.c.levels.length)
      (cur * gen ^ (xs.length - (h.xsAt h.c.levels.length).length)) Sp.ts ++
    finCV h.c h.G h.T h.recs h.li (osPtrA h.c b 0) (osPtrA h.c b (12 + h.c.yrLevel)) (osPtrA h.c b 10) (osPtrA h.c b 6) (osPtrA h.c b 2) (multilinearEval (h.Lf.fw.fold.take h.c.yrLen) h.T)
      (osPtrA h.c b (15 + h.c.yrLevel))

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
          (multilinearEval (h.Lf.fw.fold.take h.c.yrLen) h.T) h.own (osLvDA h.c Sp) h.z e e' σ' ∧
          cvOf (osBodyA h.c) σ' = h.cvBody Sp b tabs cur xs args e e' ∧
          LoadsIn (OsM h.c b h.own cur tabs xs Sp) (osBodyA h.c) σ' ∧ WinEx (osBodyA h.c) σ' ∧
          (∀ i < h.c.levels.length, cvOf (osLevel h.c i (h.c.levels.getD i default) (osStAt h.c i)).1 σ' =
            h.cvLv Sp b tabs cur xs i (σ' (.n osRate))) ∧
          cvOf (osTail h.c (osLvsEnd h.c)).1 σ' = tailCV tabs h.Lf.fw.pairs (h.SAt h.c.levels.length) Sp.fin.tq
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
      (osPtrA h.c b (12 + h.c.yrLevel)) (osPtrA h.c b 10) (osPtrA h.c b 6) (osPtrA h.c b 2)
      (multilinearEval (h.Lf.fw.fold.take h.c.yrLen) h.T) (osPtrA h.c b (15 + h.c.yrLevel)))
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
    (fun σ hsf hok hrv hp hqp ht htc hcl ↦ (fin_of F.lv.hs F.lv.nm F.finS F.lv.len F.rrun F.ylen F.fold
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
end LeanVM.Guest.Functions.Whir
