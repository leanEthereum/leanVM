module

public import Zkvm.Cost.Price.Extractor.Descent
public import Zkvm.Cost.Extractor.CompiledLift
import Pcs.ToMathlib.Array
public import Zkvm.Verifier.Load
public import Zkvm.FiatShamir.WithHash
public import Zkvm.EndToEnd.Errors
public import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic
public import Zkvm.Cost.Price.Extractor.LinkKit
import Zkvm.Cost.Price.Extractor.LinkTransforms

/-!
# Compiled prices within the models: the descent's parts

`f.price ≤ fooM` (`Price/Extractor/Descent.lean`) for the descent's parts within a level
(`Zkvm/Cost/Extractor/Compiled{Transforms,Descent}.lean`), on domains of at most `2^60` points: the
library's `all`, `foldr`, `getD`, `reverseAux`; `Ŵ` on the domain (`hatDom`, `novelDom`,
`polyDomC`, the final polynomial or high part of at most `64` coefficients); the step up
(`novelInvE`, `msgA`, `upAtFC`); the prefix folds (`foldCA`, `foldStep`, `foldsRev`, rows of at most
`w / 2^k + 1` entries after `k` folds: `size_foldsRev`); the agreement set (`agreeF`); a level's
rounds for any decoder within `pd` at its thresholds (`descRevF_le`).
-/

namespace LeanVM.Ram.Price.Ext

open Cost.Ram Cost.Ram.Price Cost.Ram.Price.Ext

open LeanVM.Ram.Price Cost.Ram.Auto Cost.Ram.Auto.Pcs.Whir.Fast _root_.Pcs.Whir.Fast
  LeanVM.Parameters Common.Parameters
open Cost.Ram.Lang.Rewrite
open Cost.Ram.Lang.Rewrite (ofFnFrom)
open _root_.Pcs.Whir.Sound (AV)

public section

/-! ## Lists -/

theorem sumTo_congr {f g : ℕ → ℕ} : ∀ {n : ℕ}, (∀ i < n, f i = g i) → sumTo f n = sumTo g n
  | 0, _ => rfl
  | n + 1, h => by
    rw [sumTo, sumTo, sumTo_congr fun i hi ↦ h i (by omega), h n (by omega)]

/-- `m` cheap entries, then `n` dear ones. -/
theorem sumTo_ite (a b s m : ℕ) : ∀ n, sumTo (fun i ↦ (if i < m then a else b) + s) (m + n) =
    m * (a + s) + n * (b + s)
  | 0 => by
    rw [Nat.add_zero, sumTo_congr (g := fun _ ↦ a + s) fun i hi ↦ by rw [ite_eq_left hi],
      sumTo_const]
    simp
  | n + 1 => by
    rw [← Nat.add_assoc, sumTo, sumTo_ite a b s m n, ite_eq_right (by omega), Nat.succ_mul]
    omega

/-! ## `Ŵ` on the domain -/

theorem hatDom_le (ht : Array (Array K)) {N : ℕ} (hN : N < 63) (c : ℕ) :
    hatDom.c0.price ht N c ≤ hatDomM N := by
  rw [hatDom.c0.price_eq, hatDomM]
  grw [spanArr_le _ (o := 0) (by omega) N hN]
  link_norm
  link_omega

theorem novelDom_le (ht : Array (Array K)) {N : ℕ} (hN : N < 61) :
    ∀ t, t < 8 → novelDom.c0.price ht N t ≤ novelDomM N t
  | 0, _ => by
    have : 2 ^ N ≤ 2 ^ 61 := Nat.pow_le_pow_right (by omega) (by omega)
    rw [novelDom.c0.price_zero, novelDomM]
    bound_ops
    link_norm
    link_omega
  | t + 1, ht8 => by
    have : 2 ^ N ≤ 2 ^ 61 := Nat.pow_le_pow_right (by omega) (by omega)
    have : 2 ^ (t + 1) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by rw [Nat.pow_succ]; omega
    have ih := novelDom_le ht hN t (by omega)
    rw [novelDom.c0.price_succ, novelDomM, length_ofFnFrom]
    grw [Sharp.ofFnFrom_le (n := 2 ^ (t + 1)) (by omega) _ _
      (fun c ↦ if c < 2 ^ t then 2 * word + case + arrGet else
        2 * word + case + arrGet + 3 * word + arrGet + letIn + ofFn (2 ^ N) (2 * arrGet + kmul))
      (fun c ↦ by
        have := c.isLt
        rw [novelDom.c0.lam0.price_eq]
        by_cases hc : (c : ℕ) < 2 ^ t
        · simp only [hc, ↓reduceIte]
          bound_ops
          link_norm
          link_omega
        · simp only [hc, ↓reduceIte, length_ofFnFrom]
          grw [Sharp.ofFnFrom_le_const (n := 2 ^ N) (c := 2 * arrGet + kmul)
              (by omega) _ _ (fun p ↦ by
            rw [novelDom.c0.lam0.lam0.price_eq]; link_norm; link_omega)]
          bound_ops
          link_norm
          link_omega),
      hatDom_le ht (N := N) (by omega)]
    rw [h2, sumTo_ite]
    bound_ops
    link_norm
    simp only [Nat.mul_add] at *
    link_omega

theorem polyBitsC_le {L : ℕ} (hL : L < 128) :
    polyBits.c0.price L ≤ 2 * (7 * (word + step) + (word + 2 * case + body)) + 2 * call 1 +
      4 * word + 2 * case + body := by
  have h7 := log2Rec_le 7 L (by omega) (by omega)
  have hl : Cost.Ram.Lang.Rewrite.log2Rec L ≤ L := by
    rw [← Cost.Ram.Lang.Rewrite.natLog2]; exact Nat.log2_le_self _
  have hl' : L.log2 ≤ L := Nat.log2_le_self _
  rw [polyBits.c0.price_eq]
  bound_ops
  split <;> link_norm <;> link_omega

theorem sumE_le (l : List E) : List.sum.c1.price l ≤ Cost.Ram.Price.closure 0 + ctor 2 + loop l.length eAdd +
    call 3 + body := by
  rw [List.sum.c1.price_eq]
  grw [foldr_le (c := eAdd) _ _ _ _ (fun x _ y ↦ by
    rw [List.sum.c1.lam0.price_eq]; link_norm; link_omega)]

theorem polyDom_le (ht : Array (Array K)) {N : ℕ} (hN : N < 61) (cs : List E)
    (hL : cs.length ≤ 64) : LeanVM.Ram.Extractor.polyDomC.price ht N cs ≤
      polyDomM N cs.length := by
  have : 2 ^ N ≤ 2 ^ 61 := Nat.pow_le_pow_right (by omega) (by omega)
  have hb := polyBits_le hL
  have : 2 ^ polyBits cs.length ≤ 2 ^ 7 := Nat.pow_le_pow_right (by omega) hb
  rw [LeanVM.Ram.Extractor.polyDomC.price_eq, polyDomM, length_ofFnFrom]
  grw [Sharp.ofFnFrom_le_const (n := 2 ^ N) (c := polyE cs.length) (by omega) _ _ (fun x ↦ by
    rw [LeanVM.Ram.Extractor.polyDomC.lam0.price_eq]
    grw [Sharp.rangeLoop_le (n := cs.length) (by omega), Sharp.map_le (c := loop cs.length 0 +
      2 * word + 2 * arrGet + ctor 2 + Ext.eMul + 2 * letIn) _ _ _ (fun c hc ↦ by
        have hc := List.mem_range.mp hc
        have := Sharp.getD_le cs (i := c) (by omega) 0
        have : c < 2 ^ 64 := by omega
        rw [LeanVM.Ram.Extractor.polyDomC.lam0.lam0.price_eq]
        bound_ops
        link_norm
        link_omega), sumE_le]
    rw [List.length_map, List.length_range]
    bound_by [length_le]
    unfold polyE
    link_norm
    link_omega), novelDom_le ht hN _ (by omega)]
  bound_by [length_le, polyBitsC_le]
  bound_ops
  link_norm
  link_omega

/-! ## The step up -/

/-- The inverse transform's stages on one limb, as `interp` runs them. -/
theorem invStages_le {m : ℕ} (hm : m < 63) (y : Array K) :
    List.range.loop.c0.price m [] + Cost.Ram.Library.listFoldl.price
      (fun b i ↦ Pcs.Extraction.novelInvStage m i b)
      (fun b i ↦ LeanVM.Ram.Extractor.interpC.lam0.price m b i + capture 1) y (List.range m) ≤
      m * step + last + sumTo (fun i ↦ call 3 + novelInvStageM m i + step) m + (case + body) := by
  grw [Sharp.rangeLoop_le (n := m) (by omega),
      Sharp.foldl_le _ _ (fun i ↦ call 3 + novelInvStageM m i) _ _
    fun b i hi ↦ by
      have := novelInvStage_le hm (List.mem_range.mp hi) b
      rw [LeanVM.Ram.Extractor.interpC.lam0.price_eq]
      link_norm
      link_omega]
  rw [sum_map_range]
  omega

theorem novelInvE_le {κ : ℕ} (hκ : κ < 61) (y : Array E) (hy : y.size = 2 ^ κ) :
    Auto.Pcs.Whir.Sound.novelInvE.c0.price κ y ≤ novelInvEM κ := by
  have : 2 ^ κ ≤ 2 ^ 61 := Nat.pow_le_pow_right (by omega) (by omega)
  rw [Auto.Pcs.Whir.Sound.novelInvE.c0.price_eq, novelInvEM, novelInvM, length_ofFnFrom]
  simp only [List.length_map, Array.length_toList, hy]
  grw [Sharp.map_le (c := Cost.Ram.Price.field) _ _ _ (fun x _ ↦ by
      rw [Auto.Pcs.Whir.Sound.novelInvE.c0.lam0.price_eq]; link_norm; link_omega),
    Sharp.map_le (c := Cost.Ram.Price.field) _ _ _ (fun x _ ↦ by
      rw [Auto.Pcs.Whir.Sound.novelInvE.c0.lam1.price_eq]; link_norm; link_omega),
    Sharp.ofFnFrom_le_const (n := 2 ^ κ) (c := 2 * arrGet + ctor 2) (by omega) _ _ (fun j ↦ by
      rw [Auto.Pcs.Whir.Sound.novelInvE.c0.lam2.price_eq]; link_norm; link_omega)]
  have h0 := invStages_le (m := κ) (by omega) (Pcs.Whir.Sound.limbArr 0 y)
  have h1 := invStages_le (m := κ) (by omega) (Pcs.Whir.Sound.limbArr 1 y)
  simp only [Array.length_toList, hy]
  bound_ops
  unfold loopF mapArr
  link_norm
  link_omega

theorem msgA_le {κ κ' m : ℕ} (hκ : κ < 61) (hκ' : κ' < 61) (hm : m < 61) (VA' : AV) :
    Auto.Pcs.Whir.Sound.msgA.c0.price κ κ' m VA' ≤ msgAM κ κ' m := by
  have : 2 ^ κ ≤ 2 ^ 61 := Nat.pow_le_pow_right (by omega) (by omega)
  have : 2 ^ κ' ≤ 2 ^ 61 := Nat.pow_le_pow_right (by omega) (by omega)
  have : 2 ^ m ≤ 2 ^ 61 := Nat.pow_le_pow_right (by omega) (by omega)
  rw [Auto.Pcs.Whir.Sound.msgA.c0.price_eq, msgAM, length_ofFnFrom, length_ofFnFrom]
  grw [Sharp.ofFnFrom_le_const (n := 2 ^ m)
      (c := call 2 + ofFn (2 ^ κ') (2 * arrGet + word) + call 2 +
      novelInvEM κ') (by omega) _ _ (fun u ↦ by
        rw [Auto.Pcs.Whir.Sound.msgA.c0.lam0.price_eq, length_ofFnFrom]
        grw [Sharp.ofFnFrom_le_const (n := 2 ^ κ') (c := 2 * arrGet + word)
            (by omega) _ _ (fun v ↦ by
          rw [Auto.Pcs.Whir.Sound.msgA.c0.lam0.lam0.price_eq]; link_norm; link_omega),
          novelInvE_le hκ' _ (by simp)]
        bound_ops
        link_norm
        link_omega),
    Sharp.ofFnFrom_le_const (n := 2 ^ κ) (c := 4 * word + 2 * arrGet) (by omega) _ _ (fun j ↦ by
      have := j.isLt
      have := Nat.mod_le (j : ℕ) (2 ^ m)
      have := Nat.div_le_self (j : ℕ) (2 ^ m)
      rw [Auto.Pcs.Whir.Sound.msgA.c0.lam1.price_eq]
      bound_ops
      link_norm
      link_omega)]
  bound_ops
  link_norm
  link_omega

theorem size_msgA (κ κ' m : ℕ) (VA' : AV) :
    (Pcs.Whir.Sound.msgA κ κ' m VA').size = 2 ^ κ := by
  simp [Pcs.Whir.Sound.msgA]

/-- **The step up** a level, the high part of `L ≤ 64` coefficients. -/
theorem upAtF_le (ht : Array (Array K)) {κ κ' m R : ℕ} (hκ : κ + R < 61) (hκ' : κ' < 61)
    (hm : m < 61) (VA' : AV) (high : List E) (hL : high.length ≤ 64) :
    LeanVM.Ram.Extractor.upAtFC.price ht κ κ' m R VA' high ≤ upAtFM κ κ' m R high.length := by
  have : 2 ^ (κ + R) ≤ 2 ^ 61 := Nat.pow_le_pow_right (by omega) (by omega)
  rw [LeanVM.Ram.Extractor.upAtFC.price_eq, upAtFM, length_ofFnFrom]
  simp only [List.length_map, Array.length_toList, size_msgA]
  grw [Sharp.map_le (c := Cost.Ram.Price.field) _ _ _ (fun x _ ↦ by
      rw [LeanVM.Ram.Extractor.upAtFC.lam0.price_eq]; link_norm; link_omega),
    Sharp.map_le (c := Cost.Ram.Price.field) _ _ _ (fun x _ ↦ by
      rw [LeanVM.Ram.Extractor.upAtFC.lam1.price_eq]; link_norm; link_omega),
    Sharp.ofFnFrom_le_const (n := 2 ^ (κ + R)) (c := upE) (by omega) _ _ (fun x ↦ by
      rw [LeanVM.Ram.Extractor.upAtFC.lam2.price_eq]
      bound_ops
      unfold upE
      link_norm
      link_omega),
    msgA_le (by omega) hκ' hm, nttTwiddlesF_le ht (N := κ + R) (κ := κ) (by omega) (by omega),
    hatDom_le ht (N := κ + R) (by omega), polyDom_le ht (N := κ + R) (by omega) high hL]
  bound_by [ntt_le (κ := κ) (R := R) (hN := by omega)]
  simp only [Array.length_toList, size_msgA]
  bound_ops
  unfold mapArr
  link_norm
  link_omega

/-! ## Folds and agreement -/

open _root_.Pcs.Whir.Sound (foldCA) in
theorem foldCA_le (y : E) (r : Pcs.Verifier.FoldRound) (o : Array E)
    (ho : o.size < 2 ^ 62) :
    Auto.Pcs.Whir.Sound.foldCA.c0.price y r o ≤ foldCAM ((o.size + 1) / 2) := by
  rw [Auto.Pcs.Whir.Sound.foldCA.c0.price_eq, foldCAM, length_ofFnFrom]
  grw [Sharp.ofFnFrom_le_const (n := (o.size + 1) / 2) (c := 2 * arrGet + 3 * word + Ext.eMul + Ext.eAdd +
    3 * letIn) (by omega) _ _ (fun k ↦ by
      have := k.isLt
      rw [Auto.Pcs.Whir.Sound.foldCA.c0.lam0.price_eq]
      bound_ops
      link_norm
      link_omega)]
  bound_ops
  link_norm
  link_omega

theorem foldCAM_mono {h h' : ℕ} (hh : h ≤ h') : foldCAM h ≤ foldCAM h' := by
  unfold foldCAM
  have := ofFn_mono (c := 2 * arrGet + 3 * word + Ext.eMul + Ext.eAdd + 3 * letIn) hh le_rfl
  omega

theorem foldStep_le {n w : ℕ} (hn : n < 2 ^ 62) (r : Pcs.Verifier.FoldRound) (QA : AV)
    (hw : ∀ x, (QA.getD x #[]).size ≤ w) (hw' : w < 2 ^ 62) :
    foldStep.c0.price n r QA ≤ foldStepM n ((w + 1) / 2) := by
  rw [foldStep.c0.price_eq, foldStepM, length_ofFnFrom]
  grw [Sharp.ofFnFrom_le_const (n := n)
      (c := arrGet + call 3 + word + ctor 2 + foldCAM ((w + 1) / 2))
    (by omega) _ _ (fun x ↦ by
      have := x.isLt
      have h1 := hw x
      have := (foldCA_le (Pcs.Whir.Sound.ptE x) r (QA.getD x #[]) (by omega)).trans
        (foldCAM_mono (Nat.div_le_div_right (c := 2)
          (show (QA.getD x #[]).size + 1 ≤ w + 1 by omega)))
      rw [foldStep.c0.lam0.price_eq]
      bound_ops
      link_norm
      link_omega)]
  link_norm
  link_omega

theorem foldStepM_mono {n h h' : ℕ} (hh : h ≤ h') : foldStepM n h ≤ foldStepM n h' := by
  unfold foldStepM
  have := ofFn_mono (n := n) (c := arrGet + call 3 + word + ctor 2 + foldCAM h)
    (c' := arrGet + call 3 + word + ctor 2 + foldCAM h') le_rfl
    (Nat.add_le_add_left (foldCAM_mono hh) _)
  omega

/-- The prefix folds' rows: after `k` folds at most `w / 2^k + 1` entries. -/
theorem size_foldsRev {n w : ℕ} (OA : AV) (hOA : ∀ x, (OA.getD x #[]).size ≤ w) :
    ∀ (rs : List Pcs.Verifier.FoldRound) (x : ℕ),
      (((foldsRev n OA rs).headD #[]).getD x #[]).size ≤ w / 2 ^ rs.length + 1
  | [], x => by
    simp only [foldsRev, List.headD_cons, List.length_nil, pow_zero, Nat.div_one]
    rcases lt_or_ge x n with hx | hx
    · rw [Array.getD_ofFn _ hx]; exact (hOA x).trans (Nat.le_add_right _ _)
    · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by simpa using hx)]; simp
  | r :: rs, x => by
    have ih := size_foldsRev (n := n) OA hOA rs
    rw [foldsRev]
    simp only [List.headD_cons, foldStep, List.length_cons]
    rcases lt_or_ge x n with hx | hx
    · rw [Array.getD_ofFn _ hx]
      simp only [Pcs.Whir.Sound.foldCA, Array.size_ofFn]
      have := ih x
      have e : w / 2 ^ (rs.length + 1) = w / 2 ^ rs.length / 2 := by
        rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
      omega
    · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by simpa using hx)]; simp

theorem foldsRev_le {n w : ℕ} (hn : n < 2 ^ 62) (OA : AV) (hOA : ∀ x, (OA.getD x #[]).size ≤ w)
    (hw : w < 2 ^ 61) : ∀ rs : List Pcs.Verifier.FoldRound,
      foldsRev.c0.price n OA rs ≤ foldsRevM n w rs.length
  | [] => by
    rw [foldsRev.c0.price_nil, List.length_nil, foldsRevM, length_ofFnFrom]
    grw [Sharp.ofFnFrom_le_const (n := n) (c := arrGet) (by omega) _ _ (fun x ↦ by
      rw [foldsRev.c0.lam0.price_eq]; link_norm; link_omega)]
    link_norm
    link_omega
  | r :: rs => by
    have ih := foldsRev_le hn OA hOA hw rs
    have hs := size_foldsRev (n := n) OA hOA rs
    have : w / 2 ^ rs.length ≤ w := Nat.div_le_self _ _
    have hst := (foldStep_le (n := n) (w := w / 2 ^ rs.length + 1) hn r _ hs (by omega)).trans
      (foldStepM_mono (n := n) (h := (w / 2 ^ rs.length + 1 + 1) / 2)
        (h' := (w / 2 ^ rs.length + 2) / 2) (by omega))
    rw [foldsRev.c0.price_cons, List.length_cons, foldsRevM]
    generalize foldsRev n OA rs = Ps at *
    cases Ps <;> (dsimp only; link_norm; link_omega)

theorem agreeF_le {n m : ℕ} (hn : n < 2 ^ 62) (hm : m < 62) (VA P : AV) :
    agreeF.c0.price n m VA P ≤ agreeFM n m := by
  have : 2 ^ m ≤ 2 ^ 62 := Nat.pow_le_pow_right (by omega) (by omega)
  rw [agreeF.c0.price_eq, agreeFM]
  grw [finRangeFrom_le (n := n) (by omega) _ 0 (Nat.sub_zero _),
    filter_le (c := 2 * arrOfList 0 + 2 * arrGet + 2 * letIn + 2 * word +
      2 * call 2 + Cost.Ram.Price.closure 3 + loop (2 ^ m) 0 + loop (2 ^ m) (2 * arrGet + eEq + 2 * letIn)) _ _ _
      (fun x _ ↦ by
    rw [agreeF.c0.lam0.price_eq]
    grw [finRangeFrom_le (n := 2 ^ m) (by omega) _ 0 (Nat.sub_zero _),
      all_le (c := 2 * arrGet + eEq + 2 * letIn) _ _ _ (fun k _ ↦ by
        rw [agreeF.c0.lam0.lam0.price_eq]
        split <;> link_norm <;> link_omega)]
    rw [List.length_finRange]
    bound_ops
    link_norm
    link_omega)]
  rw [List.length_finRange]
  link_norm
  link_omega

theorem length_agreeF (n m : ℕ) (VA P : AV) : (agreeF n m VA P).length ≤ n :=
  (List.length_filter_le _ _).trans_eq (List.length_finRange)

/-- **A level's rounds**, the decoder at most `pd` lanes' index wherever its threshold holds. -/
theorem descRevF_le (dec : Decoder) (pdec : (n : ℕ) → ℕ → ℕ → AV → List (Fin n) → ℕ)
    (pd : ℕ → ℕ) {n d A ℓ : ℕ} (hn : n < 2 ^ 62) (hA : A < 2 ^ 62) (hℓ : ℓ < 2 ^ 62)
    (hp : ∀ j QA (cols : List (Fin n)), j < 61 → 1 ≤ ℓ → A - (ℓ - 1) ≤ cols.length →
      cols.length ≤ n → pdec n d j QA cols ≤ pd j) :
    ∀ k (Ps : List AV) m VA, Ps.length = k + 1 → k ≤ ℓ → m + k < 61 →
      descRevF.c0.price dec pdec n d A ℓ Ps m VA ≤ descRevFM pd n k m
  | 0, [P], m, VA, _, _, _ => by
    rw [descRevF.c0.price_cons, descRevFM]
    dsimp only
    link_norm
    link_omega
  | k + 1, P :: QA :: tl, m, VA, hl, hkl, hmk => by
    simp only [List.length_cons] at hl
    have hl' := length_agreeF n m VA P
    have := length_le tl (by omega)
    have := length_le (agreeF n m VA P) (by omega)
    have := agreeF_le (m := m) hn (by omega) VA P
    rw [descRevF.c0.price_cons, descRevFM]
    dsimp only
    bound_ops
    split
    · have := hp m QA (agreeF n m VA P) (by omega) (by omega) (by omega) hl'
      generalize dec n d m QA (agreeF n m VA P) = o
      cases o with
      | none => dsimp only; link_norm; link_omega
      | some V =>
        have := descRevF_le dec pdec pd hn hA hℓ hp k (QA :: tl) (m + 1) V
          (by simp only [List.length_cons]; omega) (by omega) (by omega)
        simp only [List.length_cons, show tl.length + 1 < tl.length + 1 + 1 by omega, ↓reduceIte]
        link_norm
        link_omega
    · link_norm
      link_omega

/-! ## The level's shape -/

end

end LeanVM.Ram.Price.Ext
