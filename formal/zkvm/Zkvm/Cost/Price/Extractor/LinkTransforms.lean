module

public import Zkvm.Cost.Extractor.CompiledTransforms
public import Zkvm.Cost.Price.Extractor.LinkKit
public import Zkvm.Cost.Price.Extractor.Transforms
public import Zkvm.Verifier.Load
public import Zkvm.FiatShamir.WithHash
public import Zkvm.EndToEnd.Errors
public import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic

/-!
# Compiled prices within the models: the transforms

`f.price ≤ fooM` (`Price/Extractor/Transforms.lean`) for the compiled transforms
(`Zkvm/Cost/Extractor/CompiledTransforms.lean`): the tables (`hatTableC`, `derivConstsC`), the forward
transform (`spanArr`, `nttTwiddlesF`, `nttStage`, `ntt`, `evalOnC`), the inverse (`subspacePoly`,
`novelTwiddles`, `novelInvStage`, `interpC`), the product (`mulOn`), the derivative
(`novelDerivC`) and the product tree (`locLeaves`, `locLevel`, `locTree`, `locatorC`), on
transforms of at most `2^62` points. Each by its recurrence: a primitive at `word`
(`bound_ops`), a callee at its model (`bound_by`), a loop's elements at the model's (`grw` with
the kit's loop bounds).
-/

namespace LeanVM.Ram.Price.Ext

open LeanVM.Ram.Price LeanVM.Ram.Auto LeanVM.Protocol.Whir.Fast LeanVM.Parameters
open LeanVM.Ram.Lang (PrimitiveOperation)
open LeanVM.Ram.Lang.Rewrite (ofFnFrom)

public section

/-! ## `K`'s inverse -/

theorem powTwoPow_le (a : K) {k : ℕ} (hk : k < 2 ^ 64) :
    BF64.powTwoPow.c0.price a k ≤ 400 * k + 100 := by
  induction k generalizing a with
  | zero => rw [BF64.powTwoPow.c0.price_eq]; bound_ops; link_norm; simp; link_omega
  | succ k ih =>
    have := ih (a * a) (by link_omega)
    rw [BF64.powTwoPow.c0.price_eq]
    simp only [show k < k + 1 by link_omega, ↓reduceIte]
    bound_ops
    link_norm
    link_omega

/-- **Itoh-Tsujii's inverse** within the model's `72` rounds. -/
theorem invItohTsujii_le (a : K) : BF64.invItohTsujii.c0.price a ≤ kInv := by
  rw [BF64.invItohTsujii.c0.price_eq]
  bound_by [powTwoPow_le]
  split <;> link_norm <;> link_omega

/-! ## The tables -/

theorem vanRow_le : ∀ c, c < 64 → LeanVM.Prover.vanRow.c0.price c ≤ vanRowM c
  | 0, _ => by
    rw [LeanVM.Prover.vanRow.c0.price_zero, vanRowM, length_ofFnFrom]
    grw [Sharp.ofFnFrom_le_const (n := 64) (c := 2 * word) (by link_omega) _ _ fun m ↦ by
      have := m.isLt
      have : 2 ^ (m : ℕ) < 2 ^ 64 := Nat.pow_lt_pow_right (by link_omega) m.isLt
      rw [LeanVM.Prover.vanRow.c0.lam0.price_eq]
      bound_ops
      link_norm
      link_omega]
    bound_ops
    link_norm
    link_omega
  | c + 1, hc => by
    have ih := vanRow_le c (by link_omega)
    rw [LeanVM.Prover.vanRow.c0.price_succ, vanRowM, List.length_map, Array.length_toList,
      LeanVM.Prover.Enc.size_vanRow]
    grw [Sharp.map_le (c := 2 * kmul + word) _ _ _ (fun v _ ↦ by
      rw [LeanVM.Prover.vanRow.c0.lam1.price_eq]; link_norm; link_omega), ih]
    rw [Array.length_toList, LeanVM.Prover.Enc.size_vanRow]
    bound_ops
    link_norm
    link_omega

theorem hatRow_le {c : ℕ} (hc : c < 64) : LeanVM.Prover.hatRow.c0.price c + call 1 ≤
    hatRowM c := by
  rw [LeanVM.Prover.hatRow.c0.price_eq, hatRowM, List.length_map, Array.length_toList,
    LeanVM.Prover.Enc.size_vanRow]
  grw [Sharp.map_le (c := kmul) _ _ _ (fun v _ ↦ by
    rw [LeanVM.Prover.hatRow.c0.lam0.price_eq]; link_norm; link_omega), vanRow_le c hc,
    invItohTsujii_le]
  rw [Array.length_toList, LeanVM.Prover.Enc.size_vanRow]
  link_norm
  link_omega

/-- **The table `Ŵ_c(e_m)`**, built once. -/
theorem hatTable_le : LeanVM.Ram.Extractor.hatTableC.price ≤ hatTableM := by
  rw [LeanVM.Ram.Extractor.hatTableC.price_eq, hatTableM, length_ofFnFrom]
  grw [Sharp.ofFnFrom_le (n := 64) (by link_omega) _ _ (fun c ↦ call 1 + hatRowM c) fun c ↦ by
    have := hatRow_le c.isLt
    rw [LeanVM.Ram.Extractor.hatTableC.lam0.price_eq]
    link_norm
    link_omega]
  unfold ofFnF loopF
  link_norm
  link_omega

theorem prefixProd_le (r : Array K) : ∀ l, l < 64 → prefixProd.c0.price r l ≤ prefixProdM l
  | 0, _ => by rw [prefixProd.c0.price_zero, prefixProdM]; bound_ops; link_norm; link_omega
  | l + 1, hl => by
    have := prefixProd_le r l (by link_omega)
    rw [prefixProd.c0.price_succ, prefixProdM]
    bound_ops
    link_norm
    link_omega

/-- **The constants `c_b`** of the derivative, built once. -/
theorem derivConsts_le : LeanVM.Ram.Extractor.derivConstsC.price ≤ derivConstsM := by
  have hv : vanRoots.c0.price ≤ vanRootsM := by
    rw [vanRoots.c0.price_eq, vanRootsM, length_ofFnFrom]
    grw [Sharp.ofFnFrom_le (n := 64) (by link_omega) _ _
        (fun l ↦ call 1 + vanRowM l + arrGet) fun l ↦ by
      have := vanRow_le l l.isLt
      rw [vanRoots.c0.lam0.price_eq]
      link_norm
      link_omega]
    unfold ofFnF loopF
    link_norm
    link_omega
  rw [LeanVM.Ram.Extractor.derivConstsC.price_eq, derivConstsM, length_ofFnFrom]
  grw [Sharp.ofFnFrom_le (n := 64) (by link_omega) _ _
    (fun b ↦ call 2 + prefixProdM b + arrGet + kInv + kmul) fun b ↦ by
      have := prefixProd_le vanRoots b b.isLt
      have := invItohTsujii_le (vanRoots.getD b 0)
      rw [LeanVM.Ram.Extractor.derivConstsC.lam0.price_eq]
      link_norm
      link_omega, hv]
  unfold ofFnF loopF
  link_norm
  link_omega

/-! ## The forward transform -/

theorem spanArr_le (row : Array K) {o : ℕ} (ho : o < 2 ^ 63) :
    ∀ N, N < 63 → spanArr.c0.price row o N ≤ spanArrM N
  | 0, _ => by
    rw [spanArr.c0.price_zero, spanArrM]
    bound_ops
    link_norm
    link_omega
  | N + 1, hN => by
    have ih := spanArr_le row ho N (by link_omega)
    have : 2 ^ (N + 1) ≤ 2 ^ 62 := Nat.pow_le_pow_right (by link_omega) (by link_omega)
    rw [spanArr.c0.price_succ, spanArrM, length_ofFnFrom]
    grw [Sharp.ofFnFrom_le_const (n := 2 ^ (N + 1)) (c := spanE) (by link_omega) _ _ (fun p ↦ by
      have := p.isLt
      rw [spanArr.c0.lam0.price_eq]
      bound_ops
      unfold spanE
      split <;> link_norm <;> link_omega), ih]
    bound_ops
    link_norm
    link_omega

theorem nttTwiddlesF_le (ht : Array (Array K)) {N κ : ℕ} (hN : N < 63) (hκ : κ ≤ N) :
    nttTwiddlesF.c0.price ht N κ ≤ nttTwiddlesFM N κ := by
  rw [nttTwiddlesF.c0.price_eq, nttTwiddlesFM, length_ofFnFrom]
  grw [Sharp.ofFnFrom_le (n := κ) (by link_omega) _ _
    (fun i ↦ arrGet + 3 * word + call 3 + spanArrM (N - (i + 1))) fun i ↦ by
      have := i.isLt
      have := spanArr_le (ht.getD i #[]) (o := i + 1) (by link_omega) (N - (i + 1)) (by link_omega)
      rw [nttTwiddlesF.c0.lam0.price_eq]
      bound_ops
      link_norm
      link_omega]
  unfold ofFnF loopF
  link_norm
  link_omega

theorem nttStage_le {N i : ℕ} (hN : N < 63) (hi : i < N) (tw a : Array K) :
    LeanVM.Prover.nttStage.c0.price N i tw a ≤ nttStageM N := by
  have hp : 2 ^ (i + 1) ≤ 2 ^ 62 := Nat.pow_le_pow_right (by link_omega) (by link_omega)
  have hP : 2 ^ N ≤ 2 ^ 62 := Nat.pow_le_pow_right (by link_omega) (by link_omega)
  have hpi : 2 ^ (i + 1) = 2 * 2 ^ i := Nat.pow_succ'
  have h2 := two_pow_pred N
  rw [LeanVM.Prover.nttStage.c0.price_eq, LeanVM.Prover.nttStage.nttStageAt.c0.price_eq,
    nttStageM, length_ofFnFrom, length_ofFnFrom]
  grw [Sharp.ofFnFrom_le_const (n := 2 ^ (N - 1)) (c := halfE) (by link_omega) _ _ (fun q ↦ by
      have := q.isLt
      have h1 := Nat.div_le_self (↑q) (2 ^ i)
      have h3 := Nat.mod_le (↑q) (2 ^ i)
      have h4 : (q : ℕ) / 2 ^ i * 2 ^ (i + 1) ≤ 2 * (q : ℕ) := by
        rw [hpi, Nat.mul_left_comm]
        exact Nat.mul_le_mul_left 2 (Nat.div_mul_le_self _ _)
      rw [LeanVM.Prover.nttStage.nttStageAt.c0.lam0.price_eq]
      bound_ops
      unfold halfE
      link_norm
      link_omega),
    Sharp.ofFnFrom_le_const (n := 2 ^ N) (c := mainE) (by link_omega) _ _ (fun p ↦ by
      have := p.isLt
      have h1 := Nat.div_le_self (↑p) (2 ^ (i + 1))
      have h3 := Nat.mod_le (↑p) (2 ^ (i + 1))
      have h5 := Nat.mod_le (↑p % 2 ^ (i + 1)) (2 ^ i)
      have h4 := Nat.div_mul_le_self (↑p) (2 ^ (i + 1))
      have h6 : (p : ℕ) / 2 ^ (i + 1) * 2 ^ i ≤ (p : ℕ) / 2 ^ (i + 1) * 2 ^ (i + 1) :=
        Nat.mul_le_mul_left _ (by link_omega)
      rw [LeanVM.Prover.nttStage.nttStageAt.c0.lam1.price_eq]
      bound_ops
      unfold mainE
      split <;> link_norm <;> link_omega)]
  bound_ops
  link_norm
  link_omega

theorem nttGo_le (tws : Array (Array K)) {κ R : ℕ} (hN : κ + R < 63) :
    ∀ k, k ≤ κ → ∀ a, LeanVM.Prover.ntt.go.c0.price tws κ R k a ≤ nttGoM (κ + R) k
  | 0, _, a => by
    rw [LeanVM.Prover.ntt.go.c0.price_zero, nttGoM]; bound_ops; link_norm; link_omega
  | k + 1, hk, a => by
    rw [LeanVM.Prover.ntt.go.c0.price_succ, nttGoM]
    bound_by [nttGo_le tws hN k (by link_omega),
      nttStage_le (N := κ + R) (i := k) hN (by link_omega)]
    bound_ops
    link_norm
    link_omega

theorem ntt_le (tws : Array (Array K)) {κ R : ℕ} (hN : κ + R < 63) (msg : Array K) :
    LeanVM.Prover.ntt.c0.price tws κ R msg ≤ nttM κ R := by
  have hP : 2 ^ (κ + R) ≤ 2 ^ 62 := Nat.pow_le_pow_right (by link_omega) (by link_omega)
  rw [LeanVM.Prover.ntt.c0.price_eq, nttM, length_ofFnFrom]
  grw [Sharp.ofFnFrom_le_const (n := 2 ^ (κ + R)) (c := 2 * word + arrGet)
      (by link_omega) _ _ (fun p ↦ by
    have := p.isLt
    have := Nat.mod_le (↑p) (2 ^ κ)
    have : 2 ^ κ ≤ 2 ^ 62 := Nat.pow_le_pow_right (by link_omega) (by link_omega)
    rw [LeanVM.Prover.ntt.c0.lam0.price_eq]
    bound_ops
    link_norm
    link_omega), nttGo_le tws hN κ le_rfl]
  bound_ops
  link_norm
  link_omega

/-- **The forward transform** on `2^(m+R)` points. -/
theorem evalOn_le (ht : Array (Array K)) {m R : ℕ} (hN : m + R < 63) (c : Array K) :
    LeanVM.Ram.Extractor.evalOnC.price ht m R c ≤ evalOnM m R := by
  rw [LeanVM.Ram.Extractor.evalOnC.price_eq, evalOnM]
  grw [nttTwiddlesF_le ht hN (by link_omega), ntt_le _ hN]
  bound_ops
  link_norm
  link_omega

/-! ## The inverse transform -/

theorem prodRange_le (a : K) : ∀ n, n < 2 ^ 63 →
    LeanVM.Ram.Lang.Rewrite.prodRange.c0.price (fun v ↦ a + K.ofBits v)
      (fun v ↦ LeanVM.Extraction.subspacePoly.c0.lam0.price a v + capture 1) n ≤ prodRangeM n
  | 0, _ => by
    rw [LeanVM.Ram.Lang.Rewrite.prodRange.c0.price_zero, prodRangeM]
    bound_ops; link_norm; link_omega
  | n + 1, hn => by
    have := prodRange_le a n (by link_omega)
    rw [LeanVM.Ram.Lang.Rewrite.prodRange.c0.price_succ, prodRangeM,
      LeanVM.Extraction.subspacePoly.c0.lam0.price_eq]
    bound_ops
    link_norm
    link_omega

theorem subspacePoly_le {i : ℕ} (hi : i < 63) (a : K) :
    LeanVM.Extraction.subspacePoly.c0.price i a ≤ subspacePolyM i := by
  have : 2 ^ i ≤ 2 ^ 62 := Nat.pow_le_pow_right (by link_omega) (by link_omega)
  rw [LeanVM.Extraction.subspacePoly.c0.price_eq, subspacePolyM]
  grw [prodRange_le a (2 ^ i) (by link_omega)]
  bound_ops
  link_norm
  link_omega

theorem novelTwiddles_le {m i : ℕ} (hm : m < 63) (hi : i < m) :
    LeanVM.Extraction.novelTwiddles.c0.price m i ≤ novelTwiddlesM m i := by
  have h1 : 2 ^ (i + 1) ≤ 2 ^ 62 := Nat.pow_le_pow_right (by link_omega) (by link_omega)
  have h2 : 2 ^ (m - (i + 1)) ≤ 2 ^ 62 := Nat.pow_le_pow_right (by link_omega) (by link_omega)
  rw [LeanVM.Extraction.novelTwiddles.c0.price_eq, novelTwiddlesM, length_ofFnFrom]
  grw [Sharp.ofFnFrom_le_const (n := 2 ^ (m - (i + 1))) (c := twE i) (by link_omega) _ _ (fun w ↦ by
    have hw : (w : ℕ) * 2 ^ (i + 1) < 2 ^ 62 := by
      calc (w : ℕ) * 2 ^ (i + 1) < 2 ^ (m - (i + 1)) * 2 ^ (i + 1) :=
            Nat.mul_lt_mul_of_pos_right w.isLt (by positivity)
        _ = 2 ^ m := by rw [← Nat.pow_add]; congr 1; link_omega
        _ ≤ 2 ^ 62 := Nat.pow_le_pow_right (by link_omega) (by link_omega)
    rw [LeanVM.Extraction.novelTwiddles.c0.lam0.price_eq]
    bound_by [subspacePoly_le (i := i) (by link_omega)]
    bound_ops
    unfold twE
    link_norm
    link_omega), subspacePoly_le (i := i) (by link_omega), invItohTsujii_le]
  bound_ops
  link_norm
  link_omega

theorem novelInvStage_le {m i : ℕ} (hm : m < 63) (hi : i < m) (b : Array K) :
    LeanVM.Extraction.novelInvStage.c0.price m i b ≤ novelInvStageM m i := by
  have h1 : 2 ^ (i + 1) ≤ 2 ^ 62 := Nat.pow_le_pow_right (by link_omega) (by link_omega)
  have h2 : 2 ^ m ≤ 2 ^ 62 := Nat.pow_le_pow_right (by link_omega) (by link_omega)
  have h3 : 2 ^ i ≤ 2 ^ 62 := Nat.pow_le_pow_right (by link_omega) (by link_omega)
  rw [LeanVM.Extraction.novelInvStage.c0.price_eq, novelInvStageM, length_ofFnFrom]
  grw [Sharp.ofFnFrom_le_const (n := 2 ^ m) (c := invE) (by link_omega) _ _ (fun p ↦ by
    have := p.isLt
    have := Nat.div_le_self (↑p) (2 ^ (i + 1))
    rw [LeanVM.Extraction.novelInvStage.c0.lam0.price_eq, Nat.testBit.c0.price_eq]
    have := Nat.shiftRight_le (↑p) i
    have : 1 &&& ↑p >>> i ≤ 1 := Nat.and_le_left
    bound_ops
    unfold invE
    split <;> link_norm <;> link_omega), novelTwiddles_le hm hi]
  bound_ops
  link_norm
  link_omega

/-- **The inverse transform** on `2^m` points. -/
theorem interp_le {m : ℕ} (hm : m < 63) (y : Array K) :
    LeanVM.Ram.Extractor.interpC.price m y ≤ interpM m := by
  rw [LeanVM.Ram.Extractor.interpC.price_eq, interpM, novelInvM]
  grw [Sharp.rangeLoop_le (n := m) (by link_omega),
    Sharp.foldl_le _ _ (fun i ↦ call 3 + novelInvStageM m i) _ _
    fun b i hi ↦ by
      have := novelInvStage_le hm (List.mem_range.mp hi) b
      rw [LeanVM.Ram.Extractor.interpC.lam0.price_eq]
      link_norm
      link_omega]
  rw [sum_map_range]
  unfold loopF
  link_norm
  link_omega

/-! ## Products, the derivative, the product tree -/

/-- **A product through the transform** on `2^k` points. -/
theorem mulOn_le (ht : Array (Array K)) {k : ℕ} (hk : k < 63) (a b : Array K) :
    mulOn.c0.price ht k a b ≤ mulOnM k := by
  have : 2 ^ k ≤ 2 ^ 62 := Nat.pow_le_pow_right (by link_omega) (by link_omega)
  rw [mulOn.c0.price_eq, mulOnM, length_ofFnFrom]
  grw [Sharp.ofFnFrom_le_const (n := 2 ^ k) (c := 2 * arrGet + kmul) (by link_omega) _ _ (fun v ↦ by
    rw [mulOn.c0.lam0.price_eq]; link_norm; link_omega), nttTwiddlesF_le ht (N := k) (κ := k)
    (by link_omega) le_rfl, interp_le hk]
  bound_by [ntt_le (κ := k) (R := 0) (hN := by link_omega)]
  bound_ops
  link_norm
  link_omega

/-- **The derivative** of `2^m` coefficients. -/
theorem novelDeriv_le (dc : Array K) {m : ℕ} (hm : m < 63) (h : Array K) :
    LeanVM.Ram.Extractor.novelDerivC.price dc m h ≤ novelDerivM m := by
  have : 2 ^ m ≤ 2 ^ 62 := Nat.pow_le_pow_right (by link_omega) (by link_omega)
  rw [LeanVM.Ram.Extractor.novelDerivC.price_eq, novelDerivM, length_ofFnFrom]
  grw [Sharp.ofFnFrom_le_const (n := 2 ^ m) (c := range m + loop m derivE)
      (by link_omega) _ _ (fun k ↦ by
    have := k.isLt
    rw [LeanVM.Ram.Extractor.novelDerivC.lam0.price_eq]
    grw [Sharp.rangeLoop_le (n := m) (by link_omega),
      Sharp.foldl_le _ _ (fun _ ↦ derivE) _ _ fun acc b hb ↦ by
      have hb := List.mem_range.mp hb
      have : 2 ^ b ≤ 2 ^ 62 := Nat.pow_le_pow_right (by link_omega) (by link_omega)
      have := Nat.shiftRight_le (↑k) b
      have : 1 &&& ↑k >>> b ≤ 1 := Nat.and_le_left
      rw [LeanVM.Ram.Extractor.novelDerivC.lam0.lam0.price_eq, Nat.testBit.c0.price_eq]
      bound_ops
      unfold derivE
      split <;> link_norm <;> link_omega]
    rw [sum_map_range, sumTo_const]
    link_norm
    link_omega)]
  bound_ops
  link_norm
  link_omega

theorem size_locTree (ht : Array (Array K)) (L : ℕ) (pts : Array K) :
    ∀ t, t ≤ L → (locTree ht L pts t).size = 2 ^ (L - t)
  | 0, _ => by simp [locTree, locLeaves]
  | t + 1, h => by
    rw [locTree, locLevel, Array.size_ofFn, size_locTree ht L pts t (by omega),
      show L - t = L - (t + 1) + 1 by omega, Nat.pow_succ, Nat.mul_div_cancel _ two_pos]

theorem locLeaves_le {L : ℕ} (hL : L < 63) (pts : Array K) (hp : pts.size < 2 ^ 64) :
    locLeaves.c0.price L pts ≤ locLeavesM L := by
  have : 2 ^ L ≤ 2 ^ 62 := Nat.pow_le_pow_right (by omega) (by omega)
  rw [locLeaves.c0.price_eq, locLeavesM, length_ofFnFrom]
  grw [Sharp.ofFnFrom_le_const (n := 2 ^ L) (c := leafE) (by omega) _ _ (fun i ↦ by
    have := i.isLt
    rw [locLeaves.c0.lam0.price_eq]
    bound_ops
    unfold leafE
    split <;> link_norm <;> link_omega)]
  bound_ops
  link_norm
  link_omega

theorem locLevelC_le (ht : Array (Array K)) {L t s : ℕ} (hL : L < 61) (ht' : t < L)
    (hs : s < 2 ^ 64) {ps : Array (Array K)} (hps : ps.size = 2 ^ (L - t)) :
    locLevel.c0.price ht s t ps ≤ locLevelM s t (2 ^ (L - t)) := by
  have : 2 ^ (L - t) ≤ 2 ^ 62 := Nat.pow_le_pow_right (by omega) (by omega)
  have hP : ps.size / 2 * 2 ^ (t + 1) = 2 ^ L := by
    rw [hps, show L - t = L - (t + 1) + 1 by omega, Nat.pow_succ, Nat.mul_div_cancel _ two_pos,
      ← Nat.pow_add]
    congr 1
    omega
  have : 2 ^ L ≤ 2 ^ 62 := Nat.pow_le_pow_right (by omega) (by omega)
  have : 2 ^ t ≤ 2 ^ 62 := Nat.pow_le_pow_right (by omega) (by omega)
  rw [locLevel.c0.price_eq, locLevelM, length_ofFnFrom, ← hps]
  grw [Sharp.ofFnFrom_le (n := ps.size / 2) (by omega) _ _
      (fun i ↦ 6 * word + arrOfList 0 + arrGet +
      letIn + case + if (2 * i + 1) * 2 ^ t < s then pairE t else 0) fun i ↦ by
    have hi : (2 * (i : ℕ) + 1) * 2 ^ t < 2 ^ L := by
      rw [← hP]
      calc (2 * (i : ℕ) + 1) * 2 ^ t < (2 * (i : ℕ) + 2) * 2 ^ t :=
            Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos t)
        _ = (i + 1) * 2 ^ (t + 1) := by ring
        _ ≤ ps.size / 2 * 2 ^ (t + 1) := Nat.mul_le_mul_right _ i.isLt
    have : 2 * (i : ℕ) + 1 ≤ (2 * (i : ℕ) + 1) * 2 ^ t :=
      Nat.le_mul_of_pos_right _ (Nat.two_pow_pos t)
    rw [locLevel.c0.lam0.price_eq]
    bound_by [mulOn_le ht (k := t + 2) (by omega)]
    bound_ops
    unfold pairE
    split <;> link_norm <;> link_omega]
  unfold ofFnF loopF
  bound_ops
  link_norm
  link_omega

theorem locTree_le (ht : Array (Array K)) {L : ℕ} (hL : L < 61) (pts : Array K)
    (hp : pts.size < 2 ^ 64) : ∀ t, t ≤ L → locTree.c0.price ht L pts t ≤ locTreeM L pts.size t
  | 0, _ => by
    rw [locTree.c0.price_zero, locTreeM]
    grw [locLeaves_le (by omega) pts hp]
    bound_ops
    link_norm
    link_omega
  | t + 1, h => by
    rw [locTree.c0.price_succ, locTreeM]
    grw [locTree_le ht hL pts hp t (by omega),
      locLevelC_le ht hL (by omega) hp (size_locTree ht L pts t (by omega))]
    bound_ops
    link_norm
    link_omega

/-- **The locator** of at most `2^L` points by the product tree. -/
theorem locator_le (ht : Array (Array K)) {L : ℕ} (hL : L < 61) (pts : Array K)
    (hp : pts.size < 2 ^ 64) :
    LeanVM.Ram.Extractor.locatorC.price ht L pts ≤ locatorM L pts.size := by
  rw [LeanVM.Ram.Extractor.locatorC.price_eq, locatorM]
  grw [locTree_le ht hL pts hp L le_rfl]
  link_norm
  link_omega

end

end LeanVM.Ram.Price.Ext
