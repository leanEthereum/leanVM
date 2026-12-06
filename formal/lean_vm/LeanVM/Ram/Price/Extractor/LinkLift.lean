module

public import LeanVM.Ram.Price.Extractor.LinkDescentTrace
public import LeanVM.Ram.Extractor.CompiledLift
import LeanVM.Ram.Price.Extractor.LinkLevels
import LeanVM.Ram.Price.Extractor.LinkDescent

/-!
# Compiled prices within the models: the descent with lifted rounds

The compiled descent whose first `kn` rounds are known (`descTraceFLC`) within the model of the
descent with every round decoded (`descTraceFM`), and `300000` a level:

* `liftsA_le`: `u` lifts on `n` columns, `n·(900·2^u + 1500) + 1000`, none a test;
* `lifts_le_pdE`: a decoder's model at `m` lanes is above `m + 1` lifts, so the lifts fit in the
  decoders they replace (`descRevFM_shift`);
* `levelLF_le`: a level, its known rounds' folds and decoders, its lifts;
* **`descTraceFL_total`**: at an admissible shape, `1740000·μ·2^μ` (`descTraceFM_le`,
  `descentPriceOK_all`), the levels' extra within the tables' share of `descentPriceOK`.
-/

namespace LeanVM.Ram.Price.Ext

open LeanVM.Ram.Price LeanVM.Ram.Auto LeanVM.Protocol.Whir.Fast LeanVM.Parameters
open LeanVM.Protocol.Whir.Sound (AV WhirTrace lvC liftsA)
open LeanVM.Prover (hatTable)

public section



/-- **`u` lifts**, on `n` columns: none costs a test; else each column's `2^u` lanes. -/
theorem liftsA_le {n u : ℕ} (hn : n < 2 ^ 60) (hu : u < 60) (VA : AV) :
    LeanVM.Protocol.Whir.Sound.liftsA.c0.price n u VA ≤
      if u = 0 then 200 else n * (900 * 2 ^ u + 1500) + 1000 := by
  have h2u : 2 ^ u ≤ 2 ^ 60 := Nat.pow_le_pow_right (by omega) (by omega)
  rw [LeanVM.Protocol.Whir.Sound.liftsA.c0.price_eq]
  split_ifs with hu0
  · bound_ops
    link_norm
    link_omega
  · rw [length_ofFnFrom]
    grw [Sharp.ofFnFrom_le_const (n := n) (c := 800 * 2 ^ u + 1000) (by omega) _ _ (fun x ↦ by
      rw [LeanVM.Protocol.Whir.Sound.liftsA.c0.lam0.price_eq, length_ofFnFrom]
      grw [Sharp.ofFnFrom_le_const (n := 2 ^ u) (c := 200) (by omega) _ _ (fun k ↦ by
        have := k.isLt
        rw [LeanVM.Protocol.Whir.Sound.liftsA.c0.lam0.lam0.price_eq]
        bound_ops
        split <;> link_norm <;> link_omega)]
      bound_ops
      link_norm
      link_omega)]
    bound_ops
    link_norm
    have e : n * (800 * 2 ^ u + 1000 + 439) + 25 * n = n * (800 * 2 ^ u + 1464) := by ring
    have := Nat.mul_le_mul_left n (show 800 * 2 ^ u + 1464 ≤ 900 * 2 ^ u + 1500 by omega)
    link_omega


/-- `u` rounds of the descent's model from `m` lanes cost at least their decoders. -/
theorem descRevFM_shift (pd : ℕ → ℕ) (n k : ℕ) : ∀ u m,
    descRevFM pd n k (m + u) + sumTo (fun j ↦ pd (m + j)) u ≤ descRevFM pd n (k + u) m
  | 0, m => by simp [sumTo]
  | u + 1, m => by
    have ih := descRevFM_shift pd n k u (m + 1)
    have e : sumTo (fun j ↦ pd (m + j)) (u + 1) = pd m + sumTo (fun j ↦ pd (m + 1 + j)) u := by
      rw [sumTo_succ']
      simp only [Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]
    rw [show k + (u + 1) = (k + u) + 1 by omega, descRevFM, e,
      show m + (u + 1) = m + 1 + u by omega]
    omega

theorem sumTo_ge_last (f : ℕ → ℕ) (u : ℕ) : f u ≤ sumTo f (u + 1) := by
  rw [sumTo]; omega

theorem foldsRevM_mono (n w : ℕ) {K K' : ℕ} (h : K ≤ K') : foldsRevM n w K ≤ foldsRevM n w K' := by
  induction K', h using Nat.le_induction with
  | base => exact le_rfl
  | succ K' _ ih => rw [foldsRevM]; omega

/-- **The decoder's model pays for the lifts** it replaces: at `2^N` columns, one decoder at `m`
lanes is above `u = m + 1` lifts. -/
theorem lifts_le_pdE (N d m : ℕ) :
    2 ^ N * (900 * 2 ^ (m + 1) + 1500) + 1000 ≤ pdE N d m := by
  have h0 : 2 ^ N * (900 * 2 ^ (m + 1) + 1500) ≤ 4 * (2 ^ N * (3937 + 1185 * 2 ^ (m + 1))) := by
    rw [← Nat.mul_assoc, Nat.mul_comm 4, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  have h1 : 2 ^ N * (3937 + 1185 * 2 ^ (m + 1)) ≤ nearB N m (2 ^ N) (d + 1) := by
    unfold nearB
    generalize erasureInterpB N m (d + 1) = e
    generalize 2 ^ N * (3937 + 1185 * 2 ^ (m + 1)) = t
    omega
  have h2 : 4 * nearB N m (2 ^ N) (d + 1) + 33500 ≤ pdE N d m := by
    unfold pdE erasureDecB
    generalize nearB N m (2 ^ N) (d + 1) = b
    generalize apply 5 = a
    generalize capture cap = c
    omega
  generalize 2 ^ N * (900 * 2 ^ (m + 1) + 1500) = x at *
  generalize 2 ^ N * (3937 + 1185 * 2 ^ (m + 1)) = y at *
  generalize nearB N m (2 ^ N) (d + 1) = b at *
  omega

/-- **A level's rounds with the first `k` known**: within the model of all its rounds decoded,
plus the take, the lengths and the calls. -/
theorem levelLF_le {μ R : ℕ} (h : Whir.Admissible μ R) (dc : Array K) (i : ℕ) (OA : AV) {w : ℕ}
    (hOA : ∀ x, (OA.getD x #[]).size ≤ w) (hw : w < 2 ^ 61)
    (rounds : List LeanVM.Protocol.Verifier.FoldRound) (hk : rounds.length ≤ ℓOf μ R i) (kn : ℕ)
    (VA : AV) :
    levelLF.c0.price (erasureDecWith hatTable dc)
        (pdecE hatTable dc) (2 ^ NOf μ R i) (dOf μ R i) (lvC μ R i).2.2.2 (ℓOf μ R i) OA rounds
        (min kn rounds.length) VA ≤
      foldsRevM (2 ^ NOf μ R i) w rounds.length +
        descRevFM (pdE (NOf μ R i) (dOf μ R i)) (2 ^ NOf μ R i) rounds.length 0 +
        4 * loop rounds.length 0 + 2000 := by
  obtain ⟨hN, hℓ, hA⟩ := lvC_bounds h i
  have hℓ' : ℓOf μ R i ≤ 40 := hℓ
  have h2N : 2 ^ NOf μ R i ≤ 2 ^ 40 := Nat.pow_le_pow_right (by omega) hN
  have hkl : min kn rounds.length ≤ rounds.length := min_le_right _ _
  generalize min kn rounds.length = k at *
  have hlk : (rounds.take k).length = k := by rw [List.length_take]; omega
  have hku : k + (rounds.length - k) = rounds.length := by omega
  rw [levelLF.c0.price_eq]
  have h1 := take_le k rounds (by omega)
  have h2 := reverseAux_le (rounds.take k) []
  have h3 := foldsRev_le (n := 2 ^ NOf μ R i) (by omega) OA hOA hw (rounds.take k).reverse
  rw [hlk] at h2
  rw [List.length_reverse, hlk] at h3
  have h4 := length_le rounds (by omega)
  generalize hu : rounds.length - k = u at *
  have h5 := liftsA_le (n := 2 ^ NOf μ R i) (u := u) (by omega) (by omega) VA
  have h6 := descRevF_le (erasureDecWith hatTable dc) (pdecE hatTable dc)
    (pdE (NOf μ R i) (dOf μ R i)) (n := 2 ^ NOf μ R i) (d := dOf μ R i) (A := (lvC μ R i).2.2.2)
    (ℓ := ℓOf μ R i) (by omega) (by omega) (by omega)
    (fun j QA cols hj h1 hthr hlen ↦ pdecE_le h dc i hj QA cols h1 hthr hlen) k
    (foldsRev (2 ^ NOf μ R i) OA (rounds.take k).reverse) u
    (liftsA (2 ^ NOf μ R i) u VA) (by rw [length_foldsRev, List.length_reverse, hlk])
    (by omega) (by omega)
  have h7 := descRevFM_shift (pdE (NOf μ R i) (dOf μ R i)) (2 ^ NOf μ R i) k u 0
  rw [Nat.zero_add, hku] at h7
  have h8 := foldsRevM_mono (2 ^ NOf μ R i) w hkl
  have h9 : (if u = 0 then 200 else 2 ^ NOf μ R i * (900 * 2 ^ u + 1500) + 1000) ≤
      200 + sumTo (fun j ↦ pdE (NOf μ R i) (dOf μ R i) (0 + j)) u := by
    split_ifs with hu0
    · omega
    · obtain ⟨v, rfl⟩ : ∃ v, u = v + 1 := ⟨u - 1, by omega⟩
      have := lifts_le_pdE (NOf μ R i) (dOf μ R i) v
      have := sumTo_ge_last (fun j ↦ pdE (NOf μ R i) (dOf μ R i) (0 + j)) v
      simp only [Nat.zero_add] at this ⊢
      omega
  have hl1 : loop k 0 ≤ loop rounds.length 0 := by unfold loop; gcongr
  generalize sumTo (fun j ↦ pdE (NOf μ R i) (dOf μ R i) (0 + j)) u = S at *
  generalize (if u = 0 then 200 else 2 ^ NOf μ R i * (900 * 2 ^ u + 1500) + 1000) = L at *
  bound_ops
  link_norm
  link_omega

/-- A trace's levels. -/
def trDepth : WhirTrace → ℕ
  | .final _ _ => 1
  | .mid _ _ rest => trDepth rest + 1

theorem trDepth_le {μ R : ℕ} {wd : ℕ → ℕ} : ∀ (tr : WhirTrace) (i : ℕ), Shaped μ R wd tr i →
    i + trDepth tr ≤ (LeanVM.Protocol.Whir.Params.levelsOf μ R).length
  | .final _ _, _, ⟨hi, _⟩ => by simp only [trDepth]; omega
  | .mid _ _ rest, i, ⟨_, _, _, _, hr⟩ => by
    have := trDepth_le rest (i + 1) hr
    simp only [trDepth]
    omega

theorem descTraceFL_fst {μ R : ℕ} (h : Whir.Admissible μ R) (dec : Decoder)
    (ht : Array (Array K)) (OAs : List AV) (wd : ℕ → ℕ) :
    ∀ (tr : WhirTrace) (kn i : ℕ) (T : ℕ × AV), Shaped μ R wd tr i →
      descTraceFL dec ht μ R OAs kn tr i = some T → T.1 ≤ 41
  | .final rounds folded, kn, i, T, ⟨_, hk, _, _⟩, hT => by
    rw [descTraceFL, levelLF] at hT
    have := descRevF_fst dec _ _ _ _ _ _ _ T hT
    rw [length_foldsRev, List.length_reverse, List.length_take] at this
    have := (lvC_bounds h i).2.1
    simp only [ℓOf] at hk
    omega
  | .mid rounds high rest, kn, i, T, ⟨_, hk, _, _, _⟩, hT => by
    rw [descTraceFL] at hT
    obtain ⟨T', -, hT⟩ := Option.bind_eq_some_iff.mp hT
    dsimp only at hT
    split at hT
    · rw [levelLF] at hT
      have := descRevF_fst dec _ _ _ _ _ _ _ T hT
      rw [length_foldsRev, List.length_reverse, List.length_take] at this
      have := (lvC_bounds h i).2.1
      simp only [ℓOf] at hk
      omega
    · simp at hT

/-- **The descent with the first `kn` rounds known**, at an admissible shape, on a trace of the
shape's levels and words of rows at most `wd i`: within the model of every round decoded and
`300000` a level. -/
theorem descTraceFL_le {μ R : ℕ} (h : Whir.Admissible μ R) (dc : Array K) (OAs : List AV)
    (wd : ℕ → ℕ) (hw : ∀ i x, ((OAs.getD i #[]).getD x #[]).size ≤ wd i) :
    ∀ (tr : WhirTrace) (kn i : ℕ), kn < 2 ^ 64 → Shaped μ R wd tr i →
      LeanVM.Ram.Extractor.descTraceFLC.price (erasureDecWith hatTable dc) (pdecE hatTable dc)
        hatTable μ R OAs kn tr i ≤ descTraceFM pdE μ R wd tr i + 300000 * trDepth tr
  | .final rounds folded, kn, i, hkn, ⟨hi, hk, hL, hwd⟩ => by
    obtain ⟨hN, hℓ, hA⟩ := lvC_bounds h i
    have hN' : NOf μ R i ≤ 40 := hN
    have hℓ' : ℓOf μ R i ≤ 40 := hℓ
    have h16 := (lvC_small h i).1
    have h2N : 2 ^ NOf μ R i ≤ 2 ^ 40 := Nat.pow_le_pow_right (by omega) hN
    have h2ℓ : 2 ^ ℓOf μ R i ≤ 2 ^ 40 := Nat.pow_le_pow_right (by omega) hℓ
    have : 2 ^ ((lvC μ R i).1 + (lvC μ R i).2.1) ≤ 2 ^ 40 := h2N
    have h2κ : 2 ^ (lvC μ R i).1 ≤ 2 ^ 40 := Nat.pow_le_pow_right (by omega) (by omega)
    have hlv := levelLF_le h dc i (OAs.getD i #[]) (w := wd i) (hw i) (by omega) rounds hk kn
      (Array.ofFn fun x : Fin (2 ^ NOf μ R i) ↦
        #[(polyDom hatTable (NOf μ R i) folded).getD x 0])
    rw [LeanVM.Ram.Extractor.descTraceFLC.price_final, descTraceFM, length_ofFnFrom, lvCM_eq]
    grw [lvC_price_le (i := i) ⟨h.1, h.2.1⟩ ⟨h.2.2.1, h.2.2.2⟩ (by omega),
      polyDom_le hatTable (N := NOf μ R i) (by omega) folded hL,
      Sharp.ofFnFrom_le_const (n := 2 ^ NOf μ R i) (c := arrGet + 2 * ctor 2 + arrOfList 1)
        (by omega) _ _ (fun x ↦ by
          rw [LeanVM.Ram.Extractor.descTraceFLC.lam0.price_eq]; link_norm; link_omega)]
    have := Sharp.getD_le OAs (i := i) (by omega) #[]
    have := length_le rounds (by omega)
    have := loop_mono (c := 0) hk le_rfl
    simp only [trDepth]
    have : op .lessThan rounds.length kn ≤ word := op_lt_le_word_left (by omega)
    generalize op .lessThan rounds.length kn = _z at *
    generalize levelLF.c0.price _ _ _ _ _ _ _ _ _ _ = P at *
    bound_ops
    simp only [NOf, κOf, ROf, ℓOf, dOf] at *
    link_norm
    split <;> link_omega
  | .mid rounds high rest, kn, i, hkn, ⟨hi, hk, hL, hwd, hr⟩ => by
    have ih := descTraceFL_le h dc OAs wd hw rest (kn - rounds.length) (i + 1) (by omega) hr
    have hi1 : i + 1 < (LeanVM.Protocol.Whir.Params.levelsOf μ R).length := by
      cases rest <;> exact hr.1
    obtain ⟨hN, hℓ, hA⟩ := lvC_bounds h i
    obtain ⟨hN1, hℓ1, hA1⟩ := lvC_bounds h (i + 1)
    have hN' : NOf μ R i ≤ 40 := hN
    have hℓ' : ℓOf μ R i ≤ 40 := hℓ
    have hκ' : κOf μ R i ≤ 40 := by unfold κOf; omega
    have h16 := (lvC_small h i).1
    have h2N : 2 ^ NOf μ R i ≤ 2 ^ 40 := Nat.pow_le_pow_right (by omega) hN
    have h2κ : 2 ^ κOf μ R i ≤ 2 ^ 40 := Nat.pow_le_pow_right (by omega) (by omega)
    have h2ℓ : 2 ^ ℓOf μ R i ≤ 2 ^ 40 := Nat.pow_le_pow_right (by omega) hℓ
    have : 2 ^ (lvC μ R i).1 ≤ 2 ^ 40 := h2κ
    have : 2 ^ ((lvC μ R i).1 + (lvC μ R i).2.1) ≤ 2 ^ 40 := h2N
    have hfst := descTraceFL_fst h (erasureDecWith hatTable dc) hatTable OAs wd rest
      (kn - rounds.length) (i + 1)
    rw [LeanVM.Ram.Extractor.descTraceFLC.price_mid, descTraceFM, lvCM_eq,
      LeanVM.Ram.Auto.Option.bind.c0.price_eq]
    have := length_le rounds (by omega)
    have : op .truncatedSubtract kn rounds.length ≤ word := op_le_word hkn (by omega)
    generalize op .truncatedSubtract kn rounds.length = _z at *
    generalize descTraceFL (erasureDecWith hatTable dc) hatTable μ R OAs (kn - rounds.length) rest
      (i + 1) = o at *
    simp only [trDepth]
    cases o with
    | none =>
      dsimp only
      bound_ops
      link_norm
      link_omega
    | some T =>
      have hT := hfst T hr rfl
      dsimp only
      rw [LeanVM.Ram.Extractor.descTraceFLC.lam1.price_eq]
      grw [lvC_price_le (i := i) ⟨h.1, h.2.1⟩ ⟨h.2.2.1, h.2.2.2⟩ (by omega),
        lvC_price_le (i := i + 1) ⟨h.1, h.2.1⟩ ⟨h.2.2.1, h.2.2.2⟩ (by omega)]
      have := Sharp.getD_le OAs (i := i) (by omega) #[]
      have := levelLF_le h dc i (OAs.getD i #[]) (w := wd i) (hw i) (by omega) rounds hk kn
        (upAtF hatTable (lvC μ R i).1 (lvC μ R (i + 1)).1 (lvC μ R (i + 1)).2.2.1 (lvC μ R i).2.1
          T.2 high)
      have := upAtF_le hatTable (κ := κOf μ R i) (κ' := κOf μ R (i + 1)) (m := ℓOf μ R (i + 1))
        (R := ROf μ R i) (by unfold κOf ROf; omega) (by unfold κOf; omega) (by unfold ℓOf; omega)
        T.2 high hL
      have := loop_mono (c := 0) hk le_rfl
      have : op .lessThan rounds.length kn ≤ word := op_lt_le_word_left (by omega)
      generalize op .lessThan rounds.length kn = _w at *
      generalize levelLF.c0.price _ _ _ _ _ _ _ _ _ _ = P
        at *
      bound_ops
      simp only [NOf, κOf, ROf, ℓOf, dOf] at *
      split <;> split <;> link_norm <;> (try split) <;> link_omega

/-- **The descent with the first `kn` rounds known**, at an admissible shape, on a trace of the
shape's levels and words whose level-`i` rows have at most `2^ℓ_i` entries: at most
`1740000·μ·2^μ`, the model's bound (`descTraceFM_le`) checked on the deployed table
(`descentPriceOK_all`). -/
theorem descTraceFL_total {μ R : ℕ} (h : Whir.Admissible μ R) (dc : Array K) (OAs : List AV)
    (tr : WhirTrace) {kn : ℕ} (hkn : kn < 2 ^ 64)
    (hs : Shaped μ R (fun i ↦ 2 ^ ℓOf μ R i) tr 0)
    (hw : ∀ i x, ((OAs.getD i #[]).getD x #[]).size ≤ 2 ^ ℓOf μ R i) :
    LeanVM.Ram.Extractor.descTraceFLC.price (erasureDecWith hatTable dc) (pdecE hatTable dc)
      hatTable μ R OAs kn tr 0 ≤ 1740000 * μ * 2 ^ μ := by
  have h1 := descTraceFL_le h dc OAs _ hw tr kn 0 hkn hs
  have h2 := descTraceFM_le tr 0 hs
  have h3 := trDepth_le tr 0 hs
  have h4 := (lvC_small h 0).1
  have hok := descentPriceOK_all μ (Nat.lt_succ_of_le h.2.1) R (Nat.lt_succ_of_le h.2.2.2) h
  simp only [descentPriceOK, decide_eq_true_eq] at hok
  simp only [sumTo, Nat.add_zero] at h2
  omega

end

end LeanVM.Ram.Price.Ext
