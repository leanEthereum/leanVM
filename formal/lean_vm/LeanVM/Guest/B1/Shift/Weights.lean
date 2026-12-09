/-
  LeanVM.Guest.B1.Shift.Weights

  `verify_shift`'s expressions are the statement's weights and batched claim.
-/

module

public import LeanVM.Guest.B1.Shift.Body
import LeanVM.KernelRfl
import LeanVM.Protocol.Keccak.Multilinear
import LeanVM.Protocol.Keccak.Linear
import LeanVM.Protocol.Verifier.EqKernel
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# `verify_shift`'s weights

`vshRs S`, `vshSw S`: the word challenges squeezed from `⟨S, []⟩` and the sponge after them. At
challenges `rs` of `shiftWordBits` coordinates:

* `vsE_eq`: the low table's entry times the quarter weight is `eqKernel rs` (`vsLow`, `vsQuarter`);
* `vsClaimE_eq`: the batched claim on the claims' words read in the guest's order is the
  statement's `dot`s (`vshClaimOf`);
* `vsCs_eq`, `vsIns_eq`: the weights the guest writes are the statement's output words' and input
  words' weights (`vshWordsOf`).
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open Finset

@[expose] public section

/-- The word challenges squeezed from `⟨S, []⟩`. -/
def vshRs (S : KeccakState) : List E := ((⟨S, []⟩ : Fs).squeezeN shiftWordBits).1

/-- The sponge after the word challenges. -/
def vshSw (S : KeccakState) : Fs := ((⟨S, []⟩ : Fs).squeezeN shiftWordBits).2

theorem vshRs_length (S : KeccakState) : (vshRs S).length = shiftWordBits := by
  unfold vshRs
  generalize (⟨S, []⟩ : Fs) = s
  generalize shiftWordBits = n
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp [Fs.squeezeN, ih]

/-- The statement's batched claim at the challenges `rs` (`verifyShift`). -/
def vshClaimOf (rs out input prev : List E) : E :=
  dot ((eqKernel rs).take keccakOutputWords) out +
    dot (((eqKernel rs).drop shiftInputBase).take keccakInputWords) input +
    dot (((eqKernel rs).drop shiftPrevBase).take keccakPrevWords.length) prev

/-- The statement's output words' weights at the challenges `rs` and the products `eq`, `next`
(`verifyShift`'s `words`). -/
def vshWordsOf (rs : List E) (eq next : E) : List E :=
  (List.range keccakOutputWords).map fun w ↦ eq * ((eqKernel rs).take keccakOutputWords).getD w 0 +
    next * sumE ((keccakPrevWords.zip (((eqKernel rs).drop shiftPrevBase).take keccakPrevWords.length)).filterMap
      fun (word, e) ↦ if word = w then some e else none)

/-! ## The equality table -/

private theorem vsFac_eq (e t : ℕ) (r : E) : vsFac (e.testBit t) r = if e / 2 ^ t % 2 = 1 then r else 1 + r := by
  simp only [vsFac, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]

/-- **The low table's entry times the quarter weight is the equality weight.** -/
theorem vsE_eq {rs : List E} (h : rs.length = shiftWordBits) {e : ℕ} (he : e < 2 ^ shiftWordBits) :
    vsLow rs (e % 32) * vsQuarter rs (e / 32) = (eqKernel rs).getD e 0 := by
  rw [eqKernel_getD, h, ite_eq_left he]
  match rs, h with
  | [r0, r1, r2, r3, r4, r5, r6], _ =>
    simp only [vsLow, vsQuarter, List.range', List.foldl, List.getD_cons_zero, List.getD_cons_succ, vsFac_eq,
      eqAt_cons, eqAt_nil]
    have e0 : (e % 32 / 2 ^ 0 % 2 = 1) = (e % 2 = 1) := by congr 1; omega
    have e1 : (e % 32 / 2 ^ 1 % 2 = 1) = (e / 2 % 2 = 1) := by congr 1; omega
    have e2 : (e % 32 / 2 ^ 2 % 2 = 1) = (e / 2 / 2 % 2 = 1) := by congr 1; omega
    have e3 : (e % 32 / 2 ^ 3 % 2 = 1) = (e / 2 / 2 / 2 % 2 = 1) := by congr 1; omega
    have e4 : (e % 32 / 2 ^ 4 % 2 = 1) = (e / 2 / 2 / 2 / 2 % 2 = 1) := by congr 1; omega
    have e5 : (e / 32 / 2 ^ 0 % 2 = 1) = (e / 2 / 2 / 2 / 2 / 2 % 2 = 1) := by congr 1; omega
    have e6 : (e / 32 / 2 ^ 1 % 2 = 1) = (e / 2 / 2 / 2 / 2 / 2 / 2 % 2 = 1) := by congr 1; omega
    simp only [e0, e1, e2, e3, e4, e5, e6]
    ring

/-! ## Sums -/

theorem vsSumL_eq : ∀ l : List E, vsSumL l = l.sum
  | [] => rfl
  | a :: as => by
    rw [vsSumL, List.sum_cons]
    suffices h : ∀ c : E, as.foldl (· + ·) c = c + as.sum from h a
    induction as with
    | nil => simp
    | cons x l ih => intro c; rw [List.foldl_cons, ih, List.sum_cons, add_assoc]

private theorem foldl_add_map {α : Type} (f : α → E) : ∀ (l : List α) (c : E),
    l.foldl (fun c p ↦ c + f p) c = c + (l.map f).sum
  | [], c => by simp
  | x :: l, c => by rw [List.foldl_cons, foldl_add_map f l, List.map_cons, List.sum_cons, add_assoc]

private theorem listSum_range (f : ℕ → E) : ∀ n, ((List.range n).map f).sum = ∑ i ∈ range n, f i
  | 0 => by simp
  | n + 1 => by rw [List.range_succ, List.map_append, List.sum_append, listSum_range f n, sum_range_succ]; simp

private theorem getD_take_lt (l : List E) {n j : ℕ} (h : j < n) : (l.take n).getD j 0 = l.getD j 0 := by
  simp [List.getD_eq_getElem?_getD, h]

private theorem getD_drop' (l : List E) (n j : ℕ) : (l.drop n).getD j 0 = l.getD (n + j) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

/-! ## The batched claim -/

/-- The batched claim on the claims' words `g w` by quarter. -/
def vsClaimS (rs : List E) (g : ℕ → E) : E :=
  vsSumL ((List.range 4).map fun q ↦ vsQuarter rs q * vsSumL ((vsQ q).map fun x ↦ vsLow rs (x.1 % 32) * g x.2))

/-- The words' places in the guest's order: quarter `q`'s `j`-th word at `vsOff q + j`. -/
def vsOff (q : ℕ) : ℕ := ((List.range q).map fun q' ↦ (vsQ q').length).sum

theorem vsWordIdx_at : ∀ q < 4, ∀ j < (vsQ q).length, vsWordIdx.getD (vsOff q + j) 0 = ((vsQ q).getD j (0, 0)).2 := by
  decide +kernel

theorem vsOff_add_le : ∀ q < 4, vsOff q + (vsQ q).length ≤ vsWordIdx.length := by
  decide +kernel

private theorem vsPart_eq (rs xs : List E) (g : ℕ → E) (q : ℕ)
    (hx : ∀ j < (vsQ q).length, xs.getD (vsOff q + j) 0 = g ((vsQ q).getD j (0, 0)).2) :
    vsPart rs xs q (vsOff q) = vsSumL ((vsQ q).map fun x ↦ vsLow rs (x.1 % 32) * g x.2) := by
  unfold vsPart
  refine congrArg vsSumL (List.ext_getElem (by simp) fun j h1 h2 ↦ ?_)
  simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
  have hj : j < (vsQ q).length := by simpa using h2
  rw [hx j hj, List.getD_eq_getElem _ _ hj]

/-- The claim on words read in the guest's order, by quarter. -/
theorem vsClaimE_map (rs : List E) (g : ℕ → E) : vsClaimE rs (vsWordIdx.map g) = vsClaimS rs g := by
  unfold vsClaimE vsClaimS
  refine congrArg vsSumL (List.map_congr_left fun q hq ↦ congrArg (vsQuarter rs q * ·) ?_)
  have hq4 : q < 4 := List.mem_range.mp hq
  refine vsPart_eq rs _ g q fun j hj ↦ ?_
  have hl : vsOff q + j < vsWordIdx.length := by
    have := vsOff_add_le q hq4
    omega
  rw [List.getD_eq_getElem _ _ (by simpa using hl), List.getElem_map, ← List.getD_eq_getElem _ 0 hl,
    vsWordIdx_at q hq4 j hj]

theorem vsQ_0 : vsQ 0 = (List.range 32).map fun i ↦ (i, i) := by decide +kernel
theorem vsQ_1 : vsQ 1 = (List.range 3).map (fun i ↦ (32 + i, 32 + i)) ++
    (List.range 16).map fun v ↦ (shiftInputBase + v, 64 + v) := by decide +kernel
theorem vsQ_2 : vsQ 2 = (List.range 23).map fun v ↦ (shiftInputBase + (16 + v), 64 + (16 + v)) := by
  decide +kernel
theorem vsQ_3 : vsQ 3 = (List.range keccakPrevWords.length).map fun p ↦ (shiftPrevBase + p, 35 + p) := by
  decide +kernel

/-- **The guest's batched claim is the statement's**, on the claims' words `out ++ prev ++ input`. -/
theorem vsClaimE_eq {rs : List E} (h : rs.length = shiftWordBits) {out input prev : List E}
    (ho : out.length = keccakOutputWords) (hi : input.length = keccakInputWords)
    (hp : prev.length = keccakPrevWords.length) :
    vsClaimE rs (vsWordIdx.map fun i ↦ (out ++ prev ++ input).getD i 0) = vshClaimOf rs out input prev := by
  have ho' : out.length = 35 := ho
  have hi' : input.length = 39 := hi
  have hp' : prev.length = 29 := hp
  have hW : (eqKernel rs).length = 128 := by rw [LeanVM.Protocol.Verifier.eqKernel_length, h]; rfl
  set g : ℕ → E := fun i ↦ (out ++ prev ++ input).getD i 0 with hg
  have gO : ∀ i < 35, g i = out.getD i 0 := fun i hi ↦ by
    rw [hg]; dsimp only; rw [List.append_assoc, List.getD_append _ _ _ _ (by omega)]
  have gP : ∀ p < 29, g (35 + p) = prev.getD p 0 := fun p hp ↦ by
    rw [hg]; dsimp only
    rw [List.append_assoc, List.getD_append_right _ _ _ _ (by omega), ho', Nat.add_sub_cancel_left,
      List.getD_append _ _ _ _ (by omega)]
  have gI : ∀ v < 39, g (64 + v) = input.getD v 0 := fun v hv ↦ by
    rw [hg]; dsimp only
    rw [List.getD_append_right _ _ _ _ (by simp; omega), List.length_append, ho', hp',
      show 64 + v - (35 + 29) = v by omega]
  have hE : ∀ e < 128, vsLow rs (e % 32) * vsQuarter rs (e / 32) = (eqKernel rs).getD e 0 :=
    fun e he ↦ vsE_eq h he
  rw [vsClaimE_map, vshClaimOf, dot_eq _ _ (by simp [hW, ho']; rfl), dot_eq _ _ (by simp [hW, hi']; rfl),
    dot_eq _ _ (by simp [hW, hp']; rfl)]
  simp only [List.length_take, List.length_drop, hW]
  rw [vsClaimS, show List.range 4 = [0, 1, 2, 3] from rfl]
  simp only [List.map_cons, List.map_nil, vsSumL_eq, List.sum_cons, List.sum_nil, add_zero, vsQ_0, vsQ_1, vsQ_2,
    vsQ_3, List.map_append, List.map_map, List.sum_append, ← List.sum_map_mul_left, Function.comp_def,
    listSum_range]
  simp only [show shiftInputBase = 48 from rfl, show shiftPrevBase = 96 from rfl,
    show keccakPrevWords.length = 29 from rfl, show keccakOutputWords = 35 from rfl,
    show keccakInputWords = 39 from rfl, show min 35 128 = 32 + 3 from rfl, show min 39 (128 - 48) = 16 + 23 from rfl,
    show min 29 (128 - 96) = 29 from rfl, sum_range_add]
  have hA : ∑ x ∈ range 32, vsQuarter rs 0 * (vsLow rs (x % 32) * g x) =
      ∑ x ∈ range 32, ((eqKernel rs).take 35).getD x 0 * out.getD x 0 := sum_congr rfl fun x hx ↦ by
    have := mem_range.mp hx
    rw [getD_take_lt _ (by omega : x < 35), gO x (by omega), ← hE x (by omega), show x / 32 = 0 by omega]; ring
  have hB : ∑ x ∈ range 3, vsQuarter rs 1 * (vsLow rs ((32 + x) % 32) * g (32 + x)) =
      ∑ x ∈ range 3, ((eqKernel rs).take 35).getD (32 + x) 0 * out.getD (32 + x) 0 := sum_congr rfl fun x hx ↦ by
    have := mem_range.mp hx
    rw [getD_take_lt _ (by omega : 32 + x < 35), gO _ (by omega), ← hE _ (by omega),
      show (32 + x) / 32 = 1 by omega]; ring
  have hC : ∑ x ∈ range 16, vsQuarter rs 1 * (vsLow rs ((48 + x) % 32) * g (64 + x)) =
      ∑ x ∈ range 16, (((eqKernel rs).drop 48).take 39).getD x 0 * input.getD x 0 := sum_congr rfl fun x hx ↦ by
    have := mem_range.mp hx
    rw [getD_take_lt _ (by omega : x < 39), getD_drop', gI _ (by omega), ← hE _ (by omega),
      show (48 + x) / 32 = 1 by omega]; ring
  have hD : ∑ x ∈ range 23, vsQuarter rs 2 * (vsLow rs ((48 + (16 + x)) % 32) * g (64 + (16 + x))) =
      ∑ x ∈ range 23, (((eqKernel rs).drop 48).take 39).getD (16 + x) 0 * input.getD (16 + x) 0 :=
    sum_congr rfl fun x hx ↦ by
      have := mem_range.mp hx
      rw [getD_take_lt _ (by omega : 16 + x < 39), getD_drop', gI _ (by omega), ← hE _ (by omega),
        show (48 + (16 + x)) / 32 = 2 by omega]; ring
  have hF : ∑ x ∈ range 29, vsQuarter rs 3 * (vsLow rs ((96 + x) % 32) * g (35 + x)) =
      ∑ x ∈ range 29, (((eqKernel rs).drop 96).take 29).getD x 0 * prev.getD x 0 := sum_congr rfl fun x hx ↦ by
    have := mem_range.mp hx
    rw [getD_take_lt _ (by omega : x < 29), getD_drop', gP _ (by omega), ← hE _ (by omega),
      show (96 + x) / 32 = 3 by omega]; ring
  rw [hA, hB, hC, hD, hF]
  ring

/-! ## The weights -/

private theorem zip_filterMap_sum (w : ℕ) : ∀ (a : List ℕ) (b : List E), a.length = b.length →
    ((a.zip b).filterMap fun (word, e) ↦ if word = w then some e else none).sum =
      (((List.range a.length).filter (fun p ↦ a.getD p 0 == w)).map (b.getD · 0)).sum
  | [], [], _ => rfl
  | x :: a, y :: b, hl => by
    have ih := zip_filterMap_sum w a b (by simpa using hl)
    rw [List.zip_cons_cons, List.filterMap_cons, List.length_cons, List.range_succ_eq_map, List.filter_cons,
      List.filter_map]
    by_cases hx : x = w
    · simp [hx, Function.comp_def, ih]
    · simp [hx, Function.comp_def, ih]

/-- **The guest's output words' weights are the statement's.** -/
theorem vsCs_eq {rs : List E} (h : rs.length = shiftWordBits) (eq nx : E) :
    vsCs rs eq nx = vshWordsOf rs eq nx := by
  have hW : (eqKernel rs).length = 128 := by rw [LeanVM.Protocol.Verifier.eqKernel_length, h]; rfl
  have hE : ∀ e < 128, vsLow rs (e % 32) * vsQuarter rs (e / 32) = (eqKernel rs).getD e 0 :=
    fun e he ↦ vsE_eq h he
  unfold vsCs vshWordsOf
  refine List.map_congr_left fun w hw ↦ ?_
  have hw' : w < 35 := List.mem_range.mp hw
  rw [foldl_add_map, sumE_eq_sum,
    zip_filterMap_sum w _ _ (by simp only [List.length_take, List.length_drop, hW]; decide),
    ← List.sum_map_mul_left]
  refine congrArg₂ (· + ·) ?_ (congrArg List.sum (List.map_congr_left fun p hp ↦ ?_))
  · rw [getD_take_lt _ (by exact hw'), ← hE w (by omega)]; ring
  · have hp' : p < 29 := by
      have := (List.mem_filter.mp hp).1
      exact List.mem_range.mp this
    rw [getD_take_lt _ (show p < keccakPrevWords.length from hp'), getD_drop', ← hE _ (by unfold shiftPrevBase; omega)]
    ring

/-- **The guest's input words' weights are the statement's.** -/
theorem vsIns_eq {rs : List E} (h : rs.length = shiftWordBits) :
    vsIns rs = ((eqKernel rs).drop shiftInputBase).take keccakInputWords := by
  have hW : (eqKernel rs).length = 128 := by rw [LeanVM.Protocol.Verifier.eqKernel_length, h]; rfl
  have hlen : (vsIns rs).length = (((eqKernel rs).drop shiftInputBase).take keccakInputWords).length := by
    rw [vsIns, List.length_map, List.length_range, List.length_take, List.length_drop, hW]; decide
  refine List.ext_getElem hlen fun v h1 h2 ↦ ?_
  have hv : v < keccakInputWords := by simpa [vsIns] using h1
  have hv' : v < 39 := hv
  rw [← List.getD_eq_getElem _ 0 h1, ← List.getD_eq_getElem _ 0 h2, getD_take_lt _ hv,
    getD_drop', ← vsE_eq h (show shiftInputBase + v < 2 ^ shiftWordBits by unfold shiftInputBase shiftWordBits; omega),
    vsIns, List.getD_eq_getElem _ _ (by simpa using hv),
    List.getElem_map, List.getElem_range, mul_comm]

end
end LeanVM.Guest.B1
