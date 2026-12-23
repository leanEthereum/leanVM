/-
  LeanVM.Guest.B1.KeccakGkr.Algebra

  The identities behind the guest's factored Keccak weights: the equality weights of the local
  point split into slice and lane, the first claim's weight as a product, and a layer's batched
  weights as a lane table times a slice table.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.InterfaceP
public import LeanVM.Guest.Data.Consts
import LeanVM.ToMathlib.Finset
public import LeanVM.Protocol.Keccak.Multilinear
import LeanVM.Guest.Value.Tower
import LeanVM.Protocol.Keccak.Bits
import LeanVM.Protocol.Keccak.Candidate
import VCVio.EvalDist.ProbabilityNotation

/-!
# The weights' algebra

With the bit position `j = 64·lane + z` and the local point `loc = a ++ b` (`a` the six slice
coordinates, `b` the five lane coordinates):

* `eqAt_lz`: `eq(loc, 64l + z) = eq(a, z) · eq(b, l)`;
* `sum_eqAt_pow`: `Σ_z eq(a, z)·x^z = Π_t (1 + a_t (1 + x^(2^t)))`;
* `sum_eqAt_window`: `Σ_{p ∈ [16f, 16e)} eq(a, p)·x^p = low·(Q_e + Q_f)`, `low` the low four
  coordinates' product (`lowF`), `Q_k = Σ_{h<k} x^(16h)·eq(a₄ a₅, h)` (`blockQ`);
* `firstWeight_eq`: the first claim's weight at `loc` (`dot (eq.take 1600) (firstWeights words)`,
  `keccakOutputWeights`) is `low` times the lanes' part `(Σ_l eq(b, l)·words_l)·Q_4` and the
  output windows' (`KECCAK_OWIN_*`, checked against `outputWordWindows`), each on its blocks;
* `batch_factor`: a layer's batched weights are `lanesOut ⊗ eqKernel a`, so the next
  claim's weights are `laterWeights (lanesOut loc β) (eqKernel a)`.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr Finset

@[expose] public section

/-- `eq(a ++ b, 64l + z) = eq(a, z)·eq(b, l)` for six slice coordinates. -/
theorem eqAt_lz (a b : List E) (ha : a.length = 6) {z : ℕ} (hz : z < 64) (l : ℕ) :
    eqAt (a ++ b) (64 * l + z) = eqAt a z * eqAt b l := by
  have h1 : eqAt a (64 * l + z) = eqAt a z := by
    rw [eqAt_mod a (64 * l + z), eqAt_mod a z, ha]
    congr 1
    norm_num
  have h2 : (64 * l + z) / 2 ^ 6 = l := by norm_num; omega
  rw [eqAt_append, ha, h1, h2]

/-- **The power sum of the equality weights**: `Σ_{z < 2^n} eq(a, z)·x^z = Π_t (1 + a_t(1 + x^(2^t)))`. -/
theorem sum_eqAt_pow : ∀ (a : List E) (x : E),
    ∑ z ∈ range (2 ^ a.length), eqAt a z * x ^ z =
      ((List.range a.length).map fun t ↦ 1 + a.getD t 0 * (1 + x ^ 2 ^ t)).prod
  | [], x => by simp [eqAt]
  | r :: a, x => by
    rw [List.length_cons, sum_cube_succ]
    have h : ∀ w ∈ range (2 ^ a.length), eqAt (r :: a) (2 * w) * x ^ (2 * w) +
        eqAt (r :: a) (2 * w + 1) * x ^ (2 * w + 1) = (1 + r * (1 + x)) * (eqAt a w * (x ^ 2) ^ w) := by
      intro w _
      rw [eqAt_cons, eqAt_cons]
      have e1 : 2 * w % 2 = 0 := by omega
      have e2 : (2 * w + 1) % 2 = 1 := by omega
      have e3 : 2 * w / 2 = w := by omega
      have e4 : (2 * w + 1) / 2 = w := by omega
      simp only [e1, e2, e3, e4, zero_ne_one, ite_false, ite_true]
      rw [← pow_mul, pow_succ]
      ring
    rw [Finset.sum_congr rfl h, ← Finset.mul_sum, sum_eqAt_pow a (x ^ 2)]
    simp only [List.range_succ_eq_map, List.map_cons, List.prod_cons, List.map_map,
      Function.comp_def, List.getD_cons_zero, List.getD_cons_succ, pow_zero, pow_one]
    have hf : (fun t ↦ 1 + a.getD t 0 * (1 + (x ^ 2) ^ 2 ^ t)) =
        (fun t ↦ 1 + a.getD t 0 * (1 + x ^ 2 ^ t.succ)) := by
      funext t; rw [← pow_mul, pow_succ, mul_comm (2 ^ t) 2]
    rw [hf]

/-- The equality weights of eleven coordinates, entry `j < 1600`. -/
theorem eqKernel11_getD (loc : List E) (hl : loc.length = 11) {j : ℕ} (hj : j < 1600) :
    (eqKernel loc).getD j 0 = eqAt (loc.take 6) (j % 64) * eqAt (loc.drop 6) (j / 64) := by
  rw [eqKernel_getD, hl, ite_eq_left (by omega)]
  conv_lhs => rw [← List.take_append_drop 6 loc, show j = 64 * (j / 64) + j % 64 by omega]
  exact eqAt_lz _ _ (by simp [hl]) (by omega) _

/-! ## The output's windows -/

/-- Output window `k` past the lanes (`KECCAK_OWIN_*`): its word, its lane, its bits `[FROM, END)`
of the lane, and `SCALE`, bit `z` of the lane weighing `SCALE·x^z`. -/
def owWord (k : ℕ) : ℕ := (Data.arr_KECCAK_OWIN_WORD.getD k (0, 0, 0)).1
def owLane (k : ℕ) : ℕ := (Data.arr_KECCAK_OWIN_LANE.getD k (0, 0, 0)).1
def owFrom (k : ℕ) : ℕ := (Data.arr_KECCAK_OWIN_FROM.getD k (0, 0, 0)).1
def owEnd (k : ℕ) : ℕ := (Data.arr_KECCAK_OWIN_END.getD k (0, 0, 0)).1
def owScaleW (k : ℕ) : ℕ × ℕ × ℕ := Data.arr_KECCAK_OWIN_SCALE.getD k (0, 0, 0)
def owScale (k : ℕ) : E := word (owScaleW k).1 (owScaleW k).2.1 (owScaleW k).2.2

/-- The number of output windows. -/
def owN : ℕ := Data.arr_KECCAK_OWIN_WORD.length

/-- The windows on lane `l`, in order. -/
def owLanes (l : ℕ) : List ℕ := (List.range owN).filter fun k ↦ owLane k == l

/-- The output's windows with their words, as `keccakOutputWeights` visits them. -/
def outWins : List (ℕ × Window) :=
  (List.range keccakOutputWords).flatMap fun w ↦ (outputWordWindows w).map (w, ·)

/-- The windows past the lanes. -/
def outWinsHi : List (ℕ × Window) := outWins.drop 25

/-- Window `k` past the lanes is the guest's: its word, lane and bits, on `16`-bit blocks, and
`SCALE·x^FROM = x^toBit`. -/
def owinOk (k : ℕ) : Bool :=
  let p := outWinsHi.getD k (0, default)
  p.1 == owWord k && p.2.slot == owLane k && p.2.fromBit == owFrom k &&
    p.2.fromBit + p.2.len == owEnd k && owFrom k % 16 == 0 && owEnd k % 16 == 0 &&
    decide (owFrom k < owEnd k) && decide (owEnd k ≤ 64) && decide (owLane k < 25) &&
    decide (p.2.toBit + p.2.len ≤ 64) && (owScaleW k).2.1 == 0 && (owScaleW k).2.2 == 0 &&
    K.ofBits (owScaleW k).1 * K.ofBits (2 ^ owFrom k) == K.ofBits (2 ^ p.2.toBit)

theorem owins_ok : outWinsHi.length = owN ∧ ∀ k < owN, owinOk k = true := by
  native_decide

/-- The first `25` windows are the lanes. -/
theorem outWins_eq : outWins = (List.range 25).map (fun l ↦ (l, ⟨l, 0, 64, 0⟩)) ++ outWinsHi := by
  native_decide

theorem outWins_bound : ∀ p ∈ outWins, 64 * p.2.slot + p.2.fromBit + p.2.len ≤ keccakBits := by
  native_decide

/-! ## Sums of the equality weights over bit blocks -/

/-- `Π_{t<4} (1 + a_t (1 + x^(2^t)))`, the low four slice coordinates' power sum (`low`). -/
def lowF (a : List E) : E := ((List.range 4).map fun t ↦ 1 + a.getD t 0 * (1 + gen ^ 2 ^ t)).prod

/-- `Q_k = Σ_{h<k} x^(16h)·eq(a₄ a₅, h)`, the bits below `16k` (`blocks`). -/
def blockQ (a : List E) (k : ℕ) : E := ∑ h ∈ range k, gen ^ (16 * h) * eqAt (a.drop 4) h

/-- **The bits below `16k`**: `Σ_{p<16k} eq(a, p)·x^p = low·Q_k`. -/
theorem sum_eqAt_block (a : List E) (ha : a.length = 6) (k : ℕ) :
    ∑ p ∈ range (16 * k), eqAt a p * gen ^ p = lowF a * blockQ a k := by
  have h4 : (a.take 4).length = 4 := by simp [ha]
  have hlow := sum_eqAt_pow (a.take 4) gen
  rw [h4, show (2 : ℕ) ^ 4 = 16 from rfl] at hlow
  have hg : ∀ t ∈ List.range 4, 1 + (a.take 4).getD t 0 * (1 + gen ^ 2 ^ t) =
      1 + a.getD t 0 * (1 + gen ^ 2 ^ t) := by
    intro t ht
    have := List.mem_range.1 ht
    simp [List.getD_eq_getElem?_getD, this]
  rw [List.map_congr_left hg] at hlow
  rw [Finset.sum_range_mul', lowF, ← hlow, blockQ, Finset.sum_mul_sum,
    Finset.sum_comm (s := range 16)]
  refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun u hu ↦ ?_
  have hu' := Finset.mem_range.1 hu
  conv_lhs => rw [← List.take_append_drop 4 a]
  rw [eqAt_append, h4, eqAt_mod (a.take 4) (u + 16 * h), h4,
    show (u + 16 * h) % 2 ^ 4 = u by omega, show (u + 16 * h) / 2 ^ 4 = h by omega, pow_add]
  ring

/-- **A window of blocks**: `Σ_{p ∈ [16f, 16e)} eq(a, p)·x^p = low·(Q_e + Q_f)`. -/
theorem sum_eqAt_window (a : List E) (ha : a.length = 6) {f e : ℕ} (hfe : f ≤ e) :
    ∑ z ∈ range (16 * e - 16 * f), eqAt a (16 * f + z) * gen ^ (16 * f + z) =
      lowF a * (blockQ a e + blockQ a f) := by
  have hs := Finset.sum_range_add (fun p ↦ eqAt a p * gen ^ p) (16 * f) (16 * e - 16 * f)
  rw [show 16 * f + (16 * e - 16 * f) = 16 * e by omega, sum_eqAt_block a ha e,
    sum_eqAt_block a ha f] at hs
  rw [mul_add, hs, add_comm (lowF a * blockQ a f), add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-! ## The first claim's weight -/

/-- Array entries `[0, n)` against the weights `c`. -/
def layWsum (c : ℕ → E) (n : ℕ) (A : Array E) : E := ∑ j ∈ range n, c j * A[j]?.getD 0

theorem layWsum_modify (c : ℕ → E) {n i : ℕ} (hi : i < n) (A : Array E) (hA : A.size = n) (v : E) :
    layWsum c n (A.modify i (· + v)) = layWsum c n A + c i * v := by
  have h : ∀ j ∈ range n, c j * (A.modify i (· + v))[j]?.getD 0 =
      c j * A[j]?.getD 0 + if i = j then c i * v else 0 := by
    intro j hj
    rw [Array.getElem?_modify]
    split_ifs with hij
    · subst hij
      rw [Array.getElem?_eq_getElem (by omega)]
      simp [mul_add]
    · simp
  rw [layWsum, layWsum, Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp [hi]

/-- A fold whose every step adds `g a` to `layWsum`, keeping the size. -/
theorem layWsum_foldl {α : Type*} (c : ℕ → E) (n : ℕ) (f : Array E → α → Array E) (g : α → E) :
    ∀ (l : List α) (A : Array E), (∀ a ∈ l, ∀ B : Array E, B.size = n →
      (f B a).size = n ∧ layWsum c n (f B a) = layWsum c n B + g a) → A.size = n →
      (l.foldl f A).size = n ∧ layWsum c n (l.foldl f A) = layWsum c n A + (l.map g).sum
  | [], A, _, hA => by simp [hA]
  | a :: l, A, h, hA => by
    obtain ⟨h1, h2⟩ := h a (List.mem_cons_self ..) A hA
    obtain ⟨h3, h4⟩ := layWsum_foldl c n f g l (f A a) (fun b hb ↦ h b (List.mem_cons_of_mem _ hb)) h1
    refine ⟨h3, ?_⟩
    rw [List.foldl_cons, h4, h2, List.map_cons, List.sum_cons, add_assoc]

/-- `layWsum_foldl` from a zero sum. -/
theorem layWsum_foldl0 {α : Type*} (c : ℕ → E) (n : ℕ) (f : Array E → α → Array E) (g : α → E)
    (l : List α) (A : Array E) (h0 : layWsum c n A = 0) (h : ∀ a ∈ l, ∀ B : Array E, B.size = n →
      (f B a).size = n ∧ layWsum c n (f B a) = layWsum c n B + g a) (hA : A.size = n) :
    (l.foldl f A).size = n ∧ layWsum c n (l.foldl f A) = (l.map g).sum := by
  obtain ⟨h1, h2⟩ := layWsum_foldl c n f g l A h hA
  exact ⟨h1, by rw [h2, h0, zero_add]⟩

/-- A window's bits against `c`. -/
def layWinSum (c : ℕ → E) (words : List E) (p : ℕ × Window) : E :=
  ((List.range p.2.len).map fun z ↦ c (64 * p.2.slot + p.2.fromBit + z) *
    (words.getD p.1 0 * eOfNat (2 ^ (p.2.toBit + z)))).sum

theorem lay_sum_flat {α β : Type*} (f : α → List β) (H : β → E) :
    ∀ l : List α, ((l.flatMap f).map H).sum = (l.map fun a ↦ ((f a).map H).sum).sum
  | [] => by simp
  | a :: l => by simp [List.flatMap_cons, lay_sum_flat f H l]

/-- The output weights against `c`, window by window. -/
theorem outputWeights_wsum (c : ℕ → E) (words : List E) :
    (keccakOutputWeights words).length = keccakBits ∧
    ∑ j ∈ range keccakBits, c j * (keccakOutputWeights words).getD j 0 =
      (outWins.map (layWinSum c words)).sum := by
  have hs : ∀ A : Array E, ∑ j ∈ range keccakBits, c j * A.toList.getD j 0 = layWsum c keccakBits A := by
    intro A
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [List.getD_eq_getElem?_getD, Array.getElem?_toList]
  have h0 : layWsum c keccakBits (Array.replicate keccakBits 0) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by simp [Finset.mem_range.1 hj]
  rw [outWins, lay_sum_flat]
  simp only [List.map_map, Function.comp_def]
  rw [keccakOutputWeights_eq, hs, Array.length_toList]
  -- each fold is the definition's own, the goal fixing it
  refine layWsum_foldl0 c keccakBits _ _ _ _ h0 (fun w hw B hB ↦ ?_) (by simp)
  refine layWsum_foldl c keccakBits _ _ _ B (fun win hwin B hB ↦ ?_) hB
  refine layWsum_foldl c keccakBits _ (fun z ↦ c (64 * win.slot + win.fromBit + z) *
    (words.getD w 0 * eOfNat (2 ^ (win.toBit + z)))) _ B (fun z hz B hB ↦ ⟨by simp [hB], ?_⟩) hB
  refine layWsum_modify c (n := keccakBits) ?_ B hB _
  have hb : 64 * win.slot + win.fromBit + win.len ≤ keccakBits :=
    outWins_bound (w, win) (List.mem_flatMap.2 ⟨w, hw, List.mem_map.2 ⟨win, hwin, rfl⟩⟩)
  have := List.mem_range.1 hz
  omega

/-- Bit `z` of a window of lane `l`'s bits from `16f`, on the local point `a ++ b`. -/
theorem lay_eqAt_win (loc : List E) (hl : loc.length = 11) {l p : ℕ} (hp : p < 64) :
    eqAt loc (64 * l + p) = eqAt (loc.take 6) p * eqAt (loc.drop 6) l := by
  conv_lhs => rw [← List.take_append_drop 6 loc]
  exact eqAt_lz _ _ (by simp [hl]) hp l

/-- A sum over the words grouped by the lane of each. -/
theorem sum_owLanes (F : ℕ → E) (X : ℕ → E) (hl : ∀ k < owN, owLane k < 25) :
    ∑ l ∈ range 25, F l * ((owLanes l).map X).sum = ∑ k ∈ range owN, F (owLane k) * X k := by
  have hf : ∀ l, ((owLanes l).map X).sum = ∑ k ∈ range owN, if owLane k = l then X k else 0 := by
    intro l
    rw [owLanes, Finset.sum_range_eq_sum_map_range]
    induction owN with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.filter_append, List.map_append, List.sum_append, ih,
        List.map_append, List.sum_append]
      by_cases h : owLane n = l <;> simp [h]
  simp only [hf, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
  simp [hl k (Finset.mem_range.1 hk)]

/-- A list's sum as a sum over its indices. -/
theorem lay_sum_map_getD {α : Type*} (H : α → E) (d : α) :
    ∀ l : List α, (l.map H).sum = ∑ k ∈ range l.length, H (l.getD k d)
  | [] => by simp
  | x :: l => by
    rw [List.map_cons, List.sum_cons, lay_sum_map_getD H d l, List.length_cons, Finset.sum_range_succ',
      List.getD_cons_zero, add_comm]
    simp only [List.getD_cons_succ]

/-- **The first claim's weight** at the local point `loc = a ++ b`: `low` times the lanes' part
`(Σ_l eq(b, l)·words_l)·Q_4` plus, per lane, `eq(b, l)` times its windows' words scaled by `SCALE`,
each on its blocks `Q_END + Q_FROM` (`blockQ`, `Q_0 = 0`). -/
theorem firstWeight_eq (loc words : List E) (hl : loc.length = 11) :
    dot ((eqKernel loc).take keccakBits) (firstWeights words) =
      lowF (loc.take 6) * ((∑ l ∈ range 25, eqAt (loc.drop 6) l * words.getD l 0) *
          blockQ (loc.take 6) 4 +
        ∑ l ∈ range 25, eqAt (loc.drop 6) l * ((owLanes l).map fun k ↦
          words.getD (owWord k) 0 * owScale k *
            (blockQ (loc.take 6) (owEnd k / 16) + blockQ (loc.take 6) (owFrom k / 16))).sum) := by
  obtain ⟨hlen, hsum⟩ := outputWeights_wsum (eqAt loc) words
  have h6 : (loc.take 6).length = 6 := by simp [hl]
  obtain ⟨hn, hok⟩ := owins_ok
  rw [firstWeights, show keccakBits = (keccakOutputWeights words).length from hlen.symm,
    dot_eqKernel loc _ (by rw [hlen, hl]; native_decide), hlen, hsum]
  rw [sum_owLanes _ _ fun k hk ↦ by
    have := hok k hk; simp only [owinOk, Bool.and_eq_true, decide_eq_true_eq] at this; omega]
  rw [outWins_eq, List.map_append, List.sum_append, mul_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · -- the lanes
    rw [List.map_map, ← Finset.sum_range_eq_sum_map_range, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Function.comp_apply, layWinSum, ← Finset.sum_range_eq_sum_map_range,
      show lowF (loc.take 6) * (eqAt (loc.drop 6) l * words.getD l 0 * blockQ (loc.take 6) 4) =
        lowF (loc.take 6) * blockQ (loc.take 6) 4 * (eqAt (loc.drop 6) l * words.getD l 0) by ring,
      ← sum_eqAt_block _ h6 4, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hz' := Finset.mem_range.1 hz
    simp only [Nat.add_zero, Nat.zero_add]
    rw [lay_eqAt_win loc hl hz', ← gen_pow_eq_eOfNat hz']
    ring
  · -- the windows past them
    rw [lay_sum_map_getD _ (0, default), hn, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := hok k (Finset.mem_range.1 hk)
    simp only [owinOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hk'
    generalize outWinsHi.getD k (0, default) = p at hk'
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hw, hs⟩, hf⟩, he⟩, hf16⟩, he16⟩, hfe⟩, he64⟩, hl25⟩, hto⟩, hs2⟩, hs3⟩, hK⟩ := hk'
    obtain ⟨w, win⟩ := p
    obtain ⟨slot, fromBit, len, toBit⟩ := win
    simp only [layWinSum] at hw hs hf he hto ⊢
    subst hw hs hf
    have hlen : len = 16 * (owEnd k / 16) - owFrom k := by omega
    have hsc : gen ^ toBit = owScale k * gen ^ owFrom k := by
      rw [owScale, hs2, hs3, word_eOfNat, gen_pow_eq_eOfNat (by omega), gen_pow_eq_eOfNat (by omega),
        eOfNat, eOfNat, eOfNat, ← ofK_mul, hK]
    have hwin := sum_eqAt_window (loc.take 6) h6 (f := owFrom k / 16) (e := owEnd k / 16)
      (by omega)
    rw [show 16 * (owFrom k / 16) = owFrom k by omega] at hwin
    rw [← Finset.sum_range_eq_sum_map_range, hlen,
      show lowF (loc.take 6) * (eqAt (loc.drop 6) (owLane k) * (words.getD (owWord k) 0 * owScale k *
        (blockQ (loc.take 6) (owEnd k / 16) + blockQ (loc.take 6) (owFrom k / 16)))) =
        lowF (loc.take 6) * (blockQ (loc.take 6) (owEnd k / 16) + blockQ (loc.take 6) (owFrom k / 16)) *
          (eqAt (loc.drop 6) (owLane k) * words.getD (owWord k) 0 * owScale k) by ring,
      ← hwin, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hz' := Finset.mem_range.1 hz
    rw [add_assoc, lay_eqAt_win loc hl (by omega), ← gen_pow_eq_eOfNat (by omega), pow_add, hsc,
      pow_add]
    ring

/-- The lane table a layer writes: `eq(b, l) + β(eq(b, l + 4) + β eq(b, l + 3))`, the
column moved within the row. -/
def lanesOut (loc : List E) (beta : E) : List E :=
  (List.range 25).map fun l ↦ eqAt (loc.drop 6) l + beta * (eqAt (loc.drop 6)
    ((l % 5 + 4) % 5 + 5 * (l / 5)) + beta * eqAt (loc.drop 6) ((l % 5 + 3) % 5 + 5 * (l / 5)))

/-- **A layer's batched weights factor**: lane table times slice table. -/
theorem batch_factor (loc : List E) (hl : loc.length = 11) (beta : E) :
    ((List.range keccakBits).map fun j ↦ (eqKernel loc).getD j 0 + beta *
      ((eqKernel loc).getD (keccakAlong j 4) 0 + beta * (eqKernel loc).getD (keccakAlong j 3) 0)) =
      (List.range keccakBits).map fun j ↦
        (lanesOut loc beta).getD (j / 64) 0 * (eqKernel (loc.take 6)).getD (j % 64) 0 := by
  apply List.map_congr_left
  intro j hj
  have hj' : j < 1600 := List.mem_range.1 hj
  rw [eqKernel11_getD loc hl hj', eqKernel11_getD loc hl (keccakAlong_lt 4 hj'),
    eqKernel11_getD loc hl (keccakAlong_lt 3 hj'), keccakAlong_def, keccakAlong_def,
    eqKernel_getD, ite_eq_left (by simp [hl]; omega)]
  rw [lanesOut, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  simp only [Option.map_some, Option.getD_some]
  have e1 : (64 * ((j / 64 % 5 + 4) % 5 + 5 * (j / 64 / 5)) + j % 64) % 64 = j % 64 := by omega
  have e2 : (64 * ((j / 64 % 5 + 4) % 5 + 5 * (j / 64 / 5)) + j % 64) / 64 =
      (j / 64 % 5 + 4) % 5 + 5 * (j / 64 / 5) := by omega
  have e3 : (64 * ((j / 64 % 5 + 3) % 5 + 5 * (j / 64 / 5)) + j % 64) % 64 = j % 64 := by omega
  have e4 : (64 * ((j / 64 % 5 + 3) % 5 + 5 * (j / 64 / 5)) + j % 64) / 64 =
      (j / 64 % 5 + 3) % 5 + 5 * (j / 64 / 5) := by omega
  rw [e1, e2, e3, e4]
  ring

end
end LeanVM.Guest.B1.VerifySub
