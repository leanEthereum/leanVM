module

public import LeanVM.Ram.Price.Extractor.LinkAsmKit
public import LeanVM.Ram.Price.Extractor.AsmSponge

/-!
# Compiled prices within the models: the sponge, the seed, the skeleton's replay

The compiled prices of `AS/Fast/Sponge.lean` (`ram_compile`, `Ram/Extractor/CompiledSponge.lean`)
within the models of `AsmSponge.lean`, on a dictionary whose forward table holds packed states
(`FwdOK`, kept by `fwdIndexD`) and a sponge the replay reaches (`SpOK`):

* the keys: `tagKey` within `gTagKey`, `packLanes` within `gPack`, `unpackState` within
  `gUnpack`, a forward lookup `fwdD` within `gFwd` (`22000`);
* **`bytecodeWordsF_price_le`**, **`seedD_price_le`**: within `bytecodeWordsM_le`'s and
  `seedM_le`'s bounds, `absorbBlockD` within `absorbBlockM`;
* the duplex `542600` (the compiled `pendingLanes`, recomputed for each rate lane, costs `12994`;
  the models `pendingLanesM`, `duplexM` are above), hence **`skelReplayD_price_le`**:
  `skelOpC = 1125000` an operation (`skelOpM 64 = 1181448`), with at most `64` roots;
* **`skelReplayD_roots`**: a replay appends its skeleton's commitments' shapes (`commitShapes`).
-/

namespace LeanVM.Ram.Price.Ext

open LeanVM.Ram.Price LeanVM.Ram.Auto LeanVM.Ram.Extractor
open LeanVM.Cost (PrimitiveOperation)
open LeanVM.Machine (limbs)
open LeanVM.Extraction.AS.Direct LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Sound

@[expose] public section

/-! ## Generic -/

theorem limbs_le_of_lt {x k : ℕ} (hk : 1 ≤ k) (h : x < 2 ^ (64 * k)) : limbs x ≤ k :=
  (LeanVM.Cost.limbs_le_iff hk).2 h

theorem lt_pow_of_lt {x a b : ℕ} (h : x < 2 ^ a) (hab : a ≤ b) : x < 2 ^ b :=
  lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) hab)

theorem lt_pow_of_le {x a b : ℕ} (h : x ≤ 2 ^ a) (hab : a < b) : x < 2 ^ b :=
  lt_of_le_of_lt h (Nat.pow_lt_pow_right (by omega) hab)

theorem shl_lt {k a s b : ℕ} (hk : k < 2 ^ a) (h : a + s ≤ b) : k <<< s < 2 ^ b := by
  rw [Nat.shiftLeft_eq]
  calc k * 2 ^ s < 2 ^ a * 2 ^ s := Nat.mul_lt_mul_of_pos_right hk (Nat.two_pow_pos s)
    _ = 2 ^ (a + s) := (pow_add _ _ _).symm
    _ ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) h

theorem xor_lt_pow {x y n : ℕ} (hx : x < 2 ^ n) (hy : y < 2 ^ n) : x ^^^ y < 2 ^ n :=
  Nat.xor_lt_two_pow hx hy

theorem flatten_map_length_le {α β : Type} (f : α → List β) {k : ℕ}
    (h : ∀ x, (f x).length ≤ k) : ∀ l : List α, (l.map f).flatten.length ≤ k * l.length
  | [] => by simp
  | x :: l => by
    have := flatten_map_length_le f h l
    have := h x
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
    rw [Nat.mul_succ]
    omega

/-- `Array.ofFn`'s loop from `i`, entry `j` within `g j` and a closure. -/
theorem ofFnFrom_leF {α : Type} {n : ℕ} (f : Fin n → α) (pf : Fin n → ℕ) (g : ℕ → ℕ)
    (hn : n < 2 ^ 64) (h : ∀ j, pf j ≤ g j + capture cap) :
    ∀ k i, n - i = k →
      LeanVM.Cost.Rewrite.ofFnFrom.c0.price f pf i ≤ sumTo (fun t ↦ g (i + t) + step) k + stop
  | 0, i, hk => by
    have := op_lt_le_word (a := i) hn
    rw [LeanVM.Cost.Rewrite.ofFnFrom.c0.price_eq,
      dite_eq_right_of_eq_false (by simp; omega)]
    simp only [sumTo]
    kit_omega
  | k + 1, i, hk => by
    have ih := ofFnFrom_leF f pf g hn h k (i + 1) (by omega)
    have := op_lt_le_word (a := i) hn
    have := op_le_word (o := .add) (a := i) (b := 1) (by omega) (by decide)
    have hi := h ⟨i, by omega⟩
    dsimp only at hi
    have e : (fun t ↦ g (i + (t + 1)) + step) = fun t ↦ g (i + 1 + t) + step := by
      funext t; congr 2; omega
    rw [LeanVM.Cost.Rewrite.ofFnFrom.c0.price_eq, dite_eq_left_of_eq_true (by simp; omega),
      sumTo_succ', e]
    simp only [show n - (i + 1) < n - i by omega, ↓reduceIte, Nat.add_zero]
    kit_omega

theorem optCases_le {α : Type} {o : Option α} {f : α → ℕ} {c : ℕ} (h : ∀ v, f v ≤ c) :
    Option.casesOn (motive := fun _ ↦ ℕ) o 0 f ≤ c := by
  cases o
  · exact Nat.zero_le _
  · exact h _

theorem sponge_ofFnFrom_length {α : Type} {n : ℕ} (f : Fin n → α) :
    (LeanVM.Cost.Rewrite.ofFnFrom f 0).length = n := by
  rw [LeanVM.Cost.Rewrite.ofFnFrom_eq f n 0 (by omega)]
  simp

/-- The constants this file reads. -/
theorem sponge_atoms : closure 0 = 20 ∧ closure 1 = 32 ∧ closure 2 = 44 ∧ closure 3 = 56 ∧
    arrToList 25 = 829 ∧ fetch = 6 ∧ put = 6 ∧ arrOfList 25 = 659 ∧ field = 18 ∧ arrGet = 41 ∧
    dget = 103 ∧
    ctor 3 = 49 ∧ ctor 4 = 61 ∧ arrOfList 4 = 134 ∧ loop 4 0 = 2005 ∧ loop 0 0 = 249 ∧
    nth 15 = 7273 ∧ loop 64 0 = 28345 ∧ call 4 = 69 ∧ capture 0 = 0 ∧ capture 1 = 17 ∧
    capture 2 = 34 ∧ capture 3 = 51 ∧ gTagKey = 256 ∧ gPack = 8192 ∧ gUnpack = 32768 ∧
    gFwd = 32768 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `omega` with the kit's and this file's constants. -/
macro "sp_omega" : tactic => `(tactic| (have := kit_atoms; have := sponge_atoms; omega))

/-- `omega` after unfolding every named price to its value. -/
macro "px_omega" : tactic => `(tactic| (
  simp only [ctor, closure, field, letIn, leaf, fetch, put, fields, LeanVM.Ram.Price.case, call,
    body, capture, apply, word, arrGet, arrOfList, arrToList, arrReplicate, A, step, stop, lam,
    cap] at *
  omega))

/-! ## Keys -/

/-- `tagKey t k` on a tag and a packed state. -/
theorem sponge_tagKey_price_le {t k : ℕ} (ht : t < 256) (hk : k < 2 ^ (64 * 25)) :
    tagKey.c0.price t k ≤ gTagKey := by
  have h1 : k <<< 8 < 2 ^ (64 * 26) := shl_lt hk (by norm_num)
  have h2 : (k <<< 8) ^^^ t < 2 ^ (64 * 26) :=
    xor_lt_pow h1 (lt_pow_of_lt (show t < 2 ^ 8 by omega) (by norm_num))
  have h3 : (k <<< 8) &&& t < 2 ^ (64 * 26) := lt_of_le_of_lt Nat.and_le_left h1
  have := limbs_le_of_lt (by decide) h1
  have := limbs_le_of_lt (by decide) h2
  have := limbs_le_of_lt (by decide) h3
  have := limbs_le_of_lt (by decide) (xor_lt_pow h2 h3)
  have := limbs_le_of_lt (k := 26) (by decide) (lt_pow_of_lt hk (by norm_num))
  have := limbs_le_of_lt (k := 1) (by decide) (lt_pow_of_lt (show t < 2 ^ 8 by omega)
    (by norm_num))
  have : limbs 8 = 1 := limbs_eq_one (by decide)
  rw [tagKey.c0.price_eq]
  simp only [op, opBody, LeanVM.Machine.Op.price, LeanVM.Machine.Op.eval, fetch, put, body, leaf, A,
    gTagKey]
  omega

/-- A product: its operands' limbs' product or its result's. -/
theorem op_mul_le {a b ka kb kr : ℕ} (ha : limbs a ≤ ka) (hb : limbs b ≤ kb)
    (hr : limbs (a * b) ≤ kr) : op .multiply a b ≤ 18 + max kr (ka * kb) := by
  have := max_le_max hr (Nat.mul_le_mul ha hb)
  simp only [op, opBody, LeanVM.Machine.Op.price, LeanVM.Machine.Op.eval, fetch, put, A]
  omega

/-- A primitive priced by its operands' and result's limbs (`+`, `-`, `&&&`, `^^^`, the
shifts), all at most `k`. -/
theorem op_basic_le {o : PrimitiveOperation} {a b k : ℕ}
    (ho : o = .add ∨ o = .truncatedSubtract ∨ o = .bitwiseAnd ∨ o = .bitwiseXor ∨
      o = .shiftLeft ∨ o = .shiftRight)
    (ha : limbs a ≤ k) (hb : limbs b ≤ k)
    (hr : ∀ p : LeanVM.Machine.Op, limbs (p.eval a b) ≤ k) :
    op o a b ≤ 18 + k := by
  have h1 := hr .add; have h2 := hr .sub; have h3 := hr .and; have h4 := hr .xor
  have h5 := hr .shiftLeft; have h6 := hr .shiftRight
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [op, opBody, LeanVM.Machine.Op.price, fetch, put, A] <;> omega

/-- `packLanes l`, at most `25` lanes. -/
theorem packLanes_price_le : ∀ l : List UInt64, l.length ≤ 25 →
    packLanes.c0.price l ≤ 250 * l.length + 54
  | [], _ => by rw [packLanes.c0.price_eq]; dsimp only; sp_omega
  | a :: l, hl => by
    simp only [List.length_cons] at hl
    have ih := packLanes_price_le l (by omega)
    have hP := limbs_le_of_lt (by omega)
      (lt_pow_of_lt (packLanes_lt l) (show 64 * l.length ≤ 64 * (l.length + 1) by omega))
    have hs := packLanes_lt (a :: l)
    simp only [packLanes, List.length_cons] at hs
    have hm := limbs_le_of_lt (by omega) (lt_of_le_of_lt (Nat.le_add_left _ _) hs)
    have hs' := limbs_le_of_lt (by omega) hs
    have ha := limbs_le_of_lt (k := 1) (by omega) a.toNat_lt
    have h64 : limbs (2 ^ 64) ≤ 2 := limbs_le_of_lt (by omega) (by norm_num)
    have e1 : op .shiftLeft 1 64 ≤ 20 := by
      have : limbs (1 <<< 64) ≤ 2 := limbs_le_of_lt (by omega) (by norm_num)
      have : limbs 1 = 1 := limbs_eq_one (by decide)
      have : limbs 64 = 1 := limbs_eq_one (by decide)
      simp only [op, opBody, LeanVM.Machine.Op.price, LeanVM.Machine.Op.eval, fetch, put, A]
      omega
    have e2 := op_mul_le h64 hP hm
    have e3 : op .add a.toNat (2 ^ 64 * packLanes l) ≤ 18 + (l.length + 1) := by
      simp only [op, opBody, LeanVM.Machine.Op.price, LeanVM.Machine.Op.eval, fetch, put, A]
      omega
    rw [packLanes.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte]
    sp_omega

/-- `unpackState n`, `n` a packed state. -/
theorem unpackState_price_le {n : ℕ} (hn : n < 2 ^ (64 * 25)) :
    unpackState.c0.price n ≤ 14097 := by
  have hl (i : Fin 25) : laneOf.c0.price n i ≤ 133 := by
    have h1 : n >>> (64 * (i : ℕ)) < 2 ^ (64 * 25) := lt_of_le_of_lt (Nat.shiftRight_le _ _) hn
    have := limbs_le_of_lt (by omega) h1
    have := limbs_le_of_lt (by omega)
      (lt_of_le_of_lt (Nat.and_le_left (m := 18446744073709551615)) h1)
    have := limbs_le_of_lt (k := 25) (by omega) hn
    have := limbs_le_of_lt (k := 1) (by omega) (show 64 * (i : ℕ) < 2 ^ 64 by omega)
    have : limbs 18446744073709551615 = 1 := limbs_eq_one (by decide)
    have := op_le_word (o := .multiply) (a := 64) (b := i) (by omega) (by omega)
    have e1 : op .shiftRight n (64 * (i : ℕ)) ≤ 43 := by
      simp only [op, opBody, LeanVM.Machine.Op.price, LeanVM.Machine.Op.eval, fetch, put, A]; omega
    have e2 : op .bitwiseAnd (n >>> (64 * (i : ℕ))) 18446744073709551615 ≤ 43 := by
      simp only [op, opBody, LeanVM.Machine.Op.price, LeanVM.Machine.Op.eval, fetch, put, A]; omega
    rw [laneOf.c0.price_eq]
    sp_omega
  have := ofFnFrom_zero_le (fun i : Fin 25 ↦ laneOf n i)
    (fun i ↦ unpackState.c0.lam0.price n i + capture 1) (c := 84) (by norm_num) fun i ↦ by
      rw [unpackState.c0.lam0.price_eq]; have := hl i; sp_omega
  rw [unpackState.c0.price_eq, sponge_ofFnFrom_length]
  simp only [loop] at this
  sp_omega

/-- The table `tagFwd` holds packed states plus one, or nothing. -/
def FwdOK (d : Dict) : Prop := ∀ k, d.get (tagKey tagFwd k) ≤ 2 ^ (64 * 25)

theorem fwdOK_empty : FwdOK Dict.empty := fun _ ↦ by rw [Dict.get_empty]; exact Nat.zero_le _

theorem fwdOK_fwdIndexD : ∀ (qs : List (Common.PermutationQuery KeccakState × KeccakState))
    {d : Dict}, FwdOK d → FwdOK (fwdIndexD qs d)
  | [], _, h => h
  | (q, y) :: qs, d, h => by
    refine fwdOK_fwdIndexD qs fun k ↦ ?_
    cases q with
    | inverse z => exact h k
    | forward z =>
      simp only [fwdStepD]
      split_ifs
      · rw [get_set_tagKey d (by decide) (by decide)]
        split_ifs
        · have := packLanes_lt y.toList
          rw [Vector.length_toList] at this
          unfold packState
          omega
        · exact h k
      · exact h k

theorem packState_lt (x : KeccakState) : packState x < 2 ^ (64 * 25) := by
  have := packLanes_lt x.toList
  rwa [Vector.length_toList] at this

theorem tagKey_succ_le {t k a : ℕ} (ht : t < 256) (hk : k < 2 ^ a) :
    tagKey t k + 1 ≤ 2 ^ (a + 8) := by
  rw [tagKey_eq ht]
  calc k * 256 + t + 1 ≤ (k + 1) * 256 := by omega
    _ ≤ 2 ^ a * 2 ^ 8 := Nat.mul_le_mul_right _ hk
    _ = 2 ^ (a + 8) := (pow_add _ _ _).symm

/-- **`fwdD d x`**: the state packed, its key, the entry read, the answer unpacked. -/
theorem fwdD_price_le {d : Dict} (hd : FwdOK d) (x : KeccakState) :
    fwdD.c0.price d x ≤ 22000 := by
  have hx := packState_lt x
  have hp := packLanes_price_le x.toList (by simp)
  have ht := sponge_tagKey_price_le (t := tagFwd) (by decide) hx
  have hg := dictGet_le (k := tagKey tagFwd (packState x))
    (lt_pow_of_le (tagKey_succ_le (by decide) hx) (by norm_num [keyLimbs]))
  have hv : d.get (tagKey tagFwd (packState x)) < 2 ^ (64 * 26) :=
    lt_pow_of_le (hd (packState x)) (by norm_num)
  have l1 := limbs_le_of_lt (by omega) hv
  have l2 := limbs_le_of_lt (by omega) (lt_of_le_of_lt (Nat.sub_le _ 1) hv)
  have l3 := limbs_le_of_lt (k := 26) (by omega)
    (show d.get (tagKey tagFwd (packState x)) ^^^ 0 < _ by rw [Nat.xor_zero]; exact hv)
  have : limbs 0 = 1 := limbs_eq_one (by decide)
  have : limbs 1 = 1 := limbs_eq_one (by decide)
  have e1 : op .equal (d.get (tagKey tagFwd (packState x))) 0 ≤ 47 := by
    simp only [op, opBody, LeanVM.Machine.Op.price, LeanVM.Machine.Op.eval, fetch, put, A]; omega
  have e2 : op .truncatedSubtract (d.get (tagKey tagFwd (packState x))) 1 ≤ 44 := by
    simp only [op, opBody, LeanVM.Machine.Op.price, LeanVM.Machine.Op.eval, fetch, put, A]; omega
  rw [fwdD.c0.price_eq]
  simp only [Vector.length_toList] at hp
  split_ifs with h0
  · sp_omega
  · have := unpackState_price_le (n := d.get (tagKey tagFwd (packState x)) - 1) (by
      have := hd (packState x); omega)
    sp_omega

/-! ## The duplex -/

/-- A sponge the replay reaches: at most `rateScalars` pending scalars, their tags words. -/
def SpOK (sp : Sponge) : Prop := sp.pending.length ≤ 4 ∧ ∀ p ∈ sp.pending, p.2 < 2 ^ 64

/-- `f` mapped then flattened, `f` of at most `k` values, each within `c` and a closure. -/
theorem mapFlatten_le {α β : Type} (f : α → List β) (pf : α → ℕ) {c k : ℕ} (l : List α)
    (hk : ∀ x, (f x).length ≤ k) (hc : ∀ x ∈ l, pf x ≤ c + capture cap) :
    List.map.c0.price f pf l + List.flatten.c0.price (l.map f) ≤
      loop l.length c + loop (k * l.length) 0 + loop l.length stop := by
  have := map_le f pf l hc
  have hf := flatten_le (l.map f)
  have := loop_mono (c := 0) (flatten_map_length_le f hk l) le_rfl
  rw [List.length_map] at hf
  omega

/-- `pendingLanes`'s shape: a map of four lanes a scalar, flattened. -/
theorem pendingLanes_shape {f : E × ℕ → List UInt64} {pf : E × ℕ → ℕ} {pending : List (E × ℕ)}
    (hl : pending.length ≤ 4) (hk : ∀ x, (f x).length ≤ 4)
    (hc : ∀ x ∈ pending, pf x ≤ 148 + capture cap) :
    closure 0 + List.map.c0.price f pf pending + call 2 + List.flatten.c0.price
      (pending.map f) + call 1 + body ≤ 12994 := by
  have h := mapFlatten_le f pf pending hk hc
  have h1 := loop_mono (c := 148) hl le_rfl
  have h2 := loop_mono (c := 0) (show 4 * pending.length ≤ 16 by omega) le_rfl
  have h3 := loop_mono (c := stop) hl le_rfl
  simp only [loop] at h h1 h2 h3
  sp_omega

/-- `pendingLanes`: four lanes a scalar. -/
theorem pendingLanes_price_le {pending : List (E × ℕ)} (hl : pending.length ≤ 4)
    (ht : ∀ p ∈ pending, p.2 < 2 ^ 64) : pendingLanes.c0.price pending ≤ 12994 := by
  rw [pendingLanes.c0.price_eq]
  exact pendingLanes_shape hl (fun x ↦ by cases x; simp) fun x hx ↦ by
    obtain ⟨a, b⟩ := x
    have := op_le_word (o := .bitwiseAnd) (ht _ hx) (show 18446744073709551615 < 2 ^ 64 by
      norm_num)
    rw [pendingLanes.c0.lam0.price_eq]
    dsimp only at this ⊢
    sp_omega

/-- `duplexInput sp`: per rate lane, `pendingLanes` recomputed and walked. -/
theorem duplexInput_price_le {sp : Sponge} (h : SpOK sp) :
    duplexInput.c0.price sp ≤ 520297 := by
  rw [duplexInput.c0.price_eq, sponge_ofFnFrom_length]
  calc _ ≤ closure 1 + loop 25 20332 + call 3 + arrOfList 25 + body := by
        gcongr
        refine ofFnFrom_zero_le _ _ (by norm_num) fun i ↦ ?_
        have := op_lt_le_word (a := i) (show 16 < 2 ^ 64 by norm_num)
        have := pendingLanes_price_le h.1 h.2
        rw [duplexInput.c0.lam0.price_eq]
        split_ifs with hi
        · have := (getD_le (pendingLanes sp.pending) (i := i) (by omega) 0).trans
            (nth_mono (show (i : ℕ) ≤ 15 by omega))
          sp_omega
        · sp_omega
    _ ≤ 520297 := by simp only [loop]; sp_omega

/-- `duplexD d sp`: the input, the lookup. -/
theorem duplexD_price_le {d : Dict} (hd : FwdOK d) {sp : Sponge} (h : SpOK sp) :
    duplexD.c0.price d sp ≤ 542600 := by
  have := duplexInput_price_le h
  have := fwdD_price_le hd (duplexInput sp)
  rw [duplexD.c0.price_eq]
  rcases fwdD d (duplexInput sp) with _ | v <;> dsimp only <;> sp_omega

theorem duplexD_some {d : Dict} {sp v : Sponge} (h : duplexD d sp = some v) :
    v.pending = [] ∧ v.ground = sp.ground := by
  unfold duplexD at h
  split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
  subst h
  exact ⟨rfl, rfl⟩

theorem spOK_of_duplexD {d : Dict} {sp v : Sponge} (h : duplexD d sp = some v) : SpOK v := by
  have := (duplexD_some h).1
  exact ⟨by simp [this], by simp [this]⟩

/-- `absorbD d sp x tag`: a duplex if the pending list is full, the scalar appended. -/
theorem absorbD_price_le {d : Dict} (hd : FwdOK d) {sp : Sponge} (h : SpOK sp) (x : E)
    (tag : ℕ) : absorbD.c0.price d sp x tag ≤ 545400 := by
  have h1 := (length_le sp.pending (by have := h.1; omega)).trans (loop_mono h.1 le_rfl)
  have h2 := (append_le [(x, tag)] sp.pending).trans (loop_mono h.1 le_rfl)
  have h3 := op_le_word (o := .equal) (a := sp.pending.length) (b := rateScalars)
    (by have := h.1; omega) (by decide)
  have h4 := duplexD_price_le hd h
  rw [absorbD.c0.price_eq]
  split_ifs
  · rcases hv : duplexD d sp with _ | v
    · dsimp only; sp_omega
    · have := append_le [(x, tag)] v.pending
      rw [(duplexD_some hv).1, List.length_nil] at this
      dsimp only
      rw [(duplexD_some hv).1]
      sp_omega
  · sp_omega

theorem spOK_of_absorbD {d : Dict} {sp v : Sponge} {x : E} {tag : ℕ} (h : SpOK sp)
    (ht : tag < 2 ^ 64) (hv : absorbD d sp x tag = some v) : SpOK v := by
  unfold absorbD at hv
  split_ifs at hv with hl
  · rcases hw : duplexD d sp with _ | w
    · rw [hw] at hv; cases hv
    · rw [hw] at hv
      cases hv
      have := (duplexD_some hw).1
      refine ⟨by simp [this], fun p hp ↦ ?_⟩
      simp only [this, List.nil_append, List.mem_singleton] at hp
      subst hp
      exact ht
  · cases hv
    have := h.1
    simp only [rateScalars] at hl
    refine ⟨by simp only [List.length_append, List.length_singleton]; omega, fun p hp ↦ ?_⟩
    rcases List.mem_append.1 hp with hp | hp
    · exact h.2 p hp
    · simp only [List.mem_singleton] at hp; subst hp; exact ht

/-- `squeezeD d sp`: the ground challenge, or a duplex. -/
theorem squeezeD_price_le {d : Dict} (hd : FwdOK d) {sp : Sponge} (h : SpOK sp) :
    squeezeD.c0.price d sp ≤ 543000 := by
  have := duplexD_price_le hd h
  rw [squeezeD.c0.price_eq]
  rcases sp.ground with _ | g
  · rcases duplexD d sp with _ | v <;> dsimp only <;> sp_omega
  · dsimp only; sp_omega

theorem spOK_of_squeezeD {d : Dict} {sp : Sponge} {c : E × Sponge} (h : SpOK sp)
    (hc : squeezeD d sp = some c) : SpOK c.2 := by
  unfold squeezeD at hc
  split at hc
  · cases hc; exact h
  · split at hc
    · cases hc; exact spOK_of_duplexD ‹_›
    · cases hc

/-- `absorbNonceD d sp n`: an absorption, a duplex. -/
theorem absorbNonceD_price_le {d : Dict} (hd : FwdOK d) {sp : Sponge} (h : SpOK sp) (n : E) :
    absorbNonceD.c0.price d sp n ≤ 1088700 := by
  have := absorbD_price_le hd h n dsPowNonce
  rw [absorbNonceD.c0.price_eq]
  rcases hv : absorbD d sp n dsPowNonce with _ | v
  · dsimp only; sp_omega
  · have := duplexD_price_le hd (spOK_of_absorbD h (by decide) hv)
    dsimp only
    rcases duplexD d v with _ | w <;> dsimp only <;> sp_omega

theorem spOK_of_absorbNonceD {d : Dict} {sp : Sponge} {n : E} {c : UInt64 × Sponge}
    (hc : absorbNonceD d sp n = some c) : SpOK c.2 := by
  unfold absorbNonceD at hc
  split at hc
  · split at hc
    · cases hc
      have := (duplexD_some ‹_›).1
      exact ⟨by simp [this], by simp [this]⟩
    · cases hc
  · cases hc

/-! ## The skeleton's replay -/

/-- A replay operation's price, the dearest (a commitment: two absorptions and the roots'
append). -/
def skelOpC : ℕ := 1125000

theorem skelLam0_price_le (x : E) (r : List EvP × VerifierProgramState) :
    skelReplayDC.lam0.price x r + capture 1 ≤ 214 := by
  rw [skelReplayDC.lam0.price_eq]; sp_omega

theorem skelLam1_price_le (c : E × Sponge) (r : List EvP × VerifierProgramState) :
    skelReplayDC.lam1.price c r + capture 1 ≤ 232 := by
  rw [skelReplayDC.lam1.price_eq]; sp_omega

theorem skelLam2_price_le (r : List EvP × VerifierProgramState) :
    skelReplayDC.lam2.price r + capture 0 ≤ 172 := by
  rw [skelReplayDC.lam2.price_eq]; sp_omega

theorem digestFromHalves_price_le (h : E × E) :
    KeccakHash.digestFromHalves.c0.price h ≤ 451 := by
  rw [KeccakHash.digestFromHalves.c0.price_eq]; sp_omega

/-- **The skeleton's replay**: at most `skelOpC` an operation, its sponge reachable, at most
`64` roots in all. -/
theorem skelReplayD_price_le {d : Dict} (hd : FwdOK d) : ∀ (sk : List Op)
    (s : VerifierProgramState), SpOK s.sponge →
      s.roots.length + (commitShapes sk).length ≤ 64 →
      skelReplayDC.price d sk s ≤ sk.length * skelOpC + 116
  | [], s, _, _ => by rw [skelReplayDC.price_eq]; dsimp only; sp_omega
  | op :: sk, ⟨sp, stream, openings, roots⟩, hs, hr => by
    have ih := skelReplayD_price_le hd sk
    have hO (f : List EvP × VerifierProgramState → List EvP × VerifierProgramState)
        (pf : List EvP × VerifierProgramState → ℕ) (c : ℕ) (h : ∀ r, pf r ≤ c) o :=
      optionMap_le f pf o h
    rw [skelReplayDC.price_eq]
    unfold skelOpC at ih ⊢
    cases op with
    | read =>
      dsimp only at hs hr ⊢
      simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte]
      rcases stream with _ | ⟨x, xs⟩
      · dsimp only; sp_omega
      rcases hg : sp.ground with _ | g
      · have hA := absorbD_price_le hd hs x dsObserve
        dsimp only
        rcases hv : absorbD d sp x dsObserve with _ | v
        · dsimp only; sp_omega
        · have := ih ⟨v, xs, openings, roots⟩ (spOK_of_absorbD hs (by decide) hv)
            (by simpa [commitShapes] using hr)
          have := hO (fun r ↦ ((some x, none) :: r.1, r.2))
            (fun r ↦ skelReplayDC.lam0.price x r + capture 1) _ (skelLam0_price_le x)
            (skelReplayD d sk ⟨v, xs, openings, roots⟩)
          dsimp only
          sp_omega
      · dsimp only; sp_omega
    | sample =>
      dsimp only at hs hr ⊢
      simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte]
      have hS := squeezeD_price_le hd hs
      rcases hv : squeezeD d sp with _ | c
      · dsimp only; sp_omega
      · have := ih ⟨c.2, stream, openings, roots⟩ (spOK_of_squeezeD hs hv)
          (by simpa [commitShapes] using hr)
        have := hO (fun r ↦ ((none, some c.1) :: r.1, r.2))
          (fun r ↦ skelReplayDC.lam1.price c r + capture 1) _ (skelLam1_price_le c)
          (skelReplayD d sk ⟨c.2, stream, openings, roots⟩)
        dsimp only
        sp_omega
    | grind b =>
      dsimp only at hs hr ⊢
      simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte]
      rcases stream with _ | ⟨x, xs⟩
      · dsimp only; sp_omega
      rcases hg : sp.ground with _ | g
      · have hA := absorbNonceD_price_le hd hs x
        dsimp only
        rcases hv : absorbNonceD d sp x with _ | c
        · dsimp only; sp_omega
        · have := ih ⟨c.2, xs, openings, roots⟩ (spOK_of_absorbNonceD hv)
            (by simpa [commitShapes] using hr)
          have := hO (fun r ↦ ((none, none) :: r.1, r.2))
            (fun r ↦ skelReplayDC.lam2.price r + capture 0) _ skelLam2_price_le
            (skelReplayD d sk ⟨c.2, xs, openings, roots⟩)
          dsimp only
          sp_omega
      · dsimp only; sp_omega
    | commit h w =>
      dsimp only at hs hr ⊢
      simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte]
      simp only [commitShapes, List.length_cons] at hr
      rcases stream with _ | ⟨x, _ | ⟨y, ys⟩⟩
      · dsimp only; sp_omega
      · dsimp only; sp_omega
      rcases hg : sp.ground with _ | g
      · have hA := absorbD_price_le hd hs x dsObserve
        dsimp only
        rcases hv : absorbD d sp x dsObserve with _ | v
        · dsimp only; sp_omega
        have hv' := spOK_of_absorbD hs (by decide) hv
        have hB := absorbD_price_le hd hv' y dsObserve
        dsimp only
        rcases hw : absorbD d v y dsObserve with _ | u
        · dsimp only; sp_omega
        have hl : (roots ++ [(KeccakHash.digestFromHalves (x, y), h, w)]).length +
            (commitShapes sk).length ≤ 64 := by
          rw [List.length_append, List.length_singleton]
          omega
        have hR := ih ⟨u, ys, openings, roots ++ [(KeccakHash.digestFromHalves (x, y), h, w)]⟩
          (spOK_of_absorbD hv' (by decide) hw) hl
        have := hO (fun r ↦ ((none, none) :: r.1, r.2))
          (fun r ↦ skelReplayDC.lam2.price r + capture 0) _ skelLam2_price_le
          (skelReplayD d sk ⟨u, ys, openings, roots ++
            [(KeccakHash.digestFromHalves (x, y), h, w)]⟩)
        have := digestFromHalves_price_le (x, y)
        have := (append_le [(KeccakHash.digestFromHalves (x, y), h, w)] roots).trans
          (loop_mono (show roots.length ≤ 64 by omega) le_rfl)
        dsimp only
        sp_omega
      · dsimp only; sp_omega
    | query =>
      dsimp only at hs hr ⊢
      simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte]
      rcases openings with _ | ⟨o, os⟩
      · dsimp only; sp_omega
      · have := ih ⟨sp, stream, os, roots⟩ hs (by simpa [commitShapes] using hr)
        have := hO (fun r ↦ ((none, none) :: r.1, r.2))
          (fun r ↦ skelReplayDC.lam2.price r + capture 0) _ skelLam2_price_le
          (skelReplayD d sk ⟨sp, stream, os, roots⟩)
        dsimp only
        sp_omega

/-- **The replay's roots**: it appends its skeleton's commitments' shapes, and keeps the sponge
reachable. -/
theorem skelReplayD_roots {d : Dict} : ∀ (sk : List Op) (s : VerifierProgramState)
    (r : List EvP × VerifierProgramState), skelReplayD d sk s = some r →
      r.2.roots.map Prod.snd = s.roots.map Prod.snd ++ commitShapes sk ∧
        (SpOK s.sponge → SpOK r.2.sponge)
  | [], s, r, h => by
    simp only [skelReplayD, Option.some.injEq] at h
    subst h
    exact ⟨by simp [commitShapes], id⟩
  | op :: sk, ⟨sp, stream, openings, roots⟩, r, h => by
    cases op with
    | read =>
      rcases stream with _ | ⟨x, xs⟩
      · simp [skelReplayD] at h
      rcases hg : sp.ground with _ | g
      · rcases hv : absorbD d sp x dsObserve with _ | v
        · simp [skelReplayD, hg, hv] at h
        · simp only [skelReplayD, hg, hv, Option.map_eq_some_iff] at h
          obtain ⟨r', h', rfl⟩ := h
          obtain ⟨e, hs⟩ := skelReplayD_roots sk _ r' h'
          exact ⟨by simpa [commitShapes] using e,
            fun h0 ↦ hs (spOK_of_absorbD h0 (by decide) hv)⟩
      · simp [skelReplayD, hg] at h
    | sample =>
      simp only [skelReplayD] at h
      rcases hv : squeezeD d sp with _ | c
      · simp [hv] at h
      · simp only [hv, Option.map_eq_some_iff] at h
        obtain ⟨r', h', rfl⟩ := h
        obtain ⟨e, hs⟩ := skelReplayD_roots sk _ r' h'
        exact ⟨by simpa [commitShapes] using e, fun h0 ↦ hs (spOK_of_squeezeD h0 hv)⟩
    | grind b =>
      rcases stream with _ | ⟨x, xs⟩
      · simp [skelReplayD] at h
      rcases hg : sp.ground with _ | g
      · rcases hv : absorbNonceD d sp x with _ | c
        · simp [skelReplayD, hg, hv] at h
        · simp only [skelReplayD, hg, hv, Option.map_eq_some_iff] at h
          obtain ⟨r', h', rfl⟩ := h
          obtain ⟨e, hs⟩ := skelReplayD_roots sk _ r' h'
          exact ⟨by simpa [commitShapes] using e, fun _ ↦ hs (spOK_of_absorbNonceD hv)⟩
      · simp [skelReplayD, hg] at h
    | commit ht w =>
      rcases stream with _ | ⟨x0, _ | ⟨x1, xs⟩⟩
      · simp [skelReplayD] at h
      · simp [skelReplayD] at h
      rcases hg : sp.ground with _ | g
      · rcases hv : absorbD d sp x0 dsObserve with _ | v
        · simp [skelReplayD, hg, hv] at h
        rcases hu : absorbD d v x1 dsObserve with _ | u
        · simp [skelReplayD, hg, hv, hu] at h
        simp only [skelReplayD, hg, hv, hu, Option.map_eq_some_iff] at h
        obtain ⟨r', h', rfl⟩ := h
        obtain ⟨e, hs⟩ := skelReplayD_roots sk _ r' h'
        refine ⟨by simpa [commitShapes] using e, fun h0 ↦ hs ?_⟩
        exact spOK_of_absorbD (spOK_of_absorbD h0 (by decide) hv) (by decide) hu
      · simp [skelReplayD, hg] at h
    | query =>
      rcases openings with _ | ⟨o, os⟩
      · simp [skelReplayD] at h
      simp only [skelReplayD, Option.map_eq_some_iff] at h
      obtain ⟨r', h', rfl⟩ := h
      obtain ⟨e, hs⟩ := skelReplayD_roots sk _ r' h'
      exact ⟨by simpa [commitShapes] using e, hs⟩

theorem startState_roots (π : Proof) (seed : KeccakState) : (startState π seed).roots = [] := rfl

theorem spOK_startState (π : Proof) (seed : KeccakState) : SpOK (startState π seed).sponge :=
  ⟨by simp [startState], by simp [startState]⟩

theorem commitShapes_skSizes : commitShapes skSizes = [] := by
  unfold skSizes
  generalize 2 + tables.length = n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, commitShapes, ih]
    intro _ _ h
    cases h

theorem skSizes_length : skSizes.length = 2 + tables.length := List.length_replicate

/-! ## Small constants -/

theorem finOfNat_price_le {a : ℕ} (ha : a < 4) : Fin.ofNat.c0.price a ≤ 47 := by
  have := op_le_word (o := .modulo) (a := a) (b := 4) (by omega) (by decide)
  rw [Fin.ofNat.c0.price_eq]; px_omega

/-- **`publicInputDigest`**: four lanes. -/
theorem publicInputDigest_price_le (input : PublicInput) :
    LeanVM.Ram.Auto.LeanVM.publicInputDigest.c0.price input ≤ 863 := by
  have := finOfNat_price_le (a := 0) (by decide)
  have := finOfNat_price_le (a := 1) (by decide)
  have := finOfNat_price_le (a := 2) (by decide)
  have := finOfNat_price_le (a := 3) (by decide)
  rw [LeanVM.Ram.Auto.LeanVM.publicInputDigest.c0.price_eq]; px_omega

/-- **`startState`**. -/
theorem startState_price_le (π : Proof) (seed : KeccakState) :
    LeanVM.Ram.Auto.LeanVM.Protocol.EndToEnd.Sound.startState.c0.price π seed ≤ 171 := by
  rw [LeanVM.Ram.Auto.LeanVM.Protocol.EndToEnd.Sound.startState.c0.price_eq]; px_omega

/-! ## The bytecode's words -/

theorem layoutFlagWord_price_le (b : Bool) :
    LeanVM.Ram.Auto.LeanVM.Arithmetization.layoutFlagWord.c0.price b ≤ 54 := by
  rw [LeanVM.Ram.Auto.LeanVM.Arithmetization.layoutFlagWord.c0.price_eq]; split <;> px_omega

theorem busEntry_price_le (i : LeanIsaInstruction) :
    LeanVM.Ram.Auto.LeanVM.Arithmetization.busEntry.c0.price i ≤ 2193 := by
  have h0 := finOfNat_price_le (a := 0) (by decide)
  have h1 := finOfNat_price_le (a := 1) (by decide)
  have h2 := finOfNat_price_le (a := 2) (by decide)
  have h3 := finOfNat_price_le (a := 3) (by decide)
  have hf := layoutFlagWord_price_le
  have hd (m : DerefMode) :
      LeanVM.Ram.Auto.LeanVM.Arithmetization.derefFlags.c0.price m ≤ 91 := by
    rw [LeanVM.Ram.Auto.LeanVM.Arithmetization.derefFlags.c0.price_eq]
    cases m <;> dsimp only <;> px_omega
  rw [LeanVM.Ram.Auto.LeanVM.Arithmetization.busEntry.c0.price_eq]
  cases i with
  | deref o1 o2 o3 mode => have := hd mode; dsimp only; px_omega
  | keccak om otail ob8 ocap oout inOdd outOdd outCells =>
    have := hf inOdd; have := hf outOdd; have := hf true; have := hf false
    cases outCells <;> dsimp only <;> px_omega
  | _ => dsimp only; px_omega

/-- `instructionSlots`: its bus entry, sixteen slots. -/
theorem instructionSlots_price_le (i : LeanIsaInstruction) :
    LeanVM.Ram.Auto.LeanVM.Arithmetization.instructionSlots.c0.price i ≤ 3904 := by
  have := busEntry_price_le i
  rw [LeanVM.Ram.Auto.LeanVM.Arithmetization.instructionSlots.c0.price_eq]; px_omega

/-- **The bytecode's words**: within the model (`bytecodeWordsM_le`'s bound). -/
theorem bytecodeWordsF_price_le (prog : LeanIsaProgram) :
    bytecodeWordsFC.price prog ≤ 2 ^ prog.logSize * bcPerM + bcBaseM := by
  have hℓ := prog.logSize_le
  have hN : 2 ^ prog.logSize < 2 ^ 64 :=
    Nat.pow_lt_pow_right (by norm_num) (by unfold maxLogBytecode at hℓ; omega)
  have e1 : op .shiftLeft 1 prog.logSize ≤ 22 := by
    have : limbs (1 <<< prog.logSize) = 1 := limbs_eq_one (by rw [Nat.one_shiftLeft]; exact hN)
    have : limbs 1 = 1 := limbs_eq_one (by decide)
    have : limbs prog.logSize = 1 := limbs_eq_one (by unfold maxLogBytecode at hℓ; omega)
    simp only [op, opBody, LeanVM.Machine.Op.price, LeanVM.Machine.Op.eval]
    px_omega
  rw [bytecodeWordsFC.price_eq, sponge_ofFnFrom_length]
  refine le_trans (b := field + 22 + closure 1 + loop (2 ^ prog.logSize) 3902 + call 3 +
    arrOfList (2 ^ prog.logSize) + field + 22 + loop (2 ^ prog.logSize) 0 + call 2 +
    closure 3 + loop 16 0 + call 2 + loop 16 (674 * 2 ^ prog.logSize + 290) + call 2 +
    (loop (16 * 2 ^ prog.logSize) 0 + loop 16 stop) + call 1 + letIn + letIn + body) ?_ ?_
  · gcongr
    · exact ofFnFrom_zero_le _ _ hN fun i ↦ by
        rw [bytecodeWordsFC.lam0.price_eq]
        have := instructionSlots_price_le (prog.instructions i)
        px_omega
    · exact finRangeFrom_le hN _ 0 (Nat.sub_zero _)
    · exact finRangeFrom_le (by norm_num) _ 0 rfl
    · refine (map_le _ _ _ fun s _ ↦ ?_).trans_eq (by rw [List.length_finRange])
      rw [bytecodeWordsFC.lam1.price_eq]
      refine le_trans (b := closure 3 + loop (2 ^ prog.logSize) 235 + call 2 + body + capture 3)
        ?_ ?_
      · gcongr
        refine (map_le _ _ _ fun i _ ↦ ?_).trans_eq (by rw [List.length_finRange])
        rw [bytecodeWordsFC.lam1.lam0.price_eq]
        px_omega
      · simp only [loop]
        px_omega
    · refine (flatten_le _).trans (Nat.add_le_add (loop_mono ?_ le_rfl) (loop_mono ?_ le_rfl))
      · refine (flatten_map_length_le _ (k := 2 ^ prog.logSize) (fun s ↦ by simp) _).trans ?_
        rw [List.length_finRange, Nat.mul_comm]
      · simp
  · have h1 := Nat.one_le_two_pow (n := prog.logSize)
    generalize 2 ^ prog.logSize = N at *
    simp only [bcPerM, bcBaseM, gInstr, gSlots, get, loop, Nat.mul_add]
    px_omega

/-! ## Keccak-256 -/

/-- `wordBytes w`: eight bytes. -/
theorem wordBytes_price_le (w : UInt64) :
    LeanVM.Ram.Auto.LeanVM.Protocol.KeccakHash.wordBytes.c0.price w ≤ 7797 := by
  rw [LeanVM.Ram.Auto.LeanVM.Protocol.KeccakHash.wordBytes.c0.price_eq]
  refine le_trans (b := closure 1 + loop 8 0 + call 2 + loop 8 16 + call 2 + body) ?_
    (by simp only [loop]; px_omega)
  gcongr
  · exact rangeLoop_le 8 [] (by norm_num)
  · refine (map_le _ _ (List.range 8) fun k hk ↦ ?_).trans_eq (by rw [List.length_range])
    have hk := List.mem_range.1 hk
    have := op_le_word (o := .multiply) (a := 8) (b := k) (by norm_num)
      (lt_of_lt_of_le hk (by norm_num))
    have := op_le_word (o := .bitwiseAnd) (a := 8 * k) (b := 18446744073709551615)
      (lt_of_lt_of_le (show 8 * k < 64 by omega) (by norm_num)) (by norm_num)
    rw [LeanVM.Ram.Auto.LeanVM.Protocol.KeccakHash.wordBytes.c0.lam0.price_eq]
    px_omega

/-- `littleEndianLane bytes i`: eight bytes, each a walk to it. -/
theorem littleEndianLane_price_le (bytes : List UInt8) {i : ℕ} (hi : i < 17) :
    LeanVM.Ram.Auto.LeanVM.Protocol.KeccakHash.littleEndianLane.c0.price bytes i ≤
      8 * nth (8 * i + 7) + 8941 := by
  rw [LeanVM.Ram.Auto.LeanVM.Protocol.KeccakHash.littleEndianLane.c0.price_eq]
  refine le_trans (b := closure 2 + loop 8 0 + call 2 + loop 8 (nth (8 * i + 7) + 156) +
    call 3 + body) ?_ (by simp only [loop]; px_omega)
  gcongr
  · exact rangeLoop_le 8 [] (by norm_num)
  · refine (foldl_le _ _ 0 (List.range 8) fun acc k hk ↦ ?_).trans_eq (by rw [List.length_range])
    have hk := List.mem_range.1 hk
    have h64 {x : ℕ} (hx : x < 256) : x < 2 ^ 64 := lt_of_lt_of_le hx (by norm_num)
    have := op_le_word (o := .multiply) (a := 8) (b := i) (h64 (by omega)) (h64 (by omega))
    have := op_le_word (o := .add) (a := 8 * i) (b := k) (h64 (by omega)) (h64 (by omega))
    have := op_le_word (o := .multiply) (a := 8) (b := k) (h64 (by omega)) (h64 (by omega))
    have := op_le_word (o := .bitwiseAnd) (a := 8 * k) (b := 18446744073709551615)
      (h64 (by omega)) (by norm_num)
    have := (getD_le bytes (i := 8 * i + k) (h64 (by omega)) 0).trans
      (nth_mono (show 8 * i + k ≤ 8 * i + 7 by omega))
    rw [LeanVM.Ram.Auto.LeanVM.Protocol.KeccakHash.littleEndianLane.c0.lam0.price_eq]
    px_omega

/-- `absorbBlockD`'s entry `i`: the block's lane `i < 17` read byte by byte. -/
def blockLaneC (i : ℕ) : ℕ := if i < 17 then 8 * nth (8 * i + 7) + 9023 else 15

theorem blockLanes_sum : sumTo (fun t ↦ blockLaneC (0 + t) + step) 25 + stop ≤ 4497287 := by
  decide

/-- **`absorbBlockD d state block`**: within `absorbBlockM`. -/
theorem absorbBlockD_price_le {d : Dict} (hd : FwdOK d) (state : KeccakState)
    (block : List UInt8) : absorbBlockD.c0.price d state block ≤ absorbBlockM := by
  rw [absorbBlockD.c0.price_eq, sponge_ofFnFrom_length]
  refine le_trans (b := closure 2 + 4497287 + call 3 + arrOfList 25 + 22000 + call 2 + body) ?_
    (by rw [sponge_eq.2.1]; px_omega)
  gcongr
  · refine (ofFnFrom_leF _ _ blockLaneC (by norm_num) (fun j ↦ ?_) 25 0 rfl).trans
      blockLanes_sum
    have hj := j.isLt
    have := op_lt_le_word (a := j) (b := 17) (by norm_num)
    rw [absorbBlockD.c0.lam0.price_eq, blockLaneC]
    split_ifs with h
    · have := littleEndianLane_price_le block h
      px_omega
    · px_omega
  · exact fwdD_price_le hd _

/-- A padding closure (`padBlock`'s `modifyHead`): at most `1015`. -/
theorem padStep_le {f : UInt8 → UInt8} {pf : UInt8 → ℕ} (hpf : ∀ x, pf x ≤ 47)
    (a : List UInt8) :
    closure 0 + List.modifyHead.c0.price f pf a + call 2 + body + capture 0 ≤ 1015 := by
  have := modifyHead_le f pf (c := 47) a hpf
  px_omega

/-- `padBlock rem`, at most `135` bytes left. -/
theorem padBlock_price_le {rem : List UInt8} (hl : rem.length ≤ 135) :
    LeanVM.Ram.Auto.LeanVM.Protocol.KeccakHash.padBlock.c0.price rem ≤ 360810 := by
  have h64 : rem.length < 2 ^ 64 := lt_of_le_of_lt hl (by norm_num)
  have hL := (length_le rem h64).trans (loop_mono hl le_rfl)
  rw [LeanVM.Ram.Auto.LeanVM.Protocol.KeccakHash.padBlock.c0.price_eq]
  refine le_trans (b := closure 0 + 22 + closure 0 + loop 135 0 + call 1 + loop 135 0 + call 1 +
    22 + loop 136 0 + call 2 + loop 135 0 + call 2 + (loop 135 0 + 1015 + step) + call 3 +
    (loop 135 0 + 1015 + step) + call 3 + body) ?_ (by simp only [loop]; px_omega)
  gcongr
  · exact op_le_word (by unfold KeccakHash.rate; norm_num) (by norm_num)
  · exact op_le_word (by unfold KeccakHash.rate; norm_num) h64
  · exact (replicate_le _ _ (by unfold KeccakHash.rate; omega)).trans
      (loop_mono (by unfold KeccakHash.rate; omega) le_rfl)
  · exact (append_le _ rem).trans (loop_mono hl le_rfl)
  · refine (modifyTailIdxGo_le _ _ (fun a ↦ ?_) _ _ h64).trans
      (Nat.add_le_add_right (Nat.add_le_add_right (loop_mono hl le_rfl) _) _)
    rw [LeanVM.Ram.Auto.LeanVM.Protocol.KeccakHash.padBlock.c0.lam1.price_eq]
    refine padStep_le (fun x ↦ ?_) a
    rw [LeanVM.Ram.Auto.LeanVM.Protocol.KeccakHash.padBlock.c0.lam1.lam0.price_eq]
    px_omega
  · refine (modifyTailIdxGo_le _ _ (fun a ↦ ?_) _ _ (by unfold KeccakHash.rate; omega)).trans
      (Nat.add_le_add_right (Nat.add_le_add_right
        (loop_mono (by unfold KeccakHash.rate; omega) le_rfl) _) _)
    rw [LeanVM.Ram.Auto.LeanVM.Protocol.KeccakHash.padBlock.c0.lam0.price_eq]
    refine padStep_le (fun x ↦ ?_) a
    rw [LeanVM.Ram.Auto.LeanVM.Protocol.KeccakHash.padBlock.c0.lam0.lam0.price_eq]
    px_omega

theorem seedBlockM_eq : seedBlockM = 4656553 := by
  unfold seedBlockM; rw [sponge_eq.2.1]; rfl

/-- **`absorbWithD`**: `n` whole blocks and the padded last, the data shorter than
`136·(n + 1)`. -/
theorem absorbWithD_price_le {d : Dict} (hd : FwdOK d) : ∀ (n : ℕ) (st : KeccakState)
    (data : List UInt8), n < 2 ^ 64 → data.length < 136 * (n + 1) →
      absorbWithD.c0.price d n st data ≤ n * seedBlockM + 4896456
  | 0, st, data, _, hl => by
    have := padBlock_price_le (rem := data) (by omega)
    have := absorbBlockD_price_le hd st (KeccakHash.padBlock data)
    have := op_eq0_le_word (a := 0) (by norm_num)
    rw [absorbWithD.c0.price_eq, sponge_eq.2.1] at *
    simp only [Nat.rec_zero]
    px_omega
  | n + 1, st, data, hn, hl => by
    have := op_eq0_le_word hn
    have := op_le_word (o := .truncatedSubtract) hn (b := 1) (by decide)
    have := take_le KeccakHash.rate data (by unfold KeccakHash.rate; norm_num)
    have := drop_le KeccakHash.rate data (by unfold KeccakHash.rate; norm_num)
    have := absorbBlockD_price_le hd st (data.take KeccakHash.rate)
    rw [absorbWithD.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    rcases absorbBlockD d st (data.take KeccakHash.rate) with _ | v
    · dsimp only
      rw [seedBlockM_eq, sponge_eq.2.1] at *
      unfold KeccakHash.rate at *
      simp only [loop] at *
      px_omega
    · have := absorbWithD_price_le hd n v (data.drop KeccakHash.rate) (by omega) (by
        rw [List.length_drop]; unfold KeccakHash.rate; omega)
      dsimp only
      rw [seedBlockM_eq, sponge_eq.2.1] at *
      unfold KeccakHash.rate at *
      simp only [loop] at *
      px_omega

/-- **`keccak256D d data`**: its length, `data.length / 136` whole blocks, the padded last. -/
theorem keccak256D_price_le {d : Dict} (hd : FwdOK d) {data : List UInt8}
    (hl : data.length < 2 ^ 64) :
    keccak256D.c0.price d data ≤
      loop data.length 0 + data.length / 136 * seedBlockM + 4897429 := by
  have := length_le data hl
  have := op_le_word (o := .divide) hl (b := KeccakHash.rate) (by unfold KeccakHash.rate; norm_num)
  have := absorbWithD_price_le hd (data.length / KeccakHash.rate) (Vector.replicate 25 0) data
    (lt_of_le_of_lt (Nat.div_le_self _ _) hl) (by unfold KeccakHash.rate; omega)
  rw [keccak256D.c0.price_eq]
  have := optCases_le (o := absorbWithD d (data.length / KeccakHash.rate) (Vector.replicate 25 0)
    data) (c := 483) (f := fun _ ↦ arrGet + arrGet + arrGet + arrGet + ctor 2 + ctor 2 + ctor 2 +
      ctor 2 + arrOfList 4 + ctor 1 + fields 1) (fun _ ↦ by px_omega)
  unfold KeccakHash.rate at *
  px_omega

/-- `seedInput iv pd`. -/
theorem seedInput_price_le (iv pd : Digest256) :
    LeanVM.Ram.Auto.LeanVM.Protocol.Compile.seedInput.c0.price iv pd ≤ 14209 := by
  rw [LeanVM.Ram.Auto.LeanVM.Protocol.Compile.seedInput.c0.price_eq, sponge_ofFnFrom_length]
  refine le_trans (b := closure 2 + loop 25 88 + call 3 + arrOfList 25 + body) ?_
    (by simp only [loop]; px_omega)
  gcongr
  refine ofFnFrom_zero_le _ _ (by norm_num) fun i ↦ ?_
  have hi := i.isLt
  have := op_lt_le_word (a := i) (b := 4) (by norm_num)
  have := op_lt_le_word (a := i) (b := 8) (by norm_num)
  have := op_le_word (o := .truncatedSubtract) (a := i) (b := 4) (by omega) (by norm_num)
  rw [LeanVM.Ram.Auto.LeanVM.Protocol.Compile.seedInput.c0.lam0.price_eq]
  split_ifs <;> px_omega

theorem flatMap_toBytes_length : ∀ l : List K, (l.flatMap K.toBytes).length = 8 * l.length
  | [] => rfl
  | a :: l => by
    rw [List.flatMap_cons, List.length_append, flatMap_toBytes_length l, List.length_cons]
    simp [K.toBytes, KeccakHash.wordBytes]
    ring

theorem bytecodeWordsF_length (prog : LeanIsaProgram) :
    (bytecodeWordsF prog).length = 16 * 2 ^ prog.logSize := by
  simp [bytecodeWordsF, List.length_flatMap]
  omega

/-- **The seed**: within the model (`seedM_le`'s bound), on every dictionary whose forward table
holds packed states. -/
theorem seedD_price_le {d : Dict} (hd : FwdOK d) (prog : LeanIsaProgram) (pd : Digest256) :
    seedDC.price d (bytecodeWordsF prog) pd ≤ 2 ^ prog.logSize * seedPerM + seedBaseM := by
  have hN := bytecodeWordsF_length prog
  have hℓ' := prog.logSize_le
  unfold maxLogBytecode at hℓ'
  have hℓ : 2 ^ prog.logSize ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) hℓ'
  have hdl : (versionTag ++ (bytecodeWordsF prog).flatMap K.toBytes).length =
      9 + 128 * 2 ^ prog.logSize := by
    rw [List.length_append, flatMap_toBytes_length, hN, versionTag_eq]
    simp only [List.length_cons, List.length_nil]
    omega
  rw [seedDC.price_eq]
  refine le_trans (b := ctor 2 + ctor 2 + ctor 2 + ctor 2 + ctor 2 + ctor 2 + ctor 2 + ctor 2 +
    ctor 2 + closure 0 + loop (16 * 2 ^ prog.logSize) 7719 + call 2 +
    (loop (128 * 2 ^ prog.logSize) 0 + loop (16 * 2 ^ prog.logSize) stop) + call 1 + loop 9 0 +
    call 2 + (loop (9 + 128 * 2 ^ prog.logSize) 0 +
      (9 + 128 * 2 ^ prog.logSize) / 136 * seedBlockM + 4897429) + call 2 + 36311 +
    LeanVM.Ram.Price.case + body) ?_ ?_
  · gcongr
    · refine (map_le _ _ _ fun a _ ↦ ?_).trans_eq (by rw [hN])
      rw [seedDC.lam0.price_eq]
      have := wordBytes_price_le a.lane
      px_omega
    · refine (flatten_le _).trans (Nat.add_le_add (loop_mono ?_ le_rfl) (loop_mono ?_ le_rfl))
      · refine (flatten_map_length_le _ (k := 8) (fun a ↦ ?_) _).trans (by rw [hN]; omega)
        simp [K.toBytes, KeccakHash.wordBytes]
      · simp [hN]
    · exact (append_le _ _).trans_eq (by rw [versionTag_eq]; rfl)
    · exact (keccak256D_price_le hd (by rw [hdl]; omega)).trans_eq (by rw [hdl])
    · refine optCases_le fun iv ↦ ?_
      have := seedInput_price_le iv pd
      have := fwdD_price_le hd (seedInput iv pd)
      px_omega
  · have h1 := Nat.one_le_two_pow (n := prog.logSize)
    generalize 2 ^ prog.logSize = N at *
    have hb : (9 + 128 * N) / 136 ≤ N := by omega
    have := Nat.mul_le_mul_right seedBlockM hb
    rw [seedBlockM_eq] at this
    rw [seedBlockM_eq, sponge_eq.2.2.1, sponge_eq.2.2.2.1]
    simp only [loop, Nat.mul_add] at *
    px_omega

/-! ## The extractor's two replays -/

/-- **The sizes' replay**, from the start state. -/
theorem skelReplayD_sizes_price_le {d : Dict} (hd : FwdOK d) (π : Proof) (seed : KeccakState) :
    skelReplayDC.price d skSizes (startState π seed) ≤ skSizes.length * skelOpC + 116 :=
  skelReplayD_price_le hd _ _ (spOK_startState π seed) (by
    rw [startState_roots, commitShapes_skSizes]; decide)

/-- **The body's replay**, from where the sizes' replay left: at most `64` commitments. -/
theorem skelReplayD_body_price_le {d : Dict} (hd : FwdOK d) {π : Proof} {seed : KeccakState}
    {r₁ : List EvP × VerifierProgramState}
    (h₁ : skelReplayD d skSizes (startState π seed) = some r₁)
    (sk : List Op) (hc : (commitShapes sk).length ≤ 64) :
    skelReplayDC.price d sk r₁.2 ≤ sk.length * skelOpC + 116 := by
  obtain ⟨e, hs⟩ := skelReplayD_roots _ _ _ h₁
  rw [startState_roots, commitShapes_skSizes] at e
  have : r₁.2.roots.length = 0 := by
    rw [← List.length_map (f := Prod.snd), e]; rfl
  exact skelReplayD_price_le hd _ _ (hs (spOK_startState π seed)) (by omega)

end

end LeanVM.Ram.Price.Ext
