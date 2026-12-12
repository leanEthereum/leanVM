module

import LeanVM.Ram.Price.Extractor.LinkAsmDecode
public import LeanVM.Ram.Price.Extractor.LinkKit
public import LeanVM.Ram.Price.Extractor.AsmKit
public import LeanVM.Ram.Extractor.CompiledUpTo
public import LeanVM.Ram.Extractor.CompiledRunner

/-!
# Compiled prices: the proof's bytes

What the skeleton's replay pays to pass over the proof's bytes (`ram_compile`,
`Ram/Extractor/CompiledDecode.lean`), each walk through the equal form the compiler takes
(`Ram/Extractor/Rewrites.lean`, `Ram/Extractor/Lib.lean`):

* a scalar, **`takeScalar_le`**: three words of eight bytes, each taken in one walk
  (`takeBytesWalk_le`) and folded in one pass (`leWordGo_price_le`);
* an opening's bytes dropped from the back, **`dropBytesBack_le`**: `backByteM` a byte before
  them;
* an opening's positions, **`positionsOf_price_le`**: a round a challenge, a step a position of at
  most `64` bits;
* an opening's length, **`openingLength_price_le`**: at most `256` positions made distinct
  (`eraseDupsLoop_le`, each against the kept ones) and sorted (`distinctPositions_price_le`), the
  siblings of at most `64` levels counted (`levelWalk_price_le`, `siblingCount_price_le`).
-/

namespace LeanVM.Ram.Price.Ext

open LeanVM.Ram.Price LeanVM.Ram.Auto LeanVM.Ram.Extractor
open LeanVM.Ram.Lang (PrimitiveOperation)
open LeanVM.Extraction.AS.Direct LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Sound

@[expose] public section

/-! ## Bytes taken and dropped -/

/-- `leWordGo n bs k acc`, the positions up to `k + n ≤ 8`. -/
theorem leWordGo_price_le : ∀ (n : ℕ) (bs : List UInt8) (k : ℕ) (acc : UInt64), k + n ≤ 8 →
    leWordGo.c0.price n bs k acc ≤ n * 386 + 76
  | 0, bs, k, acc, _ => by
    have := op_eq0_le_word (a := 0) (by norm_num)
    rw [leWordGo.c0.price_eq]
    simp only [Nat.rec_zero]
    price_omega
  | n + 1, [], k, acc, h => by
    have := op_eq0_le_word (a := n + 1) (by omega)
    have := op_le_word (o := .truncatedSubtract) (a := n + 1) (b := 1) (by omega) (by norm_num)
    rw [leWordGo.c0.price_eq]
    price_omega
  | n + 1, b :: bs, k, acc, h => by
    have ih := leWordGo_price_le n bs (k + 1) (acc ||| b.toUInt64 <<< (8 * k).toUInt64) (by omega)
    have := op_eq0_le_word (a := n + 1) (by omega)
    have := op_le_word (o := .truncatedSubtract) (a := n + 1) (b := 1) (by omega) (by norm_num)
    have := op_le_word (o := .add) (a := k) (b := 1) (by omega) (by norm_num)
    have := op_le_word (o := .multiply) (a := 8) (b := k) (by norm_num) (by omega)
    have := op_le_word (o := .bitwiseAnd) (a := 8 * k) (b := 18446744073709551615) (by omega)
      (by norm_num)
    rw [leWordGo.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    price_omega

/-- The first `n` bytes taken in one walk: `400` a byte. -/
theorem takeBytesWalk_le : ∀ (n : ℕ) (bytes : Bytes), n < 2 ^ 64 →
    takeBytesWalk.c0.price n bytes ≤ n * 400 + 150
  | 0, bytes, _ => by
    have := op_eq0_le_word (a := 0) (by norm_num)
    rw [takeBytesWalk.c0.price_eq]
    simp only [Nat.rec_zero]
    price_omega
  | n + 1, [], h => by
    have := op_eq0_le_word (a := n + 1) (by omega)
    have := op_le_word (o := .truncatedSubtract) (a := n + 1) (b := 1) (by omega) (by norm_num)
    rw [takeBytesWalk.c0.price_eq]
    price_omega
  | n + 1, b :: bs, h => by
    have ih := takeBytesWalk_le n bs (by omega)
    have := op_eq0_le_word (a := n + 1) (by omega)
    have := op_le_word (o := .truncatedSubtract) (a := n + 1) (b := 1) (by omega) (by norm_num)
    rw [takeBytesWalk.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    rcases takeBytesWalk n bs with _ | v <;> price_omega

/-- A byte of the bytes before an opening, walked twice for their length and once taken. -/
def backByteM : ℕ := 1400

/-- **The bytes before the last `n`**: their length twice, the bytes before the last `n` taken. -/
theorem dropBytesBack_le (n : ℕ) (bytes : Bytes) (hn : n < 2 ^ 64) (hb : bytes.length < 2 ^ 64) :
    dropBytesBack.c0.price n bytes ≤ bytes.length * backByteM + 1500 := by
  have h1 := length_le bytes hb
  have h2 := take_le (bytes.length - n) bytes (by omega)
  have := op_le_word (o := .lessThan) hb hn
  have := op_le_word (o := .truncatedSubtract) hb hn
  rw [dropBytesBack.c0.price_eq]
  simp only [loop_eq, backByteM] at *
  split <;> price_omega

/-- A word of eight bytes: walked, then folded. -/
theorem takeWord_le (bytes : Bytes) : takeWord.c0.price bytes ≤ 8100 := by
  have hw := takeBytesWalk_le 8 bytes (by norm_num)
  have hm := optionMap_le
    (fun x : Bytes × Bytes ↦ (K.ofLane (KeccakHash.littleEndianLane x.1 0), x.2))
    (fun x ↦ takeWord.c0.lam0.price x + capture 0) (c := 3700) (takeBytes 8 bytes) fun x ↦ by
      have := leWordGo_price_le 8 (List.drop (8 * 0) x.1) 0 0 (by norm_num)
      have := drop_le (8 * 0) x.1 (by norm_num)
      have := op_le_word (o := .multiply) (a := 8) (b := 0) (by norm_num) (by norm_num)
      rw [takeWord.c0.lam0.price_eq]
      simp only [Nat.mul_zero, loop] at *
      price_omega
  rw [takeWord.c0.price_eq]
  price_omega

/-- A digest of thirty-two bytes: walked, then four words folded. -/
theorem takeDigest_le (bytes : Bytes) : takeDigest.c0.price bytes ≤ 50000 := by
  have hw := takeBytesWalk_le 32 bytes (by norm_num)
  have hl : ∀ x : Bytes × Bytes, takeDigest.c0.lam0.price x ≤ 36000 := fun x ↦ by
    obtain ⟨fst, snd⟩ := x
    have := leWordGo_price_le 8 (List.drop (8 * 0) fst) 0 0 (by norm_num)
    have := leWordGo_price_le 8 (List.drop (8 * 1) fst) 0 0 (by norm_num)
    have := leWordGo_price_le 8 (List.drop (8 * 2) fst) 0 0 (by norm_num)
    have := leWordGo_price_le 8 (List.drop (8 * 3) fst) 0 0 (by norm_num)
    have := drop_le (8 * 0) fst (by norm_num)
    have := drop_le (8 * 1) fst (by norm_num)
    have := drop_le (8 * 2) fst (by norm_num)
    have := drop_le (8 * 3) fst (by norm_num)
    have := op_le_word (o := .multiply) (a := 8) (b := 0) (by norm_num) (by norm_num)
    have := op_le_word (o := .multiply) (a := 8) (b := 1) (by norm_num) (by norm_num)
    have := op_le_word (o := .multiply) (a := 8) (b := 2) (by norm_num) (by norm_num)
    have := op_le_word (o := .multiply) (a := 8) (b := 3) (by norm_num) (by norm_num)
    rw [takeDigest.c0.lam0.price_eq]
    simp only [loop] at *
    price_omega
  rw [takeDigest.c0.price_eq]
  generalize takeBytes 32 bytes = o
  rcases o with _ | x
  · rw [Option.map.c0.price_eq]; simp only []; price_omega
  · have := hl x
    rw [Option.map.c0.price_eq]; simp only []; price_omega

/-- A scalar of twenty-four bytes: three words. -/
theorem takeScalar_le (bytes : Bytes) : takeScalar.c0.price bytes ≤ 30000 := by
  have hw := takeWord_le bytes
  have hb := optionBind_le (takeWord bytes)
    (fun __x ↦ do
      let __x_1 ← takeWord __x.2
      let __x_2 ← takeWord __x_1.2
      pure (E.ofLimbs __x.1 __x_1.1 __x_2.1, __x_2.2))
    (fun x ↦ takeScalar.c0.lam0.price x + capture 0) (c := 20000) fun x ↦ by
      have := takeWord_le x.2
      have := optionBind_le (takeWord x.2)
        (fun __x_1 ↦ do
          let __x_2 ← takeWord __x_1.2
          pure (E.ofLimbs x.1 __x_1.1 __x_2.1, __x_2.2))
        (fun y ↦ takeScalar.c0.lam0.lam0.price x.1 y + capture 1) (c := 10000) fun y ↦ by
          have := takeWord_le y.2
          have := optionBind_le (takeWord y.2) (fun __x ↦ pure (E.ofLimbs x.1 y.1 __x.1, __x.2))
            (fun z ↦ takeScalar.c0.lam0.lam0.lam0.price y.1 x.1 z + capture 2) (c := 500)
            fun z ↦ by rw [takeScalar.c0.lam0.lam0.lam0.price_eq]; price_omega
          rw [takeScalar.c0.lam0.lam0.price_eq]
          price_omega
      rw [takeScalar.c0.lam0.price_eq]
      price_omega
  rw [takeScalar.c0.price_eq]
  price_omega

/-! ## Operations on two limbs -/

/-- `%` on numbers below `2^128`: a quotient, a product, a difference. -/
theorem op_mod_le_wide {a b : ℕ} (ha : a < 2 ^ 128) (hb : b < 2 ^ 128) :
    op .modulo a b ≤ 2 * fetch + 12 + put := by
  have hq : a / b < 2 ^ 128 := lt_of_le_of_lt (Nat.div_le_self _ _) ha
  have hm : b * (a / b) < 2 ^ 128 := lt_of_le_of_lt (Nat.mul_div_le _ _) ha
  have h1 := opPrice_le_four (o := .div) ha hb hq
  have h2 := opPrice_le_four (o := .mul) hb hq hm
  have h3 := opPrice_le_four (o := .sub) ha hm (lt_of_le_of_lt (Nat.sub_le _ _) ha)
  simp only [op, opBody]
  omega

/-- An operation on numbers below `2^192`, its result too: at most nine limb operations. -/
theorem opPrice_le_nine {o : LeanVM.CostMachine.Op} {a b : ℕ} (ha : a < 2 ^ 192)
    (hb : b < 2 ^ 192) (hr : o.eval a b < 2 ^ 192) : o.price a b ≤ 9 := by
  have la := Price.limbs_le (m := 3) (by omega) ha
  have lb := Price.limbs_le (m := 3) (by omega) hb
  have lr := Price.limbs_le (m := 3) (by omega) hr
  have := Nat.mul_le_mul la lb
  cases o <;> simp only [LeanVM.CostMachine.Op.price] <;> omega

/-- `%` on numbers below `2^192`: a quotient, a product, a difference. -/
theorem op_mod_le_three {a b : ℕ} (ha : a < 2 ^ 192) (hb : b < 2 ^ 192) :
    op .modulo a b ≤ 2 * fetch + 27 + put := by
  have hq : a / b < 2 ^ 192 := lt_of_le_of_lt (Nat.div_le_self _ _) ha
  have hm : b * (a / b) < 2 ^ 192 := lt_of_le_of_lt (Nat.mul_div_le _ _) ha
  have h1 := opPrice_le_nine (o := .div) ha hb hq
  have h2 := opPrice_le_nine (o := .mul) hb hq hm
  have h3 := opPrice_le_nine (o := .sub) ha hm (lt_of_le_of_lt (Nat.sub_le _ _) ha)
  simp only [op, opBody]
  omega

/-! ## The positions -/

/-- A challenge as a number: three limbs. -/
theorem eToNat_price_le (e : E) : eToNat.c0.price e ≤ 300 := by
  have h0 := kToNat_lt (e.limb 0)
  have h1 := kToNat_lt (e.limb 1)
  have h2 := kToNat_lt (e.limb 2)
  have s1 := op_le_lin (o := .shiftLeft) (a := 1) (b := 64) (k := 3) (by norm_num) (by norm_num)
    (by norm_num) (.inr (.inl ⟨rfl, by norm_num⟩))
  have s2 : op .multiply (2 ^ 64) (kToNat (e.limb 1)) ≤ 2 * fetch + 9 + put := by
    have := opPrice_le_nine (o := .mul) (a := 2 ^ 64) (b := kToNat (e.limb 1)) (by norm_num)
      (by omega) (by show 2 ^ 64 * kToNat (e.limb 1) < 2 ^ 192; omega)
    simp only [op, opBody]
    omega
  have s3 := op_le_lin (o := .add) (a := kToNat (e.limb 0)) (b := 2 ^ 64 * kToNat (e.limb 1))
    (k := 3) (by norm_num) (by omega) (by omega) (.inl ⟨rfl, by omega⟩)
  have s4 := op_le_lin (o := .shiftLeft) (a := 1) (b := 128) (k := 3) (by norm_num)
    (by norm_num) (by norm_num) (.inr (.inl ⟨rfl, by norm_num⟩))
  have s5 : op .multiply (2 ^ 128) (kToNat (e.limb 2)) ≤ 2 * fetch + 9 + put := by
    have := opPrice_le_nine (o := .mul) (a := 2 ^ 128) (b := kToNat (e.limb 2)) (by norm_num)
      (by omega) (by show 2 ^ 128 * kToNat (e.limb 2) < 2 ^ 192; omega)
    simp only [op, opBody]
    omega
  have s6 := op_le_lin (o := .add) (a := kToNat (e.limb 0) + 2 ^ 64 * kToNat (e.limb 1))
    (b := 2 ^ 128 * kToNat (e.limb 2)) (k := 3) (by norm_num) (by omega) (by omega)
    (.inl ⟨rfl, by omega⟩)
  rw [eToNat.c0.price_eq]
  price_omega

theorem eToNat_lt (e : E) : eToNat e < 2 ^ 192 := by
  have := kToNat_lt (e.limb 0)
  have := kToNat_lt (e.limb 1)
  have := kToNat_lt (e.limb 2)
  unfold eToNat
  omega

/-- One position of a challenge: `depth ≤ 64` bits from bit `j·depth ≤ 192`. -/
theorem positionsLam_le (c : E) {depth j : ℕ} (hd : depth ≤ 64) (hj : j * depth ≤ 192)
    (hj' : j < 2 ^ 64) : positionsOf.c0.lam0.price c depth j ≤ 500 := by
  have he := eToNat_price_le c
  have hv := eToNat_lt c
  have hp : 2 ^ depth ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) hd
  have o1 := op_le_word (o := .multiply) (a := j) (b := depth) hj' (by omega)
  have o2 := op_le_lin (o := .shiftRight) (a := eToNat c) (b := j * depth) (k := 3) (by norm_num)
    hv (by omega) (.inr (.inr (.inr (.inr (.inr rfl)))))
  have o3 := op_le_lin (o := .shiftLeft) (a := 1) (b := depth) (k := 3) (by norm_num)
    (by norm_num) (by omega) (.inr (.inl ⟨rfl, by rw [Nat.one_shiftLeft]; omega⟩))
  have o4 := op_mod_le_three (a := eToNat c >>> (j * depth)) (b := 2 ^ depth)
    (lt_of_le_of_lt (Nat.shiftRight_le _ _) hv) (by omega)
  rw [positionsOf.c0.lam0.price_eq]
  price_omega

/-- **The positions of an opening**: a round per challenge, a step per position. -/
theorem positionsOf_price_le {depth : ℕ} (hd : depth ≤ 64) : ∀ (fuel rem : ℕ) (cs : List E),
    fuel < 2 ^ 64 → rem < 2 ^ 64 →
      positionsOf.c0.price depth fuel rem cs ≤ fuel * 1700 + rem * 2000 + 150
  | 0, rem, cs, _, _ => by
    have := op_eq0_le_word (a := 0) (by norm_num)
    rw [positionsOf.c0.price_eq]
    simp only [Nat.rec_zero]
    price_omega
  | fuel + 1, rem, [], hf, _ => by
    have := op_eq0_le_word (a := fuel + 1) (by omega)
    have := op_le_word (o := .truncatedSubtract) (a := fuel + 1) (b := 1) (by omega) (by norm_num)
    rw [positionsOf.c0.price_eq]
    price_omega
  | fuel + 1, rem, c :: cs, hf, hr => by
    have ih := positionsOf_price_le hd fuel (rem - min (192 / depth) rem) cs (by omega)
      (lt_of_le_of_lt (Nat.sub_le _ _) hr)
    have := op_eq0_le_word (a := fuel + 1) (by omega)
    have := op_le_word (o := .truncatedSubtract) (a := fuel + 1) (b := 1) (by omega) (by norm_num)
    have := op_eq0_le_word (a := rem) hr
    have hq : 192 / depth ≤ 192 := Nat.div_le_self _ _
    have := op_le_word (o := .divide) (a := 192) (b := depth) (by norm_num) (by omega)
    have := op_lt_le_word (a := rem) (b := 192 / depth) (by omega)
    have hnr : min (192 / depth) rem ≤ rem := Nat.min_le_right _ _
    have := rangeLoop_le (min (192 / depth) rem) [] (by omega)
    have hm := map_le (fun j ↦ eToNat c >>> (j * depth) % 2 ^ depth)
      (fun j ↦ positionsOf.c0.lam0.price c depth j + capture 2) (c := 500)
      (List.range (min (192 / depth) rem)) fun j hj ↦ by
        have hj' : j < 192 / depth := by have := List.mem_range.mp hj; omega
        have := positionsLam_le c hd (j := j)
          ((Nat.mul_le_mul_right _ hj'.le).trans (Nat.div_mul_le_self _ _)) (by omega)
        price_omega
    rw [List.length_range] at hm
    have := op_le_word (o := .truncatedSubtract) (a := rem) (b := min (192 / depth) rem) hr
      (by omega)
    have ha := append_le (positionsOf depth fuel (rem - min (192 / depth) rem) cs)
      ((List.range (min (192 / depth) rem)).map fun j ↦ eToNat c >>> (j * depth) % 2 ^ depth)
    rw [List.length_map, List.length_range] at ha
    rw [positionsOf.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte, loop_eq] at *
    generalize min (192 / depth) rem = n at *
    split_ifs <;> price_omega

/-! ## The distinct positions -/

/-- `l.any p`, each test within `c`, its closure, cell and arguments. -/
theorem any_le {α : Type} (p : α → Bool) (pp : α → ℕ) {c : ℕ} :
    ∀ l : List α, (∀ x ∈ l, pp x ≤ c + room) → List.any.c0.price l p pp ≤ loop l.length c
  | [], _ => by rw [List.any.c0.price_nil]; link_norm; link_omega
  | x :: l, h => by
    have := any_le p pp l fun y hy ↦ h y (List.mem_cons_of_mem _ hy)
    have hx := h x List.mem_cons_self
    rw [List.any.c0.price_cons, List.length_cons]
    simp only [loop, Nat.succ_mul] at this ⊢
    split <;> link_norm <;> link_omega

/-- **Duplicates erased**, the elements and the kept ones within `P`, at most `m` in all: each
element against the kept ones. -/
theorem eraseDupsLoop_le {α : Type} (r : α → α → Bool) (pr : α → α → ℕ) (P : α → Prop) {c : ℕ}
    (hc : ∀ x y, P x → P y → pr x y ≤ c) : ∀ (a acc : List α) (m : ℕ),
    a.length + acc.length ≤ m → (∀ x ∈ a, P x) → (∀ y ∈ acc, P y) →
      List.eraseDupsBy.loop.c0.price r pr a acc ≤
        a.length * (loop m (c + 100) + 300) + loop m 0 + 150
  | [], acc, m, h, _, _ => by
    have := (reverseAux_le acc []).trans (loop_mono (n' := m) (by simpa using h) le_rfl)
    rw [List.eraseDupsBy.loop.c0.price_eq]
    simp only [List.length_nil, Nat.zero_mul, Nat.zero_add]
    price_omega
  | x :: a, acc, m, h, ha, hacc => by
    simp only [List.length_cons] at h
    have hx := ha x List.mem_cons_self
    have hany := (any_le (r x)
      (fun y ↦ List.eraseDupsBy.loop.c0.lam0.price x r pr y + capture 2) (c := c + 100) acc
      fun y hy ↦ by
        have := hc x y hx (hacc y hy)
        have : room = 184 := rfl
        rw [List.eraseDupsBy.loop.c0.lam0.price_eq]
        price_omega).trans (loop_mono (n' := m) (by omega) le_rfl)
    have ih1 := eraseDupsLoop_le r pr P hc a (x :: acc) m (by simp only [List.length_cons]; omega)
      (fun y hy ↦ ha y (List.mem_cons_of_mem _ hy)) fun y hy ↦ by
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hx
        · exact hacc y hy
    have ih2 := eraseDupsLoop_le r pr P hc a acc m (by omega)
      (fun y hy ↦ ha y (List.mem_cons_of_mem _ hy)) hacc
    have e : (a.length + 1) * (loop m (c + 100) + 300) =
        a.length * (loop m (c + 100) + 300) + (loop m (c + 100) + 300) := Nat.succ_mul _ _
    rw [List.eraseDupsBy.loop.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte]
    cases acc.any (r x) <;> simp only [] <;> price_omega

/-- **The distinct positions, ascending**: at most `256` words. -/
theorem distinctPositions_price_le (ps : List ℕ) (hl : ps.length ≤ 256)
    (hp : ∀ p ∈ ps, p < 2 ^ 64) : distinctPositions.c0.price ps ≤ 55000000 := by
  have he := eraseDupsLoop_le (fun x1 x2 : ℕ ↦ x1 == x2)
    (fun x1 x2 ↦ distinctPositions.c0.lam1.price x1 x2 + capture 0) (· < 2 ^ 64) (c := 50)
    (fun x y hx hy ↦ by
      have := op_le_word (o := .equal) hx hy
      rw [distinctPositions.c0.lam1.price_eq]
      price_omega) ps [] 256 (by simpa using hl) hp (by simp)
  have hdl : ps.eraseDups.length ≤ 256 := by
    have := length_distinctPositions_le ps
    rw [distinctPositions, List.length_mergeSort] at this
    omega
  have hs := mergeSortList_le (fun x1 x2 : ℕ ↦ decide (x1 ≤ x2))
    (fun x1 x2 ↦ distinctPositions.c0.lam0.price x1 x2 + capture 0) (c := 80) 8 ps.eraseDups
    (by omega) (by omega) fun x hx y hy ↦ by
      have := op_lt_le_word (a := y) (b := x) (hp x (List.mem_eraseDups.mp hx))
      rw [distinctPositions.c0.lam0.price_eq]
      price_omega
  have h1 := Nat.mul_le_mul_right (loop 256 (50 + 100) + 300) hl
  have h2 := Nat.mul_le_mul_right (8 * (80 + 7000) + 3000) hdl
  rw [distinctPositions.c0.price_eq]
  simp only [loop_eq] at *
  price_omega

/-! ## The siblings -/

/-- A level's parents are below its nodes' bound. -/
theorem levelWalk_mem_lt {B : ℕ} : ∀ (p : Bool) (l : List ℕ), (∀ x ∈ l, x < B) →
    ∀ x ∈ (levelWalk p l).2, x < B
  | _, [], _, x, hx => by cases ‹Bool› <;> simp [levelWalk] at hx
  | true, y :: l, h, x, hx => by
    simp only [levelWalk] at hx
    exact levelWalk_mem_lt false l (fun z hz ↦ h z (List.mem_cons_of_mem _ hz)) x hx
  | false, y :: l, h, x, hx => by
    simp only [levelWalk, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact lt_of_le_of_lt (Nat.div_le_self _ _) (h y List.mem_cons_self)
    · exact levelWalk_mem_lt _ l (fun z hz ↦ h z (List.mem_cons_of_mem _ hz)) x hx

/-- **One level of an opening**, its nodes' positions words: a step a node. -/
theorem levelWalk_price_le : ∀ (p : Bool) (l : List ℕ), (∀ x ∈ l, x < 2 ^ 64) →
    l.length < 2 ^ 63 → levelWalk.c0.price p l ≤ l.length * 700 + 150
  | p, [], _, _ => by
    rw [levelWalk.c0.price_eq]
    price_omega
  | true, x :: l, h, hl => by
    have ih := levelWalk_price_le false l (fun z hz ↦ h z (List.mem_cons_of_mem _ hz))
      (by simp only [List.length_cons] at hl; omega)
    rw [levelWalk.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte]
    price_omega
  | false, x :: l, h, hl => by
    have hx := h x List.mem_cons_self
    simp only [List.length_cons] at hl
    have ih : ∀ p, levelWalk.c0.price p l ≤ l.length * 700 + 150 := fun p ↦
      levelWalk_price_le p l (fun z hz ↦ h z (List.mem_cons_of_mem _ hz)) (by omega)
    have hr : ∀ p, (levelWalk p l).1 ≤ l.length := fun p ↦ (levelWalk_le p l).1
    have o5 : ∀ p, op .add (levelWalk p l).1 1 ≤ word := fun p ↦
      op_le_word (by have := hr p; omega) (by norm_num)
    have o1 := op_le_word (o := .modulo) (a := x) (b := 2) hx (by norm_num)
    have o2 := op_eq0_le_word (a := x % 2) (by omega)
    have o3 := op_le_lin (o := .add) (a := x) (b := 1) (k := 2) (by norm_num) (by omega)
      (by norm_num) (.inl ⟨rfl, by omega⟩)
    have o4 := op_le_word (o := .divide) (a := x) (b := 2) hx (by norm_num)
    rw [levelWalk.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte]
    rcases l with _ | ⟨y, l'⟩
    · simp only [List.head?_nil]
      split_ifs <;> (try grw [o5 _]) <;> grw [ih _] <;> price_omega
    · have hy := h y (by simp)
      have o6 := op_eq_le (a := y) (b := x + 1) (k := 2) (by norm_num) (by omega) (by omega)
      simp only [List.head?_cons]
      split_ifs <;> (try grw [o5 _]) <;> grw [ih _] <;> price_omega

/-- **The siblings of an opening**: a level's walk a level. -/
theorem siblingCount_price_le : ∀ (h : ℕ) (l : List ℕ), h ≤ 64 → l.length ≤ 256 →
    (∀ x ∈ l, x < 2 ^ 64) → siblingCount.c0.price h l ≤ h * (l.length * 700 + 500) + 100
  | 0, l, _, _, _ => by
    have := op_eq0_le_word (a := 0) (by norm_num)
    rw [siblingCount.c0.price_eq]
    simp only [Nat.rec_zero]
    price_omega
  | h + 1, l, hh, hl, hx => by
    have hw := levelWalk_price_le false l hx (by omega)
    obtain ⟨h1, h2⟩ := levelWalk_le false l
    have ih := siblingCount_price_le h (levelWalk false l).2 (by omega) (by omega)
      (levelWalk_mem_lt false l hx)
    have hs := siblingCount_le h (levelWalk false l).2
    have hs' := Nat.mul_le_mul (show h ≤ 64 by omega) (show (levelWalk false l).2.length ≤ 256
      by omega)
    have := op_eq0_le_word (a := h + 1) (by omega)
    have := op_le_word (o := .truncatedSubtract) (a := h + 1) (b := 1) (by omega) (by norm_num)
    have := op_le_word (o := .add) (a := (levelWalk false l).1)
      (b := siblingCount h (levelWalk false l).2) (by omega) (by omega)
    have hm := Nat.mul_le_mul_left h
      (show (levelWalk false l).2.length * 700 + 500 ≤ l.length * 700 + 500 by omega)
    have e : (h + 1) * (l.length * 700 + 500) =
        h * (l.length * 700 + 500) + (l.length * 700 + 500) := Nat.succ_mul _ _
    rw [siblingCount.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    price_omega

/-- **An opening's bytes counted**: at most `256` positions of a tree at most `64` high with
rows of at most `64` words. -/
theorem openingLength_price_le {height row : ℕ} {ps : List ℕ} (hh : height ≤ 64)
    (hr : row ≤ 64) (hl : ps.length ≤ 256) (hp : ∀ p ∈ ps, p < 2 ^ 64) :
    openingLength.c0.price height row ps ≤ 68000000 := by
  have hd := distinctPositions_price_le ps hl hp
  have hdl := (length_distinctPositions_le ps).trans hl
  have hdm : ∀ x ∈ distinctPositions ps, x < 2 ^ 64 := fun x hx ↦
    hp x (mem_distinctPositions.mp hx)
  have hlen := length_le (distinctPositions ps) (by omega)
  have hs := siblingCount_price_le height (distinctPositions ps) hh hdl hdm
  have hsc := (siblingCount_le height (distinctPositions ps)).trans (Nat.mul_le_mul hh hdl)
  have hm := Nat.mul_le_mul hh
    (show (distinctPositions ps).length * 700 + 500 ≤ 256 * 700 + 500 by omega)
  have := op_le_word (o := .multiply) (a := 8) (b := row) (by norm_num) (by omega)
  have := op_le_word (o := .multiply) (a := 8 * row) (b := (distinctPositions ps).length)
    (by omega) (by omega)
  have := op_le_word (o := .multiply) (a := 32)
    (b := siblingCount height (distinctPositions ps)) (by norm_num) (by omega)
  have hb := Nat.mul_le_mul (show 8 * row ≤ 512 by omega) hdl
  have := op_le_word (o := .add) (a := 8 * row * (distinctPositions ps).length)
    (b := 32 * siblingCount height (distinctPositions ps)) (by omega) (by omega)
  rw [openingLength.c0.price_eq]
  simp only [loop_eq] at *
  price_omega

end

end LeanVM.Ram.Price.Ext
