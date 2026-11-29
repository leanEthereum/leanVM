module

public import X86.Pilot.VecBytes
import all Kraken.Mem

/-!
# `VecBytes` with fast table lookups

`vecBit` finds the table of a nibble lookup by computing each of its 128 bits, which costs most of a kernel decision
over many output bits. `vecBitF` reads a literal table broadcast to every 128-bit lane (through register moves) off
its two literals instead (`litTable`), and is otherwise `vecBit`; `vecBitF_ok` proves it sound.
-/

namespace X86.Pilot.VecBytes

open X86.Sym

@[expose] public section

/-- The 16 bytes of the table with literal halves `a`, `b`. -/
def tbl (a b : Nat) : List Nat :=
  (List.range 16).map fun q => if q < 8 then a / 2 ^ (8 * q) % 256 else b / 2 ^ (8 * (q - 8)) % 256

/-- A constant table broadcast to every 128-bit lane, at least `w` wide: its bytes, read off its literals. -/
def litBase (w : AvxWidth) : VSym → Option (List Nat)
  | .un .broadcast128 w' (.lanes4 (.lit a) (.lit b) _ _) => if w.bits ≤ w'.bits then some (tbl a b) else none
  | _ => none

/-- `litBase` through up to two register moves at least `w` wide. -/
def litTable (w : AvxWidth) : VSym → Option (List Nat)
  | .un .low w1 x =>
    if w.bits ≤ w1.bits then
      match x with
      | .un .low w2 y => if w.bits ≤ w2.bits then litBase w y else none
      | _ => litBase w x
    else none
  | x => litBase w x

/-- `shufNF` with the table's bytes given. -/
def shufNFT (ms n0 n1 n2 n3 : NF) (tb : List Nat) (t : Nat) : Option NF :=
  match ms.isConst with
  | some true => some .zero
  | some false =>
    match n0.isConst, n1.isConst, n2.isConst, n3.isConst with
    | some b0, some b1, some b2, some b3 =>
      some (.const ((tb.getD ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
        (if b3 then 8 else 0)) 0).testBit t))
    | _, _, _, _ =>
      match nibble n0 n1 n2 n3 with
      | some (r, o, b) => some ⟨false, [.lut tb r o b t]⟩
      | none => none
  | none => none

mutual

/-- `symBit` with `vecBitF`'s table lookups. -/
def symBitF : Nat → Sym → Nat → Option NF
  | 0, _, _ => none
  | _ + 1, .lit n, p => some (.const (n.testBit p))
  | _ + 1, .load r o n, p =>
    if n ≤ 8 then (if p < 8 * n then some ⟨false, [.bit r (o + p / 8) (p % 8)]⟩ else some .zero) else none
  | f + 1, .vlane v j, p => vecBitF f v (64 * j + p)
  | f + 1, .bin .xor .W64 a b, p => do
    let x ← symBitF f a p
    let y ← symBitF f b p
    some (x.xor y)
  | f + 1, .bin .and .W64 a b, p => do
    let x ← symBitF f a p
    let y ← symBitF f b p
    andNF x y
  | f + 1, .bin .or .W64 a b, p => do
    let x ← symBitF f a p
    let y ← symBitF f b p
    orNF x y
  | f + 1, .bin .shl .W64 a (.lit s), p =>
    if s < 64 then (if s ≤ p then symBitF f a (p - s) else some .zero) else none
  | f + 1, .bin .shr .W64 a (.lit s), p =>
    if s < 64 then (if p + s < 64 then symBitF f a (p + s) else some .zero) else none
  | f + 1, .un (.bytes t n) _ a, p =>
    if p < 8 * n ∧ 8 * t + p < 64 then symBitF f a (8 * t + p) else some .zero
  | f + 1, .un .trunc w a, p => if p < w.bits then symBitF f a p else some .zero
  | f + 1, .un (.zext w') w a, p => if p < w'.bits ∧ p < w.bits then symBitF f a p else some .zero
  | _ + 1, _, _ => none

/-- `vecBit`, a lookup into a literal table reading its bytes off the literals (`litTable`). -/
def vecBitF : Nat → VSym → Nat → Option NF
  | 0, _, _ => none
  | f + 1, .lanes4 a b c d, p =>
    if p < 256 then symBitF f ([a, b, c, d].getD (p / 64) a) (p % 64) else some .zero
  | f + 1, .bin op w x y, p =>
    if p < w.bits then
      match op with
      | .xor => do
        let a ← vecBitF f x p
        let b ← vecBitF f y p
        some (a.xor b)
      | .and => do
        let a ← vecBitF f x p
        let b ← vecBitF f y p
        andNF a b
      | .andn => do
        let a ← vecBitF f x p
        let b ← vecBitF f y p
        andNF a.not b
      | .or => do
        let a ← vecBitF f x p
        let b ← vecBitF f y p
        orNF a b
      | .unpack c high =>
        if c = 8 ∨ c = 16 ∨ c = 32 ∨ c = 64 then
          let q := unpackSrc c high p
          vecBitF f (if q.1 then y else x) q.2
        else none
      | .shuffleBytes => do
        let ms ← vecBitF f y (8 * (p / 8) + 7)
        let n0 ← vecBitF f y (8 * (p / 8))
        let n1 ← vecBitF f y (8 * (p / 8) + 1)
        let n2 ← vecBitF f y (8 * (p / 8) + 2)
        let n3 ← vecBitF f y (8 * (p / 8) + 3)
        match litTable w x with
        | some tb => shufNFT ms n0 n1 n2 n3 tb (p % 8)
        | none => shufNF ms n0 n1 n2 n3 (fun q => vecBitF f x q) (p / 8) (p % 8)
      | .permute128 imm =>
        let sel := ((imm % 256) >>> (4 * (p / 128))) % 16
        if sel / 8 = 1 then some .zero
        else if 128 * (sel % 2) + p % 128 < w.bits then
          vecBitF f (if sel / 2 % 2 = 1 then y else x) (128 * (sel % 2) + p % 128)
        else some .zero
      | .insert128 j => if p / 128 = j then vecBitF f y (p % 128) else vecBitF f x p
      | _ => none
    else some .zero
  | f + 1, .un op w x, p =>
    if p < w.bits then
      match op with
      | .low => vecBitF f x p
      | .shlq n => if n < 64 ∧ n ≤ p % 64 then vecBitF f x (p - n) else some .zero
      | .shrq n => if n < 64 ∧ p % 64 + n < 64 then vecBitF f x (p + n) else some .zero
      | .broadcast c => if c = 8 ∨ c = 16 ∨ c = 32 ∨ c = 64 then vecBitF f x (p % c) else none
      | .broadcast128 => vecBitF f x (p % 128)
      | .permq imm =>
        let s := 64 * ((imm >>> (2 * (p / 64))) % 4) + p % 64
        if s < w.bits then vecBitF f x s else some .zero
      | _ => none
    else some .zero
  | f + 1, .blendv w a b m, p =>
    if p < w.bits then do
      let s ← (vecBitF f m (8 * (p / 8) + 7)).bind NF.isConst
      if s then vecBitF f b p else vecBitF f a p
    else some .zero
  | _ + 1, _, _ => none

end

/-- A bit of a 128-bit lane of a vector `w` wide stays below `w`'s width. -/
theorem lane_lt {w : AvxWidth} {p j t : Nat} (hp : p < w.bits) (hj : j < 16) (ht : t < 8) :
    8 * (16 * (p / 8 / 16) + j) + t < w.bits := by
  rcases bits_cases w with h | h | h <;> rw [h] at hp ⊢ <;> omega

theorem lit_bit (a q t : Nat) (hq : q < 8) (ht : t < 8) :
    (BitVec.ofNat 64 a).getLsbD (8 * q + t) = (a / 2 ^ (8 * q) % 256).testBit t := by
  rw [BitVec.getLsbD_ofNat, show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  simp only [show 8 * q + t < 64 by omega, ht, decide_true, Bool.true_and]
  rw [Nat.add_comm]

/-- Byte `j` of the table with literal halves `a`, `b`. -/
theorem tbl_getD (a b : Nat) {j : Nat} (hj : j < 16) :
    (tbl a b).getD j 0 = if j < 8 then a / 2 ^ (8 * j) % 256 else b / 2 ^ (8 * (j - 8)) % 256 := by
  rw [tbl, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
  rfl

section
variable [Labels]

theorem litBase_ok (E : Env) {w : AvxWidth} {x : VSym} {tb : List Nat} (h : litBase w x = some tb) {p : Nat}
    (hp : p < w.bits) {j t : Nat} (hj : j < 16) (ht : t < 8) :
    (x.eval E).getLsbD (8 * (16 * (p / 8 / 16) + j) + t) = (tb.getD j 0).testBit t := by
  have hl := lane_lt hp hj ht
  unfold litBase at h
  split at h
  · rename_i w' a b c d
    by_cases hw : w.bits ≤ w'.bits
    · simp only [hw, ↓reduceIte, Option.some.injEq] at h
      subst h
      rw [VSym.eval, broadcast128_bit w' _ (by omega), VSym.eval,
        show (Sym.eval E d ++ Sym.eval E c ++ (Sym.eval E (.lit b) ++ Sym.eval E (.lit a))).zeroExtend 512 =
          (Sym.eval E d ++ Sym.eval E c ++ (Sym.eval E (.lit b) ++ Sym.eval E (.lit a))).setWidth 512 from rfl,
        lanes4_bit, tbl_getD a b hj, show (8 * (16 * (p / 8 / 16) + j) + t) % 128 = 8 * j + t by omega]
      simp only [show 8 * j + t < 256 by omega, decide_true, Bool.true_and]
      rcases Nat.lt_or_ge j 8 with h8 | h8
      · rw [show (8 * j + t) / 64 = 0 by omega, show (8 * j + t) % 64 = 8 * j + t by omega]
        simp only [h8, ↓reduceIte, List.getD_cons_zero, Sym.eval]
        exact lit_bit a j t h8 ht
      · rw [show (8 * j + t) / 64 = 1 by omega, show (8 * j + t) % 64 = 8 * (j - 8) + t by omega]
        simp only [show ¬j < 8 by omega, ↓reduceIte, List.getD_cons_succ, List.getD_cons_zero, Sym.eval]
        exact lit_bit b (j - 8) t (by omega) ht
    · simp [hw] at h
  · simp at h

/-- **A literal table's bits** are the bytes `litTable` reads. -/
theorem litTable_ok (E : Env) {w : AvxWidth} {x : VSym} {tb : List Nat} (h : litTable w x = some tb) {p : Nat}
    (hp : p < w.bits) {j t : Nat} (hj : j < 16) (ht : t < 8) :
    (x.eval E).getLsbD (8 * (16 * (p / 8 / 16) + j) + t) = (tb.getD j 0).testBit t := by
  have hl := lane_lt hp hj ht
  unfold litTable at h
  split at h
  · rename_i w1 x
    by_cases hw : w.bits ≤ w1.bits
    · simp only [hw, ↓reduceIte] at h
      rw [VSym.eval, low_bit]
      simp only [show 8 * (16 * (p / 8 / 16) + j) + t < w1.bits by omega, decide_true, Bool.true_and]
      split at h
      · rename_i w2 y
        by_cases hw2 : w.bits ≤ w2.bits
        · simp only [hw2, ↓reduceIte] at h
          rw [VSym.eval, low_bit]
          simp only [show 8 * (16 * (p / 8 / 16) + j) + t < w2.bits by omega, decide_true, Bool.true_and]
          exact litBase_ok E h hp hj ht
        · simp [hw2] at h
      · exact litBase_ok E h hp hj ht
    · simp [hw] at h
  · exact litBase_ok E h hp hj ht

end

/-- `shufNF_ok` with the table's bytes given. -/
theorem shufNFT_ok (E : Env) {ms n0 n1 n2 n3 n : NF} {tb : List Nat} {i t : Nat} {X Y : BitVec 512}
    (hx : ∀ j < 16, ∀ k < 8, X.getLsbD (8 * (16 * (i / 16) + j) + k) = (tb.getD j 0).testBit k)
    (hms : Y.getLsbD (8 * i + 7) = ms.eval E)
    (h0 : Y.getLsbD (8 * i) = n0.eval E) (h1 : Y.getLsbD (8 * i + 1) = n1.eval E)
    (h2 : Y.getLsbD (8 * i + 2) = n2.eval E) (h3 : Y.getLsbD (8 * i + 3) = n3.eval E) (ht : t < 8)
    (h : shufNFT ms n0 n1 n2 n3 tb t = some n) :
    (if Y.getLsbD (8 * i + 7) then false else
      X.getLsbD (8 * (16 * (i / 16) + ((if Y.getLsbD (8 * i) then 1 else 0) + (if Y.getLsbD (8 * i + 1) then 2 else 0) +
        (if Y.getLsbD (8 * i + 2) then 4 else 0) + (if Y.getLsbD (8 * i + 3) then 8 else 0))) + t)) = n.eval E := by
  have hidx : ∀ b0 b1 b2 b3 : Bool, (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
      (if b3 then 8 else 0) < 16 := by decide
  unfold shufNFT at h
  split at h
  · rename_i hc
    simp only [Option.some.injEq] at h
    subst h
    rw [hms, NF.eval_isConst hc]
    rfl
  · rename_i hc
    rw [hms, NF.eval_isConst hc]
    simp only [Bool.false_eq_true, ↓reduceIte]
    split at h
    · rename_i b0 b1 b2 b3 e0 e1 e2 e3
      simp only [Option.some.injEq] at h
      subst h
      rw [h0, h1, h2, h3, NF.eval_isConst e0, NF.eval_isConst e1, NF.eval_isConst e2, NF.eval_isConst e3,
        hx _ (hidx _ _ _ _) t ht, NF.eval_const]
    · split at h
      · rename_i r o b hn
        simp only [Option.some.injEq] at h
        subst h
        unfold nibble at hn
        split at hn
        · rename_i r' o' b' ha
          simp only [Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at hn
          obtain ⟨⟨ha1, ha2, ha3, hb8⟩, rfl, rfl, rfl⟩ := hn
          have mb := UInt8.toNat_lt ((E.mem0.get? (E.base r' + BitVec.ofNat 64 o')).getD 0)
          rw [h0, h1, h2, h3, asBit_eval ha, asBit_eval ha1, asBit_eval ha2, asBit_eval ha3,
            getLsbD_memByte, getLsbD_memByte, getLsbD_memByte, getLsbD_memByte, nib_sum mb,
            hx _ (Nat.mod_lt _ (by decide)) t ht]
          simp only [NF.eval, xorAll, Atom.eval, memByte, Bool.xor_false, Bool.false_xor, BitVec.getLsbD_ofNat, ht,
            decide_true, Bool.true_and]
          rw [UInt8.toNat_toBitVec]
        · simp at hn
      · simp at h
  · simp at h

section
variable [Labels]

/-- **`vecBitF`'s normal form is the bit's value**, at every fuel. -/
theorem nf_okF (E : Env) : ∀ f, (∀ x p n, symBitF f x p = some n → p < 64 → (x.eval E).getLsbD p = n.eval E) ∧
    (∀ v p n, vecBitF f v p = some n → (v.eval E).getLsbD p = n.eval E)
  | 0 => ⟨fun _ _ _ h => by simp [symBitF] at h, fun _ _ _ h => by simp [vecBitF] at h⟩
  | f + 1 => by
    obtain ⟨ihS, ihV⟩ := nf_okF E f
    refine ⟨fun x p n h hp => ?_, fun v p n h => ?_⟩
    · cases x with
      | lit c =>
        simp only [symBitF, Option.some.injEq] at h
        subst h
        simp only [Sym.eval, BitVec.getLsbD_ofNat, hp, decide_true, Bool.true_and, NF.eval_const]
      | load r o m =>
        simp only [symBitF] at h
        by_cases hm : m ≤ 8
        · rw [Sym.eval, load_bit E hp]
          by_cases h8 : p < 8 * m
          · simp only [hm, h8, ↓reduceIte, Option.some.injEq] at h
            subst h
            simp [h8, NF.eval, xorAll, Atom.eval]
          · simp only [hm, h8, ↓reduceIte, Option.some.injEq] at h
            subst h
            simp [h8, NF.eval_zero]
        · simp [hm] at h
      | vlane v j =>
        simp only [symBitF] at h
        rw [Sym.eval, BitVec.getLsbD_extractLsb', ← ihV _ _ _ h]
        simp [hp]
      | bin op w a b =>
        cases op <;> cases w <;> (try (simp [symBitF] at h; done))
        case xor.W64 =>
          simp only [symBitF, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
          obtain ⟨x1, hx1, y1, hy1, rfl⟩ := h
          rw [NF.eval_xor, ← ihS _ _ _ hx1 hp, ← ihS _ _ _ hy1 hp]
          simp [Sym.eval, BinOp.apply, BitVec.getLsbD_xor]
        case and.W64 =>
          simp only [symBitF, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
          obtain ⟨x1, hx1, y1, hy1, h⟩ := h
          rw [andNF_ok h, ← ihS _ _ _ hx1 hp, ← ihS _ _ _ hy1 hp]
          simp [Sym.eval, BinOp.apply, BitVec.getLsbD_and]
        case or.W64 =>
          simp only [symBitF, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
          obtain ⟨x1, hx1, y1, hy1, h⟩ := h
          rw [orNF_ok h, ← ihS _ _ _ hx1 hp, ← ihS _ _ _ hy1 hp]
          simp [Sym.eval, BinOp.apply, BitVec.getLsbD_or]
        case shl.W64 =>
          cases b <;> (try (simp [symBitF] at h; done))
          rename_i sh
          simp only [symBitF] at h
          by_cases hs : sh < 64
          · have hsc : shiftCount .W64 (BitVec.ofNat 64 sh) = sh := by
              simp only [shiftCount, shiftMask, low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
              rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
              omega
            simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hsc, BitVec.getLsbD_shiftLeft, hp, decide_true,
              Bool.true_and]
            by_cases h2 : sh ≤ p
            · simp only [hs, h2, ↓reduceIte] at h
              rw [← ihS _ _ _ h (by omega)]
              simp [show ¬p < sh by omega]
            · simp only [hs, h2, ↓reduceIte, Option.some.injEq] at h
              subst h
              simp [show p < sh by omega, NF.eval_zero]
          · simp [hs] at h
        case shr.W64 =>
          cases b <;> (try (simp [symBitF] at h; done))
          rename_i sh
          simp only [symBitF] at h
          by_cases hs : sh < 64
          · have hsc : shiftCount .W64 (BitVec.ofNat 64 sh) = sh := by
              simp only [shiftCount, shiftMask, low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
              rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
              omega
            simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hsc]
            rw [show (Sym.eval E a).ushiftRight sh = Sym.eval E a >>> sh from rfl, BitVec.getLsbD_ushiftRight]
            by_cases h2 : p + sh < 64
            · simp only [hs, h2, ↓reduceIte] at h
              rw [← ihS _ _ _ h h2, Nat.add_comm]
            · simp only [hs, h2, ↓reduceIte, Option.some.injEq] at h
              subst h
              rw [NF.eval_zero]
              exact BitVec.getLsbD_of_ge _ _ (by omega)
          · simp [hs] at h
      | un op w a =>
        cases op <;> (try (simp [symBitF] at h; done))
        case bytes t m =>
          simp only [symBitF] at h
          simp only [Sym.eval, UnOp.apply, Sym.bytesOf, BitVec.getLsbD_ofNat, hp, decide_true, Bool.true_and]
          rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
          by_cases h2 : p < 8 * m ∧ 8 * t + p < 64
          · simp only [h2, and_self, ↓reduceIte] at h
            rw [← ihS _ _ _ h h2.2, ← BitVec.testBit_toNat, Nat.add_comm]
            simp [h2.1]
          · simp only [h2, ↓reduceIte, Option.some.injEq] at h
            subst h
            rw [NF.eval_zero]
            by_cases h3 : p < 8 * m
            · have h4 : 64 ≤ p + 8 * t := by omega
              simp only [h3, decide_true, Bool.true_and]
              rw [BitVec.testBit_toNat]
              exact BitVec.getLsbD_of_ge _ _ h4
            · simp [h3]
        case trunc =>
          simp only [symBitF] at h
          simp only [Sym.eval, UnOp.apply, ext, low, BitVec.getLsbD_setWidth, hp, decide_true, Bool.true_and]
          by_cases h2 : p < w.bits
          · simp only [h2, ↓reduceIte] at h
            rw [← ihS _ _ _ h hp]
            simp only [h2, decide_true, Bool.true_and]
          · simp only [h2, ↓reduceIte, Option.some.injEq] at h
            subst h
            simp only [h2, decide_false, Bool.false_and, NF.eval_zero]
        case zext w' =>
          simp only [symBitF] at h
          simp only [Sym.eval, UnOp.apply, ext, low, BitVec.getLsbD_setWidth, hp, decide_true, Bool.true_and]
          by_cases h2 : p < w'.bits ∧ p < w.bits
          · simp only [h2, and_self, ↓reduceIte] at h
            rw [← ihS _ _ _ h hp]
            simp only [h2.1, h2.2, decide_true, Bool.true_and]
          · simp only [h2, ↓reduceIte, Option.some.injEq] at h
            subst h
            rw [NF.eval_zero]
            have h3 : ¬p < w'.bits ∨ ¬p < w.bits := by omega
            rcases h3 with h3 | h3 <;> simp only [h3, decide_false, Bool.false_and, Bool.and_false]
      | _ => simp [symBitF] at h
    · cases v with
      | reg _ => simp [vecBitF] at h
      | lanes4 a b c d =>
        simp only [vecBitF] at h
        rw [VSym.eval, show (Sym.eval E d ++ Sym.eval E c ++ (Sym.eval E b ++ Sym.eval E a)).zeroExtend 512 =
          (Sym.eval E d ++ Sym.eval E c ++ (Sym.eval E b ++ Sym.eval E a)).setWidth 512 from rfl, lanes4_bit]
        by_cases hp : p < 256
        · simp only [hp, ↓reduceIte] at h
          rw [← eval_getD, ← ihS _ _ _ h (Nat.mod_lt _ (by decide))]
          simp [hp]
        · simp only [hp, ↓reduceIte, Option.some.injEq] at h
          subst h
          simp [hp, NF.eval_zero]
      | bin op w x y =>
        simp only [vecBitF] at h
        by_cases hp : p < w.bits
        · simp only [hp, ↓reduceIte] at h
          rw [VSym.eval]
          cases op <;> (try (simp at h; done))
          case xor =>
            simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
            obtain ⟨a1, ha1, b1, hb1, rfl⟩ := h
            rw [xor_bit, NF.eval_xor, ← ihV _ _ _ ha1, ← ihV _ _ _ hb1]
            simp [hp]
          case and =>
            simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
            obtain ⟨a1, ha1, b1, hb1, h⟩ := h
            rw [and_bit, andNF_ok h, ← ihV _ _ _ ha1, ← ihV _ _ _ hb1]
            simp [hp]
          case andn =>
            simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
            obtain ⟨a1, ha1, b1, hb1, h⟩ := h
            rw [andn_bit, andNF_ok h, NF.eval_not, ← ihV _ _ _ ha1, ← ihV _ _ _ hb1]
            simp [hp]
          case or =>
            simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
            obtain ⟨a1, ha1, b1, hb1, h⟩ := h
            rw [or_bit, orNF_ok h, ← ihV _ _ _ ha1, ← ihV _ _ _ hb1]
            simp [hp]
          case unpack c high =>
            by_cases hc : c = 8 ∨ c = 16 ∨ c = 32 ∨ c = 64
            · simp only [hc, ↓reduceIte] at h
              rw [unpack_bit c high w _ _ hc hp]
              split <;> rename_i hq <;> simp only [hq, ↓reduceIte] at h <;> exact ihV _ _ _ h
            · simp [hc] at h
          case shuffleBytes =>
            simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
            obtain ⟨ms, hms, a0, ha0, a1, ha1, a2, ha2, a3, ha3, h⟩ := h
            rw [shuffle_bit w _ _ hp]
            split at h
            · rename_i tb htb
              exact shufNFT_ok E (fun j hj k hk => litTable_ok E htb hp hj hk) (ihV _ _ _ hms) (ihV _ _ _ ha0)
                (ihV _ _ _ ha1)
                (ihV _ _ _ ha2) (ihV _ _ _ ha3) (Nat.mod_lt _ (by decide)) h
            · exact shufNF_ok E (fun q nf hq => ihV _ _ _ hq) (ihV _ _ _ hms) (ihV _ _ _ ha0) (ihV _ _ _ ha1)
                (ihV _ _ _ ha2) (ihV _ _ _ ha3) (Nat.mod_lt _ (by decide)) h
          case permute128 imm =>
            rw [permute128_bit imm w _ _ hp]
            by_cases h8 : ((imm % 256) >>> (4 * (p / 128))) % 16 / 8 = 1
            · simp only [h8, ↓reduceIte, Option.some.injEq] at h
              subst h
              simp [h8, NF.eval_zero]
            · simp only [h8, ↓reduceIte] at h ⊢
              by_cases hb : 128 * (((imm % 256) >>> (4 * (p / 128))) % 16 % 2) + p % 128 < w.bits
              · simp only [hb, ↓reduceIte] at h ⊢
                split <;> rename_i hs <;> simp only [hs, ↓reduceIte] at h <;> exact ihV _ _ _ h
              · simp only [hb, ↓reduceIte, Option.some.injEq] at h ⊢
                subst h
                rfl
          case insert128 j =>
            rw [insert128_bit j w _ _ hp]
            split <;> rename_i hj <;> simp only [hj, ↓reduceIte] at h <;> exact ihV _ _ _ h
        · simp only [hp, ↓reduceIte, Option.some.injEq] at h
          subst h
          rw [VSym.eval, NF.eval_zero]
          cases op <;> simp only [VBin.apply, vext_bit] <;> exact BitVec.getLsbD_of_ge _ _ (by omega)
      | un op w x =>
        simp only [vecBitF] at h
        by_cases hp : p < w.bits
        · simp only [hp, ↓reduceIte] at h
          rw [VSym.eval]
          cases op <;> (try (simp at h; done))
          case low =>
            rw [low_bit, ← ihV _ _ _ h]
            simp [hp]
          case shlq n =>
            rw [shlq_bit n w _ hp]
            split <;> rename_i hn <;> simp only [hn, ↓reduceIte, Option.some.injEq] at h
            · exact ihV _ _ _ h
            · subst h
              rfl
          case shrq n =>
            rw [shrq_bit n w _ hp]
            split <;> rename_i hn <;> simp only [hn, ↓reduceIte, Option.some.injEq] at h
            · exact ihV _ _ _ h
            · subst h
              rfl
          case broadcast c =>
            by_cases hc : c = 8 ∨ c = 16 ∨ c = 32 ∨ c = 64
            · simp only [hc, ↓reduceIte] at h
              rw [broadcast_bit c w _ hc hp]
              exact ihV _ _ _ h
            · simp [hc] at h
          case broadcast128 =>
            rw [broadcast128_bit w _ hp]
            exact ihV _ _ _ h
          case permq imm =>
            rw [permq_bit imm w _ hp]
            split <;> rename_i hs <;> simp only [hs, ↓reduceIte, Option.some.injEq] at h
            · exact ihV _ _ _ h
            · subst h
              rfl
        · simp only [hp, ↓reduceIte, Option.some.injEq] at h
          subst h
          rw [VSym.eval, NF.eval_zero]
          cases op <;> simp only [VUn.apply, vext_bit] <;>
            exact BitVec.getLsbD_of_ge _ _ (by cases w <;> simp_all <;> omega)
      | blendv w a b m =>
        simp only [vecBitF] at h
        by_cases hp : p < w.bits
        · simp only [hp, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
          obtain ⟨sb, hsb, h⟩ := h
          rw [VSym.eval, blendv_bit w _ _ _ hp]
          have hm : (m.eval E).getLsbD (8 * (p / 8) + 7) = sb := by
            obtain ⟨nf, hnf, hc⟩ := hsb
            rw [ihV _ _ _ hnf, NF.eval_isConst hc]
          rw [hm]
          cases sb <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> exact ihV _ _ _ h
        · simp only [hp, ↓reduceIte, Option.some.injEq] at h
          subst h
          rw [VSym.eval, NF.eval_zero, vext_bit]
          exact BitVec.getLsbD_of_ge _ _ (by omega)

/-- A vector's bit, from its normal form. -/
theorem vecBitF_ok (E : Env) {f : Nat} {v : VSym} {p : Nat} {n : NF} (h : vecBitF f v p = some n) :
    (v.eval E).getLsbD p = n.eval E := (nf_okF E f).2 v p n h

/-- A value's bit below 64, from its normal form. -/
theorem symBitF_ok (E : Env) {f : Nat} {x : Sym} {p : Nat} {n : NF} (h : symBitF f x p = some n) (hp : p < 64) :
    (x.eval E).getLsbD p = n.eval E := (nf_okF E f).1 x p n h hp

/-- **A region's bit after a walk**, from `symBitF`'s normal form of the byte the walk leaves there. -/
theorem region_bitF {E : Env} {S : SState} {st : MachineData} (hm : Match E S st) (hwf : E.WF) {r o sz : Nat}
    (hr : S.regions[r]? = some sz) (ho : o < sz) {f t : Nat} {n : NF}
    (h : symBitF f (loadSym S.mem r o 1) t = some n) (ht : t < 8) :
    (memByte st.dmem (E.base r + BitVec.ofNat 64 o)).getLsbD t = n.eval E := by
  have hl := hm.read hwf hr (o := o) (n := 1) (by omega) (by decide)
  rw [getLsbD_memByte, ← symBitF_ok E h (by omega), ← BitVec.testBit_toNat]
  cases hg : st.dmem.get? (E.base r + BitVec.ofNat 64 o) with
  | none =>
    exfalso
    simp only [Mem.loadInt, Mem.loadBytes, List.range_one, List.map_cons, List.map_nil, BitVec.add_zero, hg,
      List.mapM_cons, id] at hl
    simp at hl
  | some b =>
    rw [loadInt_of_get? _ _ 1 (fun _ => b) (fun i hi => by
      obtain rfl : i = 0 := by omega
      simpa using hg)] at hl
    simp only [List.range_one, List.map_cons, List.map_nil, Int.ofBytes, List.foldr_cons, List.foldr_nil,
      Int.zero_mul, Int.zero_add, Option.some.injEq, Int.ofNat_inj] at hl
    simp only [Option.getD_some]
    rw [hl]

end

end

end X86.Pilot.VecBytes
