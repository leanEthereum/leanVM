module

public import X86.Pilot.VecLanes
public import X86.Sym.Lanes
public import X86.Sym.Simp
import all Kraken.Mem

/-!
# Bits of symbolic values as XORs of source bits and nibble lookups

A byte-shuffling kernel moves, masks and XORs bytes and looks bytes up in 16-byte tables at a nibble
(`VPSHUFB`). Every output bit is then an XOR of atoms of the walk's initial memory: a source bit (`Atom.bit`), or a
bit of a table entry at a nibble of a source byte (`Atom.lut`), plus a constant (`NF`). `symBit` and `vecBit`
compute that form for one bit of a symbolic value, through the ops such kernels use (`vecBit`'s cases); `vecBit_ok`
proves it is the bit's value. A kernel's correctness is then one decision per output bit against a model computed
into the same form, compared up to XOR cancellation (`NF.equiv`, `NF.equiv_ok`).
-/

namespace X86.Pilot.VecBytes

open X86.Sym

@[expose] public section

/-- A bit of a walk's initial memory, or of a table entry at a nibble of it. -/
inductive Atom
  /-- Bit `b` of byte `o` of region `r`. -/
  | bit (r o b : Nat)
  /-- Bit `k` of `t`'s entry at the nibble from bit `p` of byte `o` of region `r`. -/
  | lut (t : List Nat) (r o p k : Nat)
  deriving DecidableEq, Repr

/-- A bit: a constant XOR its atoms. -/
structure NF where
  c : Bool
  atoms : List Atom
  deriving DecidableEq, Repr

def NF.zero : NF := ⟨false, []⟩
def NF.const (b : Bool) : NF := ⟨b, []⟩
def NF.xor (a b : NF) : NF := ⟨a.c ^^ b.c, a.atoms ++ b.atoms⟩
def NF.not (a : NF) : NF := ⟨!a.c, a.atoms⟩
def NF.isConst : NF → Option Bool
  | ⟨c, []⟩ => some c
  | _ => none

/-- An AND of two bits, one of them a constant. -/
def andNF (a b : NF) : Option NF :=
  match a.isConst, b.isConst with
  | some false, _ => some .zero
  | _, some false => some .zero
  | some true, _ => some b
  | _, some true => some a
  | _, _ => none

/-- An OR of two bits, one of them a constant. -/
def orNF (a b : NF) : Option NF :=
  match a.isConst, b.isConst with
  | some true, _ => some (.const true)
  | _, some true => some (.const true)
  | some false, _ => some b
  | _, some false => some a
  | _, _ => none

/-- A bit that is one source bit. -/
def asBit : NF → Option (Nat × Nat × Nat)
  | ⟨false, [.bit r o b]⟩ => some (r, o, b)
  | _ => none

/-- Four bits that are a nibble of one source byte: its region, byte and lowest bit. -/
def nibble (n0 n1 n2 n3 : NF) : Option (Nat × Nat × Nat) :=
  match asBit n0 with
  | some (r, o, b) =>
    if asBit n1 = some (r, o, b + 1) ∧ asBit n2 = some (r, o, b + 2) ∧ asBit n3 = some (r, o, b + 3) ∧
        b + 3 < 8 then
      some (r, o, b) else none
  | none => none

/-- A byte of eight bits. -/
def byteOfBits (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : Nat :=
  (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) + (if b3 then 8 else 0) +
    (if b4 then 16 else 0) + (if b5 then 32 else 0) + (if b6 then 64 else 0) + (if b7 then 128 else 0)

/-- Eight constant bits as a byte. -/
def constByte (g : Nat → Option NF) : Option Nat := do
  let b0 ← (g 0).bind NF.isConst
  let b1 ← (g 1).bind NF.isConst
  let b2 ← (g 2).bind NF.isConst
  let b3 ← (g 3).bind NF.isConst
  let b4 ← (g 4).bind NF.isConst
  let b5 ← (g 5).bind NF.isConst
  let b6 ← (g 6).bind NF.isConst
  let b7 ← (g 7).bind NF.isConst
  some (byteOfBits b0 b1 b2 b3 b4 b5 b6 b7)

/-- Bit `t` of byte `i` of a `VPSHUFB`, from its index byte's top bit `ms` and low nibble `n0..n3` and the table's
bits `xb`: zero, a table bit at a constant index, or a lookup at a source nibble into a constant table. -/
def shufNF (ms n0 n1 n2 n3 : NF) (xb : Nat → Option NF) (i t : Nat) : Option NF :=
  match ms.isConst with
  | some true => some .zero
  | some false =>
    match n0.isConst, n1.isConst, n2.isConst, n3.isConst with
    | some b0, some b1, some b2, some b3 =>
      xb (8 * (16 * (i / 16) + ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
        (if b3 then 8 else 0))) + t)
    | _, _, _, _ =>
      match nibble n0 n1 n2 n3 with
      | some (r, o, b) => do
        let tb ← (List.range 16).mapM fun q => constByte fun k => xb (8 * (16 * (i / 16) + q) + k)
        some ⟨false, [.lut tb r o b t]⟩
      | none => none
  | none => none

/-- The source of bit `p` of `unpackLanes c high a b`: whether `b`, and its bit. -/
def unpackSrc (c : Nat) (high : Bool) (p : Nat) : Bool × Nat :=
  let L := p / c
  let n := 128 / c
  let k := n * (L / n) + (if high then n / 2 else 0) + L % n / 2
  (L % 2 == 1, c * k + p % c)

mutual

/-- Bit `p < 64` of a symbolic value, in normal form, if the ops it goes through allow (`fuel` bounds the depth). -/
def symBit : Nat → Sym → Nat → Option NF
  | 0, _, _ => none
  | _ + 1, .lit n, p => some (.const (n.testBit p))
  | _ + 1, .load r o n, p =>
    if n ≤ 8 then (if p < 8 * n then some ⟨false, [.bit r (o + p / 8) (p % 8)]⟩ else some .zero) else none
  | f + 1, .vlane v j, p => vecBit f v (64 * j + p)
  | f + 1, .bin .xor .W64 a b, p => do
    let x ← symBit f a p
    let y ← symBit f b p
    some (x.xor y)
  | f + 1, .bin .and .W64 a b, p => do
    let x ← symBit f a p
    let y ← symBit f b p
    andNF x y
  | f + 1, .bin .or .W64 a b, p => do
    let x ← symBit f a p
    let y ← symBit f b p
    orNF x y
  | f + 1, .bin .shl .W64 a (.lit s), p =>
    if s < 64 then (if s ≤ p then symBit f a (p - s) else some .zero) else none
  | f + 1, .bin .shr .W64 a (.lit s), p =>
    if s < 64 then (if p + s < 64 then symBit f a (p + s) else some .zero) else none
  | f + 1, .un (.bytes t n) _ a, p =>
    if p < 8 * n ∧ 8 * t + p < 64 then symBit f a (8 * t + p) else some .zero
  | f + 1, .un .trunc w a, p => if p < w.bits then symBit f a p else some .zero
  | f + 1, .un (.zext w') w a, p => if p < w'.bits ∧ p < w.bits then symBit f a p else some .zero
  | _ + 1, _, _ => none

/-- Bit `p` of a symbolic vector, in normal form, if the ops it goes through allow. -/
def vecBit : Nat → VSym → Nat → Option NF
  | 0, _, _ => none
  | f + 1, .lanes4 a b c d, p =>
    if p < 256 then symBit f ([a, b, c, d].getD (p / 64) a) (p % 64) else some .zero
  | f + 1, .bin op w x y, p =>
    if p < w.bits then
      match op with
      | .xor => do
        let a ← vecBit f x p
        let b ← vecBit f y p
        some (a.xor b)
      | .and => do
        let a ← vecBit f x p
        let b ← vecBit f y p
        andNF a b
      | .andn => do
        let a ← vecBit f x p
        let b ← vecBit f y p
        andNF a.not b
      | .or => do
        let a ← vecBit f x p
        let b ← vecBit f y p
        orNF a b
      | .unpack c high =>
        if c = 8 ∨ c = 16 ∨ c = 32 ∨ c = 64 then
          let q := unpackSrc c high p
          vecBit f (if q.1 then y else x) q.2
        else none
      | .shuffleBytes => do
        let ms ← vecBit f y (8 * (p / 8) + 7)
        let n0 ← vecBit f y (8 * (p / 8))
        let n1 ← vecBit f y (8 * (p / 8) + 1)
        let n2 ← vecBit f y (8 * (p / 8) + 2)
        let n3 ← vecBit f y (8 * (p / 8) + 3)
        shufNF ms n0 n1 n2 n3 (fun q => vecBit f x q) (p / 8) (p % 8)
      | .permute128 imm =>
        let sel := ((imm % 256) >>> (4 * (p / 128))) % 16
        if sel / 8 = 1 then some .zero
        else if 128 * (sel % 2) + p % 128 < w.bits then
          vecBit f (if sel / 2 % 2 = 1 then y else x) (128 * (sel % 2) + p % 128)
        else some .zero
      | .insert128 j => if p / 128 = j then vecBit f y (p % 128) else vecBit f x p
      | _ => none
    else some .zero
  | f + 1, .un op w x, p =>
    if p < w.bits then
      match op with
      | .low => vecBit f x p
      | .shlq n => if n < 64 ∧ n ≤ p % 64 then vecBit f x (p - n) else some .zero
      | .shrq n => if n < 64 ∧ p % 64 + n < 64 then vecBit f x (p + n) else some .zero
      | .broadcast c => if c = 8 ∨ c = 16 ∨ c = 32 ∨ c = 64 then vecBit f x (p % c) else none
      | .broadcast128 => vecBit f x (p % 128)
      | .permq imm =>
        let s := 64 * ((imm >>> (2 * (p / 64))) % 4) + p % 64
        if s < w.bits then vecBit f x s else some .zero
      | _ => none
    else some .zero
  | f + 1, .blendv w a b m, p =>
    if p < w.bits then do
      let s ← (vecBit f m (8 * (p / 8) + 7)).bind NF.isConst
      if s then vecBit f b p else vecBit f a p
    else some .zero
  | _ + 1, _, _ => none

end

/-! ## Values -/

/-- The byte of data memory at `a`. -/
def memByte (d : DataMem) (a : BitVec 64) : BitVec 8 := ((d.get? a).getD 0).toBitVec

def Atom.eval (E : Env) : Atom → Bool
  | .bit r o b => (memByte E.mem0 (E.base r + BitVec.ofNat 64 o)).getLsbD b
  | .lut t r o p k =>
    (BitVec.ofNat 8 (t.getD (((memByte E.mem0 (E.base r + BitVec.ofNat 64 o)).toNat >>> p) % 16) 0)).getLsbD k

def xorAll (E : Env) : List Atom → Bool
  | [] => false
  | a :: l => a.eval E ^^ xorAll E l

def NF.eval (E : Env) (n : NF) : Bool := n.c ^^ xorAll E n.atoms

/-! ## The NF algebra -/

theorem NF.eval_xor (E : Env) (a b : NF) : (a.xor b).eval E = (a.eval E ^^ b.eval E) := by
  have h : ∀ l l' : List Atom, xorAll E (l ++ l') = (xorAll E l ^^ xorAll E l') := by
    intro l l'
    induction l with
    | nil => simp [xorAll]
    | cons x xs ih => simp [xorAll, ih]
  simp only [NF.eval, NF.xor, h]
  cases a.c <;> cases b.c <;> cases xorAll E a.atoms <;> cases xorAll E b.atoms <;> rfl

theorem NF.eval_not (E : Env) (a : NF) : a.not.eval E = !a.eval E := by
  simp only [NF.eval, NF.not]
  cases a.c <;> cases xorAll E a.atoms <;> rfl

theorem NF.eval_isConst {E : Env} {a : NF} {b : Bool} (h : a.isConst = some b) : a.eval E = b := by
  rcases a with ⟨c, _ | ⟨x, l⟩⟩
  · simp only [NF.isConst, Option.some.injEq] at h
    subst h
    simp [NF.eval, xorAll]
  · simp [NF.isConst] at h

theorem NF.eval_zero (E : Env) : NF.zero.eval E = false := rfl
theorem NF.eval_const (E : Env) (b : Bool) : (NF.const b).eval E = b := by simp [NF.eval, NF.const, xorAll]

theorem andNF_ok {E : Env} {a b n : NF} (h : andNF a b = some n) : n.eval E = (a.eval E && b.eval E) := by
  unfold andNF at h
  split at h <;> (try (injection h with h; subst h)) <;> simp_all [NF.eval_isConst, NF.eval_zero]

theorem orNF_ok {E : Env} {a b n : NF} (h : orNF a b = some n) : n.eval E = (a.eval E || b.eval E) := by
  unfold orNF at h
  split at h <;> (try (injection h with h; subst h)) <;> simp_all [NF.eval_isConst, NF.eval_const]

/-! ## Bits of values -/

theorem ofBytes_cons (b : UInt8) (l : List UInt8) : Nat.ofBytes (b :: l) = 2 ^ 8 * Nat.ofBytes l + b.toNat := by
  simp only [Nat.ofBytes, List.foldr_cons]
  omega

theorem intOfBytes (l : List UInt8) : Int.ofBytes l = (Nat.ofBytes l : Int) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have e1 : Int.ofBytes (b :: l) = Int.ofBytes l * 256 + b.toNat := rfl
    have e2 : Nat.ofBytes (b :: l) = Nat.ofBytes l * 256 + b.toNat := rfl
    rw [e1, e2, ih]
    omega

theorem testBit_ofBytes : ∀ (l : List UInt8) (p : Nat),
    (Nat.ofBytes l).testBit p = ((l.getD (p / 8) 0).toNat.testBit (p % 8))
  | [], p => by simp [Nat.ofBytes]
  | b :: l, p => by
    rw [ofBytes_cons, Nat.testBit_two_pow_mul_add _ (UInt8.toNat_lt b)]
    by_cases hp : p < 8
    · simp [hp, Nat.div_eq_of_lt hp, Nat.mod_eq_of_lt hp]
    · simp only [hp, ↓reduceIte]
      rw [testBit_ofBytes l (p - 8)]
      have h1 : p / 8 = (p - 8) / 8 + 1 := by omega
      have h2 : p % 8 = (p - 8) % 8 := by omega
      rw [h1, h2]
      simp

theorem getLsbD_memByte (d : DataMem) (a : BitVec 64) (k : Nat) :
    (memByte d a).getLsbD k = ((d.get? a).getD 0).toNat.testBit k := by
  simp [memByte, ← BitVec.testBit_toNat]

theorem load_bit (E : Env) {r o n p : Nat} (hp : p < 64) :
    (E.load r o n).getLsbD p =
      (decide (p < 8 * n) && (memByte E.mem0 (E.base r + BitVec.ofNat 64 (o + p / 8))).getLsbD (p % 8)) := by
  unfold Env.load
  rw [intOfBytes, BitVec.ofInt_natCast, BitVec.getLsbD_ofNat, testBit_ofBytes, getLsbD_memByte]
  simp only [hp, decide_true, Bool.true_and]
  by_cases h : p < 8 * n
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
    simp [h]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
    simp [h]

/-! ## Bits of vector operations -/

theorem vext_bit (w : AvxWidth) (v : w.type) (p : Nat) : (vext w v).getLsbD p = v.getLsbD p := by
  unfold vext
  simp only [BitVec.getLsbD_setWidth]
  by_cases h : p < 512
  · simp [h]
  · simp only [h, decide_false, Bool.false_and]
    rw [BitVec.getLsbD_of_ge _ _ (by cases w <;> simp <;> omega)]

theorem vlow_bit (w : AvxWidth) (x : BitVec 512) (p : Nat) :
    (vlow w x).getLsbD p = (decide (p < w.bits) && x.getLsbD p) := by
  simp [vlow, BitVec.take, BitVec.getLsbD_extractLsb']

theorem lane_bit {n : Nat} (x : BitVec n) (c k t : Nat) (ht : t < c) :
    (x.lane c k).getLsbD t = x.getLsbD (c * k + t) := by
  simp [BitVec.lane, ht]

theorem lanes4_bit (a b c d : BitVec 64) (p : Nat) :
    (((d ++ c) ++ (b ++ a)).setWidth 512).getLsbD p =
      (decide (p < 256) && ([a, b, c, d].getD (p / 64) a).getLsbD (p % 64)) := by
  by_cases h : p < 256
  · have key : (((d ++ c) ++ (b ++ a)).setWidth 512).getLsbD p =
        ((((d ++ c) ++ (b ++ a)).setWidth 512).extractLsb' (64 * (p / 64)) 64).getLsbD (p % 64) := by
      rw [BitVec.getLsbD_extractLsb']
      simp only [Nat.mod_lt _ (show 0 < 64 by decide), decide_true, Bool.true_and]
      rw [Nat.div_add_mod]
    rw [key]
    have : p / 64 = 0 ∨ p / 64 = 1 ∨ p / 64 = 2 ∨ p / 64 = 3 := by omega
    rcases this with h1 | h1 | h1 | h1 <;> rw [h1]
    · rw [show 64 * 0 = 0 from rfl, BitVec.extractLsb'_lanes4_0]; simp [h]
    · rw [show 64 * 1 = 64 from rfl, BitVec.extractLsb'_lanes4_64]; simp [h]
    · rw [show 64 * 2 = 128 from rfl, BitVec.extractLsb'_lanes4_128]; simp [h]
    · rw [show 64 * 3 = 192 from rfl, BitVec.extractLsb'_lanes4_192]; simp [h]
  · simp only [BitVec.getLsbD_setWidth, h, decide_false, Bool.false_and, Bool.and_eq_false_imp]
    intro _
    exact BitVec.getLsbD_of_ge _ _ (by omega)

theorem byteOfBits_testBit : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool, ∀ k < 8,
    (byteOfBits b0 b1 b2 b3 b4 b5 b6 b7).testBit k = [b0, b1, b2, b3, b4, b5, b6, b7].getD k false := by
  decide +kernel

theorem byteOfBits_lt : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool, byteOfBits b0 b1 b2 b3 b4 b5 b6 b7 < 256 := by
  decide +kernel

theorem mod16_bits : ∀ n < 256, n % 16 =
    (if n.testBit 0 then 1 else 0) + (if n.testBit 1 then 2 else 0) + (if n.testBit 2 then 4 else 0) +
      (if n.testBit 3 then 8 else 0) := by
  decide +kernel

theorem mod16_shift {n m b : Nat} (h : ∀ k < 4, n.testBit k = m.testBit (b + k)) : n % 16 = (m >>> b) % 16 := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [show (16 : Nat) = 2 ^ 4 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hk : k < 4
  · simp [hk, h k hk]
  · simp [hk]

theorem bits_cases (w : AvxWidth) : w.bits = 128 ∨ w.bits = 256 ∨ w.bits = 512 := by cases w <;> simp

theorem xor_bit (w : AvxWidth) (X Y : BitVec 512) (p : Nat) :
    (VBin.apply .xor w X Y).getLsbD p = (decide (p < w.bits) && (X.getLsbD p ^^ Y.getLsbD p)) := by
  simp only [VBin.apply, vext_bit, BitVec.getLsbD_xor, vlow_bit]
  cases decide (p < w.bits) <;> simp

theorem and_bit (w : AvxWidth) (X Y : BitVec 512) (p : Nat) :
    (VBin.apply .and w X Y).getLsbD p = (decide (p < w.bits) && (X.getLsbD p && Y.getLsbD p)) := by
  simp only [VBin.apply, vext_bit, BitVec.getLsbD_and, vlow_bit]
  cases decide (p < w.bits) <;> simp

theorem andn_bit (w : AvxWidth) (X Y : BitVec 512) (p : Nat) :
    (VBin.apply .andn w X Y).getLsbD p = (decide (p < w.bits) && (!X.getLsbD p && Y.getLsbD p)) := by
  simp only [VBin.apply, vext_bit, BitVec.getLsbD_and, BitVec.getLsbD_not, vlow_bit]
  by_cases h : p < w.bits <;> simp [h]

theorem or_bit (w : AvxWidth) (X Y : BitVec 512) (p : Nat) :
    (VBin.apply .or w X Y).getLsbD p = (decide (p < w.bits) && (X.getLsbD p || Y.getLsbD p)) := by
  simp only [VBin.apply, vext_bit, BitVec.getLsbD_or, vlow_bit]
  cases decide (p < w.bits) <;> simp

theorem unpack_bit (c : Nat) (high : Bool) (w : AvxWidth) (X Y : BitVec 512) {p : Nat}
    (hc : c = 8 ∨ c = 16 ∨ c = 32 ∨ c = 64) (hp : p < w.bits) :
    (VBin.apply (.unpack c high) w X Y).getLsbD p =
      (if (unpackSrc c high p).1 then Y else X).getLsbD (unpackSrc c high p).2 := by
  simp only [VBin.apply, vext_bit, BitVec.unpackLanes]
  cases w <;> simp only [AvxWidth.bits] at hp <;> rcases hc with rfl | rfl | rfl | rfl <;>
    rw [VecLanes.getLsbD_ofLanes _ (by decide) hp (by omega)] <;> simp only [unpackSrc] <;>
    split <;> rename_i hL <;> simp only [beq_iff_eq] at hL <;>
    rw [lane_bit _ _ _ _ (Nat.mod_lt _ (by decide)), vlow_bit] <;> cases high <;> simp [hL]
  all_goals first
    | (intro _; omega)
    | (split <;> rename_i h2 <;> first | omega |
        (simp only [Bool.and_eq_right_iff_imp, decide_eq_true_eq]; intro _; omega))

theorem shuffle_bit (w : AvxWidth) (X Y : BitVec 512) {p : Nat} (hp : p < w.bits) :
    (VBin.apply .shuffleBytes w X Y).getLsbD p =
      (if Y.getLsbD (8 * (p / 8) + 7) then false else
        X.getLsbD (8 * (16 * (p / 8 / 16) + ((if Y.getLsbD (8 * (p / 8)) then 1 else 0) +
          (if Y.getLsbD (8 * (p / 8) + 1) then 2 else 0) + (if Y.getLsbD (8 * (p / 8) + 2) then 4 else 0) +
          (if Y.getLsbD (8 * (p / 8) + 3) then 8 else 0))) + p % 8)) := by
  simp only [VBin.apply, vext_bit, BitVec.shuffleBytes]
  have hb := bits_cases w
  rw [VecLanes.getLsbD_ofLanes _ (by decide) hp (by rcases hb with h | h | h <;> rw [h] at hp ⊢ <;> omega)]
  have hmsb : ((vlow w Y).lane 8 (p / 8)).msb = Y.getLsbD (8 * (p / 8) + 7) := by
    rw [BitVec.msb_eq_getLsbD_last, lane_bit _ _ _ _ (by decide), vlow_bit]
    simp only [show 8 * (p / 8) + (8 - 1) < w.bits by rcases hb with h | h | h <;> rw [h] at hp ⊢ <;> omega,
      decide_true, Bool.true_and]
  have hbit : ∀ k < 8, ((vlow w Y).lane 8 (p / 8)).toNat.testBit k = Y.getLsbD (8 * (p / 8) + k) := by
    intro k hk
    rw [BitVec.testBit_toNat, lane_bit _ _ _ _ hk, vlow_bit]
    simp only [show 8 * (p / 8) + k < w.bits by rcases hb with h | h | h <;> rw [h] at hp ⊢ <;> omega,
      decide_true, Bool.true_and]
  rw [hmsb, mod16_bits _ (BitVec.isLt _), hbit 0 (by decide), hbit 1 (by decide), hbit 2 (by decide),
    hbit 3 (by decide)]
  by_cases hm : Y.getLsbD (8 * (p / 8) + 7)
  · simp [hm]
  · simp only [hm, Bool.false_eq_true, ↓reduceIte]
    rw [lane_bit _ _ _ _ (Nat.mod_lt _ (by decide)), vlow_bit, Nat.add_zero]
    have : 8 * (16 * (p / 8 / 16) + ((if Y.getLsbD (8 * (p / 8)) then 1 else 0) +
        (if Y.getLsbD (8 * (p / 8) + 1) then 2 else 0) + (if Y.getLsbD (8 * (p / 8) + 2) then 4 else 0) +
        (if Y.getLsbD (8 * (p / 8) + 3) then 8 else 0))) + p % 8 < w.bits := by
      rcases hb with h | h | h <;> rw [h] at hp ⊢ <;> split <;> split <;> split <;> split <;> omega
    simp [this]

theorem permute128_bit (imm : Nat) (w : AvxWidth) (X Y : BitVec 512) {p : Nat} (hp : p < w.bits) :
    (VBin.apply (.permute128 imm) w X Y).getLsbD p =
      (if ((imm % 256) >>> (4 * (p / 128))) % 16 / 8 = 1 then false
      else if 128 * (((imm % 256) >>> (4 * (p / 128))) % 16 % 2) + p % 128 < w.bits then
        (if ((imm % 256) >>> (4 * (p / 128))) % 16 / 2 % 2 = 1 then Y else X).getLsbD
          (128 * (((imm % 256) >>> (4 * (p / 128))) % 16 % 2) + p % 128)
      else false) := by
  simp only [VBin.apply, vext_bit, BitVec.permute128, BitVec.toNat_ofNat, show 2 ^ 8 = 256 from rfl]
  have hb := bits_cases w
  rw [VecLanes.getLsbD_ofLanes _ (by decide) hp (by rcases hb with h | h | h <;> rw [h] at hp ⊢ <;> omega)]
  generalize ((imm % 256) >>> (4 * (p / 128))) % 16 = sel
  by_cases h8 : sel / 8 = 1
  · simp [h8]
  · have hm := Nat.mod_lt p (show 0 < 128 by decide)
    by_cases hs : sel / 2 % 2 = 1 <;> simp only [h8, hs, beq_iff_eq, ↓reduceIte] <;>
      rw [lane_bit _ _ _ _ hm, vlow_bit] <;> by_cases hb2 : 128 * (sel % 2) + p % 128 < w.bits <;> simp [hb2]

theorem insert128_bit (j : Nat) (w : AvxWidth) (X Y : BitVec 512) {p : Nat} (hp : p < w.bits) :
    (VBin.apply (.insert128 j) w X Y).getLsbD p = if p / 128 = j then Y.getLsbD (p % 128) else X.getLsbD p := by
  simp only [VBin.apply, vext_bit]
  have hb := bits_cases w
  rw [VecLanes.getLsbD_ofLanes _ (by decide) hp (by rcases hb with h | h | h <;> rw [h] at hp ⊢ <;> omega)]
  split
  · rename_i h1
    simp only [beq_iff_eq] at h1
    rw [vlow_bit]
    simp [h1, Nat.mod_lt _ (show 0 < 128 by decide)]
  · rename_i h1
    simp only [beq_iff_eq] at h1
    rw [lane_bit _ _ _ _ (Nat.mod_lt _ (by decide)), vlow_bit, Nat.div_add_mod]
    simp [h1, hp]

theorem low_bit (w : AvxWidth) (X : BitVec 512) (p : Nat) :
    (VUn.apply .low w X).getLsbD p = (decide (p < w.bits) && X.getLsbD p) := by
  simp only [VUn.apply, vext_bit, vlow_bit]

theorem shlq_bit (n : Nat) (w : AvxWidth) (X : BitVec 512) {p : Nat} (hp : p < w.bits) :
    (VUn.apply (.shlq n) w X).getLsbD p = (if n < 64 ∧ n ≤ p % 64 then X.getLsbD (p - n) else false) := by
  simp only [VUn.apply, vext_bit, BitVec.mapLanes]
  have hb := bits_cases w
  rw [VecLanes.getLsbD_ofLanes _ (by decide) hp (by rcases hb with h | h | h <;> rw [h] at hp ⊢ <;> omega)]
  by_cases hn : n < 64
  · simp only [hn, ↓reduceIte, BitVec.getLsbD_shiftLeft, Nat.mod_lt _ (show 0 < 64 by decide), decide_true,
      Bool.true_and, true_and]
    by_cases h2 : n ≤ p % 64
    · rw [lane_bit _ _ _ _ (by omega), vlow_bit]
      simp [h2, show ¬p % 64 < n by omega, show 64 * (p / 64) + (p % 64 - n) = p - n by omega,
        show p - n < w.bits by omega]
    · simp [h2, show p % 64 < n by omega]
  · simp [hn]

theorem shrq_bit (n : Nat) (w : AvxWidth) (X : BitVec 512) {p : Nat} (hp : p < w.bits) :
    (VUn.apply (.shrq n) w X).getLsbD p = (if n < 64 ∧ p % 64 + n < 64 then X.getLsbD (p + n) else false) := by
  simp only [VUn.apply, vext_bit, BitVec.mapLanes]
  have hb := bits_cases w
  rw [VecLanes.getLsbD_ofLanes _ (by decide) hp (by rcases hb with h | h | h <;> rw [h] at hp ⊢ <;> omega)]
  by_cases hn : n < 64
  · simp only [hn, ↓reduceIte, BitVec.getLsbD_ushiftRight, true_and]
    by_cases h2 : p % 64 + n < 64
    · have e : 64 * (p / 64) + (n + p % 64) = p + n := by omega
      have hlt : p + n < w.bits := by rcases hb with h | h | h <;> rw [h] at hp ⊢ <;> omega
      rw [lane_bit _ _ _ _ (by omega), vlow_bit, e]
      simp only [h2, hlt, decide_true, Bool.true_and, ↓reduceIte]
    · simp only [h2, ↓reduceIte]
      exact BitVec.getLsbD_of_ge _ _ (by omega)
  · simp [hn]

theorem broadcast_bit (c : Nat) (w : AvxWidth) (X : BitVec 512) {p : Nat} (hc : c = 8 ∨ c = 16 ∨ c = 32 ∨ c = 64)
    (hp : p < w.bits) : (VUn.apply (.broadcast c) w X).getLsbD p = X.getLsbD (p % c) := by
  simp only [VUn.apply, vext_bit]
  have hb := bits_cases w
  have hc0 : 0 < c := by rcases hc with rfl | rfl | rfl | rfl <;> decide
  have h1 : p % c < c := Nat.mod_lt _ hc0
  have h2 : p % c < 128 := by rcases hc with rfl | rfl | rfl | rfl <;> omega
  rw [VecLanes.getLsbD_ofLanes _ hc0 hp (Nat.div_lt_div_of_lt_of_dvd (by
    rcases hb with h | h | h <;> rw [h] <;> rcases hc with rfl | rfl | rfl | rfl <;> decide) hp)]
  simp only [BitVec.take, BitVec.getLsbD_extractLsb', h1, decide_true, Bool.true_and, Nat.zero_add, vlow_bit, h2]

theorem broadcast128_bit (w : AvxWidth) (X : BitVec 512) {p : Nat} (hp : p < w.bits) :
    (VUn.apply .broadcast128 w X).getLsbD p = X.getLsbD (p % 128) := by
  simp only [VUn.apply, vext_bit]
  have hb := bits_cases w
  rw [VecLanes.getLsbD_ofLanes _ (by decide) hp (by rcases hb with h | h | h <;> rw [h] at hp ⊢ <;> omega), vlow_bit]
  simp [Nat.mod_lt _ (show 0 < 128 by decide)]

theorem permq_bit (imm : Nat) (w : AvxWidth) (X : BitVec 512) {p : Nat} (hp : p < w.bits) :
    (VUn.apply (.permq imm) w X).getLsbD p =
      (if 64 * ((imm >>> (2 * (p / 64))) % 4) + p % 64 < w.bits then
        X.getLsbD (64 * ((imm >>> (2 * (p / 64))) % 4) + p % 64)
      else false) := by
  simp only [VUn.apply, vext_bit]
  have hb := bits_cases w
  rw [VecLanes.getLsbD_ofLanes _ (by decide) hp (by rcases hb with h | h | h <;> rw [h] at hp ⊢ <;> omega),
    lane_bit _ _ _ _ (Nat.mod_lt _ (by decide)), vlow_bit]
  generalize 64 * ((imm >>> (2 * (p / 64))) % 4) + p % 64 = s
  by_cases h : s < w.bits <;> simp [h]

theorem blendv_bit (w : AvxWidth) (A B M : BitVec 512) {p : Nat} (hp : p < w.bits) :
    (vext w ((vlow w A).blendBytes (vlow w B) (vlow w M))).getLsbD p =
      if M.getLsbD (8 * (p / 8) + 7) then B.getLsbD p else A.getLsbD p := by
  rw [vext_bit, BitVec.blendBytes]
  have hb := bits_cases w
  rw [VecLanes.getLsbD_ofLanes _ (by decide) hp (by rcases hb with h | h | h <;> rw [h] at hp ⊢ <;> omega),
    BitVec.msb_eq_getLsbD_last, lane_bit _ _ _ _ (by decide), vlow_bit]
  have h7 : 8 * (p / 8) + (8 - 1) < w.bits := by rcases hb with h | h | h <;> rw [h] at hp ⊢ <;> omega
  simp only [h7, decide_true, Bool.true_and]
  split <;> rw [lane_bit _ _ _ _ (Nat.mod_lt _ (by decide)), vlow_bit, Nat.div_add_mod] <;> simp [hp]

/-! ## Soundness -/

theorem isConst_some {a : NF} {b : Bool} (h : a.isConst = some b) : a = ⟨b, []⟩ := by
  rcases a with ⟨c, _ | ⟨x, l⟩⟩ <;> simp_all [NF.isConst]

theorem asBit_eval {E : Env} {a : NF} {r o b : Nat} (h : asBit a = some (r, o, b)) :
    a.eval E = (memByte E.mem0 (E.base r + BitVec.ofNat 64 o)).getLsbD b := by
  unfold asBit at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp [NF.eval, xorAll, Atom.eval]
  · simp at h

theorem constByte_ok {g : Nat → Option NF} {v : Nat} (h : constByte g = some v) :
    v < 256 ∧ ∀ k < 8, ∃ nf, g k = some nf ∧ nf.isConst = some (v.testBit k) := by
  unfold constByte at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨b0, h0, b1, h1, b2, h2, b3, h3, b4, h4, b5, h5, b6, h6, b7, h7, rfl⟩ := h
  refine ⟨byteOfBits_lt _ _ _ _ _ _ _ _, fun k hk => ?_⟩
  rw [byteOfBits_testBit _ _ _ _ _ _ _ _ k hk]
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa using h0
  · simpa using h1
  · simpa using h2
  · simpa using h3
  · simpa using h4
  · simpa using h5
  · simpa using h6
  · simpa using h7

theorem mapM_getD {F : Nat → Option Nat} : ∀ (l : List Nat) (t : List Nat), l.mapM F = some t →
    ∀ i < l.length, F l[i]! = some (t.getD i 0)
  | [], _, _, i, hi => by simp at hi
  | a :: l, t, h, i, hi => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    rcases i with _ | i
    · simpa using hb
    · simpa using mapM_getD l bs hbs i (by simp at hi; omega)

theorem nib_sum {m b : Nat} (hm : m < 256) :
    ((if m.testBit b then 1 else 0) + (if m.testBit (b + 1) then 2 else 0) + (if m.testBit (b + 2) then 4 else 0) +
      (if m.testBit (b + 3) then 8 else 0)) = (m >>> b) % 16 := by
  rw [mod16_bits _ (by rw [Nat.shiftRight_eq_div_pow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hm)]
  simp [Nat.testBit_shiftRight]

theorem shufNF_ok (E : Env) {ms n0 n1 n2 n3 n : NF} {xb : Nat → Option NF} {i t : Nat} {X Y : BitVec 512}
    (hx : ∀ q nf, xb q = some nf → X.getLsbD q = nf.eval E) (hms : Y.getLsbD (8 * i + 7) = ms.eval E)
    (h0 : Y.getLsbD (8 * i) = n0.eval E) (h1 : Y.getLsbD (8 * i + 1) = n1.eval E)
    (h2 : Y.getLsbD (8 * i + 2) = n2.eval E) (h3 : Y.getLsbD (8 * i + 3) = n3.eval E) (ht : t < 8)
    (h : shufNF ms n0 n1 n2 n3 xb i t = some n) :
    (if Y.getLsbD (8 * i + 7) then false else
      X.getLsbD (8 * (16 * (i / 16) + ((if Y.getLsbD (8 * i) then 1 else 0) + (if Y.getLsbD (8 * i + 1) then 2 else 0) +
        (if Y.getLsbD (8 * i + 2) then 4 else 0) + (if Y.getLsbD (8 * i + 3) then 8 else 0))) + t)) = n.eval E := by
  unfold shufNF at h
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
      rw [h0, h1, h2, h3, NF.eval_isConst e0, NF.eval_isConst e1, NF.eval_isConst e2, NF.eval_isConst e3]
      exact hx _ _ h
    · split at h
      · rename_i r o b hn
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
        obtain ⟨tb, htb, rfl⟩ := h
        unfold nibble at hn
        split at hn
        · rename_i r' o' b' ha
          simp only [Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at hn
          obtain ⟨⟨ha1, ha2, ha3, hb8⟩, rfl, rfl, rfl⟩ := hn
          have mb := UInt8.toNat_lt ((E.mem0.get? (E.base r' + BitVec.ofNat 64 o')).getD 0)
          rw [h0, h1, h2, h3, asBit_eval ha, asBit_eval ha1, asBit_eval ha2, asBit_eval ha3,
            getLsbD_memByte, getLsbD_memByte, getLsbD_memByte, getLsbD_memByte, nib_sum mb]
          have hj : ((((E.mem0.get? (E.base r' + BitVec.ofNat 64 o')).getD 0).toNat >>> b') % 16) < 16 :=
            Nat.mod_lt _ (by decide)
          have hq := mapM_getD _ tb htb _ (by simp; exact hj)
          simp only [List.getElem!_eq_getElem?_getD, List.getElem?_range hj, Option.getD_some] at hq
          obtain ⟨-, hbits⟩ := constByte_ok hq
          obtain ⟨nf, hnf, hc'⟩ := hbits t ht
          rw [hx _ _ hnf, NF.eval_isConst hc']
          simp only [NF.eval, xorAll, Atom.eval, memByte, Bool.xor_false, Bool.false_xor, BitVec.getLsbD_ofNat, ht,
            decide_true, Bool.true_and]
          rw [UInt8.toNat_toBitVec]
        · simp at hn
      · simp at h
  · simp at h

section
variable [Labels]

theorem eval_getD (E : Env) (a b c d : Sym) (i : Nat) :
    ([a, b, c, d].getD i a).eval E = [a.eval E, b.eval E, c.eval E, d.eval E].getD i (a.eval E) := by
  rcases i with _ | _ | _ | _ | i <;> simp

/-- **The normal form is the bit's value**, at every fuel. -/
theorem nf_ok (E : Env) : ∀ f, (∀ x p n, symBit f x p = some n → p < 64 → (x.eval E).getLsbD p = n.eval E) ∧
    (∀ v p n, vecBit f v p = some n → (v.eval E).getLsbD p = n.eval E)
  | 0 => ⟨fun _ _ _ h => by simp [symBit] at h, fun _ _ _ h => by simp [vecBit] at h⟩
  | f + 1 => by
    obtain ⟨ihS, ihV⟩ := nf_ok E f
    refine ⟨fun x p n h hp => ?_, fun v p n h => ?_⟩
    · cases x with
      | lit c =>
        simp only [symBit, Option.some.injEq] at h
        subst h
        simp only [Sym.eval, BitVec.getLsbD_ofNat, hp, decide_true, Bool.true_and, NF.eval_const]
      | load r o m =>
        simp only [symBit] at h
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
        simp only [symBit] at h
        rw [Sym.eval, BitVec.getLsbD_extractLsb', ← ihV _ _ _ h]
        simp [hp]
      | bin op w a b =>
        cases op <;> cases w <;> (try (simp [symBit] at h; done))
        case xor.W64 =>
          simp only [symBit, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
          obtain ⟨x1, hx1, y1, hy1, rfl⟩ := h
          rw [NF.eval_xor, ← ihS _ _ _ hx1 hp, ← ihS _ _ _ hy1 hp]
          simp [Sym.eval, BinOp.apply, BitVec.getLsbD_xor]
        case and.W64 =>
          simp only [symBit, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
          obtain ⟨x1, hx1, y1, hy1, h⟩ := h
          rw [andNF_ok h, ← ihS _ _ _ hx1 hp, ← ihS _ _ _ hy1 hp]
          simp [Sym.eval, BinOp.apply, BitVec.getLsbD_and]
        case or.W64 =>
          simp only [symBit, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
          obtain ⟨x1, hx1, y1, hy1, h⟩ := h
          rw [orNF_ok h, ← ihS _ _ _ hx1 hp, ← ihS _ _ _ hy1 hp]
          simp [Sym.eval, BinOp.apply, BitVec.getLsbD_or]
        case shl.W64 =>
          cases b <;> (try (simp [symBit] at h; done))
          rename_i sh
          simp only [symBit] at h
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
          cases b <;> (try (simp [symBit] at h; done))
          rename_i sh
          simp only [symBit] at h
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
        cases op <;> (try (simp [symBit] at h; done))
        case bytes t m =>
          simp only [symBit] at h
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
          simp only [symBit] at h
          simp only [Sym.eval, UnOp.apply, ext, low, BitVec.getLsbD_setWidth, hp, decide_true, Bool.true_and]
          by_cases h2 : p < w.bits
          · simp only [h2, ↓reduceIte] at h
            rw [← ihS _ _ _ h hp]
            simp only [h2, decide_true, Bool.true_and]
          · simp only [h2, ↓reduceIte, Option.some.injEq] at h
            subst h
            simp only [h2, decide_false, Bool.false_and, NF.eval_zero]
        case zext w' =>
          simp only [symBit] at h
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
      | _ => simp [symBit] at h
    · cases v with
      | reg _ => simp [vecBit] at h
      | lanes4 a b c d =>
        simp only [vecBit] at h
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
        simp only [vecBit] at h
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
            exact shufNF_ok E (fun q nf hq => ihV _ _ _ hq) (ihV _ _ _ hms) (ihV _ _ _ ha0) (ihV _ _ _ ha1)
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
        simp only [vecBit] at h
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
        simp only [vecBit] at h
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
theorem vecBit_ok (E : Env) {f : Nat} {v : VSym} {p : Nat} {n : NF} (h : vecBit f v p = some n) :
    (v.eval E).getLsbD p = n.eval E := (nf_ok E f).2 v p n h

/-- A value's bit below 64, from its normal form. -/
theorem symBit_ok (E : Env) {f : Nat} {x : Sym} {p : Nat} {n : NF} (h : symBit f x p = some n) (hp : p < 64) :
    (x.eval E).getLsbD p = n.eval E := (nf_ok E f).1 x p n h hp

/-! ## Memory -/

/-- **A region's bit after a walk**, from the normal form of the byte the walk leaves there. -/
theorem region_bit {E : Env} {S : SState} {st : MachineData} (hm : Match E S st) (hwf : E.WF) {r o sz : Nat}
    (hr : S.regions[r]? = some sz) (ho : o < sz) {f t : Nat} {n : NF}
    (h : symBit f (loadSym S.mem r o 1) t = some n) (ht : t < 8) :
    (memByte st.dmem (E.base r + BitVec.ofNat 64 o)).getLsbD t = n.eval E := by
  have hl := hm.read hwf hr (o := o) (n := 1) (by omega) (by decide)
  rw [getLsbD_memByte, ← symBit_ok E h (by omega), ← BitVec.testBit_toNat]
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

/-- A byte the walk moved: the region's byte afterwards is byte `o'` of region `r'` before. -/
theorem region_moved {E : Env} {S : SState} {st : MachineData} (hm : Match E S st) (hwf : E.WF) {r o sz : Nat}
    (hr : S.regions[r]? = some sz) (ho : o < sz) {f r' o' : Nat}
    (h : ∀ t < 8, symBit f (loadSym S.mem r o 1) t = some ⟨false, [.bit r' o' t]⟩) :
    memByte st.dmem (E.base r + BitVec.ofNat 64 o) = memByte E.mem0 (E.base r' + BitVec.ofNat 64 o') := by
  apply BitVec.eq_of_getLsbD_eq
  intro t ht
  rw [region_bit hm hwf hr ho (h t ht) ht]
  simp [NF.eval, xorAll, Atom.eval]

omit [Labels] in
/-- Bytes `memcpy` copied (`Memcpy.Post`'s `bytesOf`). -/
theorem memByte_of_bytesOf {d d' : DataMem} {a a' : BitVec 64} {n : Nat} (h : bytesOf d' a' n = bytesOf d a n)
    {j : Nat} (hj : j < n) : memByte d' (a' + BitVec.ofNat 64 j) = memByte d (a + BitVec.ofNat 64 j) := by
  have := congrArg (fun l => l[j]?) h
  simp only [bytesOf, List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.some.injEq] at this
  unfold memByte
  rw [this]

end

/-! ## XOR cancellation -/

/-- Two bits equal up to cancelling pairs of atoms. -/
def NF.equiv (a b : NF) : Bool :=
  a.c == b.c && (a.atoms ++ b.atoms).all fun x => (a.atoms.count x + b.atoms.count x) % 2 == 0

theorem xorAll_append (E : Env) (l l' : List Atom) : xorAll E (l ++ l') = (xorAll E l ^^ xorAll E l') := by
  induction l with
  | nil => simp [xorAll]
  | cons x xs ih => simp [xorAll, ih]

theorem xorAll_erase (E : Env) {x : Atom} :
    ∀ {l : List Atom}, x ∈ l → xorAll E l = (x.eval E ^^ xorAll E (l.erase x))
  | y :: l, h => by
    by_cases hxy : y = x
    · subst hxy
      simp [xorAll]
    · have hx : x ∈ l := by simpa [Ne.symm hxy] using h
      rw [List.erase_cons_tail (by simpa using hxy), xorAll, xorAll, xorAll_erase E hx]
      cases Atom.eval E x <;> cases Atom.eval E y <;> simp

theorem xorAll_even (E : Env) : ∀ (n : Nat) (l : List Atom), l.length ≤ n → (∀ x ∈ l, l.count x % 2 = 0) →
    xorAll E l = false
  | _, [], _, _ => rfl
  | n + 1, x :: l, hn, h => by
    have hc := h x List.mem_cons_self
    have hx : x ∈ l := by
      rw [List.count_cons_self] at hc
      exact List.count_pos_iff.mp (by omega)
    rw [xorAll, xorAll_erase E hx,
      xorAll_even E n (l.erase x) (by have := List.length_erase_of_mem hx; simp at hn; omega)]
    · simp
    · intro y hy
      by_cases hyx : y = x
      · subst hyx
        rw [List.count_erase_self]
        rw [List.count_cons_self] at hc
        omega
      · have hy' : y ∈ x :: l := List.mem_cons_of_mem _ (List.mem_of_mem_erase hy)
        have := h y hy'
        rw [List.count_erase_of_ne hyx]
        have hne : (x == y) = false := by simp [Ne.symm hyx]
        rw [List.count_cons, hne] at this
        simpa using this

/-- **Equivalent bits are equal.** -/
theorem NF.equiv_ok (E : Env) {a b : NF} (h : a.equiv b = true) : a.eval E = b.eval E := by
  simp only [NF.equiv, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨hc, hall⟩ := h
  have he : xorAll E (a.atoms ++ b.atoms) = false :=
    xorAll_even E _ _ (Nat.le_refl _) fun x hx => by rw [List.count_append]; exact hall x hx
  rw [xorAll_append] at he
  have hx : xorAll E a.atoms = xorAll E b.atoms := by
    revert he
    cases xorAll E a.atoms <;> cases xorAll E b.atoms <;> simp
  simp only [NF.eval, hc, hx]

end

end X86.Pilot.VecBytes
