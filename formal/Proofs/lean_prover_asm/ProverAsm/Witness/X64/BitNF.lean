module

public import Elf.X64.Sym

/-!
# A bit-level normal form of the symbolic executor's 64-bit values

The bit transposes of `keccak_gkr`'s witness (`witness::avx2::transpose64`, inlined into its
`block`s) move bits: shifts and rotations by constants, masks, XORs, byte shuffles, lane
unpacks and permutations. Each output bit is then one input bit. `bitsOf e` gives, for each bit
`i < 64` of a symbolic value `e`, a list of terms `(a, j)` whose XOR is the bit: bit `j` of the
value of the subterm `a`, a value the form does not look into (an atom). XORs cancel equal terms
(`xorL`), an AND or an OR with a constant bit is resolved, and a bit the form cannot resolve is
the term `(e, i)` itself, so the form is total.

- `val env l`: the XOR of the terms' bits in `env`;
- `bitsOf_sound`: bit `i` of `e`'s value is `val env` of `e`'s form at `i`.

A block's output bit is then an input bit when its form is the one term of that bit, a closed
computation.
-/

namespace ProverAsm.Witness.X64

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- A term: bit `j` of the value of `a`. -/
abbrev Term := Sym × Nat

/-- The constant `1` bit: bit `0` of the literal `1`. -/
def one : Term := (.lit 1, 0)

/-- `t` added to an XOR of terms: removed if there, else added. -/
def tog (acc : List Term) (t : Term) : List Term := if t ∈ acc then acc.erase t else t :: acc

/-- The XOR of two XORs of terms. -/
def xorL (a b : List Term) : List Term := b.foldl tog a

/-- The AND of two bits, when one is constant. -/
def andL? (a b : List Term) : Option (List Term) :=
  if a = [] ∨ b = [] then some [] else if a = [one] then some b else if b = [one] then some a
  else none

/-- The OR of two bits, when one is zero or both the constant `1`. -/
def orL? (a b : List Term) : Option (List Term) :=
  if a = [] then some b else if b = [] then some a else if a = [one] ∧ b = [one] then some [one]
  else none

/-- A bit-level form: bit `i` at index `i`. -/
abbrev Bits := List (List Term)

/-- The form of 64 bits by a function. -/
def mk (f : Nat → List Term) : Bits := (List.range 64).map f

/-- Bit `i` of a form. -/
def Bits.at (B : Bits) (i : Nat) : List Term := B.getD i []

/-- The form of a value the form does not look into. -/
def atomBits (e : Sym) : Bits := mk fun i ↦ [(e, i)]

/-- The form of a literal. -/
def litBits (n : Nat) : Bits := mk fun i ↦ if (BitVec.ofNat 64 n).getLsbD i then [one] else []

/-- A shift count's literal value. -/
def litCount (w : Width) (k : Nat) : Nat := shiftCount w (BitVec.ofNat 64 k)

/-- The form of a binary operation `e = op w a b`, from the operands' forms `A`, `B`. -/
def binBits (op : BinOp) (w : Width) (a b : Sym) (A B : Bits) : Bits :=
  let e := Sym.bin op w a b
  match op, b with
  | .xor, _ => mk fun i ↦ if i < w.bits then xorL (A.at i) (B.at i) else []
  | .and, _ => mk fun i ↦ if i < w.bits then ((andL? (A.at i) (B.at i)).getD [(e, i)]) else []
  | .or, _ => mk fun i ↦ if i < w.bits then ((orL? (A.at i) (B.at i)).getD [(e, i)]) else []
  | .shl, .lit k => mk fun i ↦
      if i < w.bits ∧ litCount w k ≤ i then A.at (i - litCount w k) else []
  | .shr, .lit k => mk fun i ↦ if i + litCount w k < w.bits then A.at (i + litCount w k) else []
  | .rol, .lit k =>
    if w = .W64 then mk fun i ↦ A.at ((i + 64 - litCount w k) % 64) else atomBits e
  | .ror, .lit k =>
    if w = .W64 then mk fun i ↦ A.at ((i + litCount w k) % 64) else atomBits e
  | .add, _ =>
    if w = .W64 ∧ a = b then mk fun i ↦ if 1 ≤ i then A.at (i - 1) else [] else atomBits e
  | _, _ => atomBits e

/-- The form of a unary operation `e = op w a`, from the operand's form `A`. -/
def unBits (op : UnOp) (w : Width) (a : Sym) (A : Bits) : Bits :=
  match op with
  | .trunc => mk fun i ↦ if i < w.bits then A.at i else []
  | .not => mk fun i ↦ if i < w.bits then tog (A.at i) one else []
  | .bytes t n => mk fun i ↦ if i < 8 * n ∧ 8 * t + i < 64 then A.at (8 * t + i) else []
  | _ => atomBits (.un op w a)

/-- **The bit-level form of a symbolic value.** -/
def bitsOf : Sym → Bits
  | .lit n => litBits n
  | .bin op w a b => binBits op w a b (bitsOf a) (bitsOf b)
  | .un op w a => unBits op w a (bitsOf a)
  | .reg r => atomBits (.reg r)
  | .var i => atomBits (.var i)
  | .ptr r o => atomBits (.ptr r o)
  | .label l => atomBits (.label l)
  | .load r o n => atomBits (.load r o n)
  | .loadx r o x n => atomBits (.loadx r o x n)
  | .retAddr => atomBits .retAddr
  | .vreg r j => atomBits (.vreg r j)
  | .tern op w a b c => atomBits (.tern op w a b c)
  | .ite c a b => atomBits (.ite c a b)

/-- Whether bit `i` of `e`'s form is the one term `t`. -/
def bitIs (e : Sym) (i : Nat) (t : Term) : Bool := (bitsOf e).at i == [t]

end

/-! ## Soundness -/

section

variable [Kraken.Labels] (env : Env)

/-- The value of an XOR of terms. -/
@[expose] public def val (l : List Term) : Bool :=
  l.foldr (fun t acc ↦ (t.1.eval env).getLsbD t.2 ^^ acc) false

public section

theorem val_nil : val env [] = false := rfl

theorem val_cons (t : Term) (l : List Term) :
    val env (t :: l) = ((t.1.eval env).getLsbD t.2 ^^ val env l) := rfl

theorem val_one : val env [one] = true := by
  simp [val, one, Sym.eval]

theorem val_one' : (one.1.eval env).getLsbD one.2 = true := by
  simp [one, Sym.eval]

theorem val_single (t : Term) : val env [t] = (t.1.eval env).getLsbD t.2 := by
  simp [val]

theorem val_erase {t : Term} : ∀ {l : List Term}, t ∈ l →
    val env l = ((t.1.eval env).getLsbD t.2 ^^ val env (l.erase t))
  | s :: l, h => by
    by_cases hs : s = t
    · subst hs
      simp [List.erase_cons_head, val_cons]
    · have hl : t ∈ l := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm hs
        · exact h
      rw [List.erase_cons_tail (by simpa using hs), val_cons, val_cons, val_erase hl]
      cases (s.1.eval env).getLsbD s.2 <;> cases (t.1.eval env).getLsbD t.2 <;> simp

theorem val_tog (acc : List Term) (t : Term) :
    val env (tog acc t) = (val env acc ^^ (t.1.eval env).getLsbD t.2) := by
  unfold tog
  split
  · rename_i h
    rw [val_erase env h]
    cases (t.1.eval env).getLsbD t.2 <;> simp
  · rw [val_cons, Bool.xor_comm]

theorem val_xorL (a b : List Term) : val env (xorL a b) = (val env a ^^ val env b) := by
  unfold xorL
  induction b generalizing a with
  | nil => simp [val_nil]
  | cons t b ih =>
    rw [List.foldl_cons, ih, val_tog, val_cons, Bool.xor_assoc]

theorem val_andL? {a b r : List Term} (h : andL? a b = some r) :
    val env r = (val env a && val env b) := by
  unfold andL? at h
  split at h
  · rename_i h1
    cases h
    rcases h1 with rfl | rfl <;> simp [val_nil]
  · split at h
    · rename_i _ h2
      cases h; rw [h2, val_one]; simp
    · split at h
      · rename_i _ _ h3
        cases h; rw [h3, val_one]; simp
      · cases h

theorem val_orL? {a b r : List Term} (h : orL? a b = some r) :
    val env r = (val env a || val env b) := by
  unfold orL? at h
  split at h
  · rename_i h1
    cases h; rw [h1, val_nil]; simp
  · split at h
    · rename_i _ h2
      cases h; rw [h2, val_nil]; simp
    · split at h
      · rename_i _ _ h3
        cases h; rw [h3.1, h3.2, val_one]; simp
      · cases h

omit [Kraken.Labels] in
theorem mk_at (f : Nat → List Term) {i : Nat} (hi : i < 64) : (mk f).at i = f i := by
  simp [mk, Bits.at, hi]

/-- A form is sound for `x` at its 64 bits. -/
def Sound (B : Bits) (x : BitVec 64) : Prop := ∀ i < 64, x.getLsbD i = val env (B.at i)

theorem atomBits_sound (e : Sym) : Sound env (atomBits e) (e.eval env) := fun i hi ↦ by
  rw [atomBits, mk_at _ hi, val_single]

theorem litBits_sound (n : Nat) : Sound env (litBits n) (BitVec.ofNat 64 n) := fun i hi ↦ by
  rw [litBits, mk_at _ hi]
  split
  · rename_i h; rw [h, val_one]
  · rename_i h; rw [val_nil]; simpa using h

omit [Kraken.Labels] in
theorem ext_bit_pos {w : Width} (v : BitVec w.bits) {i : Nat} (h : i < w.bits) :
    (ext w v).getLsbD i = v.getLsbD i := by
  rw [ext, BitVec.getLsbD_setWidth, decide_eq_true (Nat.lt_of_lt_of_le h (width_le' w)),
    Bool.true_and]
where width_le' (w : Width) : w.bits ≤ 64 := by cases w <;> decide

omit [Kraken.Labels] in
theorem ext_bit_neg {w : Width} (v : BitVec w.bits) {i : Nat} (h : ¬ i < w.bits) :
    (ext w v).getLsbD i = false := by
  rw [ext, BitVec.getLsbD_setWidth, BitVec.getLsbD_of_ge v i (by omega), Bool.and_false]

omit [Kraken.Labels] in
theorem low_bit (w : Width) (x : BitVec 64) {i : Nat} (h : i < w.bits) :
    (low w x).getLsbD i = x.getLsbD i := by
  rw [low, BitVec.getLsbD_setWidth, decide_eq_true h, Bool.true_and]

omit [Kraken.Labels] in
theorem width_le (w : Width) : w.bits ≤ 64 := by cases w <;> decide

omit [Kraken.Labels] in
theorem shiftCount_lt (y : BitVec 64) : shiftCount .W64 y < 64 := by
  unfold shiftCount
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

omit [Kraken.Labels] in
theorem rotl_bit (x : BitVec 64) {s i : Nat} (hs : s < 64) (hi : i < 64) :
    (x.rotateLeft s).getLsbD i = x.getLsbD ((i + 64 - s) % 64) := by
  rw [BitVec.getLsbD_rotateLeft, Nat.mod_eq_of_lt hs]
  by_cases h : i < s
  · rw [ite_eq_left h, show (i + 64 - s) % 64 = 64 - s + i by omega]
  · rw [ite_eq_right h, show (i + 64 - s) % 64 = i - s by omega, decide_eq_true hi, Bool.true_and]

omit [Kraken.Labels] in
theorem rotr_bit (x : BitVec 64) {s i : Nat} (hs : s < 64) (hi : i < 64) :
    (x.rotateRight s).getLsbD i = x.getLsbD ((i + s) % 64) := by
  rw [BitVec.getLsbD_rotateRight, Nat.mod_eq_of_lt hs]
  by_cases h : i < 64 - s
  · rw [ite_eq_left h, show (i + s) % 64 = s + i by omega]
  · rw [ite_eq_right h, show (i + s) % 64 = i - (64 - s) by omega, decide_eq_true hi, Bool.true_and]

omit [Kraken.Labels] in
theorem low64 (x : BitVec 64) : low .W64 x = x := BitVec.setWidth_eq x

omit [Kraken.Labels] in
theorem ext64 (x : BitVec 64) : ext .W64 x = x := BitVec.setWidth_eq x

theorem eval_bin (op : BinOp) (w : Width) (a b : Sym) :
    (Sym.bin op w a b).eval env = op.apply w (a.eval env) (b.eval env) := by
  simp only [Sym.eval]

theorem eval_un (op : UnOp) (w : Width) (a : Sym) :
    (Sym.un op w a).eval env = op.apply w (a.eval env) := by
  simp only [Sym.eval]

theorem binBits_sound (op : BinOp) (w : Width) (a b : Sym) {A B : Bits}
    (hA : Sound env A (a.eval env)) (hB : Sound env B (b.eval env)) :
    Sound env (binBits op w a b A B) ((Sym.bin op w a b).eval env) := by
  have hat := atomBits_sound env (.bin op w a b)
  intro i hi
  have hw64 := width_le w
  unfold binBits
  split
  · rw [mk_at _ hi, eval_bin]
    by_cases h : i < w.bits
    · rw [ite_eq_left h, val_xorL, ← hA i hi, ← hB i hi, BinOp.apply, ext_bit_pos _ h,
        BitVec.getLsbD_xor, low_bit _ _ h, low_bit _ _ h]
    · rw [ite_eq_right h, val_nil, BinOp.apply, ext_bit_neg _ h]
  · rw [mk_at _ hi]
    by_cases h : i < w.bits
    · rw [ite_eq_left h]
      cases hr : andL? (A.at i) (B.at i) with
      | none => rw [Option.getD_none, val_single]
      | some r =>
        rw [Option.getD_some, val_andL? env hr, ← hA i hi, ← hB i hi, eval_bin, BinOp.apply,
          ext_bit_pos _ h, BitVec.getLsbD_and, low_bit _ _ h, low_bit _ _ h]
    · rw [ite_eq_right h, val_nil, eval_bin, BinOp.apply, ext_bit_neg _ h]
  · rw [mk_at _ hi]
    by_cases h : i < w.bits
    · rw [ite_eq_left h]
      cases hr : orL? (A.at i) (B.at i) with
      | none => rw [Option.getD_none, val_single]
      | some r =>
        rw [Option.getD_some, val_orL? env hr, ← hA i hi, ← hB i hi, eval_bin, BinOp.apply,
          ext_bit_pos _ h, BitVec.getLsbD_or, low_bit _ _ h, low_bit _ _ h]
    · rw [ite_eq_right h, val_nil, eval_bin, BinOp.apply, ext_bit_neg _ h]
  · rename_i k
    rw [mk_at _ hi]
    have hk : (Sym.lit k).eval env = BitVec.ofNat 64 k := by simp only [Sym.eval]
    by_cases h : i < w.bits ∧ litCount w k ≤ i
    · rw [ite_eq_left h, eval_bin, BinOp.apply, hk]
      simp only [litCount] at h ⊢
      rw [← hA _ (by omega), ext_bit_pos _ h.1, BitVec.getLsbD_shiftLeft,
        decide_eq_true h.1, decide_eq_false (show ¬ i < shiftCount w (BitVec.ofNat 64 k) by omega),
        low_bit _ _ (show i - shiftCount w (BitVec.ofNat 64 k) < w.bits by omega)]
      rfl
    · rw [ite_eq_right h, val_nil, eval_bin, BinOp.apply, hk]
      simp only [litCount] at h
      by_cases hw : i < w.bits
      · rw [ext_bit_pos _ hw, BitVec.getLsbD_shiftLeft,
          decide_eq_true (show i < shiftCount w (BitVec.ofNat 64 k) by omega)]
        simp only [Bool.not_true, Bool.and_false, Bool.false_and]
      · rw [ext_bit_neg _ hw]
  · rename_i k
    rw [mk_at _ hi]
    have hk : (Sym.lit k).eval env = BitVec.ofNat 64 k := by simp only [Sym.eval]
    by_cases h : i + litCount w k < w.bits
    · rw [ite_eq_left h, eval_bin, BinOp.apply, hk]
      simp only [litCount] at h ⊢
      rw [← hA _ (by omega), ext_bit_pos _ (show i < w.bits by omega),
        BitVec.ushiftRight_eq, BitVec.getLsbD_ushiftRight, low_bit _ _ (by omega), Nat.add_comm]
    · rw [ite_eq_right h, val_nil, eval_bin, BinOp.apply, hk]
      simp only [litCount] at h
      by_cases hw : i < w.bits
      · rw [ext_bit_pos _ hw, BitVec.ushiftRight_eq, BitVec.getLsbD_ushiftRight,
          BitVec.getLsbD_of_ge _ _ (by omega)]
      · rw [ext_bit_neg _ hw]
  · rename_i k
    split
    · rename_i hw
      subst hw
      have hs := shiftCount_lt (BitVec.ofNat 64 k)
      rw [mk_at _ hi, eval_bin, BinOp.apply, ext64, low64]
      simp only [litCount, Sym.eval]
      rw [← hA _ (Nat.mod_lt _ (by decide)), rotl_bit _ hs hi]
    · exact hat i hi
  · rename_i k
    split
    · rename_i hw
      subst hw
      have hs := shiftCount_lt (BitVec.ofNat 64 k)
      rw [mk_at _ hi, eval_bin, BinOp.apply, ext64, low64]
      simp only [litCount, Sym.eval]
      rw [← hA _ (Nat.mod_lt _ (by decide)), rotr_bit _ hs hi]
    · exact hat i hi
  · split
    · rename_i h
      obtain ⟨rfl, rfl⟩ := h
      have hx : ∀ x : BitVec 64, x + x = x <<< 1 := fun x ↦ by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft]
        rw [Nat.shiftLeft_eq]; omega
      rw [mk_at _ hi, eval_bin, BinOp.apply, ext64, low64, hx, BitVec.getLsbD_shiftLeft]
      by_cases h : 1 ≤ i
      · rw [ite_eq_left h, ← hA _ (by omega), decide_eq_true hi,
          decide_eq_false (show ¬ i < 1 by omega)]
        rfl
      · rw [ite_eq_right h, val_nil, decide_eq_true (show i < 1 by omega)]
        simp only [Bool.not_true, Bool.and_false, Bool.false_and]
    · exact hat i hi
  · exact hat i hi

theorem unBits_sound (op : UnOp) (w : Width) (a : Sym) {A : Bits} (hA : Sound env A (a.eval env)) :
    Sound env (unBits op w a A) ((Sym.un op w a).eval env) := by
  have hat := atomBits_sound env (.un op w a)
  intro i hi
  unfold unBits
  split
  · rw [mk_at _ hi, eval_un, UnOp.apply]
    by_cases h : i < w.bits
    · rw [ite_eq_left h, ← hA i hi, ext_bit_pos _ h, low_bit _ _ h]
    · rw [ite_eq_right h, val_nil, ext_bit_neg _ h]
  · rw [mk_at _ hi, eval_un, UnOp.apply]
    by_cases h : i < w.bits
    · rw [ite_eq_left h, val_tog, val_one', ← hA i hi, ext_bit_pos _ h, BitVec.getLsbD_not,
        low_bit _ _ h, decide_eq_true h, Bool.true_and, Bool.xor_true]
    · rw [ite_eq_right h, val_nil, ext_bit_neg _ h]
  · rename_i t n
    rw [mk_at _ hi, eval_un, UnOp.apply, Sym.bytesOf, BitVec.getLsbD_ofNat, Nat.testBit_mod_two_pow,
      Nat.testBit_div_two_pow, decide_eq_true hi, Bool.true_and]
    by_cases h : i < 8 * n ∧ 8 * t + i < 64
    · rw [ite_eq_left h, ← hA _ h.2, BitVec.getLsbD, decide_eq_true h.1, Bool.true_and,
        Nat.add_comm i]
    · rw [ite_eq_right h, val_nil]
      by_cases h1 : i < 8 * n
      · rw [decide_eq_true h1, Bool.true_and, Nat.add_comm i]
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (a.eval env).isLt
          (Nat.pow_le_pow_right (by decide) (by omega)))
      · rw [decide_eq_false h1, Bool.false_and]
  · exact hat i hi

/-- **The bit-level form is sound**: bit `i < 64` of `e`'s value is the XOR of its form's terms
at `i`. -/
theorem bitsOf_sound : ∀ e : Sym, Sound env (bitsOf e) (e.eval env)
  | .lit n => litBits_sound env n
  | .bin op w a b => binBits_sound env op w a b (bitsOf_sound a) (bitsOf_sound b)
  | .un op w a => unBits_sound env op w a (bitsOf_sound a)
  | .reg r => atomBits_sound env (.reg r)
  | .var i => atomBits_sound env (.var i)
  | .ptr r o => atomBits_sound env (.ptr r o)
  | .label l => atomBits_sound env (.label l)
  | .load r o n => atomBits_sound env (.load r o n)
  | .loadx r o x n => atomBits_sound env (.loadx r o x n)
  | .retAddr => atomBits_sound env .retAddr
  | .vreg r j => atomBits_sound env (.vreg r j)
  | .tern op w a b c => atomBits_sound env (.tern op w a b c)
  | .ite c a b => atomBits_sound env (.ite c a b)

/-- **A bit that is one term**: when `bitIs e i t`, bit `i` of `e`'s value is `t`'s bit. -/
theorem getLsbD_of_bitIs {e : Sym} {i : Nat} {t : Term} (hi : i < 64) (h : bitIs e i t = true) :
    (e.eval env).getLsbD i = (t.1.eval env).getLsbD t.2 := by
  rw [bitsOf_sound env e i hi, eq_of_beq h, val_single]

end

end

end ProverAsm.Witness.X64
