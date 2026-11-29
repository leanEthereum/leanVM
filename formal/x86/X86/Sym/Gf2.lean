module

public import X86.Sym.Lemmas

/-!
# XOR, rotations and AND of 64-bit words, in normal form, by reflection

`norm s`: a symbolic 64-bit value as the XOR of a constant and of atoms rotated left (`NF`), the atoms in the order
of `key`: XORs flattened and cancelled, rotations by constants pushed onto the atoms and composed, NOT an XOR with
all ones, an AND an atom over its operands' normal forms, in order. `norm_eval`: the normal form has the value's
value. Two values with equal normal forms are equal (`eval_eq_of_norm`), which the kernel decides on the literal
terms. Keccak's rounds are such values: θ and ρ are XORs and rotations, χ an AND with a NOT, ι an XOR.

Only soundness depends on the definitions: `key` orders atoms and any function would do, a coarser one deciding
fewer equalities.
-/

namespace X86.Sym.Gf2

open X86.Sym

@[expose] public section

/-- A key ordering atoms, from their structure. -/
def key : Sym → Nat
  | .lit n => 7 * n + 1
  | .reg r => 7 * r.idx + 2
  | .var i => 7 * i + 3
  | .load r off n => 7 * (r + 1000 * off + 1000000 * n) + 4
  | .loadx r off x n => 7 * (r + 1000 * off + 1000000 * n + 1000000000 * key x) + 5
  | .bin _ _ a b => 7 * (key a + 1000003 * key b) + 6
  | .un _ _ a => 7 * key a
  | _ => 0

/-- A normal form: the XOR of the constant `c` and of the atoms `s` rotated left by `k` for each `(s, k)` of
`ms`. -/
structure NF where
  c : Nat
  ms : List (Sym × Nat)
  deriving DecidableEq

/-- Whether `m` comes before `h`. -/
def monoLt (m h : Sym × Nat) : Bool := key m.1 < key h.1 || (key m.1 == key h.1 && m.2 < h.2)

/-- `m` XORed into the sorted list `l`: removed if there, else inserted in place. -/
def ins (m : Sym × Nat) : List (Sym × Nat) → List (Sym × Nat)
  | [] => [m]
  | h :: t => if m = h then t else if monoLt m h then m :: h :: t else h :: ins m t

/-- Each of `l` XORed into `acc`. -/
def insAll (l acc : List (Sym × Nat)) : List (Sym × Nat) := l.foldl (fun acc m => ins m acc) acc

/-- A 64-bit constant rotated left. -/
def rotLit (c k : Nat) : Nat := ((BitVec.ofNat 64 c).rotateLeft k).toNat

namespace NF

def xor (a b : NF) : NF := ⟨a.c ^^^ b.c, insAll b.ms a.ms⟩

def rot (a : NF) (k : Nat) : NF := ⟨rotLit a.c k, insAll (a.ms.map fun m => (m.1, (m.2 + k) % 64)) []⟩

def not (a : NF) : NF := ⟨a.c ^^^ (2 ^ 64 - 1), a.ms⟩

/-- An atom rotated, as a symbolic value. -/
def monoSym (m : Sym × Nat) : Sym := if m.2 = 0 then m.1 else .bin .rol .W64 m.1 (.lit m.2)

/-- The normal form as a symbolic value: a chain of XORs ending in the constant. -/
def toSym (a : NF) : Sym := a.ms.foldr (fun m acc => .bin .xor .W64 (monoSym m) acc) (.lit a.c)

end NF

/-- A rotation count whose low byte is a constant. -/
def countOf : Sym → Option Nat
  | .lit k => some k
  | .bin .merge .W8 _ (.lit k) => some k
  | _ => none

/-- An atom alone. -/
def NF.atom (s : Sym) : NF := ⟨0, [(s, 0)]⟩

/-- An AND, its operands' normal forms in `key` order. -/
def andAtom (x y : Sym) : Sym := if key x ≤ key y then .bin .and .W64 x y else .bin .and .W64 y x

/-- **The normal form of a 64-bit value.** -/
def norm : Sym → NF
  | .lit k => ⟨k % 2 ^ 64, []⟩
  | .bin .xor .W64 a b => (norm a).xor (norm b)
  | .bin .rol .W64 a c => match countOf c with
    | some k => (norm a).rot (k % 64)
    | none => .atom (.bin .rol .W64 a c)
  | .bin .ror .W64 a c => match countOf c with
    | some k => (norm a).rot ((64 - k % 64) % 64)
    | none => .atom (.bin .ror .W64 a c)
  | .un .not .W64 a => (norm a).not
  | .bin .and .W64 a b => .atom (andAtom (norm a).toSym (norm b).toSym)
  | s => .atom s

section
variable [Labels] (env : Env)

/-- An atom rotated, its value. -/
def monoEval (m : Sym × Nat) : BitVec 64 := (m.1.eval env).rotateLeft m.2

/-- The XOR of the atoms rotated. -/
def msEval : List (Sym × Nat) → BitVec 64
  | [] => 0
  | m :: ms => monoEval env m ^^^ msEval ms

/-- A normal form's value. -/
def NF.eval (a : NF) : BitVec 64 := BitVec.ofNat 64 a.c ^^^ msEval env a.ms

end

/-! ## Rotations -/

/-- Bit `i` of a rotation, as a bit of the operand. -/
theorem getLsbD_rotl (x : BitVec 64) (r : Nat) {i : Nat} (hi : i < 64) :
    (x.rotateLeft r).getLsbD i = x.getLsbD ((i + 64 - r % 64) % 64) := by
  rw [BitVec.getLsbD_rotateLeft]
  split
  · congr 1; omega
  · simp only [hi, decide_true, Bool.true_and]; congr 1; omega

theorem getLsbD_rotr (x : BitVec 64) (r : Nat) {i : Nat} (hi : i < 64) :
    (x.rotateRight r).getLsbD i = x.getLsbD ((i + r % 64) % 64) := by
  rw [BitVec.getLsbD_rotateRight]
  split
  · congr 1; omega
  · simp only [hi, decide_true, Bool.true_and]; congr 1; omega

theorem rotateLeft_xor (x y : BitVec 64) (k : Nat) : (x ^^^ y).rotateLeft k = x.rotateLeft k ^^^ y.rotateLeft k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [getLsbD_rotl _ _ hi, BitVec.getLsbD_xor]

theorem rotateLeft_rotateLeft (x : BitVec 64) (a b : Nat) :
    (x.rotateLeft a).rotateLeft b = x.rotateLeft ((a + b) % 64) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_rotl _ _ hi, getLsbD_rotl _ _ (Nat.mod_lt _ (by decide)), getLsbD_rotl _ _ hi]
  congr 1
  omega

theorem rotl_zero (x : BitVec 64) : x.rotateLeft 0 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_rotl _ _ hi]
  congr 1
  omega

theorem zero_rotateLeft (k : Nat) : (0#64).rotateLeft k = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [getLsbD_rotl _ _ hi, BitVec.getLsbD_zero]

theorem rotateRight_eq (x : BitVec 64) (k : Nat) : x.rotateRight k = x.rotateLeft ((64 - k % 64) % 64) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_rotr _ _ hi, getLsbD_rotl _ _ hi]
  congr 1
  omega

theorem shiftCount_lit (k : Nat) : shiftCount .W64 (BitVec.ofNat 64 k) = k % 64 := by
  simp only [shiftCount, shiftMask, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [show (0x3f : Nat) = 2 ^ 6 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by decide),
    Nat.mod_mod_of_dvd _ (by decide)]

theorem low8_replaceLow (x : BitVec 64) (y : BitVec 8) : low .W8 (x.replaceLow y) = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Width.bits] at hi
  simp only [low, BitVec.replaceLow, Width.bits]
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, show (x.drop 8).append y = x.drop 8 ++ y from rfl,
    BitVec.getLsbD_append]
  simp [hi, show i < 64 by omega]

theorem shiftCount_merge (x : BitVec 64) (k : Nat) :
    shiftCount .W64 (x.replaceLow (low .W8 (BitVec.ofNat 64 k))) = k % 64 := by
  unfold shiftCount
  rw [low8_replaceLow]
  exact shiftCount_lit k

theorem countOf_eval [Labels] {c : Sym} {k : Nat} (h : countOf c = some k) {env : Env} :
    shiftCount .W64 (c.eval env) = k % 64 := by
  unfold countOf at h
  split at h
  · cases h
    exact shiftCount_lit _
  · cases h
    exact shiftCount_merge _ _
  · cases h

/-! ## Soundness -/

variable [Labels] {env : Env}

theorem msEval_ins (m : Sym × Nat) (l : List (Sym × Nat)) :
    msEval env (ins m l) = monoEval env m ^^^ msEval env l := by
  induction l with
  | nil => simp [ins, msEval]
  | cons h t ih =>
    unfold ins
    split
    · rename_i hmh
      subst hmh
      simp [msEval, ← BitVec.xor_assoc]
    · split
      · rfl
      · simp only [msEval, ih]
        rw [← BitVec.xor_assoc, BitVec.xor_comm (monoEval env h), BitVec.xor_assoc]

theorem msEval_insAll (l acc : List (Sym × Nat)) :
    msEval env (insAll l acc) = msEval env l ^^^ msEval env acc := by
  induction l generalizing acc with
  | nil => simp [insAll, msEval]
  | cons m l ih =>
    simp only [insAll, List.foldl_cons] at ih ⊢
    rw [ih, msEval_ins, msEval]
    ac_rfl

theorem msEval_rot (l : List (Sym × Nat)) (k : Nat) :
    msEval env (l.map fun m => (m.1, (m.2 + k) % 64)) = (msEval env l).rotateLeft k := by
  induction l with
  | nil => simp [msEval, zero_rotateLeft]
  | cons m l ih =>
    simp only [List.map_cons, msEval, ih, monoEval, rotateLeft_xor, rotateLeft_rotateLeft]

theorem NF.eval_xor (a b : NF) : (a.xor b).eval env = a.eval env ^^^ b.eval env := by
  simp only [NF.xor, NF.eval, msEval_insAll, BitVec.ofNat_xor]
  ac_rfl

theorem NF.eval_rot (a : NF) (k : Nat) : (a.rot k).eval env = (a.eval env).rotateLeft k := by
  simp only [NF.rot, NF.eval, msEval_insAll, msEval_rot, msEval, rotateLeft_xor, rotLit, BitVec.ofNat_toNat,
    BitVec.setWidth_eq]
  rw [show (0 : BitVec 64) = 0#64 from rfl, BitVec.xor_zero]

theorem NF.eval_not (a : NF) : a.not.eval env = ~~~a.eval env := by
  simp only [NF.not, NF.eval, BitVec.ofNat_xor, ← BitVec.xor_allOnes]
  rw [show BitVec.ofNat 64 (2 ^ 64 - 1) = BitVec.allOnes 64 by decide]
  ac_rfl

theorem NF.eval_toSym (a : NF) : a.toSym.eval env = a.eval env := by
  obtain ⟨c, ms⟩ := a
  simp only [NF.toSym, NF.eval]
  induction ms with
  | nil => simp [Sym.eval, msEval]
  | cons m ms ih =>
    simp only [List.foldr_cons, Sym.eval, BinOp.apply, low_W64, ext_W64, ih, msEval]
    rw [show (NF.monoSym m).eval env = monoEval env m by
      unfold NF.monoSym monoEval
      split
      · rename_i h; rw [h, rotl_zero]
      · simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, shiftCount_lit, BitVec.rotateLeft_mod_eq_rotateLeft]]
    ac_rfl

theorem NF.eval_atom (s : Sym) : (NF.atom s).eval env = s.eval env := by
  simp [NF.atom, NF.eval, msEval, monoEval, rotl_zero]

theorem eval_andAtom (x y : Sym) : (andAtom x y).eval env = x.eval env &&& y.eval env := by
  unfold andAtom
  split <;> simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
  exact BitVec.and_comm _ _

/-- **The normal form has the value's value.** -/
theorem norm_eval (s : Sym) : (norm s).eval env = s.eval env := by
  induction s using norm.induct with
  | case1 k =>
    simp only [norm, NF.eval, msEval]
    apply BitVec.eq_of_toNat_eq
    simp [Sym.eval]
  | case2 a b iha ihb =>
    simp only [norm, NF.eval_xor, iha, ihb, Sym.eval, BinOp.apply, low_W64, ext_W64]
  | case3 a c k hc iha =>
    simp only [norm, hc, NF.eval_rot, iha, Sym.eval, BinOp.apply, low_W64, ext_W64, countOf_eval hc,
      BitVec.rotateLeft_mod_eq_rotateLeft]
  | case4 a c hc => simp only [norm, hc, NF.eval_atom]
  | case5 a c k hc iha =>
    simp only [norm, hc, NF.eval_rot, iha, Sym.eval, BinOp.apply, low_W64, ext_W64, countOf_eval hc,
      rotateRight_eq, Nat.mod_mod]
  | case6 a c hc => simp only [norm, hc, NF.eval_atom]
  | case7 a iha => simp only [norm, NF.eval_not, iha, Sym.eval, UnOp.apply, low_W64, ext_W64]
  | case8 a b iha ihb =>
    simp only [norm, NF.eval_atom, eval_andAtom, NF.eval_toSym, iha, ihb, Sym.eval, BinOp.apply, low_W64, ext_W64]
  | case9 s _ _ _ _ _ _ => simp only [norm, NF.eval_atom]

/-- **Values with equal normal forms are equal.** -/
theorem eval_eq_of_norm {s t : Sym} (h : norm s = norm t) : s.eval env = t.eval env := by
  rw [← norm_eval s, ← norm_eval t, h]

end

end X86.Sym.Gf2
