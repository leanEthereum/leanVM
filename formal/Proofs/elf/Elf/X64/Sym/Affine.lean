module

public import Elf.X64.Sym.Smart

/-!
# Affine normal forms of symbolic values

`affEq s t`: the symbolic values `s` and `t` have the same affine normal form over `Z / 2 ^ 64`: a
constant and a sum of atoms times coefficients, from `.lit`, `.ptr r o` (the atom `.ptr r 0` and the
constant `o`), `+`, `-` and `*` by a literal at width 64; any other value is an atom. The atoms are
kept in the order of `atomKey` (variables and region pointers by index, the rest as they come),
merged when equal, the coefficients reduced modulo `2 ^ 64` and the zero ones dropped. So
`(ptr 0 200 + v * 24) + 24` and `ptr 0 200 + (v + 1) * 24` have the same form. It is a check:
`affEq_eval` says that values that `affEq` accepts evaluate equal, in every environment; a pair it
does not accept may still be equal.
-/

namespace NativeRustcX64.Sym

set_option linter.unusedSimpArgs false

@[expose] public section

/-- `2 ^ 64`. -/
def M64 : Nat := 2 ^ 64

/-- The order of atoms: variables and region pointers by index, any other atom after, in order. -/
def atomKey : Sym → Nat
  | .var i => 4 * i
  | .ptr r _ => 4 * r + 1
  | _ => 2

/-- A sum of atoms times coefficients. -/
abbrev Terms := List (Sym × Nat)

/-- `c` times `a` added into the terms, merged with an equal atom, else in the order of `atomKey`. -/
def insTerm (a : Sym) (c : Nat) : Terms → Terms
  | [] => [(a, c)]
  | (b, d) :: l =>
    if a = b then (b, d + c) :: l
    else if atomKey a < atomKey b then (a, c) :: (b, d) :: l
    else (b, d) :: insTerm a c l

/-- The sum of two sums of terms. -/
def addTerms (l1 l2 : Terms) : Terms := l1.foldr (fun p acc => insTerm p.1 p.2 acc) l2

/-- The terms times `c`. -/
def scaleTerms (c : Nat) (l : Terms) : Terms := l.map fun p => (p.1, p.2 * c)

/-- The terms with coefficients reduced modulo `2 ^ 64`, the zero ones dropped. -/
def cleanTerms (l : Terms) : Terms :=
  (l.map fun p => (p.1, p.2 % M64)).filter fun p => p.2 != 0

/-- `s`'s constant and terms. -/
def aff : Sym → Nat × Terms
  | .lit n => (n % M64, [])
  | .ptr r o => ((BitVec.ofInt 64 o).toNat, [(.ptr r 0, 1)])
  | .bin .add .W64 a b =>
    ((aff a).1 + (aff b).1) % M64 |> fun k => (k, addTerms (aff a).2 (aff b).2)
  | .bin .sub .W64 a b =>
    ((aff a).1 + (M64 - 1) * (aff b).1) % M64 |> fun k =>
      (k, addTerms (aff a).2 (scaleTerms (M64 - 1) (aff b).2))
  | .bin .mul .W64 a b =>
    if (aff b).2.isEmpty then
      (((aff b).1 * (aff a).1) % M64, scaleTerms (aff b).1 (aff a).2)
    else if (aff a).2.isEmpty then
      (((aff a).1 * (aff b).1) % M64, scaleTerms (aff a).1 (aff b).2)
    else (0, [(.bin .mul .W64 a b, 1)])
  | s => (0, [(s, 1)])

/-- The values `s` and `t` have the same affine normal form. -/
def affEq (s t : Sym) : Bool :=
  (aff s).1 == (aff t).1 && cleanTerms (aff s).2 == cleanTerms (aff t).2

variable [Kraken.Labels] {env : Env}

/-- The value of terms. -/
def evalTerms (env : Env) : Terms → BitVec 64
  | [] => 0
  | (a, c) :: l => BitVec.ofNat 64 c * a.eval env + evalTerms env l

omit [Kraken.Labels] in
theorem ofNat_mod64 (c : Nat) : BitVec.ofNat 64 (c % M64) = BitVec.ofNat 64 c := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, M64, Nat.mod_mod]

theorem evalTerms_ins (a : Sym) (c : Nat) :
    ∀ l, evalTerms env (insTerm a c l) = BitVec.ofNat 64 c * a.eval env + evalTerms env l
  | [] => by simp [insTerm, evalTerms]
  | (b, d) :: l => by
    unfold insTerm
    split
    · rename_i h
      subst h
      simp only [evalTerms, BitVec.ofNat_add, BitVec.add_mul]
      ac_rfl
    · split
      · simp only [evalTerms]
      · simp only [evalTerms, evalTerms_ins a c l]
        ac_rfl

theorem evalTerms_add (l2 : Terms) :
    ∀ l1, evalTerms env (addTerms l1 l2) = evalTerms env l1 + evalTerms env l2
  | [] => by simp [addTerms, evalTerms]
  | p :: l1 => by
    have : addTerms (p :: l1) l2 = insTerm p.1 p.2 (addTerms l1 l2) := rfl
    rw [this, evalTerms_ins, evalTerms_add l2 l1]
    simp only [evalTerms]
    ac_rfl

theorem evalTerms_scale (c : Nat) :
    ∀ l, evalTerms env (scaleTerms c l) = BitVec.ofNat 64 c * evalTerms env l
  | [] => by simp [scaleTerms, evalTerms]
  | p :: l => by
    have : scaleTerms c (p :: l) = (p.1, p.2 * c) :: scaleTerms c l := rfl
    rw [this]
    simp only [evalTerms, evalTerms_scale c l, BitVec.ofNat_mul, BitVec.mul_add]
    rw [BitVec.mul_comm (BitVec.ofNat 64 p.2) (BitVec.ofNat 64 c), BitVec.mul_assoc]

theorem evalTerms_clean : ∀ l, evalTerms env (cleanTerms l) = evalTerms env l
  | [] => by simp [cleanTerms, evalTerms]
  | p :: l => by
    have ih := evalTerms_clean l
    unfold cleanTerms at ih ⊢
    simp only [List.map_cons, List.filter_cons]
    by_cases h : p.2 % M64 = 0
    · simp only [h, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, evalTerms, ih]
      have : BitVec.ofNat 64 p.2 = 0 := by rw [← ofNat_mod64, h]; rfl
      simp [this]
    · have h' : (p.2 % M64 != 0) = true := by simpa using h
      simp only [h', ↓reduceIte, evalTerms, ih, ofNat_mod64]

theorem aff_add (a b : Sym) (ha : BitVec.ofNat 64 (aff a).1 + evalTerms env (aff a).2 = a.eval env)
    (hb : BitVec.ofNat 64 (aff b).1 + evalTerms env (aff b).2 = b.eval env) :
    BitVec.ofNat 64 (aff (Sym.bin .add .W64 a b)).1 + evalTerms env (aff (Sym.bin .add .W64 a b)).2 = (Sym.bin .add .W64 a b).eval env := by
    simp only [aff, evalTerms_add, ofNat_mod64, BitVec.ofNat_add, Sym.eval, BinOp.apply, low_W64,
      ext_W64]
    rw [← ha, ← hb]
    ac_rfl

theorem aff_sub (a b : Sym) (ha : BitVec.ofNat 64 (aff a).1 + evalTerms env (aff a).2 = a.eval env)
    (hb : BitVec.ofNat 64 (aff b).1 + evalTerms env (aff b).2 = b.eval env) :
    BitVec.ofNat 64 (aff (Sym.bin .sub .W64 a b)).1 + evalTerms env (aff (Sym.bin .sub .W64 a b)).2 = (Sym.bin .sub .W64 a b).eval env := by
    have hm : BitVec.ofNat 64 (M64 - 1) = -1 := by decide
    simp only [aff, evalTerms_add, evalTerms_scale, ofNat_mod64, BitVec.ofNat_add, BitVec.ofNat_mul,
      Sym.eval, BinOp.apply, low_W64, ext_W64, hm]
    rw [← ha, ← hb]
    simp only [BitVec.neg_mul, BitVec.one_mul, BitVec.mul_add]
    rw [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.sub_eq_add_neg]
    ac_rfl

theorem aff_mul (a b : Sym) (ha : BitVec.ofNat 64 (aff a).1 + evalTerms env (aff a).2 = a.eval env)
    (hb : BitVec.ofNat 64 (aff b).1 + evalTerms env (aff b).2 = b.eval env) :
    BitVec.ofNat 64 (aff (Sym.bin .mul .W64 a b)).1 + evalTerms env (aff (Sym.bin .mul .W64 a b)).2 = (Sym.bin .mul .W64 a b).eval env := by
    simp only [aff]
    split
    · rename_i hb0
      have hnil : (aff b).2 = [] := List.isEmpty_iff.mp hb0
      rw [hnil] at hb
      simp only [evalTerms, BitVec.add_zero] at hb
      simp only [evalTerms_scale, ofNat_mod64, BitVec.ofNat_mul, Sym.eval, BinOp.apply, low_W64,
        ext_W64, ← hb, ← ha]
      simp [BitVec.mul_add, BitVec.add_mul]
      try ac_rfl
    · split
      · rename_i hb0 ha0
        have hnil : (aff a).2 = [] := List.isEmpty_iff.mp ha0
        rw [hnil] at ha
        simp only [evalTerms, BitVec.add_zero] at ha
        simp only [evalTerms_scale, ofNat_mod64, BitVec.ofNat_mul, Sym.eval, BinOp.apply, low_W64,
          ext_W64, ← hb, ← ha]
        simp [BitVec.mul_add, BitVec.add_mul]
        try ac_rfl
      · simp [evalTerms, Sym.eval]

theorem aff_eval : ∀ s : Sym, BitVec.ofNat 64 (aff s).1 + evalTerms env (aff s).2 = s.eval env
  | .lit n => by simp [aff, evalTerms, Sym.eval, ofNat_mod64]
  | .ptr r o => by
    have h1 : BitVec.ofNat 64 (BitVec.ofInt 64 o).toNat = BitVec.ofInt 64 o := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have h0 : BitVec.ofInt 64 0 = 0 := rfl
    simp only [aff, evalTerms, Sym.eval, h1, h0]
    simp
    ac_rfl
  | .bin op w a b => by
    have ha := aff_eval a
    have hb := aff_eval b
    cases op with
    | add =>
      cases w with
      | W64 => exact aff_add a b ha hb
      | _ => simp [aff, evalTerms]
    | sub =>
      cases w with
      | W64 => exact aff_sub a b ha hb
      | _ => simp [aff, evalTerms]
    | mul =>
      cases w with
      | W64 => exact aff_mul a b ha hb
      | _ => simp [aff, evalTerms]
    | _ => simp [aff, evalTerms]
  | .reg _ | .var _ | .label _ | .load _ _ _ | .loadx _ _ _ _ | .retAddr | .vreg _ _ | .un _ _ _
  | .tern _ _ _ _ _ | .ite _ _ _ => by simp [aff, evalTerms]

/-- **Values with the same affine normal form are equal.** -/
theorem affEq_eval {s t : Sym} (h : affEq s t = true) : s.eval env = t.eval env := by
  unfold affEq at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨h1, h2⟩ := h
  rw [← aff_eval (env := env) s, ← aff_eval (env := env) t, ← evalTerms_clean (env := env) (aff s).2,
    ← evalTerms_clean (env := env) (aff t).2, h1, h2]

end

end NativeRustcX64.Sym
