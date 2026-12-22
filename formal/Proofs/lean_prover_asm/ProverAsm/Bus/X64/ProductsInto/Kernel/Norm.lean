module

public import ProverAsm.Bus.X64.ProductsInto.Kernel.Reduce

/-!
# XOR networks of carry-less products, by their terms

A product's coefficient as the closure computes it is an XOR of carry-less products (`clmul` for
the low word, `clmulhi` for the high word) whose operands are XORs of limbs. Expanded over XOR
(`pl`, `ph` are bilinear) it is an XOR of products of two limbs (`terms`); two such networks are
equal when the terms of both cancel in pairs, a product equal to its operands swapped (`isZero`,
`isZero_eval`). The closure's networks differ from `mul_c0`'s in the order of their XORs and of
their products' operands, which this check does not see.
-/

namespace ProverAsm.Bus.X64.ProductsInto.Kernel

open ProverAsm.Field.Lanes

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- An operand's XOR leaves. -/
def ops : Sym → List Sym
  | .bin op w a b => if op = .xor ∧ w = .W64 then ops a ++ ops b else [.bin op w a b]
  | s => [s]

/-- A product of two limbs: high word or low, the two limbs. -/
abbrev Term := Bool × Sym × Sym

/-- The products of two operands' leaves. -/
def prods (hi : Bool) (a b : Sym) : List Term :=
  (ops a).flatMap fun x => (ops b).map fun y => (hi, x, y)

/-- A network's terms, its products expanded over its operands' leaves. -/
def terms : Sym → Option (List Term)
  | .bin op w a b =>
    if w = .W64 then
      if op = .xor then (match terms a, terms b with
        | some l, some l' => some (l ++ l')
        | _, _ => none)
      else if op = .clmul then some (prods false a b)
      else if op = .clmulhi then some (prods true a b)
      else none
    else none
  | _ => none

/-- Two terms are the same product. -/
def Term.same (t u : Term) : Bool :=
  t.1 == u.1 && ((t.2.1 == u.2.1 && t.2.2 == u.2.2) || (t.2.1 == u.2.2 && t.2.2 == u.2.1))

/-- The list without one term the same product as `t`. -/
def remove1 (t : Term) : List Term → Option (List Term)
  | [] => none
  | u :: l => if t.same u then some l else (remove1 t l).map (u :: ·)

/-- The terms cancel in pairs, in at most `n` steps. -/
def isZeroF : Nat → List Term → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | n + 1, t :: l => match remove1 t l with
    | some l' => isZeroF n l'
    | none => false

/-- The terms cancel in pairs. -/
def isZero (l : List Term) : Bool := isZeroF l.length l

/-- Two networks are equal by their terms. -/
def sameNet (a b : Sym) : Bool :=
  match terms a, terms b with
  | some l, some l' => isZero (l ++ l')
  | _, _ => false

def cl (a b : Sym) : Sym := .bin .clmul .W64 a b
def ch (a b : Sym) : Sym := .bin .clmulhi .W64 a b

/-- Coefficient `k` of the product of limbs `x` and `y` (`mul_c0`, `mul_c1`, `mul_c2`'s networks),
of the low words (`f = cl`) or the high (`f = ch`). -/
def net (k : Nat) (f : Sym → Sym → Sym) (x y : Nat → Sym) : Sym :=
  match k with
  | 0 => xo (xo (xo (f (x 0) (y 0)) (f (x 1) (y 1))) (f (x 2) (y 2))) (f (xo (x 1) (x 2)) (xo (y 1) (y 2)))
  | 1 => xo (xo (f (x 0) (y 0)) (f (xo (x 0) (x 1)) (xo (y 0) (y 1)))) (f (xo (x 1) (x 2)) (xo (y 1) (y 2)))
  | _ => xo (xo (f (x 0) (y 0)) (f (x 1) (y 1))) (f (xo (x 0) (x 2)) (xo (y 0) (y 2)))

/-- Lane `j` of an unreduced vector, of coefficient `k` of half `h`: the products of lanes `0, 2`
(`X`, `vpclmulqdq $0`) or `1, 3` (`Y`, `$17`), low word then high. -/
def prodLane (k h : Nat) (isY : Bool) (j : Nat) (xa ya : Nat → Nat → Nat → Sym) : Sym :=
  let i := (if isY then 1 else 0) + 2 * (j / 2)
  net k (if j % 2 = 0 then cl else ch) (xa h i) (ya h i)

/-- The product walk's check: each unreduced lane's term is its network's. -/
def prodOk (t : Nat → Option Sym) (vs : List (Nat × Nat × Nat × Bool)) (xa ya : Nat → Nat → Nat → Sym) :
    Bool :=
  vs.all fun v => (List.range 4).all fun j => match t (v.1 + j) with
    | some T => sameNet T (prodLane v.2.1 v.2.2.1 v.2.2.2 j xa ya)
    | none => false

/-- A term's value. -/
def Term.val [Kraken.Labels] (env : Env) (t : Term) : BitVec 64 :=
  if t.1 then ph (t.2.1.eval env) (t.2.2.eval env) else pl (t.2.1.eval env) (t.2.2.eval env)

/-- The terms' XOR. -/
def den [Kraken.Labels] (env : Env) (l : List Term) : BitVec 64 :=
  l.foldr (fun t acc => t.val env ^^^ acc) 0#64

end

public section

section
variable [Kraken.Labels] {env : Env}

theorem den_append (l l' : List Term) : den env (l ++ l') = den env l ^^^ den env l' := by
  induction l with
  | nil => simp [den]
  | cons t l ih =>
    simp only [List.cons_append, den, List.foldr_cons] at ih ⊢
    rw [ih, BitVec.xor_assoc]

/-- An operand's value: its leaves' XOR. -/
def xs (env : Env) (l : List Sym) : BitVec 64 := l.foldr (fun s acc => s.eval env ^^^ acc) 0#64

theorem xs_append (l l' : List Sym) : xs env (l ++ l') = xs env l ^^^ xs env l' := by
  induction l with
  | nil => simp [xs]
  | cons t l ih =>
    simp only [List.cons_append, xs, List.foldr_cons] at ih ⊢
    rw [ih, BitVec.xor_assoc]

theorem ops_eval : (s : Sym) → s.eval env = xs env (ops s)
  | .bin op w a b => by
    by_cases h : op = .xor ∧ w = .W64
    · obtain ⟨rfl, rfl⟩ := h
      simp only [ops, and_self, ite_true, xs_append, ← ops_eval a, ← ops_eval b, Sym.eval, xor64]
    · simp only [ops, h, ite_false]; simp [xs]
  | .lit _ | .reg _ | .var _ | .ptr _ _ | .label _ | .load _ _ _ | .loadx _ _ _ _ | .retAddr
  | .vreg _ _ | .un _ _ _ | .tern _ _ _ _ _ | .ite _ _ _ => by simp [ops, xs]

omit [Kraken.Labels] in
theorem pl_zero_left (b : BitVec 64) : pl 0#64 b = 0#64 := by
  have h : pl 0#64 b ^^^ pl 0#64 b = pl 0#64 b := by rw [← pl_xor_left, BitVec.xor_self]
  rw [BitVec.xor_self] at h
  exact h.symm

omit [Kraken.Labels] in
theorem pl_zero_right (a : BitVec 64) : pl a 0#64 = 0#64 := by
  have h : pl a 0#64 ^^^ pl a 0#64 = pl a 0#64 := by rw [← pl_xor_right, BitVec.xor_self]
  rw [BitVec.xor_self] at h
  exact h.symm

omit [Kraken.Labels] in
theorem ph_zero_left (b : BitVec 64) : ph 0#64 b = 0#64 := by
  have h : ph 0#64 b ^^^ ph 0#64 b = ph 0#64 b := by rw [← ph_xor_left, BitVec.xor_self]
  rw [BitVec.xor_self] at h
  exact h.symm

omit [Kraken.Labels] in
theorem ph_zero_right (a : BitVec 64) : ph a 0#64 = 0#64 := by
  have h : ph a 0#64 ^^^ ph a 0#64 = ph a 0#64 := by rw [← ph_xor_right, BitVec.xor_self]
  rw [BitVec.xor_self] at h
  exact h.symm

theorem den_row (hi : Bool) (x : Sym) : ∀ lb : List Sym,
    den env (lb.map fun y => (hi, x, y)) =
      if hi then ph (x.eval env) (xs env lb) else pl (x.eval env) (xs env lb)
  | [] => by cases hi <;> simp [den, xs, pl_zero_right, ph_zero_right]
  | y :: lb => by
    have ih := den_row hi x lb
    simp only [List.map_cons, den, List.foldr_cons, xs] at ih ⊢
    rw [ih]
    cases hi <;> simp [Term.val, pl_xor_right, ph_xor_right]

/-- A product of two operands: the XOR of its leaves' products. -/
theorem den_prod (hi : Bool) (lb : List Sym) : ∀ la : List Sym,
    den env (la.flatMap fun x => lb.map fun y => (hi, x, y)) =
      if hi then ph (xs env la) (xs env lb) else pl (xs env la) (xs env lb)
  | [] => by cases hi <;> simp [den, xs, pl_zero_left, ph_zero_left]
  | x :: la => by
    rw [List.flatMap_cons, den_append, den_prod hi lb la, den_row hi x lb]
    cases hi <;> simp [xs, pl_xor_left, ph_xor_left]

theorem prods_eval (hi : Bool) (a b : Sym) :
    den env (prods hi a b) = if hi then ph (a.eval env) (b.eval env) else pl (a.eval env) (b.eval env) := by
  rw [prods, den_prod, ops_eval a, ops_eval b]

/-- **A network's value is its terms'.** -/
theorem terms_eval : (s : Sym) → ∀ {l : List Term}, terms s = some l → s.eval env = den env l
  | .bin op w a b, l, h => by
    simp only [terms] at h
    by_cases hw : w = .W64
    · subst hw
      simp only [ite_true] at h
      by_cases hx : op = .xor
      · subst hx
        simp only [ite_true] at h
        split at h
        · rename_i la lb ha hb
          cases h
          simp only [Sym.eval, xor64, den_append, terms_eval a ha, terms_eval b hb]
        · cases h
      · by_cases hc : op = .clmul
        · subst hc
          simp only [reduceCtorEq, ite_false, ite_true, Option.some.injEq] at h
          subst h
          rw [prods_eval]
          simp [Sym.eval, BinOp.apply, ext, pl]
        · by_cases hh : op = .clmulhi
          · subst hh
            simp only [reduceCtorEq, ite_false, ite_true, Option.some.injEq] at h
            subst h
            rw [prods_eval]
            simp [Sym.eval, BinOp.apply, ext, ph]
          · simp [hx, hc, hh] at h
    · simp [hw] at h
  | .lit _, _, h | .reg _, _, h | .var _, _, h | .ptr _ _, _, h | .label _, _, h => by simp [terms] at h
  | .load _ _ _, _, h | .loadx _ _ _ _, _, h | .retAddr, _, h | .vreg _ _, _, h => by simp [terms] at h
  | .un _ _ _, _, h | .tern _ _ _ _ _, _, h | .ite _ _ _, _, h => by simp [terms] at h

omit [Kraken.Labels] in
/-- The carry-less product commutes. -/
theorem clmul_comm (x y : BitVec 64) : BitVec.clmul x y = BitVec.clmul y x := by
  have e : ∀ v : BitVec 64, v.setWidth 128 = LeanVM.Fast.Field.wide 0 (UInt64.ofBitVec v) := fun v => by
    rw [wide_zero_left, UInt64.toBitVec_ofBitVec]
  rw [clmul_eq, clmul_eq, e x, e y]
  have := LeanVM.Fast.Field.clmulWide_comm (UInt64.ofBitVec y) (UInt64.ofBitVec x) 64
    (BitVec.ushiftRight_eq_zero (by simp))
  simpa only [UInt64.toBitVec_ofBitVec] using this

omit [Kraken.Labels] in
theorem pl_comm (a b : BitVec 64) : pl a b = pl b a := by
  unfold pl; rw [clmul_comm]

omit [Kraken.Labels] in
theorem ph_comm (a b : BitVec 64) : ph a b = ph b a := by
  unfold ph; rw [clmul_comm]

theorem Term.same_val {t u : Term} (h : t.same u = true) : t.val env = u.val env := by
  obtain ⟨h1, x, y⟩ := t
  obtain ⟨h2, x', y'⟩ := u
  simp only [Term.same, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · rfl
  · cases h1 <;> simp [Term.val, pl_comm, ph_comm]

theorem remove1_den {t : Term} : ∀ {l l' : List Term}, remove1 t l = some l' →
    den env l = t.val env ^^^ den env l' := by
  intro l
  induction l with
  | nil => intro l' h; cases h
  | cons u l ih =>
    intro l' h
    simp only [remove1] at h
    split at h
    · cases h
      rename_i hs
      simp only [den, List.foldr_cons]
      rw [Term.same_val hs]
    · obtain ⟨l'', h1, rfl⟩ := Option.map_eq_some_iff.mp h
      have := ih h1
      simp only [den, List.foldr_cons] at this ⊢
      rw [this, ← BitVec.xor_assoc, BitVec.xor_comm (u.val env), BitVec.xor_assoc]

theorem isZeroF_den : ∀ (n : Nat) {l : List Term}, isZeroF n l = true → den env l = 0#64
  | _, [], _ => rfl
  | 0, _ :: _, h => by simp [isZeroF] at h
  | n + 1, t :: l, h => by
    simp only [isZeroF] at h
    split at h
    · rename_i l' hr
      show t.val env ^^^ den env l = 0#64
      rw [remove1_den hr, isZeroF_den n h, BitVec.xor_zero, BitVec.xor_self]
    · cases h

theorem isZero_den {l : List Term} (h : isZero l = true) : den env l = 0#64 := isZeroF_den _ h

/-- **Two networks equal by their terms** have the same value. -/
theorem sameNet_eval {a b : Sym} (h : sameNet a b = true) : a.eval env = b.eval env := by
  unfold sameNet at h
  split at h
  · rename_i l l' ha hb
    have := isZero_den (env := env) h
    rw [den_append] at this
    rw [terms_eval a ha, terms_eval b hb]
    have h2 := congrArg (· ^^^ den env l') this
    simp only [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, BitVec.zero_xor] at h2
    exact h2
  · cases h


omit [Kraken.Labels] in
theorem clmul64 (x y : BitVec 64) : BinOp.apply .clmul .W64 x y = pl x y := by
  simp [BinOp.apply, ext, pl]

omit [Kraken.Labels] in
theorem clmulhi64 (x y : BitVec 64) : BinOp.apply .clmulhi .W64 x y = ph x y := by
  simp [BinOp.apply, ext, ph]

/-- A limb of an `E` element. -/
@[expose] def lwk (k : Nat) (e : LeanVM.Parameters.E) : BitVec 64 :=
  match k with
  | 0 => lw0 e
  | 1 => lw1 e
  | _ => lw2 e

/-- **A coefficient's network reduced** is the limb of the product. -/
theorem net_red {k : Nat} (hk : k < 3) {x y : Nat → Sym} {X Y : LeanVM.Parameters.E}
    (hx : ∀ m < 3, (x m).eval env = lwk m X) (hy : ∀ m < 3, (y m).eval env = lwk m Y) :
    red ((net k cl x y).eval env) ((net k ch x y).eval env) = lwk k (X * Y) := by
  have x0 := hx 0 (by decide); have x1 := hx 1 (by decide); have x2 := hx 2 (by decide)
  have y0 := hy 0 (by decide); have y1 := hy 1 (by decide); have y2 := hy 2 (by decide)
  simp only [lwk] at x0 x1 x2 y0 y1 y2
  match k, hk with
  | 0, _ =>
    simp only [net, cl, ch, xo, Sym.eval, xor64, clmul64, clmulhi64, x0, x1, x2, y0, y1, y2, lwk]
    rw [mul_c0]
  | 1, _ =>
    simp only [net, cl, ch, xo, Sym.eval, xor64, clmul64, clmulhi64, x0, x1, x2, y0, y1, y2, lwk]
    rw [mul_c1]
  | 2, _ =>
    simp only [net, cl, ch, xo, Sym.eval, xor64, clmul64, clmulhi64, x0, x1, x2, y0, y1, y2, lwk]
    rw [mul_c2]

end

end

end ProverAsm.Bus.X64.ProductsInto.Kernel
