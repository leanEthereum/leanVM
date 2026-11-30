module

public import X86.Sym

/-!
# Affine normal forms of symbolic values

`lin s`: `s` as `c + Σ kᵢ aᵢ` modulo `2 ^ 64`, the atoms `aᵢ` the subterms that are not 64-bit sums, differences,
products by a constant, left shifts by a constant or negations (`Lin`). Two values with the same form agree in every
environment (`linEq_eval`), so a check that a location holds a value (`i + 1` against `1 + i`, `p + 8 (i + 1)`
against `(p + 8 i) + 8`) does not depend on how the compiler wrote it. Decidable: the kernel runs it.
-/

namespace X86.Auto

open X86.Sym

@[expose] public section

/-- `2 ^ 64`. -/
abbrev M : Nat := 2 ^ 64

/-- An affine form: the constant and the atoms with their coefficients, modulo `2 ^ 64`. -/
structure Lin where
  c : Nat
  ts : List (Sym × Nat)
  deriving DecidableEq, Repr

/-- `k a` added to a list of terms, merged into `a`'s. -/
def addT (a : Sym) (k : Nat) : List (Sym × Nat) → List (Sym × Nat)
  | [] => [(a, k % M)]
  | p :: ts => if p.1 = a then (p.1, (p.2 + k) % M) :: ts else p :: addT a k ts

def Lin.const (n : Nat) : Lin := ⟨n % M, []⟩
def Lin.atom (a : Sym) : Lin := ⟨0, [(a, 1)]⟩
def Lin.add (x y : Lin) : Lin := ⟨(x.c + y.c) % M, y.ts.foldl (fun acc p => addT p.1 p.2 acc) x.ts⟩
def Lin.scale (k : Nat) (x : Lin) : Lin := ⟨(k * x.c) % M, x.ts.map fun p => (p.1, (k * p.2) % M)⟩

/-- Magic-number divisions as compilers emit them: `(mulhi M x) >> s` is `x / d` for `(M, s, d)`. -/
def magic : List (Nat × Nat × Nat) := [(12297829382473034411, 4, 24)]

/-- The divisor of `(mulhi M x) >> s`, if it is a magic-number division. -/
def magicD (M s : Nat) : Option Nat := (magic.find? fun e => e.1 == M && e.2.1 == s % 64).map (·.2.2)

/-- `(mulhi M x) >> s` as the division `x / d` it computes. -/
def divOf (a b : Sym) : Option Sym := match a, b with
  | .bin .mulhi .W64 (.lit M) x, .lit s => (magicD M s).map fun d => .bin .udiv .W64 x (.lit d)
  | _, _ => none

/-- A binary operation's form, from its operands'. -/
def linBin (op : BinOp) (w : Width) (a b : Sym) (la lb : Lin) : Lin :=
  match op, w with
  | .add, .W64 => la.add lb
  | .sub, .W64 => la.add (lb.scale (M - 1))
  | .mul, .W64 => if lb.ts = [] then la.scale lb.c else if la.ts = [] then lb.scale la.c else .atom (.bin op w a b)
  | .shl, .W64 => if lb.ts = [] then la.scale (2 ^ (lb.c % 64)) else .atom (.bin op w a b)
  | .shr, .W64 => .atom ((divOf a b).getD (.bin op w a b))
  | _, _ => .atom (.bin op w a b)

/-- A unary operation's form, from its operand's. -/
def linUn (op : UnOp) (w : Width) (a : Sym) (la : Lin) : Lin :=
  match op, w with
  | .neg, .W64 => la.scale (M - 1)
  | .trunc, .W64 => la
  | _, _ => .atom (.un op w a)

/-- **The affine form of a symbolic value.** -/
def lin : Sym → Lin
  | .lit n => .const n
  | .reg r => .atom (.reg r)
  | .var j => .atom (.var j)
  | .ptr r o => .atom (.ptr r o)
  | .label l => .atom (.label l)
  | .gotSlot l => .atom (.gotSlot l)
  | .load r o n => .atom (.load r o n)
  | .loadx r o i n => .atom (.loadx r o i n)
  | .retAddr => .atom .retAddr
  | .bin op w a b => linBin op w a b (lin a) (lin b)
  | .un op w a => linUn op w a (lin a)
  | .tern op w a b c => .atom (.tern op w a b c)
  | .ite c a b => .atom (.ite c a b)
  | .vlane v k => .atom (.vlane v k)

/-- Every coefficient and the constant zero. -/
def Lin.isZero (x : Lin) : Bool := x.c % M == 0 && x.ts.all fun p => p.2 % M == 0

/-- **Two values with one form.** -/
def linEq (a b : Sym) : Bool := ((lin a).add ((lin b).scale (M - 1))).isZero

/-! ## Soundness -/

theorem ofNat_modM (n : Nat) : BitVec.ofNat 64 (n % M) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, Nat.mod_mod]

theorem shiftCount_lit (c : Nat) : shiftCount .W64 (BitVec.ofNat 64 c) = c % 64 := by
  unfold shiftCount shiftMask low
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, show (0x3f : Nat) = 2 ^ 6 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  simp only [Width.bits]
  omega

/-- `c + Σ k a` as a term, zero coefficients and a zero constant left out. -/
def ofLin (x : Lin) : Sym :=
  let term := fun (p : Sym × Nat) => if p.2 = 1 then p.1 else .bin .mul .W64 p.1 (.lit p.2)
  match x.ts.filter (·.2 % M != 0) with
  | [] => .lit x.c
  | t :: ts =>
    let s := ts.foldl (fun acc p => .bin .add .W64 acc (term p)) (term t)
    if x.c % M = 0 then s else .bin .add .W64 s (.lit x.c)

section
variable [Labels] (env : Env)

/-- The terms' value over a base value. -/
def tsEval (ts : List (Sym × Nat)) (b : BitVec 64) : BitVec 64 :=
  ts.foldr (fun p acc => BitVec.ofNat 64 p.2 * p.1.eval env + acc) b

def Lin.eval (x : Lin) : BitVec 64 := tsEval env x.ts (BitVec.ofNat 64 x.c)

theorem tsEval_base (ts : List (Sym × Nat)) (b : BitVec 64) : tsEval env ts b = tsEval env ts 0 + b := by
  induction ts with
  | nil => exact (BitVec.zero_add b).symm
  | cons p ts ih =>
    show _ + tsEval env ts b = (_ + tsEval env ts 0) + b
    rw [ih, BitVec.add_assoc]

theorem tsEval_addT (a : Sym) (k : Nat) (ts : List (Sym × Nat)) (b : BitVec 64) :
    tsEval env (addT a k ts) b = BitVec.ofNat 64 k * a.eval env + tsEval env ts b := by
  induction ts with
  | nil =>
    show BitVec.ofNat 64 (k % M) * a.eval env + b = _
    rw [ofNat_modM]
    rfl
  | cons p ts ih =>
    unfold addT
    split
    · rename_i h
      show BitVec.ofNat 64 ((p.2 + k) % M) * p.1.eval env + tsEval env ts b =
        BitVec.ofNat 64 k * a.eval env + (BitVec.ofNat 64 p.2 * p.1.eval env + tsEval env ts b)
      rw [ofNat_modM, BitVec.ofNat_add, BitVec.add_mul, h]
      ac_rfl
    · show BitVec.ofNat 64 p.2 * p.1.eval env + tsEval env (addT a k ts) b =
        BitVec.ofNat 64 k * a.eval env + (BitVec.ofNat 64 p.2 * p.1.eval env + tsEval env ts b)
      rw [ih]
      ac_rfl

theorem tsEval_fold (ys acc : List (Sym × Nat)) (b : BitVec 64) :
    tsEval env (ys.foldl (fun acc p => addT p.1 p.2 acc) acc) b = tsEval env ys 0 + tsEval env acc b := by
  induction ys generalizing acc with
  | nil => exact (BitVec.zero_add _).symm
  | cons p ys ih =>
    rw [List.foldl_cons, ih, tsEval_addT]
    show _ = (BitVec.ofNat 64 p.2 * p.1.eval env + tsEval env ys 0) + _
    ac_rfl

theorem eval_const (n : Nat) : (Lin.const n).eval env = BitVec.ofNat 64 n := ofNat_modM n

theorem eval_atom (a : Sym) : (Lin.atom a).eval env = a.eval env := by
  show BitVec.ofNat 64 1 * a.eval env + BitVec.ofNat 64 0 = _
  rw [BitVec.add_zero, show BitVec.ofNat 64 1 = 1#64 from rfl, BitVec.mul_comm, BitVec.mul_one]

theorem eval_add (x y : Lin) : (x.add y).eval env = x.eval env + y.eval env := by
  show tsEval env (y.ts.foldl _ x.ts) (BitVec.ofNat 64 ((x.c + y.c) % M)) =
    tsEval env x.ts (BitVec.ofNat 64 x.c) + tsEval env y.ts (BitVec.ofNat 64 y.c)
  rw [tsEval_fold, ofNat_modM, BitVec.ofNat_add, tsEval_base env x.ts (_ + _),
    tsEval_base env x.ts (BitVec.ofNat 64 x.c), tsEval_base env y.ts (BitVec.ofNat 64 y.c)]
  ac_rfl

theorem tsEval_scale (k : Nat) (ts : List (Sym × Nat)) (b : BitVec 64) :
    tsEval env (ts.map fun p => (p.1, (k * p.2) % M)) (BitVec.ofNat 64 k * b) =
      BitVec.ofNat 64 k * tsEval env ts b := by
  induction ts with
  | nil => rfl
  | cons p ts ih =>
    show BitVec.ofNat 64 ((k * p.2) % M) * p.1.eval env + tsEval env (ts.map _) _ =
      BitVec.ofNat 64 k * (BitVec.ofNat 64 p.2 * p.1.eval env + tsEval env ts b)
    rw [ih, ofNat_modM, BitVec.ofNat_mul, BitVec.mul_add, BitVec.mul_assoc]

theorem eval_scale (k : Nat) (x : Lin) : (x.scale k).eval env = BitVec.ofNat 64 k * x.eval env := by
  show tsEval env _ (BitVec.ofNat 64 ((k * x.c) % M)) = _
  rw [ofNat_modM, BitVec.ofNat_mul]
  exact tsEval_scale env k x.ts _

theorem eval_nil {x : Lin} (h : x.ts = []) : x.eval env = BitVec.ofNat 64 x.c := by
  unfold Lin.eval
  rw [h]
  rfl

omit [Labels] in
theorem mulhi_nat (x y : BitVec 64) : (BinOp.apply .mulhi .W64 x y).toNat = x.toNat * y.toNat / 2 ^ 64 := by
  simp only [BinOp.apply, low_W64, ext_W64, Width.bits, BitVec.unsigned]
  rw [BitVec.toNat_ofInt]
  have hx := x.isLt
  have hy := y.isLt
  have h1 : x.toNat * y.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul_of_lt_of_lt hx hy
  rw [Int.shiftRight_eq_div_pow]
  have h2 : x.toNat * y.toNat / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul h1
  omega

omit [Labels] in
theorem magicD_ok {M s d : Nat} (h : magicD M s = some d) :
    M < 2 ^ 64 ∧ d < 2 ^ 64 ∧ ∀ y, y < 2 ^ 64 → M * y / 2 ^ 64 / 2 ^ (s % 64) = y / d := by
  unfold magicD at h
  cases hf : magic.find? (fun e => e.1 == M && e.2.1 == s % 64) with
  | none => rw [hf] at h; cases h
  | some e =>
    rw [hf] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    have hm := List.mem_singleton.mp (List.mem_of_find?_eq_some hf)
    have hp := List.find?_some hf
    subst hm
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    obtain ⟨rfl, hs⟩ := hp
    rw [← hs]
    exact ⟨by decide, by decide, fun y hy => by dsimp only; omega⟩

omit [Labels] in
theorem shr_mulhi {x : BitVec 64} {M s d : Nat} (hM : M < 2 ^ 64) (hd : d < 2 ^ 64)
    (h : ∀ y, y < 2 ^ 64 → M * y / 2 ^ 64 / 2 ^ (s % 64) = y / d) :
    BinOp.apply .shr .W64 (BinOp.apply .mulhi .W64 (BitVec.ofNat 64 M) x) (BitVec.ofNat 64 s) =
      BinOp.apply .udiv .W64 x (BitVec.ofNat 64 d) := by
  have h1 := mulhi_nat (BitVec.ofNat 64 M) x
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hM] at h1
  generalize BinOp.apply .mulhi .W64 (BitVec.ofNat 64 M) x = y at h1
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, shiftCount_lit]
  rw [show y.ushiftRight (s % 64) = y >>> (s % 64) from rfl, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    h1, BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd, h _ x.isLt]

omit [Labels] in
/-- A shift by a constant, a product. -/
theorem ap_shl (x : BitVec 64) (c : Nat) :
    BinOp.apply .shl .W64 x (BitVec.ofNat 64 c) = x * BitVec.ofNat 64 (2 ^ (c % 64)) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [shiftCount_lit, BitVec.shiftLeft_eq_mul_twoPow]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp

omit [Labels] in
/-- The table's division by 24, as `auto_ev` evaluates it. -/
theorem ap_magic24 (x : BitVec 64) : BinOp.apply .shr .W64 (BinOp.apply .mulhi .W64
    (BitVec.ofNat 64 12297829382473034411) x) (BitVec.ofNat 64 4) = x / BitVec.ofNat 64 24 := by
  obtain ⟨hM, hd, hy⟩ := magicD_ok (M := 12297829382473034411) (s := 4) rfl
  rw [shr_mulhi hM hd hy]
  simp only [BinOp.apply, low_W64, ext_W64]

/-- **A magic-number division** is the division. -/
theorem divOf_eval {a b q : Sym} (h : divOf a b = some q) : q.eval env = (Sym.bin .shr .W64 a b).eval env := by
  unfold divOf at h
  split at h
  · rename_i M x s
    cases hd : magicD M s with
    | none => rw [hd] at h; cases h
    | some d =>
      rw [hd] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      obtain ⟨hM, hdl, hy⟩ := magicD_ok hd
      exact (shr_mulhi hM hdl hy).symm
  · cases h

theorem eval_linBin (op : BinOp) (w : Width) (a b : Sym) (la lb : Lin) (ha : la.eval env = a.eval env)
    (hb : lb.eval env = b.eval env) : (linBin op w a b la lb).eval env = (Sym.bin op w a b).eval env := by
  unfold linBin
  split
  · rw [eval_add, ha, hb]
    show _ = BinOp.apply .add .W64 _ _
    simp only [BinOp.apply, low_W64, ext_W64]
  · rw [eval_add, eval_scale, ha, hb]
    show _ = BinOp.apply .sub .W64 _ _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.sub_eq_add_neg, show BitVec.ofNat 64 (M - 1) = -1#64 from rfl, BitVec.neg_mul,
      BitVec.one_mul]
  · show _ = BinOp.apply .mul .W64 _ _
    simp only [BinOp.apply, low_W64, ext_W64]
    split
    · rename_i h
      rw [eval_scale, ha, ← hb, eval_nil env h, BitVec.mul_comm]
    · split
      · rename_i _ h
        rw [eval_scale, hb, ← ha, eval_nil env h]
      · exact eval_atom env _
  · show _ = BinOp.apply .shl .W64 _ _
    simp only [BinOp.apply, low_W64, ext_W64]
    split
    · rename_i h
      rw [eval_scale, ha, ← hb, eval_nil env h, shiftCount_lit, BitVec.shiftLeft_eq_mul_twoPow,
        BitVec.mul_comm]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp
    · exact eval_atom env _
  · rw [eval_atom]
    cases h : divOf a b with
    | none => rfl
    | some q => exact divOf_eval env h
  · exact eval_atom env _

theorem eval_linUn (op : UnOp) (w : Width) (a : Sym) (la : Lin) (ha : la.eval env = a.eval env) :
    (linUn op w a la).eval env = (Sym.un op w a).eval env := by
  unfold linUn
  split
  · rw [eval_scale, ha]
    show _ = UnOp.apply .neg .W64 _
    simp only [UnOp.apply, low_W64, ext_W64]
    rw [show BitVec.ofNat 64 (M - 1) = -1#64 from rfl, BitVec.neg_mul, BitVec.one_mul]
  · rw [ha]
    show _ = UnOp.apply .trunc .W64 _
    simp only [UnOp.apply, low_W64, ext_W64]
  · exact eval_atom env _

/-- **The form's value is the value.** -/
theorem eval_lin : ∀ s : Sym, (lin s).eval env = s.eval env
  | .lit n => eval_const env n
  | .reg _ => eval_atom env _
  | .var _ => eval_atom env _
  | .ptr _ _ => eval_atom env _
  | .label _ => eval_atom env _
  | .gotSlot _ => eval_atom env _
  | .load _ _ _ => eval_atom env _
  | .loadx _ _ _ _ => eval_atom env _
  | .retAddr => eval_atom env _
  | .bin op w a b => eval_linBin env op w a b _ _ (eval_lin a) (eval_lin b)
  | .un op w a => eval_linUn env op w a _ (eval_lin a)
  | .tern _ _ _ _ _ => eval_atom env _
  | .ite _ _ _ => eval_atom env _
  | .vlane _ _ => eval_atom env _

theorem tsEval_zero {ts : List (Sym × Nat)} (h : ∀ p ∈ ts, p.2 % M = 0) : tsEval env ts 0 = 0 := by
  induction ts with
  | nil => rfl
  | cons p ts ih =>
    show BitVec.ofNat 64 p.2 * p.1.eval env + tsEval env ts 0 = 0
    rw [← ofNat_modM p.2, h p (List.mem_cons_self ..), ih fun q hq => h q (List.mem_cons_of_mem _ hq)]
    simp

theorem eval_isZero {x : Lin} (h : x.isZero = true) : x.eval env = 0 := by
  unfold Lin.isZero at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  unfold Lin.eval
  rw [← ofNat_modM, h.1]
  exact tsEval_zero env h.2

/-- **Two values with one form are equal.** -/
theorem linEq_eval {a b : Sym} (h : linEq a b = true) : a.eval env = b.eval env := by
  have h0 := eval_isZero env h
  rw [eval_add, eval_scale, eval_lin, eval_lin, show BitVec.ofNat 64 (M - 1) = -1#64 from rfl, BitVec.neg_mul,
    BitVec.one_mul, ← BitVec.sub_eq_add_neg] at h0
  exact (bv_sub_eq_zero _ _).mp h0

end

end

end X86.Auto
