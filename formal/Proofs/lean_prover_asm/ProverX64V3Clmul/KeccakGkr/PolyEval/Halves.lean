module

public import Elf.X64.Sym.Smart

/-!
# Values as xors of leaves, half by half

The symbolic executor writes `VBLENDPS`, `VSHUFPS` and `VMOVDDUP` lanes as joins of 32-bit halves
(`join32`, `halfLane`): a lane that is a xor of loads comes out as `or`s, `trunc`s and shifts by 32
around xors. `halves s h` reads half `h` (the high one if `h`) of `s`'s value as a xor of halves of
leaves: through `xor`, an `or` whose one side is zero in that half, a truncation to 32 bits and a
shift by 32; any other value is a leaf. `halves_eval` is its soundness, and `xorH_perm` lets a check
compare the leaves up to order (`List.isPerm`).
-/

namespace ProverX64V3Clmul.KeccakGkr.PolyEval

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- Half `h` of a value: its high 32 bits if `h`, else its low 32. -/
def half (x : BitVec 64) (h : Bool) : BitVec 32 := x.extractLsb' (if h then 32 else 0) 32

/-- Half `h` of `s`'s value as the xor of halves of leaves, or `none` where an `or` mixes. -/
def halves : Sym → Bool → Option (List (Sym × Bool))
  | .lit 0, _ => some []
  | .bin .xor .W64 a b, h => do
    let x ← halves a h
    let y ← halves b h
    some (x ++ y)
  | .bin .or .W64 a b, h => do
    let x ← halves a h
    let y ← halves b h
    if x.isEmpty then some y else if y.isEmpty then some x else none
  | .un .trunc .W32 a, h => if h then some [] else halves a false
  | .bin .shl .W64 a (.lit 32), h => if h then halves a false else some []
  | .bin .shr .W64 a (.lit 32), h => if h then some [] else halves a true
  | s, h => some [(s, h)]

variable [Kraken.Labels] (env : Env)

/-- The xor of the leaves' halves. -/
def xorH (l : List (Sym × Bool)) : BitVec 32 := l.foldr (fun p acc ↦ half (p.1.eval env) p.2 ^^^ acc) 0

@[simp] theorem xorH_nil : xorH env [] = 0 := rfl

theorem xorH_cons (p : Sym × Bool) (l : List (Sym × Bool)) :
    xorH env (p :: l) = half (p.1.eval env) p.2 ^^^ xorH env l := rfl

theorem xorH_append (l l' : List (Sym × Bool)) : xorH env (l ++ l') = xorH env l ^^^ xorH env l' := by
  induction l with
  | nil => simp
  | cons p l ih => rw [List.cons_append, xorH_cons, xorH_cons, ih, BitVec.xor_assoc]

/-- The xor of the leaves' halves does not depend on their order. -/
theorem xorH_perm {l l' : List (Sym × Bool)} (h : l.Perm l') : xorH env l = xorH env l' := by
  induction h with
  | nil => rfl
  | cons p _ ih => rw [xorH_cons, xorH_cons, ih]
  | swap p q l =>
    rw [xorH_cons, xorH_cons, xorH_cons, xorH_cons, ← BitVec.xor_assoc, ← BitVec.xor_assoc,
      BitVec.xor_comm (half _ q.2)]
  | trans _ _ ih1 ih2 => rw [ih1, ih2]

omit [Kraken.Labels] in
theorem half_xor (x y : BitVec 64) (h : Bool) : half (x ^^^ y) h = half x h ^^^ half y h := by
  ext i hi
  cases h <;> simp [half]

omit [Kraken.Labels] in
theorem half_or (x y : BitVec 64) (h : Bool) : half (x ||| y) h = half x h ||| half y h := by
  ext i hi
  cases h <;> simp [half]

theorem xorH_eq_zero {l : List (Sym × Bool)} (h : l.isEmpty = true) : xorH env l = 0 := by
  cases l with
  | nil => rfl
  | cons _ _ => cases h

/-- **`halves` is sound**: half `h` of `s`'s value is the xor of the leaves' halves. -/
theorem halves_eval {s : Sym} {h : Bool} {l : List (Sym × Bool)} (hs : halves s h = some l) :
    half (s.eval env) h = xorH env l := by
  induction s, h using halves.induct generalizing l with
  | case1 h =>
    simp only [halves, Option.some.injEq] at hs
    subst hs
    cases h <;> simp [half, Sym.eval]
  | case2 a b h iha ihb =>
    simp only [halves, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hs
    obtain ⟨x, hx, y, hy, rfl⟩ := hs
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [half_xor, iha hx, ihb hy, xorH_append]
  | case3 a b h iha ihb =>
    simp only [halves, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
    obtain ⟨x, hx, y, hy, hl⟩ := hs
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [half_or, iha hx, ihb hy]
    split at hl
    · rename_i h0
      cases hl
      rw [xorH_eq_zero env h0]
      simp
    · split at hl
      · rename_i _ h0
        cases hl
        rw [xorH_eq_zero env h0]
        simp
      · cases hl
  | case4 a =>
    simp only [halves, ↓reduceIte, Option.some.injEq] at hs
    subst hs
    simp only [Sym.eval, UnOp.apply, ext, low, half, xorH_nil, ↓reduceIte]
    ext i hi
    simp_all
    try omega
    try exact BitVec.getLsbD_of_ge _ _ (by omega)
  | case5 a h hh ih =>
    simp only [halves, hh, Bool.false_eq_true, ↓reduceIte] at hs
    simp only [Bool.not_eq_true] at hh
    subst hh
    rw [← ih hs]
    simp only [Sym.eval, UnOp.apply, ext, low, half, Bool.false_eq_true, ↓reduceIte]
    ext i hi
    simp_all
    try omega
    try exact BitVec.getLsbD_of_ge _ _ (by omega)
  | case6 a ih =>
    simp only [halves, ↓reduceIte] at hs
    rw [← ih hs]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, half, Bool.false_eq_true, ↓reduceIte,
      show shiftCount .W64 (BitVec.ofNat 64 32) = 32 from rfl]
    ext i hi
    simp_all
    try omega
    try exact BitVec.getLsbD_of_ge _ _ (by omega)
  | case7 a h hh =>
    simp only [halves, hh, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hs
    simp only [Bool.not_eq_true] at hh
    subst hh hs
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, half, xorH_nil, Bool.false_eq_true,
      ↓reduceIte, show shiftCount .W64 (BitVec.ofNat 64 32) = 32 from rfl]
    ext i hi
    simp_all
    try omega
    try exact BitVec.getLsbD_of_ge _ _ (by omega)
  | case8 a =>
    simp only [halves, ↓reduceIte, Option.some.injEq] at hs
    subst hs
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, half, xorH_nil, ↓reduceIte,
      show shiftCount .W64 (BitVec.ofNat 64 32) = 32 from rfl]
    ext i hi
    simp_all
    try omega
    try exact BitVec.getLsbD_of_ge _ _ (by omega)
  | case9 a h hh ih =>
    simp only [halves, hh, Bool.false_eq_true, ↓reduceIte] at hs
    simp only [Bool.not_eq_true] at hh
    subst hh
    rw [← ih hs]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, half, Bool.false_eq_true, ↓reduceIte,
      show shiftCount .W64 (BitVec.ofNat 64 32) = 32 from rfl]
    ext i hi
    simp_all
    try omega
    try exact BitVec.getLsbD_of_ge _ _ (by omega)
  | case10 s h =>
    rw [halves] at hs
    · cases hs
      rw [xorH_cons, xorH_nil]
      simp
    all_goals simp_all

/-- A check that half `h` of `s`'s value is the xor of the leaves `e`, up to order. -/
def halvesIs (s : Sym) (h : Bool) (e : List (Sym × Bool)) : Bool :=
  match halves s h with
  | some l => l.isPerm e
  | none => false

theorem halvesIs_eval {s : Sym} {h : Bool} {e : List (Sym × Bool)} (hc : halvesIs s h e = true) :
    half (s.eval env) h = xorH env e := by
  unfold halvesIs at hc
  split at hc
  · rename_i l hl
    rw [halves_eval env hl, xorH_perm env (List.isPerm_iff.mp hc)]
  · cases hc

omit [Kraken.Labels] in
/-- A value is its two halves. -/
theorem eq_of_half {x y : BitVec 64} (h0 : half x false = half y false)
    (h1 : half x true = half y true) : x = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases hl : i < 32
  · have := congrArg (·.getLsbD i) h0
    simpa [half, hl] using this
  · have := congrArg (·.getLsbD (i - 32)) h1
    simp only [half, ↓reduceIte, BitVec.getLsbD_extractLsb'] at this
    rwa [show 32 + (i - 32) = i by omega, decide_eq_true (by omega : i - 32 < 32),
      Bool.true_and, Bool.true_and] at this

/-! ## Cells -/

/-- The 8 bytes at `o` of region `r` are, in the writes `ws`, one write's value `v` from its byte 0,
and `P v`. -/
def cellOk (ws : List Write) (r o : Nat) (P : Sym → Bool) : Bool :=
  match findWrite r o ws with
  | some (v, 0) => (List.range 8).all (fun i ↦ findWrite r (o + i) ws == some (v, i)) && P v
  | _ => false

omit [Kraken.Labels] in
theorem cellOk_spec {ws : List Write} {r o : Nat} {P : Sym → Bool} (h : cellOk ws r o P = true) :
    ∃ v, (∀ i < 8, findWrite r (o + i) ws = some (v, i)) ∧ P v = true := by
  unfold cellOk at h
  split at h
  · rename_i v _
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h
    exact ⟨v, h.1, h.2⟩
  · cases h

/-- A cell whose halves are the xors of the leaves `e0` (low) and `e1` (high). -/
def cellIs (ws : List Write) (r o : Nat) (e0 e1 : List (Sym × Bool)) : Bool :=
  cellOk ws r o fun v ↦ halvesIs v false e0 && halvesIs v true e1

end

end ProverX64V3Clmul.KeccakGkr.PolyEval
