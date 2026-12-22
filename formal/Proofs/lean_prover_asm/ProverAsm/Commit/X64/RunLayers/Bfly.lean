module

public import ProverAsm.Commit.X64.RunLayers.Lone.MulKit

/-!
# `run_layers`' fused closures: a butterfly's lanes, multiplied or skipped

The fused sweeps (`butterfly_regs`) test each twiddle once: nonzero, the top row's lane `u` becomes
`u + t · v` (`mulQ`, the code's `vpclmulqdq` reduction, the twiddle the word `T`) and the bottom
row's `v` that plus `v`; zero, the top row's is kept and the bottom row's is `v + u`. Either way the
pair is `bfly t u v` (`bfly_mul`, `bfly_skip`).

The code xors the reduction's words in varying orders: `XorEq` compares two words as xors of the
same leaves, in any order (`kOf_xorEq`).

The lanes as `K`: `kOf s E`, the word `s` evaluates to; `kg g j`, ghost `j`.
-/

namespace ProverAsm.Commit.X64.RunLayers

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Model.Ntt LeanVM.Parameters ProverAsm.Field.Lanes
open ProverAsm.Commit.X64.RunLayers.Lone (hiQ loQ foldQ nibQ eval_red kAt_xor)

set_option Elab.async false

@[expose] public section

/-- **The top row's lane `t`** after a multiplied butterfly: `((lo ^ spill) ^ fold << 3) ^ (fold ^ u)`,
the bottom row's lanes `vs`, the top row's `us`, the twiddle `T`. -/
def mulQ (T : Sym) (us vs : Nat → Sym) (t : Nat) : Sym :=
  mkBin .xor .W64 (mkBin .xor .W64 (mkBin .xor .W64 (loQ T (vs t))
      (shufLaneSym tabL (nibQ T vs) t)) (mkBin .shl .W64 (foldQ T (vs t)) (.lit 3)))
    (mkBin .xor .W64 (foldQ T (vs t)) (us t))

/-- A ghost as `K`. -/
def kg (g : Nat → BitVec 64) (j : Nat) : K := K.ofLane (UInt64.ofBitVec (g j))

/-- The leaves of a word's tree of 64-bit xors. -/
def xorLeaves : Sym → List Sym
  | .bin .xor .W64 a b => xorLeaves a ++ xorLeaves b
  | s => [s]

/-- Two words are xors of the same leaves. -/
def XorEq (s s' : Sym) : Bool := (xorLeaves s).isPerm (xorLeaves s')

section
variable [Kraken.Labels] {E : Env}

/-- A word as `K`. -/
def kOf (s : Sym) (E : Env) : K := K.ofLane (UInt64.ofBitVec (s.eval E))

theorem kOf_var (j : Nat) : kOf (.var j) E = kg E.vars j := rfl

theorem kOf_xor (a b : Sym) : kOf (mkBin .xor .W64 a b) E = kOf a E + kOf b E := by
  unfold kOf
  rw [eval_mkBin, xor64]
  have := kAt_xor (x := a.eval E) (y := b.eval E)
  simpa using this

theorem kOf_bxor (a b : Sym) : kOf (.bin .xor .W64 a b) E = kOf a E + kOf b E := by
  unfold kOf
  rw [show (Sym.bin .xor .W64 a b).eval E = BinOp.apply .xor .W64 (a.eval E) (b.eval E) from rfl, xor64]
  have := kAt_xor (x := a.eval E) (y := b.eval E)
  simpa using this

/-- The xor of the leaves' words. -/
def xorF (E : Env) (l : List Sym) : BitVec 64 := l.foldr (fun x acc => x.eval E ^^^ acc) 0

theorem xorF_append (l l' : List Sym) : xorF E (l ++ l') = xorF E l ^^^ xorF E l' := by
  induction l with
  | nil => simp [xorF]
  | cons x l ih =>
    simp only [xorF, List.cons_append, List.foldr_cons] at ih ⊢
    rw [ih, BitVec.xor_assoc]

theorem xorF_perm {l l' : List Sym} (h : l.Perm l') : xorF E l = xorF E l' := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [xorF, List.foldr_cons] at ih ⊢; rw [ih]
  | swap x y l =>
    simp only [xorF, List.foldr_cons]
    rw [← BitVec.xor_assoc, ← BitVec.xor_assoc, BitVec.xor_comm (x.eval E)]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem eval_xorLeaves (s : Sym) : s.eval E = xorF E (xorLeaves s) := by
  fun_induction xorLeaves s with
  | case1 a b iha ihb =>
    rw [xorF_append, ← iha, ← ihb]
    exact xor64 _ _
  | case2 s _ => simp [xorF]

/-- **Words with the same xor leaves** are the same lane. -/
theorem kOf_xorEq {s s' : Sym} (h : XorEq s s' = true) : kOf s E = kOf s' E := by
  unfold kOf
  rw [eval_xorLeaves s, eval_xorLeaves s', xorF_perm (List.isPerm_iff.mp h)]

/-- **A multiplied butterfly's top lane** is `u + t · v`. -/
theorem kOf_mulQ {T : Sym} {us vs : Nat → Sym} {t : Nat} (ht : t < 4) :
    kOf (mulQ T us vs t) E = kOf (us t) E + K.ofLane (UInt64.ofBitVec (T.eval E)) * kOf (vs t) E := by
  have hr := eval_red (E := E) (T := T) (vs := vs) ht
  have he : (mulQ T us vs t).eval E = ((loQ T (vs t)).eval E ^^^
      (shufLaneSym tabL (nibQ T vs) t).eval E ^^^ ((foldQ T (vs t)).eval E <<< 3) ^^^
      (foldQ T (vs t)).eval E) ^^^ (us t).eval E := by
    simp only [mulQ, eval_mkBin, xor64]
    rw [show (Sym.lit 3).eval E = BitVec.ofNat 64 3 from rfl, shl64 _ 3 (by decide)]
    ac_rfl
  unfold kOf
  rw [he, hr]
  apply K.ext
  simp [K.toBitVec_add, mul_comm, BitVec.xor_comm]
  rfl

/-- **A multiplied butterfly**, the twiddle nonzero: the top lane `mulQ`, the bottom lane it plus
`v`, are `bfly`. -/
theorem bfly_mul {T : Sym} {us vs : Nat → Sym} {t : Nat} (ht : t < 4) {T' : K}
    (hT : K.ofLane (UInt64.ofBitVec (T.eval E)) = T') :
    kOf (mulQ T us vs t) E = (bfly T' (kOf (us t) E) (kOf (vs t) E)).1 ∧
      kOf (mkBin .xor .W64 (mulQ T us vs t) (vs t)) E =
        (bfly T' (kOf (us t) E) (kOf (vs t) E)).2 := by
  have h1 : kOf (mulQ T us vs t) E = (bfly T' (kOf (us t) E) (kOf (vs t) E)).1 := by
    rw [kOf_mulQ ht, hT, bfly_fst]
  refine ⟨h1, ?_⟩
  rw [kOf_xor, h1, bfly_snd, bfly_fst]

/-- **A skipped butterfly**, the twiddle zero: the top lane kept, the bottom lane `v + u`, are
`bfly`. -/
theorem bfly_skip {u v : Sym} :
    kOf u E = (bfly 0 (kOf u E) (kOf v E)).1 ∧
      kOf (mkBin .xor .W64 v u) E = (bfly 0 (kOf u E) (kOf v E)).2 := by
  refine ⟨by rw [bfly_fst, zero_mul, add_zero], ?_⟩
  rw [kOf_xor, bfly_snd, zero_mul, add_zero, add_comm]

end

end

end ProverAsm.Commit.X64.RunLayers
