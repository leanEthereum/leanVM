module

public import ProverAsm.Commit.X64.RunLayers.Lone.MulKit

/-!
# The radix-4 closure: a butterfly's lanes, multiplied or skipped

The fused sweep (`butterfly_regs`) tests each twiddle once: nonzero, the top row's lane `u` becomes
`u + t · v` (`mulQ`, the code's `vpclmulqdq` reduction, the twiddle broadcast from ghost `tw`) and
the bottom row's `v` that plus `v`; zero, the top row's is kept and the bottom row's is `v + u`.
Either way the pair is `bfly t u v` (`bfly_mul`, `bfly_skip`).

The lanes as `K`: `kOf s E`, the word `s` evaluates to.
-/

namespace ProverAsm.Commit.X64.RunLayers.Quad

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Model.Ntt LeanVM.Parameters ProverAsm.Field.Lanes
open ProverAsm.Commit.X64.RunLayers.Lone (hiQ loQ foldQ nibQ eval_red xor64 shl64 kAt_xor)

set_option Elab.async false

@[expose] public section

/-- **The top row's lane `t`** after a multiplied butterfly: `((lo ^ spill) ^ fold << 3) ^ (fold ^ u)`,
the bottom row's lanes `vs`, the top row's `us`. -/
def mulQ (tw : Nat) (us vs : Nat → Sym) (t : Nat) : Sym :=
  mkBin .xor .W64 (mkBin .xor .W64 (mkBin .xor .W64 (loQ tw (vs t))
      (shufLaneSym Lone.tabL (nibQ tw vs) t)) (mkBin .shl .W64 (foldQ tw (vs t)) (.lit 3)))
    (mkBin .xor .W64 (foldQ tw (vs t)) (us t))

section
variable [Kraken.Labels] {E : Env}

/-- A word as `K`. -/
def kOf (s : Sym) (E : Env) : K := K.ofLane (UInt64.ofBitVec (s.eval E))

theorem kOf_xor (a b : Sym) : kOf (mkBin .xor .W64 a b) E = kOf a E + kOf b E := by
  unfold kOf
  rw [eval_mkBin, xor64]
  have := kAt_xor (x := a.eval E) (y := b.eval E)
  simpa using this

/-- **A multiplied butterfly's top lane** is `u + t · v`. -/
theorem kOf_mulQ {tw : Nat} {us vs : Nat → Sym} {t : Nat} (ht : t < 4) :
    kOf (mulQ tw us vs t) E = kOf (us t) E + K.ofLane (UInt64.ofBitVec (E.vars tw)) * kOf (vs t) E := by
  have hr := eval_red (E := E) (tw := tw) (vs := vs) ht
  have he : (mulQ tw us vs t).eval E = ((loQ tw (vs t)).eval E ^^^
      (shufLaneSym Lone.tabL (nibQ tw vs) t).eval E ^^^ ((foldQ tw (vs t)).eval E <<< 3) ^^^
      (foldQ tw (vs t)).eval E) ^^^ (us t).eval E := by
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
theorem bfly_mul {tw : Nat} {us vs : Nat → Sym} {t : Nat} (ht : t < 4) {T : K}
    (hT : K.ofLane (UInt64.ofBitVec (E.vars tw)) = T) :
    kOf (mulQ tw us vs t) E = (bfly T (kOf (us t) E) (kOf (vs t) E)).1 ∧
      kOf (mkBin .xor .W64 (mulQ tw us vs t) (vs t)) E =
        (bfly T (kOf (us t) E) (kOf (vs t) E)).2 := by
  have h1 : kOf (mulQ tw us vs t) E = (bfly T (kOf (us t) E) (kOf (vs t) E)).1 := by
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

end ProverAsm.Commit.X64.RunLayers.Quad
