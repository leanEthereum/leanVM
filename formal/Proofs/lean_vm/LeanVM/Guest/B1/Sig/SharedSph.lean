/-
  LeanVM.Guest.B1.Sig.SharedSph

  What leanSPHINCS's honest words share with every module that builds them: a range check's words and the
  nodes of a climb.
-/

module

public import LeanVM.Guest.B1.Sig.KeyStream
public import LeanVM.Guest.B1.Sig.RowHonest
public import LeanVM.Guest.B1.Sig.SpTop
public import LeanVM.Guest.HintWords
import LeanVM.Core.Value.Bits

/-!
# Shared helpers of the honest words

* `shRcWord`, `sh_range_rc`: a range check at its words from memory.
* `climbAt`: the nodes of a climb.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Core LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier LeanVM.Core LeanVM.Guest LeanVM.Guest.Ref LeanVM.Core.Value LeanVM.Core.Value.Keccak

@[expose] public section

/-! ## Range checks -/

/-- The words of a range check of `g^a` below `g^n`: the complement, then the two words read. -/
def shRcWord (rd : Reader) (n a : ℕ) : ℕ → E
  | 0 => Prover.count (n - a)
  | 1 => memWord rd a
  | _ => memWord rd (n - a)

theorem count_eq (a : ℕ) : Prover.count a = ofK (addressOfIndex a) := gen_pow_eq_ofK a

/-- **A range check of `g^a` below `g^n`**, `a ≤ n < 256`, on a memory holding its first `256`
words, its witnesses `shRcWord`. -/
theorem sh_range_rc {X : Type} {rd : Reader} {ρ : X → E} (hm : ∀ i < 256, (rd (addressOfIndex i)).isSome)
    {a n : ℕ} (ha : a ≤ n) (hn : n < 256) {x y t1 t2 : X} {k : Tm X} (hx : ρ x = Prover.count a)
    (hy : ρ y = shRcWord rd n a 0) (h1 : ρ t1 = shRcWord rd n a 1) (h2 : ρ t2 = shRcWord rd n a 2)
    (hk : k.eval ρ = Prover.count n) :
    Cmd.Sat rd ρ (.range (.v x) (.v y) (.v t1) (.v t2) k) := by
  simp only [shRcWord] at hy h1 h2
  exact range_honest ha (hm a (by omega)) (hm _ (by omega)) (by rw [Tm.eval, hx, count_eq])
    (by rw [Tm.eval, hy, count_eq]) h1 h2 (by rw [hk, count_eq])

/-! ## A climb's nodes -/

theorem length_tweakableHash (P adr x : List UInt8) :
    (Id.run (Sphincs.OverPermutation.tweakableHash (m := Id) keccakF1600 P adr x)).length = 20 :=
  length_kHash _

theorem zip_map_range' {α β : Type} (n : ℕ) (f : ℕ → α) (g : ℕ → β) :
    ((List.range n).map f).zip ((List.range n).map g) = (List.range n).map fun i => (f i, g i) := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp

/-- Node `z` of the climb from `v` at the index `s` over the siblings `sib`. -/
def climbAt (node : ℕ → ℕ → List UInt8 → Id (List UInt8)) (v : List UInt8) (s : ℕ)
    (sib : ℕ → List UInt8) : ℕ → List UInt8
  | 0 => v
  | z + 1 => Id.run (node (z + 1) (s / 2 ^ (z + 1))
      (if s / 2 ^ z % 2 = 0 then climbAt node v s sib z ++ sib z else sib z ++ climbAt node v s sib z))

/-- **A climb reaches its last node.** -/
theorem climb_climbAt (node : ℕ → ℕ → List UInt8 → Id (List UInt8)) (v : List UInt8) (s : ℕ)
    (sib : ℕ → List UInt8) (n : ℕ) :
    Id.run (Sphincs.OverPermutation.climb node v s ((List.range n).map sib)) = climbAt node v s sib n :=
  climb_of_nodes (cur := climbAt node v s sib) n fun _ _ => rfl

end
end LeanVM.Guest.B1.Sig
