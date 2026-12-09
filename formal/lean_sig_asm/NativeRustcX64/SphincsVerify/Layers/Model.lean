module

public import NativeRustcX64.SphincsVerify.Layers.Args
public import NativeRustc.Digest18

/-!
# Lengths of the model's values

Every digest is 18 bytes: `th` (`length_th`), the FORS key (`length_forsPk`), a folded path
(`length_treeFold`); a one-time leaf's codeword has 72 digits (`length_wotsLeaf`).
-/

namespace NativeRustcX64.SphincsVerifyProof.Layers

open NativeRustc NativeRustc.Sphincs NativeRustc.Keccak

public section

theorem length_th (seed adrs m : List UInt8) : (th seed adrs m).length = 18 := by
  simp [th, length_hashBytes]

theorem length_forsPk (r : Run) : r.forsPk.length = 18 := by
  unfold Run.forsPk forsRecover forsKey
  exact length_th _ _ _

theorem length_foldl {f : List UInt8 → Nat → List UInt8} (hf : ∀ c z, (f c z).length = 18) :
    ∀ (xs : List Nat) (c : List UInt8), c.length = 18 → (xs.foldl f c).length = 18
  | [], _, h => h
  | x :: xs, c, _ => length_foldl hf xs (f c x) (hf c x)

theorem length_treeFold (seed : List UInt8) (key : OtsKey) (leaf : List UInt8) (path : List (List UInt8))
    (hl : leaf.length = 18) : (treeFold seed key leaf path).length = 18 := by
  unfold treeFold pathFold
  exact length_foldl (fun c z ↦ length_th _ _ _) _ _ hl

theorem length_wotsLeaf {seed : List UInt8} {key : OtsKey} {msg : List UInt8} {c : UInt32}
    {sig : List (List UInt8)} {x leaf : List UInt8}
    (h : wotsLeaf seed key msg c sig = some (x, leaf)) : x.length = 72 ∧ leaf.length = 18 := by
  unfold wotsLeaf at h
  cases hE : encode seed key msg c with
  | none => simp [hE] at h
  | some x0 =>
    simp only [hE, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨?_, length_th _ _ _⟩
    unfold encode codeword at hE
    split at hE
    · simp only [Option.some.injEq] at hE
      subst hE
      simp [digits]
    · cases hE

end

end NativeRustcX64.SphincsVerifyProof.Layers
