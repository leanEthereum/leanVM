/-
  LeanVM.Protocol.EndToEnd.Sound.ExtractorC

  Level 0's stack read off its values on `U_κ`, for the computed extractor.
-/

module

public import LeanVM.Protocol.EndToEnd.Sound.AgreementExtractor
public import LeanVM.Protocol.Whir.Sound.DescentV

/-!
# Level 0's stack from its values

`stackV`: level 0's stack, whose block `u` is the low part of lane `u`, read off its values on
`U_κ` through the inverse transform. On a tuple's values it is the tuple's stack (`stackV_valsT`):
the low parts are the inverse transforms of the values (`lowMsg_eq_novelInvE`).
-/

namespace LeanVM.Protocol.EndToEnd.Sound

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
  LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound
  LeanVM.Protocol.Whir.Params LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)
open Polynomial

@[expose] public section

/-- **Level 0's stack from its values**: block `u` is the `K`-limb of the low part of lane `u`,
the inverse transform of its values on `U_κ`. -/
def stackV {μ : ℕ} (hμ : laneBits ≤ μ) {n : ℕ} (hn : 2 ^ (μ - laneBits) ≤ n)
    (V : (Fin laneBits → Bool) → Fin n → E) : Column μ :=
  stackOf hμ fun u x ↦ ((novelInvE (μ - laneBits) (Array.ofFn fun v : Fin (2 ^ (μ - laneBits)) ↦
    V ((bitsEquiv laneBits).symm u) (Fin.castLE hn v))).getD (bitsToNat x) 0).limb 0

theorem stackV_valsT {μ : ℕ} (hμ : laneBits ≤ μ) (P : LevelCode) (hn : 2 ^ (μ - laneBits) ≤ P.n)
    (T : (Fin laneBits → Bool) → E[X]) : stackV hμ hn (valsT P.dom T) = tupleStack hμ T := by
  have h64 : μ - laneBits ≤ 64 := by
    have h1 : 2 ^ (μ - laneBits) ≤ 2 ^ 64 :=
      hn.trans (Nat.pow_le_pow_right (by norm_num) P.h64)
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h1
  have hv : ∀ u, (Array.ofFn fun v : Fin (2 ^ (μ - laneBits)) ↦
      valsT P.dom T u (Fin.castLE hn v)) = valsU (μ - laneBits) (T u) := fun u ↦ rfl
  unfold stackV tupleStack
  simp only [hv]
  congr 1
  funext u x
  rw [lowMsg_eq_novelInvE h64]

end
end LeanVM.Protocol.EndToEnd.Sound
