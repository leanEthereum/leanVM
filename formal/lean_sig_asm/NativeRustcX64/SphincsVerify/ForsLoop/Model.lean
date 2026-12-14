module

public import NativeRustcX64.SphincsVerify.Fors.TreeSpec
public import NativeRustc.Sphincs.SigMem

/-!
# The FORS region's model (x86-64)

Lengths of the model's pieces: `th` and the FORS roots (`Run.length_forsRoot`,
`Run.length_forsRoots`: the 340 bytes at `13716` for 17), the parsed signature's image
(`Run.length_sig`), and the FORS key as `th` of the roots (`Run.forsPk_eq`).
-/

namespace NativeRustcX64.SphincsVerifyProof

open NativeRustc NativeRustc.Keccak NativeRustc.Sphincs LeanVM.Protocol.KeccakHash

@[expose] public section

namespace ForsLoop

theorem length_th (seed adrs m : List UInt8) : (th seed adrs m).length = 20 := by
  have h : (hashBytes (seed ++ adrs ++ m)).length = 32 := by
    simp [hashBytes, digestBytes, NativeRustc.length_wordBytes, List.length_flatMap]
  rw [th, List.length_take, h]; rfl

theorem length_foldl_th {f : List UInt8 → Nat → List UInt8} (hf : ∀ c z, (f c z).length = 20) :
    ∀ (l : List Nat) (init : List UInt8), init.length = 20 → (l.foldl f init).length = 20
  | [], _, h => h
  | z :: l, _, _ => length_foldl_th hf l _ (hf _ z)

end ForsLoop

namespace Run

variable (r : Run)

theorem length_forsRoot (c : Nat) : (r.forsRoot c).length = 20 := by
  unfold forsRoot pathFold
  exact ForsLoop.length_foldl_th (fun _ _ ↦ ForsLoop.length_th _ _ _) _ _ (ForsLoop.length_th _ _ _)

theorem length_sig : (sigImage r.sig).length = 6772 := SigMemBytes.length_sigMem r.sigB r.hsig

theorem forsRoots_succ (n : Nat) : r.forsRoots (n + 1) = r.forsRoots n ++ r.forsRoot n := by
  simp [forsRoots, List.range_succ]

theorem length_forsRoots (n : Nat) : (r.forsRoots n).length = 20 * n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [forsRoots_succ, List.length_append, ih, length_forsRoot]; omega

/-- **The FORS key** is `th` of the roots. -/
theorem forsPk_eq : r.forsPk = th r.seed ((forsKeyOf r.idx).adrs 4 0 0) (r.forsRoots 17) := by
  rfl

end Run

end

end NativeRustcX64.SphincsVerifyProof
