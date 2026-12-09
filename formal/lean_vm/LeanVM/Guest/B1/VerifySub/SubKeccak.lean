/-
  LeanVM.Guest.B1.VerifySub.SubKeccak

  `verify_sub`'s `KECCAK`s are exact.
-/

module

public import LeanVM.Guest.B1.KeccakExact.Sub
public import LeanVM.Guest.B1.VerifySub.Front
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.Bridge.Pair
import LeanVM.Guest.Value.KeccakSponge
import Mathlib.Tactic.FinCases
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_sub»

/-!
# The sub-verifier's transcript

`verify_sub` seeds its sponge with one fresh `KECCAK` of the two digests its parameters hold (`vsSeedAtom`,
`vs_seed_keccakExact`: its token names `vsSeed σ`, the state `vs_seed` names on a table's reader), then permutes
in three chains (`vsChains`), from the seed's token and from the tokens `opening_message` and `verify_keccak`
return. `verify_sub_keccakExact` is `keccakExactAt_chains` at those chains, the seed its other atom.

The chains and their kernel checks are generated from the core IR (`KeccakExact/Sub.lean`, by
`scripts/keccak-exact/gen.py`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Guest.Value LeanVM.Guest.B1

@[expose] public section

/-- The padding run's zeros the seed reads are on `verify_sub`'s spine. -/
theorem vs_pad_spine : ∀ a ∈ [Atom.const (.n (val% «verify_sub» "s3#0[1]")) (word 0 0),
    .const (.n (val% «verify_sub» "s3#0[2]")) (word 0 0)],
    a ∈ Bridge.spine (fn% «verify_sub»).body := by
  decide +kernel

/-- **The seed state**: the permutation of the block of the two digests whose halves `verify_sub`'s parameters
`2`, `3` and `0`, `1` hold. -/
noncomputable def vsSeed (σ : Val) : KeccakState :=
  keccakF1600 (seedInput (digestFromHalves (σ (.n 2), σ (.n 3))) (digestFromHalves (σ (.n 0), σ (.n 1))))

/-- **The seed's `KECCAK` is exact**: its zero cells zero, its token naming the seed state. -/
theorem vs_seed_keccakExact {rd : Reader} {σ : Val} (h8 : σ (.n 8) = 0) (h9 : σ (.n 9) = 0)
    (ht : rd.TokenOf (σ (.n 12)) (vsSeed σ)) : KeccakExact rd σ vsSeedAtom := by
  refine keccakExact_plain (S := zeroState) (by decide) (by decide) (fun h => absurd h (by decide)) (fun _ => rfl)
    (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) (fun _ => ?_)
  have hcells : withImmediate (cells9 (([.n 2, .n 3, .n 0, .n 1, .n 8, .n 8, .n 8, .n 9, .n 8] :
      List V).map σ)) (K.ofBits 0) = Keccak.blockMsg [σ (.n 2), σ (.n 3), σ (.n 0), σ (.n 1)] := by
    rw [Keccak.withImmediate_zero]
    funext c
    fin_cases c <;> simp [cells9, Keccak.blockMsg, h8, h9]
  have hseed := Keccak.absorbChunks_seed (digestFromHalves (σ (.n 2), σ (.n 3)))
    (digestFromHalves (σ (.n 0), σ (.n 1)))
  rw [digestScalars_digestOfScalars, digestScalars_digestOfScalars] at hseed
  rw [Keccak.absorbChunks, Keccak.absorbChunks, Keccak.absorbBlock_take, Keccak.absorbBlock_eq] at hseed
  have e : plainOut seedFlags (cells9 (([.n 2, .n 3, .n 0, .n 1, .n 8, .n 8, .n 8, .n 9, .n 8] :
      List V).map σ)) 0 zeroState = vsSeed σ := by
    rw [plainOut, show seedFlags.cont = false by decide]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hcells, show seedFlags.odd = false by decide, Keccak.keccak_fresh, Keccak.absorbBlock_eq, vsSeed, ← hseed]
    rfl
  rw [e]
  exact ht

/-- **`verify_sub`'s `KECCAK`s are exact**: on a node whose path holds on a reader `rdm` of the memory, whose seed
token names the seed state, whose chains' first tokens name `S k` (`S 0` the seed state) and whose
permutations write their carried sponges' cells and tokens. -/
theorem verify_sub_keccakExact {rdm rd : Reader} {σ : Val} {es : List Ev} {vs : List V}
    (hw : walk σ (fn% «verify_sub»).body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rdm σ)
    (hseed : rd.TokenOf (σ (.n (val% «verify_sub» "sp[2]"))) (vsSeed σ)) {S : ℕ → KeccakState}
    (hS : ChainsOut rd σ S vsChains) :
    KeccakExactAt coreProgram rd fn_idx% «verify_sub» σ := by
  have hpad : ∀ a ∈ [Atom.const (.n (val% «verify_sub» "s3#0[1]")) (word 0 0),
    .const (.n (val% «verify_sub» "s3#0[2]")) (word 0 0)], a.Holds rdm σ := fun a ha =>
    hes (.atom a) (Bridge.spine_on_path _ hw a (vs_pad_spine a ha))
  refine keccakExactAt_chains (coreProgram_find?_at (j := idx% «verify_sub») rfl) hw hes vsChains_ok
    (fun _ h => absurd h List.not_mem_nil) (fun a ha _ => ?_) hS
  obtain rfl : a = vsSeedAtom := List.mem_singleton.mp ha
  exact vs_seed_keccakExact (hpad (.const (.n (val% «verify_sub» "s3#0[1]")) (word 0 0)) List.mem_cons_self)
    (hpad (.const (.n (val% «verify_sub» "s3#0[2]")) (word 0 0)) (List.mem_cons_of_mem _ List.mem_cons_self)) hseed

end
end LeanVM.Guest.B1.VerifySub
