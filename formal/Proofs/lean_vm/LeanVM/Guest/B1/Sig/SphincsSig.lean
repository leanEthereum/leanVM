/-
  LeanVM.Guest.B1.Sig.SphincsSig

  What `verify_lean_sphincs`'s soundness reads off its names and its three `sp_layer` calls' names:
  the signature, and the statement the check is proved to meet.
-/

module

public import LeanVM.Guest.B1.Sig.Names
public import LeanVM.Guest.B1.Sig.Codeword
public import LeanVM.Guest.B1.Sig.IfaceBase
public import LeanVM.Guest.B1.Sig.SpLayerRef
public import LeanVM.Guest.B1.Sig.SharedSpl

/-!
# The signature of `verify_lean_sphincs`

The claim is not checked, only hashed: the five words at `signer` are the cells of the hinted
`root ‖ P ‖ M` (`SphincsDigest`), so the key and the message the signature verifies under are the
hint's.

Every byte of the signature is a hinted word's (`spSigBytes`), in the statement's layout
(`Sphincs.OverPermutation.verifyBytes`): `R` (`rnd[0]`'s sixteen bytes, then the four bytes of `rnd[1]`, a word of
`K`); per FORS tree its hinted secret and siblings; per layer, from the bottom up, its counter
(`ctr[j]` in the exponent), its chains' values and its siblings. A layer's counter and chains are
names of its `sp_layer` call (`ρl l`): a chain's value is its hinted start, or, at its top digit,
its end: in the key's `vals` slot for the first two chains, else in the key's grid.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core
open LeanVM.Guest.Value.Keccak (cellBytes)

@[expose] public section

/-! ## Read off the names -/

/-- `R`'s bytes: `rnd[0]`'s sixteen, then the four bytes of `rnd[1]`, a word of `K`. -/
def spRandBytes (ρ : SphName → E) : List UInt8 :=
  cellBytes (ρ (.rnd 0)) ++ (K.toBytes ((ρ (.rnd 1)).limb 0)).take 4

/-- **The signature's bytes**, in the statement's layout: `R`; per FORS tree its secret and its
siblings; per layer its counter, its chains and its siblings. -/
noncomputable def spSigBytes (ρ : SphName → E) (ρl : ℕ → LName → E) : List UInt8 :=
  spRandBytes ρ ++
    (List.range Sphincs.forsTreeCount).flatMap (fun ch => slotValue (ρ (.fsec ch 0)) (ρ (.fsec ch 1)) ++
      (List.range Sphincs.forsTreeHeight).flatMap fun z =>
        slotValue (ρ (.fsib ch (2 * z))) (ρ (.fsib ch (2 * z + 1)))) ++
    (List.range 3).flatMap fun l => spCounterBytes (ρl l) ++
      (List.range Sphincs.chainCount).flatMap (fun i => spChainValue (ρl l) i) ++
      (List.range (Sphincs.layerHeights.getD l 0)).flatMap fun z =>
        slotValue (ρ (.sib l (2 * z))) (ρ (.sib l (2 * z + 1)))

/-- **The signature the check reads**, from its names and its layer calls' names. -/
noncomputable def spSigOf (ρ : SphName → E) (ρl : ℕ → LName → E) : Sphincs.Signature :=
  .ofBytes (spSigBytes ρ ρl)

/-! ## What the check establishes -/

/-- **`verify_lean_sphincs(signer)` is sound, inline in its loop as the statements `seg`**: with its
calls of `sp_layer` (the function `layerFn`) in the relation `layerR`, whenever `seg` holds of `σ`
before `rest`, `rest` holds, and there are a key `pk` and a message `m` such that the five words at
the pointer `σ signer` are the cells of their claim (`LeanSphincsClaim.bytes`, `cellsOfBytes`) and,
the reader being a memory image's (`ImageReader`) and the window table at `σ bb` `main`'s
(`ByteBits`), the signature `sigOf σ ρl` verifies `m` under `pk` for every valuation `ρl` of the
three calls that `Layers` accepts. -/
def verify_lean_sphincs_sound_Spec (seg : List Stmt) (signer bb : V)
    (layerFn : FnId) (layerR : Reader → List E → List E → Prop)
    (Layers : Reader → Val → (ℕ → LName → E) → Prop)
    (sigOf : Val → (ℕ → LName → E) → Sphincs.Signature) : Prop :=
  ∀ (C : CallRel) (rd : Reader), (∀ args rets, C layerFn args rets → layerR rd args rets) →
    ∀ (σ : Val) (rest : List Stmt) (next : Prop) (kret : List E → Prop),
      Stmt.HoldsList C rd σ (seg ++ rest) next kret →
      Stmt.HoldsList C rd σ rest next kret ∧
        ∃ (pk : Sphincs.PublicKey) (m : HashSig.Message),
          ClaimCellsAt rd (σ signer) (Prover.cellsOfBytes (Node.LeanSphincsClaim.bytes (pk, m))) ∧
            (ImageReader rd → ByteBits rd (σ bb) →
              ∀ ρl, Layers rd σ ρl → Sphincs.OverPermutation.verifyWithKeccak pk m (sigOf σ ρl) = true)

end
end LeanVM.Guest.B1.Sig
