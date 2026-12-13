/-
  Guest.Functions.Sig.SphincsSig

  What `verify_lean_sphincs`'s soundness reads off its names and its three `sp_layer` calls' names:
  the claim's cells and the signature.
-/

module

public import Guest.Functions.Sig.Names
public import Guest.Functions.Sig.Codeword
public import Guest.Functions.Sig.InterfaceP
public import Guest.Functions.Sig.SpLayerRef

/-!
# The signature of `verify_lean_sphincs`

The check's claim cells (`spCs`) are the hinted cells `0` to `7`, the third plus the hinted
`c[15]`; it stores their raw claim (`spRaw`) at the pointer. Its rows pin them to a claim's cells
(`Node.LeanSphincsClaim.cells`), which carry the key and the message.

Every byte of the signature is a hinted word's (`spSigBytes`), in the statement's layout
(`Sphincs.verifyBytes`): `R` (`rand[0]`'s sixteen bytes, then `rand[1]` and `rand[2]` in the
exponent); per FORS tree its hinted secret and siblings; per layer, from the bottom up, its counter
(`ctr[j]` in the exponent), its chains' values and its siblings. A layer's counter and chains are
names of its `sp_layer` call (`ρl l`): a chain's value is its hinted start in the arm its digit's
dispatch takes, or, at its top digit, its end in the key's grid.
-/

namespace LeanVM.Guest.Functions.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core
open Common.Parameters

@[expose] public section

/-! ## The layers' calls

Layer `l`'s call `sp_layer(c[0], ep_l, key_l, signed_l[0], signed_l[1], tabs)`: its arguments
are terms of the check's names (`spLayerArgs`, `SpLayerRef`), its returns names. -/

/-- Layer `l`'s call's return names, its key's slot `leaf_l`. -/
def spLayerRetNames (l : ℕ) : List SphName := [.leaf l 0, .leaf l 1]

/-! ## Read off the names -/

/-- The claim's cells: the hinted cells `0` to `7`, the third plus `c[15]` (`canonical_claim`'s
return). -/
def spCs (ρ : SphName → E) : List E :=
  (List.range 8).map fun i => if i = 2 then ρ (.c 2) + ρ (.c 15) else ρ (.c i)

theorem spCs_eq (ρ : SphName → E) : spCs ρ =
    [ρ (.c 0), ρ (.c 1), ρ (.c 2) + ρ (.c 15), ρ (.c 3), ρ (.c 4), ρ (.c 5), ρ (.c 6), ρ (.c 7)] := rfl

/-- In a layer's call, chain `i`'s digit: the arm its dispatch takes. -/
noncomputable def spDigit (ρl : LName → E) (i : ℕ) : ℕ := logG (ρl (.dig i)) 16

/-- In a layer's call, chain `i`'s value: its end in the key's grid at its top digit (the grid's
cells as the call computes them, `slSt`: the first `y·lane`), else its hinted start in its digit's
arm. -/
noncomputable def spChainValue (ρl : LName → E) (i : ℕ) : List UInt8 :=
  if spDigit ρl i = 15 then gridValue (fun k => (slSt k).eval ρl) i
  else slotValue (ρl (.cv i (spDigit ρl i) 0)) (ρl (.cv i (spDigit ρl i) 1))

/-- In a layer's call, the counter's four bytes, hinted in the exponent. -/
noncomputable def spCounterBytes (ρl : LName → E) : List UInt8 :=
  (List.range 4).map fun j => (logG (ρl (.ctr j)) 256).toUInt8

/-- `R`'s bytes: `rand[0]`'s sixteen, then the bytes `rand[1]` and `rand[2]` spell in the exponent. -/
noncomputable def spRandBytes (ρ : SphName → E) : List UInt8 :=
  (ρ (.rand 0)).toBytes ++ [(logG (ρ (.rand 1)) 256).toUInt8, (logG (ρ (.rand 2)) 256).toUInt8]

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
before `rest`, `rest` holds, the five words at the pointer `σ signer` are the raw claim (`spRaw`) of
the eight cells `csOf σ`, those cells are a claim's, and when they are a key's and a message's (`Node.LeanSphincsClaim.cells`),
the reader is a memory image's (`ImageReader`) and the window table at `σ bb` is `main`'s
(`ByteBits`), the signature `sigOf σ ρl` verifies the message under the key for every valuation `ρl` of the three calls that
`Layers` accepts. -/
def verify_lean_sphincs_sound_Spec (seg : List Stmt) (signer bb : V) (csOf : Val → List E)
    (layerFn : FnId) (layerR : Reader → List E → List E → Prop)
    (Layers : Reader → Val → (ℕ → LName → E) → Prop)
    (sigOf : Val → (ℕ → LName → E) → Sphincs.Signature) : Prop :=
  ∀ (C : CallRel) (rd : Reader), (∀ args rets, C layerFn args rets → layerR rd args rets) →
    ∀ (σ : Val) (rest : List Stmt) (next : Prop) (kret : List E → Prop),
      Stmt.HoldsList C rd σ (seg ++ rest) next kret →
      Stmt.HoldsList C rd σ rest next kret ∧ ClaimAt rd (σ signer) (spRaw (csOf σ)) ∧
        (∃ c : Node.LeanSphincsClaim, c.cells = csOf σ) ∧
        ∀ (pk : Sphincs.PublicKey) (m : HashSig.Message), csOf σ = Node.LeanSphincsClaim.cells (pk, m) →
          ImageReader rd → ByteBits rd (σ bb) → ∀ ρl, Layers rd σ ρl → Sphincs.verifyWithKeccak pk m (sigOf σ ρl) = true

end
end LeanVM.Guest.Functions.Sig
