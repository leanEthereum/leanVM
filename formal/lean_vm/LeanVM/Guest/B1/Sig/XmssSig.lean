/-
  LeanVM.Guest.B1.Sig.XmssSig

  What `verify_lean_xmss`'s soundness reads off its names: the claim's cells and the signature.
-/

module

public import LeanVM.Guest.B1.Sig.Names
public import LeanVM.Guest.B1.Sig.Codeword
public import LeanVM.Guest.B1.Sig.InterfaceP
public import Statement.LeanVmGuest
public import LeanVM.Guest.B1.Sig.XmssVerify
public import LeanVM.Guest.B1.Sig.XmssRef

/-!
# The claim's cells and the signature of `verify_lean_xmss`

The check writes the claim its eight claim cells (`xCs`) hold at its pointer (`lxRaw`);
`canonical_claim` and two value reads pin those cells to a claim's. A canonical claim's cells
(`LeanXmssClaim.cells`) hold the key's parameter in cells `0` and `1` and the root in cells `3` and
`4` at byte `4`, where the path's top node writes it.

Every byte of the signature is a hinted word's (`xSigOf`): the leaf index the windows spell, the
randomizer (`rand[0]`'s sixteen bytes, then `rand[1]` and `rand[2]` in the exponent), each chain's
value (its hinted start in the arm its group's dispatch takes, or, at its top digit, its end in the
key's grid), each sibling.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Protocol.KeccakHash

@[expose] public section

/-! ## Read off the names -/

/-- The claim's eight cells (`xClaimCells`): the hinted ones, the third less `c[15]`. -/
def xCs (ρ : XName → E) : List E := xClaimCells.map (Tm.eval ρ)

/-- Group `g`'s byte: the arm its dispatch takes. -/
noncomputable def xArm (ρ : XName → E) (g : ℕ) : ℕ := logG (ρ (.grp g)) 256

/-- Window `w`'s bits: the arm its dispatch takes. -/
noncomputable def xWin (ρ : XName → E) (w : ℕ) : ℕ := logG (ρ (.win w)) 256

/-- The leaf index the windows spell, window `w` its bits `8 w` to `8 w + 7`. -/
noncomputable def xIdx (ρ : XName → E) : ℕ :=
  xWin ρ 0 + 2 ^ 8 * xWin ρ 1 + 2 ^ 16 * xWin ρ 2 + 2 ^ 24 * xWin ρ 3

/-- Chain `i`'s digit: digit `i mod 4` of its group's byte. -/
noncomputable def xDigit (ρ : XName → E) (i : ℕ) : ℕ := byteDigit (xArm ρ (i / 4)) (i % 4)

/-- Chain `i`'s value: its end in the key's grid as the key's rows read it (`xGrid`: the hinted
cells, and the edges the check builds) at its top digit, else its hinted start in its group's arm. -/
noncomputable def xChainValue (ρ : XName → E) (i : ℕ) : List UInt8 :=
  if xDigit ρ i = 3 then gridValue (fun k => (xGrid k).eval ρ) i
  else slotValue (ρ (.cv i (xArm ρ (i / 4)) 0)) (ρ (.cv i (xArm ρ (i / 4)) 1))

/-- The randomizer's bytes: `rand[0]`'s sixteen, then the bytes `rand[1]` and `rand[2]` spell in
the exponent. -/
noncomputable def xRandBytes (ρ : XName → E) : List UInt8 :=
  (Value.Keccak.cellBytes (ρ (.rand 0))) ++ [(logG (ρ (.rand 1)) 256).toUInt8, (logG (ρ (.rand 2)) 256).toUInt8]

/-- **The signature the check reads**, from its names. -/
noncomputable def xSigOf (ρ : XName → E) : LeanXmss.SignatureFields :=
  ⟨⟨xIdx ρ % LeanXmss.lifetime, Nat.mod_lt _ (by decide)⟩,
    HashSig.ofLittleEndianBytes 18 (xRandBytes ρ),
    fun i => HashSig.ofLittleEndianBytes 18 (xChainValue ρ i.val),
    fun z => HashSig.ofLittleEndianBytes 18 (slotValue (ρ (.sib (2 * z.val))) (ρ (.sib (2 * z.val + 1))))⟩

/-! ## What the check establishes -/

/-- **`verify_lean_xmss(signer)` is sound, inline in its loop as the statements `seg`**: whenever
`seg` holds of `σ` before `rest`, `rest` holds, the claim at the pointer `σ signer` is the one
written from the eight cells `csOf σ` (`lxRaw`), those cells are a claim's, and when those cells are a key's and a message's
(`Node.LeanXmssClaim.cells`), the reader is a memory image's (`ImageReader`) and the window table at
`σ bb` is `main`'s (`ByteBits`), the signature `sigOf σ` verifies the message under the key. -/
def verify_lean_xmss_sound_Spec (seg : List Stmt) (signer bb : V) (csOf : Val → List E)
    (sigOf : Val → LeanXmss.SignatureFields) : Prop :=
  ∀ (C : CallRel) (rd : Reader) (σ : Val) (rest : List Stmt) (next : Prop) (kret : List E → Prop),
    Stmt.HoldsList C rd σ (seg ++ rest) next kret →
      Stmt.HoldsList C rd σ rest next kret ∧
        ClaimAt rd (σ signer) (lxRaw (csOf σ)) ∧ (∃ c : Node.LeanXmssClaim, c.cells = csOf σ) ∧
        ∀ (pk : LeanXmss.PublicKey) (m : HashSig.Message), csOf σ = Node.LeanXmssClaim.cells (pk, m) →
          ImageReader rd → ByteBits rd (σ bb) → LeanXmss.verifyWithKeccak pk m (sigOf σ).toSignature = true

end
end LeanVM.Guest.B1.Sig
