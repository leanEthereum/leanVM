/-
  LeanVM.Guest.B1.Sig.InterfaceP

  The interface of B1's signature verifiers for any program: what a call establishes for a
  signature, and the soundness and completeness statements. No guest data but
  `verify_sig_lean_sphincs`'s core module.
-/

module

public import Statement.LeanVmGuest
public import Statement.LeanSphincs
public import Common.MessageValue
public import LeanVM.Guest.B1.Main.FramesP
public import LeanVM.Guest.Pack.verify_sig_lean_sphincs.Core
public import LeanVM.Guest.B1.Sig.Frame

/-!
# The signature verifiers' interface

`verify_lean_xmss(signer, byte_bits)` (`lean_ethereum.py`, inline in `main`'s raw-leanXMSS loop
`main_loop2`) and `verify_sig_lean_sphincs(signer, byte_bits)` (`lean_ethereum.py`,
`Fn.«verify_sig_lean_sphincs».core`) check one signature of the claim at `signer`: six cells, the
key's two 18-byte values (leanXMSS: its public parameter then its root; leanSPHINCS: `PK.seed` then
`PK.root`), each as its two cells, then the message's two halves, the low first (`claim_cells`,
`crates/aggregation/src/statement.rs`).

**The decoding of a claim.** A cell `c` is the 128-bit value of its two limbs, limb `0` the low
(`cellVal`); an 18-byte value is two cells', the first's 16 bytes then the second's low two
(`valueOf`, written back by `valueCellsOf`), the message the value of two cells, the first low
(`cellPairVal`). `xmssClaimOf`, `sphincsClaimOf` are the claims of the six cells.

**What a call establishes for a signature** (`XmssOut rd p sig`, `SphincsOut rd p sig`): the six
words at `p` are a claim that `sig` verifies under Keccak-256 (`LeanXmss.verifyWithKeccak`,
`Sphincs.verifyWithKeccak`), each value's tail cell its canonical one, as `main` hashes the claim's
cells. `ClaimTailsAt rd p`: the claim's tail cells are canonical, what `main` pins.

* `verify_sig_lean_sphincs_sound_SpecP P sigOf`: leanSPHINCS's soundness in any program `P` under a
  call relation that unfolds at a frame map `V`, the signature `sigOf σ V` read off the valuation and
  the frames of its `sp_wots` calls, on a memory image of at most `2^32` words, when its `byte_bits`
  argument holds the table `main` writes (`ByteBits`) and the claim's tail cells are canonical
  (`ClaimTailsAt`).

This module holds no guest data but `verify_sig_lean_sphincs`'s core module.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core

@[expose] public section

/-! ## Cells as the schemes' values -/

/-- A cell's 128-bit value: limb `0` the low 64 bits, limb `1` the high. -/
def cellVal (c : E) : BitVec 128 := (c.limb 1).toBitVec ++ (c.limb 0).toBitVec

/-- The cell of a 128-bit value. -/
def cellOf128 (v : BitVec 128) : E :=
  E.ofLimbs (K.ofBitVec (v.extractLsb' 0 64)) (K.ofBitVec (v.extractLsb' 64 64))

/-- An 18-byte value held in two cells: the first cell's 16 bytes, then the second's low two. -/
def valueOf (lo tail : E) : BitVec 144 := (cellVal tail).extractLsb' 0 16 ++ cellVal lo

/-- The two cells holding an 18-byte value: its first 16 bytes, then a cell of its last two and
zeros (`value_cells`, `crates/aggregation/src/cells.rs`). -/
def valueCellsOf (v : BitVec 144) : E × E :=
  (cellOf128 (v.extractLsb' 0 128), cellOf128 ((v.extractLsb' 128 16).setWidth 128))

/-- The 256-bit value of two cells, the first low. -/
def cellPairVal (lo hi : E) : BitVec 256 := cellVal hi ++ cellVal lo

/-- A message's low cell: the low 128 bits of its value. -/
def msgLo (m : HashSig.Message) : E := cellOf128 (m.value.extractLsb' 0 128)

/-- A message's high cell: the high 128 bits of its value. -/
def msgHi (m : HashSig.Message) : E := cellOf128 (m.value.extractLsb' 128 128)

/-- The leanXMSS claim of six cells: the key's public parameter and root, the message's halves. -/
def xmssClaimOf (p0 p1 r0 r1 m0 m1 : E) : Node.LeanXmssClaim :=
  (LeanXmss.PublicKeyFields.toPublicKey ⟨valueOf r0 r1, valueOf p0 p1⟩,
    HashSig.Message.ofValue (cellPairVal m0 m1))

/-- The leanSPHINCS claim of six cells: `PK.seed` and `PK.root`, the message's halves. -/
def sphincsClaimOf (s0 s1 r0 r1 m0 m1 : E) : Node.LeanSphincsClaim :=
  (Sphincs.PublicKeyFields.toPublicKey ⟨valueOf s0 s1, valueOf r0 r1⟩,
    HashSig.Message.ofValue (cellPairVal m0 m1))

/-- The six words at `p`, at offsets `0` to `5`. -/
def ClaimAt (rd : Reader) (p a b c d e f : E) : Prop :=
  LoadHolds rd p 0 a ∧ LoadHolds rd p 1 b ∧ LoadHolds rd p 2 c ∧ LoadHolds rd p 3 d ∧
    LoadHolds rd p 4 e ∧ LoadHolds rd p 5 f

/-! ## What a call establishes -/

/-- **What `verify_lean_xmss(p, _)` establishes for the signature `sig`**: the six words at `p` are
a leanXMSS claim that `sig` verifies under Keccak-256, each value's tail cell its canonical one
(`valueCellsOf`: its last two bytes and zeros). -/
def XmssOut (rd : Reader) (p : E) (sig : LeanXmss.SignatureFields) : Prop :=
  ∃ a b c d e f, ClaimAt rd p a b c d e f ∧
    b = (valueCellsOf (valueOf a b)).2 ∧ d = (valueCellsOf (valueOf c d)).2 ∧
    LeanXmss.verifyWithKeccak (xmssClaimOf a b c d e f).1 (xmssClaimOf a b c d e f).2
      sig.toSignature = true

/-- **What `verify_sig_lean_sphincs(p, _)` establishes for the signature `sig`**: the six words at
`p` are a leanSPHINCS claim that `sig` verifies under Keccak-256, each value's tail cell its
canonical one (`valueCellsOf`: its last two bytes and zeros). -/
def SphincsOut (rd : Reader) (p : E) (sig : Sphincs.SignatureFields) : Prop :=
  ∃ a b c d e f, ClaimAt rd p a b c d e f ∧
    b = (valueCellsOf (valueOf a b)).2 ∧ d = (valueCellsOf (valueOf c d)).2 ∧
    Sphincs.verifyWithKeccak (sphincsClaimOf a b c d e f).1 (sphincsClaimOf a b c d e f).2
      sig.toSignature = true

/-! ## Preconditions -/

/-- **The byte table** `main` writes (`lean_ethereum.py`): `byte_bits[g^v] = v` for every
byte `v`, the word whose bits spell `v`. -/
def ByteBits (rd : Reader) (bb : E) : Prop := ∀ v < 256, LoadHolds rd bb v (word v 0)

/-- **The claim at `p` holds canonical tail cells**: the words at `p·g` and `p·g^3`, the second
cells of its two 18-byte values, are their values' canonical ones (`valueCellsOf`). `main` pins
them where it hashes the claim's cells. -/
def ClaimTailsAt (rd : Reader) (p : E) : Prop :=
  ∀ a b c d, LoadHolds rd p 0 a → LoadHolds rd p 1 b → LoadHolds rd p 2 c → LoadHolds rd p 3 d →
    b = (valueCellsOf (valueOf a b)).2 ∧ d = (valueCellsOf (valueOf c d)).2

/-- The memory holds a word at each of the first `n` addresses `g^i`: a range check below `n` has
its witnesses. -/
def MemOK (rd : Reader) (n : ℕ) : Prop := ∀ i < n, (rd (addressOfIndex i)).isSome

/-! ## The statements -/

/-- **`verify_sig_lean_sphincs` is sound, for the signature `sigOf` reads off its valuation and the
frame map**, in any program `P`: under a call relation `C` that unfolds at the frame map `V` in `P`,
on a memory image of at most `2^32` words, whenever its body holds of `σ`, it returns no words, and
when its second argument `σ (.n 1)` holds the byte table and the claim at its first argument
`σ (.n 0)` has canonical tail cells, `sigOf σ V` verifies that claim. -/
def verify_sig_lean_sphincs_sound_SpecP (P : Program)
    (sigOf : Val → FrameMap → Sphincs.SignatureFields) :
    Prop :=
  ∀ (C : CallRel) (V : FrameMap) {κ : ℕ} (L : MemoryImage κ), κ ≤ 32 → UnfoldsVP P L.read C V →
    ∀ (σ : Val) (rets : List E),
      Stmt.HoldsList C L.read σ (Fn.«verify_sig_lean_sphincs».core).body False (fun rs => rs = rets) →
        rets = [] ∧ (ByteBits L.read (σ (.n 1)) → ClaimTailsAt L.read (σ (.n 0)) →
          SphincsOut L.read (σ (.n 0)) (sigOf σ V))

end
end LeanVM.Guest.B1.Sig
