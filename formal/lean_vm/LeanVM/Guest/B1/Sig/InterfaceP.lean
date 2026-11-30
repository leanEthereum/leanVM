/-
  LeanVM.Guest.B1.Sig.InterfaceP

  The interface of B1's signature verifiers for any program: what a call establishes for a
  signature, and the soundness and completeness statements. No guest data but
  `verify_sig_lean_sphincs`'s core module.
-/

module

public import LeanVM.Guest.CoreLemmas
public import Statement.LeanVmGuest
public import Statement.LeanSphincs
public import LeanDa.Scheme
public import Statement.Fast.Keccak
public import FastFields.QuadExt
public import FastFields.FieldWords
public import LeanVM.Facts.Verifier
public import LeanVM.Guest.B1.Main.FramesP
public import LeanVM.Guest.Pack.verify_sig_lean_sphincs.Core
public import LeanVM.Guest.B1.Sig.XmssSegT
public import LeanVM.Guest.B1.Sig.Frame

/-!
# The signature verifiers' interface

`verify_lean_xmss(signer, tags)` (`lean_ethereum.py`, inline in `main`'s raw-leanXMSS loop
`main_loop2`, `Fn.«main_loop2».core`, as its statements `xSeg`) and
`verify_sig_lean_sphincs(signer, byte_bits)` (`lean_ethereum.py`,
`Fn.«verify_sig_lean_sphincs».core`) check one signature of the claim at `signer`: four cells, the key
(leanXMSS: its root and parameter; leanSPHINCS: `PK.seed` and `PK.root`), then the message's two
halves, the low first. `verify_lean_xmss` calls nothing (every helper is `@inline`
and every `match` arm runs in the frame), so its statements hold under any call relation; its chain
indices other than `0` and the powers of two are `main_loop2`'s parameters `.n 5` to `.n 55`, which
`main` sets (`LxTagsHold`);
`verify_sig_lean_sphincs` calls `sp_wots` (`Fn.«sp_wots».core`) once per layer, so its soundness is
stated under a call relation that unfolds at a frame map (`UnfoldsV`), the signature read off its
valuation and the frames of its calls.

**The decoding of a claim.** A cell `c` is the 128-bit value of its two limbs, limb `0` the
low (`cellVal`); the message is
the two cells, the first low (`cellPairVal`). `xmssClaimOf a b c d`, `sphincsClaimOf a b c d` are
the claims of the four cells, as `Node.LeanXmssClaim`, `Node.LeanSphincsClaim`.

**What a call establishes for a signature** (`XmssOut rd p sig`, `SphincsOut rd p sig`): the four
words at `p` are a claim that `sig` verifies under Keccak-256 (`LeanXmss.verifyWithKeccak`,
`LeanSphincs.verifyWithKeccak`).

**The statements** (`…_Spec`, each a `Prop`; the proofs land as `…_holds`):

* `verify_lean_xmss_sound_Spec sigOf`: whenever the check holds of a valuation `σ` before `rest`,
  `rest` holds, and with the carried chain indices held `sigOf σ`, the signature read off the
  valuation, verifies the claim at the pointer `σ (.n 65)`. The decoder of the end theorem reads
  the signature this way, through the frame of the loop's iteration.
* `verify_sig_lean_sphincs_sound_SpecP P sigOf`: the same for leanSPHINCS in any program `P`
  under a call relation that unfolds at a frame map
  `V`, the signature `sigOf σ V` read off the valuation and the frames of
  its `sp_wots` calls, on a memory image of at most `2^32` words (the range checks of
  `sp_from_bytes` are bounded discrete logarithms there, `rangeCheck_iff`), when its `byte_bits`
  argument holds the table `main` writes (`ByteBits`: `byte_bits[g^v] = v`): the counters are then
  32-bit integers, so the encodings' bytes are the scheme's.
* `verify_lean_xmss_complete_Spec`: for a claim held at the pointer in its cells and a
  signature that verifies it, the carried chain indices held, on a memory of at least `256` words, so
  that every range check has its witnesses, the check holds of a valuation changing only its own
  values (`Completes`), under any call relation.
  leanSPHINCS's completeness statements are in `SphincsCompleteSpec`.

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
  E.ofLimbs (BF64.ofBitVec (v.extractLsb' 0 64)) (BF64.ofBitVec (v.extractLsb' 64 64))

/-- The 256-bit value of two cells, the first low. -/
def cellPairVal (lo hi : E) : BitVec 256 := cellVal hi ++ cellVal lo

/-- A cell as EthLib's two lanes: its limbs, the low first. -/
def xl (c : E) : EthLib.Cryptography.Hash.Keccak.Lanes2 := ⟨K.lane (c.limb 0), K.lane (c.limb 1)⟩

/-- Two lanes as a cell: the inverse of `xl`. -/
def xc (w : EthLib.Cryptography.Hash.Keccak.Lanes2) : E := E.ofLimbs (K.ofLane w.lo) (K.ofLane w.hi)

/-- The leanXMSS claim of four cells: the key's root and parameter, the message's halves. -/
def xmssClaimOf (a b c d : E) : Node.LeanXmssClaim := (⟨xl a, xl b⟩, cellPairVal c d)

/-- A cell as EthLib's `16` bytes (a leanSPHINCS digest, `PK.seed` or randomizer): its value's
bytes, the low first. -/
def sd (c : E) : EthLib.Cryptography.Sphincs.Digest := LeanSphincs.bytesOfBits 16 (cellVal c)

/-- The leanSPHINCS claim of four cells. -/
def sphincsClaimOf (a b c d : E) : Node.LeanSphincsClaim := (⟨sd a, sd b⟩, cellPairVal c d)

/-- The four words at `p`: `a`, `b`, `c`, `d` at offsets `0` to `3`. -/
def ClaimAt (rd : Reader) (p a b c d : E) : Prop :=
  LoadHolds rd p 0 a ∧ LoadHolds rd p 1 b ∧ LoadHolds rd p 2 c ∧ LoadHolds rd p 3 d

/-! ## What a call establishes -/

/-- **What `verify_lean_xmss(p)` establishes for the signature `sig`**: the four words at `p` are a
leanXMSS claim that `sig` verifies under Keccak-256. -/
def XmssOut (rd : Reader) (p : E) (sig : EthLib.Cryptography.Xmss.Signature) : Prop :=
  ∃ a b c d, ClaimAt rd p a b c d ∧
    LeanXmss.verifyWithKeccak (xmssClaimOf a b c d).1 (LeanXmss.lanesOfBits (xmssClaimOf a b c d).2)
      sig = true

/-- **What `verify_sig_lean_sphincs(p, _)` establishes for the signature `sig`**: the four words at
`p` are a leanSPHINCS claim that `sig` verifies under Keccak-256. -/
def SphincsOut (rd : Reader) (p : E) (sig : EthLib.Cryptography.Sphincs.Signature) : Prop :=
  ∃ a b c d, ClaimAt rd p a b c d ∧
    LeanSphincs.verifyWithKeccak (sphincsClaimOf a b c d).1 (sphincsClaimOf a b c d).2 sig = true

/-! ## Preconditions -/

/-- **The byte table** `main` writes (`lean_ethereum.py`): `byte_bits[g^v] = v` for every
byte `v`, the word whose bits spell `v`. -/
def ByteBits (rd : Reader) (bb : E) : Prop := ∀ v < 256, LoadHolds rd bb v (word v 0)

/-- The memory holds a word at each of the first `n` addresses `g^i`: a range check below `n` has
its witnesses. -/
def MemOK (rd : Reader) (n : ℕ) : Prop := ∀ i < n, (rd (addressOfIndex i)).isSome

/-! ## The statements -/

/-- **`verify_lean_xmss` is sound, inline in `main_loop2`, for the signature `sigOf` reads off the
loop's valuation**: whenever the check `xSeg` holds of `σ` before `rest` (under any call relation:
it calls nothing), `rest` holds, and when the carried chain indices (`.n 5` to `.n 55`) hold their
indices, `sigOf σ` verifies the claim at the pointer `σ (.n 65)`. -/
def verify_lean_xmss_sound_Spec (sigOf : Val → EthLib.Cryptography.Xmss.Signature) : Prop :=
  ∀ (C : CallRel) (rd : Reader) (σ : Val) (rest : List Stmt) (next : Prop) (kret : List E → Prop),
    Stmt.HoldsList C rd σ (xSeg ++ rest) next kret →
      Stmt.HoldsList C rd σ rest next kret ∧
        (LxTagsHold (fun j => σ (sTagParam j)) → XmssOut rd (σ sSigner) (sigOf σ))

/-- **`verify_sig_lean_sphincs` is sound, for the signature `sigOf` reads off its valuation and the
frame map**, in any program `P`: under a call relation `C` that unfolds at the frame map `V` in `P`,
on a memory image of at
most `2^32` words, whenever its body holds of `σ`, it returns no words, and when its second
argument `σ (.n 1)` holds the byte table, `sigOf σ V` verifies the claim at its first argument
`σ (.n 0)`. -/
def verify_sig_lean_sphincs_sound_SpecP (P : Program) (sigOf : Val → FrameMap → EthLib.Cryptography.Sphincs.Signature) :
    Prop :=
  ∀ (C : CallRel) (V : FrameMap) {κ : ℕ} (L : MemoryImage κ), κ ≤ 32 → UnfoldsVP P L.read C V →
    ∀ (σ : Val) (rets : List E),
      Stmt.HoldsList C L.read σ (Fn.«verify_sig_lean_sphincs».core).body False (fun rs => rs = rets) →
        rets = [] ∧ (ByteBits L.read (σ (.n 1)) → SphincsOut L.read (σ (.n 0)) (sigOf σ V))

/-- **`verify_lean_xmss` is complete, inline in `main_loop2`**: for a claim held at the pointer
`σ (.n 65)` in its cells and a signature that verifies it, the carried chain indices
holding their indices, on a memory of at least `256` words (the windows and the digit words are
range-checked below `g^255`), the check `xSeg` holds of a valuation
changing `σ` only on its own values `66 ..< (xEnd + 1)`, under any call relation. -/
def verify_lean_xmss_complete_Spec : Prop :=
  ∀ (C : CallRel) (rd : Reader) (σ : Val) (pk : EthLib.Cryptography.Xmss.PublicKey)
    (m : HashSig.Message) (sig : EthLib.Cryptography.Xmss.Signature), MemOK rd 256 →
    LxTagsHold (fun j => σ (sTagParam j)) →
    ClaimAt rd (σ sSigner) (xc pk.root) (xc pk.publicParam)
      (cellOf128 (m.extractLsb' 0 128)) (cellOf128 (m.extractLsb' 128 128)) →
    LeanXmss.verifyWithKeccak pk (LeanXmss.lanesOfBits m) sig = true →
      Completes C rd 66 (xEnd + 1) xSeg σ (fun _ => True)

end
end LeanVM.Guest.B1.Sig
