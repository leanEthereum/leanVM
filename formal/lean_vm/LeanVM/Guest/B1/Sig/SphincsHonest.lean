/-
  LeanVM.Guest.B1.Sig.SphincsHonest

  `verify_lean_sphincs`'s commands on a free reader: the names an honest run writes satisfy them,
  and so do each `sp_layer` call's.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsRef
public import LeanVM.Guest.B1.Sig.XmssHonest
public import LeanVM.Guest.B1.Sig.SphincsVerify
public import LeanVM.Guest.B1.Sig.InterfaceP
public import LeanVM.Guest.B1.Sig.TopPops
import LeanVM.Guest.B1.Common.Basic
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.Word
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Data.List.GetD

/-!
# `verify_lean_sphincs`, honestly

`sphHonest` gives each name of `sphincsRef` the word an honest run writes for a key, a message, a
signature, the claim's pointer and the byte table's: the hints' words as `sphincsHints` pushes
them, the range checks' witnesses from memory, the byte table's reads, the digest's accumulators;
a `KECCAK`'s written words that only the free reader's tokens read are `0`, and `H_msg`'s output
cells are what the windows spell. `slHonest` does the same for `sp_layer`'s names (`spLayerRef`),
from the words of a call and the bytes of the layer's encoding digest.

On the free reader of a memory holding its first `256` words, the byte table and the claim,
`sl_honest`: a layer's commands hold when its encoding's digit sums add up to the target;
`sphincsRef_honest`: when the signature verifies, `sphincsRef`'s commands hold, each call of
`sp_layer` by `slHonest` at the layer's encoding (`spSigns`, from `sphincs_verifyFields_iff`); the
index's pieces are pinned by the windows' bytes (`sh_idx`), the FORS trees' high halves by their
windows.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Value LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Guest.Memory

@[expose] public section

/-! ## Generic pieces -/

/-- A range check's words for `g^a` under the bound `g^n`: the complement (`j = 0`), then the two
words read. -/
def rcWords (rd : K → Option E) (n a : ℕ) : ℕ → E
  | 0 => gen ^ (n - a)
  | 1 => memAt rd a
  | _ => memAt rd (n - a)

/-- **A range check of `g^a` under `g^n`**, `a ≤ n < 256`, on a memory holding its first `256`
words. -/
theorem rangeN_honest {X : Type} {rd : Reader} {ρ : X → E}
    (hm : ∀ i < 256, (rd.read (addressOfIndex i)).isSome = true) {a n : ℕ} (ha : a ≤ n) (hn : n < 256)
    {x y t1 t2 k : Tm X} (hx : x.eval ρ = gen ^ a) (hy : y.eval ρ = rcWords rd.read n a 0)
    (h1 : t1.eval ρ = rcWords rd.read n a 1) (h2 : t2.eval ρ = rcWords rd.read n a 2)
    (hk : k.eval ρ = gen ^ n) : Cmd.Sat rd ρ (.range x y t1 t2 k) := by
  simp only [rcWords] at hy h1 h2
  simp only [Cmd.Sat, hx, hy, h1, h2, hk]
  refine ⟨loadHolds_memAt (hm a (by omega)), ?_, loadHolds_memAt (hm _ (by omega))⟩
  rw [← pow_add]
  congr 1
  omega

/-- The bound of `SP_FORS_ARMS` arms. -/
theorem spArmsBound_eq : spArmsBound = gen ^ 31 := word_two_pow (by decide)

/-- `g^142`, leanSPHINCS's target sum. -/
theorem spTargetW_eq : spTargetW = gen ^ 142 := by
  rw [gen_pow_eq_ofK, ← gpowK_eq (by decide)]
  have h : gpowK 142 = K.ofBits 5324800 := by decide +kernel
  rw [h]
  rfl

/-- `spWordN 0` is zero. -/
theorem spWordN_zero : spWordN 0 = 0 := word_zero

/-- **The one-time key's rows hold on a free reader.** -/
theorem xLeaf_free {rd : Reader} {ρ : XName → E} (hfree : rd.free = true) : Cmd.SatList rd ρ xLeaf := by
  simp only [xLeaf, Cmd.satList_cons]
  exact ⟨keccak_free hfree rfl (by simp), satList_of_forall fun c hc => by
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp hc
    exact keccak_free hfree (by simp) (by simp)⟩

/-- A byte table read: `byte_bits[g^v]` is `v`, `byte_bits` the table's pointer `bb`. -/
theorem byteBits_load {read : K → Option E} {bb : E} (hbb : ByteBits read bb) {v : ℕ} (hv : v < 256) :
    LoadHolds read (bb * gen ^ v) 0 (word v 0) := by
  obtain ⟨hK, hr⟩ := hbb v hv
  refine ⟨isInK_mul hK (gen_pow_isInK v), ?_⟩
  rw [gen_pow_eq_ofK, limb0_mul_ofK, show addressOfIndex 0 = 1 from pow_zero _, mul_one]
  exact hr

/-! ## A layer's words -/

section Layer

variable (bt : ℕ → ℕ)

/-- `digit_product` after group `g`, the groups' bytes `bt`. -/
noncomputable def bProd : ℕ → E
  | 0 => word (2 ^ digitSum4 (bt 0)) 0
  | g + 1 => bProd g * word (2 ^ digitSum4 (bt (g + 1))) 0

/-- The encoding after group `g`, as `encTerm` folds it. -/
noncomputable def bEnc : ℕ → E
  | 0 => encConst 0 (bt 0)
  | g + 1 =>
    if g + 1 = 16 then encConst 16 (bt 16)
    else if bt (g + 1) = 0 then bEnc g
    else bEnc g + encConst (g + 1) (bt (g + 1))

theorem bProd_eq (hbt : ∀ g, bt g < 256) :
    ∀ g, bProd bt g = gen ^ ∑ j ∈ Finset.range (g + 1), digitSum4 (bt j)
  | 0 => by
    rw [bProd, word_two_pow (by have := digitSum4_le (bt 0); omega)]
    simp
  | g + 1 => by
    rw [bProd, bProd_eq hbt g, word_two_pow (by have := digitSum4_le (bt (g + 1)); omega),
      ← pow_add, Finset.sum_range_succ _ (g + 1)]

end Layer

/-- **`sp_layer`'s names' honest words** for a call `sp_layer(a0, a1, kc, cell, tok, g^b)`: the
digit groups at the bytes `bt` of the layer's encoding digest, their products and encodings, the
stream's cells `st`, the range checks' witnesses from memory, the window's byte `b`; tokens `0`. -/
noncomputable def slHonest (rd : K → Option E) (bt : ℕ → ℕ) (st : ℕ → E) (b : ℕ)
    (a0 a1 kc cell tok : E) : XName → E
  | .c i => if i = 0 then a0 else a1
  | .his w => if w = 0 then kc else if w = 1 then cell else word b 0
  | .dt _ => tok
  | .win _ => gen ^ b
  | .st k => st k
  | .dig j => if j = 0 then bEnc bt 15 else bEnc bt 17
  | .grp g => gen ^ bt g
  | .rc g j => rcWords rd 255 (bt g) j
  | .prod g => bProd bt g
  | .enc g => bEnc bt g
  | .signer | .sk _ | .rcw .. | .ctk .. | .tk _ => 0

section LayerSat

variable {read : K → Option E} {bt : ℕ → ℕ} {st : ℕ → E} {b : ℕ} {a0 a1 kc cell tok : E}

/-- Group `g`'s arm at its byte. -/
theorem sl_group (g : ℕ) :
    Cmd.SatList (Reader.freeOf read) (slHonest read bt st b a0 a1 kc cell tok) (lxGroup g (bt g)) := by
  rw [lxGroup, Cmd.satList_append, Cmd.satList_unroll]
  refine ⟨fun j _ _ => lxChain_free rfl _ _ _ _ _, ?_, ?_, trivial⟩
  · cases g <;> rfl
  · cases g with
    | zero => rfl
    | succ g =>
      show bEnc bt (g + 1) = (encTerm (g + 1) (bt (g + 1))).eval _
      by_cases h16 : g + 1 = 16
      · obtain rfl : g = 15 := by omega
        rfl
      · rw [bEnc, encTerm]
        simp only [h16, ↓reduceIte, Nat.add_one_sub_one]
        by_cases h0 : bt (g + 1) = 0
        · simp only [h0, ↓reduceIte]; rfl
        · simp only [h0, ↓reduceIte]; rfl

/-- **`sp_layer`'s commands hold of the honest words** on the free reader of a memory holding its
first `256` words, when the window's byte is one and the encoding's bytes' digit sums add up to
the target. -/
theorem sl_honest (hm : ∀ i < 256, (read (addressOfIndex i)).isSome = true) (hb : b < 256)
    (hbt : ∀ g, bt g < 256) (hsum : ∑ g ∈ Finset.range 18, digitSum4 (bt g) = 142) :
    Cmd.SatList (Reader.freeOf read) (slHonest read bt st b a0 a1 kc cell tok) spLayerRef.body := by
  simp only [spLayerRef, Cmd.satList_cons, Cmd.satList_append, spGroups, Cmd.satList_unroll]
  refine ⟨⟨⟨⟨keccak_free rfl rfl (by simp), fun g _ _ => ⟨?_, trivial⟩⟩, fun g _ _ => ⟨?_, trivial⟩,
    rfl, rfl, ?_, trivial⟩, xLeaf_free rfl⟩, ?_, trivial⟩
  · exact rangeN_honest (n := 255) hm (by have := hbt g; omega) (by decide) rfl rfl rfl rfl xBound_eq
  · exact (Cmd.satArms_iff 0 _).mpr ⟨bt g, by simpa using hbt g,
      by rw [Nat.zero_add]; exact gen_pow_eq_ofK _, by simpa using sl_group g⟩
  · show bProd bt 17 = spTargetW
    rw [bProd_eq bt hbt, hsum, spTargetW_eq]
  · refine (Cmd.satArms_iff 0 _).mpr ⟨b, by simpa using hb, by rw [Nat.zero_add]; exact gen_pow_eq_ofK _, ?_⟩
    simp only [List.getElem_map, List.getElem_range, spNodesArm, Cmd.satList_append, Cmd.satList_unroll,
      Cmd.satList_cons]
    exact ⟨fun z _ _ => ⟨keccak_free rfl rfl (by simp), trivial⟩, rfl, trivial⟩

end LayerSat

/-- The chain ends `sphincsLayer` reads for layer `l` signing `S`: each chain from the signature's
value at the encoding's digit (`0` if the counter encodes nothing). -/
noncomputable def layerEnds (P : HashSig.PublicParameter) (index : Sphincs.Index) (sig : Sphincs.SignatureFields)
    (l : Sphincs.Layer) (S : HashSig.Digest) : List HashSig.Digest :=
  let tree := Sphincs.treeOfIndex l index
  let leaf := Sphincs.leafOfIndex l index
  let part := sig.layers l
  let encoding := (Id.run (Sphincs.Verification.encode (m := Id) keccakF1600 P l tree leaf S part.counter)).getD
    fun _ ↦ ⟨0, by decide⟩
  (List.finRange Sphincs.chainCount).map fun i ↦ Id.run (Sphincs.Verification.recoverChain (m := Id)
    keccakF1600 P l tree leaf i (encoding i) (part.chainValues i))

/-! ## The signature's words -/

section Honest

variable (pk : Sphincs.PublicKeyFields) (m : HashSig.Message) (sig : Sphincs.SignatureFields)

/-- `H_msg`'s two calls' outputs. -/
noncomputable def shOut := fun call : Sphincs.DigestCall =>
  Id.run (Sphincs.Verification.messageDigestCall (m := Id) keccakF1600 sig.randomizer pk.publicSeed pk.root m call)

/-- Byte `k` of the two outputs. -/
noncomputable def shByte (k : ℕ) : ℕ := Sphincs.digestValue (shOut pk m sig) / 2 ^ (8 * k) % 256

/-- The message digest. -/
noncomputable def shDig : Sphincs.MessageDigest := Sphincs.truncateMessageDigest (shOut pk m sig)

/-- The index it selects. -/
noncomputable def shIdx : Sphincs.Index := Sphincs.digestIndex (shDig pk m sig)

/-- FORS tree `ch`'s leaf, `0` past the trees. -/
noncomputable def shLeafN (ch : ℕ) : ℕ :=
  if h : ch < Sphincs.forsTreeCount then (Sphincs.digestForsLeaves (shDig pk m sig) ⟨ch, h⟩).val else 0

/-- Step `s`'s window: FORS tree `s / 2`'s leaf's half `s % 2`, `0` the low. -/
noncomputable def shArm (s : ℕ) : ℕ :=
  if s % 2 = 0 then shLeafN pk m sig (s / 2) % 2 ^ spHalf else shLeafN pk m sig (s / 2) / 2 ^ spHalf

/-- The randomizer's bytes. -/
def shR : List UInt8 := HashSig.littleEndianBytes 18 sig.randomizer

/-- The index's pieces (`sp_index`). -/
noncomputable def shHx : List ℕ :=
  let i := (shIdx pk m sig).val
  [i / 2 ^ 16 / 2 ^ 8, i / 2 ^ 16, i / 2 ^ 8, i / 2 ^ 16 * 2 ^ 40 + i / 2 ^ 8 % 2 ^ 8,
    i / 2 ^ 8 * 2 ^ 40 + i % 2 ^ 8]

/-- The FORS trees' roots. -/
noncomputable def shRoots : List Sphincs.Digest :=
  (List.finRange Sphincs.forsTreeCount).map fun c => Id.run (Sphincs.Verification.forsTreeRecover (m := Id)
    keccakF1600 pk.publicSeed (shIdx pk m sig) c (Sphincs.digestForsLeaves (shDig pk m sig) c)
    (sig.forsOpening c))

/-- The FORS public key. -/
noncomputable def shForsKey : Sphincs.Digest :=
  Id.run (Sphincs.Verification.forsPublicKey (m := Id) keccakF1600 pk.publicSeed (shIdx pk m sig)
    fun c => (shRoots pk m sig).getD c.val 0)

/-- What layer `l` signs: the FORS key, then the root of the layer below. -/
noncomputable def shS : ℕ → HashSig.Digest
  | 0 => shForsKey pk m sig
  | l + 1 => if h : l < Sphincs.layerCount then
      (Prover.sphincsLayer pk.publicSeed (shIdx pk m sig) sig ⟨l, h⟩ (shS l)).2 else 0

/-- Layer `l`'s encoding digest. -/
noncomputable def shEncD (l : Sphincs.Layer) : HashSig.Digest :=
  spEnc pk.publicSeed (shIdx pk m sig) sig l (shS pk m sig l.val)

/-- Byte `g` of layer `l`'s encoding digest. -/
noncomputable def shLByte (l : Sphincs.Layer) (g : ℕ) : ℕ := (shEncD pk m sig l).toNat / 2 ^ (8 * g) % 256

/-- Layer `l`'s chain ends, as `sphincsLayer` reads them. -/
noncomputable def shEnds (l : Sphincs.Layer) : List HashSig.Digest :=
  layerEnds pk.publicSeed (shIdx pk m sig) sig l (shS pk m sig l.val)

/-- `H_msg`'s unused lane (`sp_junk`'s second word). -/
noncomputable def shJunk1 : ℕ := Sphincs.digestValue (shOut pk m sig) / 2 ^ (8 * 40) % 2 ^ 64

end Honest

/-! ## The words, from the run's data -/

/-- **What an honest run of the check reads off the signature**: the claim and its cells, `H_msg`'s
output bytes, the index, the FORS windows, `R`'s bytes, the roots' stream, `H_msg`'s unused lane,
and each layer's encoding bytes and stream. The commands' proof reads it as data
(`SphData.Ok`), so no hash is evaluated there; `shData` is the signature's. -/
structure SphData where
  claim : Node.Claim
  cells : List E
  byte : ℕ → ℕ
  idx : ℕ
  arm : ℕ → ℕ
  r : List UInt8
  roots : List E
  junk1 : ℕ
  lbyte : ℕ → ℕ → ℕ
  lstream : ℕ → List E

/-- The facts the commands need of the data: bytes below `256`, the index spelled by bytes `35`
to `38`, windows below `SP_FORS_ARMS`, each layer's encoding a codeword. -/
structure SphData.Ok (D : SphData) : Prop where
  byte_lt : ∀ k, D.byte k < 256
  idx_eq : D.idx = (D.byte 35 * 65536 + D.byte 36 * 256 + D.byte 37) % 262144 * 256 + D.byte 38
  arm_lt : ∀ s, D.arm s < 32
  lbyte_lt : ∀ l g, D.lbyte l g < 256
  sum : ∀ l < Sphincs.layerCount, ∑ g ∈ Finset.range 18, digitSum4 (D.lbyte l g) = 142

/-- The index's pieces (`sp_index`). -/
def SphData.hx (D : SphData) : List ℕ :=
  [D.idx / 2 ^ 16 / 2 ^ 8, D.idx / 2 ^ 16, D.idx / 2 ^ 8, D.idx / 2 ^ 16 * 2 ^ 40 + D.idx / 2 ^ 8 % 2 ^ 8,
    D.idx / 2 ^ 8 * 2 ^ 40 + D.idx % 2 ^ 8]

/-- Digest cell `q`'s accumulator after the steps below `s` (`spTouch`), at the windows' values. -/
noncomputable def SphData.accUpTo (D : SphData) (q : ℕ) : ℕ → E
  | 0 => 0
  | s + 1 => D.accUpTo q s +
      if spTouch q s = true ∧ s < spTopStep then spWordN (spMdBits (s / 2) (s % 2) (D.arm s) q) else 0

/-- The third digest cell's accumulator after the top window: the layers' bytes and the top's. -/
noncomputable def SphData.accTop (D : SphData) : E :=
  D.accUpTo 2 spTopStep + word (D.byte 38) 0 * word (2 ^ 48) 0 + word (D.byte 37) 0 * word (2 ^ 40) 0 +
    word (D.byte 36) 0 * word (2 ^ 32) 0 + spWordN (D.byte 35 * 2 ^ 24)

/-- **The names' honest words** for the data `D`, the claim's pointer `p` and the byte table's
`bb`, over the memory `rd`: the hints' words, the range checks' witnesses, the byte table's reads,
the accumulators and `H_msg`'s cells they spell; the `KECCAK`s' written words that only tokens or
the free reader read are `0`. -/
noncomputable def sphHonest (rd : K → Option E) (D : SphData) (p bb : E) : SphName → E
  | .signer => p
  | .bb => bb
  | .c i => D.cells.getD i 0
  | .sk j => (digestCells D.claim).getD j 0
  | .hx j => eOfNat (D.hx.getD j 0)
  | .win v => gen ^ D.byte (38 - v)
  | .rcw v j => rcWords rd 255 (D.byte (38 - v)) j
  | .r0 => Prover.cellOfBytes D.r
  | .rt j => gen ^ (D.r.getD (16 + j) 0).toNat
  | .rcr j i => rcWords rd 255 (D.r.getD (16 + j) 0).toNat i
  | .rb j => word (D.r.getD (16 + j) 0).toNat 0
  | .d1c => D.cells.getD 2 0 + word (D.r.getD 16 0).toNat 0 + word (D.r.getD 17 0).toNat 0 * word 256 0
  | .d0 j => D.accUpTo j spTopStep
  | .d1 => D.accTop + word (D.byte 39) 0 * word (2 ^ 56) 0 + eOfNat D.junk1 * spWordN (yTower * 2 ^ 0)
  | .fw i => gen ^ D.arm i
  | .rcf i j => rcWords rd (spArms - 1) (D.arm i) j
  | .fh ch => eOfNat (D.arm (2 * ch + 1))
  | .root j => D.roots.getD j 0
  | .acc q s => if s < spTopStep then D.accUpTo q (s + 1) else D.accTop
  | .b l => word (D.byte (38 - l)) 0
  | .junk j => if j = 0 then gen ^ D.byte 39 else eOfNat D.junk1
  | .rcj j => rcWords rd 255 (D.byte 39) j
  | .unused => word (D.byte 39) 0
  | .ftk .. | .fk _ | .t _ | .tt .. => 0

/-- **The signature's data**: `H_msg`'s outputs, the index, the FORS windows and roots, each
layer's encoding digest and chain ends, as `sphincsHints` computes them. -/
noncomputable def shData (pk : Sphincs.PublicKeyFields) (m : HashSig.Message) (sig : Sphincs.SignatureFields) :
    SphData where
  claim := Node.LeanSphincsClaim.toClaim (pk.toPublicKey, m)
  cells := Node.LeanSphincsClaim.cells (pk.toPublicKey, m)
  byte := shByte pk m sig
  idx := (shIdx pk m sig).val
  arm := shArm pk m sig
  r := shR sig
  roots := Prover.packedStream ((shRoots pk m sig).flatMap (HashSig.littleEndianBytes 18))
  junk1 := shJunk1 pk m sig
  lbyte l g := if h : l < Sphincs.layerCount then shLByte pk m sig ⟨l, h⟩ g else 0
  lstream l := if h : l < Sphincs.layerCount then Prover.wotsStream (shEnds pk m sig ⟨l, h⟩) else []

/-! ## The digest's bytes and the index -/

section Facts

variable {pk : Sphincs.PublicKeyFields} {m : HashSig.Message} {sig : Sphincs.SignatureFields}

theorem shByte_lt (k : ℕ) : shByte pk m sig k < 256 := Nat.mod_lt _ (by norm_num)

/-- Byte `p` of a number's low `8 n` bits read as a bit vector. -/
theorem bv_byte (V : ℕ) {n p : ℕ} (hp : p < n) :
    ((BitVec.ofNat (8 * n) V).extractLsb' (8 * p) 8).toNat = V / 2 ^ (8 * p) % 256 := by
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have e : 2 ^ (8 * n) = 2 ^ (8 * p) * 2 ^ (8 * n - 8 * p) := by
    rw [← pow_add]; congr 1; omega
  rw [e, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega))]
  rfl

/-- Byte `p` of the message digest is byte `p` of the two outputs. -/
theorem sh_digestByte {p : ℕ} (hp : p < Sphincs.digestByteCount) :
    Sphincs.messageDigestByte (shDig pk m sig) p = shByte pk m sig p :=
  bv_byte _ hp

theorem sh_bigEndian3 (D : Sphincs.MessageDigest) : Sphincs.messageDigestBigEndian D 35 3 =
    256 * (256 * (256 * 0 + Sphincs.messageDigestByte D 35) + Sphincs.messageDigestByte D 36) +
      Sphincs.messageDigestByte D 37 := rfl

theorem sh_bigEndian1 (D : Sphincs.MessageDigest) : Sphincs.messageDigestBigEndian D 38 1 =
    256 * 0 + Sphincs.messageDigestByte D 38 := rfl

/-- **The index is spelled by the digest's bytes `35` to `38`.** -/
theorem sh_idx : (shIdx pk m sig).val =
    (shByte pk m sig 35 * 65536 + shByte pk m sig 36 * 256 + shByte pk m sig 37) % 262144 * 256 +
      shByte pk m sig 38 := by
  have h : (shIdx pk m sig).val = Sphincs.messageDigestBigEndian (shDig pk m sig) 35 3 % 2 ^ 18 * 2 ^ 8 +
      Sphincs.messageDigestBigEndian (shDig pk m sig) 38 1 % 2 ^ 8 := rfl
  rw [h, sh_bigEndian3, sh_bigEndian1, sh_digestByte (by decide), sh_digestByte (by decide),
    sh_digestByte (by decide), sh_digestByte (by decide)]
  have := shByte_lt (pk := pk) (m := m) (sig := sig) 38
  simp only [Nat.reducePow]
  omega

theorem shLeafN_lt (ch : ℕ) : shLeafN pk m sig ch < 2 ^ (2 * spHalf) := by
  unfold shLeafN
  split
  · exact (Sphincs.digestForsLeaves (shDig pk m sig) _).isLt
  · exact Nat.two_pow_pos _

theorem shArm_lt (s : ℕ) : shArm pk m sig s < 2 ^ spHalf := by
  unfold shArm
  split
  · exact Nat.mod_lt _ (Nat.two_pow_pos _)
  · exact Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact (shLeafN_lt _).trans_le (by decide))

/-- A pin: `a x^s + c`, the shifted word plus a value below `2^s`, without reduction. -/
theorem pin_eq {a c s : ℕ} (h1 : 2 ^ s * a < 2 ^ 64) (h2 : c < 2 ^ s) :
    eOfNat a * word (2 ^ s) 0 + word c 0 = eOfNat (a * 2 ^ s + c) := by
  rw [word_eOfNat, word_eOfNat, mul_comm, eOfNat_two_pow_mul h1, eOfNat_add_of_lt h2, Nat.mul_comm]

end Facts

/-! ## The accumulators -/

/-- `acc + v` as the compiler writes it, on an accumulator that is a name or zero. -/
theorem spAddC_eval {ρ : SphName → E} {a : Tm SphName} (ha : ∀ c, a = .const c → c = 0) (v : ℕ) :
    (spAddC a v).eval ρ = a.eval ρ + spWordN v := by
  unfold spAddC
  split
  · rename_i h; rw [h, spWordN_zero, add_zero]
  · split
    · rename_i c; rw [ha c rfl]; simp [Tm.eval]
    · rfl

theorem spAccBefore_const (q s : ℕ) : ∀ c, spAccBefore q s = .const c → c = 0 := by
  intro c h
  unfold spAccBefore at h
  split at h
  · cases h
  · cases h; rfl

section Acc

variable {read : K → Option E} {D : SphData} {p bb : E}

/-- **Cell `q`'s accumulator before step `s`** is the honest sum of the steps below `s`. -/
theorem sh_accBefore (q : ℕ) : ∀ s, s ≤ spTopStep →
    (spAccBefore q s).eval (sphHonest read D p bb) = D.accUpTo q s
  | 0, _ => rfl
  | s + 1, hs => by
    by_cases ht : spTouch q s = true
    · have e : spAccBefore q (s + 1) = .v (.acc q s) := by simp [spAccBefore, spPrevStep, ht]
      rw [e]
      simp only [Tm.eval, sphHonest, show s < spTopStep by omega, ↓reduceIte]
    · have e : spAccBefore q (s + 1) = spAccBefore q s := by simp [spAccBefore, spPrevStep, ht]
      rw [e, sh_accBefore q s (by omega)]
      simp [SphData.accUpTo, ht]

/-- **Step `s`'s accumulators** at its window's value. -/
theorem sh_accCmds {s : ℕ} (hs : s < spTopStep) :
    Cmd.SatList (Reader.freeOf read) (sphHonest read D p bb) (spAccCmds s (D.arm s)) := by
  apply satList_of_forall
  intro c hc
  simp only [spAccCmds, List.mem_filterMap, List.mem_range] at hc
  obtain ⟨q, -, hqc⟩ := hc
  split at hqc
  · rename_i ht
    cases hqc
    show (sphHonest read D p bb) (.acc q s) = _
    rw [spAddC_eval (spAccBefore_const q s), sh_accBefore q s hs.le]
    simp [sphHonest, hs, SphData.accUpTo, ht]
  · cases hqc

end Acc

/-! ## The layers sign -/

theorem getD_finRange_map {α : Type} {n : ℕ} (f : Fin n → α) (d : α) (c : Fin n) :
    ((List.finRange n).map f).getD c.val d = f c := by
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_finRange]
  rfl

section Signs

variable {pk : Sphincs.PublicKeyFields} {m : HashSig.Message} {sig : Sphincs.SignatureFields}

theorem sh_msgDigest : spMsgDigest pk sig m = shDig pk m sig := by
  simp only [spMsgDigest, Sphincs.Verification.messageDigest, Id.run_bind, sp_sequenceFin_id, Id.run_pure]
  rfl

theorem sh_index : spIndex pk sig m = shIdx pk m sig := by
  rw [spIndex, sh_msgDigest]
  rfl

theorem sh_forsPk : spForsPk pk sig m = shS pk m sig 0 := by
  have hr : (fun c : Sphincs.ForsTreeIndex => (shRoots pk m sig).getD c.val 0) = fun c =>
      Id.run (Sphincs.Verification.forsTreeRecover (m := Id) keccakF1600 pk.publicSeed (shIdx pk m sig) c
        (Sphincs.digestForsLeaves (shDig pk m sig) c) (sig.forsOpening c)) :=
    funext fun c => getD_finRange_map _ _ c
  unfold spForsPk
  rw [sh_index, sh_msgDigest]
  simp only [Sphincs.Verification.forsRecover, Id.run_bind, sp_sequenceFin_id]
  rw [shS, shForsKey, hr]
  rfl

/-- **A layer that signs encodes** its message as its encoding digest's digits. -/
theorem sh_encode {P : Sphincs.PublicParameter} {idx : Sphincs.Index} {l : Sphincs.Layer}
    {S : HashSig.Digest} (hs : spSigns P idx sig l S) :
    Id.run (Sphincs.Verification.encode (m := Id) keccakF1600 P l (Sphincs.treeOfIndex l idx)
      (Sphincs.leafOfIndex l idx) S (sig.layers l).counter) =
      some (Sphincs.TargetSum.base2bDigits (spEnc P idx sig l S)) := by
  simp only [Sphincs.Verification.encode, Id.run_bind, Id.run_pure]
  show Sphincs.TargetSum.decodeDigest (spEnc P idx sig l S) = _
  simp [Sphincs.TargetSum.decodeDigest, show Sphincs.TargetSum.Valid _ from hs]

/-- **A layer that signs reaches its root**: `sphincsLayer`'s root is `spUp`. -/
theorem sphincsLayer_root {P : Sphincs.PublicParameter} {idx : Sphincs.Index} {l : Sphincs.Layer}
    {S : HashSig.Digest} (hs : spSigns P idx sig l S) :
    (Prover.sphincsLayer P idx sig l S).2 = spUp P idx sig l S := by
  simp only [Prover.sphincsLayer, sh_encode hs, Option.getD_some, getD_finRange_map]
  rfl

theorem shS_succ {l : ℕ} (hl : l < Sphincs.layerCount) :
    shS pk m sig (l + 1) = (Prover.sphincsLayer pk.publicSeed (shIdx pk m sig) sig ⟨l, hl⟩ (shS pk m sig l)).2 := by
  simp only [shS, hl, ↓reduceDIte]

/-- **A verifying signature's three layers sign** what `sphincsHints` walks them on. -/
theorem sh_signs (hv : Id.run (Sphincs.Verification.verifyFields (m := Id) keccakF1600 pk m sig) = true)
    (l : Sphincs.Layer) : spSigns pk.publicSeed (shIdx pk m sig) sig l (shS pk m sig l.val) := by
  obtain ⟨h0, h1, h2, -⟩ := (sphincs_verifyFields_iff pk m sig).mp hv
  rw [sh_index, sh_forsPk] at h0 h1 h2
  have s1 : shS pk m sig 1 = spUp pk.publicSeed (shIdx pk m sig) sig 0 (shS pk m sig 0) := by
    rw [shS_succ (by decide), sphincsLayer_root (l := ⟨0, by decide⟩) h0]; rfl
  rw [← s1] at h1 h2
  have s2 : shS pk m sig 2 = spUp pk.publicSeed (shIdx pk m sig) sig 1 (shS pk m sig 1) := by
    rw [shS_succ (by decide), sphincsLayer_root (l := ⟨1, by decide⟩) h1]; rfl
  rw [← s2] at h2
  match l with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2

theorem shLByte_lt (l : Sphincs.Layer) (g : ℕ) : shLByte pk m sig l g < 256 := Nat.mod_lt _ (by norm_num)

/-- **A signing layer's bytes' digit sums add up to the target.** -/
theorem sh_layer_sum {l : Sphincs.Layer} (hs : spSigns pk.publicSeed (shIdx pk m sig) sig l (shS pk m sig l.val)) :
    ∑ g ∈ Finset.range 18, digitSum4 (shLByte pk m sig l g) = 142 := by
  unfold shLByte
  rw [← digitSum_bytes]
  exact hs

end Signs

/-! ## The commands hold of the honest words -/

/-- **A call of `sp_layer`** holds at the honest words of a signing layer. -/
theorem sl_call {read : K → Option E} {bt : ℕ → ℕ} (st : ℕ → E) {b : ℕ}
    (hm : ∀ i < 256, (read (addressOfIndex i)).isSome = true) (hb : b < 256)
    (hbt : ∀ g, bt g < 256) (hsum : ∑ g ∈ Finset.range 18, digitSum4 (bt g) = 142) (a0 a1 kc cell tok : E) :
    spLayerR (Reader.freeOf read) [a0, a1, kc, cell, tok, gen ^ b] [0, word b 0] :=
  ⟨slHonest read bt st b a0 a1 kc cell tok, rfl, sl_honest hm hb hbt hsum, rfl⟩

section Sat

variable {read : K → Option E} {D : SphData} {p bb : E}

theorem sh_prologue (hm : ∀ i < 256, (read (addressOfIndex i)).isSome = true) (hbb : ByteBits read bb)
    (hc : ClaimAt read p D.claim) (hD : D.Ok) :
    Cmd.SatList (Reader.freeOf read) (sphHonest read D p bb) spPrologue := by
  simp only [spPrologue, Cmd.satList_append, Cmd.satList_cons, Cmd.satList_unroll]
  have hr : ∀ j, (D.r.getD j 0).toNat < 256 := fun j => UInt8.toNat_lt _
  refine ⟨⟨⟨⟨⟨hc.1, hc.2, keccak_free rfl rfl (by simp), trivial⟩, fun v _ _ => ⟨?_, trivial⟩⟩,
    fun j _ _ => ⟨?_, trivial⟩⟩, byteBits_load hbb (hr 16), byteBits_load hbb (hr 17), rfl,
    keccak_free rfl rfl (by simp), keccak_free rfl rfl (by simp), trivial⟩, fun i _ _ => ⟨?_, trivial⟩⟩
  · have := hD.byte_lt (38 - v)
    exact rangeN_honest (rd := Reader.freeOf read) (n := 255) hm (by omega) (by decide) rfl rfl rfl rfl xBound_eq
  · have := hr (16 + j)
    exact rangeN_honest (rd := Reader.freeOf read) (n := 255) hm (by omega) (by decide) rfl rfl rfl rfl xBound_eq
  · have := hD.arm_lt i
    exact rangeN_honest (rd := Reader.freeOf read) (n := 31) hm (by omega) (by decide)
      rfl rfl rfl rfl spArmsBound_eq

/-- FORS tree `ch`'s low window, at its value. -/
theorem sh_low {ch : ℕ} (hch : ch < spTrees) :
    Cmd.SatList (Reader.freeOf read) (sphHonest read D p bb) (spForsLow ch (D.arm (2 * ch))) := by
  simp only [spForsLow, Cmd.satList_cons, Cmd.satList_append]
  refine ⟨⟨keccak_free rfl rfl (by simp), satList_of_forall fun c hc => ?_⟩,
    sh_accCmds (by unfold spTopStep; omega)⟩
  obtain ⟨z, -, rfl⟩ := List.mem_map.mp hc
  exact keccak_free rfl rfl (by simp)

/-- FORS tree `ch`'s high window, at its value: the high half pinned. -/
theorem sh_high {ch : ℕ} (hch : ch < spTrees) :
    Cmd.SatList (Reader.freeOf read) (sphHonest read D p bb) (spForsHigh ch (D.arm (2 * ch + 1))) := by
  simp only [spForsHigh, Cmd.satList_cons, Cmd.satList_append]
  refine ⟨satList_of_forall fun c hc => ?_, ?_, sh_accCmds (by unfold spTopStep; omega)⟩
  · obtain ⟨z, -, rfl⟩ := List.mem_map.mp hc
    split_ifs
    · exact keccak_free rfl rfl (by simp)
    · exact keccak_free rfl rfl (by simp)
  · show eOfNat (D.arm (2 * ch + 1)) = word (D.arm (2 * ch + 1)) 0
    rw [word_eOfNat]

/-- The FORS trees. -/
theorem sh_trees (hD : D.Ok) :
    Cmd.SatList (Reader.freeOf read) (sphHonest read D p bb) (unroll 0 spTrees spForsTree) := by
  rw [Cmd.satList_unroll]
  intro ch _ hch
  have h1 := hD.arm_lt (2 * ch)
  have h2 := hD.arm_lt (2 * ch + 1)
  refine ⟨(Cmd.satArms_iff 0 _).mpr ⟨D.arm (2 * ch), by simpa using h1,
    by rw [Nat.zero_add]; exact gen_pow_eq_ofK _, by simpa using sh_low hch⟩,
    (Cmd.satArms_iff 0 _).mpr ⟨D.arm (2 * ch + 1), by simpa using h2,
    by rw [Nat.zero_add]; exact gen_pow_eq_ofK _, by simpa using sh_high hch⟩, trivial⟩

/-- The FORS key's rows. -/
theorem sh_forsKey : Cmd.SatList (Reader.freeOf read) (sphHonest read D p bb) spForsKey := by
  simp only [spForsKey, Cmd.satList_cons, Cmd.satList_append]
  refine ⟨⟨keccak_free rfl rfl (by simp), satList_of_forall fun c hc => ?_⟩, keccak_free rfl rfl (by simp),
    trivial⟩
  obtain ⟨b, -, rfl⟩ := List.mem_map.mp hc
  exact keccak_free rfl (by simp) (by simp)

/-- The index's pieces and their bytes. -/
theorem sh_idx_bytes (hD : D.Ok) :
    D.idx % 256 = D.byte 38 ∧ D.idx / 256 % 256 = D.byte 37 ∧ D.idx / 65536 % 256 = D.byte 36 ∧
      D.idx / 65536 / 256 = D.byte 35 % 4 ∧ D.idx / 256 < 262144 ∧ D.idx / 65536 < 1024 := by
  have h := hD.idx_eq
  have b35 := hD.byte_lt 35
  have b36 := hD.byte_lt 36
  have b37 := hD.byte_lt 37
  have b38 := hD.byte_lt 38
  omega

theorem sph_hx (rd : K → Option E) (D : SphData) (p bb : E) (j : ℕ) :
    sphHonest rd D p bb (.hx j) = eOfNat (D.hx.getD j 0) := rfl

theorem sph_b (rd : K → Option E) (D : SphData) (p bb : E) (l : ℕ) :
    sphHonest rd D p bb (.b l) = word (D.byte (38 - l)) 0 := rfl

/-- A pin by `x^8`: `a x^8 + c`, `c` a byte. -/
theorem pin_eq8 {a c : ℕ} (h1 : 256 * a < 2 ^ 64) (h2 : c < 256) :
    eOfNat a * word 256 0 + word c 0 = eOfNat (a * 256 + c) := by
  have e : (256 : ℕ) = 2 ^ 8 := rfl
  rw [e] at h1 h2 ⊢
  exact pin_eq h1 h2

/-- The hypertree's layers: each call at its layer's words, each piece of the index pinned. -/
theorem sh_layers (hm : ∀ i < 256, (read (addressOfIndex i)).isSome = true) (hD : D.Ok) :
    Cmd.SatList (Reader.freeOf read) (sphHonest read D p bb) spLayers := by
  obtain ⟨e38, e37, e36, -, h18, h10⟩ := sh_idx_bytes hD
  have b36 := hD.byte_lt 36
  have b37 := hD.byte_lt 37
  have b38 := hD.byte_lt 38
  have hc := fun (l : ℕ) (hl : l < Sphincs.layerCount) => sl_call (read := read) (bt := D.lbyte l)
    (b := D.byte (38 - l)) (fun k => (D.lstream l).getD k 0) hm (hD.byte_lt _) (hD.lbyte_lt l) (hD.sum l hl)
  simp only [spLayers, Cmd.satList_cons]
  refine ⟨hc 0 (by decide) _ _ _ _ _, ?_, hc 1 (by decide) _ _ _ _ _, ?_, ?_, hc 2 (by decide) _ _ _ _ _, ?_,
    trivial⟩ <;>
    simp only [Cmd.Sat, Tm.eval, sph_hx, sph_b, SphData.hx, List.getD_cons_succ, List.getD_cons_zero,
      Nat.sub_zero, Nat.reduceSub]
  · rw [pin_eq (by simp only [Nat.reducePow]; omega) (by simp only [Nat.reducePow]; omega)]
    simp only [Nat.reducePow, e38]
  · rw [pin_eq (by simp only [Nat.reducePow]; omega) (by simp only [Nat.reducePow]; omega)]
    simp only [Nat.reducePow, e37]
  · rw [pin_eq8 (by simp only [Nat.reducePow] at h10 ⊢; omega) b37]
    congr 1
    simp only [Nat.reducePow] at e37 ⊢
    omega
  · rw [pin_eq8 (by simp only [Nat.reducePow] at h10 ⊢; omega) b36]
    congr 1
    simp only [Nat.reducePow] at e36 ⊢
    omega

/-- The top window's arm at the tree index's first byte. -/
theorem sh_top (hD : D.Ok) : Cmd.SatList (Reader.freeOf read) (sphHonest read D p bb) spTop := by
  obtain ⟨-, -, -, e35, -, -⟩ := sh_idx_bytes hD
  refine ⟨(Cmd.satArms_iff 0 _).mpr ⟨D.byte 35, by simpa using hD.byte_lt 35,
    by rw [Nat.zero_add]; exact gen_pow_eq_ofK _, ?_⟩, trivial⟩
  simp only [List.getElem_map, List.getElem_range, spTopArm, Cmd.satList_cons]
  refine ⟨keccak_free rfl rfl (by simp), keccak_free rfl rfl (by simp), ?_, ?_, trivial⟩
  · show eOfNat (D.idx / 2 ^ 16 / 2 ^ 8) = word (D.byte 35 % 4) 0
    rw [word_eOfNat]
    simp only [Nat.reducePow, e35]
  · show (sphHonest read D p bb) (.acc 2 spTopStep) = _
    rw [spAddC_eval (fun c h => by simp [spTopAcc] at h)]
    simp only [spTopAcc, Tm.eval, sh_accBefore 2 spTopStep le_rfl]
    simp [sphHonest, SphData.accTop]

/-- The digest: `H_msg`'s unused byte and lane, and its cells what the windows spell. -/
theorem sh_digest (hm : ∀ i < 256, (read (addressOfIndex i)).isSome = true) (hbb : ByteBits read bb)
    (hD : D.Ok) : Cmd.SatList (Reader.freeOf read) (sphHonest read D p bb) spDigest := by
  have h39 := hD.byte_lt 39
  refine ⟨rangeN_honest (rd := Reader.freeOf read) (n := 255) hm (by omega) (by decide) rfl rfl rfl rfl xBound_eq,
    byteBits_load hbb h39, ⟨eOfNat_isInK _, ?_⟩, (sh_accBefore 0 spTopStep le_rfl).symm,
    (sh_accBefore 1 spTopStep le_rfl).symm, ?_, trivial⟩
  · show IsInK (word (D.byte 39) 0)
    rw [word_eOfNat]
    exact eOfNat_isInK _
  · show D.accTop + word (D.byte 39) 0 * word (2 ^ 56) 0 + eOfNat D.junk1 * spWordN (yTower * 2 ^ 0) =
      (sphHonest read D p bb) (.acc 2 spTopStep) + word (D.byte 39) 0 * word (2 ^ 56) 0 +
        eOfNat D.junk1 * spWordN (yTower * 2 ^ 0)
    simp only [sphHonest, lt_irrefl, ↓reduceIte]

/-- **`verify_lean_sphincs`'s commands hold of the honest words** of data `D` with its facts, on the
free reader of a memory holding its first `256` words, the byte table at `bb` and `D`'s claim at
`p`; each call of `sp_layer` by its layer's honest words (`sl_call`). -/
theorem sphincsRef_honest_of (hm : ∀ i < 256, (read (addressOfIndex i)).isSome = true) (hbb : ByteBits read bb)
    (hc : ClaimAt read p D.claim) (hD : D.Ok) :
    Cmd.SatList (Reader.freeOf read) (sphHonest read D p bb) sphincsRef := by
  simp only [sphincsRef, Cmd.satList_append]
  exact ⟨⟨⟨⟨⟨sh_prologue hm hbb hc hD, sh_trees hD⟩, sh_forsKey⟩, sh_layers hm hD⟩, sh_top hD⟩,
    sh_digest hm hbb hD⟩

end Sat

/-! ## The signature's data -/

section Data

variable {pk : Sphincs.PublicKeyFields} {m : HashSig.Message} {sig : Sphincs.SignatureFields}

/-- **A verifying signature's data has the facts.** -/
theorem shData_ok (hv : Id.run (Sphincs.Verification.verifyFields (m := Id) keccakF1600 pk m sig) = true) :
    (shData pk m sig).Ok where
  byte_lt k := shByte_lt k
  idx_eq := sh_idx
  arm_lt s := shArm_lt s
  lbyte_lt l g := by
    show (if h : l < Sphincs.layerCount then shLByte pk m sig ⟨l, h⟩ g else 0) < 256
    split
    · exact shLByte_lt _ _
    · norm_num
  sum l hl := by
    show ∑ g ∈ Finset.range 18, digitSum4 (if h : l < Sphincs.layerCount then shLByte pk m sig ⟨l, h⟩ g else 0) = 142
    simp only [hl, ↓reduceDIte]
    exact sh_layer_sum (sh_signs hv ⟨l, hl⟩)

/-- **`verify_lean_sphincs`'s commands hold of the honest words** on the free reader of a memory
holding its first `256` words, the byte table at `bb` and the claim of `(pk, m)` at `p`, when `sig`
verifies `m` under `pk`. -/
theorem sphincsRef_honest {read : K → Option E} {p bb : E}
    (hm : ∀ i < 256, (read (addressOfIndex i)).isSome = true) (hbb : ByteBits read bb)
    (hc : ClaimAt read p (Node.LeanSphincsClaim.toClaim (pk.toPublicKey, m)))
    (hv : Id.run (Sphincs.Verification.verifyFields (m := Id) keccakF1600 pk m sig) = true) :
    Cmd.SatList (Reader.freeOf read) (sphHonest read (shData pk m sig) p bb) sphincsRef :=
  sphincsRef_honest_of hm hbb hc (shData_ok hv)

end Data


/-! ## The statement's witness pushes -/

/-- The streams of a leanSPHINCS signature's `KeccakFree` hints, which no witness hint pops. -/
def spFreeStreams : List String := ["sp_ctr", "wots_chain", "sp_sib", "sp_fors"]

/-- A witness push: none of a `KeccakFree` hint's. -/
def spKeep (p : String × Prover.Entry) : Bool := !spFreeStreams.contains p.1

/-- **A leanSPHINCS signature's witness pushes**: its hints but the `KeccakFree` values. -/
def sphincsWitness (pk : Sphincs.PublicKeyFields) (m : HashSig.Message) (sig : Sphincs.SignatureFields) :
    List (String × Prover.Entry) :=
  (Prover.sphincsHints pk m sig).filter spKeep

/-- **Layer `l`'s entries**: its stream and its digit groups. -/
noncomputable def spLayerWit (pk : Sphincs.PublicKeyFields) (m : HashSig.Message) (sig : Sphincs.SignatureFields)
    (l : ℕ) : List Pop :=
  [("sp_stream", (shData pk m sig).lstream l),
    ("sp_digits", (List.range 18).map fun g => gen ^ (shData pk m sig).lbyte l g)]

/-- The entries before the roots', as `sphincsHints` pushes them: the claim's cells, the index's
pieces and bytes, `R`, the FORS windows and high halves. -/
noncomputable def spPrePops (pk : Sphincs.PublicKeyFields) (m : HashSig.Message) (sig : Sphincs.SignatureFields) :
    List Pop :=
  [("sp_claim", Node.LeanSphincsClaim.cells (pk.toPublicKey, m)),
    ("sp_index", List.map Prover.lowWord [(shIdx pk m sig).val / 2 ^ 16 / 2 ^ 8, (shIdx pk m sig).val / 2 ^ 16,
      (shIdx pk m sig).val / 2 ^ 8, (shIdx pk m sig).val / 2 ^ 16 * 2 ^ 40 + (shIdx pk m sig).val / 2 ^ 8 % 2 ^ 8,
      (shIdx pk m sig).val / 2 ^ 8 * 2 ^ 40 + (shIdx pk m sig).val % 2 ^ 8]),
    ("sp_index_windows", List.map (fun b => Prover.count (shByte pk m sig b)) [38, 37, 36, 35]),
    ("sp_rand", [Prover.cellOfBytes (HashSig.littleEndianBytes 18 sig.randomizer)]),
    ("sp_rand_tail", [Prover.count ((HashSig.littleEndianBytes 18 sig.randomizer).getD 16 0).toNat,
      Prover.count ((HashSig.littleEndianBytes 18 sig.randomizer).getD 17 0).toNat]),
    ("sp_fors_windows", List.map (fun i => gen ^ shArm pk m sig i) (List.range (2 * Sphincs.forsTreeCount))),
    ("sp_fors_index", List.map (fun c => eOfNat (shArm pk m sig (2 * c + 1))) (List.range Sphincs.forsTreeCount))]

/-- The roots' entry. -/
noncomputable def spRootsPop (pk : Sphincs.PublicKeyFields) (m : HashSig.Message) (sig : Sphincs.SignatureFields) :
    Pop := ("sp_roots", List.map (fun j => (shData pk m sig).roots.getD j 0) (List.range spRoots))

/-- `H_msg`'s unused words' entry. -/
noncomputable def spJunkPop (pk : Sphincs.PublicKeyFields) (m : HashSig.Message) (sig : Sphincs.SignatureFields) :
    Pop := ("sp_junk", [Prover.count (shByte pk m sig 39), Prover.lowWord (shJunk1 pk m sig)])

/-- **The check's witness entries**: as the guest pops them, the layers' between the roots' and `sp_junk`. -/
noncomputable def spWitPops (pk : Sphincs.PublicKeyFields) (m : HashSig.Message) (sig : Sphincs.SignatureFields) :
    List Pop :=
  spPrePops pk m sig ++ (spRootsPop pk m sig :: (spLayerWit pk m sig 0 ++ (spLayerWit pk m sig 1 ++
    (spLayerWit pk m sig 2 ++ [spJunkPop pk m sig]))))

section Witness

variable {pk : Sphincs.PublicKeyFields} {m : HashSig.Message} {sig : Sphincs.SignatureFields}

theorem finRange_map_val (n : ℕ) : (List.finRange n).map Fin.val = List.range n :=
  List.ext_getElem (by simp) fun i _ _ => by simp

theorem finRange_map_of_val {α : Type} (n : ℕ) (f : ℕ → α) :
    (List.finRange n).map (fun c => f c.val) = (List.range n).map f := by
  rw [← finRange_map_val, List.map_map]
  rfl

theorem range_double_map {α : Type} (f : ℕ → α) : ∀ n,
    (List.range (2 * n)).map f = (List.range n).flatMap fun c => [f (2 * c), f (2 * c + 1)]
  | 0 => rfl
  | n + 1 => by
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, List.range_succ, List.range_succ, List.map_append,
      List.map_append, range_double_map f n, List.range_succ, List.flatMap_append]
    simp [List.append_assoc]

theorem range_map_getD {α : Type} (l : List α) (d : α) : (List.range l.length).map (fun j => l.getD j d) = l :=
  List.ext_getElem (by simp) fun i _ h2 => by
    rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2,
      Option.getD_some]

theorem shLeafN_val (c : Sphincs.ForsTreeIndex) :
    shLeafN pk m sig c.val = (Sphincs.digestForsLeaves (shDig pk m sig) c).val := by
  simp [shLeafN, c.isLt]

/-- The FORS windows, as `sphincsHints` pushes them. -/
theorem sh_fw : (List.range (2 * Sphincs.forsTreeCount)).map (fun i => gen ^ shArm pk m sig i) =
    (List.finRange Sphincs.forsTreeCount).flatMap fun c =>
      [Prover.count ((Sphincs.digestForsLeaves (shDig pk m sig) c).val % 2 ^ (Sphincs.forsTreeHeight / 2)),
        Prover.count ((Sphincs.digestForsLeaves (shDig pk m sig) c).val / 2 ^ (Sphincs.forsTreeHeight / 2))] := by
  rw [range_double_map, ← finRange_map_val, List.flatMap_map]
  refine List.flatMap_congr fun c _ => ?_
  simp only [shArm, show 2 * c.val % 2 = 0 by omega, show (2 * c.val + 1) % 2 = 1 by omega, one_ne_zero,
    ↓reduceIte, show 2 * c.val / 2 = c.val by omega, show (2 * c.val + 1) / 2 = c.val by omega]
  rw [shLeafN_val]
  rfl

/-- The FORS trees' high halves, as `sphincsHints` pushes them. -/
theorem sh_fh : (List.range Sphincs.forsTreeCount).map (fun c => eOfNat (shArm pk m sig (2 * c + 1))) =
    (List.finRange Sphincs.forsTreeCount).map fun c =>
      Prover.lowWord ((Sphincs.digestForsLeaves (shDig pk m sig) c).val / 2 ^ (Sphincs.forsTreeHeight / 2)) := by
  rw [← finRange_map_of_val]
  refine List.map_congr_left fun c _ => ?_
  simp only [shArm, show (2 * c.val + 1) % 2 = 1 by omega, one_ne_zero, ↓reduceIte,
    show (2 * c.val + 1) / 2 = c.val by omega]
  rw [shLeafN_val]
  rfl

/-- The roots' stream, as `sphincsHints` pushes it. -/
theorem sh_roots : (List.range spRoots).map (fun j => (shData pk m sig).roots.getD j 0) = (shData pk m sig).roots := by
  have hl : (shData pk m sig).roots.length = spRoots := by
    show (Prover.packedStream ((shRoots pk m sig).flatMap (HashSig.littleEndianBytes 18))).length = _
    have h504 : ((shRoots pk m sig).flatMap (HashSig.littleEndianBytes 18)).length = 504 :=
      (length_flatMap_le18 _).trans (congrArg (18 * ·)
        (show (shRoots pk m sig).length = 28 from (List.length_map _).trans List.length_finRange))
    rw [Prover.packedStream, List.length_map, List.length_range, h504]
    rfl
  conv_rhs => rw [← range_map_getD (shData pk m sig).roots 0]
  rw [hl]


/-- A push of a `KeccakFree` stream is no witness push. -/
theorem filter_free {l : List (String × Prover.Entry)} (h : ∀ p ∈ l, spFreeStreams.contains p.1 = true) :
    l.filter spKeep = [] :=
  List.filter_eq_nil_iff.mpr fun p hp => by rw [spKeep, h p hp]; decide


/-- Moving an entry of its own stream past others keeps the streams. -/
theorem sameStreams_move {P Q : List Pop} {a : Pop} (h : ∀ q ∈ Q, q.1 ≠ a.1) :
    SameStreams (P ++ (Q ++ [a])) (P ++ (a :: Q)) := by
  refine .of_filter fun s => ?_
  simp only [List.filter_append, List.filter_cons, List.filter_nil]
  by_cases hs : a.1 = s
  · have hq : Q.filter (·.1 == s) = [] :=
      List.filter_eq_nil_iff.mpr fun q hq => by simpa [hs] using h q hq
    simp [hq, hs]
  · simp [hs]


theorem shByte_def (k : ℕ) : shByte pk m sig k = Sphincs.digestValue (shOut pk m sig) / 2 ^ (8 * k) % 256 := rfl

theorem shJunk1_def : shJunk1 pk m sig = Sphincs.digestValue (shOut pk m sig) / 2 ^ (8 * 40) % 2 ^ 64 := rfl

/-- The walk up the layers' pushes, three layers. -/
theorem sh_walk : ((List.finRange Sphincs.layerCount).foldl (fun (acc : List (String × Prover.Entry) × HashSig.Digest)
      layer => (acc.1 ++ (Prover.sphincsLayer pk.publicSeed (shIdx pk m sig) sig layer acc.2).1,
        (Prover.sphincsLayer pk.publicSeed (shIdx pk m sig) sig layer acc.2).2)) ([], shForsKey pk m sig)).1 =
    (((Prover.sphincsLayer pk.publicSeed (shIdx pk m sig) sig ⟨0, by decide⟩ (shS pk m sig 0)).1 ++
      (Prover.sphincsLayer pk.publicSeed (shIdx pk m sig) sig ⟨1, by decide⟩ (shS pk m sig 1)).1) ++
      (Prover.sphincsLayer pk.publicSeed (shIdx pk m sig) sig ⟨2, by decide⟩ (shS pk m sig 2)).1) := rfl

/-- **A signing layer's witness pushes**: its stream and its encoding's digit groups. -/
theorem filter_layer {P : Sphincs.PublicParameter} {idx : Sphincs.Index} {l : Sphincs.Layer} {S : HashSig.Digest}
    (hs : spSigns P idx sig l S) :
    (Prover.sphincsLayer P idx sig l S).1.filter spKeep =
      [("sp_stream", Prover.wotsStream (layerEnds P idx sig l S)),
        ("sp_digits", (Prover.digitHints Prover.digitGroup ((List.finRange Sphincs.chainCount).map fun i ↦
          (HashSig.digestDigits (spEnc P idx sig l S) i : HashSig.WinternitzDigit).val)).flatten)] := by
  unfold Prover.sphincsLayer layerEnds
  simp only [sh_encode hs, Option.getD_some, List.filter_append]
  rw [filter_free (l := List.map _ _) (by simp [spFreeStreams]),
    filter_free (l := List.map _ _) (by simp [spFreeStreams])]
  rfl

theorem sh_roots' : Prover.packedStream ((shRoots pk m sig).flatMap (HashSig.littleEndianBytes 18)) =
    (List.range spRoots).map (fun j => (shData pk m sig).roots.getD j 0) := sh_roots.symm

theorem sh_forsKey_eq : Id.run (Sphincs.Verification.forsPublicKey (m := Id) keccakF1600 pk.publicSeed (shIdx pk m sig)
    fun c => (shRoots pk m sig).getD c.val 0) = shForsKey pk m sig := rfl

/-- **A signing layer's witness pushes**, as `spLayerWit` gives them. -/
theorem filter_layerW {l : ℕ} (hl : l < Sphincs.layerCount)
    (hs : spSigns pk.publicSeed (shIdx pk m sig) sig ⟨l, hl⟩ (shS pk m sig l)) :
    (Prover.sphincsLayer pk.publicSeed (shIdx pk m sig) sig ⟨l, hl⟩ (shS pk m sig l)).1.filter spKeep =
      spLayerWit pk m sig l := by
  rw [filter_layer hs]
  have e1 : (shData pk m sig).lstream l = Prover.wotsStream (shEnds pk m sig ⟨l, hl⟩) := by
    show (if h : l < Sphincs.layerCount then _ else _) = _
    simp only [hl, ↓reduceDIte]
  have e2 : ∀ g, (shData pk m sig).lbyte l g = shLByte pk m sig ⟨l, hl⟩ g := fun g => by
    show (if h : l < Sphincs.layerCount then _ else _) = _
    simp only [hl, ↓reduceDIte]
  simp only [spLayerWit, e1, e2, shLByte, shEncD]
  exact congrArg₂ (fun a b => [("sp_stream", a), ("sp_digits", b)]) rfl (digits_groups (n := Sphincs.chainCount) rfl _).symm

/-- **`sphincsHints`' witness pushes**, computed: the honest entries, `sp_junk` before the roots'. -/
theorem sph_witness (hv : Id.run (Sphincs.Verification.verifyFields (m := Id) keccakF1600 pk m sig) = true) :
    sphincsWitness pk m sig = spPrePops pk m sig ++ (spJunkPop pk m sig :: spRootsPop pk m sig ::
      (spLayerWit pk m sig 0 ++ (spLayerWit pk m sig 1 ++ spLayerWit pk m sig 2))) := by
  unfold sphincsWitness
  simp only [Prover.sphincsHints]
  generalize hO : (fun call : Sphincs.DigestCall => Id.run (Sphincs.Verification.messageDigestCall (m := Id)
    keccakF1600 sig.randomizer pk.publicSeed pk.root m call)) = O
  have hO' : shOut pk m sig = O := hO
  rw [← hO', show Sphincs.truncateMessageDigest (shOut pk m sig) = shDig pk m sig from rfl,
    show Sphincs.digestIndex (shDig pk m sig) = shIdx pk m sig from rfl]
  simp only [← shByte_def, ← shJunk1_def]
  rw [show (List.finRange Sphincs.forsTreeCount).map (fun c => Id.run (Sphincs.Verification.forsTreeRecover (m := Id)
      keccakF1600 pk.publicSeed (shIdx pk m sig) c (Sphincs.digestForsLeaves (shDig pk m sig) c) (sig.forsOpening c))) =
      shRoots pk m sig from rfl]
  simp only [sh_forsKey_eq, sh_walk, List.filter_append,
    filter_layerW (l := 0) (by decide) (sh_signs hv ⟨0, by decide⟩),
    filter_layerW (l := 1) (by decide) (sh_signs hv ⟨1, by decide⟩),
    filter_layerW (l := 2) (by decide) (sh_signs hv ⟨2, by decide⟩)]
  rw [filter_free (l := List.flatMap _ _) (fun p hp => by
      obtain ⟨c, -, hc⟩ := List.mem_flatMap.mp hp
      rcases List.mem_cons.mp hc with rfl | hz
      · rfl
      · obtain ⟨z, -, rfl⟩ := List.mem_map.mp hz; rfl)]
  simp (config := { decide := true }) only [List.filter_cons, List.filter_nil, spKeep, spFreeStreams,
    List.contains_cons, List.contains_nil, ↓reduceIte]
  simp only [← sh_fw, ← sh_fh, sh_roots', List.nil_append, List.cons_append, List.append_assoc]
  rfl

/-- **The honest words pop `sphincsHints`' witness pushes, stream by stream**: the check's witness
entries and the signature's witness pushes differ only in where `sp_junk` stands. -/
theorem sph_witSameStreams (hv : Id.run (Sphincs.Verification.verifyFields (m := Id) keccakF1600 pk m sig) = true) :
    SameStreams (spWitPops pk m sig) (sphincsWitness pk m sig) := by
  rw [sph_witness hv, spWitPops]
  have e := sameStreams_move (P := spPrePops pk m sig)
    (Q := spRootsPop pk m sig :: (spLayerWit pk m sig 0 ++ (spLayerWit pk m sig 1 ++ spLayerWit pk m sig 2)))
    (a := spJunkPop pk m sig) (by
      intro q hq he
      have hm := List.mem_map_of_mem (f := Prod.fst) hq
      rw [show (_ : List Pop).map Prod.fst = ["sp_roots", "sp_stream", "sp_digits", "sp_stream", "sp_digits",
        "sp_stream", "sp_digits"] from rfl, he] at hm
      simp [spJunkPop] at hm)
  simpa only [List.cons_append, List.append_assoc] using e

/-! ## The hinted values -/

/-- **Layer `l`'s entries**, as `sp_layer` pops them: its counter's hinted value, its stream and
digit groups, then its chains' and its eight siblings' hinted values. -/
noncomputable def spLayerPops (pk : Sphincs.PublicKeyFields) (m : HashSig.Message) (sig : Sphincs.SignatureFields)
    (l : ℕ) : List Pop :=
  ("sp_ctr", []) :: spLayerWit pk m sig l ++ List.replicate 72 ("wots_chain", []) ++ List.replicate 8 ("sp_sib", [])

/-- **The check's entries**, as the guest pops them: the witness entries, the FORS secrets' and paths'
hinted values after the roots', the layers', the top layer's last two siblings' hinted values, then
`sp_junk`. -/
noncomputable def spSegPops (pk : Sphincs.PublicKeyFields) (m : HashSig.Message) (sig : Sphincs.SignatureFields) :
    List Pop :=
  spPrePops pk m sig ++ (spRootsPop pk m sig :: (List.replicate (spTrees * (Sphincs.forsTreeHeight + 1)) ("sp_fors", []) ++
    (spLayerPops pk m sig 0 ++ (spLayerPops pk m sig 1 ++ (spLayerPops pk m sig 2 ++
      (List.replicate 2 ("sp_sib", []) ++ [spJunkPop pk m sig]))))))

/-- A layer's streams, in turn: its counter, stream, digit groups, chains and siblings. -/
def spLayerNames (l : Sphincs.Layer) : List String :=
  ["sp_ctr", "sp_stream", "sp_digits"] ++ List.replicate 72 "wots_chain" ++
    List.replicate (Sphincs.layerHeight l) "sp_sib"

/-- The hinted values' streams of a signature's hints, in turn. -/
def spFreeNames : List String :=
  List.replicate (spTrees * (Sphincs.forsTreeHeight + 1)) "sp_fors" ++
    (List.finRange Sphincs.layerCount).flatMap fun l => (spLayerNames l).filter spFreeStreams.contains

theorem layer_names (P : HashSig.PublicParameter) (idx : Sphincs.Index) (l : Sphincs.Layer) (S : HashSig.Digest) :
    (Prover.sphincsLayer P idx sig l S).1.map Prod.fst = spLayerNames l := by
  unfold Prover.sphincsLayer spLayerNames
  simp only [List.map_append, List.map_cons, List.map_map, Function.comp_def, List.map_const',
    List.length_finRange, List.cons_append, List.nil_append]
  rfl

/-- The pushes' streams along the layers' fold. -/
theorem foldl_names {γ : Type} (g : Sphincs.Layer → γ → List (String × Prover.Entry) × γ)
    (N : Sphincs.Layer → List String) (hg : ∀ l c, (g l c).1.map Prod.fst = N l) :
    ∀ (ls : List Sphincs.Layer) (acc : List (String × Prover.Entry) × γ),
      (ls.foldl (fun acc b => ((acc.1 ++ (g b acc.2).1), (g b acc.2).2)) acc).1.map Prod.fst =
        acc.1.map Prod.fst ++ ls.flatMap N
  | [], _ => by simp
  | l :: ls, acc => by
    rw [List.foldl_cons, foldl_names g N hg ls, List.map_append, hg, List.flatMap_cons, List.append_assoc]

/-- The pushes' streams along the layers' walk. -/
theorem layers_names (P : HashSig.PublicParameter) (idx : Sphincs.Index) :
    ∀ (ls : List Sphincs.Layer) (acc : List (String × Prover.Entry) × HashSig.Digest),
      (ls.foldl (fun acc b => ((acc.1 ++ (Prover.sphincsLayer P idx sig b acc.2).1),
        (Prover.sphincsLayer P idx sig b acc.2).2)) acc).1.map Prod.fst =
        acc.1.map Prod.fst ++ ls.flatMap spLayerNames :=
  foldl_names _ _ fun l c => layer_names P idx l c

/-- A push of a hinted value's stream is two cells. -/
theorem sph_free_length {q : String × Prover.Entry} (hq : q ∈ Prover.sphincsHints pk m sig)
    (hf : spFreeStreams.contains q.1 = true) : q.2.length = 2 := by
  have hl : ∀ (pS : HashSig.PublicParameter) (idx : Sphincs.Index) (l : Sphincs.Layer) (d : HashSig.Digest),
      ∀ q ∈ (Prover.sphincsLayer pS idx sig l d).1, spFreeStreams.contains q.1 = true → q.2.length = 2 := by
    intro pS idx l d q hq hf
    unfold Prover.sphincsLayer at hq
    dsimp only at hq
    simp only [List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hq
    rcases hq with ((rfl | rfl | rfl) | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩
    · simp [Prover.cellsOfBytes, HashSig.bigEndianBytes]
    · simp (config := { decide := true }) only [spFreeStreams, List.contains_cons, List.contains_nil] at hf
    · simp (config := { decide := true }) only [spFreeStreams, List.contains_cons, List.contains_nil] at hf
    · exact valueCells_length _
    · exact valueCells_length _
  have hw : ∀ {γ : Type} (g : Sphincs.Layer → γ → List (String × Prover.Entry) × γ),
      (∀ l c, ∀ q ∈ (g l c).1, spFreeStreams.contains q.1 = true → q.2.length = 2) →
      ∀ (ls : List Sphincs.Layer) (acc : List (String × Prover.Entry) × γ),
      (∀ q ∈ acc.1, spFreeStreams.contains q.1 = true → q.2.length = 2) →
      ∀ q ∈ (ls.foldl (fun acc b => ((acc.1 ++ (g b acc.2).1), (g b acc.2).2)) acc).1,
        spFreeStreams.contains q.1 = true → q.2.length = 2 := by
    intro γ g hg ls
    induction ls with
    | nil => exact fun _ h => h
    | cons l ls ih =>
      intro acc h
      refine ih _ fun q hq => ?_
      rcases List.mem_append.mp hq with hq | hq
      · exact h q hq
      · exact hg _ _ q hq
  unfold Prover.sphincsHints at hq
  dsimp only at hq
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with (((rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hq) | rfl) | hq
  all_goals try (simp (config := { decide := true }) only [spFreeStreams, List.contains_cons, List.contains_nil] at hf; done)
  · obtain ⟨_, -, hq⟩ := List.mem_flatMap.mp hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact valueCells_length _
    · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hq
      exact valueCells_length _
  · exact hw _ (fun l c => hl _ _ l c) _ _ (fun _ h => by cases h) q hq hf

/-- **The hinted values' streams**, in turn. -/
theorem sph_freeNames :
    ((Prover.sphincsHints pk m sig).map Prod.fst).filter spFreeStreams.contains = spFreeNames := by
  unfold Prover.sphincsHints
  dsimp only
  simp only [List.map_append, List.map_cons, List.map_nil]
  -- `erw`: the unfolded hints' values are typed up to unfolding `Sphincs.Digest`.
  erw [layers_names]
  simp only [List.map_nil, List.nil_append, List.map_flatMap, List.map_cons, List.map_map, Function.comp_def,
    List.map_const', List.length_finRange]
  decide +kernel

/-- Which streams the check's entries take are the hinted values'. -/
theorem spFree_lits :
    spFreeStreams.contains "sp_fors" = true ∧ spFreeStreams.contains "sp_ctr" = true ∧
      spFreeStreams.contains "wots_chain" = true ∧ spFreeStreams.contains "sp_sib" = true ∧
      spFreeStreams.contains "sp_claim" = false ∧ spFreeStreams.contains "sp_index" = false ∧
      spFreeStreams.contains "sp_index_windows" = false ∧ spFreeStreams.contains "sp_rand" = false ∧
      spFreeStreams.contains "sp_rand_tail" = false ∧ spFreeStreams.contains "sp_fors_windows" = false ∧
      spFreeStreams.contains "sp_fors_index" = false ∧ spFreeStreams.contains "sp_roots" = false ∧
      spFreeStreams.contains "sp_stream" = false ∧ spFreeStreams.contains "sp_digits" = false ∧
      spFreeStreams.contains "sp_junk" = false := by
  decide

/-- The check's entries of the hinted values' streams. -/
theorem sph_freePops :
    (spSegPops pk m sig).filter (spFreeStreams.contains ·.1) = spFreeNames.map fun s => (s, []) := by
  simp only [spSegPops, spLayerPops, spPrePops, spRootsPop, spJunkPop, spLayerWit, List.filter_append,
    List.filter_cons, List.filter_nil, List.filter_replicate, List.cons_append, List.nil_append, spFree_lits,
    Bool.false_eq_true, ↓reduceIte, List.append_nil]
  decide +kernel

/-- **The honest words pop `sphincsHints`, stream by stream**: the witness entries as
`sph_witSameStreams` says, the hinted values' with no words, their pushes two cells each. -/
theorem sph_sameStreams (hv : Id.run (Sphincs.Verification.verifyFields (m := Id) keccakF1600 pk m sig) = true) :
    SameStreams (spSegPops pk m sig) (Prover.sphincsHints pk m sig) := by
  refine sameStreams_of_split spFreeStreams ?_ ?_
  · have e : (spSegPops pk m sig).filter (!spFreeStreams.contains ·.1) = spWitPops pk m sig := by
      simp only [spSegPops, spWitPops, spLayerPops, spPrePops, spRootsPop, spJunkPop, spLayerWit,
        List.filter_append, List.filter_cons, List.filter_nil, List.filter_replicate]
      simp only [spFree_lits, Bool.not_true, Bool.not_false, ↓reduceIte, List.nil_append, List.cons_append,
        List.append_nil, Bool.false_eq_true]
    rw [e]
    exact sph_witSameStreams hv
  · rw [sph_freePops, ← sph_freeNames, ← freeMute_filter]
    exact (freeMute_match fun q hq _ => sph_free_length (List.mem_of_mem_filter hq)
      (List.mem_filter.mp hq).2).sameStreams

end Witness

end
end LeanVM.Guest.B1.Sig
