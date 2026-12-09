/-
  LeanVM.Guest.B1.Sig.SphincsHonest

  The honest valuation of `verify_sig_lean_sphincs`'s reference function: the words an honest run
  gives its names, from the claim, the signature and the memory.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsTerms
public import LeanVM.Guest.B1.Sig.SphPathHonest
public import LeanVM.Guest.B1.Sig.SphFors
public import LeanVM.Guest.B1.Sig.SpEncHonest
public import LeanVM.Guest.B1.Sig.SpWotsSound

/-!
# The honest valuation

`SpIn` is a run's input: the memory, the claim's pointer and the byte table's, the key, the
message and the signature. Its numbers: the digest's (`N`, `H_msg`'s two calls), the unused byte
`unB`; FORS tree `c`'s leaf `fL c`, secret, siblings, nodes up its path (`fnode`, `spPathV` of the
node hash `fH` at the statement's address cells) and root, the FORS key `fpkN` (`T_k` of the roots'
cells `rootsCells`); layer `l`'s counter bytes, encoding `encN` of the value it signs (`signed l`:
the FORS key, then the root below), arms `encArm`, chain starts, one-time leaf `leafN` (the leaf
`sp_wots` returns), nodes `lnode` and root `lroot`.

`SpIn.val` gives each name of `sphincsRef` its honest word: those numbers' cells and windows, the
dispatch words `g` to the arms the digest spells, the range checks' complements and memory words
(`rcW`), and every arm's hinted cells the opening's (the taken arm's are read).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Value LeanVM.Guest.Value.Keccak LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier

@[expose] public section

/-- Word `t` of the range check of `g^a` below `B`: its complement, then the memory's words at `g^a`
and at the complement. -/
noncomputable def rcW (rd : Reader) (B a t : ℕ) : E :=
  if t = 0 then ofK (addressOfIndex (B - 1 - a)) else if t = 1 then spMemW rd a
  else spMemW rd (B - 1 - a)

/-- Cell `j` of an 18-byte value. -/
def vcell (v : BitVec 144) (j : ℕ) : E := if j = 0 then (valueCellsOf v).1 else (valueCellsOf v).2

/-- A run's input: the memory, the claim's pointer, the byte table's, the key, the message and the
signature. -/
structure SpIn where
  rd : Reader
  p : E
  bb : E
  pk : Sphincs.PublicKeyFields
  m : HashSig.Message
  sig : Sphincs.SignatureFields

namespace SpIn

variable (X : SpIn)

/-- `PK.seed`. -/
def seed : BitVec 144 := X.pk.publicSeed

/-- `H_msg`'s calls. -/
noncomputable def outs (i : Sphincs.DigestCall) : HashSig.HashOutput :=
  Sphincs.Verification.messageDigestCall (m := Id) keccakF1600 X.sig.randomizer X.seed X.pk.root X.m i

/-- The digest's number: the two calls, the first low. -/
noncomputable def N : ℕ := Sphincs.digestValue X.outs

/-- The second call's unused byte. -/
noncomputable def unB : ℕ := X.N / 2 ^ 312 % 256

/-- Layer `l`. -/
def lay (l : ℕ) : Sphincs.Layer := ⟨l % 3, Nat.mod_lt _ (by decide)⟩

/-- FORS tree `c`. -/
def ftree (c : ℕ) : Sphincs.ForsTreeIndex := ⟨c % 28, Nat.mod_lt _ (by decide)⟩

noncomputable def tree (l : ℕ) : ℕ := spTree X.N (lay l)
noncomputable def leaf (l : ℕ) : ℕ := spLeafL X.N (lay l)

/-! ## FORS -/

/-- FORS tree `c`'s leaf. -/
noncomputable def fL (c : ℕ) : ℕ := spLeafF X.N (ftree c)

def fsecN (c : ℕ) : ℕ := (X.sig.forsOpening (ftree c)).secret.toNat

def fsibN (c z : ℕ) : ℕ :=
  if h : z < Sphincs.forsTreeHeight then ((X.sig.forsOpening (ftree c)).path ⟨z, h⟩).toNat else 0

/-- The hash of FORS tree `c`'s node at height `z + 1`, at the statement's address cells. -/
noncomputable def fH (c z A B : ℕ) : ℕ :=
  nodeHV (spSeedLo X.seed) (spC1 X.seed 0 (X.tree 0)) (spC2 (X.tree 0) 3 (X.leaf 0) (z + 1))
    (eOfNat128 (ofLE (spAdrsHiBytes (Sphincs.forsTreeIndex (ftree c) (z + 1) (X.fL c / 2 ^ (z + 1)))))) A B

/-- FORS tree `c`'s leaf's value, `F` of its secret. -/
noncomputable def fV0 (c : ℕ) : ℕ :=
  leafHV (spSeedLo X.seed) (spC1 X.seed 0 (X.tree 0)) (spC2 (X.tree 0) 3 (X.leaf 0) 0)
    (eOfNat128 (ofLE (spAdrsHiBytes (Sphincs.forsTreeIndex (ftree c) 0 (X.fL c / 2 ^ 0))))) (X.fsecN c)

noncomputable def fnode (c z : ℕ) : ℕ := spPathV (X.fH c) (X.fL c) (X.fsibN c) (X.fV0 c) z

noncomputable def froot (c : ℕ) : ℕ := X.fnode c 10

/-- `T_k`'s input cells. -/
noncomputable def rootsCells : List E :=
  spSeedLo X.seed :: spC1 X.seed 0 (X.tree 0) :: spC2 (X.tree 0) 4 (X.leaf 0) 0 ::
    (List.range 32).map (valueCellE (fun i j => wcell ((1 + i) % 8) (X.froot i) j) 28)

/-- The FORS key. -/
noncomputable def fpkN : ℕ := hashV X.rootsCells 554

/-! ## The layers -/

def ctrN (l : ℕ) : ℕ := (X.sig.layers (lay l)).counter.toNat

/-- Layer `l`'s counter's byte `t`, the first the most significant. -/
def ctrB (l t : ℕ) : ℕ := X.ctrN l / 2 ^ (8 * (3 - t)) % 256

/-- The counter's bytes read back to front, as the guest rebuilds it. -/
def ctrRev (l : ℕ) : ℕ := X.ctrB l 0 + 256 * (X.ctrB l 1 + 256 * (X.ctrB l 2 + 256 * X.ctrB l 3))

/-- The encoding hash's input cells, signing the value `M`. -/
noncomputable def encCells (l M : ℕ) : List E :=
  [spSeedLo X.seed, spC1 X.seed l (X.tree l), spC2 (X.tree l) 7 (X.leaf l) 0, wcell 1 M 0,
    wcell 1 M 1 + eOfNat128 (X.ctrRev l * 2 ^ 32), 0, 0, 0]

noncomputable def encN (l M : ℕ) : ℕ := hashV (X.encCells l M) 72

def startN (l i : ℕ) : ℕ :=
  if h : i < Sphincs.chainCount then ((X.sig.layers (lay l)).chainValues ⟨i, h⟩).toNat else 0

noncomputable def c1E (l : ℕ) : E := spC1 X.seed l (X.tree l)

noncomputable def c2E (l : ℕ) : E := spC2 (X.tree l) 0 (X.leaf l) 0

/-- The one-time leaf `sp_wots` returns, signing `M`. -/
noncomputable def leafN (l M : ℕ) : ℕ :=
  spLeafV (spSeedLo X.seed) (X.c1E l) (X.c2E l)
    (spTipsOf (spSeedLo X.seed) (X.c1E l) (X.c2E l) (encArm (X.encN l M)) (X.startN l))

/-- The hash of layer `l`'s node at height `z + 1`. -/
noncomputable def lH (l z A B : ℕ) : ℕ :=
  nodeHV (spSeedLo X.seed) (X.c1E l) (spC2 (X.tree l) 2 0 (z + 1))
    (eOfNat128 (ofLE (spAdrsHiBytes (X.leaf l / 2 ^ (z + 1))))) A B

def lsibN (l z : ℕ) : ℕ := (Sphincs.Verification.layerPath X.sig (lay l) z).toNat

noncomputable def lnode (l M z : ℕ) : ℕ := spPathV (X.lH l) (X.leaf l) (X.lsibN l) (X.leafN l M) z

/-- The value layer `l` signs: the FORS key, then the root below. -/
noncomputable def signed : ℕ → ℕ
  | 0 => X.fpkN
  | l + 1 => X.lnode l (signed l) (layerHeightN l)

noncomputable def lroot (l : ℕ) : ℕ := X.lnode l (X.signed l) (layerHeightN l)

/-! ## The valuation -/

/-- The cells `z[j]` `H_msg`'s places write. -/
noncomputable def zcell (j : ℕ) : E :=
  if j < 2 then wcell 0 X.sig.randomizer.toNat j
  else if j < 4 then wcell 1 X.seed.toNat (j - 2)
  else if j < 6 then wcell 2 X.pk.root.toNat (j - 4)
  else if j < 8 then wcell 3 (valueOf (msgLo X.m) 0).toNat (j - 6)
  else wcell 3 (valueOf (msgHi X.m) 0).toNat (j - 8)

/-- **The honest valuation.** -/
noncomputable def val : SphName → E
  | .signer => X.p
  | .byteBits => X.bb
  | .seedLo => spSeedLo X.seed
  | .seedTail => eOfNat128 (X.seed.toNat / 2 ^ 128)
  | .pkRoot j => vcell X.pk.root j
  | .msg j => if j = 0 then msgLo X.m else msgHi X.m
  | .rand j => vcell X.sig.randomizer j
  | .zc j => X.zcell j
  | .d0 j => eOfNat128 (X.N / 2 ^ (128 * j) % 2 ^ 128)
  | .d1 => eOfNat128 (X.N / 2 ^ 256 % 2 ^ 128)
  | .bit a b => eOfNat (X.N / 2 ^ (128 * a + b) % 2)
  | .unMark => ofK (addressOfIndex X.unB)
  | .unRc t => rcW X.rd 256 X.unB t
  | .unByte => word X.unB 0
  | .fwin c w => ofK (addressOfIndex (pathK 10 (X.fL c) w))
  | .fwinRc c w t => rcW X.rd (2 ^ winBits 10 w) (pathK 10 (X.fL c) w) t
  | .fsec c _ j => vcell (X.sig.forsOpening (ftree c)).secret j
  | .fsecw c _ j => wcell 1 (X.fsecN c) j
  | .fsib c z _ j => vcell (BitVec.ofNat 144 (X.fsibN c z)) j
  | .fsw c z _ j => wcell (sibW (X.fL c / 2 ^ z % 2)) (X.fsibN c z) j
  | .fpath c z j => wcell (1 + X.fL c / 2 ^ z % 2) (X.fnode c z) j
  | .root c j => wcell ((1 + c) % 8) (X.froot c) j
  | .fst blk c => if h : c < 13 then spongeSt (padCells X.rootsCells 554) (554 / rate + 1) blk ⟨c, h⟩
      else 0
  | .fpk j => wcell 1 X.fpkN j
  | .ctr l t => ofK (addressOfIndex (X.ctrB l t))
  | .ctrRc l t u => rcW X.rd 256 (X.ctrB l t) u
  | .ctrByte l t => word (X.ctrB l t) 0
  | .enc l j => wcell 2 (X.encN l (X.signed l)) j
  | .lside l => ofK (addressOfIndex (X.leaf l % 2))
  | .lleaf l j => wcell (1 + X.leaf l % 2) (X.leafN l (X.signed l)) j
  | .lbit l => lit (X.leaf l % 2)
  | .lwin l w => ofK (addressOfIndex (pathK (layerHeightN l) (X.leaf l) w))
  | .lwinRc l w t => rcW X.rd (2 ^ winBits (layerHeightN l) w) (pathK (layerHeightN l) (X.leaf l) w) t
  | .lsib l z _ j => vcell (BitVec.ofNat 144 (X.lsibN l z)) j
  | .lsw l z _ j => wcell (sibW (X.leaf l / 2 ^ z % 2)) (X.lsibN l z) j
  | .lpath l z j => wcell (1 + X.leaf l / 2 ^ z % 2) (X.lnode l (X.signed l) z) j
  | .lroot l j => wcell (layerPath l).rootW (X.lroot l) j

/-! ## Facts -/

theorem val_bits : SpBits X.val X.N := fun _ _ _ => rfl

theorem val_seedLo : X.val .seedLo = spSeedLo X.seed := rfl

theorem val_seedTail : X.val .seedTail = eOfNat128 (X.seed.toNat / 2 ^ 128) := rfl

end SpIn

end
end LeanVM.Guest.B1.Sig
