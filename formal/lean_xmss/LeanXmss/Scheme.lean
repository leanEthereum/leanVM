module

public import VCVio.OracleComp.QueryTracking.LoggingOracle.Core
public import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation
public import Statement.LeanXmss
public import LeanXmss.Compat
public import Common.WithHash

/-!
# leanXMSS

The scheme of `crates/lean_xmss/src`, specified in https://github.com/ethereum/lean-xmss: one Merkle tree of height 32
over the `2^32` WOTS+C one-time keys. A leaf index `idx < 2^32` signs with key `idx`.

* WOTS+C: 80 chains of 4 positions. A 20-byte digest is read as 80 base-4 digits, as FIPS 205's
  `base_2b` reads them, one per chain; it is a codeword when they sum to 160.
* Every addressed hash input is `P || A || X`: the 20-byte public parameter, FIPS 205's 22-byte
  compressed address `A`, then the 20-byte values concatenated, or the secret key.
* `H` is the leanVM hash, Keccak-256, and the secrets derive with SHAKE256: modeled as two
  independent random oracles on the bytes of their inputs.
* The secret key is the 32-byte `S`. `P || SK.prf = SHAKE256(T || A_keys || S)`, the chain starts
  of key `e` `SHAKE256(P || A_prf(e) || S)`; the signer derives them, and the root, again.
* Signing a message `M` with key `e`: `R0 = Truncate_20(H(SK.prf || P || M' || BE_32(e)))`, `M'`
  the framed message, then the least `c < 2^32` such that the first 20 bytes of
  `H(R0 + c mod 2^160 || P || root || M' || BE_32(e))` are a codeword.
-/

open OracleComp OracleSpec ENNReal

namespace LeanXmss

open HashSig

@[expose] public section

/-! ## The instance: parameters, types, and hash-input layout -/

/-! ### The codeword -/

/-! ## The algorithms

`Concrete` contains the hash and verification routines; `Seeded` contains key generation and
signing. Hashing routines work in any monad with access to `HashSpec`. -/

/-- Private uniform sampling and the shared hash oracle. Only hash calls count toward the query budget. -/
abbrev OracleWorld := unifSpec + HashSpec

/-! ## The chains and the tree, in their own recursion

`Statement/LeanXmss.lean` writes the chains, the path fold and the tree as instances of
`walkChain`, `foldPath` and `buildTree`; their equations here are the proofs' unfolding of each,
step by step. -/

namespace Verification

open HashSig.OverPermutation

variable {m : Type → Type} [Monad m] [HasQuery HashSpec m] (parameter : PublicParameter)
  (key : LeafIndex)

theorem chainWalk_eq_zero (chainIdx : ChainIndex) (start : Nat) (value : Digest) :
    chainWalkWithHash (m := m) parameter key chainIdx start 0 value = pure value := rfl

theorem chainWalk_eq_succ (chainIdx : ChainIndex) (start steps : Nat) (value : Digest) :
    chainWalkWithHash (m := m) parameter key chainIdx start (steps + 1) value = (do
      let previous ← chainWalkWithHash parameter key chainIdx start steps value
      if hstep : start + steps < chainLength - 1 then
        tweakableHashWithHash parameter (.chain key chainIdx ⟨start + steps, hstep⟩)
          (littleEndianBytes 20 previous)
      else
        pure 0) := rfl

theorem treeFold_eq_zero (path : Fin logLifetime → Digest) (value : Digest) :
    treeFoldWithHash (m := m) parameter key path 0 value = pure value := rfl

theorem treeFold_eq_succ (path : Fin logLifetime → Digest) (levels : Nat) (value : Digest) :
    treeFoldWithHash (m := m) parameter key path (levels + 1) value = (do
      let current ← treeFoldWithHash parameter key path levels value
      let sibling := if hlevel : levels < logLifetime then path ⟨levels, hlevel⟩ else 0
      let nodeIdx := key.val / 2 ^ (levels + 1)
      if key.val.testBit levels then
        tweakableHashWithHash parameter (.node (levels + 1) nodeIdx) (nodePayload sibling current)
      else
        tweakableHashWithHash parameter (.node (levels + 1) nodeIdx) (nodePayload current sibling)) := by
  show _ >>= _ = _ >>= _
  congr 1
  funext current
  split <;> rfl

end Verification

namespace KeyGenerationAndSigning

variable {m : Type → Type} [Monad m] [HasQuery HashSpec m] [HasQuery ShakeCallSpec m]
  (parameter : PublicParameter) (seed : SecretKey)

theorem treeNode_eq_zero (nodeIdx : Nat) :
    treeNodeWithHash (m := m) parameter seed 0 nodeIdx = (do
      let key : LeafIndex := ⟨nodeIdx % lifetime, Nat.mod_lt _ (by decide)⟩
      let endpoints ← oneTimePublicKeyWithHash parameter key seed
      Verification.leafHashWithHash parameter key endpoints) := rfl

theorem treeNode_eq_succ (level nodeIdx : Nat) :
    treeNodeWithHash (m := m) parameter seed (level + 1) nodeIdx = (do
      let left ← treeNodeWithHash parameter seed level (2 * nodeIdx)
      let right ← treeNodeWithHash parameter seed level (2 * nodeIdx + 1)
      Verification.tweakableHashWithHash parameter (.node (level + 1) nodeIdx)
        (OverPermutation.nodePayload left right)) := rfl

end KeyGenerationAndSigning

end

end LeanXmss
