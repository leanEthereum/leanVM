module

public import VCVio.OracleComp.QueryTracking.LoggingOracle.Core
public import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation
public import Statement.LeanXmss
public import LeanXmss.Compat
public import Common.WithHash

/-!
# leanXMSS

The scheme of `crates/lean_xmss/src`, specified in `doc/lean_xmss`: one Merkle tree of height 32
over the `2^32` WOTS+C one-time keys. A leaf index `idx < 2^32` signs with key `idx`.

* WOTS+C: 72 chains of 4 positions. An 18-byte digest is read as 72 base-4 digits, little endian,
  one per chain; it is a codeword when they sum to 147.
* Every hash input is `P || A || payload`: the 18-byte public parameter padded to 32 bytes, the 16-byte address
  `lo (4 bytes) || hi (3 bytes) || (type + 32 step) || 0^64`, then the payload. A chain step's
  address carries the step but not the chain, whose index follows the value in the payload.
* `H` is the leanVM hash, Keccak-256, modeled as a random oracle on the bytes
  of its input.
* The secret key is a 32-byte seed `S_0`. Every secret derives from `S = H("leanXMSS" || S_0)`,
  all 32 bytes, and the signer keeps `S`.
* Signing a message `M` with key `e`: `R0 = Th(P, A_rnd(e), S || M)`, then the least `c < 2^32`
  such that `Th(P, A_msg(e), M || (R0 + c))` is a codeword.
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
        tweakableHashWithHash parameter (.chain key ⟨start + steps, hstep⟩)
          (chainPayload chainIdx previous)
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
        tweakableHashWithHash parameter (.node (levels + 1) nodeIdx) (LeanXmss.nodePayload sibling current)
      else
        tweakableHashWithHash parameter (.node (levels + 1) nodeIdx) (LeanXmss.nodePayload current sibling)) := by
  show _ >>= _ = _ >>= _
  congr 1
  funext current
  split <;> rfl

end Verification

namespace KeyGenerationAndSigning

variable {m : Type → Type} [Monad m] [HasQuery HashSpec m] (parameter : PublicParameter)
  (seed : HashOutput)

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
        (LeanXmss.nodePayload left right)) := rfl

end KeyGenerationAndSigning

end

end LeanXmss
