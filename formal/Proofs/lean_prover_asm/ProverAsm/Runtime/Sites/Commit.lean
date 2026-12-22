module

public import ProverAsm.Runtime.Sites.Commit.Owned
public import ProverAsm.Runtime.Sites.Commit.Grind
public import ProverAsm.Runtime.Sites.Commit.Ntt
public import ProverAsm.Runtime.Sites.Commit.Merkle
public import ProverAsm.Runtime.Sites.Commit.MerkleInterleave.Linearize

/-!
# The dispatch sites of the commitment (C2, C3, C4, C5)

The dispatches of lane A's `keccak256`, `fiat_shamir_prover`, `pcs::ntt`, `pcs::merkle` and
`pcs::ood` in the pinned prover, at the model level (`ProverAsm/Runtime/Sites-A-sites-c2c5.md`):

- C2 (`keccak256`): no dispatch. `first_nonce` runs inside the grind's tasks, `LeafHasher::hash` inside
  the Merkle builder's absorbs.
- C3 (`FiatShamirState::grind`): the only `find_first`, `Commit.Grind` (`grindPool_findNonceM`).
- C4 (`pcs::ntt`): nine dispatches, `Commit.Ntt`, on the schema of tasks that own their slots
  (`Commit.Owned`), with the thread-count-dependent task sizes as parameters.
- C5 (`pcs::merkle`, `pcs::ood`): no dispatch of their own. The builder's absorbs run in the NTT's
  deep tasks (`Commit.Merkle`, `merkleDeep_finish`), linearizable as atomic steps
  (`Commit.MerkleInterleave.Linearize`: `Ctx.linearizable`, `Ctx.interleaved_finish`);
  `ood_sample` evaluates through `mle_eval_par`, C1's site (`mleEvalPar_deterministic`).
-/
