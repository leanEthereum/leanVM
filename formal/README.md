# formal

Lean 4 proofs, all in the random-permutation model, that leanVM is knowledge sound and complete; that its aggregation program is sound and complete as one aggregation step, for one node (soundness across recursion levels is not proved), and that its executable prover, run from a node's statement and witness, makes a proof the verifier accepts; that leanXMSS and leanSPHINCS are strongly unforgeable; and that LeanDA's commitments are position binding and its membership test is sound, a committed matrix that passes it being a matrix of codewords (over the model's permutation, not the guest's in-circuit DA check). What is not proved is in [LIMITATIONS.md](./LIMITATIONS.md). To contribute, read [CONTRIBUTING.md](./CONTRIBUTING.md).

The statement is two folders: [Spec/](./Spec), what an implementation of leanVM computes (the fields, Keccak-256, leanISA, the verifier, the honest prover, the signature schemes, LeanDA, the guest's statement and witness), and [Security/](./Security), what is proved of it (the random-permutation model, the games, the end statements: soundness, completeness, unforgeability, binding). To implement leanVM, read `Spec/`; to trust it, read `Spec/` and `Security/`. [Proofs/](./Proofs) holds the proofs, which the kernel checks. Key file: [Theorems.lean](./Security/Theorems.lean)

```sh
cd formal
./check-all.sh lean      # build and kernel-check every Lean project: no sorry, axioms Lean's three (needs cargo: it first writes the files derived from the guest, which are not committed)
./check-all.sh vectors   # compare with this repository's Rust: verifier and prover (needs cargo)
```
