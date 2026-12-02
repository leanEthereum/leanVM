# formal

Lean 4 proofs, all in the random-permutation model, that leanVM is knowledge sound and complete; that its aggregation program is sound and complete as one aggregation step, for one node (soundness across recursion levels is not proved), and that its executable prover, run from a node's statement and witness, makes a proof the verifier accepts; that leanXMSS and leanSPHINCS are strongly unforgeable; and that LeanDA's commitments are position binding and its membership test is sound, a committed matrix that passes it being a matrix of codewords (over the model's permutation, not the guest's in-circuit DA check). What is not proved is in [LIMITATIONS.md](./LIMITATIONS.md). To contribute, read [CONTRIBUTING.md](./CONTRIBUTING.md).

Key files: each project's end theorems, one structure in its `Statement/Theorems.lean`, proved in its top file: [zkvm](./zkvm/Zkvm/Statement/Theorems.lean) ([Zkvm.lean](./zkvm/Zkvm.lean)), [guest](./guest/Guest/Statement/Theorems.lean) ([Guest.lean](./guest/Guest.lean)), which also composes zkvm's and the guest's into [Corollaries.lean](./guest/Guest/Statement/Corollaries.lean), [lean_xmss](./lean_xmss/LeanXmss/Statement/Theorems.lean) ([XmssSecurity.lean](./lean_xmss/XmssSecurity.lean)), [lean_sphincs](./lean_sphincs/Sphincs/Statement/Theorems.lean) ([Sphincs.lean](./lean_sphincs/Sphincs.lean)), [lean_da](./lean_da/LeanDa/Statement/Theorems.lean) ([LeanDa.lean](./lean_da/LeanDa.lean)).

## Layout

One Lake project per component, each with its statement (`Statement/`: definitions and end statements only) beside its proofs:

| project | what |
|---|---|
| `fast_fields` | proved `@[csimp]` lemmas that compile the fields on machine words |
| `common` | Keccak-256, the random-permutation model, the fields, the duplex sponge and the Merkle openings, the grinding rule, the verifier language's transcript, the SUF-CMA game, what the hash-based signatures share |
| `cost` | the cost machine, a RAM over natural numbers with prices, and the compiler of Lean definitions to its programs (the knowledge extractor is compiled in `zkvm`, the guest decoder in `guest`) |
| `iop` | the interactive oracle proof toolkit: the prover's scripts, the stack claims, the sumcheck and multilinear verifier blocks, and the round-by-round calculus of verifier programs |
| `pcs` | the polynomial commitment scheme: the stacked WHIR opening with ring switching, its completeness and its round-by-round knowledge soundness |
| `isa` | the leanISA machine and its executor: nothing about proofs |
| `zkvm` | leanVM's proof system: the verifier, the honest prover, their knowledge soundness and completeness, the wire encoding, and the command-line verifier, prover and executor the checks against the Rust run |
| `guest` | the guest program, one leanISA program, proved with `zkvm`, and the scripts that write the files derived from it |
| `lean_xmss` | leanXMSS and its strong unforgeability |
| `lean_sphincs` | leanSPHINCS and its strong unforgeability |
| `lean_da` | LeanDA: its commitments' position binding and its membership test's soundness |

```sh
cd formal
./check-all.sh lean      # build and kernel-check every Lean project: no sorry, axioms Lean's three (needs cargo: it first writes the files derived from the guest, which are not committed)
./check-all.sh vectors   # compare with this repository's Rust: verifier and prover (needs cargo)
```
