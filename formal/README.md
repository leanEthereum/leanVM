# formal

Lean 4 proofs, all in the random-permutation model, that leanVM is knowledge sound and complete; that its aggregation program is sound and complete as one aggregation step, for one node (soundness across recursion levels is not proved), and that its executable prover, run from a node's statement and witness, makes a proof the verifier accepts; that leanXMSS and leanSPHINCS are strongly unforgeable; and that LeanDA's commitments are position binding and its membership test is sound, a committed matrix that passes it being a matrix of codewords (over the model's permutation, not the guest's in-circuit DA check). What is proved, and what is not, is [statement.tex](./statement.tex).

Key files: each project's end theorems, one structure in its `Statement/Theorems.lean`, proved in its top file: [pcs](./pcs/Pcs/Statement/Theorems.lean) ([Pcs.lean](./pcs/Pcs.lean)), [snark](./snark/Snark/Statement/Theorems.lean) ([Snark.lean](./snark/Snark.lean)), [lean_xmss](./lean_xmss/LeanXmss/Statement/Theorems.lean) ([XmssSecurity.lean](./lean_xmss/XmssSecurity.lean)), [lean_sphincs](./lean_sphincs/Sphincs/Statement/Theorems.lean) ([Sphincs.lean](./lean_sphincs/Sphincs.lean)), [lean_da](./lean_da/LeanDa/Statement/Theorems.lean) ([LeanDa.lean](./lean_da/LeanDa.lean)) and [guest](./guest/Guest/Statement/Theorems.lean) ([Guest.lean](./guest/Guest.lean)), which also composes snark's and its own into [Corollaries.lean](./guest/Guest/Statement/Corollaries.lean).

One Lake project per component, each with its statement (`Statement/`: definitions and end statements only) beside its proofs:

| project | what |
|---|---|
| `common` | Keccak-256, the random-permutation model, the fields, the Fiat-Shamir transcript, the round-by-round language and calculus of verifier programs, the SUF-CMA game |
| `cost` | the cost machine, a first-order language with prices, and the compiler of Lean definitions to its programs |
| `isa` | the leanISA machine and its executor: nothing about proofs |
| `pcs` | the polynomial commitment scheme: the stacked WHIR opening with ring switching, its completeness and round-by-round knowledge soundness |
| `snark` | the proof system on the commitment scheme: the polynomial IOP compiler over any polynomial commitment scheme, stacked WHIR as one, the PIOP, the verifier, the honest prover, knowledge soundness and completeness |
| `lean_xmss`, `lean_sphincs`, `lean_da` | the signature schemes and LeanDA |
| `guest` | the guest program, one leanISA program, proved with `snark` |
| `fast_fields` | proved `@[csimp]` lemmas that compile the fields on machine words |

```sh
cd formal
./check-all.sh lean      # build and kernel-check every Lean project: no sorry, axioms Lean's three (needs cargo: it first writes the files derived from the guest, which are not committed)
./check-all.sh vectors   # compare with this repository's Rust: verifier and prover (needs cargo)
```
