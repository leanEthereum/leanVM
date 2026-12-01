# formal

Lean 4 proofs, all in the random-permutation model, that leanVM is knowledge sound and complete; that its aggregation program is sound and complete as one aggregation step, for one node (soundness across recursion levels is not proved), and that its executable prover, run from a node's statement and witness, makes a proof the verifier accepts; that leanXMSS and leanSPHINCS are strongly unforgeable; and that LeanDA's commitments are position binding and its membership test is sound, a committed matrix that passes it being a matrix of codewords (over the model's permutation, not the guest's in-circuit DA check). What is not proved is in [LIMITATIONS.md](./LIMITATIONS.md).

Key files: each project's end theorems, one structure in its `Statement/Theorems.lean`, proved in its top file: [pcs](./pcs/Pcs/Statement/Theorems.lean) ([Pcs.lean](./pcs/Pcs.lean)), [snark](./snark/Snark/Statement/Theorems.lean) ([Snark.lean](./snark/Snark.lean)), [zkvm](./zkvm/Zkvm/Statement/Theorems.lean) ([Zkvm.lean](./zkvm/Zkvm.lean)), [lean_xmss](./lean_xmss/LeanXmss/Statement/Theorems.lean) ([XmssSecurity.lean](./lean_xmss/XmssSecurity.lean)), [lean_sphincs](./lean_sphincs/Sphincs/Statement/Theorems.lean) ([Sphincs.lean](./lean_sphincs/Sphincs.lean)), [lean_da](./lean_da/LeanDa/Statement/Theorems.lean) ([LeanDa.lean](./lean_da/LeanDa.lean)) and [guest](./guest/Guest/Statement/Theorems.lean) ([Guest.lean](./guest/Guest.lean)), which also composes zkvm's and its own into [Corollaries.lean](./guest/Guest/Statement/Corollaries.lean).

The Fiat-Shamir transform, generic over the polynomial IOP and the polynomial commitment scheme, is stated in [Compiler/Snark.lean](./snark/Snark/Statement/Compiler/Snark.lean): a Fiat-Shamir argument (`Snark.Argument`), its knowledge soundness in the random-permutation model for a straight-line extractor that reads the adversary's transcript alone, and its completeness, the theorems for a valid seeding of the sponge (`Snark.Seeding.Valid`). Its proofs are [Compiler/FiatShamir/](./snark/Snark/Compiler/FiatShamir/) (`Defs.lean`, `Transform.lean`, `Rom/`, `Rpm.lean`, `Sound.lean`; `Complete.lean`; shared `Calls.lean`); stacked WHIR's opening cut before its final query is [StackedWhirCut.lean](./pcs/Pcs/Bridge/StackedWhirCut.lean), from [CutK.lean](./pcs/Pcs/Whir/Sound/CutK.lean); leanVM is an instance: its statement [LeanVm.lean](./zkvm/Zkvm/Statement/LeanVm.lean) is the argument `leanVmArgument` with the generic knowledge soundness and completeness at leanVM's relation and bounds, its seeding valid in [Argument.lean](./zkvm/Zkvm/EndToEnd/Argument.lean), and its end theorems from the generic ones [Instance.lean](./zkvm/Zkvm/EndToEnd/Instance.lean).

WHIR's compiler theorem (Arnon, Chiesa, Fenzi, Yogev, ePrint 2024/1586, Theorem 7.5) is stated in its own round-by-round terms in [Compiler/Paper.lean](./snark/Snark/Statement/Compiler/Paper.lean), over WHIR §3's round-by-round (knowledge) soundness, extended with proofs of work, in [Knowledge.lean](./iop/Iop/Statement/Verifier/Knowledge.lean): a scheme whose opening is round-by-round sound and whose words are list decoded ([PaperSound.lean](./iop/Iop/Statement/Interface/PaperSound.lean)) compiles a knowledge-sound reduction to a verifier round-by-round knowledge sound for WHIR's extractor, which agrees with the scheme's on good runs. Its proofs are [Compiler/Paper/Sound.lean](./snark/Snark/Compiler/Paper/Sound.lean), over [Flip.lean](./iop/Iop/RoundByRound/Flip.lean); stacked WHIR is such a scheme by [StackedWhirPaper.lean](./pcs/Pcs/Bridge/StackedWhirPaper.lean), and pcs's end theorems state that it meets the interface ([StackedWhir.lean](./pcs/Pcs/Statement/StackedWhir.lean)).

One Lake project per component, each with its statement (`Statement/`: definitions and end statements only) beside its proofs:

| project | what |
|---|---|
| `common` | Keccak-256, the random-permutation model, the fields, the duplex sponge and the Merkle openings, the grinding rule, the SUF-CMA game, what the hash-based signatures share |
| `cost` | the cost machine, a RAM over natural numbers with prices, and `ram_compile`, the compiler of Lean definitions to its programs (the knowledge extractor is compiled in `zkvm`, the guest decoder in `guest`) |
| `iop` | the interactive oracle proof toolkit: the verifier language and its run on a proof, its round-by-round language and calculus, the prover's scripts, the stack claims, the interfaces a polynomial IOP (`Reduction`) and a polynomial commitment scheme (`PolyCommitment`) meet, and claim reductions (`ClaimReduction`) with their round-by-round soundness between relations and their composition |
| `isa` | the leanISA machine and its executor: nothing about proofs |
| `pcs` | the polynomial commitment scheme: the stacked WHIR opening with ring switching, its completeness and round-by-round knowledge soundness, and stacked WHIR as `iop`'s `PolyCommitment` |
| `snark` | the generic SNARK: PIOP + PCS -> SNARK (the polynomial IOP compiler over any `iop` polynomial commitment scheme, the Fiat-Shamir transform of a compiled IOP with its knowledge soundness and completeness), PIOP building blocks, the M3 model |
| `zkvm` | leanVM's proof system on the commitment scheme, an instance of the generic SNARK with stacked WHIR: the PIOP, the verifier, the honest prover, and leanVM's knowledge soundness and completeness |
| `lean_xmss`, `lean_sphincs`, `lean_da` | the signature schemes and LeanDA |
| `guest` | the guest program, one leanISA program, proved with `zkvm` |
| `fast_fields` | proved `@[csimp]` lemmas that compile the fields on machine words |

```sh
cd formal
./check-all.sh lean      # build and kernel-check every Lean project: no sorry, axioms Lean's three (needs cargo: it first writes the files derived from the guest, which are not committed)
./check-all.sh vectors   # compare with this repository's Rust: verifier and prover (needs cargo)
```
