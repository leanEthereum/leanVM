# formal

Lean 4 proofs, all in the random-permutation model, that leanVM is knowledge sound and complete; that its aggregation program is sound and complete as one aggregation step, for one node (soundness across recursion levels is not proved), and that its executable prover, run from a node's statement and witness, makes a proof the verifier accepts; that leanXMSS and leanSPHINCS are strongly unforgeable; and that LeanDA's commitments are position binding and its membership test is sound, a committed matrix that passes it being a matrix of codewords (over the model's permutation, not the guest's in-circuit DA check). What is not proved is in [LIMITATIONS.md](./LIMITATIONS.md). To contribute, read [CONTRIBUTING.md](./CONTRIBUTING.md).

Key file: [Theorems.lean](./Statement/Theorems.lean)

```sh
cd formal
./check-all.sh lean      # build and kernel-check every Lean project: no sorry, axioms Lean's three, and the machine-code proofs' modules (elf, lean_sig_asm, stack_offsets_x64) replayed through the kernel (needs cargo: it first writes the files derived from the guest, which are not committed; rustup: lean_sig_asm checks its pinned assembly; and GNU binutils for x86-64, `as` among them: stack_offsets_x64 assembles its printed directives)
./check-all.sh vectors   # compare with this repository's Rust: verifier and prover (needs cargo)
```
