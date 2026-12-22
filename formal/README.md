# formal

Lean 4 proofs, all in the random-permutation model, that leanVM is knowledge sound and complete; that its aggregation program is sound and complete as one aggregation step, for one node (soundness across recursion levels is not proved), and that its executable prover, run from a node's statement and witness, makes a proof the verifier accepts. leanXMSS and leanSPHINCS appear by their verifiers only, LeanDA by what the guest's statements need of it: their security is out of this formalization's scope. What is not proved is in [LIMITATIONS.md](./LIMITATIONS.md). To contribute, read [CONTRIBUTING.md](./CONTRIBUTING.md).

[Spec/](./Spec): what you need to reimplement leanVM. [Security/](./Security): what you read to be convinced it is secure ([Theorems.lean](./Security/Theorems.lean)); its soundness statements depend on no honest prover, `Spec/Prover/` or `Spec/Guest/Prover.lean`, which [statement-scan.py](./tools/statement-scan.py) checks. [Bridge/](./Bridge): what is proved of the machine code rustc compiles for the signature verifiers, the leanVM verifier and the prover's Fiat-Shamir transcript. [Proofs/](./Proofs): the proofs.

```sh
cd formal
./check-all.sh lean      # build and kernel-check every Lean project: no sorry, axioms Lean's three, the compiled runs on the proved fast forms, and Bridge's, elf's, lean_sig_asm's and lean_prover_asm's modules replayed through the kernel (needs cargo: it first writes the files derived from the guest, which are not committed, and lean_prover_asm prints its known answers; and rustup: lean_sig_asm and lean_prover_asm check their pinned assembly)
./check-all.sh vectors   # compare with this repository's Rust: verifier and prover (needs cargo)
```
