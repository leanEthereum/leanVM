# formal

Lean 4 proofs, all in the random-permutation model, that leanVM is knowledge sound and complete; that its aggregation program is sound and complete as one aggregation step, for one node; and that `aggregate`, on a valid request, makes a proof the aggregate verifier accepts. Neither soundness nor completeness is proved across recursion levels. leanXMSS and leanSPHINCS appear by their verifiers only, LeanDA by what the guest's statements need of it: their security is out of this formalization's scope. What is not proved is in [LIMITATIONS.md](./LIMITATIONS.md). To contribute, read [CONTRIBUTING.md](./CONTRIBUTING.md).

[Spec/](./Spec): what you need to reimplement leanVM. [Security/](./Security): what you read to be convinced it is secure ([Theorems.lean](./Security/Theorems.lean)); its soundness statements depend on no honest prover, `Spec/Prover/`, `Spec/Guest/Prover.lean` or `Spec/Aggregate/Prover.lean`, which [statement-scan.py](./tools/statement-scan.py) checks. [Bridge/](./Bridge): what is proved of the machine code rustc compiles for the leanSPHINCS verifier and the leanVM verifier. [Proofs/](./Proofs): the proofs.

```sh
cd formal
./check-all.sh lean      # build and kernel-check every Lean project: no sorry, axioms Lean's three, the compiled runs on the proved fast forms, and Bridge's, elf's and lean_sig_asm's modules replayed through the kernel (needs cargo: it first writes the files derived from the guest, which are not committed; and rustup: lean_sig_asm checks its pinned assembly)
./check-all.sh vectors   # compare with this repository's Rust: verifier and prover (needs cargo)
```
