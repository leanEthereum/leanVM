# Contributing to formal/

These rules add to the repository's, [`../CONTRIBUTING.md`](../CONTRIBUTING.md), for the Lean proofs. [`AGENTS.md`](AGENTS.md) gives the build and the gate.

A reviewer reads only the statement, `Spec/`, `Security/` and `Bridge/`, and [`LIMITATIONS.md`](LIMITATIONS.md). The kernel checks the rest, so beyond correctness two things decide its quality:

- **Maintainability.** The proofs will have to change as the Rust, the guest and the dependencies move. Write them to be easy to update: elegant, easy to follow, and structured so that a change breaks one place, not many.
- **Build time.** The Lean build is most of CI's time. CI rebuilds every module a change touches and everything that imports it, so a change low in the imports (`Spec/`, a core definition) rebuilds most of the project. Added kernel or elaboration work is a cost.

We care about both, and they often pull apart: find the right balance, and where they conflict, say in the pull request which way you went and why. A speedup can cost clarity, and a clearer proof can cost build time: weigh both.

## Keep the trusted base small

The trusted base is what a reviewer must trust: `Spec/`, `Security/` and the parts of Lean core they use (with `Std`), with Lean's kernel, and for the machine-code proofs `Bridge/` with what [`Proofs/lean_sig_asm/TCB.md`](Proofs/lean_sig_asm/TCB.md) lists. `Spec/` and `Security/` require no library: their fields and their probability are their own, and the proofs bridge them to Mathlib, VCVio and CompPoly. We want them as small as possible. A new definition or import in `Spec/` or `Security/` grows them and needs a reason. A library in either is not accepted. A change that shrinks it is always welcome.

## Write a statement in the statement's own terms

`Spec/` and `Security/` have no library, so write them in plain Lean:

- Use `Nat`, `List`, `Array` and `List.ofFn ... |>.sum`, never `∑`, `Finset` or other Mathlib idioms.
- Write a probabilistic game in `Rpm` (`Security/Probability.lean`). Add its VCVio copy in the proofs' `Vcv` module and prove the `_iff_vcv` theorem that equates the two.
- Pin the new end theorem everywhere the others are: the project root's `#guard_msgs`, `check-all.sh`, `lean.yml` and `Proofs/lean_vm/axiom-pins.txt`, there with what it states (`NAME=STATEMENT@MODULE`).
- A definition that redefines a library object (a field, a `clog`, a sum) gets a bridge lemma to the library's, listed in `formal/AGENTS.md`.

## Change the statement

Ask the maintainers first. The pull request must:

- Give one witness that satisfies all the hypotheses together, at the deployed parameters: two hypotheses can each be true and still exclude each other.
- Update `LIMITATIONS.md` if a limitation changes.
- Show the old and the new statement in the description.

A change only to docstrings or comments needs none of these.

Do not change the statement to make a proof easier: no stronger hypothesis, weaker conclusion, fewer parameters, verifier check turned into an assumption, side condition that avoids an edge case, redefined object, or injective hash where only collision resistance holds. Prove it, or remove it and add the gap to `LIMITATIONS.md`.

Each hypothesis must have a reason: the mathematics needs it (tell which instance fails without it), or the caller must supply it. For a new hypothesis, the description says what a caller that cannot satisfy it loses.

A definition states a meaning, not a mechanism: the constraint-shaped or loop-shaped form is a lemma about it. Never add a definition only to make a proof work: it trades a proof gap for permanent API. Each end statement has a docstring that says what it means, with its hypotheses, in words.

No gate catches these two defects in a statement; check them yourself:

- **Vacuity**: a hypothesis that can never be true, or a bound that is not less than one at the deployed parameters.
- **Emptiness**: a statement that stays true with a different verifier, hash or bound in place of the real one.

## The Lean and the Rust

The statement (`Spec/`, `Security/`) is the source of truth: it cites no Rust. The Rust verifier and prover must comply with it; the differential tests are evidence of that, not proof. When they disagree, the Rust has a bug, or the statement must change, by the rules above.

A proof need not follow the Rust: choose the best argument from first principles.

## Write proofs that can be repaired

- Use the lemmas of a layer, not its definitions.
- Write a recurring argument once, as a lemma. An `erw`, or an `rfl` after `rw`, shows a missing lemma.
- Refer to the guest by stable names (`fn%`, `val%`, `guest_const%`), never by index.
- Make a proof shorter only if it stays easy to read.
- A lemma that other files use is public, with a docstring. A helper is private. Do not wrap one or two lemmas in a single-use helper.

## Keep the build fast

- Measure, do not guess: compare the instructions of the modules you change in `.lake/lake-build.tsv` before and after, on one machine. Times on a shared machine mislead.
- A slow proof has a cause: find it with `python3 -I tools/profile.py FILE`. Do not raise `maxHeartbeats` to hide it.
- Keep a slow check in a module of its own, so an edit rebuilds little (`python3 -I tools/deps.py cone FILE`).
- Read `Proofs/lean_vm/LeanVM/Guest/KernelLit.lean`'s docstring before you write a kernel check.
- Code that runs, an executable or a test's `#guard`, runs the copies of the statement's definitions, compiled with the proved fast forms (`AGENTS.md`, "Compiled code"): import them, and `tools/fast-check.sh` checks it.

## Comments and names

- No proof narration, no history ("used to", "now"), no planning codes or session notes, no commented-out code, no `#eval` or `#print` left in a module unless it is a check (`#guard_msgs`).
- Follow Mathlib's naming. A Rust item `foo_bar` is `fooBar`, so a search from the Rust finds it.
- Name a declaration for what it states, never for a milestone or a review round.

## Trust

- The gate is `check-all.sh`. A pass with `lake-build.py --dev` is not a pass: it skips the kernel.
- Trust a result by `#print axioms` and the axiom footprint, not by a text search.

## The pull request

- For a change to proofs or generators, give its build cost: the instructions of the changed modules, before and after (`lake-build.py` counts them on Linux).
- Tell the reviewer what to examine: a changed statement, a new hypothesis, a disagreement with the Rust.
