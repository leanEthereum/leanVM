# Contributing to formal/

The quality bar for the Lean proofs, for people and agents alike. Each rule lives here once; the skills that apply them link here and are listed in [`AGENTS.md`](AGENTS.md) ("Skills"), with the commands, the build and the recipes for a change to the Rust. The rules for the whole repository are in [`../CONTRIBUTING.md`](../CONTRIBUTING.md). Paths are relative to `formal/`, except `doc/leanvm` and those under `.github/` or `.agents/`.

## What formal/ is for

A reviewer reads the trusted statement, `Statement/`, whose end statements are the fields of `Theorems` in `Statement/Theorems.lean`, and [`LIMITATIONS.md`](LIMITATIONS.md), what they do not prove. Everything else is checked by the kernel, so a reviewer need not read it, but the next contributor must be able to repair it.

The statement is the deliverable. A proof is an implementation detail, and a maintenance cost: it breaks when the Rust, the guest or a dependency changes, and someone has to bring it back. Write proofs for that person.

## The trusted statement

Any change to `Statement/` can change what is proved, and the maintainers decide it: ask before you make one. A pull request that changes a definition or theorem statement there ships:

1. a proved relation between the old and the new statement, kept in a proof project's tests (as `lean_vm/tests/LeanVMTests/Statement/` does): an equivalence, or the implication that shows the new one is stronger, or, if it is weaker, why it must be;
2. one witness that satisfies all the new statement's hypotheses together, at the deployed parameters (two hypotheses can each have a witness and still exclude each other);
3. `LIMITATIONS.md` changed in step;
4. the changed definitions and statements before and after in the description, in a `text` block, and how the two relate.

A change only to docstrings or comments needs none of these; say so in the description. An import, `open`, `variable` or notation can change how an unchanged definition elaborates, so it counts as a change to what it reaches.

### Definitions

- State meaning, not mechanism. A definition names a concept that exists without the code that uses it; the constraint-shaped or loop-shaped form is a lemma about it.
- Know which source is authoritative. **Transcribed** content (the verifier, the ISA, hash inputs and domain separators, encodings, the guest's bytecode) follows the Rust and the guest: if the Lean and the Rust disagree, the Lean is wrong, or the disagreement is a finding. **Specified** content (models, games, security properties, the end statements) follows `doc/leanvm` and the papers: if the Rust disagrees, that is a finding about the Rust.
- Cite a source by name, never by line number. The Rust, the guest and `doc/leanvm` land with the Lean in the same commit, so a citation of them names no commit; pin a revision only for an external source (a paper's version, an upstream library, a standard) or for a comparison with a specific earlier version. `Statement/`'s comments cite no Rust (`AGENTS.md`, "Statement").
- Prefer structural recursion, `map` and folds to `Id.run do` with mutable variables: a theorem about a `do` loop restates its elaborated body, and any edit of the loop breaks it.
- No `!` accessor, `panic!` or junk value (`x / 0 = 0`, an out-of-range index) standing in for a case the source rejects, unless the source has the same default.
- Never add a definition only to make a proof go through. It trades a proof gap for permanent API.

### Hypotheses

- Every hypothesis is forced by the mathematics (say which instance breaks without it) or is a real interface obligation the caller owes. Anything else is a defect.
- When a proof is hard, the statement does not move. None of these is an answer to a hard proof: strengthen a hypothesis; weaken a conclusion (`↔` to `→`, `=` to `≤`); specialise a variable or a parameter; add a side condition to dodge an edge case; redefine the object; move a check of the verifier into an assumption; restrict the stack sizes, rates or message lengths the statement covers; assume a hash injective where collision resistance is what holds. Prove it, refute it, or leave it out and say so.
- A hypothesis that must be added is named in the description, with why it cannot be avoided and what a caller that cannot discharge it loses.

### Vacuity and tautology

Both compile, and no gate catches them:

- No degenerate definition: an `else True` branch, an empty relation, a bound that is not below one at the deployed parameters.
- No structure field of type `True`, no theorem concluding `True`, no `∃ x, ..., True`, no `variable` hypothesis that assumes or trivially entails the conclusion, and no public declaration whose conclusion collapses to `True`. Judge by meaning, not by spelling.
- The substitution test: if the object were replaced by another of the same shape (another verifier, another hash, another bound), would the statement still hold by the same proof? Then it restates rather than specifies.

### Headline theorems

Headline theorems are read by people who do not read Lean every day. Each field of `Theorems`, and each end statement it names, has a docstring of one line or a few saying what it means in words, with its hypotheses in words. No proof narration.

## Proofs the next agent can repair

- Design top-down, prove bottom-up: state the steps as named lemmas or `have h : stmt`, then fill them. A proof over about 50 lines sketches its argument in comments or is split.
- A recurring argument (an induction, an extensionality step, a cast, a normalization) is one lemma, in the module that owns the definition it is about. Do not copy a proof for the next function or instance: prove it once and instantiate it, or generate it, or decide it by reflection.
- Use a layer through its contract: its spec lemmas and normal forms (as `lean_vm/LeanVM/Protocol/Verifier/Phases.lean` gives the verifier's phases), not by unfolding its definitions. A proof that unfolds breaks when the definition changes shape.
- Automation is terminal, or follows an explicit shaping step. A terminal `simp` stays unsqueezed unless it is slow; a non-terminal one is `simp only [...]`, or `have h : P := by simp`, or `suffices P by simpa`. Avoid a large terminal `simpa` that hides the argument. An `erw`, or an `rfl` after `simp` or `rw`, means a lemma is missing. A heavy closer that needs hand-fed terms marks structure worth writing out.
- Nothing positional. A guest function, value or statement is named by a stable name (`AGENTS.md`, "Changing the spec", lists them), never by an index, a position or a copied literal; a parameter is its named definition.
- Load-bearing lemmas (cited by other files or needed to believe a result) are public, with a docstring. Proof helpers are `private` or outside the module's public section. Do not wrap one or two existing lemmas in a single-use helper.
- Golf only where readability is kept, and leave a working proof alone without a reason. A golf that hides the argument is a regression.
- One editing agent per file at a time.

## Budgets and build cost

Budgets, slow proofs and build cost are `AGENTS.md`'s ("The repository", "Build time"). Beyond them: a budget override carries a one-line comment saying why, and a hand-written file stays under about 1500 lines (the report lists a file that crosses it or grows past it; a reading aid, not a gate).

## Trust

The gates (`check-all.sh` and `.github/workflows/lean.yml`, which `AGENTS.md` describes) stay as they are. Beyond them:

- Trust a result by the kernel (`#print axioms`, the axiom footprint), never by a grep alone: the escape scan complements the kernel, it does not replace it.
- Generated files are regenerated, never edited (`AGENTS.md` lists them and their generators).
- A checker or certificate names the checker, the data it checks, and what stays trusted.
- The differential tests against the Rust (`AGENTS.md`, "Commands") are evidence that a transcription matches, not proof.
- Never regenerate an expected value from the code under test and call it a check: that is a change detector.
- A new check ships with a planted violation it catches. A check never seen failing proves nothing.
- A disagreement between the Lean and its source is a finding, reported. It is never resolved by weakening the property or by editing one side to match the other.

## Comments and documentation

- Module docstring: a title, what the module provides, and its source by name.
- Declaration docstring: one line or a few, what it returns or states, its hypotheses in words. Details (a step, an offset, a size, an edge case) go in a `--` comment above the line they describe.
- A definition that transcribes a step-by-step procedure marks each step of its source in a `--` comment above the line that computes it (in `Statement/`, in the terms of the specification or the guest, never the Rust), and says where the Lean departs from the source's steps (a loop bound, a value computed once and reused) and why.
- No proof narration, no history (`used to`, `now`, `no longer`), no planning codes (milestones, waves, phases, task numbers), no session notes, no rejected alternatives. Rewrite a stale comment rather than adding one beside it. A goal state in a comment comes from Lean, never from memory.
- No commented-out declarations. No `#eval`, `#print`, `#check` or `#reduce` left in a library module, except the root files' pinned axiom checks and commands that are checks themselves (under `#guard_msgs`, or failing the build, as a firewall module's `#eval` does).

## Names

- Mathlib's conventions: types and propositions `UpperCamelCase`, other terms `lowerCamelCase`, theorems `snake_case`, the conclusion first and then `_of_` each hypothesis.
- A Rust item `foo_bar` is `fooBar` in Lean, so it can be found from the Rust.
- Name a declaration for what it states, never for a paper's numbering, an author, a milestone or a review round.

## Reviews and CI

- `.github/workflows/formal-report.yml` runs `tools/pr-report.py` on every pull request that touches `formal/`, the guest, the zkDSL compiler, the skills or the contributor docs. It shows what changed in the statement (and the guest or compiler changes that can reach it through the generated `Statement/Data/`), budgets and suppressions, leftovers, files and declarations that cross a size threshold or grow past it, prose and unsafe Unicode, as a job summary and warnings. It never fails on a finding. Run it before you push: `python3 -I tools/pr-report.py`.
- People approve.
