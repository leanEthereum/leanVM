# Writing guide

This guide covers all prose in leanVM:

- Markdown documents, `AGENTS.md` and the skills
- Rust doc comments and comments, and Lean docstrings and comments
- the LaTeX specifications in `doc/`
- commit messages, pull request descriptions, issues and review comments

The readers are cryptographers, Rust and Lean engineers, client teams and agents. Many do not read English as a first language, and many arrive at one paragraph from a search. Write so that such a reader can understand that paragraph and act on it.

Each rule has an identifier, such as `W1`, so that a review can cite it. Most rules hold for every kind of text. "Rust" and "Lean" add the rules for each language's documentation, with an example of each from the tree.

## Text types

The type of a text sets its tense, its mood and the length at which a sentence deserves a second look:

| Type | Purpose | Where | Review a sentence over |
| --- | --- | --- | --- |
| Reference | Say what something is or does | `AGENTS.md`, doc comments, docstrings, READMEs, the specifications | 25 words |
| Procedure | Tell the reader how to do a task | Skills, build and release steps, usage sections | 20 words |
| Change | Say what changed, why, and what shows it | Commit messages, pull request descriptions, issues, review comments | 25 words |

Reference text describes the code as it is now. History belongs in change text only (`C3`).

A code span, a formula, a quotation and a parenthesis each count as one word. A link counts as the words of its text. A sentence that is long because it lists identifiers can stay long.

## Words

- **W1.** Prefer the common word. The table in "Words to avoid" lists words to replace, and "Terms" lists the words that leanVM uses for its own concepts.
- **W2.** Use one term for one concept. Do not vary a term for style: if a paragraph says "child proof", it does not also say "sub-proof".
- **W3.** Give a symbol one meaning across a document. In the leanVM specification every symbol is a macro in `doc/leanvm/preamble/macros.tex`. Check that a letter is free before you use it.
- **W4.** Name code by its identifier in backticks (`verify_execution`, `isa::Prover`) and a file by its path from the repository root. Do not cite a line number in text that outlives the commit.
- **W5.** Write a term in full the first time a document uses it, with its abbreviation in parentheses: "out-of-domain (OOD) sample". The abbreviations in "Terms" need no expansion.
- **W6.** Prefer a direct verb to a phrasal verb when the meaning stays the same: "find" rather than "figure out".
- **W7.** Write English, not Latin abbreviations: "for example", "that is", and the full list instead of "etc.".
- **W8.** Keep one spelling in a document. Where the code has a spelling (`serialize`, `initialize`), the prose uses the same one.

## Verbs

- **V1.** Use the active voice and name the actor: "the verifier rejects the proof", not "the proof is rejected". Use the passive voice only when the actor is unknown or does not matter.
- **V2.** Use a verb for an action, not a noun: "verifies", not "performs verification of".
- **V3.** Write each step of a procedure in the imperative: "Run `cargo testall`."
- **V4.** Give a requirement its strength. "Must" is a requirement and "can" is a possibility. Do not soften a requirement to "should probably".

## Sentences

- **S1.** Review a sentence that is longer than its text type suggests. Split it if two sentences are easier to read.
- **S2.** Give a sentence one topic.
- **S3.** Put a condition before the instruction that depends on it: "If the guest's compiled bytecode changes, bump `PROTOCOL_VERSION`."
- **S4.** Give each pronoun one possible antecedent. If two nouns could be meant, repeat the noun.
- **S5.** Keep the words that a sentence needs: articles, subjects and verbs. Write full forms, not contractions ("does not", not "doesn't").

## Lists and paragraphs

- **L1.** Introduce a list with a sentence that says what the list is and ends with a colon, unless the heading just above it already says so.
- **L2.** Keep the items of a list parallel: the same grammar and the same punctuation.
- **L3.** Number the steps of a procedure when their order matters. Use bullets otherwise.
- **L4.** Give a paragraph one topic, and state the topic first.

## Punctuation and format

- **P1.** Do not use an em-dash or an en-dash in prose. Use a colon, parentheses, a comma or a new sentence. Write a range in words: "1 to 4".
- **P2.** Prefer two sentences to a semicolon.
- **P3.** Do not hard-wrap prose in Markdown or LaTeX. One paragraph is one line. Format Rust with `cargo fmt`, which takes the nearest `rustfmt.toml`. The width is 120 columns at the root, and rustfmt's default of 100 in `bindings/`. rustfmt does not wrap comments, so wrap a comment or a doc comment by hand, at the width of the file around it. Wrap Lean comments and docstrings the same way.
- **P4.** Use backticks for code, commands, paths and identifiers. Use bold for a term where it is defined, for a rule label or for a warning, not for emphasis in running text.
- **P5.** Use parentheses for a reference, an identifier, an abbreviation or a short explanation.

## Claims and evidence

- **C1.** State only what the code, a check you ran or a source you cite establishes.
- **C2.** Keep the strength of a claim: its quantifiers, hypotheses, bounds and model. "Every verifier message has round-by-round error at most `2^-125` after its grind" is a claim about one message. The end-to-end theorem (`formal/Statement/LeanVm.lean`) is a different claim, in the random-permutation model. An adversary that makes at most `Q` permutation queries breaks knowledge soundness with probability at most `knowledgeSoundnessBound Q`, which grows with `Q`. Neither claim is "secure". leanVM is not zero knowledge, so do not call its proofs zero-knowledge proofs.
- **C3.** Reference text describes the present. Words such as "now", "no longer" and "previously" describe a change: move them to the commit message, or rewrite the sentence to state the present fact.
- **C4.** Keep plans, session notes, task numbers and planning codes out of committed text.
- **C5.** Replace a quality claim ("robust", "fast", "efficient") with the fact or the reason behind it.
- **C6.** Do not put a measurement (a time, a size, a speedup) in code, a comment or `AGENTS.md`. Put it in the commit message or the pull request description, with the machine and the command that produced it. Compare schemes and changes by VM cycle counts.
- **C7.** Make each value traceable. A constant names its derivation: the test that pins it, the specification label, or the theorem.
- **C8.** Describe test evidence by what it pins and where its expected values come from. A value that the code under test computed is not a known answer for that code.
- **C9.** Give the reason instead of "clearly", "obviously" or "trivially".

## Code comments and doc comments

- **D1.** Comment only where the code cannot say it: an invariant, a reason, a reference to the specification. Do not restate what the next line does.
- **D2.** Start a doc comment or a docstring with a short summary of what the item does or is, as its user sees it. Keep the voice of the file around it. leanVM uses three forms. A function can take the third person ("Decodes a public key.") or the imperative ("Verify that `proof` shows an execution of `bytecode`."). A returned value, a type or a constant takes a noun phrase ("Why a proof was rejected."). In a new Rust file, prefer the third person for a function, as RFC 1574 does.
- **D3.** Cite the leanVM specification by label (`thm:rbr`, `lem:colweight`, a section label). Labels are an API: crates cite them, so a rename changes every citation.
- **D4.** Put a detail next to the line of code that it describes, not in a header block.
- **D5.** A comment that transcribes a source (the specification, a paper, a standard, or the Rust that Lean mirrors) names the source and says where the code departs from it, and why. In `formal/Statement/`, `F4` limits which sources a comment can cite.

### Rust

The primary references are the [rustdoc book](https://doc.rust-lang.org/rustdoc/how-to-write-documentation.html) and [RFC 1574](https://rust-lang.github.io/rfcs/1574-more-api-documentation-conventions.html). The [Google Rust Style Guide](https://google.github.io/styleguide/rustguide.html#when-and-how-to-write-documentation) is a secondary reference for API contracts, panics and `unsafe` invariants.

- **R1.** After the summary, a public item's doc comment says what a caller needs and the types do not show. That can be what the inputs mean, what the result holds, or an obligation that no type enforces. Then it gives each section that applies:
  - `# Errors` for a `Result`
  - `# Panics` for a panic that an input can reach
  - `# Safety` for the contract of an `unsafe fn`
- **R2.** Give every `unsafe` block a `// SAFETY:` comment that says why the contract holds at that call.

From `bindings/rust/src/xmss.rs`, a public API contract:

```rust
/// Signs a message at a leaf index.
///
/// Never sign two different messages at the same leaf index.
///
/// # Panics
///
/// Panics when none of `2^32` randomizers gives an admissible encoding, which happens with
/// probability below `2^-2954`.
#[must_use]
pub fn sign(&self, message: &Message, leaf_index: LeafIndex) -> Signature {
```

The summary says what the call does. The second paragraph states the caller's obligation, which no type enforces and on which the scheme's security depends. The panic section names the condition and its probability, so a caller can decide not to handle it.

### Lean

The authority for `formal/` is `formal/AGENTS.md`. Where this guide and that file differ, that file holds. The general references are Mathlib's [documentation style](https://mathlib.org/contribute/doc.html) and the docstring section of the [Lean 4 style guide](https://github.com/leanprover/lean4/blob/master/doc/style.md).

- **F1.** After the imports, give each file a module docstring (`/-! ... -/`): a title, then what the file states or proves. A project's root module and each module's docstring say how its proof goes.
- **F2.** Give a definition or a theorem a docstring (`/-- ... -/`). It states the mathematical meaning and every hypothesis that changes that meaning, in prose that reads well in an editor hover. A theorem's docstring is its statement in English.
- **F3.** Put a transcription note or a proof step in an ordinary comment (`--` or `/- ... -/`), next to the line it explains, not in the docstring.
- **F4.** In `formal/Statement/`, a comment describes each definition in its own terms and cites no Rust: no file, crate or Rust item. It can cite Lean names, the specifications in `doc/`, standards, papers and the guest's items. Outside `formal/Statement/`, cite by name, never by line number.

From `formal/Statement/LeanVm.lean`, a theorem's statement:

```lean
/-- **Knowledge soundness in the random-permutation model**, for the extractor `extractor`: an
adversary of at most `Q` queries to `π` and `π⁻¹` (its coins free) breaks soundness with
probability at most `knowledgeSoundnessBound Q`. The extractor must output some valid execution
of the program on the input, not necessarily the one the proof commits to. -/
def KnowledgeSoundness (extractor : StraightLineExtractor) : Prop :=
```

The docstring names the model, what the adversary may do (`Q` queries, its coins free) and the bound, by its Lean name. Its last sentence excludes a stronger reading: the extractor need not output the execution that the proof commits to. It cites no Rust.

## Commit messages and pull requests

`CONTRIBUTING.md` lists what a pull request must contain. These rules cover how to write it:

- **G1.** Write the title as a conventional commit, in the imperative and in lowercase, with no final period: `fix(verifier): reject a proof shorter than its announced size`.
- **G2.** Start the body with what changes and why, in two or three sentences. Then give the evidence.
- **G3.** Give each check as its command and its result. Say what you did not check.
- **G4.** Leave out what the diff already shows.
- **G5.** In a review comment, give one finding: where it is, what goes wrong and in which case, and the change you suggest. Say whether it blocks the merge.

## Mathematics and the specifications

- **M1.** Define a symbol in `doc/leanvm/preamble/macros.tex` and write it through its macro. A sumcheck challenge is `\fc`, and `\rho` is the rate.
- **M2.** In Markdown and in Rust comments, write mathematics in plain text, as the code does: `GF(2^64)`, `2^-125`, `x^64 + x^4 + x^3 + x + 1`. In a Lean docstring, use Lean's notation where the declaration uses it (`π⁻¹`, `ℝ≥0∞`), and a displayed formula where a sentence cannot carry it.
- **M3.** Give each security claim its model and its bound (`C2`).
- **M4.** Keep each `body/NN-*.tex` prefix equal to its section number.

## The checker

`scripts/check-writing.py` runs PolyFun's writing checker on Markdown and on Lean comments, not on Rust or LaTeX. It suggests where rules `W1`, `W6`, `W7`, `S1`, `S5` and `C3` may apply. A suggestion is a prompt to read the passage again, not a verdict. Leave clear, correct text as it is. `CONTRIBUTING.md` gives the commands. The checker's `W1` message names PolyFun's `writing-vocabulary.md`, which here is the "Vocabulary" section.

## Vocabulary

### Terms

leanVM uses these terms with these meanings. The right column gives forms to avoid.

| Term | Meaning | Not |
| --- | --- | --- |
| leanVM | the VM, its proof system and this repository | LeanVM, Lean VM |
| leanXMSS, leanSPHINCS | the hash-based signature schemes that leanVM aggregates | LeanXMSS, LeanSPHINCS |
| LeanDA | the Reed-Solomon blob encoding, its commitments and membership vectors | |
| `K`, `E` | the fields `GF(2)[x]/(x^64 + x^4 + x^3 + x + 1)` and `K[y]/(y^2 + x*y + 1)` | |
| word | one element of `E`, the content of one memory cell | |
| claim | a statement that aggregation proves: a `(pubkey, message)` pair, or a LeanDA blob encoding | |
| child proof | a proof that an aggregation step takes as input | sub-proof |
| leaf | Three meanings, so say which. In `recursion`, a proof of claims that takes no child proof. In the bus, a leaf of a GKR tree (`lean_vm_core::leaf`). In a signature scheme, a Merkle leaf (`leaf_index`). | |
| guest | `guests/lean_ethereum.py`, the zkDSL program whose execution leanVM proves, and which verifies the claims and the child proofs | |
| stable prover, experimental prover | the two prover trees, `crates/stable_prover/` and `crates/experimental_prover/` | |
| tier | a copy of the experimental prover compiled for a CPU's features | |
| the three verifiers | the Rust verifier (`crates/verifier`), the Lean verifier (`formal/Statement/Verifier/`) and the recursive verifier (the guest) | |
| cycle | one step of the VM's execution. The benchmarks report cycle counts, and schemes and changes are compared by them | |
| grind | the proof of work bound to a verifier message, in bits | |
| Keccak-256 | Ethereum's Keccak-256, not SHA3-256 | Keccak256, SHA-3 |
| Fiat-Shamir | the transform from the interactive protocol | Fiat Shamir |
| GKR, NTT, PCS, WHIR, zkDSL | known abbreviations, written without expansion | |

### Words to avoid

The table lists words that often hide a simpler word or a missing fact. Replace a word only when the replacement keeps the meaning. Rewrite the sentence when no direct replacement works:

| Avoid | Use |
| --- | --- |
| "utilize", "leverage", "make use of" | use |
| "in order to" | to |
| "prior to", "subsequent to" | before, after |
| "in the event that" | if |
| "a number of", "various" | the number, or "some" if the number is not known |
| "robust", "seamless", "comprehensive", "powerful", "elegant", "crucial", "blazing" | the fact or the reason (rule C5) |
| "clearly", "obviously", "trivially", "basically" | the reason, or nothing (rule C9) |
| "it is worth noting that", "it is important to note that" | nothing |
| "zero-knowledge proof", "zero knowledge proof" | proof: leanVM is not zero knowledge (rule C2) |
| "used to", "no longer", "previously", "formerly", "currently", "recently", "now", "new" | in reference text, the present fact (rule C3) |

The checker skips "now" and "new" because they also have present-tense uses. Check them by reading.

## Examples

The examples are illustrative. Each shows a passage before and after an edit, and the rules that the edit applies.

A doc comment that tells history and claims a quality (`C3`, `C5`, `C6`):

> Before: `/// Now uses the new batched path, which is much faster (2x on Zen 4).`
>
> After: `/// Batch the openings of every stacked claim into one WHIR opening.`

The measurement moves to the commit message.

A sentence that hides its actor and joins two topics (`V1`, `S2`, `P2`):

> Before: "The guest's constants are derived from the stable tree; this is required since the term order must match."
>
> After: "`aggregation` derives the guest's constants from the stable tree. The guest's arrays follow the term order of `lean_vm_core::leaf`."

A step that states a condition after the instruction (`S3`, `V3`):

> Before: "Bump `PROTOCOL_VERSION`, in case old proofs stop verifying."
>
> After: "If proofs made before the change stop verifying, bump `PROTOCOL_VERSION`."

A claim that loses its strength (`C2`):

> Before: "The aggregation is proven secure in Lean."
>
> After: "For one aggregation step, `formal/Statement/Theorems.lean` states that every valid execution of the guest decodes to a statement whose digest is the public input, and a witness that holds it (`guestKnowledgeSoundness`). Like every end statement there, it is proved in the random-permutation model."
