# Contributing to leanVM

[`AGENTS.md`](AGENTS.md) gives the layout, the commands, what must change together and the skills for agents (`.agents/skills/`). The Lean proofs have their own rules in [`formal/CONTRIBUTING.md`](formal/CONTRIBUTING.md).

## The change

- One topic per pull request.
- A new check must have a test that it fails, unless it is trivial.
- Do not edit generated files. Run their generator.
- Keep plans, session notes and scratch files out of the repository.
- Keep the change minimal and simple.

## Security and simplicity before speed

Security comes before performance. The verifiers, the guest and the signature schemes stay simple enough to check. **A change that removes code, cleans up or simplifies is particularly welcome.**

## The pull request

- The title is a conventional commit (`feat:`, `fix:`, `docs:`, ...), which `pr-title.yml` checks. A breaking change takes `!` (`feat!:`, `fix!:`): a change to a public API or a stored format (keys). A protocol break takes `feat(protocol):` instead (Versions, below).
- Tell which AI agents wrote which parts, and which parts have been human reviewed.
- Give each check you did with its result. Tell which checks you did not do.
- Keep the description simple and concise. Be straightforward and use simple English.

## Versions

- Bump `PROTOCOL_VERSION` (`crates/aggregation/src/lib.rs`) when old proofs or signatures stop verifying or aggregating: a change to the protocol, the proof's bytes, a scheme's signatures or keys, or the guest's bytecode. When the guest changes, the test `protocol_version_pins_the_guest` fails until you bump it and update the guest's Fiat-Shamir IV it pins.
- release-please sets the bindings' version from the pull request titles. Before 1.0, a `feat` title (`feat(protocol):` included) or a `!` moves the minor version (0.19 to 0.20), and a `fix:` title the patch version (0.19.0 to 0.19.1).

## Security issues

leanVM is not in production yet: report security issues openly, in an issue or a pull request. [`SEVERITY.md`](SEVERITY.md) says how we classify them.

## Writing

These rules cover all prose: documents, `AGENTS.md` and the skills, Rust and Lean comments, the LaTeX specifications, commit messages, pull requests, issues and reviews. Many readers do not read English as a first language and arrive at one paragraph from a search: write so that such a reader can understand that paragraph and act on it.

### Words

- **W1.** Prefer the common word: "use", not "utilize" or "leverage"; "to", not "in order to"; "before", not "prior to".
- **W2.** Use one term for one concept, the ones in "Terms" below. Do not vary a term for style.
- **W3.** Name code by its identifier in backticks (`verify_execution`) and a file by its path from the repository root. Never cite a line number in text that outlives the commit.
- **W4.** Write a term in full the first time a document uses it, with its abbreviation in parentheses: "out-of-domain (OOD) sample". The abbreviations in "Terms" need no expansion.
- **W5.** Prefer a direct verb to a phrasal verb: "find", not "figure out".
- **W6.** Write English, avoid Latin abbreviations when possible.
- **W7.** Keep one spelling in a document. Where the code has a spelling (`serialize`), the prose uses it.

### Verbs and sentences

- **V1.** Use the active voice and name the actor: "the verifier rejects the proof". Use the passive only when the actor is unknown or does not matter.
- **V2.** Use a verb for an action, not a noun: "verifies", not "performs verification of".
- **V3.** Write each step of a procedure in the imperative: "Run `cargo testall`."
- **V4.** Give a requirement its strength: "must" is a requirement, "can" a possibility. Do not soften a requirement to "should probably".
- **S1.** Split a long sentence when two read more easily. A sentence that lists identifiers can stay long.
- **S2.** Give a sentence one topic.
- **S3.** Put a condition before the instruction that depends on it: "If the guest's bytecode changes, bump `PROTOCOL_VERSION`."
- **S4.** Keep the words a sentence needs (articles, subjects, verbs), and write full forms: "does not", not "doesn't".

### Lists and paragraphs

- **L1.** Introduce a list with a sentence that ends with a colon, unless the heading just above says what the list is.
- **L2.** Keep the items of a list parallel: the same grammar and the same punctuation.
- **L3.** Number the steps of a procedure when their order matters. Use bullets otherwise.
- **L4.** Give a paragraph one topic, and state it first.

### Format

- **P1.** No em-dash or en-dash in prose: use a colon, parentheses, a comma or a new sentence. Write a range in words: "1 to 4".
- **P2.** Prefer two sentences to a semicolon.
- **P3.** Never hard-wrap prose in Markdown or LaTeX: one paragraph is one line. rustfmt (120 columns at the root, 100 in `bindings/`) does not wrap comments: wrap Rust and Lean comments by hand, at the width of the file around them.

### Claims

- **C1.** State only what the code, a check you ran or a source you cite establishes.
- **C2.** Keep the strength of a claim: its quantifiers, hypotheses, bounds and model. Not "the aggregation is proven secure in Lean", but which theorem states what, in which model. leanVM is not zero knowledge: do not call its proofs zero-knowledge proofs.
- **C3.** Reference text (documents, doc comments, the specifications) describes the present. "Now", "no longer" and "previously" describe a change: move them to the commit message, or state the present fact.
- **C4.** Keep task numbers and planning codes out of committed text.
- **C5.** Never put a measurement (a time, a size, a speedup) in code, a comment or `AGENTS.md`. It goes in the commit message or the description, with the machine and the command.
- **C6.** A constant names its derivation: the test that pins it, the specification label or the theorem.
- **C7.** Describe test evidence by what it pins and where its expected values come from. A value that the code under test computed is not a known answer for that code.

### Comments and doc comments

- **D1.** Comment only where the code cannot say it, and concisely: an invariant, a reason, a citation of the specification. Do not restate what the next line does.
- **D2.** Start a doc comment or a docstring with a one-line summary of what the item does or is, in the voice of the file around it. In a new Rust file, a function's summary takes the third person: "Decodes a public key."
- **D3.** Cite the leanVM specification by label (`thm:rbr`, `lem:colweight`, a section label). Labels are an API: crates cite them, so a rename changes every citation.
- **D4.** Put a detail next to the line of code it describes, not in a header block.
- **R1.** After the summary, a public Rust item's doc comment says what a caller needs and the types do not show, such as an obligation no type enforces. Then `# Errors` for a `Result`, `# Panics` for a panic an input can reach, `# Safety` for an `unsafe fn`'s contract.
- **R2.** Give every `unsafe` block a `// SAFETY:` comment that says why the contract holds at that call.
- **F1.** After the imports, give each Lean file a module docstring (`/-! ... -/`): a title, then what the file states or proves.
- **F2.** Give a non-trivial definition or theorem a docstring (`/-- ... -/`) that states its meaning and every hypothesis that changes it, in prose. A theorem's docstring is its statement in English. When the code reads naturally and is simple to understand, it needs no docstring (D1), except an end statement.
- **F3.** Put a transcription note or a proof step in an ordinary comment next to its line, not in the docstring.
- **F4.** In `formal/Spec/` and `formal/Security/`, a comment cites no Rust (`formal/AGENTS.md`, "Statement"). Elsewhere, cite by name. [`formal/CONTRIBUTING.md`](formal/CONTRIBUTING.md) and [`formal/AGENTS.md`](formal/AGENTS.md) hold the rest for `formal/`.

### Mathematics and the specification

- **M1.** Define a symbol in `doc/leanvm/preamble/macros.tex` and write it through its macro, with one meaning across the document. Check that a letter is free first. A sumcheck challenge is `\fc`, and `\rho` is the rate.
- **M2.** In Markdown and in Rust comments, write mathematics in plain text, as the code does: `GF(2^64)`, `2^-125`, `x^64 + x^4 + x^3 + x + 1`. In a Lean docstring, use Lean's notation where the declaration uses it (`π⁻¹`, `ℝ≥0∞`).
- **M3.** Keep each `body/NN-*.tex` prefix equal to its section number.

### Reviews

- **G1.** A review comment gives one finding: where it is, what goes wrong and in which case, the change you suggest, and whether it blocks the merge.

### Terms

| Term                               | Meaning                                                                                                                                                                                                  | Not                   |
| ---------------------------------- | -------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | --------------------- |
| leanVM                             | the VM, its proof system and this repository                                                                                                                                                             | LeanVM, Lean VM       |
| leanXMSS, leanSPHINCS              | the hash-based signature schemes that leanVM aggregates                                                                                                                                                  | LeanXMSS, LeanSPHINCS |
| LeanDA                             | the Reed-Solomon blob encoding, its commitments and membership vectors                                                                                                                                   |                       |
| leanPCS                            | the polynomial commitment on leanVM's WHIR, with its own parameters                                                                                                                                      | LeanPCS, Lean PCS     |
| leanPCS statement                  | the 40-byte hash of an ordered list of 1 to 64 leanPCS claims                                                                                                                                            |                       |
| memory word                        | one element of `E`, the content of one memory cell                                                                                                                                                       |                       |
| child proof                        | a proof that an aggregation step takes as input                                                                                                                                                          | sub-proof             |
| guest                              | `formal/Proofs/lean_vm/LeanVM/Guest/Program/`, the Lean DSL program whose execution leanVM proves, and which verifies the claims and the child proofs                                                    |                       |
| prover                             | the crates of `crates/prover/`, compiled once more per CPU tier in `crates/tiers/`                                                                                                                       |                       |
| grind                              | the proof of work bound to a verifier message, in bits                                                                                                                                                   |                       |
| Keccak-256                         | Ethereum's Keccak-256, not SHA3-256                                                                                                                                                                      | Keccak256, SHA-3      |
| GKR, NTT, PCS, WHIR                | known abbreviations, written without expansion                                                                                                                                                           |                       |

Leave clear, correct text as it is: these rules are not a reason to rewrite it.
