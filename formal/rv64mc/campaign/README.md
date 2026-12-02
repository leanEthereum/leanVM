# Start here: the `MainSpecT` campaign handoff

This folder lets an agent with no prior context continue the campaign. Read this file, then `PROVING.md` (how one function is proved total), `PARALLEL.md` (how the work is split across parallel workers and merged) and `REVIEW.md` (how each piece of work is checked before it is merged). Everything here is working material, not part of the proof: delete `formal/rv64mc/campaign/` before PR #878 leaves draft.

## The goal in one paragraph

`formal/rv64mc` compiles the leanVM verifier (`crates/verifier`, a `no_std` copy) to an RV64IM binary, lifts every function of the binary into Lean (`Rv64mc/Gen/`, generated, gitignored), and proves facts about the binary. PR #878 (branch `formal/rv64mc-safety`, draft, stacked on PR #822) adds **total correctness**: the end theorems `rv64_halts_of_main` (`Rv64mc/Final/EndT.lean`: on every input of fewer than `2^16` words the binary halts with exit code 0, 1 or 2, never trapping, faulting or looping) and `rv64_boolVerdict` (`Final/Headline.lean`) were proved conditional on `main`'s total contract `MainSpecT` (`Rv64mc/Final/MainSpecT.lean`). The campaign proved `MainSpecT` bottom-up: a total contract (`HoldsT`, `Rv64mc/Core/HoldsT.lean`) for each of the 229 functions `main` reaches, each instantiated at the binary (a `Table` theorem) with its callees' instances, until `main`'s instance gave `MainSpecT`; with the static-data facts checked on the image, `HaltsSafely image` now holds with no hypothesis (`Final/HaltsSafelyImage.lean`: `rv64_haltsSafely_image`). `rv64_boolVerdict` still needs `MainSpecB`.

## Where it stands

- The ledger is `formal/rv64mc/notes/total-status.md`: a summary, the open hypotheses (the legend at the top), "Obligations on functions not yet total" (what a future caller's proof must discharge), "Owed by contracts already total" (functional facts left out of safety contracts), and one row per function (`| height | idx | function | instructions | class | total? | module | Table theorem | open hypotheses |`).
- **All 229 functions are total** (20878 instructions), each with a `Table` instance whose open hypotheses are environment facts only (words or tables in the binary's static data, listed in the legend). `MainSpecT` holds at the image (`Final/MainSpecTProof.lean`: `mainSpecT_image`, from `Table/MainT7.main`) and so does `HaltsSafely image` (`rv64_haltsSafely`), over 39 static-data facts; `env`'s two allocator facts hold by `rfl`. The 39 facts hold at `env` by the kernel's evaluation of checks on the image (`Final/EnvFacts.lean`), so `HaltsSafely image` holds with no hypothesis (`Final/HaltsSafelyImage.lean`: `rv64_haltsSafely_image`). Waves 6f and 6g were reviewed in wave 7, and every wave-7 merge was reviewed (`defences/runW7*.md`).
- **Next**: remove the superseded declarations the notes list (walk's first attempts, duplicate keep lemmas); then a full `LEAN_ABORT_ON_PANIC=1 lake build Rv64mc`. `rv64_safeVerdict` and `rv64_boolVerdict` still need `MainSpec` and `MainSpecB`. `Final/EndT.lean`'s and `EndStatement.lean`'s docstrings still call `MainSpecT` the one hypothesis: update them when those files may be edited.
- **Unfinished files** are in `wip/` (outside the Lean library, so the build ignores them), each described in `wip/README.md`.

## Setup

On a machine prepared from the handoff archive (`HANDOFF.md` in the archive), steps 1 and 2 are done by its `install.sh`.

1. Toolchain: elan (the `lean-toolchain` files pin Lean `v4.36.0`), git, Python 3. Rust (rustup; the guests' `rust-toolchain.toml` files pin the nightly and its components) is needed only to generate a lift: today's, which this campaign never regenerates, and the faithful image's (`Rv64mc/GenF/`), which only the faithful campaign (branch `formal/rv64mc-faithful`) reads. `formal/rv64mc/README.md` is the project's own documentation; read its "Trusted" and "Layout" sections.
2. `Rv64mc/Gen/` (gitignored) is the lift every proof is against. Take it from the archive (`Gen.tar.gz`, unpacked in `formal/rv64mc/Rv64mc/`) or generate it (`scripts/regen.sh --legacy` builds the legacy guest with Rust and lifts it, `--check` verifies the binary against the committed `image.sha256`; `scripts/type-layouts.sh --legacy` writes `Gen/Layouts.lean`). Never edit or delete it afterwards, and never run `regen.sh --legacy` again during the campaign (`regen.sh` alone writes the faithful image's `Rv64mc/GenF/`, which no proof of this campaign imports). On `formal/rv64mc-faithful`, also generate `Rv64mc/GenF/` with `scripts/regen.sh` (it builds `guest/`; `--check` verifies the binary against `imageF.sha256`) and `scripts/type-layouts.sh` (`GenF/Layouts.lean`, namespace `Rv64mc.GenF.Layouts`), or unpack it from the archive if one holds it beside `Gen`.
3. Packages: `cd formal/rv64mc && lake exe cache get` (Mathlib's build), which also clones the other requirements at `lake-manifest.json`'s commits; they build once.
4. Build: `LEAN_ABORT_ON_PANIC=1 lake build Rv64mc`, which needs `Rv64mc/Gen/` only; on `formal/rv64mc-faithful`, `lake build Rv64mcFaithful` builds the faithful image's checks, which need `Rv64mc/GenF/` (CI sets the variable so that a Lean panic fails the build instead of continuing with a default term). Lake 5 runs about 32 Lean processes at once and has no `-j`: give it at least 32 GB, or build in import order a few modules at a time (`python3 campaign/scripts/topo.py . > campaign/topo.txt` writes the order).
5. `python3 campaign/scripts/callgraph.py . campaign/cg.json` writes the call graph from the lift (function index, instruction count, height above the leaves, loop back-edges, callees). `plan.py` and `frontier_now.py` read it. It is gitignored: never commit what a script writes.
6. Optional: the Lean language server through an MCP server (`lean-lsp-mcp`; `claude mcp add lean-lsp -- uvx lean-lsp-mcp`, which needs `uv`) makes each check incremental (`PROVING.md`, "Iterating").

## Pushing from a machine without GitHub access

The working machine commits; another machine pushes. On the working machine, `formal/rv64mc/campaign/transfer/export.sh <file>.bundle` packs every local branch's commits that no remote-tracking branch has; copy the file over (`scp`); on the pushing machine, `formal/rv64mc/campaign/transfer/import-push.sh <file>.bundle` fetches and lists them, and `… --push` pushes each branch to `origin` (fast-forward only; a diverged branch is refused). After a push, `git fetch origin` on the working machine (the repository is public) so that the next export holds only new commits. Pull request text (titles, descriptions) cannot be set from the working machine: write it to a file, copy it over with the bundle, and apply it on the pushing machine (`gh api -X PATCH repos/leanEthereum/leanVM/pulls/878 -F body=@<file>`).

## The loop

1. Pick work from `plan.py`'s output, by track (`PARALLEL.md`). One worker per track, each in its own git worktree on its own branch from the current head of `formal/rv64mc-safety`.
2. The worker proves its functions in order (`PROVING.md`), one commit per function (its proof module, its `Table` instance, its row in `total-status.md`, any new obligation or open hypothesis), and writes a defence (`REVIEW.md`).
3. A reviewer that did not write the code reviews the diff and the defence (`REVIEW.md`); the worker fixes; repeat until no important finding is left (at most three rounds).
4. The coordinator merges the branch into `formal/rv64mc-safety` (`PARALLEL.md`, "Merging"), recounts the summary, builds the new modules, pushes, and starts the track's next batch from the new head.

## Rules that bind every change

- No `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide` or `implemented_by` in a committed `.lean` file under `Rv64mc/` (the library builds every file there: `lakefile.toml`'s `globs = ["Rv64mc.+"]`). Unfinished work goes in `campaign/wip/`.
- No existing statement changes: `Holds`, `HoldsT`, `TContract`, `Total`, `MainSpec*`, the end theorems, `EndStatement.lean`, existing specs and proofs. New proofs go in new modules; a second contract of a function sits beside the first (`…OwnT`, `…AlT`, `…SafeT`) with a proof relating them where one follows from the other.
- Every `Table` theorem has a `#guard_msgs in #print axioms` block pinning `[propext, Classical.choice, Quot.sound]` or fewer.
- No raised `maxHeartbeats` without a comment saying why and a measurement behind the value.
- Style (`formal/AGENTS.md`, the repository's `AGENTS.md`): a module docstring (what it proves, main definitions, main results); comments only where necessary; no measurements in comments; no em-dashes or en-dashes anywhere; Lean lines at most 120 columns (Markdown is never hard-wrapped); one symbol, one meaning.
- Commits: conventional messages (`feat(formal): …`, `docs(formal): …`), ending with a `Co-Authored-By:` trailer naming the model that wrote them. Merges into `formal/rv64mc-safety` are `--no-ff`. Do not push to `main`; do not rebase the PR branch (others have its commits).
- Keep the repository's public text neutral: no personal data, no unpublished security findings.

## Contents

| path | what |
| --- | --- |
| `README.md`, `PROVING.md`, `PARALLEL.md`, `REVIEW.md` | this guide |
| `transfer/export.sh`, `transfer/import-push.sh` | carry commits from a machine that cannot push to one that can ("Pushing from a machine without GitHub access") |
| `scripts/lean-slot.sh` | runs a Lean command in one of a fixed number of host-wide slots under a memory cap (`PARALLEL.md`, "Resources") |
| `scripts/plan.py` | the remaining functions by track, with what each waits on |
| `scripts/callgraph.py` | writes `cg.json` from `Rv64mc/Gen/` |
| `scripts/frontier_now.py` | the functions whose callees are all total |
| `scripts/sites2.py <name>` | every call site of a function in the lifted templates, with the instructions before it (run from `formal/rv64mc`), to check a precondition at each |
| `scripts/sites.py` | an older, shorter variant of `sites2.py` |
| `scripts/topo.py` | the library's modules in import order |
| `scripts/resolve.py` | resolves the recurring merge conflicts in `README.md` and `notes/total-status.md` |
| `briefs/` | every wave's brief, the task text each worker got; `taskW6f.md` and `taskW6g.md` are the latest and the best templates (they name the old host's worktree paths and memory caps: substitute yours) |
| `defences/` | every wave's defence: decisions, evidence, what was left and why. The richest record of what was tried |
| `backlog.md` | open items outside the wave lists |
| `waves.md` | a snapshot of the call graph by height with each function's partial-proof class (A: proved partially at the binary, C: a spec only, D: nothing) |
| `skill/implement-review-lifecycle/` | the Claude Code skill and workflow script the waves ran under (optional: `REVIEW.md` describes the same process without it) |
| `wip/` | unfinished proof files and what each needs |
