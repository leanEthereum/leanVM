# Wave 8, track P4 (spec audit), one batch

Worktree `/home/devops/leanEthereum/leanVM-t2`, branch `formal/rv64mc-partial-p4`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8p4/DEFENCE.md`. Read `W8common.md` first, then `scope-mainspec.md` sections 1.3, 3 and Appendix A, `notes/status.md`, `campaign/backlog.md`, `defences/runFixCopy.md`, `Table/CopyScratch.lean`.

Partial proofs take callee specs as hypotheses, so a wrong spec is found only after its callers were proved against it. This track checks and corrects specs before the proof tracks use them. Proofs of function bodies are not yours, but each corrected spec must be checked at every call site.

## List, in order

1. **`DigestPost`'s frame** (`Spec/Hash/Keccak.lean`, used by `keccak_hash` 122, Merkle 119 to 121, `Input::digest` 5): decide by a concrete run, as `Table/CopyScratch.lean` did for `memcpy`, whether the templates keep scratch below the entry's stack pointer; if the frame is false, write the corrected second contract (bytes apart from that stack) and say which callers must move.
2. **The known-wrong specs**: corrected second contracts for `multilinear_eval::<K>` 59 (the image's specialized copy: two `K`s and one `E` by value), `ring_coefficients` 133 and `ring_target` 134 (the registers the template actually reads), and stack-slice partial contracts for `dot` 28, `eq_eval` 98, `poly_eval` 108, `index_mle` 156, `padding_weight` 164, `ring_psi` 135 (as the total side's `DotOwnT`, `EqEvalOwnT` did), each proved from the existing proof where the body is the same, with `Table` theorems. Windowed preconditions are allowed (`W8common.md`).
3. **Every other class-C spec**: for each of the 66, read its template's entry and its every call site (`python3 campaign/scripts/sites2.py <name>`) and say whether `Pre` reads the registers and memory the template uses and whether each caller can meet it; a table in the defence, one row per spec, verdict `ok`, `fix` (with the corrected statement written as a second contract if small) or `unclear`.
4. If budget remains: specs for the level 1 to 3 class-D functions the first proof tracks need (`scope-mainspec.md` 5's P3 and P5 lists), stated against the Model and checked at their call sites.
