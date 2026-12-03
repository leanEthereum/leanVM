# QRPM sponge milestone: shared plan and contracts

Lean project `formal/quantum/` (Lean v4.35.0, Mathlib v4.35.0, VCVio 5f9baf12). Paper: Alagic, Carolan, Majenz, Tokat, ePrint 2025/731 (arXiv 2504.16887v2), "The Sponge is Quantum Indifferentiable". Full text: https://arxiv.org/html/2504.16887v2 (Sections 4-6, Appendix B).

## Done
- `Quantum/Model.lean`: QRPM (`qrpmSpec`, `permutationRuntime`, `qrpmEvalDistMap`).
- `Quantum/Decomposition.lean`: `φ = ω_h ∘ σ_k' ∘ π ∘ σ_k` (`spongePerm`, `capacityRound`, `rateRound`) is exactly uniform (`qrpmEvalDistMap_eq_spongePerm`).
- `Quantum/Sponge/Database.lean`: the shared definitions `Dbs`, `IsTail`, `HasTail`, `IP`, `Good`, `Extends`, `rateCount`, `pairCount`, `PermGood`. Do not change these definitions without the integrator's agreement; add lemmas in your own module.

## Conventions (formal/AGENTS.md and the root AGENTS.md)
- Files use the module system: first line `module`, then `public import ...`, then `@[expose] public section`, closed by `end` at the end of the file (see Quantum/Model.lean).
- `warningAsError = true`: unused variables, unused section variables (`omit ... in` or scope the `variable`s), deprecations all fail the build.
- No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `#exit`, `set_option debug.*`. A proof needing more than default `maxHeartbeats` is slow for a reason: restructure first; if unavoidable, `set_option maxHeartbeats N in` on that declaration only.
- Docstrings and comments concise; no em-dashes or en-dashes; no measurements in comments; never hard-wrap prose in Markdown.
- Do not commit; do not edit files other than the ones your task names. The integrator wires imports into `Quantum.lean`, `check-all.sh` and CI.

## Plan
1. (A1) `Quantum/Sponge/PermTail.lean`: uniform `π` is `PermGood` except with small explicit probability.
2. (A2) `Quantum/Sponge/Combinatorics.lean`: Lemma 5.12 counts, monotonicity, and the single-update bad-event counts (Lemmas 5.14, 5.16, 5.18, with the pair condition the paper omits).
3. (A3) Collision and preimage predicates (paths reaching outputs) and their single-update counts (Lemma 6.6 per-query cases).
4. (Q) Transition-capacity framework on VCVio's compressed oracle; reduction of a QRPM adversary to one over h, k, k' given π (Lemma 6.2); assembly into Cor 6.13 / 6.14 with explicit constants.
5. (S, after the sponge milestone) The signature schemes, both routes, so their quantum bounds can be compared:
   - first, direct in the QRPM: the hash properties leanXMSS and leanSPHINCS need (from their straight-line reductions to tweakable-hash properties) as further database predicates through the same framework;
   - then, quantum indifferentiability (Thm 7.22) plus QROM proofs of the schemes.
   - Scout finding (an internal working note, not included): the classical leanXMSS/leanSPHINCS proofs are direct ROM game arguments (log inspection, programming, potentials), not reductions to named hash properties, so the quantum versions re-prove the schemes with compressed-database predicates (seed hits, hidden chain hits, fixed-address target collisions, encoding/target-sum markers, FORS coverage). Most hash calls are one Keccak-f block (64-93 bytes); WOTS leaf compression is 8 blocks, FORS roots 4. Start with XMSS basic predicates.
   - Indifferentiability blueprint and the paper's issues: an internal working note (not included).

## Kernel traps on the concrete Keccak types (collected; read before writing proofs)
- Sums over all functions/permutations/tables: prove manipulations over abstract types and apply them with named summands; never let two `c • ∑ …` sides differ syntactically (even an unreduced `(fun _ ↦ f) t`).
- Never unfold `Function.update` in pairs, `rfl` across different construction paths, or `Finset.filter` membership on the 512-bit capacity / 1088-bit rate; use apply lemmas and generic statements.
- `Finset.mem_univ b` over large or structured `Fin` products recurses: `by simp`, or `attribute [local irreducible] Fin.fintype`.
- `ring`/`sq`/`^ 2` on concrete `Fintype.card` terms makes the kernel evaluate the card: abstract helpers.
- `congr 1` on sums over large types recurses: `congrArg`.
- Named binders of type `x ∈ univ.filter …` over huge types trip the `constructorNameAsVariable` linter: use `_`.
- Membership in a large `Finset` defined by filter: make it `@[irreducible]` with a `mem_…` lemma.
- Name instances explicitly (anonymous instance names collide across modules).
- Scratch files: `find formal/quantum -iname '*scratch*' -not -path '*/.lake/*'` must be empty before finishing.
- Fintype of products of big types (`(SeedIdx → Z) × (SeedIdx → Z)`, `Equiv.Perm (X × Z) × …`, `CTab RLabel`) fails to synthesize though each factor does: declare named instances (`instFintypeSeedSlot`, `instFintypeCoinSlotsRLabel`). `Fintype.card_prod` on them recurses: use abstract lemmas.
- A def whose body is `(…).trace.re` recurses when unfolded against `Complex.re (…)` at Keccak sizes: write it inline. Membership over `univ \ B` for `HPos`: use an `agree_univ_sdiff`-style helper.
- Comparing `Option.elim (some b) 0 f` against a `diagMass` term makes the kernel unfold `diagMass` and recurse: abstract lemma. Membership in Events' bad sets with a differently-elaborated database argument recursed: wrap facts in named predicates. `rw` fails across `(runtimeR m0R).D` vs `HwReg X Z Mem`: state helpers over `HwReg`, use `Eq.trans`/`congrArg`. `lake env lean` on one module can report success falsely after HEAD changes: use `lake build`.
- `if h : ∃ lab : RLabel, …` under `open Classical` picks the Fintype enumeration instance and hangs the kernel: write `@dite _ _ (Classical.propDecidable _)`. With `haveI := Classical.decPred _` before an `exact`, max recursion can occur: use the `classical` tactic.
- A definition whose body is `(honestEval …).2` (like XMSS's `signReads`) makes the kernel run the whole SPHINCS signer when unfolded against that projection: `rfl` times out, `unfold` hangs. State congr lemmas on the `.2` form directly; no `signReads`/`keygenReads` defs for SPHINCS.
- Never make the unifier compare `(a, cwSel …).2` (or `(a, cwUpd …).2`) with `cwSel …` (SPHINCS): lazy delta unfolds `cwSel` before the projection and evaluates the decision on `TargetSum.base2bDigits` (200k-heartbeat timeout). Rewrite with `snd_pair` or use `congrArg (Prod.mk a)`.
- At `Message` (a `BitVec`), `∀`/`∃` over labels are decided by BitVec's own instances, not Fintype's: restating a generic condition at `Message` mismatches and hits max recursion. State stages over an abstract label type `J` and instantiate at the end; filter with a named predicate under classical decidability.
- `open scoped Classical` at section level silently supplies classical `DecidableEq` where no structural one is in scope (same recursion); keep it per declaration (`open scoped Classical in`).
- A named hypothesis whose type is Finset membership in `forsNeed idx lv` (or anything containing `needUnion (forsSlots idx lv)`) hits max recursion (the concrete FORS slot list is evaluated), even `(hq : q ∈ forsNeed idx lv) := hq`, plus a `constructorNameAsVariable` linter failure. State as `∀ q ∈ forsNeed idx lv, P q` and prove through an abstract `needUnion` lemma; keep such hypotheses unnamed.
- (SPHINCS FORS) Remedy for the forsNeed/forsSlots recursion: `attribute [local irreducible] forsNeed forsSlots` in modules that bind `x ∈ forsNeed …`/`x ∈ forsSlots …`.
- Wrapping the realized verification read program `realizeT v (readLiftQ goodAll (readsProgram …))` in a `def` made the kernel check against it fail with "(kernel) deep recursion" even at maxRecDepth 200000 (instance proofs abstracted into `_proof_n` inside `ZMod.fintype`?); the same term inline builds in seconds. Write such programs inline (file-local notation), not as defs.
- `set B := Bad …` in a proof duplicated the DecidablePred instance (max recursion); `set` the projector matrix instead (`set Q := hwProjector …`).
- Never let the kernel compare non-identical closed ℕ terms under +/* (e.g. `card Z * ∑ z : DY …` against a generic lemma's instance at another type): `reduce_nat` evaluates `Fintype.card`. Mismatches at the ENNReal level are fine; restate the ℕ side abstractly.
- Fidelity of a hash-parametric scheme copy: one top-level `rfl` hits max recursion (unfolds `buildTree … layerHeight`, `otsSignFrom … 2^32` on literals); prove per definition, structurally recursive defs with a variable argument by induction; close matcher differences with a final `rfl`; avoid rewriting through `digestsPayload` (Digest vs BitVec (8*16)), use abstract length lemmas.
- `xmssRom.verify` (and other scheme ops) in unification with non-syntactically-equal arguments: whnf unfolds the scheme and times out; use `attribute [local irreducible] xmssRom`.
- `Fintype.card α ^ N` lemma instantiated at a concrete type with a concrete large `N` (e.g. `encodingAttemptLimit`) times out in the kernel: state for variable `N`, instantiate after.
- In a structure field (e.g. `Sources`), `if h : ∃ p : Pos, …` or `filter (∃ p, …)` under `open Classical` hangs the kernel: write `@dite _ _ (Classical.propDecidable _)` explicitly. Wrapping a concrete read program in a `def`, or an `abbrev` for a log type compared against its expansion, can trigger kernel deep recursion: inline via `local macro` / use `notation`.
- Kernel deep recursion when feeding a concrete support fact into a decompression lemma at a concrete program branch: prove an abstract lemma over a generic prefix/reads/predicates (facts as hypotheses), then instantiate in one `exact`.
