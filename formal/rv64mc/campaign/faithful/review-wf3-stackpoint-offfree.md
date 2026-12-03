# Review of e2d0225ff1: `StackPointPre` gains `OffFree` for a nonempty point

Scope: the diff of `e2d0225ff1` only (worktree `leanVM-t9`, branch `formal/rv64mc-faithful-wf3`). Read-only; `lake build --no-build Rv64mcFaithful.ProofF.Shared.Contracts.ExtendClaims` replays, rc 0, so the pinned `#print axioms` (`[propext, Classical.choice, Quot.sound]`) holds on the committed files (no local modification of them).

**Verdict: accept.** No critical or major finding. Four minors, none blocking the freeze.

## (1) Is the conjunct what `ConcatSliceEC`'s `Pre` needs at the call? Yes

Read against `Rv64mc/GenF/Tmpl/Verifier/Multilinear/Placement/StackPoint.lean`:

- Address. Instructions 63 to 66 store `x12, x13, x8, x18` at `sp+0, +8, +16, +24`; 67 to 70 call `concat` with `a1 = sp`, `a2 = 2`. So `ss = [pt, selector]` and slice 0's pointer word is `x12`. On the `d = 0` path (26 → 49 → 51 → 63) `x12` is never written; on the `d > 0` path it is saved in `x23` (28) and restored (45). Either way it is the entry's `regs .x12`.
- Length. `ConcatSliceEC` asks `eB * ss[0].length` with `eB = GenF.Layouts.E.byteSize = 16`; the conjunct says `GenF.Layouts.E.byteSize * pt.length`. Same term.
- Live set. Before `concat` the function allocates at most the selector (one inlined `allocate_first_fit`, 35) and frees nothing (`own = []`; the `deallocate` is at 77, after `concat`). The live set at the call is the entry's plus one block. `OffFree` is monotone in `live` (its first two disjuncts do not mention it, the third is `∃ b ∈ live`), and `OffFree.mono` exists, axiom-free (`Shared/Lemmas/Transcript.lean:317`). So the entry's `OffFree` gives the call's.
- Escape. `ConcatSliceEC` has `ss[k] = [] ∨ Apart … ∧ OffFree …`; `pt = [] ∨ …` matches it.

## (2) Not too strong; the lemma discharges it at the code's address

- `extend_desugared` (`…/ExtendDesugaredFilterMapH564fde45.lean`, instructions 49, 50): `a2 = mem[claim + 8]`, `a3 = mem[claim + 16]`, with `claim = ptr + 48 k`. The lemma's address is `m.getMem (m.getMem x11 + 48 k + ColumnClaim.point (0) + Vec.ptr (8))`: the same word.
- `EVecAtH.offFree` is sound: capacity `0` contradicts a nonempty list, otherwise the buffer's block has `addr = ptr` and `size = alignSize (16 cap) ≥ 16 len`, and is in `live` by `hl`. Hypotheses: only `EVecAtH` and `∀ b ∈ bs, b ∈ live`. `ExtendClaimsPre.point_offFree` has only `ExtendClaimsPre` and `k < claims.length`. No hidden hypothesis, no `env` assumption.
- Capture: 1620 real calls, none rejected.

## (3) `pt = []` is the right escape

The code has no `n = 0` branch of its own: it stores the pointer and length as they are, and `concat`'s contract asks nothing of an empty slice's pointer (`SliceEAt`/`ESliceH` and the `ss[k] = []` disjunct). `n = 0, d = 0` gives `ss = [[], []] ≠ []`, fine.

## (4) Fuzz

- Controls are in `Pre`'s shape: the Python check sits after `slot_h`, the placement's `kept_h`, `eslice` and the point's `kept_h`, the log's reason is the `OffFree` one, and under `f3b-sp-nooff` both states read `Pre holds`, so `OffFree` is the only conjunct they fail. `off_free` matches the Lean definition (heap and static both), on the entry's live set.
- Random mode covers the boundary: `p = boundary - 16 r`, `r ∈ 1..n`, at `BOT`, `BOT + 0x4000`, `BOT + 0x8000`; `r = n` ends exactly on the boundary (holds), `r < n` straddles (fails).

## (5) Defence's "no other F contract makes the step"

Grep of `: Callee` fields over `Rv64mc/GenF/Tmpl`: `concat`/`from_elem` callees appear only in `Walk`, `VerifyStackedOpening`, `StackPoint`, `Sumcheck`, `Flushes/Counted`, `VerifyKeccak`. Of F's functions (Multilinear, Scaler, `extend_desugared`, the drop) only `stack_point`. `OffFree` in `Rv64mcFaithful` outside `Runtime.lean`/`Mem.lean`: Merkle, Transcript, Keccak, Whir (other tracks) and now `StackPoint.lean`/`ExtendClaims.lean`. The claim holds.

## Minors

1. **`point_offFree`'s docstring overclaims.** It is stated at the entry's `m` and `live`. At the call for claim `k > 0`, `self` may have regrown: the live set is `bufs ++ live.diff own`, not a superset of `live`, so `OffFree.mono` does not carry the lemma's conclusion there (its witness block has lost `b ∉ own`). The loop proof will need `EVecAtH.offFree` at the iteration's memory and live set, from the invariant (`ClaimArrH` kept, `cbs` blocks in `live` and not in `own`). `EVecAtH.offFree` is general enough, so nothing is missing; say in the docstring that `point_offFree` is the entry-state instance (satisfiability evidence) and `EVecAtH.offFree` the one the loop uses.
2. **`pt = [] ∨` is redundant**: `OffFree … (16 * 0)` holds by its `n = 0` disjunct. Harmless, and it mirrors `ConcatSliceEC`; keep or drop.
3. **Random mode has no oracle for this conjunct.** As the defence says, the code runs correctly on a straddling point, so `unsound 0` at seed 9963 would also be `0` under `f3b-sp-nooff`; the log does not say how many states `OffFree` alone rejected. The evidence for the conjunct is the two unit controls, the mutation and capture. A direct test of the composition would check `t2c.ConcatSliceEC.pre` at the inner `concat` call whenever `StackPointC.pre` holds (it should fail on the two controls under `f3b-sp-nooff`, never otherwise). Optional.
4. **Defence 1e's sentence** "F's own `Pre`s (… `StackPoint.lean`, `ExtendClaims.lean` …) never mention it" is now true only before this commit; word it as "did not, before this change".

Out of scope, noted for the proof worker: `ConcatSliceEC`'s other `OffFree`s at the call (the slice array on `stack_point`'s frame, `SretOk`'s slot from `SlotH`'s stack case) need the stack off the heap and the static, an `env` fact at the image.
