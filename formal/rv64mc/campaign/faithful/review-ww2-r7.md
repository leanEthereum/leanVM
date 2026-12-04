# W2 (VSO) cut amendment, round 7

Commit reviewed: eab99291f2. I read:
- the diff of `Cuts.lean`, `PA19.lean` and `whir2_cuts.py`;
- defence section 17, diffed against 04d3eedbf7;
- the frozen posts of every callee whose result a cut describes;
- the 8113 to 8117 logs.

721f7f7765 (parts A4 to A7, A13, A14) counts only as build evidence.

## Verdict

**Frozen for the statements.** The four fixes are right and nothing in `Cuts.lean` blocks.

One twin follow-up is required by sweep (2), T7-1. It changes no statement.

## The four fixes

**D7-1 (`RootWordsAt`).**
- `Rv64mc.DigestAt` is `d.length = 32 ∧ BytesAt`, so each old 8-byte `DigestAt` was false. That made `NF`, C9 and C10 unsatisfiable.
- `RootWordsAt` states `|root| = Digest.byteSize` (32) and four `BytesAt`. With `|root| = 32`, the pieces have lengths 8, 8, 8 and 8. Frame addresses satisfy `BytesAt`'s bound. It is satisfiable and faithful.
- At level ≥ 1, `LcAt`'s `DigestAtH M a1 s.currentRoot` also needs `|nextRoot| = 32`. `RootWordsAt` now carries that fact to C10a and on to C2(ℓ+1).
- The twin checks the length, and `w2-root-len-off` is caught.

**D7-2 (`|oodPoint| = logN - |al|` in `NF`).**
- Listing 969 loads `x11` from `0x68`, which is `ReadsAt`'s length slot of the OOD point.
- `ReadOodPost` gives `z` as `readOodRust μ`'s output, built from `TM.samples μ`, so `|z| = μ` is a Model lemma. A8 can derive it.
- A11 carries it into C9's `x11`.

**D7-3 (capacities left existential).** Each instance checks against its producer's post:
- `what`: `AtPost` is a bare `KVecAtH`, with no capacity pin. C7a now reads `∃ cw, 0x300 = cw ∧ BodyAtH 8 KEl M cw x18 what`.
- The final queries: `QueriesPost` is a bare `U64VecAtH`. `FN` now reads `∃ qc, x27 = qc ∧ BodyAtH …`. Because `FN` itself states it, C12, C13 and C14 carry `x27 = qc` for the later free of the queries.
- The final words: `MerkleC` gives a `PVecAtH`, whose capacity is existential.
  - `FN`'s `∃ cap, 0x1e8 = cap` covers it.
  - C12's `x10 = [0x1e8]` and `x22 = |words|` are derivable: the first is a register copy, the second the header's length word, from `VecAtH`.
  - Dropping C14's `0x1e8 = |words|` is right. The free of the words uses `FN`'s `cap`.
- Term's `tail`: an existential `tc` in `x22`. This holds whether or not faithful 6c629f80c0's pin on `SumcheckC`'s point capacity is merged. The tree's `SumcheckC` already states `cap = |point|` at the result slot. Either way, `Term` is derivable.

The remaining capacity statements all come from inline allocations or exact grows:
- `RdAt` (`0x290 = f`);
- `LcAt` (`collectCap`, from `GrowOneSpecT`);
- `ValsAt` (`16 n`);
- `JAt`/`LvlAt`'s pinning of the inverses' copy;
- `CfAt`, which is `SlotsVecH`, existential, as `WhirConfigAtH` gives it.

I grepped every `BodyAtH` and every `= ofNat (… .length)` in the new `Cuts.lean`. Every one is either the length word of a `VecAtH` (as in `C6`'s and `C12`'s word counts, C9's `|glued|` and Term's `0x68`) or an inline value. No other capacity is pinned.

**D7-4 (`Gl`'s `ESl` at `0x8`/`0x28` and `0x10`/`0x18`).**
- C10a reads both. A11 and A12 take them from `NF`.
- They clash with none of `Gl`'s or C9's and C10's other slots: the root words at `0x30` and `0x48` to `0x58`, the halves' pointer at `0x0`, `LamOodAt`'s and `Lam2BAt`'s pieces at `0x1a8` and above. The words' capacity at `0x20` is not stated in `Gl`.

## Sweep (1): callee-produced values, checked against the frozen posts

| value (producer) | cut conjuncts | the post that gives them |
| --- | --- | --- |
| config (`ConfigPost`/`WhirConfigAtH`) | `CfAt`: two `SlotsVecH`, queries in `env.data`, `0x258`, `0x90`, `0x88`, `0x60` | `UsizeVecAtH` ×2 (existential capacities), the queries slice's length and `env.data` membership; the rest are inline copies |
| halves, `high`, `folded`, tables (`NextScalarsC`) | `|hv| = 2`, `|high| = f`, `|folded| = 2^μ + f`, `SlotsVecH`/`FoAt` with the capacity in a slot | `EVecAtH` of `nextScalars n`'s output, `cap = collectCap n`; the lengths are Model lemmas |
| OOD point and value (`ReadOodPost`) | `SlotsVecH (some 0x68)`, `|oodPoint| = μ`, `ESl` | `EVecAtH` (`cap = μ`), `EAtH` of `v` |
| queries (`QueriesPost`) | `SlotsVecH (some 0x140)`, `|queries| = q_ℓ`; final level: `FN`'s `qc` | `U64VecAtH` of `sampleQueriesRust` at `count = q_ℓ` (`CfAt`'s data) |
| weights (`PowersC`) | `EVecAtH` at `0x2e8` | `VecAtH`, existential |
| words (`MerkleC`) | `SlotsVecH`/`BodyAtH` of `KSliceAtH X.bs`, `|words| = |queries|`, rows of `leafWords` | `PVecAtH SliceE (KSliceAtH bs)` with `bs = X.bs` (the transcript's), plus `TM.merkle`'s shape lemmas |
| subspace (`RootsPost`, inline inverses) | `SubspaceAtH`, `SubspaceRust.new = some sub` | `KVecAtH`, existential |
| `what` (`AtPost`) | C7a's `cw` | `KVecAtH` |
| `tail`, `c'` (`SumcheckC`), point (`ConcatVecEC`) | `Term`'s `tc`, `|tail| = μ`, `0x68`, `EVecAtH` of `al ++ tail` | `EVecAtH` of the Model's point (the rounds' count), the `VecAtH` length word |

No conjunct asks more of its producer than the post gives.

## Sweep (2): internal side conditions of every predicate as instantiated

All of these are satisfiable as instantiated:
- `BodyAtH` and `VecAtH`: `|xs| ≤ cap`, `cap < 2^64`, `ptr + sz·cap < 2^64`, and `BufH`, which is `[]` at capacity 0 or else one block of `alignSize (sz·cap)` at `ptr`.
- `SlotsVecH`.
- `BytesAt` and `DigestAt`, now with the length.
- `EListAtH`, `UsizeAt`, `GluedClaimAtH` (`foldStart < 2^64`) and `GluedWeightAtH` (`ml < 2^64`).
- `SubspaceAtH`.
- `KSliceAtH`: a non-empty row starts a block of `X.bs`. That is true, because `merkle`'s slices borrow each path's own leaf buffer, as `MerkleC`'s header says.

I found no slot used twice with different values within one cut: `NF`, `Gl`, C9, C10, C10a, `FN` and `Term` all checked.

The twin, `body`/`vec_at`/`slots_vec`, checks:
- length ≤ capacity;
- the overflow bound;
- that the buffer is a block in use of `align_size (sz·cap)`;
- the elements.

`lc` checks the root's 32 bytes, and `root_words_at` now checks its length.

**T7-1 (required twin follow-up, not a statement change).** `words_at` checks each row's length and words, but not `KSliceAtH`'s third conjunct. That conjunct says a non-empty row's pointer is the start (`b.addr = ptr`) of a block of `X.bs` with `ptr + 8·|row| ≤ b.addr + b.size`. Add that check, for the `ReadsAt` words and `FN`'s, against the transcript's entry blocks, with a mutation, such as a row pointer moved by 8. It is the one internal side condition the twin does not yet check, which sweep (2) asks for.

The other unchecked conditions, `cap < 2^64` and `BytesAt`'s bound at frame addresses, hold trivially for peeked words.

## Evidence and build

- Main corpus 8113, 720 cases, `--bound`: 0 failures.
- Capture 8116: 976 calls, 0 failures, 0 cut failures.
- Liveness 8116: rc 0.
- Mutations: the five 8115 mutations were each caught in 4 of 16 cases. `w2-tc-below` was caught in 8 of 96 cases (8117), all at `Term`'s tail.
- Build: a clean scratch `git worktree` at 721f7f7765 (generated `Gen`/`GenF` copied from leanVM-t10, unchanged inputs, `.lake` reused). I ran `lean-slot.sh --timeout 3600 lake build` of PA1, PA2, PA3, PA4, PA5, PA6, PA7, PA13, PA14, PA19 and PDrops: rc 0. None has a `sorry`, and each has its `#print axioms` pin. The worktree is removed.
- PA9 needs its refit for `NF`'s new conjunct, as the defence says; it is untracked, not in scope.
