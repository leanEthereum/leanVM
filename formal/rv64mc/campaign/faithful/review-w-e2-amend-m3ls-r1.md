# Review: the M3L and M3S words-left amendment (round 1)

Scope: the uncommitted diff of `Rv64mcFaithful/ProofF/Main/Cut.lean` (M3L's and M3S's `reader`) and `campaign/faithful/contract-fuzz/contracts/main_cuts.py` (`reader.bound`, `mc-M3L-left`, `mc-M3S-left`), against `maps/main_listing.txt`, `maps/main.md`, `Model/Extra/MainDecode.lean`'s `step` and `Cut.lean`'s `Rd`. Registers: `s1 = x9`, `s2 = x18`, `s3 = x19`, `s6 = x22`, `s7 = x23`, `s9 = x25`, `s10 = x26`. `N = words.length`, below `maxDecodeWords`, so no count below wraps 64 bits.

`lake build Rv64mcFaithful.ProofF.Main.P3Loop Rv64mcFaithful.ProofF.Main.Parts` with the amendment: rc 0. P3Loop's `obtain ⟨pos, ⟨hptr, -, hp, -⟩, -⟩ := hC.reader` (lines 83, 85) absorbs the extra conjunct.

## 1. Derivability at every producer

Only two edges enter 228 (fall-through from 227, back-edge 232) and two enter 286 (fall-through from 285, back-edge 353); `grep 'goto 228\|goto 286'` finds only the back-edges.

**M3L, first entry (202 to 227).** At 202, M3Q gives `Rd (.path q) pos0 s1 s6`: `s1 = inputBase + 8 pos0`, `s6 = N - pos0`. 202 and 203 halt on `s6 = 0` and `s6 = 1` (`s3 = 1`), so `s6 ≥ 2`. 204: `s2 = words[pos0 + 1] = l`. 205: `a3 = s6 - 2` (no wrap). 206 halts on `a3 <u s2`, so the fall-through gives `l ≤ s6 - 2`. 209: `s3 = s1 + 16`, the leaf's first word at `pos = pos0 + 2`, and `N - pos = s6 - 2`. So `l ≤ N - pos`, and `s6 = N - pos + 2` is the existing conjunct. 211 sends `l = 0` to 235, so 228 is reached only with `l ≥ 1` (`w = 0 < l`). Off-by-ones match.

**M3L, back-edge 232.** 228 to 232 write `a1`, `a2`, `a3` and memory only; `s3`, `s6`, `s2` and so `pos` and `l` are unchanged. The conjunct carries over unchanged.

**M3S, first entry (236 to 285).** From 206, `l ≤ s6 - 2`. 237 halts on `s6 - 2 = l`, so `l ≤ s6 - 3`. 238/239: `s7 = s3 + 8l` (position `pos0 + 2 + l`), `s9 = hs`. 241 to 245 bound `hs < 2^59`. 247 sends `32 hs = 0` (`hs = 0`) to 266; 264 or the earlier 205/233 leave `a3 = s6 - 2` on both paths. 268 to 270: `s10 = (s6 - 2) + ~l = s6 - l - 3 ≥ 0`; 269: `s7` at `pos = pos0 + l + 3`, so `s10 = N - pos`. 271 sends `hs = 0` to 354 (no M3S). 272 to 278: `a2 = (s6 - l - min(s10, 3)) >> 2` (no wrap: `s6 - l - min(s10,3) ≥ s6 - l - s10 = 3`). 279/280 halt on `hs - 1 ≥ a2`, so the fall-through gives `hs ≤ floor(X / 4)`, i.e. `4 hs ≤ X`, with `X = s10` when `s10 ≥ 3` and `X = 3` when `s10 < 3`. When `s10 < 3`, `4 hs ≤ 3` contradicts `hs ≥ 1`, so the edge is dead, and `4 hs ≤ s10` is false too. In both cases the fall-through gives `4 hs ≤ s10 = N - pos`, which is the new conjunct with `sacc = []`. (The existing `x13` conjunct agrees: 282 to 285 give `a3 = s1 + 8l + 32 hs + 24 = s7 + 32 hs`.)

**M3S, back-edge 353.** The iteration reads four words, `s7 += 32`, `s10 -= 4`, and loops iff `s7 ≠ a3`, that is (from `x13`) `sacc.length + 1 < hs`. With `r = hs - sacc.length ≥ 1` and `4 r ≤ N - pos`: `N - pos ≥ 4`, so `4 (r - 1) = 4 r - 4 ≤ (N - pos) - 4 = N - (pos + 4)` exactly in `Nat`. Preserved.

## 2. Preservation

Covered above: the leaf loop changes neither `pos` nor `l`. Each sibling iteration lowers both sides by 4, and the bound with `r ≥ 1` also gives `s10 ≥ 4` at 287, so `s10 - 4` does not wrap and the next `Rd`'s `left` is `ofNat (N - (pos + 4))`.

## 3. Strength

- Leaf: loads at 228 are at `s3 + 8w = inputBase + 8 (pos + w)` for `w < l`; the last is `pos + l - 1 < N` iff `l ≤ N - pos`. Exactly tight. It also gives `MainDecode.step (.leaf q idx l)` its `.next` branch (`l ≤ r.length`, `r = words.drop pos`).
- Siblings: loads at 286 to 290 are at `pos .. pos + 3`; `r ≥ 1` gives `pos + 4 ≤ N`. It gives `step (.sib .. (h+1) ..)` its four-word branch.
- Not too strong: every reachable 228 passed 206, and every reachable 286 passed 280 or came from a 286 holding the bound. Equality is reachable. For M3S it is reached on every valid input with no words left over: the last path's sibling loop has `4 hs = N - pos` at its first visit. For M3L it is reached on an input cut right after a leaf: 228 runs, then 237 halts. The fuzz: `reader.bound` held 6255 (M3L) and 3324 (M3S) times, failed 0 (`run_fuzz_main_amend_full.log` lines 173, 198), over 36 runs, truncated and flipped inputs included.
- Not redundant: no other conjunct of M3L relates `x18 = l` to `x22`, and M3S's `x13` equation is modulo `2^64`, so neither implies the bound.

## 4. Sweep completeness

The back-edges in main are 134, 232, 353, 374, 381, 399 (decoding) and 481, 491, 493, 505, 540, 550, 552, 562, 578 (frees and return). 175 and 245 go to 141 (`capacity_overflow`).
- Stream 123 to 134: 123/124 halt on `s2 ∈ {0, 1}` each iteration before 125/126 read two words. Confirmed.
- Phases 173 to 399: 173 halts on `s10 = 0` before 174 reads one word. Confirmed.
- Paths 202 to 381: 202/203 ensure `s6 ≥ 2` before 204 and 208 read two words. 206 is the leaf's check, not part of the paths' own test. Confirmed. The sibling count read at 239 is tested at 237, in straight-line code.
- The free loops 452 to 562 load only from the stack, the static and heap buffers (the leaf and siblings were copied into the heap at 229 and 296 to 351). None reads the input region.
- Straight-line reads (29, 62 to 65, 72) are guarded by 31, 59, 71; `Bytecode::new` (37) is a callee under `NewPre`.
No other input-reading loop lacks an in-loop test.

## 5. Twin fidelity

- `m3l`: `left = len(words) - pos` with `pos = pos_of(x19)`, the same `pos` as Lean's `∃ pos` (pinned by `ptr = x19`); `l` from the trajectory's `('leaf', q, idx, l)` state, which `ix` ties to `x18 = l` as in Lean. `l <= left` is exactly `l ≤ N - pos`. The `leaf` state is recorded before `step` tests `l ≤ r` (trajectory line 97), so a violation would be detected, not masked by a missing state.
- `m3s`: `hrem = s[4]`, the `.sib`'s `h`, which is Lean's `hs - sacc.length`; `4 * hrem <= left` matches.
- Mutations: `left + 1 <= left` and `4 * (left // 4 + 1) <= left` are false at every visit, and the logs show `held 0, failed 514` (M3L, 257 visits x 2 runs) and `held 0, failed 210` (M3S). Each fails the new conjunct and nothing else (other fields held).

## Findings

1. **low**, `campaign/faithful/contract-fuzz/contracts/main_cuts.py:430` and `:454`. The two mutations are constant-false: they do not use `l` or `hrem`, so they show that `reader.bound` is evaluated and reported, but not that it reads the right quantities. Failure scenario: a twin that computed `left` or `hrem` wrongly but with slack (for example `left` taken from `pos` at the path's start, two words too many) would still pass the full run and still fail both mutations. Off-by-one mutants (`l + 1 <= left`, `4 * (hrem + 1) <= left`) would fail only at the tight visits: for M3S, the last sibling loop of every valid input. That shows the twin's quantities bind. Optional.
2. **low**, `main_cuts.py:430`, `:454` against `Cut.lean:231`, `:251`. The twin reports the conjunct as `reader.bound`, a dotted name that elsewhere in the file means a nested structure's field (`pq.bound`, `fr.alloc`). In Lean it is a conjunct of the single field `reader`, and the file header says each field is checked under the field's name. Failure scenario: a reader matching twin names against Lean fields looks for a `bound` field under `reader` and does not find it. Cosmetic; a comment or the name `reader` (folded into the existing check) would fix it.

No blocking, high or medium findings. Derivability, preservation, strength and sweep completeness hold, with the arithmetic above.

## Verdict

**Freeze.** The two low findings are optional twin improvements and do not touch the Lean cut.
