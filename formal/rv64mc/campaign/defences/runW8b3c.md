# Defence: wave 8 track B3c (`main`'s decoder invariant)

- Worktree `/home/devops/leanEthereum/leanVM-t4`, branch `formal/rv64mc-boolb-b3c`.
- Base `3fe21e2f5`, head `7f5b9144d`, diff range `3fe21e2f5..7f5b9144d`.
- Commits:
  - `7aac93983 feat(formal): rv64mc main's decoder as a state machine against decodeInput (wave 8 track B3c)` (item 1)
  - `7f5b9144d feat(formal): rv64mc main's decoder invariant at its reader (wave 8 track B3c)` (item 2)
- Files: `formal/rv64mc/Rv64mc/Model/Extra/MainDecode.lean` (new, Lean only, imports `Model/Extra/Main` and through it `EndStatement` only), `Rv64mc/Proof/MainB/DecodeAt.lean` (new), `notes/walk-obligations.md` (one bullet under "No abort"). No existing statement, definition or proof changed; `EndStatement.lean` untouched.

## Item 1: `main`'s decoder as a state machine, against `readInput`/`decodeInput`

### D1. The states, the step, and what is left to read

- **What.** `MainDecode.St` has one constructor per read of `main` (`guest/src/main.rs:125-151`), each carrying what was read before it: `count`, `code n`, `pub bc`, `streamCount bc pi`, `stream bc pi n acc` (n scalars left), `phaseCount h`, `phase h n acc` (n phases left), `path q` (`q.paths` paths left), `leaf q idx l`, `sibCount q idx leaf`, `sib q idx leaf h sacc` (h digests left), `done v` (the leftover check). `step : St → List Word → Out` makes that read on the words left: `.abort` where the slice is too short, `.next s' rest'`, or `.stop v` at `done`. `cont : St → Reader Decoded` is what `readInput` still has to read in that state, written from `readInput`'s own pieces (`readMany`, `readList`, `readOpening`, ...).
- **Why.** The binary proof of `main` (no-abort, and the two-sided functional one `scope-completeness.md` asks for) needs a ghost value per cut. A first-order state (values, not closures) is what a cut invariant can carry: each field is a list or a number the proof reads from memory. `cont` is not a second definition of the format: `cont .count` is `readInput` itself (`Tracks.start` is `unfold … ; rfl`), and every other `cont s` is a suffix of it by monad laws only (`cont_count`, `cont_stream_succ`, …, proved by `simp only` with `bind_assoc`, `pure_bind`, list append lemmas).
- **Claims.** `run_cont s r : (cont s).run r = match step s r with | .abort => none | .next s' r' => (cont s').run r' | .stop v => some (v, r)`. That is: every abort of the state machine is a failure of `readInput`'s remaining computation, and every non-abort step is exactly one stage of it.
- **Evidence.** `campaign/scripts/lean-check.sh Rv64mc/Model/Extra/MainDecode.lean` rc 0 (2.9 s, 2.9 GB peak); `lake build Rv64mc.Model.Extra.MainDecode Rv64mc.Proof.MainB.DecodeAt` rc 0, 0 warnings (log `runW8b3c/b2.log`).

### D2. The invariant `Tracks`: an equality, not an implication

- **What.** `Tracks words s rest := decodeInput words = finish ((cont s).run rest)`, `finish` being `decodeInput`'s own `| some (v, []) => some v | _ => none`.
- **Why.** The B3a plan (P5.6) sketched `decodeInput words ≠ none → ∃ v, K.run rest = some (v, [])`. The equality is stronger and gives both directions at once: an abort gives `decodeInput words = none` (what `MainStopB` needs), a passed leftover check gives `decodeInput words = some v` with `v` the value `main` built (what `MainSpec`'s accept path and `MainSpecCW`'s `REJECT` path need), and a failed one gives `none`. It is kept by every step with no hypothesis, so the binary proof threads it without case splits.
- **Claims** (each pinned with `#guard_msgs in #print axioms`):
  - `Tracks.start words : Tracks words .count words` (`[propext]`).
  - `Tracks.next : Tracks words s r → step s r = .next s' r' → Tracks words s' r'`.
  - `Tracks.abort : Tracks words s r → step s r = .abort → decodeInput words = none`.
  - `Tracks.done_nil : Tracks words (.done v) [] → decodeInput words = some v` (`[propext]`).
  - `Tracks.done_cons : Tracks words (.done v) (w :: r) → decodeInput words = none` (`[propext]`).

### D3. The decoded components (`scope-completeness.md` Section 4)

- **What.** `Agrees s v`: what state `s` has read is `v`'s: `pub bc` gives `v.1 = bc`; `streamCount` adds the public input; `stream … acc` a prefix of the stream; from `phaseCount` on the whole head (`Head.Of`: bytecode, public input, stream) and a prefix of the openings; `done v'` gives `v = v'`. `Tracks.agrees : Tracks words s r → decodeInput words = some v → Agrees s v`.
- **Why.** The two `REJECT` exits. After `Bytecode::new` (`main.rs:128-130`) `main` is at `St.pub ((words.drop 1).take n |>.map BF64.ofBitVec)` (`DecodeAt.read_code`), so on a decodable input the bytecode `decodeInput` returns is the slice `Bytecode::new` was given, mapped by `BF64.ofBitVec`: Section 4's first prefix lemma. At `verify_execution` (`main.rs:153-156`) `main` is at `St.done v` with `v` the value it built, and `Tracks.done_nil` gives `decodeInput words = some v`: Section 4's second.
- **Proof.** By the measure of D5: `step_next` shows a step's successor agreeing implies the state agrees, `step_stop` that only `done` stops, `cont_agrees` composes them by induction on fuel.

### D4. Counts against the words left (the reservations)

- **What.** `Tracks.code_le` (`n ≤ rest.length` at `code n`), `stream_le` (`2 n`), `phase_le` (`n`), `path_le` (`3 q.paths`), `leaf_le` (`l`), `sib_le` (`4 h`), each under `decodeInput words ≠ none`; all from one `Tracks.count_le` over `Eats c item` (an item takes at least `c` words) and `readMany_eats`.
- **Why.** `main` reserves before it reads the items (`try_allocate_in` at template labels 60, 103, 144, 211, before the stream, phases, paths and siblings loops; 182 for the leaf after `words(l)`'s check), with a count read from the input. On a decodable input the count is bounded by the words left, so the reservation is at most `16·2^15`, `24·2^16`, `56·2^16/3`, `8·2^16`, `32·2^14` bytes. `count_lt` (item 2) turns the bound into `< 2^16` under `words.length < maxInputWords`. Each state is exactly where the binary reserves: `stream bc pi n []` right after the stream's count, `phase h n []` after the phases' count, `path ⟨…, m, []⟩` after a phase's paths' count, `sib … h []` after the siblings' count.
- **Claims.** Axioms `[propext, Quot.sound]` for each.

### D5. The whole machine is `decodeInput`

- **What.** `rank : St → Nat` (0 to 11), `step_next` (a step goes down `rank s + 16 · rest.length`), `run f s r` (fuel), `run_eq` (`rank s + 16 · r.length < f → run f s r = finish ((cont s).run r)`), `guestDecode words := run (16 · words.length + 12) .count words`, `guestDecode_eq : guestDecode words = decodeInput words`.
- **Why.** The brief's "proved to agree with `readInput`/`decodeInput`" as one closed statement, beside the per-step lemmas the binary proof uses. A step that reads no word (`code 0`, `stream 0`, `phase 0`, `path` with no paths left, `sib 0`, `leaf` with `l = 0`) lowers the rank; every other step reads at least one word, worth 16 > 11.

### D6. `main`'s reads, label by label, against `step` (the finding: no mismatch)

Read from the template `Gen/Tmpl/Main.lean` (label `k` is pc `2k`), against `step`. `len` is the reader's words left.

| `main` (template label) | condition | `step` |
| --- | --- | --- |
| 14 | `len = 0` before the bytecode's count | `.count, [] => .abort` |
| 18 | `len - 1 <u n` before `words(n)` | `.code n, r => if n ≤ r.length … else .abort` |
| 30 → 89 | `Bytecode::new` `Err` → `REJECT` | not an abort; `St.pub bc` (D3) |
| 50 (`Input::digest`, B3a's `DigestStop`: `len < 4`) | four `Input::word`s | `.pub _, (fewer than 4) => .abort` |
| 52 | `len = 0` before the stream's count | `.streamCount _ _, [] => .abort` |
| 60 | reserve `16 n` | `stream_le` (D4) |
| 74, 75 | `len ∈ {1, 0}` before each scalar | `.stream _ _ (_+1) _, (fewer than 2) => .abort` |
| 87/88, 92 | `len = 0` after the stream (both branches) before the phases' count | `.phaseCount _, [] => .abort` |
| 103 | reserve `24 ph` | `phase_le` |
| 109 → 237 | no phase: straight to the leftover check | `.phase h 0 acc, r => .next (.done …) r` |
| 132 | `len = 0` before a phase's paths' count | `.phase _ (_+1) _, [] => .abort` |
| 144 | reserve `56 paths` | `path_le` |
| 151 → 117, 167 → 117 | no path left: the phase's header | `.path q` with `q.paths = 0` |
| 169, 171 | `len ∈ {0, 1}` before `leaf_index` and `l` | `.path q` (`m+1`), fewer than 2 words → `.abort` |
| 175 | `len - 2 <u l` before `words(l)` | `.leaf q idx l, r => if l ≤ r.length … else .abort` |
| 182 | allocate `8 l` | `leaf_le` |
| 198 | `len - 2 - l = 0` before the siblings' count | `.sibCount _ _ _, [] => .abort` |
| 211 | reserve `32 h` | `sib_le` |
| 216 → 154 | no sibling left | `.sib … 0 …` |
| 222 (`Input::digest`) | four words per sibling | `.sib … (_+1) …, (fewer than 4) => .abort` |
| 130 → 232, 237 | all phases read; `len ≠ 0` → abort | `.done v`: `Tracks.done_cons` / `done_nil` |

Each abort of `main` fires exactly where `step` aborts, on the same remaining words, and the words each read takes (count, `n` words, 4, 2 per scalar, `leaf_index` then `l` at the next word, `l` words, `h`, 4 per sibling) are those `readInput` takes in the same order (`readList readK`, `readDigest`, `readList readScalar`, `readList (readList readOpening)` with `readOpening = readCount, readList readK, readList readDigest`). The leftover check is `decodeInput`'s `| some (value, []) =>`. **No mismatch found.** Two points that are not mismatches but are worth stating:

- `main` answers `REJECT` after `Bytecode::new` before reading the rest, so a `REJECT` there says nothing of whether the input decodes; `BoolVerdict` allows `1` anywhere, and completeness handles it by `Agrees (.pub bc)` (D3) together with `scope-completeness.md`'s option (a).
- At label 86-87 the words left after the stream are computed as `len + ~(2n)` (wrapping); the loop has read `2n` words by then, so it is the exact `len - 1 - 2n`. At 169/171 the binary checks `len = 0` and `len = 1` separately where `step` checks "fewer than 2"; both abort.

The table is by reading, not by a binary proof; `main`'s no-abort proof (not written) is what will check it.

## Item 2: the invariant over the reader, ready for `main`'s no-abort proof

### D7. `DecodeAt`

- **What.** `DecodeAt words s pos ptr len := ptr = inputBase + 8 pos ∧ len = ofNat (words.length - pos) ∧ pos ≤ words.length ∧ words.length ≤ inputCapacity ∧ Tracks words s (words.drop pos)`. Lemmas: `start` (from `MainPre`: `DecodeAt words .count 0 inputBase (regs .x10)`), `len_toNat`, `ptr_toNat`, `len_eq_zero` (`len = 0 ↔ words.drop pos = []`), `getMem` (the word `k` past the reader is `words[pos + k]`, in `MainPre`'s form of the input), `advance` (a step to `words.drop (pos + k)` moves `ptr` by `8k`, `len` by `-k`), `advance1`, `abort`, `count_lt`, and the one-call reads `read_count`, `read_code`, `read_leaf`, `read_streamCount`, `read_phaseCount`, `read_paths`, `read_sibCount`.
- **Why.** `MainT`'s cuts hold the reader either in memory (`ReaderB` at `sp + 0x48`, from `I28` on) or in registers (`ICp`, `I93`, `RdR`), always as a (pointer, words left) pair; `DecodeAt` is stated over that pair, so a cut adds `∃ s pos, DecodeAt words s pos (R .x11) (R .x10)` (or the memory words) without restating the input. `pos` is explicit so that the binary's `8 pos` and `len` arithmetic reduces to `Nat` with `ptr_toNat`/`len_toNat` (`words.length ≤ 2^25`, no wrap).
- **Claims.** All pinned; at most `[propext, Classical.choice, Quot.sound]`. `start` shows `DecodeAt` satisfiable at every input `MainPre` admits.

## Pre/Post at call sites

No new contract: both files are lemmas about the trusted `decodeInput` and the reader's words, with no `Holds`/`HoldsT`. `sites2.py` does not apply. The obligations `main`'s no-abort proof takes from them are recorded in `notes/walk-obligations.md` (No abort, `main` (7)).

## Checks

- `grep -n "sorry\|admit\|axiom \|native_decide\|bv_decide\|implemented_by\|maxHeartbeats"` on both files: none (the word `axioms` appears only in the `#print axioms` pins).
- No `set_option`; lines at most 120 characters (counted in characters by Python); no en or em dash (`grep -P "[\x{2013}\x{2014}]"`: none).
- Builds: `campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Model.Extra.MainDecode Rv64mc.Proof.MainB.DecodeAt`, rc 0, "Build completed successfully (4349 jobs)", 0 warnings. Each file checks in about 3 s, under 3.2 GB.

## Not done

- `main`'s no-abort proof itself (and the extension of `MainT`'s cuts by `DecodeAt`): not in this track's list. The correspondence of D6 is argued from the template, not proved over it.
- `Agrees` does not pin the current phase's paths read so far (`q.pacc`) nor the current path's leaf and siblings; the two `REJECT` exits need only the bytecode (`pub`) and the whole value (`done`). It can be strengthened in the same proof if a later cut needs it.
- One-call read lemmas for the multi-word reads (`pub`'s digest, a scalar, a path's two header words, a sibling's digest) are not given; `DecodeAt.advance` with `k = 4`, `2`, `2`, `4` covers them, the step equation by `List.drop_eq_getElem_cons` and `rfl`.
- No `Table` theorem, no status row: nothing here is a contract of a function of the image.

## Where to look hardest

- `step`'s `.path` case: the binary loads `l` (at `+8`, label 173), checks it against the words left (175), and only then loads `leaf_index` (at `+0`, 176); the state machine reads the two words in input order and then checks `l` at `St.leaf`. The words and the abort set are the same (both words present and `l ≤ len - 2`). Check that `cont_path_succ`'s `readOpening` unfolding keeps `leafIndex` first.
- `Tracks.start`: `unfold Tracks decodeInput finish cont; rfl` rests on `decodeInput`'s match and `finish` being the same match; if `decodeInput` changed shape, this is where it breaks.
- D6's label table, in particular 86-88 (the wrapping `len + ~(2n)`) and 198 (`len - 2 - l` computed as `x25` before the compare).
- `DecodeAt.start`'s `len` is `regs .x10`; `MainT`'s `I14` keeps `R .x10 = regs .x10`, so the first cut can take it as is.

## Coordinator note (review R1)

Clean (a concrete probe agrees by `decide`; all 13 aborts matched). At 198 the template compares `x25` (len - 2) with `x22` (l) directly. `leaf_le` at 182 is redundant given the binary's own check at 175. Golf: inline `prefix_of_append`; `readMany_zero'` has a stray prime.
