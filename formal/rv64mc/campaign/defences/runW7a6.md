# Defence: wave 7, track T1, batch 6 (worker W7a6): `verify::layout::tables` (175)

Worktree `/home/devops/leanEthereum/leanVM-t1`, branch `formal/rv64mc-total-t1-6`. Base: `b06d4b572`.

## Plan (written before the proof)

Template (`Gen/Tmpl/Verifier/Layout/Tables.lean`, instruction numbers from 0 = label numbers, pc = 2 * label + 1). Frame `0x3a0 = 928` bytes, `top = sp + 928`; saved `ra`, `s0`, `s1`, `s2`, `s3` at `top - 8 .. top - 40`; `x8 = sret` throughout.

A `Table` is 72 bytes, a `Vec<E>` (from `from_elem::<E>`) then a `Flushes` at `+0x18`; in the buffer each is followed by its tag word at `+0x48` (stride 80). Frame `Table`s: `T5 = top - 920` (keccak's: the `Vec<E>` copied from `top - 64`, the `Flushes` `flushes_keccak`'s `sret` at `top - 896`), `T0 = top - 400`, `T1 = top - 328`, `T2 = top - 256`, `T3 = top - 184`, `T4 = top - 648` (each `Flushes` at `+24`; the builders 188 to 190 return into `top - 648`, 191 into `top - 112`, copied by twelve loads and stores into the `Table`).

| part | from (label) | calls | what |
| --- | --- | --- | --- |
| `total` | 0 | `flushes_keccak`, `from_elem`, `memset`, `keccak_f` | prologue; 187 into `top - 896`; `from_elem(92)` into `top - 64`, its header copied to `T5`; the keccak state at `top - 848` |
| `p29` | 29 | `memcpy` | the length test (`< 40`: `slice_index_fail`, an abort), the state copied to `top - 616`, two stores, the loop's entry |
| `loop` | 47 | none | 25 stores of pairs into the `from_elem` buffer (`Total.loop` over the counter `x12`), exit to 55 |
| `p55` | 55 | `alloc`, `flushes_arith`, `from_elem` | `B = alloc(480)` (null: `panic_nounwind_fmt`), 188 into `top - 648`, `from_elem(13)` into `T0`, the copy |
| `p82` | 82 | `flushes_arith`, `from_elem` | `x18 = 1`; `T1` |
| `p105` | 105 | `flushes_set`, `from_elem` | `T2` |
| `p125` | 125 | `flushes_deref`, `from_elem` | `T3` |
| `p145` | 145 | `flushes_jump`, `from_elem` | 191 into `top - 112`, `T4` |
| `p165` | 165 | `memcpy` x3 | `T0`, `T1`, `T2` into `B`, tags `0`, `x18 = 1`, `2` |
| `p182` | 182 | `memcpy` x3 | `T3`, `T4`, `T5`, tags `3`, `4`, `5`; header `(6, B, 6)` at `sret`; return |

Invariants: `MemOk` (five saved words); before the alloc `KI`: 187's `Flushes` `FlushesFormT` with footprint below `N` (`NEXT` at 187's exit), `N ≤ NEXT`, and the `from_elem` buffer at or above `N` (so the loop's stores keep it); after the alloc, every `Flushes` in the frame `FB B`: `FlushesFormT` with footprint apart from `[B, B + 480)` (187's below `N ≤ B`; 188 to 191's at or above `NEXT` at their entry `≥ B + 480`, their posts), kept by any memory agreeing below `NEXT` off `B` and on its 48 bytes (`FlushesMoveT.move` with `d = a`). Each `Vec<E>` `VecT` (`from_elem`'s `ClonePostT`), kept by its header.

Contract: `PreT` = `sret` (`a0`) `StackObj` 24 at the entry's `sp`, 8-aligned. `PostT` = the header at `sret` a `VecT` of 80-byte elements, capacity and length `6`, its buffer fresh, and each `Table` `i < 6` at `B + 80 i`: its `Vec<E>` `VecT` 16, its `Flushes` `FlushesFormT`, its tag `i`. `OutT` = `sret`'s 24 bytes (`SretVecOut`). `Stop` = `AbortStop`.

The plan was followed with two changes: the entry run (`total`) goes through `memcpy` to the loop's head (label 47, pc 94, a label: the back edge lands there) and to label 55 (the `len << 4 = 640` path), so there is no separate `p29`; the copies are cut at label 184 (`p165`: three copies, `p184`: three copies, the header, the return).

## Header

Head: `9e5dcad20`. Commits (each builds): `206c041e4` `TablesBaseT`, `TablesT/Head` (steps), `TablesT/Loop`; `5fe2bb7ca` `TablesT/Mid`, `h29_of`, `pre94`; `ac629d508` `TablesT/Rounds` (`p55`, `p82`, `p105`, `p125`); `c71824d6c` `ccore`, `round4_ok`, `p145`; `8f999b645` `TablesT/Copy`; `ee954da05` `TablesT/Tail`; `7f5081005` `TablesT.total`, `Table/LayoutT7a6.tables`, ledger, README; `9e5dcad20` a docstring. The checkpoints are parts of one function.

## D1. Contract (`TablesBaseT.PreT`, `PostT`, `SpecT`)

- **What**: `PreT`: `sret` (`a0`) `StackObj sp sret 24`, 8-aligned. `PostT`: `VecT env m' sret 80`, `vecCap = 6`, `vecLen = 6`, `env.Fresh m m' B 480` (`B = vecPtr m' sret`), and `∀ i < 6, TabT env m' B i`: `VecT (B + 80 i) 16` (the `Vec<E>`), `FlushesFormT (B + 80 i + 24)`, the word at `B + 80 i + 72` equal to `i`. `Out`: `SretVecOut` (`sret`'s 24 bytes). `Stop`: `AbortStop` (`slice_index_fail`, `panic_nounwind_fmt`, the builders'). Safety only (class D).
- **Pre at the call site** (`sites2.py tables`): one site, `build_layout` (45) step 184, `x10 = sp + 0x40`; 45's frame is `0x220` bytes (`set x2 (x2 - 0x220)`, its step 0), `sp` 16-aligned, so the slot is a frame object (`StackObj`) and aligned. Not proved (45 is not done); recorded as a new obligation entry for 45.
- **Which conjunct 45 uses** (its template, steps 184 to 330 and 449 to 485): the header's pointer and length (`sp + 0x48`, `sp + 0x50`) for its loop over the tables: each `Table`'s `Flushes` (`FlushesFormT` at `+0x18`) gives `extend_trusted`'s sources at steps 241 and 256 (`push` at `x22 + 0x20/0x28`, `pull` at `+0x38/0x40`: `VecT` of 24-byte elements, each element `VecFormT`, footprint below `NEXT` by `FFoot.lt`); the tag (`+0x48`) is passed to `count_columns` (pre `True`, so not needed for safety, but stated); `column_kappas` (step 330) takes the tables slice as `BufT ... 80` (from `VecT`, `BufT.of_le`); the drop glue `DropTablesT.PreT` (step 452) asks `BufT` of the buffer with the length as capacity (cap = len = 6) and each `Table`'s `push`/`pull` `BufT 24` (from `FlushesFormT`'s two `VecT`s). The `Vec<E>` `VecT` is read by none of 45's steps; it is stated because it is what the `Table` holds and was cheap (each from `from_elem`'s `ClonePostT`), for `walk` (42) through the `Layout` if it needs it. The buffer's freshness separates it from everything 45 held before the call.
- **Rejected**: stating the footprints' apartness from the buffer in `PostT` (45 never writes the buffer, so `FlushesFormT` and `FFoot.lt` suffice); stating each `Vec<E>`'s length (not needed by 45).

## D2. Invariants

- `TablesBaseT.FB env B M a`: `FlushesFormT env M a ∧ ∀ x, FFoot M a x → x < B ∨ B + 480 ≤ x`. `FB.move`/`FB.keep`: `FlushesMoveT.move` with `hf` from "every word below `NEXT` off `[B, B + 480)` kept" (`FFoot.lt` puts the footprint below `NEXT`). This is the form the copies into `B` need: the `memcpy`s write inside `B`, which is below `NEXT`, so the plain "agree below `NEXT`" form would not do (wave 6g's D1/D4).
- `TB`: a frame `Table` (`VecT` 16 at `a`, `FB` at `a + 24`); `TB.copy` (nine words copied, `CloneFormsT.vecT_copy` and `FB.move`), `TB.keep`.
- `KI N M a`: 187's `Flushes` before `B` exists, footprint below `N` (`NEXT` at 187's exit), `N ≤ NEXT`; `KI.fb` turns it into `FB` once `N ≤ B` (`alloc`'s post: `B ≥ NEXT` before the call `≥ N`).
- `H29` (labels 29 to 55): `MemOk` (the five saved words), `KI` of `top - 896`, the `from_elem` header at `top - 64` `VecT` with length 92 and pointer at or above `N` (so the loop's 25 pairs of stores, at `P + 640 + 16 j`, keep `KI`: `fs_ok`), the copy at `top - 920` `VecT`. `H29.agree` from agreement on `[top - 928, top - 848) ∪ [top - 64, top - 40)` and below `N`.
- `G B k M` (from the alloc): `MemOk`, `next m ≤ B`, `B + 480 ≤ NEXT`, `B` aligned, `TB` of `top - 920` and of the `k ≤ 4` `Table`s at `top + tw j = top - 400 + 72 j`. `G.agree` from agreement on `Prot top k` (those `Table`s) and below `NEXT` off `B`.
- `BT B M c` (copies): the first `c` buffer `Table`s `TB` at `B + 80 i` with tag `i`.

## D3. Parts

| part | module | pc | calls | lemma(s) |
| --- | --- | --- | --- | --- |
| entry | `TablesT` | 0 to 94/111 | `flushes_keccak`, `from_elem`, `memset`, `keccak_f`, `memcpy` (`slice_index_fail` on `len < 40`) | `ent_ok`, `k_ok`, `e_ok`, `c_ok`, `fr_ok` (`h29_of`), `pre94`; `memcpy`'s pre inline |
| `loop` | `TablesT/Loop` | 94 | none | `Total.loop` over `k` (`x12 = k + 1`), `fs_ok` twice |
| `p55` | `TablesT/Rounds` | 111 | `alloc` (null: `panic_nounwind_fmt`), `flushes_arith`, `from_elem` | `al_ok`, `round_ok` (`bstep`, `estep`, `cstep`/`cp6`) |
| `p82`, `p105`, `p125` | `TablesT/Rounds` | 165, 211, 251 | builder, `from_elem` | `round_ok` (`x18 = 1` carried from `p82`) |
| `p145` | `TablesT/Rounds` | 291 | `flushes_jump` (into `top - 112`), `from_elem` (into `top - 648`) | `round4_ok` (`ccore`) |
| `p165` | `TablesT/Tail` | 331 | `memcpy` x3 | `mc_pre`, `mstep` x3 |
| `p184` | `TablesT/Tail` | 369 | `memcpy` x3, return | `mc_pre`, `mstep` x3, `fin_ok` |

Callee posts sealed: `KPost` (187), `EPost` (`from_elem`), `BPost` (`FlushesSetT.PostT`, which every builder's `PostT` unfolds to). Every builder's `PreT` (`StackObj` 48 and alignment) and `from_elem`'s `FromElemPreT`, `memset`'s, `keccak_f`'s and `alloc`'s were closed by the executor at every site; `memcpy`'s `CopyPreT` by `mc_pre` (buffer destinations) and inline (the state copy, frame to frame); all kernel-checked inside `total`, whose only hypotheses are the callees' contracts.

## D4. Why the footprints stay apart from `B`

- 187's result (`sret = top - 896`, the tail of the `Table` at `top - 920`): `FlushesFormT` only (`FlushesKeccakBaseT.PostT`); footprint below `N = NEXT` at its exit (`k_ok`); everything written before the alloc is the frame or `from_elem`'s buffer (at or above `N`); `B ≥ N` (`al_ok`).
- 188 to 191's results: their posts put the footprint at or above `NEXT` at their entry, which is at least `B + 480` (`bstep`, `G`'s `B + 480 ≤ NEXT`). Later calls write the frame (outside `Prot`) or fresh memory above every footprint built before (`G.agree`'s heap clause).
- The copies into `B` (`mstep`): `memcpy`'s `CopyOut` is inside `[B + 80 c, B + 80 c + 72)` (`dwords_bounds`), so every `FB` and every earlier buffer `Table` is kept (`hkB`); the new buffer `Table` by `TB.copy` with the words from `memcpy`'s bytes (`SumFlatT.cp_word`); the tag by a fresh store (`MemOk.fresh`).

## Evidence

- `cd formal/rv64mc && campaign/scripts/lean-slot.sh --timeout 3500 lake build Rv64mc.Proof.Layout.TablesBaseT Rv64mc.Proof.Layout.TablesT.Head Rv64mc.Proof.Layout.TablesT.Loop Rv64mc.Proof.Layout.TablesT.Mid Rv64mc.Proof.Layout.TablesT.Rounds Rv64mc.Proof.Layout.TablesT.Copy Rv64mc.Proof.Layout.TablesT.Tail Rv64mc.Proof.Layout.TablesT Rv64mc.Table.LayoutT7a6` (under `ulimit -v 25165824`, `LEAN_NUM_THREADS=8`, the brief's slot variables) -> `Build completed successfully (5572 jobs).`, no warning from these modules (the only warning in the log is `Proof/Field/Reverse.lean`'s pre-existing module-system note). Fresh build times seen: `TablesT/Mid` 4.5 s, `TablesT` 6.7 s, `LayoutT7a6` 1.4 s; each part file elaborates in a few seconds with `lake env lean`.
- Axioms: `#guard_msgs` pins `[propext, Classical.choice, Quot.sound]` on `TablesT.total` and `LayoutT7a6.tables`.
- `git diff b06d4b572 -- '*.lean' | grep -cE '^\+.*\b(sorry|admit|native_decide|bv_decide|implemented_by|maxHeartbeats|maxRecDepth)\b|^\+axiom'` -> `0`; no em or en dash added (`-> 0`); every Lean line at most 120 characters (checked by character count).
- `git diff --name-status b06d4b572 HEAD`: `A` for `Proof/Layout/TablesBaseT.lean`, `TablesT.lean`, `TablesT/{Head,Loop,Mid,Rounds,Copy,Tail}.lean`, `Table/LayoutT7a6.lean`; `M` for `README.md`, `notes/total-status.md`. No existing Lean file changed.
- `Table` hypotheses: env; clmul table; keccak tables (`HashT.KeccakTables`, through `keccak_f`); the `InData` facts the builders' instances carry (`bytecode bound`, `[&[Form]] concat bound`, `Vec<Form> spec_extend bound`, `Form::sum map tables`, `flushes_keccak table`, `flushes_arith tables`, `flushes_set columns`, `flushes_deref columns`, `flushes_jump columns`). All already in the legend; no new environment fact.

## Ledger

Row 175 `yes` (modules, `LayoutT7a6.tables`, open hypotheses). The `tables` obligation (the builders' posts) struck and marked met by `TablesT.total`, saying which post each builder contributes. New obligation entry for `build_layout` (45): `tables`' `PreT` at its one site and what `PostT` gives it. README `Proof/` bullet and `Table/` list.

## Engineering notes

- `omega` on `t - c1 ≤ a ⊢ t - c2 ≤ a` hit the recursion limit (the brief's lesson); the frame bounds in my statements are additive (`top ≤ x + 848`), which avoided it.
- Implicit arguments determined only by a later argument (`MemOk.slot`'s `a`, `cp_word`'s `n`, `h55`'s registers) made `by omega` run on metavariables; given explicitly, or the term `refine`d first.
- A `simp only [BitVec.toNat_add, BitVec.toNat_ofNat]` over `ofNat (k + 1) + (-1)` ran out of memory (a Lean panic under the cap); rewritten with `BitVec.ofNat_add_ofNat` and a closed `1 + (-1) = 0` by `rfl`. `simp` over `(200#64).toNat` in a hypothesis also ran out of memory; `show ... = 200 from rfl` instead.
- Wave 7 lesson about `sorry`: iteration happened in scratch copies; no committed file ever held one.

## Not done

- Nothing in 175. Not reviewed (no review round in this batch). `build_layout` (45) not started.

## Where to look hardest

- `PostT`'s use by 45 (D1), above all whether `walk` (42) needs more of the `Table`s than 45 can pass on (the `Vec<E>`s' lengths are not stated).
- `G.agree`'s and `mstep`'s heap clause: every write of a call after the alloc is in the frame, fresh, or (the `memcpy`s and tags) inside `B`; the footprints are off `B` by `FB`.
- `TablesT.Loop`'s measure (`x12 = k + 1`, back edge only when `k ≠ 0`, `ih (k - 1)`); the loop's stores at `P + 640 + 16 (25 - k)` stay within the first 1472 bytes (`buf92`, `len = 92`).
- The `len < 40` branch to `slice_index_fail` is not refuted, only handled as an abort (`AbortStop` through `Aborts`); `len = 92` is known, so it is dead in fact.
