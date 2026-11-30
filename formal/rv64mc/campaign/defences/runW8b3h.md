# Defence: wave 8 track B3h (`main` with no abort but on undecodable input, `MainSpecB`)

- Worktree `/home/devops/leanEthereum/leanVM-t5`, branch `formal/rv64mc-boolb-b3h`.
- Base `96357f397`, head 5bf77ea1e, diff range `96357f397..5bf77ea1e`.
- Commits: `a1a136e31` (stage 1: `Proof/MainB/Budget`, `Cuts`, `Callees`, `Total`, `BcWalk`), `e7b15d662` (stage 2: the thirteen parts), `5bf77ea1e` (stage 3: `Table/BoolB3h`, `Final/MainSpecBProof`, README, `notes/total-status.md` row, `notes/walk-obligations.md` bullet).

## D1. The route: split on `decodeInput words`, no stopping set where it decodes

- **What.** `Proof/MainB/Total.lean`: `mainSpecB_of (ht : MainSpecT env p i need) (hb : ∀ words, words.length < maxInputWords → decodeInput words ≠ none → HoldsT env p i need (MainPre env words) MainPostT (Stop := fun _ _ _ _ => False)) : MainSpecB env p i need`, by cases: where `decodeInput words = none`, `MainSpecT`'s stop (`a0 = 2`) is `MainStopB`'s (`⟨hs, hd⟩`, `mono_stop`); where it decodes, the stop is empty. `totalB` gives `hb` from thirteen parts (`MPartB`, no `hstop` hypothesis), composed as `MainT.total` composes its parts.
- **Why.** B3a's coordinator note left the choice between one proof with `MainStopB` (every abort mapped to the decoder, `Input::digest` by `shortStop`, every reservation either fitting or allowed to abort) and the split. The split is strictly smaller: on an undecodable input `MainSpecT` (proved, `Final/MainSpecTProof.lean`) already says all that `MainStopB` asks; on a decodable one no abort is allowed at all, so every callee is called by a no-stop contract, `Input::digest` by `inputDigestW` (four words left, from the decoder), every `try_allocate_in` by `tryAllocateInRv64W` under `Fits`, and every branch to `halt`/`handle_error` is refuted rather than called. No contract with a stopping set is needed below `main`, and no new stop vocabulary.
- **Claims.** `MainSpecB`'s promise "no out-of-heap" is kept: on a decodable input no allocation fails (`Fits` at each), and on an undecodable one an abort is `a0 = 2` with `decodeInput words = none`, whichever abort it is.

## D2. The heap: a potential, `NEXT + 64 (words left) ≤ Tb + owe s`

- **What.** `Proof/MainB/Budget.lean`: `owe s` (bytes reserved by the decoder in state `s` for items not yet read: 16 a scalar, 24 a phase, 56 a path, 8 a leaf word, 32 a sibling), `need s` (words those items still take), `Tracks.need_le` (`need s ≤ words left` on a decodable input, from `Eats` of `cont s`), `Tracks.owe_le` (`owe s ≤ 24 · words left`), `Tb = 0x20000000 + nbMax + 64 · 2^16 = 681065216`, `nb_le` (`Bytecode::new`'s `nbBudget n ≤ nbMax = 140000000` for `n < 2^16`), `tb_wB : Tb + wB ≤ 0x78000000`, `mainB_heap : (Tb - 0x20000000) + wB ≤ 0x78000000 - 0x20000000`.
- **Why.** `main` reserves as soon as it reads a count, before the items, and nests three loops; a prefix sum of constant allowances (as `walk`'s `wB`) does not fit a loop whose count comes from the input. The potential is paid by words: each word read gives back 64 bytes, each reservation of `c` bytes plus `try_allocate_in`'s rounding `7` is paid by the count word just read (64 bytes) and raises `owe` by `c`, each item read lowers `owe` by its reservation (`16` for 2 words, `24` for at least 1, `56` for at least 3 (with the leaf's 7), `8` for 1, `32` for 4). At every cut `owe ≤ 24 · words left` on a decodable input, so `NEXT ≤ Tb` throughout and each reservation's `Fits` holds (`NEXT + c + 7 ≤ Tb + owe - 64 · left ≤ Tb < heapEnd`).
- **Claims (budget satisfiable, the W8common rule).** `main`'s budget from `NEXT = heapStart` is `Tb - heapStart + wB = 144194304 + 973907216 = 1118101520 ≤ 0x58000000 = 1476395008` (`mainB_heap`), margin `358293488`; not below `2^30` (as B3a/B3d foresaw), and stated against the heap as the brief asks. No compounding: `Tb` is a closed constant, every per-cut fact is linear in the position and `owe`.

## D3. The cuts

- **What.** `Proof/MainB/Cuts.lean`: each B cut is `MainT`'s cut's conjuncts (grouped first, same labels and registers), `BcW env M0 (sp + 0x58)` (the bytecode a Model bytecode and its blocks' `BPos`, at the memory `M0` of `Fr`, so no part between label 47 and 237 touches it), and `DB env words s ptr len M` (`∃ pos, DecodeAt words s pos ptr len ∧ NEXT + 64 (L - pos) ≤ Tb + owe s`) with `s`'s counts tied to `main`'s loop counters (`n + k = ph`, `q.phases + 1 + k = ph`, `q.paths + i = n`, `j` siblings left). `I14B` adds `NEXT` as at the entry (the prologue's 13 stack stores miss `NEXT`'s address; proved in `totalB`).
- **Why.** `MainT`'s cuts hold the reader as a (pointer, words left) pair in memory or registers; `DecodeAt` (B3c) is stated over that pair, so a cut adds the decoder without restating the input. The counts tie the decoder's loop to the binary's (so a zero-word step, `.path` with no paths left to `.phase`, `.sib _ _ _ 0 _` to `.path`, fires exactly when the binary leaves its loop). `BcW` at `M0` rather than at the current memory avoids a frame argument per store.

## D4. Stage 3: `MainSpecB` at the image

- **What.** `Table/BoolB3h.mainB` (env facts as hypotheses, as `BoolB3d.walkB`): `totalB` at `Idx.Main` with the parts instantiated by `BoolB1d4.bytecodeNewW`, `BytecodeP8P3o2.bytecodeNewF`, `BoolB3a.inputDigestW`, `BoolB1a2.tryAllocateInRv64W`, `BoolB0.memcpyW`, `BoolB3d.verifyExecutionB`. `Final/MainSpecBProof.mainSpecB_image : MainSpecB env (liftProg fns) Start.link.main.idx need` with no hypothesis (`EnvFacts` and `mainSpecT_image`, `hlo` by `decide` since `staticLo = heapEnd` at `env`), and `rv64_boolVerdict_of_w : MainSpecW … → BoolVerdict image`.
- **Pre at the call sites.** `MainSpecB` is the end statement's hypothesis; `rv64_boolVerdict_w` takes it verbatim. `walk`'s `CtxB` at `Main 250` (`sites2.py verifyExecution`, one site): `st` from `I237B`'s stream `MBuf`, `bc`/`pos` from `BcW` at `M0` by `BcW.walk` (item 1's lemma: `bPos_grow` carries `BPos` over `Grow`, then `BPos.posW` at any stack top), `fit` from `DB` at `.done` (`NEXT ≤ Tb`) and `tb_wB`.
- **Evidence.**

```
$ campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.MainB.Budget Rv64mc.Proof.MainB.Cuts Rv64mc.Proof.MainB.Callees Rv64mc.Proof.MainB.Total Rv64mc.Proof.MainB.BcWalk   rc=0
$ campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Table.BoolB3h          rc=0 (no warning from these modules)
$ campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Final.MainSpecBProof   rc=0
```

Pins `[propext, Classical.choice, Quot.sound]` (or fewer, as printed) on `Tracks.owe_le`, `nb_le`, `tb_wB`, `mainB_heap`, `input_kept`, `totalB`, `mainSpecB_of`, `BcW.walk`, every part theorem, `BoolB3h.mainB`, `mainSpecB_image`, `rv64_boolVerdict_of_w`. No `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `implemented_by`; no heartbeat or recursion option (grep over the new files); lines at most 120 characters (python), no en or em dash.

## D5. The parts (workers' fragments follow verbatim)

### Fragment WA

## Worker A: parts `S14B`, `S28B`, `S64B`, `SCpB` (`Proof/MainB/{S14,S28A,S28B,S64,SCp}.lean`)

Common to all four: the T part's run (`MainT.s14`, `s28a`, `s28b`, `s64`, `sCp`) with `halt` (pc 554) and `handle_error` (pc 558) as `rv_symT` stops; every such goal is closed by contradiction, never by a call. A `halt` goal is `DecodeAt.abort` on the decoder's state with too few words left (contradicting `MCtxB`'s `decodeInput words ≠ none`); the `Err` goal contradicts `try_allocate_in`'s tag `0`. Callees are called by their no-abort contracts only, sealed as in T where their posts are large.

### A1. `S14B` (`S14.lean`, `s14B` = `s14aB` to the internal cut `I25B` at label 25, then `s14bB`)

- **What.** `I25B words := MainT.I25 ∧ NEXT M = NEXT m ∧ (R .x12).toNat < 2^16 ∧ ∃ bc pos, DecodeAt words (.pub bc) pos (reader at sp+0x48, sp+0x50)`. `newBF`: `NewB` and `NewF` joined by `HoldsT.and_both` (each lifted to `max needN needF` by `mono_need`) and `HoldsT.exists_ghost` over the slice, so the call names one contract with no stop.
- **Why.** Label 14 (`a0 = 0`) is `.count` on no words (`s14_abort0`); label 18 (`len - 1 <u n`) is `.code n` with fewer than `n` words (`s14_abort1`). Otherwise `DecodeAt.read_count` then `read_code` place the decoder at `.pub` at exactly the stored reader (`s14_dec`, with `s14_e1`, `s14_e2` the two words' equations). The call's `Fits nbBudget`: `NEXT = 0x20000000` (entry, unchanged to label 25), `n < 2^16`, `nb_le`, `heapEnd = 0x78000000` (`s14_newPre`, which reuses T's `newPre` for `PreT` on the slice T picks). At `I28B`: the decoder's reader words are kept by the call (`call_at`'s `rd`); budget `NEXT' ≤ 0x20000000 + nbBudget ≤ 0x20000000 + nbMax` and `words.length < 2^16` give `NEXT' + 64 (len - pos) ≤ Tb + 0` (`s14_bud`). `BcW` or niche (`s14_bcw`): case on `Model.newRust ws` in `PostF`'s `ResultBytecodeAt`; `none` is the niche tag; `some bc` gives `BytecodeAt` at `res + 0`, `PostB`'s niche case contradicts the tag, its other case gives `BPos` from `NEXT` at the call (`≥ 0x20000000`, `BPos.mono_lo`) with the length word `res + 24 = x12`.
- **Claims.** No new hypothesis on the callee beyond `NewB`, `NewF` at `L.new.idx`; no cut weakened.

### A2. `S28B` (`S28A.lean` to label 47, `S28B.lean` from it; `s28B` composes `s28aB`, `s28bB`)

- **What.** `I47B words := MainT.I47 ∧ BcW env M (sp+0x58) ∧ ∃ bc, DB env words (.pub bc) reader M`. `BcW.move`: `BcW` at `a` in `M` gives it at `b` in `X` when `X` copies the 64 bytes from `a` to `b`, keeps `a`'s 64 bytes and every word below `M`'s `NEXT` (`Grow`), with `VecT`/`BlocksT` at `a` (the `I28` facts) for the positions' liveness. Sealed wrappers `S28.DigP/DigQ/TaP/TaQ`.
- **Why.** `BcW.move`: `bytecodeAt_keep` from `M` to `X` at `a`, then within `X` from `a` to `b`: length word, the IV's bytes (`s28_byte`: same offset in a copied doubleword), the blocks' header (`vecAt_move`); `BPos` by the header words and `s28_bPos_grow` (the same argument as `BcWalk.bPos_grow`, own name to avoid a clash). The niche branch returns `1` (`X254`) as in T. `Input::digest`'s `DigestPreB` needs four words: `.pub` aborts on fewer (`s28_pub4`); its post advances the reader by 32 bytes and 4 words, the decoder to `.streamCount` (`s28_dig`), `NEXT` not raised. Label 52 (`len = 0`) is `.streamCount` on no words. The count (`s28_count`): the word at the reader is `words[pos]` (`DecodeAt.getMem`, `input_kept`), the decoder to `.stream bc pi c []`, `c < 2^16` (`Tracks.stream_le`, `count_lt`), `16 c ≤ 24 (words left)` (`Tracks.owe_le`). `try_allocate_in`'s `Fits`: `NEXT ≤ Tb` and `c < 2^16` (`s28_fit`, `Tb_val`); `c * 16 + 8 ≤ 2^63`. The `Err` branch contradicts the tag `0`. At `I64B`, `M0` is label 47's memory, `BcW` from `I47B` unchanged; budget `NEXT'' + 64 (L - (pos+5)) ≤ Tb + 16 c` from the count's 64 bytes and the reservation's `16 c + 7` (`s28_bud`).
- **Claims.** `BcW.move` reads only the 64 header bytes and words below `NEXT`.

### A3. `S64B` (`S64.lean`)

- **What/Why.** The executor's `x8 + (2^64 - 1)` is `x8 - 1` (`s64_sub1`). With `c = 0` the decoder passes `.stream _ _ 0 _ → .phaseCount` with no word (`s64_zero`, `DecodeAt.advance` with `k = 0`), `owe` drops to `0`; label 92 (`len - 1 = 0`) is `.phaseCount` on no words. With `c ≠ 0`, `ICpB`'s decoder is `I64B`'s with `acc = []`.

### A4. `SCpB` (`SCp.lean`)

- **What/Why.** `Total.loop` on `a5` as T. Labels 74, 75 (one or no word left) are `.stream _ _ (n+1) _` aborts (`sCp_short`). A scalar is two words (`sCp_step`, reader `+16`, words `-2`, `sCp_sub2`); `NEXT` kept by the stores (`fr_heap`), `owe` drops by 16 and 128 bytes come back. After the last scalar (`a5 - 1 = 0`, so `n = 0` and `a2 - 2 = a0`), `s64_zero` gives `.phaseCount` at `(a1, a0)` with `owe = 0`; label 88 (`a0 = 0`) is its abort.

### Evidence

- `lake build Rv64mc.Proof.MainB.{S14,S28A,S28B,S64,SCp}`: rc 0 each; `#guard_msgs` pins `[propext, Classical.choice, Quot.sound]` on `s14B`, `s28aB`, `s28B`, `s64B`, `sCpB`. No `sorry`, no raised `maxHeartbeats`/`maxRecDepth`, lines at most 120 characters.

### Fragment WB

## Worker B: parts `S93B`, `SPhB`, `SPeB` (`Proof/MainB/S93.lean`, `SPh.lean`, `SPe.lean`)

### S93B (`s93B`, labels 93 to 131/237)

- **What.** `MainT.s93`'s executor run, with `try_allocate_in` called by `TaW` and no stopping set. The stops are 262, 474 and 566 (label 283, the `handle_error` branch). The decoder at `.phaseCount h` reads `ph = words[pos]`: `DecodeAt.getMem` with `input_kept`, then `read_phaseCount` to `.phase h ph []` at `pos + 1`, with the reader `(a1 + 8, a0 + (2^64 - 1))` (`a0 - 1` written as the template computes it, by `bv_omega`). The helpers `S93.i237B` and `S93.iphB` are `MainT.s93_i237` and `s93_iph`, copied with `M0` named so that `BcW env M0` is carried, and with `DB` moved across the stores (`S93.db_mono`: `NEXT` is no higher). `S93.stay` is a decoder step that reads no word.
- **Why.** T's helpers return the cut as an existential and hide `M0`, but `BcW` is about that `M0`. So they are copied, not called. The `Fr`, `MBuf` and `Done` facts are proved as T proves them.
- **Claims.** (1) Both of `TaW`'s pre goals hold. `ph * 24 + 8 ≤ 2^63` because `ph < 2^16` (`count_lt`, `Tracks.phase_le`). `Fits` because `NEXT + 24 ph + 7 ≤ Tb < heapEnd`: `NEXT + 64 (L - pos) ≤ Tb` at `.phaseCount` (where `owe = 0`), `24 ph ≤ 24 (L - pos - 1)` (`Tracks.owe_le` after the read), and `pos < L`. (2) The `Err` branch is refuted by the post's tag `0` (`taTagAt a = a`). (3) If `ph = 0`, `.phase h 0 [] → .done (h.value [])` reads no word. The budget at `.done` holds because `NEXT' ≤ NEXT + 7` and one word was read. (4) Otherwise `IPhB 0`: the decoder is at `.phase h ph []` and `ph + 0 = ph` (stored at `sp + 0x28`). The budget is `NEXT + 24 ph + 7 + 64 (L - pos - 1) ≤ Tb + 24 ph`.
- **Evidence.** `lake build Rv64mc.Proof.MainB.S93` rc 0. The axioms pin is `[propext, Classical.choice, Quot.sound]`.

### SPhB (`sPhB`, labels 131 to 168/117)

- **What.** `MainT.sPh`'s run with stops 336, 234, 554 (halt) and 568 (`handle_error`). `n + k = ph` and `k < ph` give `n = n' + 1`. Then `read_paths` gives `.path ⟨h, n', acc, q, []⟩`. `SPh.ipeB` and `SPh.ipaB` are `MainT.sph_ipe` and `sph_ipa` with `M0` named, `BcW` and `DB` (`SPh.st2_db`, which takes the reader across the two frame stores of `st2`). `sph_core` is reused unchanged.
- **Claims.** (1) Halt is refuted. `len = 0` means no word is left (`DecodeAt.len_eq_zero`), and `step (.phase h (n' + 1) acc) [] = .abort`, so `decodeInput words = none` by `DecodeAt.abort`, against `MCtxB`. (2) `Fits`: `NEXT + 56 q + 7 ≤ Tb - 33`, from `NEXT + 64 (L - pos) ≤ Tb + 24 (n' + 1)` and `24 n' + 56 q ≤ 24 (L - pos - 1)` (`owe_le`). The bound `q * 56 + 8 ≤ 2^63` holds since `L < 2^16`. (3) `Err` is refuted by the tag. (4) Out budget: `NEXT' + 64 (L - pos - 1) ≤ Tb + 24 n' + 56 q`. When `q = 0`: `IPeB k` with `q.paths = 0` and `q.phases + 1 + k = ph`. Otherwise: `IPaB k 0` with `q.paths + 0 = s4`.
- **Evidence.** `lake build Rv64mc.Proof.MainB.SPh` rc 0, with the axioms pin.

### SPeB (`sPeB`, labels 117 to 131/237)

- **What.** `MainT.sPe`'s run unchanged: stops 262 and 474, with no calls. `SPe.hdrB` is `MainT.ipe_hdr` taking `IPeB`, returning `M0` named with its `BcW` and `NEXT` not raised by the three heap stores (`fr_heap_store`'s equalities). `SPe.iphB` and `SPe.i237B` are `ipe_iph` and `ipe_i237` with the decoder added. `SPe.step_path0` is `.path q` with `q.paths = 0` going to `.phase q.head q.phases (q.acc ++ [q.pacc])` with no word read.
- **Claims.** The reader's frame words are kept, because the header is in the heap below `NEXT` (`hdrB`'s `hrd` for addresses at or above `stackLimit`). For `IPhB (k + 1)`: one step with no word, `owe` equal (`24 q.phases + 56 · 0`), and `q.phases + (k + 1) = ph`. For `I237B`: `k + 1 = ph` (branch condition) and `q.phases + 1 + k = ph` give `q.phases = 0`. Then two steps with no word reach `.done`, at reader `(sp + 0x48, s0)` with `s0` reloaded from `sp + 0x50`, and the budget has `owe 0`.
- **Evidence.** `lake build Rv64mc.Proof.MainB.SPe` rc 0, with the axioms pin.

### Common

- Signatures: `s93B` and `sPhB` take `(hnA : 416 + needA ≤ need) (hta : TaW env p L.tryAllocateInInVerifierRv64.idx needA)` and no `handle_error` or `halt` contract (both are refuted). `sPeB` takes `(hn : 416 ≤ need)` like T's `sPe`, with no `hL`.
- No `maxHeartbeats` or `maxRecDepth` was raised. A first draft hit a kernel "deep recursion" in `s93B`. The cause was a defeq `hbud : … ≤ Tb + owe (.phaseCount h)` used as `… ≤ Tb`, where the kernel unfolds `Tb`'s closed sum (the PROVING.md pitfall). The fix rewrites `owe _ = 0` by `rfl` and then `Nat.add_zero`.
- Memory: the import closure of `MainB.Cuts` alone is about 7.0 GB RSS, so `lean-check.sh` with cap 7 kills these files. They were checked with `lake build` instead, with peaks of 7.41, 7.46 and 7.34 GB.

### Fragment WC

### Worker C: the path loop (`SPaB`, `SLfB`, `SLeB`, `SSbB`, `SPsB`)

Files (all new, `formal/rv64mc/Rv64mc/Proof/MainB/`): `SPaBase.lean` (shared helper), `SPa.lean`, `SLf.lean`, `SLe.lean`, `SSb.lean`, `SPs.lean`. Each part adapts the `MainT` part of the same name and imports it; no existing file edited.

#### Shared: `SPaBase.lean`

- **What.** `spa_dbMono` (`DB` kept by a memory whose `NEXT` is not higher), `spa_word` (`DecodeAt.getMem` with `input_kept`: the word `k` past the reader in `main`'s memory is `words[pos + k]`), `spa_drop` (`List.drop_eq_getElem_cons`), `spa_sib0` (`DB` at `.sib q idx leaf 0 sacc` gives `DB` at `.path (q.push idx leaf sacc)` at the same reader: `Tracks.next` on the zero-word step, `owe` equal).
- **Why.** Every part carries `DB` across stores or calls that do not raise `NEXT`, and two parts (`SLeB`, `SSbB`) end on the zero-word step to the paths' loop.

#### Why the `MainT` cut lemmas are restated, not called

The `MainT` helpers that build a cut (`ile_of`, `ilf_of`, `lf_core`, `le_post`, `isb_next'`, `ips_next'`) return `∃ M0 Mh Mp, …`; the B cut needs `BcW env M0 …` at the same `M0`, which an opaque existential cannot give. Each is restated with `M0` pinned (`ileB_of`, `ilfB_of`, `lfB_core`, `lePostB`, `isbB_next'`, `ipsB_next'`), copying the `MainT` proof and adding the decoder; every lower-level `MainT` lemma (`keep`, `keepR`, `Fr.keepS`, `Fr.keepSR`, `PL.keepS`, `Grow.ofKeepS`, `mbuf_ta`, `res_out`, `left_toNat`, `st7_*`, `addr56`, `sbDgOut`, `sbCpOut`, `readerB_of`) is called, not copied.

#### `SPaB` (`SPa.lean`, `sPaB`)

- **What.** From `IPaB k i`: `q.paths = mm + 1` (from `q.paths + i = n`, `i < n`); `Tracks.path_le` gives `3 (mm + 1) ≤` words left, so the `halt`s at labels 169 and 171 (`len = 0`, `len = 1`) are refuted; the two header words are `words[pos]`, `words[pos + 1]` (`spa_word`), the decoder's step (`DecodeAt.advance`, `k = 2`) goes to `.leaf {q with paths := mm} idx l` at `(ptr + 16, len - 2)`, and `Tracks.leaf_le` refutes label 175 (`len - 2 <u l`). `try_allocate_in` by `TaW` (count `l`, size `8`, align `8`): `l * 8 + 8 ≤ 2^63` from `l ≤ words.length < 2^16`; `Fits` (`NEXT + 8 l + 7 ≤ heapEnd`) from `DB`'s `NEXT + 64 (words left) ≤ Tb + 24 ph + 56 (mm + 1)` and `Tracks.owe_le` (`24 ph + 56 (mm + 1) ≤ 24 (words left)`), so `NEXT + 8 l + 7 ≤ Tb + 7`. The `Err` branch (label 185 to 269, pc 538) is refuted by the post's tag `0` (`hret1_18`). The new `DB` at the leaf: `NEXT' ≤ NEXT + 8 l + 7`, two words read give back `128` against `owe`'s drop of `56` and rise of `8 l`. `ileB_of` gives `ILeB`, `ilfB_of` `ILfB`.
- **Claims.** Stops `[386, 396, 538, 546, 554]`; every goal at 538 or 554 closed by contradiction, none by a callee contract.

#### `SLfB` (`SLf.lean`, `sLfB`)

- **What.** `MainT.sLf`'s loop (`Total.loop`, invariant `LfIB` = `ILfB` with `a1 = a3 + 8 c`); each store at `a3` in the leaf's buffer (above `Mp`'s `NEXT`, below `NEXT`, not `NEXT`'s address) keeps `NEXT` (`MemOk.fresh`), so `DB` at `(s8, s9)` and the leaf's length `s6` is kept (`spa_dbMono`); `ph`'s frame word is kept by the store's address being in the heap. No abort in the loop.

#### `SLeB` (`SLe.lean`, `sLeB`)

- **What.** From `ILeB`: `Tracks.need_le` at `.leaf q idx l` gives `l + 1 ≤` words left, refuting label 198 (`s9 = s6`). `DecodeAt.read_leaf` then `read_sibCount` (the count `h = words[pos + l]` at `s8 + 8 l`, `a0 = 8 s6` turned into `BitVec.ofNat 64 (8 l)` from `RdR`); the stored reader `(s8 + a0 + 8, s9 + ~s6)` equals the decoder's `(ptr + 8 l + 8, len - l - 1)` by `left_toNat` and `len_toNat`. `TaW` (count `h`, size `32`, align `1`): `h * 32 + 1 ≤ 2^63` from `Tracks.sib_le`; `Fits` from `DB` and `Tracks.owe_le` at `.sib q idx leaf h []` (`24 ph + 56 pa + 32 h ≤ 24 (words left)`), `NEXT` of the memory after the two frame stores equal to `M`'s (`Tactic.next_setMem`). `Err` (label 214 to 273, pc 546) refuted by the tag. `lePostB` (`MainT.le_post` with `M0` pinned) gives the `IPs` facts, `BcW` and `DB` at `.sib q idx leaf h []` at the stored reader; `h = 0` gives `IPsB` (`lePsB`, through `spa_sib0`), else `ISbAB` with `j = h` (`leSbB`).
- **Budget.** `NEXT' ≤ NEXT + 32 h + 7`; the `l + 1` words read give back `64 (l + 1)` against `owe`'s `- 8 l + 32 h`.

#### `SSbB` (`SSb.lean`, `sSbB`)

- **What.** `Input::digest` and `memcpy` behind sealed no-abort contracts built from `DigW` and `CpW` by `Isa.TContract.mono`: `SbDgPreB` (`MainT.SbDgPre` and `4 ≤` the reader's length word) to `SbDgPostB` (`ReaderB`, the reader's pointer `+ 32` and length `- 4` from `InputDigestPostS`, `NEXT` not higher from `PostW`); `SbCpPreB` (`MainT.SbCpPre` and `a + 32 ≤ NEXT`, which gives `CpW`'s `Placed`) to `NEXT` not higher. The executor's pre goals: `4 ≤ len` from `Tracks.sib_le` at `.sib _ _ _ (j + 1) _`; `s10 + 32 ≤ NEXT` of the memory after the digest from `ISbB`'s destination equation and the siblings' buffer below `Mp`'s `NEXT`. `isbB_next'` (`MainT.isb_next'` with `M0` pinned): the reader in `M2` is `M`'s moved four words (the copy writes only `[s10, s10 + 32)`), `sb_step` (the decoder's step on four words, `DecodeAt.advance` with `k = 4`) gives `.sib q idx leaf j (sacc ++ [d])`, the budget gains `256` against `owe`'s `32`; the counter at `0` gives `IPsB` through `spa_sib0`.
- **Claims.** No abort site in labels 219 to 231 besides the callees, whose contracts have no stopping set.

#### `SPsB` (`SPs.lean`, `sPsB`)

- **What.** `ipsB_next'` (`MainT.ips_next'` with `M0` pinned): the seven header stores at `Q + 56 i` lie in the heap, below `heapEnd` (`st7_next`: `NEXT` equal) and apart from the stack, so the reader's frame words and `ph` are kept and `DB` with them. `i + 1 = n` gives `IPeB` (`q.paths = 0` from `q.paths + 1 + i = n`), else `IPaB k (i + 1)`.

#### Evidence

```
$ lake build Rv64mc.Proof.MainB.SPaBase   rc=0
$ lake build Rv64mc.Proof.MainB.SPs       rc=0
$ lake build Rv64mc.Proof.MainB.SLf       rc=0
$ lake build Rv64mc.Proof.MainB.SPa       rc=0
$ lake build Rv64mc.Proof.MainB.SLe       rc=0
$ lake build Rv64mc.Proof.MainB.SSb       rc=0
```

(each through `memslot.sh` and `lean-slot.sh`, one at a time). `lean-check.sh … 1800 7`: `SPs` rc 0 peak 7231976 KB, `SLf` rc 0 peak 7181328 KB, `SPa` rc 0 peak 7299628 KB; `SLe` killed by the 7 GB watchdog (rc 137, 7364120 KB): a file importing only `Rv64mc.Proof.MainB.Cuts` peaks at 6985348 KB, so the cap leaves about 350 MB to elaborate; `SLe` and `SSb` were checked by `lake build` only. Pins `[propext, Classical.choice, Quot.sound]` on `sPaB`, `sLfB`, `sLeB`, `sSbB`, `sPsB`; no `sorry`, no heartbeat or recursion option raised; lines at most 120 characters, no en or em dash (checked by a character count).

### Fragment WD

### Worker D: `SFinB` (`Proof/MainB/SFin.lean`) and `BcW.walk` (`Proof/MainB/BcWalk.lean`)

#### D-1. `BcW.walk` (item 1: `Bytecode::new`'s `BPos` to `walk`'s `PosW`)

- **What.** `bPos_grow`: `BPos env lo bound M A n` is kept by any `X` with `Grow env M X` (every word below `NEXT` kept, `NEXT` no lower), given `BlocksT env M A n`, `lo % 8 = 0` and the headers below `NEXT` (`n = 0 ∨ A + 24 n ≤ NEXT`). `BcW.keep`: `BcW env M0 a`, `BcT env M0 t a` (any `t`), `Grow env M0 M` and the 64 bytes at `a` kept give `BcW env M a`. `BcW.walk`: the same hypotheses give `(∃ bc, Spec.Walk.BytecodeAt env M a bc) ∧ ESumBlocksB.PosW env M top' (vecPtr M a) 0 (vecLen M a).toNat (min (M.getMem (a + 24#64)).toNat (2^14))` for every `top'`.
- **Why.** The brief's route (`BPos.posW` at `M0` then `ESumBlocksB.PosW.keep`) needs every word at or above the source `top` kept from `M0` to `M`, and `Fr` holds no `Mem` for `M0` (only `Mem … m M`, `Grow M0 M` and the 64 bytes), so that hypothesis is not available. It is also not needed: `BPos` puts every element's positions in `[lo, NEXT)` (`EPos`), the element headers lie in the blocks' member buffers (`BufT`'s `Live`) and the block headers in the blocks' buffer (`VecT`'s `Live`), all below `NEXT`, so `BPos` is transported to `M` by `Grow` alone (`BytecodeNewB.EPos.keep`), and `BPos.posW` then gives `PosW` at `M` at any stack top, in particular `walk`'s `sp top`. `BytecodeAt` by `BuildLayoutF.bytecodeAt_keep` (below `NEXT` or in `[a, a + 64)`). The lemma is stated at a general `M`, so it holds after the six stores (at `sp + 0xb8` to `sp + 0xe0`, above `a + 64 = sp + 0x98`).
- **Claims.** No hypothesis on the stack's words; `top'` free.

#### D-2. `sFinB` (labels 237 to 254)

- **What.** `theorem sFinB (p) (i) (L) (hp : p[i]? = some (tmpl L)) (hL : L.WF p) {need needV : Nat} (hnV : 416 + needV ≤ need) (hve : WalkB.specB env p L.verifyExecution.idx needV) (words : List Word) : SFinB env words p i need`. Helpers: `done_len` (`DecodeAt words (.done v) pos ptr len` and `decodeInput words ≠ none` give `len = 0`), `VePreB` (sealed: `x2 = sp top ∧ Ctx ∧ CtxB` at `sp top`), `veSealedB` (`WalkB.specB` to that pre, post `True`, no stop), `ctxB_of`, `vePreB_of`.
- **Why.** The leftover check (237, `bne s0, 0 → 277`): `I237B`'s decoder is at `.done v` with reader length `s0`; a nonempty rest gives `Tracks.done_cons`, `decodeInput words = none`, against `MCtxB`. So `R .x8 = 0` is put into the register file (`rv_introT`) and the executor's branch to `halt` is left with `¬ 0#64 = 0#64`, closed by `absurd rfl`; no `halt` contract is taken. The rest is `MainT.sFin`'s: `ctx_of` gives `Ctx`, `x254_of` and `veOut` close `X254`.
- **Which `I237B` fact discharges each `CtxB` field** (at the call: `r .x11 = sp + 0x58 = top - 328`, `r .x13 = sp + 0xb8`, stack pointer `sp top`, memory `st6P M …`):
  - `st`: the stream's length word `sp + 0xc8` is `R .x18`, its pointer `sp + 0xc0` is `R .x20` (`st6P_get`); `I237B`'s `MBuf env M0 M (R .x20) (16 * (R .x18).toNat)`: `16 n = 0` gives the length `0`, otherwise `R .x20 + 16 n ≤ NEXT M = NEXT (st6P M …)`, `Placed`'s first disjunct.
  - `bc`, `pos`: `BcW env M0 (top - 328)` (`I237B`'s second conjunct) by `BcW.walk` with `Fr`'s `BcT env M0 (sp top) a`, `Fr`'s `Grow env M0 M` composed with the stores' `Grow` (they lie above `NEXT`'s address and below `top`), and `Fr`'s 64 bytes at `a` kept since `M0`, through `st6P_keep`.
  - `fit`: `I237B`'s `DB env words (.done v) …`: `NEXT M + 64 (words left) ≤ Tb + owe (.done v) = Tb`; the stores keep `NEXT`; `tb_wB : Tb + wB ≤ 0x78000000` and `MCtxB`'s `heapEnd = 0x78000000`.
- **Statement of record** (`python3 campaign/scripts/sites2.py verifyExecution`): one call site, `Main 250` (`a0 = sp + 0xe8`, `a1 = sp + 0x58`, `a2 = sp + 0x98`; `a3 = sp + 0xb8` at label 248), and `verify_execution` tail-calls `walk` (`Verifier/VerifyExecution 1 tail`) with its arguments unchanged. `CtxB`'s four fields are all proved at that site from `I237B` (above), so `CtxB` is what `main`'s call site gives; no cut problem found.
- **Evidence.**

```
$ campaign/scripts/lean-check.sh Rv64mc/Proof/MainB/BcWalk.lean 1800 7    rc=0, time 2.74 s, peak 7165564 KB
$ campaign/scripts/lean-check.sh Rv64mc/Proof/MainB/SFin.lean 1800 7      rc=0, time 3.56 s, peak 7219320 KB
$ campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.MainB.BcWalk Rv64mc.Proof.MainB.SFin   rc=0
```

Pins `[propext, Classical.choice, Quot.sound]` on `BcW.walk` and `sFinB`. No heartbeat option, no `sorry`; lines at most 120 characters, no en or em dash (checked by a character count).



## Not done

- The memory rule: `lean-check.sh`'s 7 GB per-check cap I set for the workers cannot be met by any `MainB` part (the imports alone take about 7.0 to 7.1 GB); the parts were checked by `lake build` through the slot script and a 4-slot semaphore instead, peaks about 7.2 to 7.5 GB per process, at most four at once (about 30 GB in the worst case, above the 28 GB the brief asks; in practice the workers' processes were short, a few seconds each). Two failed drafts (worker A's `S14`, worker B's `S93`) reached 15 GB on a kernel deep recursion before being fixed.
- No review pass by a separate reviewer.
- `inputDigestBS` (`shortStop`) and `inputWordW` remain without a user: the split route does not need them.

## Where to look hardest

- `Budget.lean`'s potential at the four reservations (`S28B`, `S93B`, `SPhB`, `SLeB`) and the leaf's allocation (`SPaB`): that every reservation's `Fits` is derived from the invariant at the state after the count, not assumed.
- `Cuts.lean`'s count ties (`n + k = ph`, `q.phases + 1 + k = ph`, `q.paths + i = n`) and the zero-word decoder steps at loop exits (`SPeB`, `SPsB`, `SLeB`, `SSbB`, `S64B`, `SCpB`).
- `mainSpecB_of`: the split is sound only because `MainSpecT` is stated for every input; check that `MainStopT` is exactly `a0 = 2`.
- `BcW.walk`: it avoids `PosW.keep` (which would need the memory at or above `top` kept from `M0`, a fact `Fr` does not give) by carrying `BPos` itself across `Grow`.

## Coordinator note (review R1)

Clean; squash-merged, the `main` row moved into the no-abort table. Not every `halt` is refuted by `DecodeAt.abort`: `SPa`, `SLe`, `SSb` and `S28B` use the `Tracks.*_le` word-count bounds (both rest on decodability). Duplicates: `s28_bPos_grow` (= `bPos_grow`), `S93.db_mono` (= `spa_dbMono`); `Budget.need` shadows the stack-size `need`. Four parallel `MainB` builds reached about 30 GB, over the 28 GB rule (W8common now limits such checks to three at once).
