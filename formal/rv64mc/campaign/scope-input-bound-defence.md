# Defence: batch R0 (scope of `maxInputWords = 2^24`)

- Base and head `cd0486e8e` (`formal/rv64mc-safety`). No commit. The one repository file written is `formal/rv64mc/campaign/scope-input-bound.md` (uncommitted).
- Scratch: `runR0/gen.py` (synthetic decodable inputs), `runR0/cone.py` (reverse-import cone), `runR0/syn/*.words`. In `measure/ws/measure/src/bin/`: `padprog.rs` (an honest proof of a padded real program), `heapip.rs` (the same simulation with an in-place `realloc`), `frugal.rs` (a frugal `block_members`, checked equal to the reference). Three dependencies were added to `measure/ws/measure/Cargo.toml`. Toolchain `nightly-2026-10-03`, the guest's.

## Decision 1: `BoolVerdict` and `CompleteVerdict` are false at `2^24` on this image

**What.** I report a counterexample to each, not a budget.

**Why.** `Bytecode::new` runs before the proof is read, and its heap grows about 208 bytes a word for adversarial valid bytecodes. A `2^23`-word bytecode fits under `2^24` words of input.

**Claims.**

- The worst valid block costs 4,734,864 bytes (`z = d = 2^14`). Validity allows such blocks only in slots 4 to 11, with slots 7 to 11 needing `KECCAK`.
- The worst `Bytecode::new` at `L = 2^23` is 1,746,949,648 bytes, more than `H = 1,476,395,008`.
- An honest, natively accepted proof of a real program of `2^19` instructions also exceeds `H`.

**Evidence.**

```
$ python3 -I runR0/gen.py runR0/syn/keccak-19.words 19 keccak     # all KECCAK, 8 operand slots distinct per block
$ measure heap runR0/syn/keccak-19.words
input_words=8388615 verdict_ok=false
bytecode_new: bytes=1746949648 blocks=4214626
total_bump_bytes=1746949648 (1666.0 MiB) of heap 1476395008 (118.325%)
$ padprog 19 8 runR0/syn/complete-k8-19.words   # chain program (code_len 79), sentinel SET patched, dead KECCAKs to 2^19
b0=128 code_len=79 sentinel_sets_patched=1 last=Set { o: 0, k: E { c0: 0, c1: 0 } } new_len=524288
words=8430699 (< 2^24: true) bytecode=8388608 proof_words=42090      # prove + verify(...).expect passed
$ measure heap runR0/syn/complete-k8-19.words
input_words=8430699 verdict_ok=true
bytecode_new: bytes=1746828536 blocks=4214176
proof_decode: bytes=347424 blocks=674
verify_execution: bytes=2261520 blocks=10664 max_block=262144
total_bump_bytes=1749437480 (1668.4 MiB) of heap 1476395008 (118.494%)
```

Other shapes at `L = 2^23`:

- `keccak1` (every slot one value): 1,260,488,208.
- `xor` (3 distinct slots): 669,029,904.
- `deref`: 755,016,720.
- `keccakK4` (4 distinct slots): 1,503,718,928, which is 101.9%.
- `complete-k4`: 1,506,224,680 (accepted).
- `complete-k3`: 1,445,421,480 (accepted), which is 97.9%.

So about four distinct operand slots a block already exhaust the heap. Production (`xmss900`) uses 556,385,752 in total.

The closed form `(L/2^18)(8A + 5B + 3C) + 8L + 16 + 24L/2^14` with A = 4,734,864, B = 2,834,624, C = 147,536 gives 1,746,949,648, equal to the measurement byte for byte.

**Residual assumptions.** The guest's allocations equal the native simulation's: the same `alloc` source and toolchain; `TrustedLen` specialisations are type-level; `Bump` has no `realloc`, so the default allocate-and-copy applies, which the simulation reproduces. The Lean `verify` agrees with `crates/verifier` on the `CompleteVerdict` witness (pinned by `formal/check-all.sh vectors`, not proved). The program is a `LeanIsaProgram`: `logSize = 19`, and the `keccak` offsets are arbitrary `K` (`formal/Statement/LeanIsa.lean:146, 453-456`). I did not run the RV64 image itself on these inputs: no emulator was used.

## Decision 2: the parse bound is 24 bytes a word, and the `verify_execution` bound is `wB`

**Claims.** Proof decoding allocates at most 24 bytes per input word (`Budget.owe_le_need`, already proved). `verify_execution`'s rigorous bound is `wB = 973,907,216`, independent of the input size.

**Evidence.**

```
$ measure heap runR0/syn/phases.words      # 16-word bytecode, then 16,777,192 empty phases (16,777,215 words)
proof_decode: bytes=402652608 blocks=1     # = 24 * 16,777,192
$ measure heap runR0/syn/paths.words       # one phase of 5,592,397 empty paths
proof_decode: bytes=313174256 blocks=2
```

`WalkB/Defs.lean:12-16, 78-128` (`k_vals`, constant allowances at checked shapes); `BusBalB/Defs.lean:100-113` (`CtxB`: no input-size term; `evBudget` at a point of 34).

## Decision 3: `HaltsSafely` needs no new proof

**Evidence.** `Proof/MainT/Total.lean:69` (`intro words _`): the bound is never used. `Final/EndT.lean:65-66` `loaded_bounded` needs the bound at most `inputCapacity = 2^25` (`by decide`).

## Decision 4: `SafeVerdict`'s current proof does not extend

**Claim.** `rv64_safeVerdict_image` goes through `MainSpecWR`, which needs `walk`'s combined contract `WalkC.specAlCWB` with `CtxB` (heap holds `wB`). The abort-permitting functional route, `WalkW`, is blocked at `verify_stacked_opening`'s `Fits svBudget`.

**Evidence.** `Final/MainSpecW.lean:8-10`; `Final/MainSpecWRProof.lean:31-59`; `notes/walk-obligations.md:19, 27`; `notes/status.md:125` ("P8's `Proof/WalkW` parts ... superseded").

## Decision 5: options and their numbers

- **Guest allocator with an in-place `realloc`:** not enough.

  ```
  $ heapip heap runR0/syn/keccak-19.words
  total_bump_bytes=1632682768 (1557.0 MiB) of heap 1476395008 (110.586%)
  ```

- **Frugal `block_members`** (one scratch buffer, `sort_unstable`, exact capacities): the same output (`assert!(reference == frugal)`).

  ```
  $ frugal runR0/syn/keccak-19.words
  frugal blocks: bytes=173294592 blocks=4194882 (plus the IV preimage 67108880 if it is still collected)
  $ frugal measure/words/xmss900.words
  frugal blocks: bytes=9677256 blocks=131136 (plus the IV preimage 67108880 if it is still collected)
  ```

  At `2^24`: 240,403,472 + 201,326,448 + 973,907,216 = 1,415,637,136 < `H` (60.8 MB margin).

- **Largest rigorous bound on this image:** `2^22 + 7`, at 1,460,976,312 (15.4 MB margin), which needs an exact slot-aware budget. Cheap bounds: `2^20` (1,428,506,449 with `nbBudget' = 432 L + 25224 K + 65`) and `2^21` (1,453,672,273, with the 24-byte decoder invariant and a shape-aware budget).

## Uses of the bound

```
grep -rn "maxInputWords" --include=*.lean Rv64mc | grep -v Gen/      # 72 lines, 29 files
grep -rn "2 ^ 16\|2\^16\|65536\|0x10000\b\|65535" --include=*.lean Rv64mc | grep -v Gen/   # 24 lines
python3 -I runR0/cone.py . Rv64mc.EndStatement -v    # 2170 of 2528
```

The full table is in the scope's Section 2. `BytecodeOkB.BytecodeOk.of_valid`'s `< 2^16` and `length_le` are used nowhere.

## Not done

- No Lean check of the proposed budgets (`392 b + 17K` for `block_members` is argued by reading, not proved).
- The true adversarial worst case of `verify_execution` is not measured; only `wB` bounds it.
- No dry-run `regen.sh` for option B (forbidden during the campaign; it is batch B1).

## Where to look hardest

- The monotonicity of the per-block cost in `z` and `d`, in particular the claim that the `at` vectors cost at most 8 bytes a position.
- The claim that `Range<u64>`'s `map().collect()` allocates exactly. This is supported by `proof_decode` = 24 x phases exactly.
- Whether the Lean `verify` really accepts the padded program's input: the native verifier did.
