# Review of batch P1, track C (`Bytecode::new` end to end), round 1

Reviewed: `git diff 8fcba8f75..34be6473d` restricted to `Rv64mcFaithful/ProofF/BytecodeNew`, `Rv64mc/Heap/BlockMembers`, `campaign/faithful/contract-fuzz`, track C's commits 3be2c5ed5, 2de4b02b9, 410a823ca, a0e6bdf19, af56db7b3, 01b92355d, 34be6473d (the other files the path filter shows, `Heap.lean`, `Used.lean`, `Collect.lean`, `Defs.lean`, `Head.lean`, `Radix.lean`, ..., were changed by tracks A and B: `git log` on them lists only a5d62d426 and e692b0c9d). Defence: `DEFENCE-draft-A.md` sections P1-C0, P1-C1, P1-C2; map `C-map.md`. Source of truth: `crates/verifier/src/bytecode.rs`, `Rv64mc/Model/Bytecode.lean`, `new.ann`, `out/genF.elf`.

## Verdict

**Not clean: one important finding (R1-1, drift: the final theorem is not defended), eight nits.** I found no defect in the statements themselves. `NewPost` is exact and two-sided. `NewPre` holds at `main`'s call site. `newP` is sound. The four callee hypotheses match the code and the fuzzer. The TAG words match the ELF. No contract was refuted.

## Claims checked

| Claim (defence or docstring) | Result |
| --- | --- |
| `NewPost` names `newRust` on both sides; `none`: Err words, `live' = live`, heap unchanged | holds (`Cut.lean` `NewPost`). The code stores `-1` at `res`, `0x1e` at `res + 8` (labels 236 to 239); `main` tests `ld a0, 0xe8(sp); beq a0, -1` (`0x8002b884`), so the Err tag is the one the caller reads |
| `some bc`: `BytecodeAtH`, `live' ~ bufs ++ live`, exact heap `newFullT` from the entry ghost | holds. `BytecodeAtH` pins `len`, the IV, the outer `(cap, ptr, len) = (nb, o, nb)` with `o.size = alignSize (24 nb)`, each block's `(d, q, d)` with `r.size = alignSize (32 d)` or the dangling `8` with nothing owned, each member's word, `(c, ptr, len)` with `b.size = alignSize (2c)`, the positions as halfwords, `bufs = o :: bbs.flatten`, `Nodup`. Every capacity a later `drop` passes to `deallocate` is pinned, and every value a reader needs. A wrong layout cannot satisfy it, since each field is a fixed offset read from memory, and the machine proof fixes them. They agree with `bytecode_new.py`'s `read_result` and with `main`'s copy of `res + 0 .. + 0x40` (`0x8002b894` to `0x8002b8d4`) |
| `newContract_of_exact`: the Room contract from the exact-stop one | holds. `ContractH` is `HoldsTH` with the default `Stop := False` (`CoreH/HoldsT.lean:142`), so it forbids abort under `Room`. The derivation uses `newFullT_some` (from `newFullT_spec`) |
| `newP = max (outerBound + newBound + 16 blockLen + 2144) (preimage k)`, the first term for `k < 20` | holds. `Budget.preimage_le : ∀ k < 20, preimage k ≤ outerBound k + newBound k`. The `max` only strengthens `Room`, so it is sound. `MAX_LOG_BYTECODE = 30` (`layout.rs:95`), so valid `k ≥ 20` exist, but for them `Room` cannot hold in a heap of `0x58000000` bytes anyway |
| Room surplus `16 blockLen k + 2144` needed by the proof route, budgeted by `room_le_heap` | holds: `Budget.roomBound k = totalBound k + 16 blockLen k + 2144 + 16` already carries it, so `main`'s budget composes. It is a deviation from the brief, and the defence discloses it. See R1-3 for the one claim about it I could not check |
| `NewPre` satisfiable at `main` | holds. At `0x8002b870` to `0x8002b880`: `a0 = sp + 0xe8` (8-aligned, at least `sp`, on the stack), `a1 = 0x10000008` (the input region), `a2 = mem[0x10000000]`, checked `≤ a0_main - 1`; `live = []` (`main` has just initialised the allocator, `0x8002b824` to `0x8002b854`). The words lie in `inWindow`'s first window and below the heap for inputs under about `2^25` words, which covers the `2^24` input bound |
| `htag0`, `htag1` | hold. `out/genF.elf`'s segment at `0xa0000000` holds `6c65616e766d2d76 31 00000000000000` at `0xa0000fc0`, i.e. the words `0x762d6d766e61656c` and `0x31` (`TAG = b"leanvm-v1"`, `layout.rs:72`). `htagR` and `hD` are discharged in `newContract_image` |
| `MemcpyGH` faithful | holds. `memcpy` is `compiler_builtins::mem::memcpy` (`0x8002c790` jumps there). Its misaligned path loads aligned source words, and `ReadOk` rounds the source to doublewords. Byte stores at the edges change whole doublewords, and the frame is the doublewords from `dst` rounded down. Sites 267 (TAG, `n = 9`, block from `__rust_alloc(9 + 8n, 1)`, 8-aligned by the allocator), 273 (`dst = s4 + 9`, the rounded end inside the `alignSize (9 + 8n)` block), 810 (`res + 32`). The post (bytes copied, every other byte outside the callee's stack kept) is what `t_memcpy_gen` checks |
| `KeccakH` faithful | holds. `keccak_hash` calls only `memset`, `keccak_f` and `memcpy` (no allocation), so "not the allocator" is right. `out = sp + 0x60`, 8-aligned. The data is the live preimage block. `t_keccak` checks the digest, the write set and the holes |
| Fuzz: 18,241 `new` cases, 0 failures; `keccak`, `memcpy_gen`, `aborts` clean | the logs bear out the total and the zero failures. I reproduced it from a scratch copy: `new 150 9101 6` (110 room, 5 tight, 10 exact aborts, 25 Err), `memcpy_gen 3000 9102`, `keccak 300 9103`, all with no failure. The breakdown is drift, see R1-4 |
| Build, axioms | `lake build Rv64mcFaithful.ProofF.BytecodeNew.Total --no-build`: `All targets up-to-date (5530 jobs)`, rc 0, at worktree HEAD 3da1926e9 (no change to these paths since 34be6473d). The four `Total.lean` pins are within `propext`, `Classical.choice`, `Quot.sound` (`#guard_msgs` in the built module) |
| Trust, hygiene | no `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `implemented_by` in the added lines, no em or en dash. Eleven `maxHeartbeats` raises (360k to 4.2M), each with a `measured ... (#count_heartbeats, Elab.async false)` comment and the reason, at about 1.5x the measurement. No Lean line is over 120 characters (R1-7 is about the Python) |
| R1-1 of P0 (collect exports cap and trace, exact stop) | met: `collectX_ok`'s stop is `run (opsC m) h₀.list _ = none`, and the exit `HdC` carries `memCap`. R1-9 of P0 is met by `newFullT_spec` and `NewPost`'s exact heap |

## Findings

### R1-1 (important). The defence does not cover the final commit: `newContract_total`, `newContract_image`, `needNew`, `envT`

- **Location:** commit 34be6473d (`BytecodeNew/Block.lean`, `BytecodeNew/Total.lean`); `DEFENCE-draft-A.md` P1-C2.
- **Issue:** P1-C2's "What" stops at P-A, P-B, P-C and `newContract_of_block`. Nothing in the defence states or defends the deliverable theorem `newContract_image`: its remaining hypotheses (`MemcpyH`, `MemcpyGH`, `MemsetH`, `KeccakH`, `htag0`, `htag1`), the stack `needNew`, how the allocator contracts are discharged (`Alloc.alloc_image_m`, `Alloc.Halt.halt_image`), or `envT`. It also gives no build or axioms evidence for `Block.lean` and `Total.lean`, and does not say which fuzz run checks each callee hypothesis. Brief C-Z item 3 asked for exactly that list. The defence also has no header with base, head and commits, which `REVIEW.md` section 1 asks for.
- **Evidence:** `grep -n 'blockStmt\|Block.lean\|34be6473d\|needNew\|alloc_image_m\|newContract_image\|envT' DEFENCE-draft-A.md` finds nothing.
- **Fix:** add a P1-C3 section with:
  - the exact statement of `newContract_image` and its hypotheses, each with the fuzz log that checks it: `MemcpyH` by `run_memcpy_8801`, `MemcpyGH` by `run_memcpy_gen_601`/`611`, `MemsetH` by `run_memset_8801`, `KeccakH` by `run_keccak_501`/`511`;
  - `needNew`;
  - `envT` and what it witnesses (see R1-2);
  - the build and axioms evidence;
  - the header.

### R1-2 (nit). `envT` does not witness `newContract_image` as a whole: `KeccakH` cannot hold in it

- **Location:** `Total.lean`, `envT`, `envT_ok`, module docstring.
- **Issue:** `envT.Static` and `envT.data` hold only TAG's two words. `keccak_f` copies its `0xc0`-byte round-constant table from `0xa00013d8` (`auipc a1, 0x1ffe4; addi a1, a1, -0x130; addi a2, zero, 0xc0; jalr memcpy` at `0x8001d508`), and it reads further tables (`0x8001d598`). In `envT` those words are unconstrained, so `KeccakH env ...` is false, and `newContract_image` is vacuously true at `envT`. The docstring's claim is literally right ("the hypotheses ... that are not callee contracts hold of it"). Still, brief C-Z item 4 suggested "an `EnvH` whose `data` contains the image's static words", which would make the witness meaningful for the callee contracts too.
- **Fix:** define the witness environment from the image's whole data segment (`0xa0000000` to `0xa0002008`, minus the allocator's static), or say in the docstring that `envT` is not an environment in which the callee contracts hold.

### R1-3 (nit). One claim about the Room surplus is not supported by the fuzzer

- **Location:** `Cut.lean` module docstring ("The fuzzer never saw an allocation fail without it, so it is the proof's"); defence P1-C0.
- **Issue:** `t_new` classifies Room with `P = D + room_extra(k)` (`room = tau + P + 16 <= TOP`). No bucket records a run where `τ + D` fits and `τ + P` does not, so the logs cannot show the surplus is unneeded by the code. The weaker statement the logs do support: no abort where the model succeeds.
- **Fix:** add a bucket `abort with τ + D room` (or `ok, D-room only`) and quote its count, or reword the sentence.

### R1-4 (nit). The fuzz breakdown in P1-C0 counts only the six `small` runs

- **Location:** `DEFENCE-draft-A.md` P1-C0, Evidence.
- **Issue:** "18,241 ... (12,448 returned under Room, 928 without, 976 exact aborts, 3,648 Err)". The four buckets sum to 18,000. Over all 22 `run_bytecode_new_*.log` the counts are 12,624, 930, 997 and 3,690, which sum to 18,241. 12,448 is the sum of seeds 101 to 106 alone. "Six deliberate model mutations were all caught" has no committed log (`runP1/mut.py` is in the scratchpad only).
- **Fix:** correct the numbers, and commit or quote the mutation runs' output.

### R1-5 (nit). `MemcpyH` and `MemcpyGH` are two trusted contracts for one function

- **Location:** `newContract_image`'s hypotheses `hcpy`, `hcpyG`.
- **Issue:** for 8-aligned in-heap ranges, `MemcpyGH`'s precondition follows from `MemcpyH`'s, and its post and frame imply `MemcpyH`'s, given the heap lies in a window and below the stack. `MemcpyH` is derivable, but it is kept as a separate assumption.
- **Fix (optional):** derive `MemcpyH` from `MemcpyGH`, leaving one `memcpy` contract to trust and later prove.

### R1-6 (nit). `needM` means two different things

- **Location:** `Total.lean`.
- **Issue:** in `newContract_total`, `needM` is `grow_one (8, 32)`'s need and `needC` is `memcpy`'s. In `needNew` and `newContract_image`, `needM` is `memcpy`'s need in the heap.
- **Fix:** rename it in `needNew`/`newContract_image` (e.g. `needC`).

### R1-7 (nit). Python lines over 120 characters

- **Location:** `contract-fuzz/bytecode_new.py` (121), `emu_fast.py` (123, 126, 127, 129), `bcmodel.py` (121).
- **Issue:** the brief's rule is "lines at most 120 characters". The logs exceed it too, but they are generated.
- **Fix:** wrap these lines.

### R1-8 (nit). `ContractTH`/`HeapStop` is still not exercised, though one lemma gives it

- **Location:** `Cut.lean`; defence P1-C2 "Not exercised".
- **Issue:** P0's R1-2 asked for a machine proof under the 5.4 total shape. The exact-stop `NewContractT` implies the `HeapStop` form directly: its stop `newFullT ws h.list = none` gives `¬ Room τ (newP ws)` by `newFullT_some`. The `ContractTH` statement is not derived. The defence discloses this.
- **Fix:** a short `newContractTH_of_exact`, so the waves have one `ContractTH` instance proved from a machine proof.

### R1-9 (nit). Brief C.3 (measurement) is not in the reviewed diff

- **Location:** `campaign/faithful/pilot-costs.md`.
- **Issue:** the measurement is an uncommitted modification in the worktree (61 lines). No commit in the range adds track C's measurement or the re-projection.
- **Fix:** commit it with the defence's P1-C3. It needs its own review.
