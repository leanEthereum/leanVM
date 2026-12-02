# Wave F2 defence: `K::inv`, `E::sum<Chain>`, `multilinear_eval<K>`, `Scaled::mul`, `Scaler::new`

Worktree `leanVM-t9`, branch `formal/rv64mc-faithful-wf2`, from `0234db543` (wave F1's head), with `formal/rv64mc-faithful-wf1` merged after the F1 review (`b114ffb6a`). Brief: wave F2 of `waves.md` 3.2; freeze F's shared contracts of the wave (`KInvC`, `ESumChainC`) before the proofs.

## 1. Frozen contracts (`Rv64mcFaithful/ProofF/Shared/Contracts/Field.lean`, commit `0402fd1e6`)

- **`KInvC`**: `HoldsTH env p i need (fun _ _ => True) Spec.Field.KInv.Post (fun regs _ a => StackW env (regs .x2) (fun _ => False) a)`, `KInv.Post` reused: `r' .x10 = Model.kInv (regs .x10)` (zero to zero; `Model.kInv_eq` makes it the inverse in `K`). No pointer argument.
- **`ESumChainC`**: `∀ xs ys ba bb live own τ, HoldsTH env p i need (ESumChainPre … ∧ HeapPre env.alloc live own τ m) (a0, a1 = Model.eSum (xs.getD [] ++ ys.getD []) ∧ HeapPost env.alloc live own τ 0 (live' = live.diff (ba ++ bb) ∧ ∀ b ∈ ba ++ bb, b ∉ live')) (HeapW env live own fun _ _ _ => False)`: `DropSpecT`'s shape, no stop (every block freed is owned and in use, so `deallocate` cannot fail). `ESumChainPre`: the `Chain` at `a0` (`ChainHdr`: 8-aligned, on the caller's stack or inside a block in use it does not own), half `a` at `a0`, half `b` at `a0 + 32` (`OptIntoIterEAtH`: `None` the buffer word `0`, owning nothing; `Some` an `IntoIterEAtH`: `buf ≠ 0`, `ptr`, `cap`, `end = ptr + 16 |es|`, the buffer's block by T's `BufH`, the elements left inside it by T's `EAtH`), the two halves' blocks distinct and owned.
- **The `DstOk` rule** (`WFcommon.md`, after W1): `KInvC` takes no pointer. `ESumChainC`'s code stores through no argument pointer: it only loads the `Chain`; its stores are its stack, `deallocate`'s writes into the freed buffers (owned: `ba ++ bb ⊆ own`) and `ALLOCATOR.used` (the allocator's static, in `HeapW`). F1's seven kernels only read their slices. No contract changed.

## 2. Fuzzing (`contract-fuzz`)

- `field.py kinv` (seed 9302): 2,000 cases ok; the reference is also checked to invert (`base_mul a (kinv a) = 1` for `a ≠ 0`, `kinv 0 = 0`).
- Capture (`capture_f1.py`, which now also loads `contracts/field_f2.py`), seed 9303, 72 fixture runs: `KInvC` 537 calls, `ESumChainC` 69 calls (consume shape: frees exactly `own`, both buffers), 0 failures; mutations caught: `f2-kinv` 68 of 78 calls (seed 9304), `f2-esum-own` 16 failures on 12 calls (seed 9305).

## 3. Proofs (each by a worker sub-agent, checked here by `lake build` rc 0, the axiom pins and the commits)

| function | commit | theorem at the image | open | heartbeats (measured) |
| --- | --- | --- | --- | --- |
| `K::inv` | `dab9922a5` | `Field.KInv.total_image env hd (hn : 240 ≤ need) : KInvC …` | `env.data` (clmul's mask) | `part1` 14,215, `part2` 10,262, `part3` 13,765, `loop1` 11,698, `loop2` 10,175, `loop3` 13,054, `tail` 61,575, `total` 65,811 |
| `E::sum<Chain>` | `74b752d07` | `Field.ESumChain.total_image env (hae : env.alloc = AllocEnv.image) (hn : 144 ≤ need) : ESumChainC …` | env | `entry` 124,754, `epi` 33,011, loops about 14,000, rest under 9,000 |
| `Scaled::mul` | `41e3b5c64` | `Field.ScaledMul.total_image env (hn : 112 ≤ need) : ScaledMulC …` | none | `total` 213,014 (raised to 320,000) |
| `multilinear_eval<K>` | `41e3b5c64` | `Multilinear.MultilinearEvalK.total_image env hd (hn : 240 ≤ need) : MultilinearEvalKC …` | `env.data` | `total` 338,621 (raised to 500,000) |
| `Scaler::new` | `cd7778cee` | `Multilinear.ScalerNew.total_image env hae (hn : 208 ≤ need) hM hH : ScalerNewC …` | env, T's `MemsetH`, `HaltH` | `entryT` 327,919 (raised to 500,000), `unrolled` 911,191 (raised to 1,400,000), rest at most 153,665 |

**Local contracts (not shared, in each function's `Defs.lean`).**
- `ScaledMulC`: `∀ tabs, HoldsTH (ESliceH env sp a0 a1 tabs m ∧ 1408 ≤ tabs.length) (Spec.Field.Scaled.MulPost (tabs.map limbs)) (StackW … False)`. The `1408 ≤ len` precondition excludes all 22 bounds-check panics (the largest index formed is 1407); `Scaled::new` builds exactly 1408 entries, and capture saw it held at all 29,184 calls (`eq_kernel`, site `80013bd0`). A `Pre` that excludes the panic, as `WFcommon` section 2 prefers where the caller can establish it.
- `MultilinearEvalKC`: the image specializes `multilinear_eval::<K>` to `walk`'s one call: `a0` the 24-byte `sret` slot (`SlotOk`: 8-aligned, `DstOk`, in a window), `a1`, `a2` the two `K`s, `a3`, `a4` the point's limbs; no slice, no length check, no call, no panic. Post: `ResultEAtH m' a0 (Model.multilinearEvalRust [eNew a1, eNew a2] [ofLimbsW (a3, a4)])`, two-sided over `Result<E>` (`GenF.Layouts.ResultE`); write set `StackW env sp (the slot)`. `ResultEAtH` is a new representation: flagged for the lead.
- `ScalerNewC`: `∀ r, ContractTH env p i need (ScalerNewPre r) (ScalerNewPost r) ScalerNewOut scalerP scalerP`: the `sret` slot 8-aligned on the caller's stack (`DstOk`'s stack case), the result `ScalerAtH m' a0 (Model.Scaler.new r a3) bufs` (`Plain r` below 256 uses, owning nothing; `Table (scaledNew r)`, a `Vec<E>` of 1408 owning one fresh block of `alignSize (16 * 1408)` bytes), `live' = bufs ++ live` with provenance, `P = D = scalerP`, stop `HeapStop` at `P`.

**Fuzz of the local contracts.** `Scaled::mul`, `multilinear_eval<K>`: unit `field_f2.py` (seed 9501) 2,000 each, all in-contract cases ok (and outside the contract, short tables stop with `a0 = 2` exactly where an index misses); mutations 170 and 195 of 200 (seed 9502); capture `capture_f2b.py` (seed 9503, 72 runs) 29,226 calls, 0 failures; mutations caught (seed 9504). `Scaler::new`: capture `capture_f2c.py` (seed 9603) 4,256 calls (50 on the table path), 0 failures; mutations `f2c-table` 28 of 28, `f2c-P` 56 failures (seeds 9604, 9605). No fixture runs out of heap: the `halt` stop is covered by the proof only.

## 4. Helpers

- New in `Shared/`: `Shared/Lemmas/Free.lean` (`free_site`: a free of a block in use for any caller, generalising the drop's `site_step`).
- Proposed for `Shared/`, left local: `KInvBlocks.baseMul_code`, `kSq_succ'`, `dec_eq`/`dec_zero` (counted loops with `addiw`); `ESumChainParts.It.read`, `dec`, `step_exit`, `start_exit`, `ESumChainHalfA.bufH_cases` (any `IntoIter<E>` consumer); `ScaledMul/Blocks` `sext_small`, `shr_mask`; `MultilinearEvalK/Blocks` `clmulLow_comm`, `shr64`, `limbs_eNew`; `ScalerNew/Table.lean`'s `scaledNew_eq` (the table's closed form, for `Scaled::mul`'s callers), `ScalerNew/Cut.lean`'s `gsn`, `TabAt`.

## 5. Not done, and where to look hardest

- Nothing of F2 is open: all five functions at the image, four `closed`, `Scaler::new` at `image` (T's `MemsetH`, `HaltH`).
- `ScalerNew.unrolled` (911,191 heartbeats) is near the 1M ceiling: split it at an executor stop at golf.
- `MemsetH`'s `InHeap` precondition is what `Scaler::new` uses; re-check if T freezes `MemsetGH` differently.
- Look hardest at: `ScaledMulC`'s `1408 ≤ len` (a precondition, not an exact stop); `MultilinearEvalKC`'s specialization (the faithful function is not the legacy slice interface); `ScalerNewC`'s `scalerP` and the table's closed form `scaledNew_eq`; `ESumChainC`'s `ChainHdr` (the `Chain` read after the first free: it must not lie in a freed buffer).
- Pitfalls the workers met (for `PROVING.md`): `exact`/`apply` in `first` against `HeapW … (top + c)` goals reaches the maximum recursion depth; the executor reads heap-store chains only with explicit `toNat` bounds on the base and `top` in context; long store chains peel fast by a same-base `decide` lemma (`gsn`) rather than `omega`.
