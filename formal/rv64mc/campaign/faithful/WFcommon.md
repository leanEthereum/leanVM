# Phase P waves: what every worker's brief shares

Every worker of the faithful-image waves (`waves.md`) follows this file; its track brief names the functions, the worktree and the branch. It distils `PROVING.md`, `REVIEW.md`, `briefs/W8common.md` and what pilot P0 and batch P1 learned (`p0-defence.md`, `p1-defence.md`, their reviews, `pilot-costs.md`). Where those files disagree with this one, this one wins for the faithful image.

## 0. Read first

1. `waves.md`: your track's section, sections 1, 2 (the frozen statements) and 6 (the allowance, if your function has a row there).
2. `heap-framework.md` sections 1, 4.3 and 5; `Rv64mc/CoreH/Contract.lean`'s header; `Rv64mc/TacticH/SymTH.lean`'s header.
3. `p1-defence.md` (P1-A for the shared modules, P1-C for how a large function was cut and composed) and `p1-bytecode-map.md` (what a map is).
4. `PROVING.md`, "Mechanics that worked" and the pitfalls after it: they hold on the faithful image.
5. Your function's legacy contract (`Rv64mc/Spec/…`) and Model function, and the legacy proof (`Rv64mc/Proof/…`) for its loop invariants' shape; its row in `status.md`.
6. Two finished faithful proofs close to yours: `ProofF/BytecodeNew/` for an allocating function with loops, `ProofF/Drop/DropGlueVecVecForm/` for a drop, `ProofF/Alloc/` for leaves.

## 1. Environment

- Your worktree and branch are in your brief, branched from `formal/rv64mc-faithful`. Seed its `.lake` from `leanVM-t11/formal/rv64mc/.lake` with `cp -a` before your first build, so that nothing large is rebuilt from scratch; never build the legacy `Rv64mc.Proof`, `Rv64mc.Table` or `Rv64mc.Final` trees.
- Never `lake clean`, never delete `.lake`, `Rv64mc/Gen`, `Rv64mc/GenF` or `out/`, never run `scripts/regen.sh`.
- Never edit `Rv64mc/Core/`, `Rv64mc/Tactic/` (they rebuild everything), `Rv64mc/Model/` (frozen), `Rv64mc/GenF/` (generated), the legacy `Spec/`, `Proof/`, `Table/`, `Final/`, or `EndStatement.lean`. `Rv64mc/CoreH/`, `Rv64mc/TacticH/` and `Rv64mcFaithful/ProofF/Shared/` change only through the lead: propose the change in your defence.
- Never change git config, never push, merge or rebase.

## 2. Contract shapes, and when to use which

All are in `Rv64mc/CoreH/Contract.lean`, over `HoldsTH` with a write set `W`. `Pre` and `Post` take the ghost `live`, `own` and `τ` as their first arguments.

| shape | use it when the function | heap post | stop |
| --- | --- | --- | --- |
| plain `HoldsTH` with `W := StackW env sp Out` (the shape of `MemsetH`, `KeccakH`) | reaches no allocator call | none needed: the caller keeps `AllocAt` by `allocAt_keep` when `Out` misses the allocator's static and the live blocks | `False`, or the exact panic stop below |
| `ScopedTH` | allocates and frees everything it allocates, returns no heap block and frees none it is given | `live' = live`, drift 0 | `HeapStop` at its peak `P` |
| `ContractTH` | returns a block, regrows one it is given (`&mut Vec`), or frees one it is given (`own`) | `HeapPost` at drift `D`, the live set named (section 4) | `HeapStop` at `P` |
| `ScopedH`, `ContractH` (under `Room`) | only where the total form needs a model lemma that does not exist (a sort loop, as in `Bytecode::new`, or a drift that only `Room` bounds, as `newContractTH_image`'s); say why in the defence | as above | none under `Room` |

- **Default to the total form** (`ContractTH`, `ScopedTH`). The no-abort form follows from it: under `Room` at `P`, `HeapStop` cannot fire (`ContractTH.toH`, `ScopedTH.toH`, which batch I adds to `CoreH`).
- **Exact stops.** `HeapStop` says `a0 = 2` only without `Room`. If the Rust can panic on inputs that meet `Pre` (an index out of bounds on announced data), the stop is `a0 = 2 ∧ (¬ Room ∨ <the Model fails>)` exactly, in batch I's exact-stop shape, never a bare `a0 = 2`. Prefer a `Pre` that excludes the panic where the caller can establish it.
- **Calls** go through `ContractTH.call`, `ScopedTH.call` (and `ContractH.call`, `ScopedH.call`) and the allocator site lemmas `alloc_site`, `alloc_site_err`, `dealloc_site` (`ProofF/Heap/Step.lean`), with the sealed posts read by `ProofF/Heap/Sealed.lean`'s `…_some`/`…_none` lemmas. Use `rv_autoTH`, `rv_symTH`, `rv_closeTH` (`TacticH/SymTH.lean`), not `rv_autoT`.
- **`need`** is the generated stack need (`GenF/Needs.lean`); state the image theorem for every `need` at least it.

## 3. Exact Model posts, two-sided

Every post is the Model's value, case by case on the Model, so that `CompleteVerdict` can use it:

- A function returning `Result`: `match <Model.f args>.run t with | some (v, t') => <Ok tag> ∧ <v at the result> ∧ TranscriptAtH … t' | none => <Err tag>`. The tag is pinned in both cases. `Err` exactly when the Model fails.
- A function returning a plain value whose mirror is `Option` (`none` only where the Rust panics): a return implies the Model succeeded with that value, `∃ v, Model = some v ∧ result = v`, with the exact panic stop of section 2 (stop only where the Model is `none`). Never the one-sided `∀ v, Model = some v → result = v`: it lets a return carry anything where the Model fails, so a caller that cannot exclude the failure before the call can prove neither its next access safe nor its own two-sided post (review of batch I, `review-wi-A.md`, R1-1). The same holds of every `ContractXTH`/`ScopedXTH`: its `Post` must imply `¬ Fail`, so that the stop is exact both ways.
- A `collect::<Result<…>>` (`GenericShunt`): its residual exactly, `Err` stored iff the Model's `mapM` fails.
- Never the soundness-only form "binary `Ok` → Model `some`". A post that cannot be two-sided needs the lead's approval and a note under `status.md`'s table.
- Reuse the legacy `Spec/` post where it is Env-free (import it); otherwise restate it over `EnvH` and the `Shared/Repr` predicates, in your area's `Defs.lean`, with a docstring citing the legacy module. On the Model side, a new mirror step gets its `Comp` lemma next to its `SimR` (`Model/Transcript.lean`'s `Comp.bind` composes them), in a faithful module, never in `Model/`.

### Rules from the review of batch I (`review-wi-A.md`)

- **`Fail` is reviewed per contract** (R1-2): `Fail := True` makes the stop a bare `a0 = 2`. Every frozen `Fail` must be the Model's failure on the arguments, stated as such, and is listed in its `status.md` row; a reviewer checks it against the Model.
- **No-heap functions that can panic** (R1-4): plain `HoldsTH` with `W := fun regs m a => StackW env (regs .x2) (Out regs m) a` (exactly this form, R1-7, which `HoldsTH.call_keep`/`call_keep_apart` match) and the stop `fun _ _ r' _ => r' .x10 = 2 ∧ Fail regs m`, with `Fail` the Model's failure; no `Room` term.
- **`ContractXTH.call`'s room arithmetic** (R1-3): until a `τ₀ P₀` lift and a named exact-stop predicate with its `mono` lemma land in `CoreH` (owner: the first track that needs it, in a shared module, announced to the coordinator), do the arithmetic at the call site with `HeapStop.mono`'s pattern; never copy a helper.
- **`capture.py`'s `stop` hook** (review wi-B round 2, R2-4): every contract with `stops = True` overrides `stop` with its exact form (`stop_exact` for `a0 = 2 ∧ (¬ Room ∨ Fail)`, `stop_fail` for `a0 = 2 ∧ Fail`); the default, a bare `a0 = 2`, checks less than the Lean statement. Before a contract is frozen, run `capture.py` on all twelve fixtures (honest, flipped, truncated), not only `hint-rate4` (R2-1).
- **A region the function writes needs `DstOk` or ownership in `Pre`, not `ReadOk`** (wave W1: `SampleQueriesC` was false as frozen because its sponge was only `ReadOk`; a sponge in static data made the code's tag store break `env.Static`). For every pointer argument, check whether the code stores through it, including through a callee, and state `DstOk env sp ptr size` or an owned block accordingly.
- **Never constrain an empty buffer's pointer** (F1's `ESliceH`, F2's `IntoIterEAtH`): `VecAtH` says nothing of the pointer of a capacity-0 `Vec` (Rust's dangling pointer, often `8` or `align`), so every alignment, non-null or window condition on a slice's, iterator's or buffer's pointer sits inside the nonempty case (`xs = [] ∨ …`), and every representation built from a `Vec` ships its bridge lemma from `VecAtH`/`EVecAtH`, empty case included.
- **Typed reads need alignment; written regions of an allocating function must not lie in a free hole** (wave T2: `NextScalarC`, `GrindCheckC` faulted on an unaligned stream buffer; `NextScalarsC` and the concat contracts let `sret`, the transcript or the proof sit in a free heap hole their own allocations overwrite). For every buffer read with a doubleword load, `Pre` gives its alignment (heap blocks: `InHeapB`'s `addr % 8 = 0`). For every region an allocating function writes or keeps reading across its allocations, `Pre` gives `OffFree` (outside the heap, or inside a block in use), not just apartness from the live blocks.
- **`OffFree` excludes the allocator's static** (T2 review, R1-4): "outside the heap" is not safe when it is the allocator's own state `[alloc.heap, alloc.heap + statSize)`, which every allocating callee writes (a kernel-checked counterexample broke `FromElemOptEC`). State it as `NewPre` does.
- **Loops tested at the bottom read before their exit test** (T2 review, R1-3): a do-while over a count runs its body at count 0, so either `Pre` excludes the empty case or it gives what the first iteration reads. Fixtures rarely pass empty inputs; check the disassembly's loop shape.
- **A function that may grow a buffer pins its capacity in the post** (L1: `SpecExtendFormC` F1, `AddScaledC` R2-1): a caller summing the peaks of repeated calls on one `Vec` needs the exact capacity after each (`specExtendCap`, `capTo`), or its budget must charge a regrowth per call.
- **Posts must let the caller chain calls** (T2 review, R1-5): when a callee keeps a structure a caller will pass again (the transcript's proof, a `Vec`'s header), its `some` post states that the structure's addresses and representation are unchanged (`proofAddr m' a = proofAddr m a`, a `keep` lemma), so the caller can re-establish `ReadOk`, `Apart` and `OffFree` for the next call.
- **A Python check must cover every Lean conjunct, and every path needs a state that reaches it** (wave K2: the fuzz passed while both contracts and eight cuts were false, because the Python cuts skipped exactly the false conjuncts and the error and unchecked-transcript paths had no visits). For every contract and cut: the Python predicate checks each conjunct of the Lean one (state which, in the defence); paths the fixtures never reach (error exits, unchecked transcripts, failing callees) get unit-constructed states; and at least one mutation touches a `Pre`, a stop and an error cut. A fuzz run that cannot reach a conjunct says nothing about it.
- **A contract that frees or consumes `own` asks `own.Nodup`** (wave L1: `AddScaledC` was false because `FormAtH` admits two monomials sharing one buffer, so `own` listed a block twice and the post could not hold; the drops already asked it). Callers get it free from a post's `Perm` with a duplicate-free `live'`.
- **`KeptH` is not a window** (wave B2: `TableSumcheckC` and `BusLayoutC` were false because the tables, a slice and stack words were only `KeptH`, which any address at or above `sp` satisfies). Every region the code loads through needs a window fact in `Pre`: `ReadOk`, `ReadAtH`, `inWindow`, or a stack bound such as `sp + k ≤ 0xc0000000` (the transcript-on-stack case of `TranscSlotPre` does not cover a heap transcript).
- **Rust-only panics as `Fail`** (wave B2, B1's `FormFail`): a panic the Rust has where the Model falls back (`getD`) may be stated as `Fail` (exactly the code's panic condition, `Post` carrying `¬ Fail`) only together with a stated Model lemma that it is unreachable on decodable input, listed in `status.md` for track E to prove in `walk` (`BoolVerdict` and `CompleteVerdict` need it). This refines section 3.
- **Every slot the code writes is apart from every region the post restates** (wave F3: `StackOffsetsC` and `MultilinearEvalEC` were false because `SlotH` and `KeptH` admit the same places, so the result slot could sit on the input slice, and the store of the `Result` overwrote what the post restated). For each written slot (`sret`, an out-pointer) and each restated input: `Pre` gives `xs = [] ∨ a + slotSize ≤ b ∨ b + |xs|·sz ≤ a` (`EqKernelPre`'s shape). Captured calls always put the slot on the caller's stack with heap inputs, so only a random-state run with adversarially placed slots finds this: section 5's random-state mode is required for every contract with a written slot, not only for leaves.
- **A cut states every word the next part reads, checked mechanically** (waves B2 and K3: `vbb`'s interior cuts omitted loop counters, cursors, clmul masks and saved constants, and `verify_keccak`'s `Lp`/`Tl` omitted the capacity a constant-size free needs; the fuzz cannot see an omission, because the twin mirrors the Lean). Before a cut's review, run a liveness pass over the listing: at each cut label, every register live there and every frame slot loaded before its next store must appear in the cut (a twin field naming it), or be listed in the map as dead on purpose. Commit its output beside the fuzz logs. A free with a constant size needs the capacity word equal to that constant, not `∃ cap ≥`.
- **A cut's facts must be derivable and keepable, not only true** (wave B2's `vbb` amendments, wave E0). Before a cut's review, sweep it for four classes the fuzz cannot see, since every real run satisfies them: (1) every capacity, bound or length a later access needs, for callee `Pre`s and for inlined loads and stores (free loops, drops, `Err` ladders), stated and derived from a callee post or a check on the path; (2) every content fact (`EsAt`, `EAtH`, `getMem` through a pointer) tied to an owned live block, the frame or static data, so callee frames and own stores provably keep it; (3) every pointer into static data carrying its window and alignment, stated or derived from `env.data` membership and `data_ok`, since `env.Static` facts give contents only; (4) the frame stating the static data and the code as at entry. No part boundary sits between a `set x1` and the indirect call it feeds: the cut says nothing about `x1`, so the call target is arbitrary.
- **Keep work separable by theorem** (user, 2026-12-03: all three theorems stay, but scope may later shrink to SafeVerdict alone or drop CompleteVerdict). Work that only `BoolVerdict` needs goes in named obligations or lemmas: budget sufficiency (`P`/`D` against the heap), the Model's `Fail` being unreachable on decodable input, the room bound at `2^24`. So does work that only `CompleteVerdict` needs: the `Err` side's Model equality, the final composition. None of it is folded into the soundness path: proofs of a function's `Ok` side and of memory safety do not use the `Err` side's Model facts, nor `¬ Fail` or `Room` lemmas. A later cut then deletes modules and leaves the rest standing.
- **`MerkleC` is `alloc`, not scoped** (R1-6): it returns a live `Vec<&[K]>` (`status.md`), so it carries `bufs` and the provenance clause.

## 4. Heap posts, provenance, peaks and drifts

- **Summary, not trace.** The heap post is `HeapPost ae live own τ D (Spec …)`: some ghost allocator in memory with live set `live'` a `PostRel` of `live`. Name `live'` exactly as a list expression, `live' ~ bufs ++ live.diff own` (or `live' = live` when scoped), not as the allocator's trace. An exact trace (`P1`'s `newFullT`) only where summaries compound, and only with the lead's agreement.
- **Provenance clause.** Every block a contract returns or regrows is named in `bufs`, is in `live'`, and is fresh or recycled: `b ∉ live ∨ b ∈ own` (review F1, R2-1). The representation predicate of the result takes those blocks as arguments, so the caller can hand them to a later call (`HeapPost.trans`'s side condition) or free them (`deallocPreC_of_allocAt`). An empty `Vec` owns no block.
- **A consumed block** is in `own`, and the post says it is gone from `live'`; a drop also says no owned block remains (`DropSpecT`'s form).
- **`P` and `D`** are `Nat` functions of the arguments (and of the announced shape), charging `alignSize` for every allocation (`heap-framework.md` 4.3), never raw sizes. `P` is the room the function needs above `τ` (`Room ae τ P`); `D` bounds the ends of the blocks it leaves live. Growth loops are charged geometrically (capacity at most twice the final length), never a full regrowth per push. A function with a row in `waves.md` section 6 also proves `<fn>P_le` at its allowance, in `<Area>/<Fn>Budget.lean`.
- **Satisfiable.** A peak that compounds can exceed `2^64` and make a contract vacuous (`FlushesKeccakB.preB_false` in the old campaign). With each image theorem, show the peak below the heap at the shapes `walk` checks, or below `2^30`.

## 5. Fuzz each contract first

Before proving a contract, refute it if you can, with `campaign/faithful/contract-fuzz/`:

- `capture.py <fn>`: every dynamic call of the function on the fixtures (honest, flipped, truncated, and random stream flips); checks `Pre` at every call (if it fails at one, the contract is vacuous there: fix the contract, not the site), the post (functional value against the reference, frame, heap post against the shadow `llff.py` heap, provenance, drift at most `D`, top at most `τ + P`) and the stop.
- A random-state mode in `fuzz.py` for leaves and for states the fixtures do not reach (empty vectors, extreme lengths, the `Err` paths).
- A contract is fuzzed when every dynamic call on the fixtures passed, a random-state run of at least 2,000 cases passed where the function has a leaf's interface, and one deliberate mutation of the contract or the reference was caught. Commit the mode and its log (`run_<fn>_<seed>.log`); cite the command and its last line in the defence.
- A cut predicate of a map is checked the same way, at its program counter, before a part uses it.

## 6. Cutting, heartbeats, kernel pitfalls

- **Parts of 100 to 150 instructions and at most 8 calls**, cut at loop heads and after calls; each part a theorem from a cut predicate (frame slots, live set, the Model's state so far) to the next. One executor run's cost grows much faster than its length (116 instructions in 4 s, 625 in 535 s). Functions over 500 instructions get a map first (`campaign/faithful/maps/<fn>.md`).
- **Every declaration under 1M heartbeats.** Over it, cut smaller. Measure with `#count_heartbeats in` under `set_option Elab.async false` in a scratch copy (if importing it makes the file run for many minutes, bisect `maxHeartbeats` instead, as P1-B2 did). Raise per declaration only, to about 1.5 times the measured use, with the reason beside it (`set_option maxHeartbeats 360000 in -- one executor run: 130 instructions, 6 calls`) and the measured use in the commit message and the defence (`AGENTS.md`: no measurement in a comment). Never copy a limit.
- **Pitfalls** (`PROVING.md` has the list): no `simp` with `BitVec.toNat_ofNat` on a literal near `2^64` (kernel deep recursion; use `toNat_neg`/`toNat_add_neg'` with `rfl`, P1-B1); closed `Nat` sums of budget constants as functions of their atoms, never unfolded under `omega`; `clear` a branch's bit-vector equation before the next `rv_symTH`; no blanket `simp` over register files after a call; never `try rv_closeT`; large facts hidden as `True → P` during executor runs. Kernel deep recursion also comes from (track T, wave T4, `brief-rs-parts-abc2.md`): defeq through `updReg`/`Tactic.rf` register files (even a `show` or `simp only [Lprog.updReg_apply, Tactic.rf, ↓reduceIte]`; rewrite with `Tactic.rf_set_xN`, `Tactic.rf_get_xM` instead, and after `total_upd` rewrite with `rf_set_xN` so updates do not nest); `exact BitVec.isLt _` against a goal whose `2 ^ 64` is written differently (`(BitVec.isLt _).trans_eq (by norm_num)`); `rw` closing an arithmetic goal by `rfl` (finish with `simp only … <;> omega`); `congr 1` on `getMem` goals (use an address equality and `rw`); raising `maxRecDepth` does not help. Executor speed: build the continuation from the cut's hypotheses, then clear them before `rv_introT` (stretches drop from minutes to seconds). Track W, wave W2 (`PA18.lean`): stash the facts a run does not need in one hypothesis of an irreducible `Stash` and `clear` them before `rv_symTH` (its closers' omega reads the whole context), then `all_goals obtain ⟨...⟩ := stash.out`; anything meeting `x % 18446744073709551616` (`% 2^64` after `Nat.reducePow`) can hang unfolding `Nat.mod`, so `rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64]` with `h64 : _ < 2 ^ 64` unreduced; pass an implicit `Nat` argument explicitly in a `rw` next to a large `BitVec` literal; an rcases `-` on an existential's witness also clears every hypothesis mentioning it. Track W, wave W2 (`PA16d.lean`): in a run through `deallocate`, keep `hae` and the program hypothesis out of the `Stash`, or the `used` store's window goals stay open on a frame-slot `getMem`; rewrite that slot with its return-time equation, then close with `used_win`, `used_al`, `used_code`. After a run, carry the register file to the next invariant through a lemma (`j16_regs`) instead of unifying the register files, which hits maxRecDepth.
- **A heap budget can pass every run and still be too small for the proof** (the budget-sufficiency class): a cut's twin compares the real top with `τ + δ`, and slack in the other terms hides a missing charge. Run the cut twins also in the bound-carrying mode, `contracts/common.py`'s `bound_cut`, which `capture.py`'s `Cap.bound_on()` switches on (W2's `fuzz_vso.py --bound`). It carries the proof's bound from cut to cut: each call is charged its contract's `D`, or for the allocator and `grow_one`, the stand-ins in `common.CHARGES`; only a callee with neither falls back to its observed drift, which the log tallies per callee. Call `bound_cut(cap, tau + delta)` from your `Hp` twin, add a `CHARGES` stand-in for any callee whose Lean contract has no Python twin, and keep a mutation that drops a charged term to show the mode refutes it.
- Split a long proof across modules so that Lake caches the finished parts.
- **Cut-review checklist: no part goal may prove itself.** A part goal whose continuation hypothesis is its own conclusion (a loop goal quantifying the index inside both, `(∀ k .., CLAt X k .. → AtV ..) → ∀ k .., CLAt X k .. → AtV ..`) is closed by `fun .. k _ => k` and leaves its loop unchecked (track W, wave W2: GluedEval's and Closure 1's `B2Goal`, NovelEval's `P7Goal`). State loop goals with the index outside and the continuation at the next index only (`CLAt X (k + 1) ..`), as VSO's `A3Goal` does. Before a cut review, and in the defence's evidence, run `campaign/scripts/goal-taut-probe.sh <Parts.lean>...` from `formal/rv64mc` on the built Parts: it tries every `def <Name>Goal : Prop` with `intros` and one of its own hypotheses (applied, its premises closed by hypotheses) and must report `tautologies: 0`. Parts stated inline as theorems take `THEOREMS=1` (each hit read by hand). `goal-taut-probe.sh --selftest` checks the probe itself on built-in controls (a continuation whose conclusion is a definition over binders, such as `Run`, was once a false negative). The reviewer reruns it.

## 7. Modules, sharing, trust

- **Location:** `Rv64mcFaithful/ProofF/<Area>/`, `<Area>` one of `Mem`, `Hash`, `Transcript`, `Runtime`, `Field`, `Multilinear`, `Whir`, `StackedOpening`, `RingSwitch`, `Bus`, `Bytecode`, `Keccak`, `Layout`, `Drop`, `Walk`, `Main`. Per function: `<Fn>/Defs.lean` (contract, cut predicates), `<Fn>/<Part>.lean`, `<Fn>.lean` (composition, `total`), `<Fn>Image.lean` (`total_image`, axiom pins). Frozen statements and shared representations live in `ProofF/Shared/`.
- **Shared modules, never a copied helper.** Before writing a lemma, search `ProofF/Shared/`, `ProofF/Heap/`, `Rv64mc/CoreH/`, `Rv64mc/Heap/` and the merged tracks' modules. A helper another track could use goes in `ProofF/Shared/Lemmas/<topic>.lean` in its own commit, named in your defence; the lead deduplicates at merge. Import a legacy `Spec/` or `Proof/` lemma rather than copy it, and say so in the defence.
- **Frozen statements** (`waves.md` section 2): prove them exactly as stated. A contract you find false or unusable: stop, show it (a `capture.py` run, or a concrete run checked by the kernel as `DeallocateCex` is), propose the corrected statement in your defence and tell the lead (`waves.md` 2.4). Never weaken your own statement to dodge a callee's.
- **Trust:** no `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `implemented_by`. Every image theorem and every theorem of a frozen contract's type carries `/-- info: '…' depends on axioms: [propext, Classical.choice, Quot.sound] -/ #guard_msgs in #print axioms …`. An image theorem's hypotheses are only environment facts and callees' frozen contracts; list them in `status.md`.

## 8. Builds and the host

- From `formal/rv64mc` of your worktree, every Lean command through the slot script, with a timeout:

  ```bash
  export LEAN_SLOT_DIR=/tmp/rv64mc-lean-slots LEAN_SLOT_MIN_FREE=60 LEAN_SLOTS=6
  campaign/scripts/lean-slot.sh --timeout 1800 lake build Rv64mcFaithful.ProofF.<Area>.<Mod>; echo rc=$?
  ```

  Build the changed modules only, never the whole tree (the lead runs one full build at each merge). Check the exit status before anything that depends on it; never chain a commit after a piped build.
- Before a heavy build (a module importing a large function's parts, or over 4 GB), check `free -g`; while `available` is under 60 GB, wait (`lean-slot.sh` does with `LEAN_SLOT_MIN_FREE=60`). At most two heavy builds per agent at once.
- Background work: start it with `&`, keep its PID, `wait $pid`. Never `until ! pgrep -f …` (it matches itself and hangs). Leave nothing running when you finish: no Lean process, no build, no fuzzer.
- If a build runs much longer than its module should, inspect it (`ps -o pid,etime,args`, the log, a lock it waits on, a library rebuilt that should have come from the cache), kill it and fix the cause.

## 9. Commits

- One commit per finished function (contract, parts, composition, image theorem, its `status.md` row), or one per small batch of small functions; never one per part or helper. Amend or squash your own fix-ups into the commit they fix, before review.
- Conventional title (`feat(formal): rv64mc faithful <fn> at the image (wave <track><n>)`), body with the measurements (heartbeats, check times, lines), ending with `Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>`. If git has no identity, use `git -c user.name=scaraven -c user.email=sc4raven@gmail.com commit …`; never change config. Never push.
- Before each commit: the new modules build (rc 0) with no warning from them, the axiom pins pass, `git status` shows nothing unintended.

## 10. The ledger: `campaign/faithful/status.md`

One contiguous table, one row per template `main` reaches (and `_start`), pre-filled by batch I and sorted by track, wave, height. Edit only your rows; add or remove rows never (the lead does); notes go after the table, never between rows. Columns:

| column | content |
| --- | --- |
| `function` | the `GenF.Idx.` suffix, in backticks |
| `track` | `T`, `F`, `W`, `B`, `K`, `L`, `E`, or `P1` for proved before phase P |
| `wave` | the track's wave number |
| `instr` | instructions (`inventory.md`) |
| `be` | back-edges |
| `heap` | `none`, `scoped`, `alloc` or `consume` |
| `contract` | the `def` (`ClmulC`, …) and its module |
| `state` | `todo`, `frozen`, `fuzzed`, `parts i/n`, `proved` (over the template, callee contracts as hypotheses), `image` (at the image, only frozen callee contracts and environment facts open), `closed` (only environment facts open) |
| `theorem` | the image theorem's full name |
| `open` | the hypotheses the image theorem still takes, comma-separated, or `env` |
| `commit` | the short hash of the function's commit |

Example row: `` | `Verifier.Field.Clmul` | F | 1 | 273 | 0 | none | `ClmulC` (`Shared/Contracts/Field`) | image | `Field.Clmul.total_image` | env | `<hash>` | ``

## 11. The defence

Write `campaign/faithful/w<track><wave>-defence.md` (for example `wT1-defence.md`), in `REVIEW.md`'s form, and copy it to your run directory:

- header: worktree, branch, base, head, the commits in between, the brief;
- per decision: **What**, **Why** (and the alternative rejected), **Claims** (refutable), **Evidence** (the exact command and its output: builds with rc, axiom pins, fuzz runs, heartbeat measurements);
- for each new contract: which call-site fact discharges each `Pre` conjunct (from `capture.py` and `sites2.py <name>` over `GenF`), and which caller uses each `Post` conjunct, inside its loops too;
- every heartbeat raise with its measurement; every one-directional post (needs approval); every helper put in `Shared/`;
- **Not done**, per function, with the obstacle; **Where to look hardest**.

Stalled past about 45 minutes on one item: record it as not done with its obstacle, and go on to the next.

## 12. Style

- No em or en dashes anywhere. Lean, Python and shell lines at most 120 characters; Markdown prose one line a paragraph, never hard-wrapped (`AGENTS.md`).
- Module docstrings (what it proves, main definitions, main results); comments only where necessary, never a measurement in a comment or docstring (it goes in the commit message).
- Final message to the lead: head commit, what is done (theorems at the image), what is not (with obstacles), the defence's path.

## 13. Speed-up (user's decision, 2026-12-02: the 2x path, all three theorems kept)

- **Parallelism (user's cap: 8 agents doing proof or fuzz work at once, host-wide).** Budget: T 1, F 1, K 1, B 1, W 1, L 3 (A0's slot moved to L when A0 finished). A lead that proves itself uses its track's budget; a lead that only delegates and waits does not. Reviews run between waves and are short. A function over about 600 instructions is split along its map's cut points: the lead freezes the cut predicates first (fuzzed with `capture.py --cut`), then separate sub-agents prove the parts, then the lead composes them. Host-wide build settings: `LEAN_SLOTS=12 LEAN_SLOT_MIN_FREE=40 LEAN_SLOT_NOSCOPE=1`, the default `LEAN_SLOT_DIR`.
- **Reviews.** Frozen statements (contracts, representations, cut predicates, anything another track or the end theorems consume) keep full adversarial review, with a second round when a statement changes. Proofs get one review round: fix its findings and merge without a second round, unless a fix changes a frozen statement. The kernel checks the proofs; every real defect so far was in a statement.
- **Sub-agents get fresh briefs, never forks** (wave L1: forks inherit the lead's large context and ran out on loop functions; `add_scaled` needed six successive forks). Brief each sub-agent from the defence and the part's map, one function or part each.
- **Automation (batch A0, measured).** Allocator-site contracts (`Auto/Site.lean`: `.site` forms of `RustAllocSpecT`, `AffSpecT`, `DeallocSpecTC`, `GrowSpecT`, with `AllocAtS` and `AllocNew`) cut real sites by about 43% in lines and 64% in heartbeats: use them at every allocator call (`a0-defence.md` says how). At a grow, prefer `GrowSpecT.siteHdr` (`Auto/SiteGrow.lean`: the caller's header numbers, stop `HeapStop`; `a0-defence.md`, "A grow site"). `GrowSpecT.site`, first measured on `add_scaled`'s `grow_one` (wave L1b): give the live set explicitly, `GrowSpecT.site (lv := lv) hG hae hτ` (it is not inferred); close its `AllocAtS` precondition with one `exact AllocAtS.intro hA`, never component by component; and in the bridge from its `GrowNew` post pass the register-file equation as `(hR2 := by rfl)`, since a bare `rfl` unifies the wrong register file. The loop combinators (`Auto/Loop.lean`, `loopUpF`) save little, since a loop's cost is its functional invariant; they are optional. A0 saves about 10% overall, so the speed-up rests mainly on parallelism and the single proof-review round.
