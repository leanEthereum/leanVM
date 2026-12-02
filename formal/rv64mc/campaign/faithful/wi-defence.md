# Defence: batch I, the interface freeze (`waves.md` section 2)

- **Worktree / branch:** `leanVM-t4`, `formal/rv64mc-faithful-wi`.
- **Base:** `51668e0ce` (the wave plan and `WFcommon.md`), on `formal/rv64mc-faithful`.
- **Head:** the commit that adds this file, on top of `7ba00352a`.
- **Brief:** the lead's task text: section 2 of `waves.md` (2.1 tooling, 2.2 shared representations, 2.3 the frozen cross-track contracts, 2.4 the change rule), following `WFcommon.md`; tracks T and F run in parallel and freeze their own 2.3 contracts in their first waves; batch I's part of 2.3 is only what the plan assigns to batch I itself.
- **Commits, oldest first:**
  - `9dc2391d7` the ledger `status.md`, the committed `cg.json`, `sites2.py` over `GenF`, `frontier_now.py` over the faithful ledger.
  - `36be211b6` `type-layouts.sh` for the faithful guest (`layoutsF.txt`, `Rv64mc/GenF/Layouts.lean`).
  - `fa928f9bd` the `CoreH` additions (exact-stop shapes, no-abort forms, moves) and `HoldsTH.call_keep`.
  - `7ba00352a` `capture.py`, its contract modules, the Model route, and its runs' logs; `status.md`'s `Transcript::merkle` row corrected.
  - this file.

The lead wrote the briefs, reviewed and committed every piece and wrote this defence; three sub-agents (layouts, `CoreH`, capture) did the work; none committed. Their notes: `scratchpad/run-wi/{layouts,coreh,capture}/notes.md`.

**Host note.** The user systemd bus is down on this host (`systemd-run --user`: "Failed to connect to bus"), so `lean-slot.sh` fails at once; every Lean command ran with `LEAN_SLOT_NOSCOPE=1` (slot locks and the 60 GB free-memory wait still applied, the per-slot memory cap did not). Other agents on the host need the same variable until `user@1001` is restarted.

## 1. Tooling (2.1)

### 1.1 `type-layouts.sh` on `guest/`

- **What.** `scripts/type-layouts.sh [--legacy] [--check]`: by default the faithful guest (a fresh copy of `guest/` with `crates/verifier` copied, not linked, built as `regen.sh` builds it: no rustflags but the probes, `--locked`), spec `layoutsF.txt`, output the generated (gitignored) `Rv64mc/GenF/Layouts.lean` in namespace `Rv64mc.GenF.Layouts`; `--legacy` is the previous behaviour unchanged. `type-layouts.py gen` takes `--module`, `--ns`. `iterate.sh` passes `--legacy`. `README.md`, `campaign/README.md`, `inventory.md` ("Owed to F1") updated.
- **Why.** `regen.sh`'s convention (faithful by default, `--legacy`), so that the switch commit only deletes the legacy branch. A separate namespace so that both files can be imported together.
- **A fix the faithful image needed.** `-Zprint-type-sizes` prints a crate's own types without the crate: the guest's `Heap` wrapper and `linked_list_allocator`'s `Heap` both print as `Heap` with different layouts. A generated `RUSTC_WRAPPER` prefixes each printed line with `[CRATE] ` for the faithful build only, and `layoutsF.txt` reads `pts NAME [CRATE] TYPE`. The copied crate's `Cargo.toml` takes `version`/`edition` from the root workspace and drops `[lints] workspace = true` (a copy outside the workspace cannot inherit them; lints change no layout).
- **Claims.** (a) `layoutsF.txt` has every type of `layouts.txt` (none dropped; every module and spelling still exists in today's crate) and adds the allocator's static (`Allocator`, `AllocHeap`, `HoleList`, `Hole`, paths `firstSize`, `firstNext`, `bottom`, `top`, `pendingExtend`); it covers every type 2.1 lists (`Vec`, `Form`, `Flushes`, `Table`, `Layout`, `BusBlock`, `ColumnClaim`, `BusLayout`, `Placement`, `StackWeight`, `RingWeight`, `GluedWeight`, `Subspace`, `Transcript`, `Sponge`, `Proof`, `MerklePath`, `KeccakClaim`, `Summary`). (b) The pilot's hand-read offsets match: the allocator static 48 bytes, `used` 0, `first.size` 8, `first.next` 16, `bottom` 24, `top` 32, `pending_extend` 40, `Hole` size 0 next 8 (`AllocEnv.image`); `Bytecode` outer `Vec` cap 0 ptr 8 len 16, `len` 24, IV 32, 64 bytes, blocks 24-byte `Vec`s, members `(u64, Vec<u16>)` 32 bytes at word 0, cap 8, ptr 16, len 24 (`BytecodeAtH`, `MemberAtH`). (c) The 552 constants shared with the legacy `Gen/Layouts.lean` are equal.
- **Evidence.** `timeout 1800 scripts/type-layouts.sh --legacy --check`: rc 0, no output. `scripts/type-layouts.sh`: `wrote .../Rv64mc/GenF/Layouts.lean`, rc 0; `--check` afterwards rc 0. `LEAN_SLOT_NOSCOPE=1 … lean-slot.sh --timeout 1200 lake env lean Rv64mc/GenF/Layouts.lean`: rc 0, no messages. Comparison files: `scratchpad/run-wi/layouts/legacy-vs-faithful.txt`.

### 1.2 `sites2.py`, `cg.json`, `frontier_now.py`

- **What.** `sites2.py NAME [GEN]` (default `Gen`). `campaign/faithful/cg.json` committed (re-included in `campaign/.gitignore` by `!faithful/cg.json`, as 2.1 asks, against the README's default of never committing a script's output: 52 KB, and the lead needs it without regenerating). `frontier_now.py STATUS` detects the faithful ledger by its header and prints "ready to prove" (not yet proved, every callee `frozen` or later or `P1`) and "ready to close" (proved, every callee `closed`); the legacy ledger as before.
- **Evidence.** `python3 -I campaign/scripts/callgraph.py . campaign/faithful/cg.json GenF` -> `reachable 136 of 143 instrs 44997`. `python3 -I campaign/scripts/frontier_now.py campaign/faithful/status.md` -> `ready to prove: 32 functions, 2508 instructions` (corrected in round 1, R1-4) (today every non-leaf is waiting on a frozen contract). `python3 -I campaign/scripts/sites2.py keccakHash GenF`: two sites, `Bytecode::new` (`a0 = sp + 0x60`) and `Transcript::merkle` (`a0 = sp + 0x30`).

### 1.3 `status.md`

- **What.** 137 rows (the 136 templates `main` reaches and `_start`), sorted by track, wave, height; track, wave and heap from `waves.md`'s tables 3.1 to 3.6 and 7.0 (one-off generator: `scratchpad/run-wi/status/gen_status.py`, which fails on an unmapped name); the contract column has the planned names of 2.3, marked planned; the 19 `P1` functions with their image theorems, open hypotheses and commits.
- **Claims.** Every `cg.json` module has exactly one row; `P1`'s theorem names are the declared ones (`Alloc.AllocateFirstFit.total_image`, `Alloc.Deallocate.total_image`, `Alloc.RustAlloc.total_image`, `Alloc.alloc_image_m` for `finish_grow`, `do_reserve` and the eight `grow_one`, `Alloc.HandleError.total_image`, `Alloc.Halt.{halt,panic_fmt,capacity_overflow}_image`, `Drop.VecVecForm.total_image`, `BytecodeNew.newContractT_image`).
- **Changed from the plan by the census:** `Transcript::merkle` is `alloc` (1.4).

### 1.4 `capture.py`

- **What.** `campaign/faithful/contract-fuzz/capture.py [--mode census|contracts] [--contracts …] [--flips N --seed S] [--jobs J] [--mutate NAME] [--model] [--cut NAME] WORDS...`: the whole image from `_start` under `emu_fast.FastEmu` with a shadow `llff` heap cross-checked against the allocator's static; hooks on entry and return; a contract is a Python object in `contracts/<area>.py` (`pre`, `post`, `out`, `P`, `D`, `own`, `bufs`, `shape`, `stops`, optional Python or Model reference); checks `Pre` at every dynamic call, the frame (`HeapW`), the heap post (`PostRel` with the named live set, provenance, drift, peak), the post, the ABI and the stop. Census mode (heap shape per function against `waves.md`, `census_map.py`), a cut-predicate hook (`CUTS[name] = (module, pc, pred)`; example `main-new`: `NewPre`'s register and heap facts at `0x8002b880`), the Model route (`model_route.py`: one `lake env lean --run` per batch of 5000 calls).
- **Inputs.** The 12 fixtures of `runG0/fix` (generated on this tree), each honest, `--flip`, `--truncate`, plus one random stream-word flip of each: 72 runs, 2.2G steps per log (honest runs 113M to 185M steps, `halt 0`; flipped `halt 1`; truncated `halt 2`), about 2M steps/s.
- **Evidence (each log's last line, abridged).**
  - `run_capture_census_701.log`: `72 runs, 2205976067 steps, 5409525 calls observed, 0 failures (shadow heap, ABI, cuts), 1 disagreements with waves.md`.
  - `run_capture_keccak_702.log`: `KeccakH 2544 calls, Pre fails 0, other failures 0`.
  - `run_capture_memcpy_memset_703.log`: `MemcpyGH 443720 calls, Pre fails 0, other failures 0; MemsetGH 1412845 calls, Pre fails 0, other failures 0; MemsetH 1412845 calls, Pre fails 1410877, other failures 0` (`MemcpyGH` counted under both `memcpy` entries: 221,860 calls).
  - `run_capture_emul_model_805.log`: `EMulC 274 calls … Model route 274 checked 0 failures`.
  - Mutations, each caught: `keccak-out-heap` (Pre 261 of 261), `keccak-post-off1` (post 261 of 261), `memcpy-post-off1` (post 35,590 of 36,050; the rest are copies the shift does not change), `memset-out-short` (`MemsetGH` frame 137,318 of 137,318); logs `run_capture_mutation_*_80{1,2,3,4}.log`.
- **Census against `waves.md`'s heap column.** One disagreement: `Transcript::merkle` returns `Result<Vec<&[K]>, VerifierError>` and its `Vec` buffer is live on return at all 37 calls (drift up to 3680 bytes): `alloc`, not `scoped`; `MerkleC` needs `bufs` and provenance. Narrower than declared (allowed): `main`, `verify_stacked_opening` observed scoped; `drop<Enumerate<IntoIter<.., 3>>>` frees nothing on the fixtures. The regrowing rows (`Flushes::{bytecode, counted, memory, memory_cols}`, `Form::add_scaled`) confirmed: they free a block live at entry and return its replacement. Never reached: `drop<RingWeight>`, the 13 panic stubs. Only frame anomaly: `main`'s inlined allocator initialisation writing the first hole's header.

## 2. `CoreH` additions (2.1, last bullet)

- **What.** In `Rv64mc/CoreH/Contract.lean`: `ContractTH.toH`, `ScopedTH.toH`; the exact-stop shapes `ContractXTH`, `ScopedXTH` with `toH`, `toTH`, `ContractTH.toXTH`, `ScopedTH.toXTH`, `ContractXTH.call`, `ScopedXTH.call`; `HeapW.mono_own` moved from `Alloc/Hyps.lean`. In `Rv64mc/CoreH/HoldsT.lean`: `HoldsTH.of_forall` moved from `Alloc/Hyps.lean`, `HoldsTH.mono_pre` (was `BytecodeNew/Cut.lean`'s `HoldsTH.mono_pre'`, deleted, its one use re-pointed). In `Rv64mcFaithful/ProofF/Heap/Calls.lean` (it needs `allocAt_keep'` of `Heap/Step.lean`, which `CoreH` does not import): `HoldsTH.call_keep`, `HoldsTH.call_keep_apart`. `RingSwitch/Defs.lean`'s `Alloc.Hyps.HoldsTH.of_forall` re-pointed.
- **The shapes, exactly.**

  ```lean
  def ContractXTH (env : EnvH) (p : Lprog (Op Reg) Reg) (f need : Nat)
      (Pre : List Hole → List Hole → Nat → (Reg → Word) → MachineState → Prop)
      (Post : List Hole → List Hole → Nat → (Reg → Word) → MachineState → (Reg → Word) → MachineState → List Hole →
        Prop)
      (Out : (Reg → Word) → MachineState → Word → Prop) (P D : (Reg → Word) → MachineState → Nat)
      (Fail : List Hole → List Hole → Nat → (Reg → Word) → MachineState → Prop) : Prop :=
    ∀ live own τ, HoldsTH env p f need
      (fun regs m => Pre live own τ regs m ∧ HeapPre env.alloc live own τ m)
      (fun regs m r' m' => HeapPost env.alloc live own τ (D regs m) (Post live own τ regs m r' m') m')
      (HeapW env live own Out)
      (fun regs m r' _ => r' .x10 = 2 ∧ (¬ Room env.alloc τ (P regs m) ∨ Fail live own τ regs m))

  def ScopedXTH (env : EnvH) (p : Lprog (Op Reg) Reg) (f need : Nat)
      (Pre : List Hole → Nat → (Reg → Word) → MachineState → Prop)
      (Post : List Hole → Nat → (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop)
      (Out : (Reg → Word) → MachineState → Word → Prop) (P : (Reg → Word) → MachineState → Nat)
      (Fail : List Hole → Nat → (Reg → Word) → MachineState → Prop) : Prop :=
    ContractXTH env p f need (fun live own τ regs m => own = [] ∧ Pre live τ regs m)
      (fun live _ τ regs m r' m' live' => live' = live ∧ Post live τ regs m r' m') Out P (fun _ _ => 0)
      fun live _ τ regs m => Fail live τ regs m

  theorem ContractTH.toH (h : ContractTH env p f need Pre Post Out P D) : ContractH env p f need Pre Post Out P D
  theorem ScopedTH.toH (h : ScopedTH env p f need Pre₁ Post₁ Out P) : ScopedH env p f need Pre₁ Post₁ Out P
  theorem ContractXTH.toH (h : ContractXTH env p f need Pre Post Out P D Fail) :
      ContractH env p f need (fun live own τ regs m => Pre live own τ regs m ∧ ¬ Fail live own τ regs m) Post Out P D
  theorem ContractXTH.toTH (h : ContractXTH env p f need Pre Post Out P D Fail)
      (hF : ∀ live own τ regs m, Pre live own τ regs m → HeapPre env.alloc live own τ m → Fail live own τ regs m →
        ¬ Room env.alloc τ (P regs m)) : ContractTH env p f need Pre Post Out P D
  ```

  `ScopedXTH.toH` and `ScopedXTH.toTH` likewise; `ContractTH.toXTH`, `ScopedTH.toXTH` for any `Fail`. `ContractXTH.call` takes `ContractTH.call`'s arguments with `hstop : ∀ fr st r' m', r' .x10 = 2 ∧ (¬ Room env.alloc τ (P (updReg regs .x1 ret) m) ∨ Fail live own τ (updReg regs .x1 ret) m) → accept … → Q …`; `ScopedXTH.call` takes `ScopedTH.call`'s with `hstop` on `r' .x10 = 2 ∧ (¬ Room env.alloc τ₀ P₀ ∨ Fail live τ (updReg regs .x1 ret) m)` (no `regs₀ m₀`). `HoldsTH.call_keep`: a callee `HoldsTH env p f need Pre Post (fun regs m a => StackW env (regs .x2) (Out regs m) a) Stop`, the caller's `AllocAt env.alloc m g live`, and `hout : ∀ a, Out (updReg regs .x1 ret) m a → ¬ (static) ∧ (bottom ≤ a < top → ∃ b ∈ live, b.Mem a.toNat)`; the continuation receives `AllocAt env.alloc m' g live` with `HoldsTH.call`'s usual post. `call_keep_apart`: `Out` misses the static and the whole heap.
- **Why these choices.** The stop is literally WFcommon's `a0 = 2 ∧ (¬ Room ∨ Fail)`. `Fail` reads `live own τ` as `Pre` does, so a failure that depends on the ghost allocator (as `NewContractT`'s does) fits. `ScopedXTH.call` hands the callee's `Fail` to the caller's stop unchanged (only the caller knows how its own failure relates to the callee's); an XTH caller discharges it with `⟨h2, hs.imp_right hFF⟩`, a `ContractTH` caller with `⟨h2, hs.elim id hF⟩`, `hF` from `¬ Fail` in its own `Pre`. `toTH`'s hypothesis ("Fail only without Room") is more general than "`Pre` excludes `Fail`". `call_keep` goes through `allocAt_keep'` (live blocks meet no hole: `hole_free`), so a heap `Out` inside a live block (an `&mut` buffer) keeps the same ghost `g`.
- **Claims.** No existing statement changed (the moved theorems keep their statements; `NewContractT`, `MemcpyGH`, `KeccakH`, `MemsetH` untouched). No `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `implemented_by` in the diff. Every new theorem pinned to `[propext, Classical.choice, Quot.sound]`, `HeapW.mono_own` to no axioms.
- **Evidence.** Per-module builds rc 0 (`Rv64mc.CoreH.HoldsT`, `Rv64mc.CoreH.Contract`, `Rv64mcFaithful.ProofF.Heap.Calls`); the full `lake build Rv64mcFaithful`: rc 0, 246 s wall, 5619 jobs; afterwards `lake build --no-build Rv64mcFaithful`: `All targets up-to-date (5619 jobs)`. `git diff 51668e0ce -- Rv64mc Rv64mcFaithful | grep '^+' | grep -E 'sorry|admit|native_decide|bv_decide|implemented_by|^\+axiom'`: empty.

## 3. The frozen statements (2.3): batch I's part

- **`KeccakH` (2.3: "I checks it at `Transcript::merkle`'s sites and generalizes the output to `DstOk` if a site passes a heap `out`").** Checked: both `keccak_hash` sites pass `out` on the caller's stack (`Bytecode::new` `a0 = sp + 0x60`, return `0x8000ce8c`, 72 calls; `Transcript::merkle` `a0 = sp + 0x30`, return `0x80010ca4`, 2472 calls), `data` in a heap block; `Pre` and the digest held at all 2544 calls. **Decision: `KeccakH` stays as stated in `BytecodeNew/Cut.lean`; no `KeccakGH`.** Frozen statement, unchanged:

  ```lean
  def KeccakH (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
    HoldsTH env p i need
      (fun regs _ => (regs .x10).toNat % 8 = 0 ∧ (regs .x2).toNat ≤ (regs .x10).toNat ∧
        (regs .x10).toNat + 32 ≤ 0xc0000000 ∧ ReadOk env (regs .x2) (regs .x11) (regs .x12).toNat ∧
        ((regs .x10).toNat + 32 ≤ (regs .x11).toNat ∨ (regs .x11).toNat + (regs .x12).toNat ≤ (regs .x10).toNat))
      (fun regs m _ m' => DigestAt m' (regs .x10)
        (keccakHashRust ((List.range (regs .x12).toNat).map fun k => m.getByte (regs .x11 + BitVec.ofNat 64 k))))
      (fun regs _ a => StackW env (regs .x2)
        (fun a => (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + 32) a)
  ```

- **`MemcpyGH`** (unchanged, T1 proves it): held at every one of 221,860 calls.
- **For T1, not changed here:** the existing `MemsetH` (`BytecodeNew/Defs.lean`) is vacuous at the 1,410,877 stack-destination `memset` calls (12 sites, `keccak_f`'s among them) and holds at the 1,968 heap calls (`Bytecode::new`'s among them, so `newContract_image`'s use of it is not vacuous); the planned `MemsetGH` (heap or caller's stack) held at every call. This confirms `waves.md` 4: `keccak_hash` (T2) needs `MemsetGH`'s stack case.
- **Every other 2.3 contract** is its owner's (T, F per the brief; `AddScaledC` L1's). The census result for `MerkleC` (alloc, 1.4) is what its owner T3 needs before freezing it.

## Not done

- **2.2, the shared representations.** Not written. The table gives each module an owner: `Vec.lean` and `Transcript.lean` are T's, `Multilinear.lean` F's, `Whir.lean` T's and W's, `Layout.lean` L's, `Bus.lean` B's, `Keccak.lean` K's, `Walk.lean` E's. T and F are running and the brief forbids editing their modules; every other representation (`FormAtH`, `ColumnClaimAtH`, `KeccakClaimAtH`, `RingWeightAtH`, …) is built over `VecAtH`/`EVecAtH` from T's `Vec.lean`, so writing them here would either preempt T's `Vec.lean` or duplicate it. **Proposal to the lead:** T lands `Shared/Repr/Vec.lean` first (F1 needs it too, for its slice arguments); then a short follow-up of batch I, or each owner's first wave, writes the rest against it, with `GenF/Layouts.lean`'s constants (now available) for every offset.
- **`AddScaledC`** (2.3, owner L1): not frozen; L has not started. Its heap shape (regrows the `Form` it owns) is confirmed by the census.
- **The census does not reach** the `Err` paths, the panic stubs, `drop<RingWeight>` or an abort under no `Room`; random flips reject early. Contracts that need those states need the random-state mode of `fuzz.py` (WFcommon section 5).
- **No contract with an `alloc`, `scoped` or `consume` shape has been run through `capture.py` yet** (its checks exist; every contract written in batch I is shape `none`). The first T3 or F2 contract that allocates will exercise them.
- **Two independent statement reviews** (2's "then two independent reviewers") are the lead's to run on this branch.

## Where to look hardest

- `ScopedXTH.call`'s stop and `ContractXTH.toTH`'s hypothesis: whether every caller shape in the waves can discharge them (section 2's "Why").
- `call_keep`'s `hout`, read at the callee's entry registers, and its frame restated over the caller's `sp`.
- `capture.py`'s frame attribution (one pointer level deep) and the census rule that decides `alloc` versus `scoped` (a block allocated in the call and live on return), since the `Transcript::merkle` correction rests on it.
- The `RUSTC_WRAPPER` prefix in `type-layouts.sh`: only the faithful `-Zprint-type-sizes` build uses it, and `--legacy --check` is unchanged.

## Amendments, round 1 (review B, `scratchpad/review/review-wi-B.md`)

Commits: `cbf497501` (nits R1-5, R1-6, R1-10, R1-11 in the scripts), `a34ce6ebc` (`capture.py`: R1-1, R1-2, R1-3, R1-7, R1-8, R1-5's label, R1-11's part), this amendment. Nothing earlier was rewritten.

- **R1-1 (fixed).** A contract call in flight at a halt or a fault is checked and counted: no stop allowed fails; otherwise the contract's new `stop(c, x, mem)` hook (default `a0 = 2`; helpers `stop_exact` for `a0 = 2 ∧ (¬ Room ∨ Fail)` with `Room` as `Heap/Frame.lean`'s, `τ + P + 16 ≤ top`, and `stop_fail` for `a0 = 2 ∧ Fail`). A return with the wrong `sp` fails the calls in flight. Negative control: `capture.py --contracts probe-main-nostop hint-rate4-trunc.words` (the review's probe) exits 1, `run_capture_neg_stop_911.log`: `1 calls checked, 1 failures`; rerun by the lead: rc 1. Positive control: `MainStopC` (a halting `main` with an `a0 = 2` stop) in `run_capture_contracts_902.log`, checked at the truncated input's halt.
- **R1-2 (fixed).** Shape `none` checks `StackW` only (the callee's stack below the entry `sp`, and `Out`); `HeapW` only for heap shapes. Negative control `frame-inject` (a store into a heap hole during the call): `run_capture_neg_frame_inject_912.log`, rc 1 (`MemcpyGH` frame failures at 3030 calls); rerun by the lead on `hint-rate4-trunc`: rc 1.
- **R1-3 (fixed).** `FastEmu.windows` (on in `capture.py`, off by default so `bytecode_new.py` and `fuzz.py` reproduce: `memcpy_gen 20000 601` gives its committed log byte for byte) faults on an access not wholly inside the statement's windows, loads from code included. Each contract call checks `sp % 16 = 0` and `stackLimit + need ≤ sp` (`need` parsed from `GenF/Needs.lean`). Negative controls: `window-store` (913, rc 1, `fault: store outside the windows 78000000`), `conv-need` (914, rc 1). The window control covers a store; the load path is the same check, untested. Capture still says nothing about states the fixtures do not reach (a buffer at a window edge): `fuzz.py`'s random-state mode is for those (WFcommon section 5).
- **R1-4 (fixed).** The count in 1.2 was taken before `status.md`'s `_start` row stopped counting as ready: `frontier_now.py campaign/faithful/status.md` prints `ready to prove: 32 functions, 2508 instructions` at every commit of the branch and at `cbf497501`.
- **R1-5 (fixed).** `waves.md` 2.3 (`MerkleC`) and 3.1 (`Transcript::merkle`) now say `alloc`; the census labels the returned block `*a0+8` (`run_capture_census_901.log`, 0 disagreements with the amended `waves.md`).
- **R1-6 (fixed).** `type-layouts.py`'s `pts()` keeps the type being read per crate tag. `type-layouts.sh --check` and `--legacy --check`: rc 0.
- **R1-7 (fixed).** `capture.py` exits 1 on any unexpected failure (non-excused `Pre`, post, frame, heap, stop, convention, shadow heap, ABI, fault, cut, Model route); census mode exits 0 with its disagreements as findings. `MemsetH` is marked `expected_vacuous`: its `Pre` failures are reported apart, outside the total. `run_capture_contracts_902.log`: rc 0, 152,792 calls, 0 failures (`MemsetH`'s 65,929 expected `Pre` failures apart); rerun by the lead on `hint-rate4` flip and truncate: rc 0.
- **R1-8 (fixed).** Negative controls, each a logged run exiting 1, on `hint-rate4` unless noted: ABI clobber (915, 3030 failures), shadow-heap skew (916, 19 shadow errors), wrong-sp return (917), `Vec<E>::clone` (new `CloneEC`, `contracts/runtime.py`) as shape `none` (918), with `D` too low (919) and `P` too low (920) on all 12 honest fixtures (on `hint-rate4` both clones reuse a hole below `τ`, so drift and peak are 0 there), the Lean side of the Model route perturbed (921, 68 of 68 differ), the Python reference swapped (922). The Model route sends every call to Lean (no deduplication). Not covered: the cut predicate has no negative control.
- **R1-9 (acknowledged).** `MemsetGH` and `EMulC` exist only in `contracts/mem.py` and `contracts/field.py`; T1 and F1 transcribe them into Lean and rerun `capture.py` on their definitions.
- **R1-10 (fixed).** `callgraph.py` writes its entries sorted by index (two runs with different `PYTHONHASHSEED` compare equal); `cg.json` rewritten in that order, the same 136 entries.
- **R1-11 (fixed).** `capture.py` reads the allocator's, `halt`'s and `_start`'s entries from `index.tsv`, `ALLOCATOR` from the ELF symbols (refusing to run if it differs from `AllocEnv.image`), the code bounds from the ELF; `--model-dir` (default `./capture-lean`, gitignored). `frontier_now.py` reads `_start`'s size and callees from the lift.

The batch I logs 701 to 805 were produced before these fixes and are kept as they were; the 9xx logs are the fixed tool's. Their conclusions (no heap `out` at `keccak_hash`, `MemsetH` vacuous at the stack calls, `merkle` alloc) are reproduced on `hint-rate4` by 901 and 902.
