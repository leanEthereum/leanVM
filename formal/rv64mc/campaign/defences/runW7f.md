# Defence: wave 7, track T6, session 1 (run W7f): `walk` (42), contract, cuts, first parts

Base: `dc84ab02b` (223 of 229 total). Branch `formal/rv64mc-total-t6-1`, worktree `/home/devops/leanEthereum/leanVM-t3`. Head: `cac1e7073`.

## Commits

- `9538368e9` feat(formal): walk's total contract and its cut states (WalkT.Base, WalkT.Cuts)
- `d01c06f4d` feat(formal): walk's epilogue, the Layout's keep lemma, total from its parts (WalkT.Exit, Keep, Total)
- `b3cacbbe1` feat(formal): walk's Layout drop exit (WalkT.Drops: dropPre, e236)
- `797b14c98` feat(formal): walk's bus forms and stack claims drop exits (WalkT.Drops: e192, e712)
- `cac1e7073` docs(formal): walk's contract and parts in the README and the ledger (row 42 still no)

## Status

42 is **not total**: its contract, its cut states and every part's statement are fixed and build; `WalkT.total` proves `specT` from the parts as hypotheses (it type-checks the chaining of the cuts end to end, with the real prologue); the epilogue and the three drop exits are proved. The parts `S0` to `S10` and the pieces `P45`, `P48`, `P66` are not proved. No `Table` theorem (it goes with the parts). Row 42 stays `no`, its module column names the modules. No `sorry` under `Rv64mc/` (probes were run from the scratch directory).

## D1. The contract (`Proof/WalkT/Base.lean`)

Exact statements:

```lean
def Out (regs : Reg → Word) (_m : MachineState) (b : Word) : Prop :=
  InRange (regs .x10) Layouts.ResultSummary.byteSize b                  -- 80 bytes

def BcT (env : Env) (m : MachineState) (top a : Word) : Prop :=
  InWin env a Layouts.Bytecode.byteSize ∧ a.toNat % 8 = 0 ∧ env.Owned m top a Layouts.Bytecode.byteSize ∧
    VecT env m a 24 ∧ BlocksT env m (vecPtr m a) (vecLen m a).toNat     -- 64 bytes

structure Ctx (env : Env) (top : Word) (regs : Reg → Word) (m : MachineState) : Prop where
  wS : InWin env (regs .x10) Layouts.ResultSummary.byteSize
  aS : (regs .x10).toNat % 8 = 0
  hS : top.toNat ≤ (regs .x10).toNat
  bc : BcT env m top (regs .x11)
  wI : inWindow (regs .x12) Layouts.Digest.byteSize = true
  oI : OffStack env top (regs .x12) Layouts.Digest.byteSize
  pT : ProofT env m (regs .x13)
  pO : env.Owned m top (regs .x13) Layouts.Proof.byteSize
  pM : OpeningsT env m (regs .x13)

def PreT (env : Env) (regs : Reg → Word) (m : MachineState) : Prop := Ctx env (regs .x2) regs m
def PostT (_env : Env) (_regs : Reg → Word) (_m : MachineState) (_r' : Reg → Word) (_m' : MachineState) : Prop := True
def specT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreT env) (PostT env) Out (Stop := AbortStop)

def BaseM (env : Env) (ret top : Word) (regs : Reg → Word) (m M : MachineState) : Prop :=
  Mem env ret top regs m M ∧ TranscriptAtT env M (tr top) ∧ OwnedT env M (sp top) (tr top) ∧
    M.getMem (tr top + 328#64) = regs .x13
-- sp top = top - 1264 (frame 0x4f0), tr top = sp + 0x98, Mem = SavedT.MemOk with the 13 saved slots, writing Out
```

- **Why `PostT` is `True`**: the only caller chain is `main` (7) step 250 -> `verify_execution` (214, a tail call, `Ltail [walk]`: `sites2.py verifyExecution`). After the return `main` (template steps 251 to 267) loads the result's first word `[sp + 0xe8]`, computes `x10 = (tag + 1) <u 1` (so `0` or `1`, `MainPostT`), reloads its saved slots from `sp + 0x138..0x198` and returns. So it needs only `HoldsT`'s calling convention and the frame: the result `[0xe8, 0x138)` is `Out` (80 bytes, exactly up to main's saved slots), everything else of main's frame is kept by `env.Frame`. `MainSpecT` asks safety and termination only. 214's total contract is `specT` itself (as `Proof/Walk/VerifyExecution.lean` does for the partial one by `tail_ok`).
- **Why this `PreT`** (each conjunct, who needs it):
  - result (`wS`, `aS`, `hS`): walk's stores into the result, all at terminal points (steps 42 to 44, 189 to 191, 197 to 200, 216 to 218, 222/223, 225/226, 228 to 230, 232 to 235, 408 to 414, 489 to 492, 614 to 617, 624 to 630, 699 to 711, 721 to 732); after each, only drops (heap) and the epilogue run, so no apartness from the bytecode or proof is needed (rejected: `Apart` conjuncts, a burden on `main` with no use).
  - bytecode (`bc : BcT`): `Transcript::new` reads the IV at `+ 32` (32 bytes: `InWin 64` gives it, `OffStack` from `Owned` at `top`); `build_layout` (45)'s `PreT` asks `InWin 32`, aligned; `verify_bus_balance` (48)'s `LayoutT` asks of the `Layout`'s bytecode pointer `InWin 32`, aligned, `Owned` at its top, `VecT 24` of the blocks and `BlocksT` (t3b-3's `Base.lean`), and `specTB`'s `BcApart` (apart from its result and the transcript, both in walk's frame: `Owned` at walk's `top` gives it).
  - public input (`wI`, `oI`): exactly `TranscriptNewT.PreT`'s digest conjuncts (at a lower stack pointer by monotonicity of `OffStack`); also `halves` at step 392 reads it.
  - proof (`pT`, `pO`, `pM`): `TranscriptNewT.PreT` asks `ProofT`, `Owned` and apart from the transcript slot (walk's frame; `Owned` at `top` gives it); `OpeningsT` is what `verify_whir`'s closure (74) asks through `verify_stacked_opening` (66) (ledger, 66's obligation), carried in every cut until `P66` (`K`).
- **Sites**: one (`sites2.py walk` prints only `verify_execution`'s tail call; `sites2.py verifyExecution`: `main` step 250 with `x10 = sp + 0xe8`, `x11 = sp + 0x58`, `x12 = sp + 0x98`, `x13 = sp + 0xb8` set at step 248). Recorded as an obligation on 7 in `notes/total-status.md`.

## D2. The cuts and the parts (`Proof/WalkT/Cuts.lean`)

- **What**: `Goes env p i Q ret top rest regs m pc I` (total from every state of `I` at `pc`) and `Part env p i need pc I outs` (from `I` at `pc`, given `hstop`, the stack bound, alignment, `Windows env top m`, `regs .x2 = top`, `Ctx env top regs m`, and `Goes` of each end cut in `outs`). Every part of `walk` is a `Part` between fixed invariants; `Total.lean` chains them, so a part proved later plugs in without touching any other.
- The cut invariants, exactly (`top + c` literals are `sp + o` with `c = 2^64 - 1264 + o`):
  - `K` (every state after `Transcript::new` through 66): `R .x2 = sp top ∧ R .x8 = regs .x10 ∧ BaseM ∧ OpeningsT env M (regs .x13)`.
  - `LayS`: `(∃ lm, LayW env M (sp+0x200) (regs .x11) lm 6) ∧ 16 ≤ [sp+0x2a8] ≤ 30` (`stack_log`, checked at step 96).
  - `W3`: `1 ≤ [sp+0x68] ≤ 4` (`log_inv_rate`), `VecOk` of the OOD point `([0x50], [0x58], [0x60])`, `BusFormsT` of the forms `([0x78], [0x80])` and their drop's `BufT ([0x80]) ([0x78]) 24`.
  - `I14` (pc 28): `R .x2 = sp top`, `R .x10..x13 = regs .x10..x13`, `Mem`.
  - `I23` (pc 46): `K ∧ R .x19 = regs .x11 ∧ R .x22 = regs .x12 ∧ BcT env M top (regs .x11)`.
  - `I73` (pc 146, before 45): `I23`'s, `InWin env (R .x9) 48 ∧ (R .x9) % 8 = 0` (the rows, `build_layout`'s `a3`, `a4 = 6`), `1 ≤ R .x18 ≤ 4`.
  - `I85` (pc 170, after 45 `Ok`): `K`, `R .x22 = regs .x12`, `BcT`, `1 ≤ R .x18 ≤ 4`, `R .x21/x20/x19 = [sp+0x2c0/0x2c8/0x2d0]`, `[sp+0x2c0] ≠ -1`, `∃ lm, LayW env M (sp+0x2c0) (regs .x11) lm 6`.
  - `I129` (pc 258, before 48): `K`, `R .x22`, `R .x18` bound, `LayS`, `BcT`, `VecOk env M (R .x24) (R .x21) (R .x20)` (OOD point).
  - `I138` (pc 276, after 48 `Ok`): `I129`'s but `BcT`, `R .x23/x12/x11 = [sp+0x2c0/0x2c8/0x2d0]`, tag `≠ -1`, `BusResW env M (sp+0x2c0)`.
  - `I252` (pc 504, after `powers`): `K`, `R .x22`, `R .x21 = tr top`, `LayS`, `W3`, `ClaimsV (R .x23) [0x90] [0x70]`, bus point `∃ c, VecOk c (R .x18) [0x88]`, totals `∃ c, VecOk c (R .x25) (R .x26)`, `VecT (sp+0x3b0) 16` (powers).
  - `I285` (pc 570, after 54): `K`, `R .x22`, `LayS`, `W3`, `ClaimsV` as above, and unless `[sp+0x2c0] = -1`: `∃ M0, BufT env M0 (R .x23) [0x90] 48 ∧ RowsT env M0 M (sp+0x2c0)` (rows fresh after the claims' buffer).
  - `I524` (pc 1048, before 60): `K`, `LayS`, `W3`, `ClaimsV [0x3c8] [0x3d0] [0x3d8]`, `R .x22 = [0x3d8]`, `RowsV [0x30] [0x28]`.
  - `I541` (pc 1082, after 60): as `I524` but the rows, and `VerifyKeccakT.ResOk env M (sp+0x2c0)`.
  - `I661` (pc 1322, before 64): `K`, `LayS`, `W3`, the stack claims' vector at `sp+0x458` (`VecT 80`, cap = len = 1, `WeightT` of its claim at `sp top`), `∃ c q n, ClaimsV c q n ∧ [0x2c0] = q ∧ [0x2c8] = q + 48 n ∧ [0x2d0] = sp+0x200 ∧ ExtendDesugaredT.Away M (sp+0x458) q (48 n)`.
  - `I665` (pc 1330, after 64): `K`, `LayS`, `W3`, `VecT (sp+0x458) 80`, `Scl (sp top) cap ptr len` (each claim `WeightT`).
  - `I691` (pc 1382, before 66, after the OOD push and `x22 += 1`): `K`, `LayS`, `W3`, `Scl env M (sp top) [0x458] (R .x21) (R .x22)`, `R .x23 = -1`.
  - `I702` (pc 1404, after 66 `Ok`): `R .x2`, `R .x8`, `BaseM`, `LayS`, `W3`, `R .x23 = -1`.
  - exits: `X201` (pc 402) `R .x2 = sp top ∧ Mem`; `X236` (pc 472) `X201 ∧ ∃ lm, LayW (sp+0x200) (regs .x11) lm 6`; `X192` (pc 384) `X236 ∧ BufT ([0x80]) ([0x78]) 24`; `X712` (pc 1424) `= X192`.
- Parts: `S0` 28 `I14` -> 46 `I23`; `S1` 46 -> 146 `I73`, 402 `X201`; `P45` 146 -> 170 `I85`, 402; `S2` 170 -> 258 `I129`, 472 `X236`; `P48` 258 -> 276 `I138`, 472; `S3` 276 -> 504 `I252`, 384 `X192`; `S4` 504 -> 570 `I285`, 384; `S5` 570 -> 1048 `I524`, 384; `S6` 1048 -> 1082 `I541`, 384; `S7` 1082 -> 1322 `I661`, 384; `S8` 1322 -> 1330 `I665`, 384; `S9` 1330 -> 1382 `I691`, 384; `P66` 1382 -> 1404 `I702`, 1424 `X712`; `S10` 1404 -> 1424; `E712` 1424 -> 384; `E192` 384 -> 472; `E236` 472 -> 402.
- **Why these end cuts**: read from the template (dump in the run directory, `walk.txt`): every error path before `build_layout` stores into the result and jumps to the epilogue 201; between 45 and 48 they go through the `Layout`'s drop at 236; after 48 through the bus forms' drop at 192 (then 236); after 66 through the stack claims' drop at 712 (then 192). The 16 back edges `cg.json` counts include the gotos into these shared exits (192 from 411, 415, 493, 618, 627, 631, 716; 201 from 219, 239; 712 from 733); the real loops are 35..39 (high limbs), 170..175 (`n_constraints`), 321..381 with 347..369 and the reserve 372..381 (column claims), all inside `S1`, `S3`, `S5`.
- **Why copies of other tracks' predicates**: `build_layout`'s `LayT`/`BlkV` and `verify_bus_balance`'s `ClaimsT`/`ResOk` are on unmerged branches, so `LayW`, `BlkW`, `ClaimsW`, `BusResW` repeat their bodies. Claim: `LayW` is `LayT` word for word (checked: `git show formal/rv64mc-total-t1-7:.../BuildLayoutT/Base.lean | sed -n '/^def LayT/,/^$/p'` with the two names substituted, `diff` against `Cuts.lean` -> identical). `BusResW` is t3b-3's `ResOk` without its `≠ -1 →`, with `TableSumcheckT.BusFormsT` where `BusBalT` has its own `BusFormsT` of the same body (its docstring says "word for word"): equal by unfolding, not by name.
- **Interfaces with the in-progress callees** (what each piece's proof must show, given its callee's contract):
  - `P45` from `BuildLayoutT.SpecT` (t1-7): at step 79 `PreT` (`StackObj` of `sp+0x2c0`, 192 bytes; bytecode `InWin 32`, aligned from `BcT`; rows from `I73`); `PostT` gives `LayT ... (min 6 6)` = `LayW ... 6` at the slot; `BcT`, `BaseM`, `OpeningsT` kept since 45's `OutT` is its 192-byte result (keep below `NEXT`, frame above its stack pointer). Err path 216 to 219 -> `X201`.
  - `P48` from `BusBalT.specTB` (t3b-3): at step 133 `Ctx` (result `sp+0x2c0`, `Layout` `sp+0x200`, transcript `sp+0x98`, all apart by offsets, the proof owned at `top`) and `LayoutT` from `LayS` and `BcT` (`BlocksF` is `BlkW`'s `VecFormT` unfolded; tables' padding `VecT 16` from `TabT`'s first conjunct), `BcApart` from `BcT.Owned` at `top`; `PostT`'s `ResOk` -> `BusResW`. Err 232 to 235 -> `X236` (`LayW` kept: `LayW.keep`).
  - `P66`: 66's contract is not fixed. `I691` carries what the ledger says 66/74 will ask of walk: the transcript (`BaseM`), `OpeningsT` of its proof, the root's 32 bytes at `sp+0x380` (frame), `stack_log` (`LayS`) and `log_inv_rate` (`W3`) bounds, and the claims' slice with each weight `WeightT` at `sp top`, in a buffer below `NEXT` (`Scl`'s `BufT`, so apart from walk's frame: 66's `CapAway`). If 66's contract asks more, `I691` gains a conjunct and `S9` must give it.

## D3. `ret_ok`, `LayW.keep`, `dropPre`, the drop exits

- `ret_ok` (`Exit.lean`): `X201` -> return with `HoldsT.post env (PostT env) Out`; the executor closes everything from `Mem`'s pieces (`obtain` before `rv_introT`).
- `LayW.keep` (`Keep.lean`): `LayW env M a bc lm nh` kept by `X` agreeing below `NEXT M` and on `[a, a + 192)`, `NEXT` no lower, `a + 192 < 2^64`. Tables and bus blocks lie in buffers below `NEXT` (`elem_lt`), so `FlushesFormT.keep` (StateDerivedT), `VecFormT.keep_below`, `vecT_keep` apply. Every part will carry the `Layout` across calls with it.
- `dropPre` (`Drops.lean`): `DropLayoutT.PreT`'s conjuncts for the `Layout` at `a` from `LayW` (the table buffers' `TablesT` from `TabT`'s `FlushesFormT`).
- `e236`, `e192`, `e712`: each a `Part`; the drop's contract (`DropLayoutT.SpecT`, `DropSliceSpecT env 24`, `DropSpecT`), `Mem` across it by `MemOk.call_below`, `LayW` by `LayW.keep` (`Frame.getMem_below_next`, `keep1_1`), the forms' `BufT` by its frame words kept and `BufT.mono`.
- Evidence: `campaign/scripts/lean-slot.sh --timeout 1800 lake build Rv64mc.Proof.WalkT.Base Rv64mc.Proof.WalkT.Cuts Rv64mc.Proof.WalkT.Keep Rv64mc.Proof.WalkT.Exit Rv64mc.Proof.WalkT.Drops Rv64mc.Proof.WalkT.Total` -> `Build completed successfully (5129 jobs).`, no warning from these modules. `grep -rn "sorry\|admit\|native_decide\|bv_decide\|maxHeartbeats" Rv64mc/Proof/WalkT/` -> none. `WalkT.total`'s axioms pinned by `#guard_msgs`: `[propext, Classical.choice, Quot.sound]`. Lines at most 120 characters (counted by characters), no em-dashes or en-dashes.

## Hypotheses still open (each a `Part` statement in `Cuts.lean`)

`S0`, `S1`, `P45`, `S2`, `P48`, `S3`, `S4`, `S5`, `S6`, `S7`, `S8`, `S9`, `P66`, `S10`. Proved: `E712` (`e712`), `E192` (`e192`), `E236` (`e236`), the epilogue (`ret_ok`), the prologue (inside `total`).

## Not done, and what each needs

- **Keep lemmas for the entry's objects** (needed by `S0` first): `BcT`, `ProofT` (`NextT.StreamWin`) and `OpeningsT` (`PathsT`) kept by a memory agreeing below `NEXT` and at or above `top`, `NEXT` no lower (`BlocksReprT.BlocksT.keep` exists; `StreamWin`'s and `PathsT`'s keep lemmas to find or write). Then `S0`: `Transcript::new` at step 22 (`TranscriptNewT.specT`: its `PreT` from `Ctx` at the callee's stack pointer; its post gives `TranscriptAtT`, `OwnedT` at the callee's `sp`, to be raised to walk's `sp` with the proof `Owned` at `top`; `Out` the 360-byte slot in walk's frame, below the saved slots).
- `S1`: `next_scalars(8)` into `sp+0x2c0` (`NextScalarsT`), the high-limb loop 35..39 (`Total.loop`, measure the remaining bytes), the length checks (panics `Aborts`), `alloc(48)` (rows, `AllocT`), six copies, `log_inv_rate`'s check (to 197, `X201`).
- `S2`: `memcpy` of the `Layout` from `sp+0x2c0` to `sp+0x200` (168 bytes plus three stores: `LayW` moved; a lemma `LayW` at a copied header with the same heap), `stack_log`'s check, `next_scalars(2)`, `from_halves`, `read_ood` (`ReadOodT`).
- `S3` to `S10` as listed in `Cuts.lean`'s docstring. Known extra needs: `S5` needs `table_sumcheck`'s rows read with `RowsT`, `clone`/`reserve`/`grow_one` contracts, `from_elem` (58) and `clone` (55) at 419/429/477 (the ledger's struck obligation's `BufT.of_le`), `multilinear_eval::<K>` (59) at 436/484; `S7` needs `ring_switch` (61)'s `OkW` and `committed` to build the placed ring claim's `WeightT`; **`S8` needs a second contract of `extend_desugared` (64) giving each pushed element's `WeightT`** (ledger "Owed": `ExtendDesugaredT.specT`'s post gives only `VecT`), else `I665`'s `Scl` cannot be established; `S9` needs `grow_one` (65) keeping the earlier elements' `WeightT` (`Grown` bytes).
- `Table` theorem, row 42 `yes`: after all parts.
- 214 (`verify_execution`): a tail call; its total contract is `WalkT.specT` (a `tail_ok`-style proof as the partial `Proof/Walk/VerifyExecution.lean`), not written yet.

## Where to look hardest

- `PostT = True`: confirm nothing in `main` after step 250 needs more (I read steps 251 to 267: one load of the result's first word, `ult`, the saved slots, the return). If `MainSpecT`'s proof wants the verdict tied to the result, that is the partial `MainSpec`'s business, not this contract's.
- `PreT`'s result conjuncts: the claim that every store into the result is terminal (list in D1) so no apartness from the bytecode, the public input or the proof is needed.
- `I85`/`I129`/`I138` against 45's and 48's posts and pres (D2, interfaces); `I691` against 66's eventual `PreT`.
- `I285`'s freshness formulation (`∃ M0, BufT M0 ... ∧ RowsT M0 M ...`): it must be what `S5`'s stores into the claims' buffer need (rows apart from the claims' buffer, which `table_sumcheck` did not allocate).
- `X236` carries `LayW`, not `DropLayoutT.PreT`: every producer of `X236` keeps `LayW` (it does from 45 on), and `e236` converts it by `dropPre`.

## Session 2a (base `cac1e7073`)

Worktree `/home/devops/leanEthereum/leanVM-t3`, branch `formal/rv64mc-total-t6-1`. Probes in `scratchpad/runW7f2a/`.

### Commits

- `d3ca13630` feat(formal): walk's keep lemmas and part S0 (WalkT.KeepPre, WalkT.S0: s0 from I14a, totalA)
- `3996aab3b` feat(formal): walk cuts: I252's powers length, I524's a3, I524 and I541's claims length (the coordinator's request for the S4..S7 worker; Cuts.lean only, Total/Drops/S0 build unchanged)
- `e0d37a4de` feat(formal): walk's part S1 (WalkT.S1: s1), BaseM across calls and stores (WalkT.KeepPre)

### Keep lemmas (`Proof/WalkT/KeepPre.lean`)

- `Agree env top M X` (structure): `NEXT` no lower, every word below `NEXT M` and every word at or above `top` kept. `Agree.trans`, `Agree.of_frame` (a callee from `sp ≤ top` whose `out` lies in `[NEXT M, top)`), `Agree.setMem` (a store in `[NEXT M, top)`, not `NEXT`), `Agree.owned`, `Agree.word`, `Agree.owned_keep`, `Agree.owned_mono`.
- `BcT.keep (h : BcT env M top a) (hA : Agree env top M X) : BcT env X top a`: the header is owned at `top`; the blocks' headers and their members' buffers are below `NEXT` (`elem_lt`, `vecT_buf`), `BlocksT.keep`.
- `ProofT.keep (h : ProofT env M q) (ho : env.Owned M top q 48) (hA) : ProofT env X q` (only the stream words `q + 8`, `q + 16`, owned; the stream's buffer is only asked `InWin`, memory-independent).
- `OpeningsT.keep (h : OpeningsT env M q) (ho : env.Owned M top q 48) (hA) : OpeningsT env X q` (the openings' buffer, each `PathsT`'s buffer and each path's words lie below `NEXT`; `MerkleT.PathT.keep`).
- For the parts: `mem_out` (a store into the result keeps `Mem`), `mem_call` (a callee from `sp top` writing frame words below the slots: `Mem` and `Agree`), `BaseM.keep`, `BaseM.call` (a callee writing the transcript, with its post), `BaseM.callKeep` (a callee not writing the transcript).

### Finding: `I14` is too weak; `S0` is proved from `I14a`

`I14` gives the memory only as `Mem`, a `SavedT.MemOk` whose frame lets the memory differ from the entry's on `Out` (the result, at or above `top`). `Ctx` does not set the result apart from the bytecode or the proof (by design, D1), so from `I14` the proof's stream words (`ProofT`), the openings and the bytecode's header may have changed: `S0` as stated is not provable (a state of `I14` whose result overlaps the proof's stream words with garbage satisfies `I14`, and `next_scalars` would then read out of window). The fix, without editing `Cuts.lean`: `I14a := I14 ∧ ∀ b, top ≤ b → M b = m b` and `S0a := Part env p i need 28 I14a [(46, I23)]` (in `S0.lean`), and `totalA` (in `S0.lean`) is `Total.total` with `h0 : S0a` for `S0`: the prologue's state (thirteen stores below `top`) gives the extra conjunct (`getMem_setMem_top`). So the final `Table` proof should use `WalkT.totalA`, not `WalkT.total`. Alternatively the coordinator may replace `I14` by `I14a` in `Cuts.lean` and `S0` by `S0a`.

### Parts proved

- `S0`: `WalkT.s0 (p i L hp hL) {need needN} (hnN : 1264 + needN ≤ need) (hnew : Transcript.TranscriptNewT.specT env p L.new.idx needN) : Part env p i need 28 I14a [(46, I23)]` (= `S0a env p i need`). `Transcript::new` through `newSealed` (its `PreT` from `BcT`, `ProofT`, `Owned` at `top`, `wI`, `oI`, at the callee's `sp`).
- `totalA env p i L hp {need} (hn : 1264 ≤ need) (h0 : S0a env p i need) (h1 : S1 ...) ... (e236 : E236 ...) : specT env p i need`; axioms pinned `[propext, Classical.choice, Quot.sound]`.
- `S1`: `WalkT.s1 (p i L hp hL) {need needN needA needP needH needS} (hnN : 1264 + needN ≤ need) (hnA : 1264 + needA ≤ need) (hnP : 1264 + needP ≤ need) (hnH : 1264 + needH ≤ need) (hnS : 1264 + needS ≤ need) (hns : Transcript.NextScalarsT.specT env p L.nextScalars.idx needN) (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA) (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx needP) (hhe : Runtime.Aborts env p L.handleError.idx needH) (hsf : Runtime.Aborts env p L.sliceIndexFail.idx needS) : S1 env p i need`. Three runs: `s1a` (next_scalars, tag), `s1loop` (labels 35 to 39, `Total.loop` on the scalars left, `LoopI`), `s1c` (length checks to panics, `alloc(48)` with `AllocStop` weakened to `AbortStop`, six stores into the fresh block `fresh6`, `log_inv_rate` `rate_of` by `bv_omega`). `nsSealed` (sealed `next_scalars` at slot `sp + 0x2c0`) is ready for `S2`'s call at step 101.
- Evidence: `campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.WalkT.S1 Rv64mc.Proof.WalkT.S0` -> `Build completed successfully (5145 jobs).` (S1 17 s, S0 3.4 s), no warnings; no `sorry`, `native_decide`, `bv_decide`, `maxHeartbeats` in these modules; lines at most 120 characters.

### Lessons (executor)

- Disjunctive facts in the context (the result's `InWin`, a `SclV` disjunction) made one `rv_symT` run over a loop body exceed 2M heartbeats; case-splitting them before the run (and stating the result's window as its stack disjunct) brought it to seconds.
- A register equation `R .x10 = BitVec.ofNat 64 (16 * (k + 1))` absorbed into the register file blew up the executor; keep such values as `toNat` facts, not register equations.
- With fresh stores, reads past them need `set_option rv_sym.heap true` (else nested `setMem` reads).
- `Agree` cannot go from a memory to its own fresh stores (the block is below the new `NEXT`): keep the agreement from the memory before `alloc` (`fresh_step`'s `M0`).

### Not done

- `S2` (I85 to I129, X236): the `Layout` moved by `memcpy` (168 bytes plus three stores; needs a lemma `LayW` at a copied header), `stack_log`'s check, `next_scalars(2)` (`nsSealed`), `from_halves`, `read_ood`.
- `S3` (I138 to I252, X192): now also must give `I252`'s new conjunct `[sp + 0x3c0] = x24 + 3` (from step 176 `x27 = x24 + 3`, `powers`' `a3`, `PowersT.PostT`'s `vecLen = a3`).

## Session 3a (base `e0d37a4de`)

Worktree `/home/devops/leanEthereum/leanVM-t3`, branch `formal/rv64mc-total-t6-1`. Probes in `scratchpad/runW7f3a/` (`P2a`..`P3c.lean`, run with `campaign/scripts/lean-check.sh`). Only new modules: `WalkT/S2Lay`, `S2Call`, `S2`, `S3Keep`, `S3`; no existing module edited.

### Commits

- `9869fcdc9` feat(formal): walk's part S2 (WalkT.S2: s2), the Layout moved (WalkT.S2Lay: LayW.move), S2's sealed calls (WalkT.S2Call)
- `9f98b55f9` feat(formal): walk's part S3 (WalkT.S3: s3), M3 and S3's sealed calls (WalkT.S3Keep)

### Parts proved (exactly the `Cuts.lean` statements)

- `WalkT.s2 (p i L hp hL) {need needM needN needF needP needR} (hnM : 1264 + needM ≤ need) (hnN : 1264 + needN ≤ need) (hnF : 1264 + needF ≤ need) (hnP : 1264 + needP ≤ need) (hnR : 1264 + needR ≤ need) (hcp : Runtime.MemcpyT.MemcpySpecT env p L.memcpy.idx needM) (hns : Transcript.NextScalarsT.specT env p L.nextScalars.idx needN) (hfh : Hash.DigestFromHalvesT.specT env p L.fromHalves.idx needF) (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx needP) (hro : Whir.ReadOodT.specT env p L.readOod.idx needR) : S2 env p i need`.
- `WalkT.s3 (p i L hp hL) {need needK needG needC needS needW} (hnK hnG hnC hnS hnW : 1264 + need_ ≤ need) (hnc : Layout.TableT.nConstraintsSpecT env p L.nConstraints.idx needK) (hgb : Transcript.GrindingBitsT.specT env p L.grindingBits.idx needG) (hgc : Transcript.GrindCheckT.specT env p L.grindCheck.idx needC) (hsa : Transcript.SampleT.specT env p L.sample.idx needS) (hpw : Field.PowersT.SpecT env p L.powers.idx needW) : S3 env p i need`.
- Both pinned `[propext, Classical.choice, Quot.sound]` by `#guard_msgs`. The callee hypotheses are the callees' own total contracts, as `s1` takes them, so `totalA`'s `h2`, `h3` are `s2 ...`, `s3 ...` with the callees' `Table` theorems.

### D-S2. `S2` (labels 85 to 128)

- **Runs**: `s2a` (pc 170 `I85` to pc 194 `J` or 472 `X236`: `memcpy`, the three stores, `stack_log`'s check), `s2b` (194 `J` to 234 `J` or 472: `next_scalars(2)` through `nsSealed` (S1's), its tag (`Err` stores three words, 225..227, 235, into the result, `X236`), the length checks (`len = 1` -> 752, `len = 0` -> 756, panics through `hpb`), the four loads (`ld_goals`), `from_halves` through `fhSealed`), `s2c` (234 `J` to 258 `I129` or 472: `read_ood` through `roSealed`, its tag (228..231)). `J` (new, `S2.lean`): `K ∧ R .x22 = regs .x12 ∧ BcT ∧ 1 ≤ R .x18 ≤ 4 ∧ LayS`.
- **The `Layout` moved** (`S2Lay.lean`): `LayW.move (h : LayW env M a bc lm nh) (hb : InWin env b 192) (hal : b % 8 = 0) (hwd : ∀ c, c + 8 ≤ 192 → c % 8 = 0 → X.getMem (b + c) = M.getMem (a + c)) (hn : NEXT M ≤ NEXT X) (hk : ∀ x < NEXT M, X x = M x) : LayW env X b bc lm nh`, from `vecT_move` (a `VecT` read only at its three header words and `NEXT`), `vecT_move_at`, `BlkW.move`; the tables' and blocks' buffers are below `NEXT` (as `LayW.keep`). `S2Call.moved` gives `hwd` for the memory after the copy (`CpPost`: the words 24..184 of `sp + 0x200` those of the slot, from `CopyPostT`'s bytes by `Transcript.getMem_of_bytes`) and the three stores of the slot's first words (`I85`'s `R .x21/x20/x19`).
- **Sealed calls** (`S2Call.lean`): `cpSealed` (`CpPre`: `x10 = sp + 0x218`, `x11 = sp + 0x2d8`, `x12 = 168`, memory `M1`; `CopyPreT`'s windows and `OffStack` from the frame; needs `0xa0000000 ≤ nextAddr`, `Windows.nextAddr_ge`), `fhSealed` (`FhPre`: `x10 = sp + 0x380`; post `True`; `Stop` `False` weakened), `roSealed` (`RoPre`/`RoPost`, as `nsSealed`: `ReadOodT.PreT`'s transcript, slot window, ownership and apartness from `BaseM`). Out bounds: `cpOut`, `fhOut`, `roOut`, `tOut` (the precise two ranges of `NextScalar.Out n`, `n ≤ 40`: the sponge or stream word, or the slot; needed because `nsOut`'s single interval covers the `Layout`).
- **Frame**: `BaseM.slot` (a store into the frame below the slots and off the transcript keeps `BaseM`, agrees); `BaseM.call`/`callKeep`/`mem_call` (KeepPre) per call; `LayS.keep` (an agreeing memory keeping `[sp + 0x200, sp + 0x2c0)`); `LayW.set_out`, `out2`, `out3` (stores into the result keep a `Layout` below `top`), for the `X236` exits.
- **`stack_log`**: `stk_of` (`v - 16 <u 15` gives `16 ≤ v ≤ 30`, `bv_omega`), read through the three stores.
- **`I129`'s `VecOk`**: `GkrT.vecOk_of` of `RoPost`'s `VecT` of the slot (not `Err`).

### D-S3. `S3` (labels 138 to 251)

- **Runs**: `s3a` (pc 276 `I138` to pc 340 `L170 P 0`: fourteen frame stores, the tables' length `6` (from `LayW`; the branch at 163 to 176 refuted), `P = [sp + 0x208]` with `POk`), `s3loop` (340 to 352 `C3`: `Total.loop` on the tables left, `TabI`; each `n_constraints` through `ncSealed`, writing nothing; the load window from `POk`), `s3c` (352 `C3` to 504 `I252` or 384 `X192`: `grinding_bits` (`gbSealed`), `grind_check` (`gcSealed`: `GcPre`/`GcPost`, its pre from `BaseM` after `grinding_bits`), `Err` (189..191) stores into the result then falls to `X192`, `Sponge::sample` (`saSealed`: `SaPre`/`SaPost`; the transcript again by `TranscriptAtT.frameS`), `powers` (`pwSealed`: `PwPre` regs only; `PwPost`: `VecT` at `sp + 0x3b0` and `[sp + 0x3c0] = a3`)).
- **`I252`'s length conjunct**: `PwPost`'s second conjunct, from `PowersT.PostT`'s `vecLen m' (regs .x10) = regs .x13`; at the call `a3 = x27 + 0` with `x27 = x24 + 3` (step 176), which the executor carries as `R .x24 + 3#64`; `x24` is callee-saved through `grinding_bits`, `grind_check`, `sample`, `powers`.
- **`M3`** (`S3Keep.lean`): `LayS ∧ W3 ∧ ClaimsV c [0x90] [0x70] ∧ (∃ c', VecOk c' p [0x88]) ∧ (∃ c', VecOk c' t n)`, exactly `I252`'s conjuncts from `LayS` to the totals; `C3 := K ∧ R .x22 = regs .x12 ∧ M3 (R .x23) (R .x18) (R .x25) (R .x26)`. `m3_intro` builds it from `BusResW` at the slot (`claimsV_of`, `vecOk_of`, `BufT.of_le` for the forms' drop buffer with the length as capacity, `BusFormsT.keep`); `M3.keep` (an agreeing memory keeping `FrameW`: `[sp + 0x40, sp + 0x98)` and the `Layout`), from `W3.keep`, `ClaimsV.keep`, `BusFormsT.keep`, `LayS.keep`.
- **The fourteen stores**: `BaseM.stores cs vs` (stores at `top + c` of `cs.zip vs`, `stores` defeq to the executor's nested `setMem`), its side condition `∀ c ∈ cs, FrameOk c` by the macro `frame_ok` (`simp` then `decide`; plain `decide` hits `maxRecDepth`, `decide +kernel` ran out of heartbeats at 20 GB); `stores_lay` (`OffLay`, macro `off_lay`) keeps the `Layout`; stored words read back by `simp (disch := decide) only [stores, ..., Transcript.getMem_setMem_off, getMem_setMem_eq]` (local macro `rd`).
- **`X192`** from the grind's `Err`: `X236` (`outs3`, `LayW.out3`) and `W3`'s forms buffer read through the three result stores (`out3_get`, `out3_next`).

### Evidence

- `campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.WalkT.S2 Rv64mc.Proof.WalkT.S3` -> `Build completed successfully (5167 jobs).`; `S2` 11 s, `S3` 6.2 s, `S2Call` 3.6 s, `S3Keep` 2.4 s; no warning from these modules (`grep -c "warning: Rv64mc/Proof/WalkT"` -> 0).
- `grep -n "—\|–\|sorry\|native_decide\|maxHeartbeats\|bv_decide" Rv64mc/Proof/WalkT/S2*.lean Rv64mc/Proof/WalkT/S3*.lean` -> none; lines at most 120 characters (counted by characters with Python).

### Not done

- `P45`, `P48` (their callees' contracts on other branches), `S4` to `S7` (`leanVM-t11`), `S8`, `S9` (`leanVM-t12`), `P66`, `S10`; then the `Table` theorem from `totalA` and row 42.
- `README.md`'s `Proof/` bullet and `notes/total-status.md`'s row 42 not updated for the new modules (row 42 stays `no`; the coordinator merges ledger text).

### Where to look hardest

- `CpPost`/`moved`: the address arithmetic `top + 0x...550864 + c` against `memcpy`'s byte offsets (`cpSealed`'s `a1`, `a2`).
- `tOut`'s ranges (the sponge is `328` bytes, the stream word at `tr + 336`): `LayS.keep` across `next_scalars` and `read_ood` rests on them.
- `m3_intro`'s offsets: the bus result's words `slot + 0x30..0x70` named as `top + c` literals (`0x...551104` the bus point, `551128` the forms, `551152` the totals).
