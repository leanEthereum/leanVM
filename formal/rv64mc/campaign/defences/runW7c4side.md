# Defence: wave 7, track T3, verify_bus_balance's side loop (run W7c4side)

Base: `d6f38c8a6`. Branch `formal/rv64mc-total-t3b-3s`, worktree `/home/devops/leanEthereum/leanVM-t9`. Head: see "Commits" (latest first in the final message).

## Commits

- `a6a99ed93` feat(formal): add_scaled with its monomials' buffers tracked (AddScaledFreshT, CloneCap)
- `4010f3935` feat(formal): verify_bus_balance's side loop statement (BusBalT.SideStmt)
- `f9c0033f3` feat(formal): verify_bus_balance's forms kept apart across add_scaled (BusBalT.SideF)
- `fb16542be` feat(formal): BusBalT.fsep_add also gives BusFormsT and the pieces after add_scaled
- `21668afd9` feat(formal): verify_bus_balance's side loop keeps Since, TotOk and the forms across its calls (BusBalT.SideK)
- `07f112dd7` feat(formal): BusBalT.fsep_congr from a memory agreeing on the pieces alone (pieces_low below NEXT)
- `fe125c38d` feat(formal): verify_bus_balance's side loop body's frame invariant (BusBalT.SideInv: BKeep, LFrame)
- `f02b3b787` feat(formal): verify_bus_balance's side loop body, the record's reads and reserve at the temporary header (BusBalT.SideT1) (session 3)
- `d10bff510` feat(formal): verify_bus_balance's side loop body, the first table's setup (BusBalT.SideT1a) (session 3)
- `d56c65f50` feat(formal): verify_bus_balance's side loop body, the first table's loop (BusBalT.SideT1L) (session 3)
- `b87fdef5e` feat(formal): verify_bus_balance's side loop body, the second table's setup (BusBalT.SideT2) (session 3)
- `d5df308e9` feat(formal): verify_bus_balance's side loop body, the second table's loop (BusBalT.SideT2L) (session 3)
- `1d0218b48` feat(formal): verify_bus_balance's side loop body, the third table's setup (BusBalT.SideT3) (session 3)
- `b6e06c704` feat(formal): verify_bus_balance's side loop body, the xor loop (BusBalT.SideT3L) (session 3)
- `d4207c3f5` feat(formal): dot over two OwnSlice slices of any lengths (BusBalT.SideDot) (session 4)
- `e3ab88aec` feat(formal): verify_bus_balance's side loop body, dot and the block loop's setup (BusBalT.SideD) (session 4)
- `af1f8483b` feat(formal): verify_bus_balance's block loop, the block's address and owner (BusBalT.SideB1) (session 4)

No existing module was edited. README and `notes/total-status.md` were not touched (another worker edits them in parallel; the coordinator adds the rows below at the merge).

## D1. `AddScaledFreshT`: `add_scaled` with its monomials' buffers tracked

- **What** (`Rv64mc/Proof/Layout/AddScaledFreshT.lean`): `SpecT := HoldsT env p i need (AddScaledT.PreT env) (PostT env) AddScaledT.OutT AbortStop` with `PostT := AddScaledT.PostT ∧ Ghost env m (regs .x10) m'`. `Ghost env m a M := TermsF env m a M (vecPtr M a) (vecLen M a).toNat`: for every term `t` of `self` in `M`, its monomial's header words (capacity `c`, pointer `p`) satisfy `MonoW env m a c p := ∀ b, InRange p (8 * c.toNat) b → MonoFoot m a b ∨ (env.next m).toNat ≤ b.toNat`, where `MonoFoot m a b` is "`b` lies in some entry term's monomial buffer by capacity" (literally the second disjunct of `Cuts.FormFoot`). `foot_of_post` (with `FormT` at the return) gives `MonoFoot m' a b → MonoFoot m a b ∨ NEXT m ≤ b < NEXT m'`. `SpecT.weaken : SpecT → AddScaledT.SpecT` (`Isa.TContract.mono`, as `CloneFormsFreshT.SpecT.weaken`).
- **Why**: S2-D1's finding: `AddScaledT.PostT` says nothing of the monomials after the call, so `FSep` (pairwise apartness of the forms' `FormFoot`s, monomial buffers included) cannot be re-established after `add_scaled` into `forms[owner][side]` (template label 740). With `Ghost` and `KeptOrFresh`, the written form's new heap is its old heap plus blocks fresh since the call, which are above every other piece. Stated over header words (`MonoAt env m a M h := MonoW env m a (M.getMem h) (M.getMem (h + 8))`), so it is kept and copied exactly like `VecT` of a term (`MonoAt.keep`, `MonoAt.copy`, `TermsF.keep`).
- **Proof**: `AddScaledT`'s proof restated: `term_mem`, `move_mem`, `move`, `after_cm`, `after_grow`, `ins`, `call0`, `coef_mem`, `exit`, `OInv`, `store`, `at116`, `at108`, `outer`, `total` copied with `Ghost` of `self` threaded (and `GapF`, the gap version, between the move and the stores; `MonoAt` of the clone at `top - 128` from `after_cm` to `term_mem`). Unchanged lemmas are used from `AddScaledT` (`MemOk`, `Args`, `GapT`, `buf_store`, `hdr_store`, `call_keep`, `buf_foot`, `hdr_apart`, `oth_kept`, `oth_terms`, `saved`, `saved_ok`; `AddScaledSearchT.search` reads memory only). Entry: `monoAt_entry` (each entry term is its own witness), kept through the prologue's stores (`hkeep`, below `NEXT`).
- **Pre**: identical to `AddScaledT.PreT`, so every site's discharge of `AddScaledT.PreT` discharges it (no new obligation). `Out` identical.
- **Post's use**: `verify_bus_balance`'s side loop (48, label 740, `add_scaled` into `forms[owner][side]`): `KeptOrFresh` (terms' buffer) and `Ghost` through `foot_of_post` give `FormFoot m' self ⊆ FormFoot m self ∪ [NEXT m, NEXT m')`, which re-establishes `FSep` and `TotOk`'s apartness (argument in D4). At label 725 (`add_scaled` into the constant form at `sp + 0x3d0`), only `AddScaledT.PostT` is needed (the constant form is not one of the forms).

## D2. `CloneCap`: `Vec<usize>::clone` with the clone's capacity

- **What** (`Rv64mc/Proof/Layout/AddScaledFreshT/CloneCap.lean`): `CloneCapSpecT env size p i need` with post `ClonePostT ∧ vecCap m' (regs .x10) = regs .x12`; `usize_total` (CloneT's `clone_close` script copied as `clone_cap_close` with one more bullet `· exact hc3`: the capacity word the template stores is the length); `CloneCapSpecT.weaken`.
- **Why**: `add_scaled` stores a clone of `other`'s monomial into `self`; `Ghost` needs the clone's buffer by capacity fresh or empty. `ClonePostT` gives freshness only for a nonempty source and says nothing of the capacity; for an empty source a capacity word left unconstrained would make `MonoW` unprovable. The template writes `regs .x12` as the capacity on every path (`hc3` in `CloneT`'s script).
- **Where**: placed under `AddScaledFreshT/` (not `Proof/Runtime/`) to stay inside the files this run may create; it is a runtime contract and can move.

## D3. `SideStmt`: the side loop's statement

- **What** (`Rv64mc/Proof/Bus/BusBalT/SideStmt.lean`):

```lean
def SideLoopT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState},
    (∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩) →
    env.stackLimit.toNat + need ≤ top.toNat → top.toNat % 16 = 0 → Windows env top m → Ctx env top regs m →
    (∀ R M, OInv env ret top regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1686, ret, top⟩ :: rest, R, M⟩) →
    ∀ R M, LInv env ret top regs m 0 R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 954, ret, top⟩ :: rest, R, M⟩
```

- **Why this shape**: it is `bs1_ok`'s shape (the hypotheses every part takes: `hstop`, `hstk`, `h16`, `hW`, `hC`, the continuation) with `LInv 0` and `OInv` from `Cuts.lean`; no `herr`, because every failure inside the loop is a call to a function that never returns (`handle_error` at labels 886 to 897, 930 to 948; `slice_index_fail` 913; `panic_bounds_check` 917 to 943), discharged by `hstop` through the callees' `Aborts`. 48's `total` takes `hside : SideLoopT env p i need` and applies it to its own `hstop`, `hstk`, `h16`, `hW`, `hC` and the `OInv` part's theorem; the `Table` instance supplies `hside` by the side loop's theorem once it exists. The theorem that proves it will take, besides `hp`, `hL`, these callee contracts at `L`'s indices (the Table theorems in parentheses): `alloc` (`RuntimeT.alloc`), `reserve` (`AllocT.reserveE`, `ReserveSpecT env 8 16`), `eqAbove` (`MultilinearT6e.eqAbove`, `EqAboveT.specT`), `dot` (`DotT2.dotOwn`), `constant` (`LayoutT.constant`, `ConstantT.specT`), `addScaled` (`LayoutT7c4s.addScaledFresh`, `AddScaledFreshT.SpecT`), `paddingWeight` (`MultilinearT6e.paddingWeightOwn`), `mul` (`FieldT.eMul`), `form_Evaluate` (`FormT7c.formEvaluate`), `sumChainIntoIterEIntoIterE` (`FieldSumT.sumChainT`), `rawVecE_GrowOne` (`AllocT.growOneE`), `handleError`, `sliceIndexFail`, `panicBoundsCheck` (`RuntimeT.*`), each with `1152 + need_x ≤ need`.

## D4. Why `LInv` need not change (checked against the loop body, `runW7c4s2/t48.txt` labels 477 to 842)

- Every read of the body is covered: the side record (`SideOk`: fingerprints `VecT` at `+0`, blocks words at `+24`/`+32` equal to the `Layout`'s, bus layout pointer at `+40` naming `BL3`'s `BlOk` (two `VecT 16`, lengths 3/3/0 and the `Layout`'s words), weights window at `+48`/`+56`; beta at `+64`/`+72` any words); the point (`PtOk`) for `eq_above` and `padding_weight`; the tables' and forms' pointer and length copies at `sp + 0xb8`/`0xc0`/`0xc8`/`0xd0` for the owner checks (labels 681, 743) and `Form::evaluate`'s padding; the values at `sp + 0xe0`/`0xa0` for label 812's check and 815's load; the totals' pointer copy at `sp + 0x68` for the push (836).
- `add_scaled` at 740 (self `forms[owner][side]`, other the constant form's terms): `FormT self` and `Owned` from `BusFormsT`/`FSep` (its element buffer below `NEXT`); self's header apart from its buffer from `FSep`'s fourth conjunct; other (the constant form's buffer, fresh since the block's `constant` call) apart from every piece (all below `NEXT` at that call). After it, with D1: the written form's foot is its old foot plus fresh blocks; the other forms' headers lie in element buffers apart from `Out` (fourth conjunct) and their terms buffers apart from `Out` (fifth conjunct), so their `FormFoot`s are unchanged; every pairwise fact holds (old facts, or fresh above all); `TotOk`'s totals buffer and the claims (below `NEXT M0`, `Since`) are outside `Out` and below the fresh blocks.
- The finding (S2-D1) is closed by D1 rather than by weakening `FSep`.

## D5. `SideF`: the forms' invariant across `add_scaled` (proved, not assumed)

- **What** (`Rv64mc/Proof/Bus/BusBalT/SideF.lean`): `fsep_add`: from `FSep env W M P n`, `BusFormsT env M P n`, `W ≤ NEXT M`, `o < n`, `s0 <` the length of `Vec<Form>` `o`, `NEXT M ≤ NEXT M'`, the frame fact `hk` (every word below `NEXT M` outside `AddScaledT.OutT` of `A = forms[o][s0]`'s header kept) and `AddScaledFreshT`'s post at `A` (`FormT M' A`, `KeptOrFresh M M' A`, `Ghost M A M'`), it gives `FSep env W M' P n ∧ BusFormsT env M' P n ∧ ∀ b, FPiece M' P n b → FPiece M P n b ∨ NEXT M ≤ b < NEXT M'`. Helpers: `self_foot` (the written `Form`'s heap after: before, or fresh), `hdr3` (a header's three words kept), `foot_congr` (a `Form`'s `FormFoot` read alike when its header and terms' buffer are kept).
- **Why**: this is D4's argument as a theorem: it settles that `Cuts.LInv`'s `FSep` is maintainable across label 740 with `AddScaledFreshT`, so `LInv` need not change. The side loop's block part applies it with `hk` from the executor's keep fact for the call (below `NEXT`, outside `OutT`) and `W = NEXT M0`.
- **Evidence**: `#guard_msgs in #print axioms Rv64mc.Proof.Bus.BusBalT.fsep_add` -> `[propext, Classical.choice, Quot.sound]` (a deliberate mismatch was checked to fail, so the module is elaborated). `runW7c4side/bld.sh Rv64mc.Proof.Bus.BusBalT.SideF` -> `Build completed successfully (4965 jobs).`

## D6. `SideK`: `Since`, `TotOk` and the forms across the body's calls (session 2)

- **What** (`Rv64mc/Proof/Bus/BusBalT/SideK.lean`): `low_out` (a word below `W` is outside `AddScaledT.OutT` at `forms[o][s0]`: the header lies in its `Vec<Form>`'s element buffer and the terms' buffer is the `Form`'s `FormFoot`, both pieces, at or above `W` by `FSep`'s first conjunct); `low_keep` (so `fsep_add`'s `hk` keeps every word below `W`); `since_add` (`Since env m M0` kept by a memory agreeing below `NEXT M0`, `NEXT` no lower); `totOk_keep` (`TotOk` kept from the totals' header and `sp + 0x68` kept, `NEXT` no lower, and every piece after one before or at or above `NEXT` before: the totals' buffer, nonempty, lies below `NEXT` by its `BufT`, so a fresh piece cannot meet it; `fsep_add`'s third conjunct and `fsep_congr`'s third both give this); `fsep_congr` (`FSep`, `BusFormsT` and `FPiece` read alike by a memory agreeing **on the pieces** alone: every word the forms' facts read (the element headers in `P`'s buffer, the `Form` headers in the element buffers, the terms in the terms' buffer by capacity) lies in a piece); `Pieces := FSep ∧ BusFormsT ∧ TotOk`, `pieces_congr` (pieces and the totals' header and `sp + 0x68` kept), `pieces_low` (every word below `NEXT` kept, as pieces lie below `NEXT`).
- **Why piece-keep rather than below-`NEXT`**: the push at label 836 stores into the totals' buffer, which may lie below `NEXT` at any snapshot; `TotOk`'s apartness makes it miss every piece, so `pieces_congr` applies across it where `pieces_low` would not.
- **Evidence**: `runW7c4side/bld.sh Rv64mc.Proof.Bus.BusBalT.SideK` -> `Build completed successfully (4967 jobs).`; axioms pin on `pieces_congr`: `[propext, Classical.choice, Quot.sound]`.

## D7. `SideInv`: the body's frame invariant (session 2)

- **What** (`Rv64mc/Proof/Bus/BusBalT/SideInv.lean`): `BKeep top M1 M`: four frame ranges agree, `[top - 992, top - 984)` (`sp + 0xa0`), `[top - 968, top - 904)` (`sp + 0xb8` to `0xf8`), `[top - 864, top - 512)` (`sp + 0x120` to `0x280`), `[top - 488, top - 184)` (`sp + 0x298` to `0x3c8`); `refl`, `trans`, `FR.sub`. `LFrame`: `LInv`'s frame facts (`BL3`, `PtOk`, values `SlOk`, bytecode point, `SideOk` of the three sides, tables' copies, forms' `VecT`, length and copies). `lframe_keep : LFrame M1 → BKeep top M1 M → NEXT M1 ≤ NEXT M → LFrame M`. `linv_lframe` (projection), `linv_of` (registers, `k < 3`, `BaseM`, `LFrame`, and `∃ M0, Since ∧ ClaimsT M0 ∧ FR claims' header ∧ Pieces (NEXT M0) M forms k` give `LInv k`).
- **Why these ranges**: from the disassembly (labels 477 to 842), the body's stores into the frame are `sp + 0x10`, `0x18`, `0x20`, `0x28`, `0x30`, `0x38`, `0x40`, `0x48`, `0x50`, `0x58`, `0x60`, `0x68`, `0x70`, `0x78`, `0x80`, `0x88`, `0x90`, `0x98`, `0xa8`, `0xb0`, `0xf8`, `0x100`, `[0x3d0, 0x410)` (the temporary `Vec<E>` and the sum chain's struct), the totals' header `[0x280, 0x298)`; its callees' frames lie below `sp`. None meets the four ranges, so every part proves `BKeep` from its stores' offsets and its calls' frames (`fr_kp`), and `LInv`'s frame facts never need re-deriving inside the body: a part carries `LInv k` at the iteration's start sealed (in a `PLift`) and calls `lframe_keep` once at the end.
- **Evidence**: `runW7c4side/bld.sh Rv64mc.Proof.Bus.BusBalT.SideInv` -> `Build completed successfully (4969 jobs).`; axioms pin on `lframe_keep`: `[propext, Quot.sound]`.

## D8. Session 3: the body's executor parts, the three tables (`SideT1` to `SideT3L`)

- **What**: `side_t1` (`SideT1L.lean`): from `LInv k` at label 477 (pc 954) to `T1Inv` at label 548 (pc 1096), or the guest's abort (`handle_error` at 886, 930). Parts: `t1e_ok` (477 to 482, the record's address), `t1r_ok` (482 to 502, the record's reads), `t1a_ok` (`SideT1a.lean`, 502 to 535/548: `alloc`, the header `(n1, T1, 0)` at `sp + 0x3d0`, `reserve` through `rs_sealed`), `t1l_loop` (535 to 548, `Total.loop` on `n1 - j`, `eq_above` through `EqAboveSafeT.eqAboveSafe`, the point `OwnSlice` by `OwnSlice.of_bufT` from `PtOk` at `M1`).
- **Second and third tables** (`SideT2`, `SideT2L`, `SideT3`, `SideT3L`): `side_t2` (477 to `T2Inv` at 600, pc 1200), `side_t3` (477 to `T3Inv` at 649, pc 1298). `t2a_ok`/`t2l_loop` as the first table over the bus layout's second vector, stated through its words `M1.getMem (BLA top k + 40#64)` (length) and `+ 32#64` (pointer) rather than `vecLen (BLA + 24)` (whose `+ 24 + 16` the elaborator cannot unify with `+ 40` without recursing). `t3a_ok` saves `beta`'s low word, the size bound and the two capacities (`T3Sl`: `sp + 0x90`, `0x20`, `0x30`, `0x28`, with the second table's pointer and length), allocates the third table from the fingerprints' length `RW 16` (`fp_buf` from `SideOk`'s `VecT`), and `t3l_loop` (no call) stores `beta ^ f` into it. The first table's frame words travel as `SlC` (`SlA`, `SlB`, `sp + 0x58`, `sp + 0x50`), kept by `FRC` (agreement on `[top - 1072, top - 1008)` and `[top - 984, top - 888)`, which no later store of the tables meets), each table's buffer as `TabOk` (empty, or at or above `NEXT M1`, below `NEXT`, aligned).
- **`T3Inv` at label 649 (what `SideD` starts from)**: `x2`, `x8`, `x23 = k`, `k < 3`, `x13 = RW 16` (the third table's length), `T3Mem` (`BodyK`, `SlC t1`, `T3Sl t2`, `TabOk t1 n1`, `TabOk t2 n2`), `TabOk (R .x12) n3` (`x12` the third table). With `SlC`: `sp + 0x58 = t1`, `sp + 0x50 = n1` (the words `dot` reads at 649 to 651), `sp + 0x100 = RW 32` (blocks' length, 650), `sp + 0x40 = n2` (656) from `T3Sl`.
- **Frame invariant `BodyK k M1 M`** (`SideT1.lean`): `BaseM M`, `∃ R1, LInv k R1 M1` (the iteration's start, sealed), `BKeep top M1 M`, `FR` over the totals' header `[top - 512, top - 488)` and `sp + 0x68`, `HKeep env m M1 M`, `NEXT M1 ≤ NEXT M`. Kept by `bodyK_slot` (a frame store at an offset `SlotFree` decides), `bodyK_fresh` (a store at or above `NEXT M1`), `bodyK_none` (a call writing nothing), `post_rs` (`reserve`). Record words are stated against `M1` (`RW top k c M1`, `rec_rd`), the bus layout's words too (`bl_rd`), so no fact is re-derived per part.
- **Executor lessons** (for the next parts): (1) a symbolic `k` in an address (`x9 + (k << 6) + (k << 4)`) exhausts the heartbeats in failed window proofs: cut where the address is computed (`t1e_ok`, 5 instructions) and `generalize` the record's address to an atom with its window and alignment facts stated directly (`0xa0000000 ≤ rec.toNat ∧ rec.toNat + 80 ≤ 0xc0000000`); the executor's `arithProve` only gathers facts sharing an atom with the goal. (2) Reads through frame stores at a non-frame atom are left as `(M.setMem (top + c) v).getMem (rec + d)`: resolved after the run by a local lemma (`rr`, `rb` in `t1r_ok`) with `simp (disch := decide)`. (3) Keep `hc0`, `hn0`, `hs0`, `hnM` in the context, or the stores' `noCodeAt` goals stay open. (4) `rdf` reassociates `rec + c` sums: use `rds` (no `add_assoc`) when a read's address is not a frame literal.
- (5) A part's memory lemma (`pre_rs`, `pre4`, `sh4b_bodyK`, `mid_rs`) takes the stored values as variables with equations (`hv : v = ...`), so it unifies with the executor's terms whatever reads they hold; a mismatch there costs a `whnf` timeout, not an error. (6) Without `hstop` in the context a callee's `AbortStop` is not closed and the goals shift; keep it even in a part with no abort path of its own.
- **Evidence**: `campaign/scripts/lean-slot.sh --timeout 1800 lake build Rv64mc.Proof.Bus.BusBalT.SideT3L` -> `Build completed successfully (5009 jobs).`; each module checks in 3 to 8 s (`campaign/scripts/lean-check.sh`); no `sorry`, no raised `maxHeartbeats`, no line over 120 columns.

## D9. Session 4: `dot` (`SideDot`) and the block loop's setup (`SideD`)

- **Finding against the planned statement**: `side_ok`'s planned hypothesis `hdot : DotOwnT.specT` cannot be used at label 653. `DotOwnT.PreT` asks both slices `Owned` even when empty; the first table is empty for side 2 (`BL3`'s third `BlOk` has `n1 = 0`), and an empty table's pointer is not tracked (`TabOk` says nothing at `n = 0`; `side_t3`'s continuation is universally quantified over the tables' pointers). Fix: `SideDot.dotAny` (`Rv64mc/Proof/Bus/BusBalT/SideDot.lean`): `HoldsT ... DotAnyPre (fun _ _ _ _ => True)` with `DotAnyPre` = each slice `OwnSlice` (empty, or owned, in a window, aligned), any lengths; proved from `dot`'s template: equal lengths by `DotSliceSafeT.safe`, different by `dot_ne` (`rv_autoT`, the length assertion at template label 7, never returns). Its hypotheses are `DotT2.dotOwn`'s (`hp`, `hL`, `FieldT.eMul`, `RuntimeT.assertFailedUsizeUsize`), so the `Table` instance is `SideDot.dotAny env _ _ _ Verifier.Multilinear.Dot.tmpl_eq Verifier.Multilinear.Dot.wf (by decide) (by decide) (FieldT.eMul env hd) (RuntimeT.assertFailedUsizeUsize env)` (as `Table/WhirT7b.lean` does for `DotSliceSafeT.safe`). **`side_ok` takes `hdot : HoldsT env p L.dot.idx nD (DotAnyPre env) (fun _ _ _ _ => True) (Stop := AbortStop)` in place of `DotOwnT.specT`.**
- **`SideD`** (`Rv64mc/Proof/Bus/BusBalT/SideD.lean`): `sd_ok` from `T3Inv` (label 649) to `BLInv … 0` (label 674) or `TlInv` (label 794, through 791 to 793); `side_d` chains `side_t3` and `sd_ok` from `LInv k`.
- **`DMem`** replaces `BodyK` from here on: `BaseM`, `∃ R1, LInv k R1 M1`, `BKeep top M1 M`, `NEXT M1 ≤ NEXT M`, the three tables `TabOk` (place only), and `∃ M0, Since env m M0 M ∧ ClaimsT M0 ∧ FR claims' header M0 M ∧ Pieces env top (NEXT M0) M forms k`. `BodyK`'s `HKeep` (`[NEXT m, NEXT M1)` kept) fails across `add_scaled` into the forms; `DMem` keeps the facts `linv_of` needs at the end. Why the tables by place only: after `dot` nothing reads their values (`T2[j]` at 692 is a weight `add_scaled` takes as any value; `E::sum`'s chain reads them as any `E`s), so `add_scaled` writing over them would not matter, and no apartness between tables and pieces is needed.
- **`dmem_of`**: `T3Mem` to `DMem` at the same memory. `Pieces` at `M` from `Pieces` at `M1` by `pieces_congr`, every piece word kept by `bodyK_low`: below `NEXT M1` a word is kept between `M1` and `M` (`HKeep` from `NEXT m` up; below `NEXT m` both memories equal the entry's by the function's frame, `base_low`, as `Out` lies at or above `top` by `out_ge` and `nextAddr` is above the heap). `LInv` does not say `NEXT m ≤ NEXT M0`, so pieces below `NEXT m` are possible in the statement; `base_low` covers them.
- **`dmem_none`, `dmem_slot`**: `DMem` across a call writing nothing (`base_none`) and a store into a `SlotFree` frame slot; frame words `SlT` (tail: `sp + 0x58, 0x50, 0x30, 0x40, 0x28, 0x98, 0x20, 0xf8`) and `SlL` (loop: `sp + 0x90, 0xa8, 0xb0, 0x80, 0x78 = weights + 8, 0x70 = weights' length + 1, 0x88 = count`) kept by `FRD` (agreement on `[sp + 0x20, sp + 0x68)` and `[sp + 0x70, sp + 0x100)`).
- **`BLInv … cnt j`** (label 674): `x2`, `x8`, `x23 = k`, `k < 3`, `x24 = j`, `x13 = RW 64` (beta's low word), `j < cnt`, `cnt ≤ n2`, `cnt ≤ RW 32` (blocks' length), `DMem`, `SlT`, `SlL cnt`. **`TlInv`** (label 794): `x10 = n2`, `x11 = n1`, `x13 = n1` (the first table's capacity word), `x9 = M1`'s `sp + 0xa0` (values' length), `DMem`, `SlT`.
- **Evidence**: `campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Bus.BusBalT.SideD` -> `Built Rv64mc.Proof.Bus.BusBalT.SideD (7.7s)`, `Build completed successfully (5015 jobs).`; `SideDot` builds (1.8 s), axioms pin on `dotAny`: `[propext, Classical.choice, Quot.sound]`. Note: `lake build` runs the unused-tactic linter as an error where `lake env lean` only warns; build before committing.

## D10. Session 4: the block loop's first parts (`SideB1`)

- **What** (`Rv64mc/Proof/Bus/BusBalT/SideB1.lean`): `BMem … cnt j M` (`DMem`, `SlT`, `SlL cnt`, `j < cnt`, `cnt ≤ n2`, `cnt ≤ RW 32`); `b1_0` (labels 674 to 679: `BLInv j` to `BAInv`, `x20 = RW 24 + 48 j` normalised from the executor's `j << 5 + j << 4` by `sh48`, `x12 = 16 j` by `sh16`); `b1_1` (679 to 687: block `B` generalised to an atom with its window facts, `owner = [B + 40]` checked against `[sp + 0xd0]` (the forms' count, `LFrame` at `M1` through `BKeep`), `panic_bounds_check` at 924 closed by `hstop` through `hpb`; `BCInv`: `x10 = P + 24 owner` by `sh24`, `owner < n`). Helpers: `vec_buf48`, `blk_ok` (side `k`'s blocks from `LayoutT` at the entry: nonempty buffer in the heap window, `+ 48 len ≤ NEXT m`, aligned, `BlocksF` at the entry; by cases on `k`, matching `SideOk`'s record words with the `Layout`'s headers), `blk_at` (block `j`'s address as a number, in the buffer), `base_m` (a word below `NEXT m` reads as at the entry, through `BaseM`'s frame: `Out` at or above `top`).
- **Evidence**: `campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Bus.BusBalT.SideB1` -> `Built Rv64mc.Proof.Bus.BusBalT.SideB1 (2.6s)`, `Build completed successfully (5017 jobs).`

## Session 5a: the block loop's invariant, 687 to 701 (`SideB2` to `SideB4`)

### D11. Finding: `LInv` does not let `add_scaled` write the forms within the function's frame

- **What**: at label 740 `add_scaled` writes `forms[owner][k]`'s header (in the owner's element buffer) and its terms' buffer: pieces of the forms. `BaseM`'s frame (`Mem ... (Out regs m)`, `Env.MayWrite` from the entry `m`) allows a heap write only in `[NEXT m, NEXT X)`; `base_call`'s `hout` asks exactly that. `LInv` (and `DMem`, `Pieces`) put every piece at or above `NEXT M0` only, and nothing relates `NEXT M0` to `NEXT m` (`Since` is `NEXT M0 ≤ NEXT M ∧ HKeep`; `HKeep` from `NEXT m` up is vacuous when `NEXT M0 < NEXT m`). So from `BLInv` alone `BaseM` cannot be re-established after 740: a piece below `NEXT m` is not excluded by the statement. The same gap hits `SideE`: the push at label 836 stores into the totals' buffer, which `TotOk` puts at or above `NEXT M0` only (unless `grow_one` ran).
- **Fix taken here (no existing statement changed)**: `NLo env top m M` (`SideB2`): every piece of the forms at `M` at or above `NEXT m`. The block loop carries it (inside `XMem`) and takes it at its entry: `bloop` has the extra premise `NLo env top m M` beside `BLInv … cnt 0 R M`.
- **Fix proposed for the coordinator**: add `(env.next m).toNat ≤ (env.next M0).toNat` to `LInv`'s `∃ M0` (a new `LInv`, `Cuts.lean`; the producer of `LInv 0` is not proved yet, so nothing breaks; its `M0` is a snapshot after the entry). Then `NLo` follows from `Pieces` (`FSep`'s first conjunct) at any memory, `side_ok` discharges `bloop`'s `NLo` premise from it (through `sd_ok`, whose memory facts would need `NEXT m ≤ NEXT M0` carried in `DMem` too, or `NLo` threaded through `SideT1`..`SideD` by `fsep_congr`'s iff), and `SideE`'s push is inside the frame (totals' buffer at or above `NEXT M0 ≥ NEXT m`). Until then `side_ok` cannot be closed.

### D12. `SideB2`: `XMem`

- **What** (`Rv64mc/Proof/Bus/BusBalT/SideB2.lean`): `FH top` (forms' header, `sp + 0x298`); `NLo`; `XMem … W M`: `DMem`'s conjuncts with its `∃ M0` carrying `NEXT M0 ≤ W` and every piece in `[NEXT m, W)`. `xmem_of` (`DMem ∧ NLo → XMem (NEXT M)`), `xmem_dmem` (back), `XMem.mono`, `sponge_up` (the sponge kept by a memory agreeing at and above `top`), `xmem_out` (across a call whose `out'` is within `[top - 176, top - 152)` (the temporary header `sp + 0x3d0`) or in `[W, NEXT X)`, `W ≥ NEXT m`: through `base_call` (not `base_frame`: the constant form's buffer at the 725 call is at or above `W = Nc` but below the call's `NEXT`), pieces kept (`fsep_congr`, its iff carries the piece bounds), `totOk_keep`, `since_add`, `BKeep`), `xmem_none`, `xmem_slot`, `foot_of_formIn` (a `FormIn l h` form's `FormFoot` in `[l, h)`).
- **Why `W`**: between `constant` (700) and 740, `add_scaled` writes the constant form, whose heap is at or above `Nc` (`NEXT` at the `constant` call); with `W = Nc`, `Since` (`NEXT M0 ≤ Nc`) and the pieces (below `Nc`) are untouched, which `DMem`'s hidden `M0` could not express.
- **Evidence**: `campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Bus.BusBalT.SideB2` -> `Built Rv64mc.Proof.Bus.BusBalT.SideB2 (2.8s)`, `Build completed successfully (5043 jobs).`

### D13. `SideB3`: 674 to 692 with `NLo`

- **What**: `b1_0x`, `b1_1x`: `SideB1`'s `b1_0`, `b1_1` re-proved with `NLo` at the same memory (their continuations quantify the memory, so `NLo` cannot be carried through them from outside; the bodies are copies, the executor runs unchanged). `BB`, `OW`, `FF` (block address, owner read in `M`, the owner's `Vec<Form>` header); `ff_at` (`FF` in the forms' buffer: at or above `NEXT m` by `NLo`, below `NEXT`, aligned); `b1_2` (687 to 692: `[F + 16]` against `k`, `panic_bounds_check` at 927 by `hpb`; `x12 = t2 + 16 j`), ending in `BDInv` (pc 1384).
- **Evidence**: `lake build Rv64mc.Proof.Bus.BusBalT.SideB3` -> `Built ... SideB3 (2.9s)`, `Build completed successfully (5045 jobs).`

### D14. `SideB4`: `T2[j]` and `constant` (692 to 701)

- **What**: `CC top` (`sp + 0x3d0`), `OWm`/`FFm` (owner by its entry word, `ow_m`: the block lies below `NEXT m`, `base_m`); `CMem … j Nc M`: `XMem … Nc`, `SlT`, `SlL`, the block bounds, `NEXT m ≤ Nc ≤ NEXT`, `FormT` of the constant form, its `FormFoot` at or above `Nc`, the owner below the forms' count, `k` below `[FFm + 16]`, `sp + 0x100 = [FFm + 8]`. `cmem_const` builds it after `constant` (`TermAlT.formT_of`, `foot_of_formIn`, `xmem_slot` for `sp + 0x100`, `xmem_out` with `out' = Term.Out`). `b1_3a`: `T2[j]` as an atom `T` (window from `TabOk t2`), `constant` through `hcon (Model.ofLimbsW (RW 64, RW 72))` (`Model.limbs_ofLimbsW`), ending in `BEInv` (pc 1402: `x9 = x23 = k`, `x24 = j`, `x20 = B`, `∃ Nc, CMem`). The weight `T2[j]` rides in `x27`, `x25` (callee-saved) as any value: `add_scaled` at 740 needs no fact on it.
- **Statement detail**: `ConstantAlT.specT env p i` has no stack argument (its `need` is `Spec.Layout.Constant.need`), so `b1_3a` takes `hnC : 1152 + Spec.Layout.Constant.need ≤ need`; `side_ok`'s `hcon` and `hnC` should read the same.
- **Executor lessons**: (7) in a term-mode anonymous constructor proving `FRD` over a memory with a large literal store, `by omega` hit `maxRecDepth`; a tactic block with `Nat.sub_le_sub_left` closes it. (8) Pass the continuation's state by `refine hnext _ _ ?_` before the conjunction: a bare `rfl` for `R .x2 = …` assigns the register file metavariable to a constant function.
- **Evidence**: `lake build Rv64mc.Proof.Bus.BusBalT.SideB4` -> `Built ... SideB4 (3.0s)`, `Build completed successfully (5047 jobs).`

### Next steps for `SideB` (session 5b)

1. `b1_3b` (701 to 715 or 727, no call): `[B + 16]` (coordinates' count `nc`, entry word by `base_m`), `[B + 8]` (pointer), `x21 = (Wl <u Wl - (nc - 1)) - 1 & (Wl - (nc - 1))` (`Wl = [sp + 0x80] = RW 56`), `x22 = Wl + 1`, `x26 = RW 48 + 8`, `x23 = cptr + 16`; `nc = 0` to 727.
2. Inner loop (715 to 727) by `Total.loop`, measure `Wl - i` (the body panics at 917 when `x22 - 1 = 0`, so `i < Wl` in every completed iteration); invariant `CMem … Nc`, `x22 = Wl + 1 - i`, `x26 = RW 48 + 8 + 16 i`, `x23 = cptr + 16 + 24 i`, `i < nc ∨ Wl ≤ i`, and the bound `x21` (`nc - 1 ≤ Wl ∧ x21 = Wl - (nc - 1)` or `Wl < nc - 1 ∧ x21 = 0`): at the back edge `Wl - i ≠ x21` gives `i + 1 < nc` or `i + 1 ≥ Wl`. Weights' words: `SideOk` at `M1` gives `inWindow (RW 48) (16 RW 56)`, either window: generalize `RW 48 + 16 i` to an atom with both reads' `inWindow … 8 = true` and alignment facts. Coordinates: `BlocksF` at the entry, `FormsT.keep_below` to `M`; `add_scaled` through `AddScaledFreshT.SpecT.weaken` (`PreT`: constant form's `FormT`, header on the stack owned, coordinates' terms `BufT`/`TermsT` (below `NEXT m`), apart from the header (stack) and the constant buffer (at or above `Nc ≥ NEXT m`)); after it `xmem_out` with `W = Nc` (`OutT` = header or the constant buffer, at or above `Nc`), the constant form's foot by `AddScaledFreshT.foot_of_post` and `KeptOrFresh`, the owner's words (in a piece) kept.
3. 727 to 741: `add_scaled(F' = [FFm + 8] + 24 k, constant's terms)` through `AddScaledFreshT.SpecT`; `PreT` from `BusFormsT`/`FSep` and the constant form's `FormT`; after it `fsep_add` (with `low_keep`), `totOk_keep`, `since_add`, `BaseM` by `base_call` (pieces at or above `NEXT m`: `XMem`'s bound, D11); back to `XMem (NEXT)`.
4. 741 to 781 (`padding_weight` through `PaddingWeightOwnT` with `xs` read from the point, `E::mul`, `Form::evaluate` (`TermsW` from the constant form's `FormT`, `TabW` of `tables[owner].padding` from `LayoutT` at the entry), `E::mul`), `xmem_none` across each; 921/913 aborts; back to 674 (`BLInv (j + 1)` and `NLo` by `xmem_dmem`) or 782 to 794 (`TlInv`).
5. `bloop` by `Total.loop` on `cnt - j` chaining `b1_0x`, `b1_1x`, `b1_2`, `b1_3a`, the rest.

`bloop`'s statement (to prove in `SideB*`): with the hypotheses of `sd_ok`/`side_d` and `hcon`, `hnC`, `hadd : AddScaledFreshT.SpecT env p L.addScaled.idx nS`, `hpw`, `hmul`, `hev`, `hsf`, `hpb` as in `side_ok`,

```lean
theorem bloop … (k : Nat) (M1 : MachineState) (t1 t2 t3 cnt : Word)
    (htail : ∀ R M, TlInv env ret top regs m k M1 t1 t2 t3 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1588, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, BLInv env ret top regs m k M1 t1 t2 t3 cnt 0 R M → NLo env top m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1348, ret, top⟩ :: rest, R, M⟩
```

(`NLo` is D11's extra premise; it disappears once `LInv` carries `NEXT m ≤ NEXT M0`.)

## Session 5b: the cuts, the coordinates' loop and label 740 (`SideB5` to `SideB9`)

Commits (latest last): `d48b022ee` (48 cuts: LInv, NEXT at entry below the snapshot), `90de8495e` (`SideB5`, `SideB6`), `40bf7b17a` (48 cuts: LInv, claims below NEXT at entry and the values' length), `f70e1e7a6` (`SideB7`), `1dcc94fae` (`SideB8`), `2a58f278f` (`SideB9`).

### D15. The cuts (`Cuts.lean`)

- **What**: `LInv`'s `∃ M0` gains `(env.next m).toNat ≤ (env.next M0).toNat` (first commit, D11's fix); `Since` now keeps every word below `NEXT M0` (`∀ a, a.toNat < NEXT M0 → M.getMem a = M0.getMem a`, its `m` argument now unused), so the claims' data below `NEXT m` is kept at the snapshot (the SideE worker's F2); `LInv k` gains `k ≤ (M.getMem (top + 18446744073709550624#64)).toNat` (the values' length, F3) just before `∃ M0` (second commit).
- **Adapted**: `DMem` and `XMem` carry `NEXT m ≤ NEXT M0` in their `∃ M0`; `dmem_nlo : DMem → NLo` (`SideB2`), so the block loop needs no `NLo` premise (the `NLo` premises of `SideB3`/`SideB4`'s parts stay, discharged by `dmem_nlo`); `linv_of` takes `hv` (F3) and the new snapshot conjunct; `since_add`'s proof is one line shorter. The producer of `LInv 0` (`fw_ok`, another branch) must supply both new facts at the merge.
- **Evidence**: after each commit, `lake build` of every `BusBalT.Side*` module: `Build completed successfully (5047 jobs)` / `(5051 jobs)`.

### D16. `SideB5`, `SideB6`: label 725's facts and 701 to 715

- `ffm_x` (the owner's `Vec<Form>` header under `XMem`), `cc_buf` (the constant form's buffer: none, or in `[Nc, NEXT)`), `pre725` (`AddScaledT.PreT` with `self` the constant form and `other` a `Form` below `Nc`), `cmem_add` (`CMem` across `add_scaled` into the constant form: `xmem_out` with `W = Nc`, `self_foot` for the foot).
- `ILInv … j i` (label 715): registers, `(x22).toNat = w + 1 - i`, `x26 = RW 48 + 8 + 16 i`, `x23 = CPm + 16 + 24 i`, `(x21).toNat = w - (nc - 1)` (truncated), `i < nc`, `i ≤ w`, `∃ Nc, CMem`. `BFInv` (727): registers and `∃ Nc, CMem`. `b1_3b` (701 to 715/727), with `dec_val` (`(n << 3 - 8) >> 3 = n - 1`), `cnt_val` (a copy of `FromIterET.cnt_toNat`, to avoid the import), `wts_ok`, `crd_ok`.
- Lesson (9): `simp only [..., Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, ...]` on a goal with `2^64` literals exhausted 26 GB; rewrite with explicit `rw` and `show (2:Nat)^3 = 8 from rfl`. Lesson (10): hypotheses in an abbreviation (`BB`, `NCm`, `CPm`, `FH`, `FS`) are different `omega` atoms from their unfoldings: `simp only [abbrevs] at *` first.

### D17. `SideB7`: the inner loop (715 to 727)

- `il_loop` by `Total.loop` on `nc - i`; `add_scaled` through `AddScaledFreshT.SpecT` sealed as `AS7Pre`, discharged by `pre725`; post by `cmem_add`; 917 (`panic_bounds_check`) closed by the executor through `hpb` and `hstop`. The loads' window goals are left by the executor and closed by `win_w` (weights, either window, from `SideOk`'s `inWindow`) and `win_c` (coordinates, heap, from `crd_form`). Continue iff `x22 - 1 ≠ x21`, which gives `i + 1 < nc` (`dec22`).

### D18. `SideB8`, `SideB9`: label 740

- `dmem_add`: `DMem` across `add_scaled` into `FS top M o s0` (the `Form` `s0` of `Vec<Form>` `o`), from `fsep_add`, `totOk_keep`, `since_add`, `base_call` (what it writes is pieces, at or above `NEXT M0 ≥ NEXT m`). `fs_at` (the owner's `Form` `k` and its buffer below `W`, apart from each other by `FSep`'s fourth conjunct), `own_k`, `pre740`, `GMem := BMem ∧ FormT (CC top)`, `gmem_740` (also: the constant form's header kept).
- `b1_4` (727 to 741): `BFInv` to `BGInv` (registers, `x22`/`x21` the constant form's terms, `GMem`), `self740` (the saved pointer plus `24 k` is `FS top M o k`).

### D19. `SideB10` to `SideB12`: 741 to 794 and `bloop`

- `SideB10` (`7d6ae187a`): `gmem_none` (`GMem` across a call writing nothing, the constant form's header kept), `xsOf` (the point's first `n` coordinates read from memory as `List.ofFn (Model.ofLimbsW …)`), `pw_pre` (`PaddingWeightOwnT.PreT` with `xs := xsOf …`: `SliceArgs` by `ESumCopiedSafeT.elist` and `limbs_ofLimbsW`, `OwnSlice.of_bufT` from `PtOk` at `M1` through `lframe_keep`), `sh80`, `b1_5a` (741 to 763: 921 and 913 closed through `hpb`, `hsf`; `BGInv` to `BHInv`).
- `SideB11` (`185374c18`): `tb_at` (the owner's table at the entry, its padding a `VecT 16` read alike in `M`), `fe_pre` (`FormEvaluateT.PreT`: the constant form's terms from its `FormT`, `TermsW` from each monomial's `VecT`, `TabW` of the padding), `b1_5b` (763 to 781, then `BLInv (j + 1)` at 674 or 782 to `TlInv` at 794).
- `SideB12` (`67cd90810`): `bloop`, axioms pinned `[propext, Classical.choice, Quot.sound]`.

`bloop`'s exact statement (`Rv64mc/Proof/Bus/BusBalT/SideB12.lean`); its conclusion is the SideE worker's `BLoopT env p i need` (`6bcbc20c4`, `SideOk.lean`) unfolded, so `side_ok`'s `hb` is `bloop env p i L hp hL hnC hnS hnP hnM hnF hnB hnI hcon hadd hpw hmul hev hpb hsf` (by `fun … => bloop …` or `exact`, `BLoopT` being a `def`):

```lean
theorem bloop (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need nS nP nM nF nB nI : Nat} (hnC : 1152 + Spec.Layout.Constant.need ≤ need)
    (hnS : 1152 + nS ≤ need) (hnP : 1152 + nP ≤ need) (hnM : 1152 + nM ≤ need) (hnF : 1152 + nF ≤ need)
    (hnB : 1152 + nB ≤ need) (hnI : 1152 + nI ≤ need)
    (hcon : Layout.ConstantAlT.specT env p L.constant.idx)
    (hadd : Layout.AddScaledFreshT.SpecT env p L.addScaled.idx nS)
    (hpw : Multilinear.PaddingWeightOwnT.specT env p L.paddingWeight.idx nP)
    (hmul : Field.EMulT.specT env p L.mul.idx nM) (hev : Layout.FormEvaluateT.specT env p L.form_Evaluate.idx nF)
    (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx nB) (hsf : Runtime.Aborts env p L.sliceIndexFail.idx nI) :
    ∀ {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState},
      (∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
        Q ⟨fr :: st, r', m'⟩) →
      env.stackLimit.toNat + need ≤ top.toNat → top.toNat % 16 = 0 → Windows env top m → Ctx env top regs m →
      ∀ (k : Nat) (M1 : MachineState) (t1 t2 t3 cnt : Word),
        (∀ R M, TlInv env ret top regs m k M1 t1 t2 t3 R M →
          rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1588, ret, top⟩ :: rest, R, M⟩) →
        ∀ R M, BLInv env ret top regs m k M1 t1 t2 t3 cnt 0 R M →
          rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1348, ret, top⟩ :: rest, R, M⟩
```

Table instances for the new callee hypotheses: `hcon` from `FormT6e`'s `ConstantAlT` instance, `hadd` `LayoutT7c4s.addScaledFresh`, `hpw` `MultilinearT6e.paddingWeightOwn`, `hmul` `FieldT.eMul`, `hev` `FormT7c.formEvaluate`, `hpb`/`hsf` `RuntimeT.panicBoundsCheck`/`sliceIndexFail`.

### Not done (session 5b)

`SideB` is complete. Left for the side loop: the merge with the SideE worker's branch (`side_ok` with `hb := bloop …` and its `hx` discharged from the new `LInv` conjuncts F2/F3, which it must re-check against `Since`'s new shape), and the producer of `LInv 0` (`fw_ok`) to supply `NEXT m ≤ NEXT M0`, the widened `Since` and `0 ≤` the values' length (trivial for `k = 0`). README and `notes/total-status.md` untouched (coordinator).

## Evidence

- `runW7c4side/bld.sh Rv64mc.Table.LayoutT7c4s` (slot script, `LEAN_NUM_THREADS=4`) -> `Built Rv64mc.Proof.Layout.AddScaledFreshT (25s)`, `Built Rv64mc.Table.LayoutT7c4s (1.3s)`, `Build completed successfully (5296 jobs).` The axioms pins (`AddScaledFreshT.total`, `CloneCap.usize_total`, `LayoutT7c4s.cloneUsizeCap`, `LayoutT7c4s.addScaledFresh`) are `#guard_msgs` blocks in the modules: `[propext, Classical.choice, Quot.sound]`.
- `runW7c4side/bld.sh Rv64mc.Proof.Bus.BusBalT.SideStmt` -> `Build completed successfully (4945 jobs).`
- No `sorry`, `admit`, `native_decide`, `bv_decide`, raised `maxHeartbeats` in the new files (grep); no line over 120 characters (Python count); no em-dash or en-dash.

## Ledger rows for the coordinator

- Legend/rows: none change status (163 `add_scaled` and 217 `Vec<usize>::clone` stay `yes`). Add to 163's row: second contract `AddScaledFreshT.SpecT` (`Proof/Layout/AddScaledFreshT.lean`, `Table/LayoutT7c4s.addScaledFresh`, open hypotheses `alloc`'s two and `FieldT.ClmulTable`); to `Vec<usize>::clone`'s row: `CloneCap.CloneCapSpecT` (`Table/LayoutT7c4s.cloneUsizeCap`, `alloc`'s two). README `Proof/` bullet: `Layout/AddScaledFreshT.lean`, `Layout/AddScaledFreshT/CloneCap.lean`, `Bus/BusBalT/SideStmt.lean`; `Table/` list: `LayoutT7c4s.lean`.

## Not done

Session 5a (D11 to D14): `SideB2` (`XMem`), `SideB3` (674 to 692 with `NLo`), `SideB4` (692 to 701, `constant`); the finding D11 (`LInv` lacks `NEXT m ≤ NEXT M0`). Left of `SideB`: 701 to 794 and `bloop` (next steps under Session 5a). Session 3 did `SideT1` to `SideT3L` (D8): the body from `LInv k` to `T3Inv` (label 649), `side_t3`. Session 4 did `SideDot` and `SideD` (D9): to `BLInv` (674) or `TlInv` (794); and `SideB1` (D10): 674 to 687 (`BCInv`). Left: the rest of `SideB` (687 to 782; next steps below, the block loop with the inner `add_scaled` loop; the invariant there replaces `BodyK`'s `HKeep` by `Pieces` at a snapshot, as planned in "The body's state"), `SideE` (782/791 to 477/843), `side_ok`. The two small lemmas next to `fsep_add` are done (D6: `low_keep`/`since_add` for `Since`, `totOk_keep` for `TotOk`), and the body's frame invariant (D7).

### Next steps for `SideB` (session 5)

1. `dmem_out` (in a new module, say `SideB2.lean`): `DMem` across a call whose `out` lies in `[top - 176, top - 152)` (the temporary header at `sp + 0x3d0`) or is fresh, from `base_frame` (as `dmem_none` from `base_none`; every range `DMem` reads lies below `top - 184` or below `NEXT`). `constant` and the 725 `add_scaled` (self the constant form) both fit.
2. `foot_of_formIn`: `FormIn lo hi X a f → ∀ b, Cuts.FormFoot X a b → lo ≤ b` (unfold `VecAt`, `ElemsAt`, `TermIn`, `BufIn`, `Region` in `Spec/Layout/Repr.lean`): the constant form's foot lies at or above `Nc` (`NEXT` before `constant`).
3. `b1_2` (687 to 715 or 727): `F = P + 24 owner` as an atom (window: `BusFormsT` at `M` from `DMem`'s `Pieces`, `n > 0`, heap window as `P + 24 n ≤ NEXT ≤ heapEnd`); `[F + 16]` checked against `k` (927, `panic_bounds_check`); `T2[j]` at `t2 + 16 j` (an atom too: `TabOk t2 n2`, `j < cnt ≤ n2`); `sp + 0x100 := [F + 8]` (a `SlotFree` slot? `sp + 0x100` is `top - 896`: `SlotFree` holds, and `FRD`'s second range ends at `top - 896`, so `FRD` is kept); `constant` through `ConstantAlT.specT` with `value := Model.ofLimbsW (RW 64, RW 72)` (`Model.limbs_ofLimbsW`), `SretPre`/`SretWin` at `sp + 0x3d0` (stack window, aligned, owned as at or above the callee's `x2`); its post through `TermAlT.formT_of` (`Windows.heapEnd_le`) and `foot_of_formIn`; then `[B + 16]` (coordinates' count, read through `base_m`), the zip bound. Invariant `CMem Nc` as in "`SideB`'s plan", with the owner stated by its entry word `m.getMem (B + 40)` (`base_m`).
4. The inner loop, 740, 741 to 781, then 782 to 794 (`TlInv`), as in "`SideB`'s plan"; then `SideE` from `TlInv` (794) to 477/843 and `side_ok`.

### `SideB`'s plan (session 4, decoded from `runW7c4s2/t48.txt`; 674 to 687 proved in `SideB1`, D10)

- **Second hypothesis change**: `constant` at 700 must give `FormT` of the constant form at `sp + 0x3d0` (for `add_scaled`'s `PreT` at 725 and 740 and `Form::evaluate`). `ConstantT.specT`'s post (`Constant.Post`, a `FormIn`) does not give alignment; `ConstantAlT.specT` does (`FormAl`), and `TermAlT.formT_of` turns `FormIn` and `FormAl` into `FormT` (it also needs `heapEnd ≤ 0x78000000`, `Windows.heapEnd_le`). `FormIn lo hi` puts every buffer of the form in `[NEXT before, NEXT after)`: the freshness the next point needs. So `side_ok` takes `hcon : Layout.ConstantAlT.specT env p L.constant.idx nC` (Table: `FormT6e`'s instance of `ConstantAlT`, see `git grep ConstantAlT formal/rv64mc/Rv64mc/Table`).
- **Parts** (cut where an address with a symbolic index is computed, executor lesson (1)): B1a 674 to 681 (block `B = RW 24 + 48 j`, an atom with `0x10000000 ≤ B`, `B + 48 ≤ NEXT m`, aligned, from `LayoutT`'s blocks vector `VecT env m (a + 24 + 24 k) 48` at the entry, read at `M` by `base_low`; `owner = [B + 40]`; to 924 `panic_bounds_check` when `owner ≥ [sp + 0xd0]`); B1b 682 to 689 (`F = P + 24 owner`, a piece; `[F + 16]` the owner's `Vec<Form>` length, to 927 when `k ≥` it); B1c 690 to 715/727 (`T2[j]` from `t2 + 16 j`, in the table as `j < cnt ≤ n2`; `sp + 0x100 := [F + 8]`; `constant(sp + 0x3d0, beta)` with `value := Model.ofLimbsW (beta lo, beta hi)`; the coordinates' count `[B + 16]`, the zip bound `x21 = n_c - 1 ≤ W ? W - (n_c - 1) : 0`).
- **Inner loop** (715 to 727, its own `Total.loop` on `n_c - i`): `x22 = W + 1 - i`, `x26 = weights + 8 + 16 i`, `x23 = coords + 16 + 24 i`; `add_scaled(sp + 0x3d0, coords[i].ptr, coords[i].len, weights[i])` through `AddScaledFreshT.SpecT` (not `.weaken`: its `Ghost` keeps the constant form's foot at or above `Nc`, `NEXT` at the `constant` call, by `self_foot`); coordinates' `FormT` from `BlocksF` at the entry (`base_low`); 917 (`panic_bounds_check`) when the weights run out (`x22 = 0`). Invariant `CMem Nc`: `DMem`, `SlT`, `SlL`, `sp + 0x100`, `FormT` of the constant form with `FormFoot ≥ Nc`, every piece below `Nc`, `Nc ≤ NEXT`.
- **740 and after** (727 to 781): `add_scaled(F' = [sp + 0x100] + 24 k, constant's terms, T2[j])` through `AddScaledFreshT`; `PreT`: `FormT F'` from `BusFormsT`, header owned (a piece, below `NEXT`), other's `BufT`/`TermsT` from the constant's `FormT`, apartness (other's buffer `≥ Nc` > every piece); after: `fsep_add` (with `low_keep`'s `hk` from the call's frame) gives `FSep`, `BusFormsT` and the piece bound at the new memory, `totOk_keep` the totals, `since_add` `Since`; `DMem` again. Then 921/913 checks, `padding_weight(point, [B + 24], [B + 32])` (`PaddingWeightOwnT`, the point `OwnSlice` from `PtOk` at `M1` by `OwnSlice.of_bufT`), `E::mul`, `Form::evaluate(constant's terms, tables[owner].padding)` (padding from `LayoutT`'s tables at the entry, `base_low`), `E::mul`; back to 674 with `BLInv (j + 1)` or to 782 (then 782 to 794, `TlInv`). The constant form is leaked (Rust frees it; the binary does not call `dealloc` here, as `alloc` is a bump allocator): check 741 to 781 for a `drop` call before relying on this.

### `side_ok`'s statement (to prove in a new module `BusBalT/SideOk.lean`)

```lean
theorem side_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need nA nR nE nD nC nS nP nM nF nU nG nH nI nB : Nat}
    (hnA : 1152 + nA ≤ need) (hnR : 1152 + nR ≤ need) (hnE : 1152 + nE ≤ need) (hnD : 1152 + nD ≤ need)
    (hnC : 1152 + nC ≤ need) (hnS : 1152 + nS ≤ need) (hnP : 1152 + nP ≤ need) (hnM : 1152 + nM ≤ need)
    (hnF : 1152 + nF ≤ need) (hnU : 1152 + nU ≤ need) (hnG : 1152 + nG ≤ need) (hnH : 1152 + nH ≤ need)
    (hnI : 1152 + nI ≤ need) (hnB : 1152 + nB ≤ need)
    (halloc : AllocSpecT env p L.alloc.idx nA) (hres : ReserveSpecT env 8 16 p L.reserve.idx nR)
    (heq : Multilinear.EqAboveT.specT env p L.eqAbove.idx nE)
    (hdot : HoldsT env p L.dot.idx nD (DotAnyPre env) (fun _ _ _ _ => True) (Stop := AbortStop))  -- D9
    (hcon : Layout.ConstantAlT.specT env p L.constant.idx nC)  -- D9's plan: FormT of the constant form
    (hadd : Layout.AddScaledFreshT.SpecT env p L.addScaled.idx nS)
    (hpw : Multilinear.PaddingWeightOwnT.specT env p L.paddingWeight.idx nP)
    (hmul : Field.EMulT.specT env p L.mul.idx nM) (hev : Layout.FormEvaluateT.specT env p L.form_Evaluate.idx nF)
    (hsum : Field.SumChainT.SumChainSafeT env p L.sumChainIntoIterEIntoIterE.idx nU)
    (hgo : GrowOneSpecT env 8 16 p L.rawVecE_GrowOne.idx nG) (hhe : Aborts env p L.handleError.idx nH)
    (hsf : Aborts env p L.sliceIndexFail.idx nI) (hpb : Aborts env p L.panicBoundsCheck.idx nB) :
    SideLoopT env p i need
```

(namespaces as in the callees' modules; `Link`, `tmpl` from `Rv64mc.Gen.Verifier.Bus.VerifyBusBalance`; check each spec's exact arguments against the `Table` theorems `RuntimeT.alloc`, `AllocT.reserveE`, `MultilinearT6e.eqAbove`, `DotT2.dotOwn`, `LayoutT.constant`, `LayoutT7c4s.addScaledFresh`, `MultilinearT6e.paddingWeightOwn`, `FieldT.eMul`, `FormT7c.formEvaluate`, `FieldSumT.sumChainT`, `AllocT.growOneE`, `RuntimeT.handleError`, `RuntimeT.sliceIndexFail`, `RuntimeT.panicBoundsCheck`; `eq_above` through `EqAboveSafeT.eqAboveSafe`, `add_scaled` at 725 through `AddScaledFreshT.SpecT.weaken`). Proof: `Total.loop (I := rvIsa) (fun j R M => LInv env ret top regs m (3 - j) R M ∧ j ≤ 3)` style, or directly `∀ k, LInv k → ...` by strong induction on `3 - k`, each step the body parts chained; at `k = 2` the exit builds `OInv` (claims at the current memory by `claimsT_keep` from `ClaimsT M0`, `Since` and the `FR` over the claims' header; the point's `VecOk` from `PtOk`; forms and totals from `Pieces`).

### The body's state, decoded from `runW7c4s2/t48.txt` (label = pc / 2)

- Entry (477): `x10 = x9 + 80 k` (side record `S + 80 k`, `S = sp + 0x2d8`); `sp + 0xf8 := 16 k`; `x18 = [rec + 40]` (bus layout `BL = sp + 0x120 + 56 k`, `SideOk`'s fourth conjunct); `x22 = [BL + 16]` (its first vector's length, 3 for sides 0 and 1, from `BL3`; side 2's is 3 too), `x27 = 16 x22`; size check to 886 (`handleError`, impossible but closed by `hstop`). Record loads: `x21 = [rec + 8]` (fingerprints' pointer), `x25 = [rec + 16]` (fingerprints' length), `sp + 0xa8 := [rec + 24]` (blocks' pointer), `x20 = [rec + 32]` (blocks' length), `x19 = [rec + 48]` (weights' pointer), `sp + 0x80 := [rec + 56]` (weights' length), `x26 = [rec + 64]`, `sp + 0xb0 := [rec + 72]` (beta), `x9 = [BL + 8]` (first vector's pointer).
- Table 1 (502 to 547): `alloc(16 n1)` or empty (`x10 = 8`, `x11 = 0`); 930 if `alloc` returns 0 (impossible by `AllocPost`: `x10 ≥ NEXT > 0`); `sp + 0x88 := x21`, `0x100 := x20`, `0x78 := x19`, header `[sp + 0x3d0] := (cap x11, ptr x10, len 0)`, `0x60 := ptr`; `reserve(sp + 0x3d0, n1)` (always the no-grow branch: `n1 ≤ cap - 0`); `sp + 0x58 := ptr`; `sp + 0x50 := n1`; loop 535 to 545 over `j < n1`: `eq_above(x10 = [x9 - 8], x11 = [x9], x12 = [sp + 0xf0] point pointer, x13 = [sp + 0xe8] point length)` (`OwnSlice` from `PtOk` by `OwnSlice.of_bufT`, as `Cl2e`), stores of `(a0, a1)` at `T1 + 16 j`, `+ 8`. Loop registers: `x9 = BLptr + 8 + 16 j`, `x27 = BLptr + 8 + 16 n1`, `x19 = T1 + 8 + 16 j`, `x20`/`x21` the point's length and pointer. Measure `n1 - j`.
- Table 2 (548 to 599): the same from `x21 = [BL + 40]` (second vector's length; 3, 3, 0), `x9 = [BL + 32]`; header at `sp + 0x3d0` again, `0x48 := ptr`; `sp + 0x98 := ptr`, `0x40 := n2`; loop 587 to 597 (`x9`, `x22` end, `x18` store cursor, `x19`/`x20` point). Abort paths 890, 935.
- Table 3 (600 to 648): `n3 = x25` (fingerprints' length, from `SideOk`'s `VecT`: `16 n3 < 2^63`), `sp + 0x90 := x26`, `0x20 := x24`, `0x30 := T1's capacity word` (`x27`, loaded at 555 from `sp + 0x3d0` before it was overwritten), `0x28 := T2's capacity`; `alloc`, header, `0x38 := ptr`, `reserve`; xor loop 640 to 648: loads from the fingerprints' buffer (`[sp + 0x88] + 16 j`, in its `VecT` buffer), stores `beta ^ f` into `T3 + 16 j`. Abort paths 894, 944.
- `dot` (649 to 653): `dot(T1, n1, T3, n3)` (`x12`, `x13` still `T3`, `n3`): `crates/verifier/src/bus.rs` line 220, `known = dot(&framework_selectors, &shifted)`; T1 is `framework_selectors` (the bus layout's first vector, `framework`), T2 `table_selectors` (its second, `tables`), T3 `shifted`. `DotOwnT.PreT` asks no equal lengths: both slices `SliceArgs` (any lists, as `DotSafeT.dotSafe` does), owned (fresh tables, below `NEXT`) and in a window, aligned. Result `(x22, x21)`; `x14 = min(n2, x9 = [sp + 0x100] blocks' length)`; if 0, to 791.
- Block loop 674 to 781 (`x24 = j` blocks done, `x14` count at `sp + 0x88`): block `B = [sp + 0xa8] + 48 j`; owner `[B + 40] < [sp + 0xd0]` (forms' length) else 924; `forms[owner] = [sp + 0xc8] + 24 owner`, `k < len` else 927; `(x27, x25) = T2[j]`; `sp + 0x100 := forms[owner].ptr`; `constant(sp + 0x3d0, x13 = beta lo, x12 = beta hi)`; inner loop 715 to 726 over the block's coordinates (`[B + 16]` of them, the first skipped? read 703 to 716: `x22 = [sp + 0x70] - 1` counts the weights' length plus one, `x21 = min`-like mask; `panic_bounds_check` at 917 when the weights run out): `add_scaled(sp + 0x3d0, coord terms ptr, len, weight)` (`AddScaledT` suffices: self is the constant form, its buffer fresh since `constant`); then `add_scaled(forms[owner].ptr + 24 k, constant's terms (x22, x21), (x27, x25))` at 740 (`AddScaledFreshT`, then `fsep_add`, `low_keep`, `totOk_keep`); table check `[B + 40] < [sp + 0xc0]` else 921; `[B + 24] ≤ [sp + 0xe8]` else 913 (`slice_index_fail`); `padding_weight([sp + 0xf0], [B + 24], [B + 32])`, `E::mul`, `Form::evaluate(constant's terms, tables[owner].padding)` (`[sp + 0xb8] + 80 owner`), `E::mul`; accumulators `x19`, `x18`. Invariant: `BKeep`, `BaseM`, the three tables in `[N1, N2)` (`N1` = `NEXT` at the iteration's start), `Pieces` at a snapshot `Ms` with every piece below `N1` or at or above `N2`, every word of a piece kept since `Ms`, the constant form's buffer (when there) at or above `NEXT` at its `constant` call, above every piece then.
- Tail (782/791 to 842): sum chain struct at `sp + 0x3d0` (T2 `(ptr, ptr + 16 n2)`, T1's capacity word, T1 `(ptr + 16 n1)`, ...: read 794 to 808 against `SumChainSafeT`'s pre); value check `k < [sp + 0xa0]` else 940; `grow_one(sp + 0x280)` when `k = cap` (`GrowOneSpecT`: fresh buffer, old bytes copied, `TotOk` again with `NEXT` higher: the new buffer is above every piece); push at `[sp + 0x68] + 16 k` (`sp + 0x68 := ptr` after `grow_one`), `sp + 0x290 := k + 1`; `x9 := sp + 0x2d8`, `x24 := [sp + 0x20]`; back to 477 with `LInv (k + 1)` (`linv_of`, `lframe_keep`) or, at `k = 2`, 843 with `OInv`.

### Plan (each part a module `BusBalT/Side*.lean`, importing the previous)

1. `SideT1` (477 to 535 or 547): as decoded; ends in the loop invariant at 535. `SideT1L`: the loop 535 to 548 by `Total.loop`.
2. `SideT2`, `SideT2L`: table 2 (548 to 587, 587 to 600).
3. `SideT3`: table 3 and the xor loop (600 to 649).
4. `SideD`: `dot` and the block loop's setup (649 to 674 / 791).
5. `SideB`: the block loop (674 to 782), with the inner `add_scaled` loop (715 to 727) as its own `Total.loop` lemma.
6. `SideE`: the tail (782/791 to 477 / 843).
7. `SideOk`: `side_ok` as above.

## Where to look hardest

- `MonoW`'s use of capacity (not length) matches `Cuts.FormFoot`; `foot_of_post` needs `FormT` at the return (from `AddScaledT.PostT`).
- `CloneCap.usize_total`: the macro is `CloneT`'s with one goal more; the capacity goal is `hc3` on both reachable paths.
- `SideLoopT` against what 48's `total` can supply (it is `bs1_ok`'s hypothesis list).
