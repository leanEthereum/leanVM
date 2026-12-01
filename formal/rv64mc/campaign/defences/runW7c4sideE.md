# Defence: wave 7, track T3, verify_bus_balance's side loop tail and `side_ok` (run W7c4sideE)

Base: `af1f8483b`. Branch `formal/rv64mc-total-t3b-3se`, worktree `/home/devops/leanEthereum/leanVM-t13`. Head: see the final message.

## Commits

- `7ba5bac59` feat(formal): E::sum over a chain with empty iterators of any pointer (BusBalT.SideESum)
- `6f554ad67` feat(formal): verify_bus_balance's side loop tail, grow_one sealed and the pieces after the push (BusBalT.SideE1)
- `0d1a4ef11` SideE2 (sum chain, values' check), `4215b0c57` SideE3 (value's read, capacity test), `1584d4228` SideE4 (grow_one), `7713ad0ed` XOk threaded through the parts (claims at a whole-heap snapshot)
- `72fccaa70` cherry-pick of the coordinator's `d48b022ee` ("48 cuts: LInv, NEXT at entry below the snapshot"), Cuts, SideD, SideInv only (SideB2, SideB3 are not on this branch; they were dropped from the pick)
- `5aa962919` SideE3, SideE4 on DMem's new conjunct; `bd0a5c5a1` SideE5 (push memory); `e3998392f` SideE6 (`side_e`); `d5b573546`, `6bcbc20c4` SideOk (`side_ok`)

No existing module was edited by this run (Cuts, SideD, SideInv changed only by the cherry-pick).

## Findings against `LInv` (`Cuts.lean`): three facts the tail needs that `LInv` does not carry

The tail (labels 794 to 842) starts from `TlInv` (`SideD.lean`), whose memory facts are `DMem` (with `LInv k` at the iteration's start `M1`, and `Since`, `ClaimsT M0`, `Pieces` at the current memory). None of `LInv`, `DMem`, `TlInv` gives:

- **F1 (the push's frame)**: the push at labels 836/837 stores into the totals' buffer at `[sp + 0x68] + 16 k`. `BaseM` (the function's frame) allows a heap store only at or above `NEXT` at the entry (`base_fresh`, `Mem.fresh`). `TotOk` bounds the buffer below by `W = NEXT M0` only, and nothing relates `NEXT M0` to `NEXT m` (`Since` is `NEXT M0 ≤ NEXT M ∧ HKeep m M0 M`, vacuous if `NEXT M0 < NEXT m`). So a state satisfying `LInv k` with a nonempty totals buffer below `NEXT m` is allowed, and the push would write the caller's heap: `BaseM` after it is unprovable. With no grow (`k < cap`), nothing in the tail re-establishes it.
- **F2 (the claims at the exit)**: `OInv` states `ClaimsT` at the current memory. `LInv` has `ClaimsT M0`, the claims' header kept (`FR`), and `Since`'s `HKeep env m M0 M`: words in `[NEXT m, NEXT M0)` kept. A claim's point buffer (or the claims' buffer) below `NEXT m` is not covered (`BaseM` relates `M` to `m`, but nothing relates `M0` to `m`), so `claimsT_keep` cannot be applied.
- **F3 (the values' bound)**: label 812 tests `k = len(values)` (`Lcond eq x23 x9 940`), not `k ≥ len`: the compiler knows `k ≤ len` inductively. `LInv` has no bound on the values' length (`SlOk` only), so for `k > len` the reads at 819/820 (`values[k]`) are out of the buffer and their window is unprovable.

**Proposed fix** (for the coordinator; it edits existing modules, which this run may not do):

- `Since env m M0 M := (env.next M0).toNat ≤ (env.next M).toNat ∧ (∀ a : Word, a.toNat < (env.next M0).toNat → M.getMem a = M0.getMem a) ∧ (env.next m).toNat ≤ (env.next M0).toNat` (F1: `NEXT m ≤ NEXT M0 ≤ ptr`; F2: `claimsT_keep` from `M0` directly). `since_add`'s interface is unchanged (its `hlow` already covers every word below `NEXT M0`); its proof becomes `⟨by have := hS.1; omega, fun a h => (hlow a h).trans (hS.2.1 a h), hS.2.2⟩`. Every other use of `Since` reads `.1` only (`grep -n "hS0\.\|Since" BusBalT/*.lean`). The part that builds `LInv 0` (not written yet) takes `M0` at a point after the claims are final; words below `NEXT M0` are kept from there because the function writes only fresh blocks and its frame.
- `LInv k` gains `k ≤ (M.getMem (top + 18446744073709550624#64)).toNat` (F3; true at `k = 0`, kept since the check gives `k ≠ len`). This shifts `LInv`'s positional destructurings (`linv_lframe`, `linv_of`, `BodyK.lt`, `dmem_of`, ...); placing it last, inside the `∃ M0` after `TotOk`, changes only those that destructure the existential (`dmem_of`, `linv_of`).

With the fix, `XOk` (below) follows from `TlInv` (`DMem`'s `M0`: F1 from `TotOk` and `NEXT m ≤ NEXT M0`; F2 by `claimsT_keep`; F3 from `LInv k` at `M1`).

**Status after the coordinator's `d48b022ee` (cherry-picked)**: F1 is fixed (`LInv`/`DMem`'s `M0` has `NEXT m ≤ NEXT M0`; `push_mem` uses it, not `XOk`'s first conjunct). F2 and F3 remain. `XOk`'s second conjunct (F2) is `∃ M0', NEXT M0' ≤ NEXT M ∧ (∀ a < NEXT M0', M a = M0' a) ∧ ClaimsT M0' ∧ FR claims' header M0' M ∧ (cap = 0 ∨ NEXT M0' ≤ ptr)`: with `Since`'s keep made whole below `NEXT M0` (or `LInv`'s `∃ M0` stating `∀ a < NEXT m, M0 a = m a`, so that `BaseM M` closes the words below `NEXT m`), it is `DMem`'s `M0`. Its third (F3) needs `k ≤ len(values)` in `LInv k` at `M1`. `XOk`'s first conjunct is now derivable from `DMem` (`TotOk` with `NEXT m ≤ NEXT M0`) and could be dropped.

## D1. `SideESum`: `E::sum` over the chain with empty iterators of any pointer

- **What** (`Rv64mc/Proof/Bus/BusBalT/SideESum.lean`): `IterAny tag q e := e = q ∨ SumChainT.IterOk tag q e`; `SumPreAny` (`SumPreT` with `IterAny`); `SumChainAnyT env p i need := HoldsT env p i need SumPreAny (fun _ _ _ _ => True)`; `sumChainAny (hp : p[i]? = some (tmpl L)) : SumChainAnyT env p i 0`, from `SumChainT`'s `ret_ok`, `second_ok`, with `second_eq` (an empty second iterator: compared, returned) and `loopA_any` (`loopA_ok` calling `second_any`).
- **Why**: label 811 passes the first two tables `(t1, t1, n1, t1 + 16 n1)` and `(t2, t2, cap2, t2 + 16 n2)`. `IterOk` asks the pointer 8-byte aligned even when empty; an empty table's pointer is not tracked (`TabOk` says nothing at `n = 0`; `side_t3`'s and `side_d`'s continuations quantify the tables' pointers), as D9 of `runW7c4side` found for `dot`.
- **`side_ok` takes `hsum : SumChainAnyT env p L.sumChainIntoIterEIntoIterE.idx nU` in place of `SumChainSafeT`.** Table instance: `HoldsT.mono_need (Proof.Bus.BusBalT.sumChainAny Verifier.Field.E.SumChainIntoIterEIntoIterE.tmpl_eq) (by decide)` (as `FieldSumT.sumChainT`).
- **Evidence**: `lake build Rv64mc.Proof.Bus.BusBalT.SideESum` -> `Build completed successfully (4389 jobs).`; axioms pin on `sumChainAny`: `[propext, Classical.choice, Quot.sound]`.

## D2. `SideE1`: memory lemmas of the tail

- `XOk env top m k M1 M`: F1 to F3 as facts (`cap = 0 ∨ NEXT m ≤ ptr` of the totals, `ClaimsT M`, `k ≤ len` at `M1`).
- `ge_sealed`: `GrowOneSpecT env 8 16` sealed at the totals' header (`GePre`: `x2 = sp`, `x10 = top - 512`, `VecT 16`, `BaseM`; `GePost`: `BaseM`, `NEXT` no lower, every word below `NEXT` or in the frame but the header's two words kept, `Grown`, `RawVecT`), from `base_frame`.
- `pieces_grow`, `pieces_push`, `tot_np`: `Pieces` after `grow_one` (fresh buffer above every piece) and after the push (pushed words in the totals' buffer, apart from every piece by `TotOk`; length `k + 1`).
- `iter_tab`: a table by place (`TabOk`) is `IterAny` at `(t, t, t + w <<< 4)`.
- **Evidence**: `lake build Rv64mc.Proof.Bus.BusBalT.SideE1` -> `Build completed successfully (5025 jobs).`; axioms pin on `ge_sealed`.

## D3. `SideE2` to `SideE6`: the tail's parts and `side_e`

- `ea_ok` (`SideE2`, 794 to 819): `St8` (the chain's eight stores at `sp + 0x3d0`), `dmem_st8`, `st8_low`, `next_st8`, `dmem_ge`; the sum chain through `hsum` (its `IterAny` goals by `iter_tab` from `TabOk`; the executor resolves the stores' reads), `dmem_none` across it, `XOk` kept by `xok_keep`; the check at 812 (940, `panic_bounds_check`, closed by `hstop`/`hpb`) and `XOk`'s `k ≤ len` give `k < len`. Ends in `VInv` (pc 1638). Executor note: `omega` inside the post-call context hit `maxRecDepth`; top-level arithmetic lemmas (`ar648`, `lt176`) avoid it.
- `eb_ok` (`SideE3`, 819 to 822/827): the value's address generalized to an atom (`val_at`: `SlOk` at `M1`, `k < len ≤ cap`); `EGInv` (cap = `k`) or `EPInv` (`k < cap` from `TotOk`'s `len = k ≤ cap`).
- `ec_ok` (`SideE4`, 822 to 827): `grow_one` through `ge_sealed`; `dmem_grow` (`pieces_grow`, `base_slot` for the copy at `sp + 0x68`, `since_add`, `xok_keep` with the fresh pointer).
- `ed_ok`, `ee_ok` (`SideE6`, 827 to 836, 836 to 954/1686): `EQInv`, the push address as an atom (`push_at`); `push_mem` (`SideE5`): `base_fresh` twice (the buffer at or above `NEXT M0 ≥ NEXT m`), `base_slot`, `BKeep`, `lframe_keep`, `pieces_push` (`tot_np`), `since_add`, the claims at the current memory by `claimsT_keep` from `XOk`'s snapshot; `linv_of` for `LInv (k + 1)` (`x24` from `SlT`'s `sp + 0x20`), or `OInv` from `LFrame`, `Pieces` and the claims.
- `side_e` (`SideE6`) chains them: `∀ R M, TlInv … k M1 t1 t2 t3 R M → XOk env top m k M1 M → Total … pc 1588`, given `hhead : ∀ R M, LInv (k + 1) R M → Total … 954` and `hexit : ∀ R M, OInv R M → Total … 1686`; callees `hsum : SumChainAnyT`, `hpb : Aborts panicBoundsCheck`, `hgo : GrowOneSpecT env 8 16` at `L.rawVecE_GrowOne`. Axioms pin: `[propext, Classical.choice, Quot.sound]`.

## D4. `SideOk`: `BLoopT` and `side_ok`

```lean
def BLoopT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState},
    (∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩) →
    env.stackLimit.toNat + need ≤ top.toNat → top.toNat % 16 = 0 → Windows env top m → Ctx env top regs m →
    ∀ (k : Nat) (M1 : MachineState) (t1 t2 t3 cnt : Word),
      (∀ R M, TlInv env ret top regs m k M1 t1 t2 t3 R M →
        rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1588, ret, top⟩ :: rest, R, M⟩) →
      ∀ R M, BLInv env ret top regs m k M1 t1 t2 t3 cnt 0 R M →
        rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1348, ret, top⟩ :: rest, R, M⟩

theorem side_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need nA nH nR nE nD nU nB nG : Nat} (hnA : 1152 + nA ≤ need) (hnH : 1152 + nH ≤ need)
    (hnR : 1152 + nR ≤ need) (hnE : 1152 + nE ≤ need) (hnD : 1152 + nD ≤ need) (hnU : 1152 + nU ≤ need)
    (hnB : 1152 + nB ≤ need) (hnG : 1152 + nG ≤ need)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx nA) (hhe : Runtime.Aborts env p L.handleError.idx nH)
    (hrs : Runtime.ReserveT.ReserveSpecT env 8 16 p L.reserve.idx nR)
    (heq : Multilinear.EqAboveT.specT env p L.eqAbove.idx nE)
    (hdot : HoldsT env p L.dot.idx nD (DotAnyPre env) (fun _ _ _ _ => True) (Stop := AbortStop))
    (hsum : SumChainAnyT env p L.sumChainIntoIterEIntoIterE.idx nU)
    (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx nB)
    (hgo : Runtime.GrowOneT.GrowOneSpecT env 8 16 p L.rawVecE_GrowOne.idx nG)
    (hb : BLoopT env p i need)
    (hx : ∀ {ret top : Word} {regs : Reg → Word} {m : MachineState} (k : Nat) (M1 : MachineState)
      (t1 t2 t3 : Word) (R : Reg → Word) (M : MachineState),
      TlInv env ret top regs m k M1 t1 t2 t3 R M → XOk env top m k M1 M) :
    SideLoopT env p i need
```

- Proof: induction on `d = 2 - k`; each step `side_d` with `hloop := hb … (htail)` and `htail := side_e … (hhead := the induction hypothesis, or at `k = 2` absurd from `LInv 3`'s `k < 3`)`.
- The block loop's callees (`constant`, `add_scaled`, `padding_weight`, `E::mul`, `Form::evaluate`, `slice_index_fail`) are not `side_ok`'s hypotheses: they enter through `hb` (the other worker's `bloop`).
- **`hx` is not provable from the current `TlInv`** (F2, F3): it is the open gap, stated as a hypothesis so the rest composes. Once `LInv` carries F2's whole-heap keep (or `M0`'s agreement with `m` below `NEXT m`) and F3's `k ≤ len`, `hx` becomes a lemma (`DMem`'s `M0` and `LInv k` at `M1`), and `side_ok` loses it. No `Table` theorem should be built on `side_ok` before then.

## Not done

- `hx` (F2, F3 above): needs `LInv` changes the coordinator decides (`Cuts.lean`; `since_add` or `dmem_of`/`linv_of` follow).
- `BLoopT`'s proof (the other worker's `bloop`, `leanVM-t9`); its statement here must match theirs (in particular the quantification of `htail` over a fixed `M1 t1 t2 t3`).
- Ledger rows and README bullets: not touched (for the coordinator): new modules `Proof/Bus/BusBalT/SideESum.lean`, `SideE1` to `SideE6`, `SideOk.lean`; a second contract of `E::sum::<Chain>` (`BusBalT.SumChainAnyT`, `sumChainAny`; Table instance `HoldsT.mono_need (Proof.Bus.BusBalT.sumChainAny Verifier.Field.E.SumChainIntoIterEIntoIterE.tmpl_eq) (by decide)`).

## Evidence

- `campaign/scripts/lean-slot.sh --timeout 1800 lake build Rv64mc.Proof.Bus.BusBalT.SideOk Rv64mc.Proof.Bus.BusBalT.SideE2 Rv64mc.Proof.Bus.BusBalT.SideE1` -> `Built Rv64mc.Proof.Bus.BusBalT.SideOk (1.4s)`, `Build completed successfully (5037 jobs).` Each module checks in 2 to 7 s. No `sorry`, no raised `maxHeartbeats`, no line over 120 columns, no em-dash or en-dash in the new files (grep, awk).

## Where to look hardest

- `XOk`'s three conjuncts against F1 to F3: are they the least the tail needs, and would the proposed `LInv` fix give them?
- `BLoopT`'s shape against the block loop worker's `bloop`.
- `SumChainAnyT` (`IterAny`): the empty-iterator path at template labels 3 to 6 and 17 to 20.

## Session 2: `hx` discharged

Head `156f7bee8`. Commits: `ace738ab8` (cherry-pick of the block-loop worker's `40bf7b17a` "48 cuts: LInv, claims below NEXT at entry and the values' length", applied cleanly: `Cuts`, `SideD`, `SideInv`, `SideK`; it touches no `SideB*` or `SideF` module), `156f7bee8` (adaptation, `xok_of`, `side_ok` without `hx`).

- **What**: `xok_of (h : TlInv env ret top regs m k M1 t1 t2 t3 R M) : XOk env top m k M1 M` (`SideE6`). First conjunct from `DMem`'s `TotOk` (`cap = 0 ∨ NEXT M0 ≤ ptr`) and `NEXT m ≤ NEXT M0`; second is `DMem`'s `M0` (`Since`'s `.1` and its widened keep `.2`, `ClaimsT M0`, the header `FR`, `TotOk`'s disjunct); third is `LInv k`'s new conjunct at `M1`. `side_e` no longer takes `XOk` (it applies `xok_of`); `side_ok` lost `hx` (statement edited in place: it is this branch's own, unmerged, no `Table` built on it).
- **Adaptation**: `linv_of` now needs `k + 1 ≤ len` at the push's memory. The check at 812 gives `k < len` at `M1` (in `VInv`), so after it `EGInv`, `EPInv`, `EQInv` carry `XOk env top m (k + 1) M1 M` (`XOk`'s other conjuncts do not mention `k`; `eb_ok` builds it from `XOk k` and `VInv`'s `k < len`). `dmem_grow`, `push_mem` take `XOk` at any index `j` (they use only its first two conjuncts / `xok_keep`, generic). `push_mem` returns one more conjunct: the values' length word (`sp + 0xa0`) at the push's memory equals `M1`'s (`(BKeep M1 M).trans kF`, first region). `ee_ok` passes `hv` by it and `XOk (k + 1)`'s third conjunct.
- **Evidence**: `campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Bus.BusBalT.SideOk` -> `Build completed successfully (5037 jobs).`, no warning from `BusBalT`; axioms pins on `side_e`, `side_ok` unchanged `[propext, Classical.choice, Quot.sound]`. No line over 120 in the modules this session edited (`Cuts.lean:67`, `SideInv.lean:126` are over 120 in the cherry-picked commit, taken verbatim).

`side_ok`'s exact statement now:

```lean
theorem side_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need nA nH nR nE nD nU nB nG : Nat} (hnA : 1152 + nA ≤ need) (hnH : 1152 + nH ≤ need)
    (hnR : 1152 + nR ≤ need) (hnE : 1152 + nE ≤ need) (hnD : 1152 + nD ≤ need) (hnU : 1152 + nU ≤ need)
    (hnB : 1152 + nB ≤ need) (hnG : 1152 + nG ≤ need)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx nA) (hhe : Runtime.Aborts env p L.handleError.idx nH)
    (hrs : Runtime.ReserveT.ReserveSpecT env 8 16 p L.reserve.idx nR)
    (heq : Multilinear.EqAboveT.specT env p L.eqAbove.idx nE)
    (hdot : HoldsT env p L.dot.idx nD (DotAnyPre env) (fun _ _ _ _ => True) (Stop := AbortStop))
    (hsum : SumChainAnyT env p L.sumChainIntoIterEIntoIterE.idx nU)
    (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx nB)
    (hgo : Runtime.GrowOneT.GrowOneSpecT env 8 16 p L.rawVecE_GrowOne.idx nG)
    (hb : BLoopT env p i need) :
    SideLoopT env p i need
```

Remaining open: `hb` (`BLoopT`, the block loop worker's `bloop`). Where to look: `XOk (k + 1)` after the check (a reader may expect `XOk k`; it is deliberate, the next head's `LInv (k + 1)` needs `k + 1 ≤ len`).
