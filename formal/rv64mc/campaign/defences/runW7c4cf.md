# Defence: wave 7, track T3, `verify_bus_balance` (48), third contract `specTC` (run W7c4cf)

Base `c54a09f29` (48 total at the image as `specTB`). Worktree `/home/devops/leanEthereum/leanVM-t9`, branch `formal/rv64mc-total-t3b-4`. Head `3a9e28184`.

## Commits (oldest first)

- `8559755ff` feat: `ClaimsC` carried from 266 to 428 (`C2Inv`, `BS1Inv`, `BInv`, `F1Inv`, `F2Inv`'s snapshot)
- `f6b38fabf` feat: `LInv` and `LFrame` carry the claims' pointer bound
- `753a3e621` feat: `OInv` gains `CSep` (`csep_of` in `SideE6`)
- `e9f1c31f0` feat: `FInv` gains `ClaimsFresh` (`ok_cf`, `ok_lo`; error paths from the niche); `FormFoot`, `FPiece` moved from `Cuts.lean` to `Fin.lean`
- `462c712c5` feat: `TotalC.lean` (`PostTC`, `specTC`, `fin_okC`, `totalC`, `totalC'`, `specTC_specTB`) and `Table/BusT7c4.verifyBusBalanceC`
- `e00d22069` docs: ledger row 48, `walk`'s obligation on 48, README
- `3a9e28184` feat: `busForms_congr` (for walk)

No `sorry`, `admit`, axiom, `native_decide`, raised `maxHeartbeats`; no em-dash or en-dash; no new line over 120 columns (the inherited ones at `Cuts.lean` (now line 71) and `SideInv.lean` stay).

## The statements

`Proof/Bus/BusBalT/Fin.lean`:

```lean
def ClaimsFresh (env : Env) (m M : MachineState) (a : Word) : Prop :=
  M.getMem a ≠ 18446744073709551615#64 →
    (vecCap M a).toNat = 0 ∨ ((env.next m).toNat ≤ (vecPtr M a).toNat ∧
      ∀ b, FPiece M (vecPtr M (a + 72#64)) (vecLen M (a + 72#64)).toNat b →
        ¬ InRange (vecPtr M a) (48 * (vecCap M a).toNat) b)
```

`Proof/Bus/BusBalT/TotalC.lean`:

```lean
def PostTC (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostT env regs m r' m' ∧ ClaimsFresh env m m' (regs .x10)
def specTC (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreTB env) (PostTC env) Out (Stop := AbortStop)
```

`Table/BusT7c4.lean`: `theorem verifyBusBalanceC (hd : HashT.KeccakTables env) (hc : FieldT.ClmulTable env) (hdiv ...) (hfd ...) (hfe ...) (hfv ...) : BusBalT.specTC env (liftProg fns) Idx.Verifier.Bus.VerifyBusBalance Needs.Verifier.Bus.VerifyBusBalance` (the same variables `env`, `hnext`, `hend` and the same four `InData` hypotheses as `verifyBusBalance`, word for word), proved by `BusBalT.totalC'` with `verifyBusBalance`'s arguments. Axioms pinned: `[propext, Classical.choice, Quot.sound]`.

## Decisions

### D1. The niche guard in `ClaimsFresh`

- **What**: `ClaimsFresh` holds vacuously when the result's first word is `-1`, like `ResOk`.
- **Why**: on every error path the result's first word (the claims' capacity, `vecCap_eq`) is the niche `-1`, so the brief's "capacity 0, or ..." without the guard is false there (`-1 ≠ 0`, and no buffer). The guard is the same as `ResOk`'s; walk branches on it (label 137) before any use.

### D2. Edit the cuts rather than duplicate the parts

- **What**: the cut definitions are strengthened in place (one commit per family, each building the whole chain), so `specTB`'s proof (`total`, `total'`) is unchanged in text and still builds. `specTC`'s proof `totalC` is `total`'s script with `fin_okC` for `fin_ok`.
- **Why**: a part's statement `(∀ R M, C2 R M → Total …) → ∀ R M, C1 R M → Total …` does not give the same with a conjunct added on both sides (the continuation is contravariant, and `Total` relates nothing across the part), so a beside-copy would have re-run every executor part from 266 to 885 (about 5000 lines duplicated). The edits are small: patterns and the last term of each producer.
- **How the conjunct rides each family**:
  - 266 to 428: `ClaimsT env M CL` became `ClaimsC env m M CL` (`ClaimsT ∧ NEXT m ≤ vecPtr`, defined in `Cuts.lean`) in `C2Inv`, `BInv` (`Cuts`), `BS1Inv` (`Bs1`, so `BS2Inv` too), `F1Inv` (`Fw1`), and at `F2Inv`'s snapshot `M0` (`Fw2`). Every `claimsT_keep hCl` on those invariants became `claimsC_keep hCl` (`Keep.lean`, same arguments: the header range gives the pointer). `kr_mem` (`Fw1`) and `binv_mem` (`Bs2b`) take and give `ClaimsC`. The one producer from a non-`ClaimsC` fact is `pd_ok` (`Cl2d`): `PCInv` already had the bound (`hClf`), read through the stores by `rd2`. `C1Inv` (`Cl1`) already stated it.
  - 477: `LInv` gains `NEXT m ≤ vecPtr M CL` on the current memory, placed just before its `∃ M0` block; `LFrame` gains it as its last conjunct, `lframe_keep` keeps it through `BKeep`'s third range (`[top - 864, top - 512)` holds the claims' pointer word `top - 640`), `linv_lframe`/`linv_of` pass it. `fw3_inv` gives it from `F2Inv`'s `ClaimsC` at `M0`, `FR` over the header and `KR`. Pattern fixes: `dmem_of` (one more `-`), two positional reads of `LFrame`'s former last conjunct (`SideB1:219`, `SideB3:103`, now `.1`).
  - 843: `OInv` gains `CSep env top m M` (`Cuts`): the pointer bound, `∃ W, FSep` of the forms, no piece in the claims' buffer. `ee_ok`'s exit gives it by `csep_of` (`SideE6`): the pointer bound from `LFrame` at the current memory; the apartness from `push_mem`'s snapshot: the claims `ClaimsT` at `M0` (buffer capacity `0` or `Live` at `M0`, so below `NEXT M0`), their header kept since (`FR`, so the same pointer and capacity, `hdr3`), and every piece at or above `NEXT M0` (`Pieces`' `FSep.1`).
  - 69: `FInv` gains `ClaimsFresh env m M (regs .x10)`. The error paths' macro `err_fin` proves it from the niche exactly as `ResOk` (a duplicated bullet). `ok_ok` gives it by `ok_cf` (`Ok.lean`): the result's claims and forms headers are `OInv`'s (read through `OkMem` by `rdr`), the memory below the stack limit is kept (`ok_lo`, the `low_set` chain of `ok_fin` restated), so `fsep_congr` (from `SideK`, now imported by `Ok`) gives `FPiece` alike at `OkMem` and at `M`. `fin_ok` ignores the conjunct; `fin_okC` (`TotalC`) returns it in `PostTC`.
- `FormFoot` and `FPiece` moved verbatim from `Cuts.lean` to `Fin.lean` (same namespace, same names), since `Fin` precedes `Cuts` in the import chain and `FInv` must name them.

### D3. `busForms_congr` (`TotalC`)

- **What**: `BusFormsT env M P n → NEXT M ≤ NEXT M' → (∀ c, FPiece M P n c → M'.getMem c = M.getMem c) → BusFormsT env M' P n ∧ ∀ b, FPiece M' P n b ↔ FPiece M P n b`: `fsep_congr`'s `BusFormsT` half without `FSep` (its proof never used `FSep` for that half; the lines are copied).
- **Why**: walk keeps `BusFormsT` (its `W3`) across its pushes into the claims' buffer, which `ClaimsFresh` puts apart from every piece; without this walk would need `FSep`, which the post does not state.

## Which caller uses which conjunct

- `walk` (42, label 133), its `H5` (`runW7f-d/DEFENCE.md`, F1): `ClaimsFresh`'s right disjunct gives `next m48 ≤ q` (with `next m_walk ≤ next m48` by walk's `BaseM`) for `c = 0 ∨ next m ≤ q`, and, since the `Layout`'s objects and the proof's openings are `Live` at 48's entry (so below `NEXT m48 ≤ q`), the claims' buffer apart from them; the `FPiece` apartness plus `busForms_congr` keeps `W3`'s `BusFormsT` through writes into the buffer. `PostT` as before. The ledger's walk entry now says walk uses `specTC` (`Table/BusT7c4.verifyBusBalanceC`).
- Precondition: `PreTB`, unchanged, so no new call-site obligation.

## Evidence

- After each family: `bld.sh Rv64mc.Table.BusT7c4` (`lake build` through `lean-slot.sh`) -> `Build completed successfully (6064 jobs).`; after `TotalC`: `lake build Rv64mc.Table.BusT7c4 Rv64mc.Proof.Bus.BusBalT.TotalC` -> `Build completed successfully (6066 jobs).` No warning from a `BusBalT` module or `Table/BusT7c4` (only Mathlib's module-system notices on `Field.Reverse`, `ESumBlockT`).
- `lake env lean Rv64mc/Proof/Bus/BusBalT/TotalC.lean`: exit 0, about 6 s, the `#guard_msgs` on `totalC'` passing; `Table/BusT7c4`'s two pins pass.
- `git diff c54a09f29 -U0 -- formal/rv64mc/Rv64mc | grep '^+' | grep -c 'sorry\|admit\|native_decide\|maxHeartbeats\|—\|–'` -> `0`.

## Not done

- walk's own proof (its `S5s`/`S7`) still has to take `specTC` at label 133 and build `H5` from `ClaimsFresh` (and `busForms_congr`), as above. Nothing on 48's side is left.
- The summary counts are left to the merge (no new function: row 48 was already `yes`).

## Where to look hardest

- `ClaimsFresh`'s statement (`Fin.lean`) against what walk's `H5` needs: the pieces are read at the result's `+ 72` header at the return memory, the bound is against `NEXT` at 48's entry.
- `ok_cf`: `fsep_congr`'s agreement hypothesis is discharged from `FSep.1` (pieces below `NEXT M`) and `ok_lo` (below the stack limit).
- The moved `FormFoot`/`FPiece` (`git show e9f1c31f0 -- formal/rv64mc/Rv64mc/Proof/Bus/BusBalT/Cuts.lean formal/rv64mc/Rv64mc/Proof/Bus/BusBalT/Fin.lean`): a move only.
