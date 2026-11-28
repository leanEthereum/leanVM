# Defence: `walk` (42) and `verify_execution` (214) total (run W7h)

Base `e2a41eb97` (branch `formal/rv64mc-total-t6-2`). Worktree `/home/devops/leanEthereum/leanVM-t3`. Head `f0f1cfb43`, tree clean (but the untracked `.claude/` of the base).

## Commits

- `e844e3fdd` Merge walk's S6s, S7s (`2b53e028e`, branch `formal/rv64mc-total-t6-2b`) into t6-2 (no conflict)
- `789da17c5` feat(formal): walk total from its callees' contracts (WalkT.TotalS: totalP, totalS)
- `89d9192d4` feat(formal): walk at the image (Table.WalkT6.walk)
- `08cc14d49` feat(formal): verify_execution total, a tail call of walk (WalkT.VerifyExecutionT, Table.WalkT6.verifyExecution)
- `f0f1cfb43` docs(formal): walk (42) and verify_execution (214) total in the ledger and the README

## Status

42 and 214 are total, each with a `Table` theorem whose only hypotheses are environment facts, axioms pinned `[propext, Classical.choice, Quot.sound]`. No `sorry`, `admit`, `native_decide`, `bv_decide`, `maxHeartbeats` in the new modules; no em-dash or en-dash; lines at most 120 characters (Python, by characters).

## D1. The chain (`Proof/WalkT/TotalS.lean`)

The cut types match end to end with no adapter:

| part | from | to | exits | theorem |
| --- | --- | --- | --- | --- |
| `S0a` | 28 `I14a` | 46 `I23` | | `s0` |
| `S1` | 46 `I23` | 146 `I73` | 402 `X201` | `s1` |
| `P45` | 146 `I73` | 170 `I85` | 402 | `p45` |
| `S2s` | 170 `I85` | 258 `I129a` | 472 `X236` | `s2s` |
| `P48s` | 258 `I129a` | 276 `I138s` | 472 | `p48s` |
| `S3s` | 276 `I138s` | 504 `I252s` | 384 `X192` | `s3s` |
| `S4s` | 504 `I252s` | 570 `I285s` | 384 | `s4s` |
| `S5sa` | 570 `I285s` | 1048 `I524a` | 384 | `s5sa` |
| (`s6s`) | 1048 `I524a` | 1082 `I541s` | 384 | `s6s` |
| (`s7s`) | 1082 `I541s` | 1322 `I661` | 384 | `s7s` |
| `S8` | 1322 `I661` | 1330 `I665` | 384 | `s8` |
| `S9` | 1330 `I665` | 1382 `I691` | 384 | `s9` |
| `P66` | 1382 `I691` | 1404 `I702` | 1424 `X712` | `p66` |
| `S10` | 1404 `I702` | | 1424 | `s10` |
| `E712`, `E192`, `E236` | 1424, 384, 472 | | 384, 472, 402 | `e712`, `e192`, `e236` |

```lean
theorem totalP (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} (hn : 1264 ≤ need)
    (h0 : S0a env p i need) (h1 : S1 env p i need) (h45 : P45 env p i need) (h2 : S2s env p i need)
    (h48 : P48s env p i need) (h3 : S3s env p i need) (h4 : S4s env p i need) (h5 : S5sa env p i need)
    (h6 : Part env p i need 1048 I524a [(1082, I541s), (384, X192)])
    (h7 : Part env p i need 1082 I541s [(1322, I661), (384, X192)]) (h8 : S8 env p i need) (h9 : S9 env p i need)
    (h66 : P66 env p i need) (h10 : S10 env p i need) (e712 : E712 env p i need) (e192 : E192 env p i need)
    (e236 : E236 env p i need) : specT env p i need

theorem totalS (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need nNew ... nDl : Nat} (hn : 1264 ≤ need) (bX : 1264 + nX ≤ need)  -- 36 bounds
    (hnew : TranscriptNewT.specT env p L.new.idx nNew) (hns : NextScalarsT.specT ..) (hal : AllocSpecT ..)
    (hpb hhe hsf : Aborts ..) (h45 : BuildLayoutT.SpecT ..) (hcp : MemcpySpecT ..) (hfh : DigestFromHalvesT.specT ..)
    (hro : ReadOodT.specT ..) (h48 : BusBalT.specTC ..) (hnc : nConstraintsSpecT ..) (hgb hgc hsa hpw ..)
    (hpf : Aborts ..) (hdot : DotOwnT.specT env p L.dot.idx nDot) (hne : VerifyKeccakT.NeSpecT env p L.dot.idx nDot)
    (hts : TableSumcheckT.specT ..) (hcl : CloneSpecT env 16 ..) (hdr : DoReserveSpecT ..)
    (hhv : HoldsT env p L.halves.idx nHv (HvSafePre env) (fun _ _ _ _ => True) DigestHalves.Out)
    (hcm : HoldsT env p L.committed.idx nCm (CmPre env) (fun _ _ _ _ => True) Committed.Out)
    (hfe : FromElemSpecT ..) (hme : MultilinearEvalKT.specT ..) (hgo : GrowOneSpecT env 8 48 ..)
    (hvk : VerifyKeccakT.specT ..) (hrs : RingSwitchT.specT ..) (hbox : BoxNewUninitSpecT env 80 ..)
    (hext : ExtendDesugaredWT.specW ..) (hgs : GrowOneSpecT env StackClaim.byteAlign StackClaim.byteSize ..)
    (h66 : VerifyStackedOpeningT.specT ..) (hfin : HoldsT env p L.finish.idx nFin (FinPre env) (fun _ _ _ _ => True))
    (hdv : DropSpecT ..) (hdf : DropSliceSpecT env 24 ..) (hdl : DropLayoutT.SpecT ..) : specT env p i need
```

- `totalP` is `totalA`'s proof (same prologue, the same 17 `have`s) with the strengthened parts' types; `totalS` is `totalP` applied to each part theorem with exactly the callee hypotheses that theorem takes (one hypothesis per callee, shared where two parts call the same callee: `next_scalars`, `panic_bounds_check`, `slice_index_fail`, `sample`, `committed`, `grow_one` for column claims).
- **Rename** (the only edit of existing modules): `Total.lean`'s `outs1`/`outs2` are now `goes1`/`goes2` (in `Total.lean`, `S0.lean`). Reason: `S1.lean` defines its own `outs2` (stores into the result keep `Mem`) in the same namespace, so no module could import both `S0` (which imports `Total`) and `S1`: `TotalS`'s first check failed with `environment already contains 'Rv64mc.Proof.WalkT.outs2' from Rv64mc.Proof.WalkT.Total`. Only `Total`, `S0` (and now `TotalS`) import `Total`; no statement of a contract changed. `Total.total` and `totalA` still build and keep their axiom pins.

## D2. `Table/WalkT6.lean`

```lean
variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
variable (hk : HashT.KeccakTables env) (hc : FieldT.ClmulTable env) (hdata ...) ... (hst ...)   -- included
theorem walk : WalkT.specT env (liftProg fns) Idx.Verifier.Walk Needs.Verifier.Walk
theorem verifyExecution :
    WalkT.specT env (liftProg fns) Idx.Verifier.VerifyExecution Needs.Verifier.VerifyExecution
```

Hypotheses, in order (all environment facts, each already in the legend through a callee): `env`'s two; `hk` keccak tables; `hc` clmul table; `build_layout`'s `hdata` (`BuildLayoutT.tables`), `hdk`, `hdb`, `hdc`, `hds`, `hm0`, `hm1`, `ha0`..`ha3`, `hdf`, `hdd`, `hd1`..`hd3`, `hck`, `hfv` (`Vec<Form>` clone bounds, also `verify_bus_balance`'s), `hin`, `hcd` (`CountColumnsData`), `hcc` (`CountColumnsIn`); `hdiv` (`Scaled::new` divisor), `hfd` (from_iter bound, also `verify_keccak`'s `hfo`), `hfe` (`from_elem::<Form>` bound), `hnc` (`N_CONSTRAINTS`), `hopt` (`from_elem::<Option<E>>` bound: `table_sumcheck`, `verify_keccak`, `verify_stacked_opening`), `hw` (`table_sumcheck`'s widths), `hpr` (`ESumProjectT.Tab`), `hemb`, `hlc`, `hpi`, `hrhoD`, `hrho` (`RhoAt`), `hmagic`, `hq` (WHIR query tables), `hmt` (`merkle`'s tables), `hst` (`sample_queries`' tables).

Callee instances: `TranscriptT3.transcriptNew`, `TranscriptT4.nextScalars`, `RuntimeT.alloc`, `RuntimeT.panicBoundsCheck`, `RuntimeT.handleError`, `RuntimeT.sliceIndexFail`, `LayoutT7a7.buildLayout`, `CopyUseT.memcpy`, `DigestT.digestFromHalves`, `TranscriptT4.readOod`, `BusT7c4.verifyBusBalanceC`, `LayoutT.nConstraints`, `TranscriptT.grindingBits`, `TranscriptT3.grindCheck`, `TranscriptT3.sample`, `FieldT2.powers`, `RuntimeT.panicFmt`, `DotT2.dotOwn`, `VerifyKeccakT.neT` at `dot`'s template (with `RuntimeT.assertFailedUsizeUsize`, as `KeccakT7d3` does), `BusT7c2.tableSumcheck`, `VecT.cloneE`, `AllocT.doReserve`, `WalkT.hvSafe` at `halves`' template (need `Needs.Verifier.Hash.Digest.Halves`, with `CopyUseT.digestWords`), `WalkT.cmSafe` at `committed`'s template (`Needs.Verifier.Layout.Layout.Committed`), `VecT2.fromElemE`, `MultilinearT7d.multilinearEvalK`, `AllocT.growOneColumnClaim` (its `ColumnClaim.byteAlign/byteSize` unify with `8 48`), `KeccakT7d3.verifyKeccak`, `WhirT6f.ringSwitch`, `AllocT.boxNewUninit`, `VecT7f.extendStackWeightsW`, `AllocT.growOneStackClaim`, `WhirT7b3.verifyStackedOpening`, `WalkT.finishSafe` at `finish`'s template (`Needs.Verifier.Transcript.Transcript.Finish`), `RuntimeT.dropVecStackClaim`, `VecT.dropVecVecForm`, `VecT6c.dropLayout`. All 37 stack bounds and the two inner ones (`neT`, `hvSafe`) by `decide`.

## D3. `verify_execution` (`Proof/WalkT/VerifyExecutionT.lean`)

```lean
theorem tail_totalS {p : Lprog (Op Reg) Reg} {i need : Nat} {fd : Lfundef (Op Reg) Reg}
    (hp : p[i]? = some fd) {s : Site} {c : Callee} (hb : fd.body = tailBody s c) (hc : c.WF p) (hs : s.WF c)
    {Pre Post Out Stop} (h : HoldsT env p c.idx need Pre Post Out (Stop := Stop))
    (hpre : ∀ regs m, Pre regs m → Pre (updReg regs .x6 s.hi) m)
    (hpost : ∀ regs m r' m', Post (updReg regs .x6 s.hi) m r' m' → Post regs m r' m')
    (hout : ∀ regs m a, Out (updReg regs .x6 s.hi) m a → Out regs m a)
    (hst : ∀ regs m r' m', Stop (updReg regs .x6 s.hi) m r' m' → Stop regs m r' m') :
    HoldsT env p i need Pre Post Out (Stop := Stop)
theorem total (p : Lprog (Op Reg) Reg) (i : Nat) (L : Gen.Verifier.VerifyExecution.Link)
    (hp : p[i]? = some (Gen.Verifier.VerifyExecution.tmpl L)) (hL : L.WF p) {need : Nat}
    (hwalk : specT env p L.walk.idx need) : specT env p i need
```

- Why: `MemsetT.tail_total` fixes `Stop := False` (it discharges the callee's stop by `h.elim`); `walk`'s `Stop` is `AbortStop`. `tail_totalS` is its proof with the stop mapped by `hst` (`AbortStop` reads only `r'`). `Pre` across `updReg .x6` by `Ctx`'s nine fields (defeq: `PreT` reads `x2`, `x10`..`x13`).
- Contract: 214's total contract is `WalkT.specT` itself, as D1 of `runW7f` planned (the tail call passes the registers through). `main` (7) is not yet total: 129's obligation (walk's `PreT` at main's step 250) stays open on 7.

## D4. Ledger and README

- Row 42 `yes` (`WalkT6.walk`, open hypotheses the union above), row 214 `yes` (`WalkT6.verifyExecution`, "as 42"). Summary counts left to the merge.
- Struck (each with "Met:" naming the discharging part): line 31 (48 at label 133: `P48s.pre48`, `specTC`), 35 (`powers`, 42's site `S3s`), 102 (70's drop: `Drops.dropPre`), 103 (45 at 79: `P45`), 104 (`committed` at 402/609: `cmSafe`), 109 (60 at 540: `S6s`), 111 (59: `S5`), 117 (54 at 284: `S4s`), 122 (64 at 664: `specW`, `S8`), 128 (61: `S7s`), 140 (74's `evaluate_basis` claims' `WeightT`: `S8`, `S9`, `P66`), 142 (66 at 697: `P66`), 172 (Owed: 64's elements, `specW`). Appended without striking: 37 (the transcript chain: 42's sites named; other callers not re-audited), 129 (on 7: 214's contract now proved).
- No new legend entry: every hypothesis of `walk` is a callee's, already listed.
- README: the `Proof/WalkT` bullet rewritten (cuts, parts, `totalS`, `VerifyExecutionT`); `WalkT6` added to the `Table/` list.

## Evidence

- After the merge: `campaign/scripts/lean-slot.sh --timeout 3600 lake build <all 60 WalkT modules>` -> `Build completed successfully (5691 jobs).`, 0 warnings from `Rv64mc/Proof/WalkT`.
- `lake build Rv64mc.Proof.WalkT.TotalS` -> `Build completed successfully (5693 jobs).`
- `lake build Rv64mc.Table.WalkT6` (imports `TotalS`, `VerifyExecutionT`) -> `Build completed successfully (6804 jobs).` (first build of this module built the Table modules it imports that the worktree had not built: several minutes once; the module itself 1.5 s); a second `lake build Rv64mc.Table.WalkT6 Rv64mc.Proof.WalkT.TotalS | grep -i "warn\|error" | grep -v IntervalCases` -> empty.
- `#guard_msgs` pins `[propext, Classical.choice, Quot.sound]` on `WalkT.totalS`, `WalkT.VerifyExecutionT.total`, `Table.WalkT6.walk`, `Table.WalkT6.verifyExecution` (the build fails otherwise: it did, with `sorryAx`, while the first draft had two elaboration errors).

## Not done

- Nothing of steps 1 to 5. Not re-audited: the part proofs themselves (earlier runs' defences), and line 37's other callers.
- `walk`'s `Table` theorem carries 39 static-data hypotheses beside `env`'s two; discharging them is the campaign's last step (by evaluation), as for the callees.

## Where to look hardest

- The rename `outs1/outs2 -> goes1/goes2` in `Total.lean`/`S0.lean` (an edit of existing proof modules, no statement change).
- `totalS`'s shared hypotheses: `hdot` and `hne` share `nDot` (both at `L.dot.idx`), so the `Table` theorem instantiates `neT` at `Needs.Verifier.Multilinear.Dot`.
- The struck obligations' "Met" texts against the parts they cite.

## Close-out at the merge (by the coordinator)

Three reviewers (t42a: contract, glue, `Table`; t42b: the prefix parts; t42c: the later parts and the second contracts), all round 1 clean. Fixed in this merge: the ledger's `main` obligation (the proof's facts are established by `main`'s own proof, which builds the `Proof`), an "Owed" entry for walk's and 214's functional contracts, rows 56, 57, 64, 67 naming the second contracts (`hvSafe`, `cmSafe`, `ExtendDesugaredWT`, `finishSafe`), the README naming `ExtendDesugaredWT` and `VecT7f`, `KeepPre.lean`'s docstring (`Agree.below_word`, wrapped), and the wording that `ExtendDesugaredT.PreT` was "unsatisfiable" (t42c R1-1: it is satisfiable for special values; walk cannot discharge it for prover-chosen values). Recorded, not fixed: superseded declarations kept in the library (`Total.total`, `S0.totalA`, `S3.s3`, `S4.s4`, `s6`, `S5s`/`s5s`, `FreshC`/`I541a`/`s7a`, `pa0`..`pa2`, `push_ok`), duplicated keep lemmas (`S4Keep`'s `*_b`, `bcT_keepF`, `cmLay5`, `openings_keep_b`), the stale headers of `Total.lean` and `Cuts.lean`, and two theorems without an axiom pin (`S1.s1`, `CutsA.to285`); a cleanup before the PR leaves draft should delete the superseded declarations.
