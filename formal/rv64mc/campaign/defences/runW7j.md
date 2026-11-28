# Defence: wave 7, run W7j: `main` (7) at the image and `MainSpecT`

Base: `c22c6c7c7` (all twelve parts of `main` merged). Branch `formal/rv64mc-total-main-t12`, worktree `/home/devops/leanEthereum/leanVM-t12`. Head: `7a2ba0ecd`.

## Commits

- `3726642e9` feat(formal): main total at the image (Table.MainT7.main), every part instantiated with its callees' Table theorems
- `3af422afd` feat(formal): MainSpecT at the image (mainSpecT_image) and HaltsSafely image without it (rv64_haltsSafely), over walk's environment facts
- `7a2ba0ecd` docs(formal): main (7) total, 229 of 229; obligations on 7 met; README's MainT parts, MainT7, MainSpecTProof

Steps 1 and 2 are one commit: the module importing every part built at the first attempt with `main` in it. No name clash between the part modules (`S14`, `S28B`, `S64`, `SCp`, `S93`, `SPh`, `SPa`, `SLf`, `SLe`, `SSb`, `SPs`, `SPe`, `SFin`, and through them `S28A`, `S93Keep`, `SPaKeep`, `SSbCall`, `SPsBase`, `SPeKeep`); nothing renamed.

## D1. `Table/MainT7.lean`

Variables: `env`, `hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr`, `hend : env.heapEnd = 0x78000000#64`, and `walk`'s environment facts copied verbatim from `Table/WalkT6.lean` (lines 52 to 125: `hk hc hdata hdk hdb hdc hds hm0 hm1 ha0 ha1 ha2 ha3 hdf hdd hd1 hd2 hd3 hck hfv hin hcd hcc hdiv hfd hfe hnc hopt hw hpr hemb hlc hpi hrhoD hrho hmagic hq hmt hst`).

```lean
theorem main : MainSpecT env (liftProg fns) Idx.Main Needs.Main
```

Proof: `MainT.total env _ _ Main.link Main.tmpl_eq (by decide) hend` with the thirteen parts: `s14` (`BytecodeT7e2.bytecodeNew env hnext hend hk`, `RuntimeT.halt`), `s28` (`RuntimeT7i.inputDigestB`, `AllocT.tryAllocateInRv64 env hnext hend`, `halt`, `RuntimeT.handleError`), `s64`, `sCp` (`halt`), `s93` (`tryAllocateInRv64`, `handleError`), `sPh`, `sPa`, `sLe` (the same with `halt`), `sLf`, `sPs`, `sPe` (none), `sSb` (`inputDigestB`, `CopyUseT.memcpy`), `sFin` (`WalkT6.verifyExecution` with every fact, `halt`). Every stack side condition (`416 + Needs.X ≤ Needs.Main = 35920`, `416 ≤ 35920`) by `decide`. `handleError`'s and `halt`'s `Needs` are `0`, which `sPa`/`sLe` (`Aborts ... 0`) ask exactly. No new environment fact: bytecode's `KeccakTables` is `walk`'s `hk`; `inputDigestB` and `memcpy` have none.

## D2. `Final/MainSpecTProof.lean`

Namespace `Rv64mc`, the concrete `env` of `Final/End.lean`; the same 39 facts as variables, stated at that `env`.

```lean
theorem mainSpecT_image : MainSpecT env (liftProg fns) Start.link.main.idx need
theorem rv64_haltsSafely : HaltsSafely image
```

`mainSpecT_image`: per input, `HoldsT.mono_need (MainT7.main env rfl rfl ... words hlen) (by decide)`. The two allocator facts hold by `rfl` at the concrete `env` (`nextAddr` is defined as `d_NEXT.addr`, `heapEnd` as `0x78000000`); `Start.link.main.idx` is `Idx.Main` definitionally; `Needs.Main ≤ need` by `decide`. `rv64_haltsSafely := rv64_halts_of_main (mainSpecT_image ...)`.

What `MainSpecT` needs that `main`'s contract does not give: nothing. `MainSpecT`'s statement is exactly `Total.total`'s conclusion; only the stack bound differs (`Needs.Main` to `need`), closed by `mono_need`.

Not instantiable: `rv64_safeVerdict` and `rv64_boolVerdict` also take `MainSpec` (the partial contract, `Sound`), which is not proved; `rv64_boolVerdict` takes `MainSpecB` (stop only when `decodeInput words = none`), which `main`'s contract does not give: its `Stop` is `MainStopT` (`a0 = 2` on any input: the allocator out of heap, a panic, as well as malformed input).

## D3. Ledger and README

Row 7 `yes`, `MainT7.main`, open hypotheses `as 42`. Struck with a "Met" note: `Input::digest` at `main`'s two sites (`s28`, `sSb`, via `InputDigestBSpecT`), `walk`'s `PreT` at step 250 (`sFin`), `Bytecode::new` at step 27 (`s14`). Summary recounted: `awk -F'|' '$7 ~ /yes/ {n++; s+=$5} END {print n, s}'` gives `229 20878`; no open hypothesis `53 2234`; every row `229 20878`. A sentence after the summary names `mainSpecT_image` and `rv64_haltsSafely`. README: the `MainT` bullet lists every part module, `MainT7` in the `Table/` list, `MainSpecTProof.lean` in the `Final/` bullet. No new legend entry.

## Evidence

- `campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Table.MainT7`: `Build completed successfully (6922 jobs)` (it rebuilt the stale `WalkT` modules first), `MainT7` 1.6 s, no warning from it.
- `lake build Rv64mc.Final.MainSpecTProof`: `Build completed successfully (6942 jobs)`, no warning; the `#guard_msgs` pins `[propext, Classical.choice, Quot.sound]` of `MainT7.main`, `mainSpecT_image`, `rv64_haltsSafely` pass. A first attempt failed because the binder `hw` (input length) shadowed the fact `hw`; renamed `hlen`.

## Not done

- The environment facts (legend of `notes/total-status.md`) at the concrete `env`: they remain hypotheses of `mainSpecT_image` and `rv64_haltsSafely`.
- `MainSpec` (partial) and `MainSpecB`; hence `SafeVerdict`/`BoolVerdict` stay conditional.
- `Final/EndT.lean`'s docstring still says "Until `MainSpecT` is proved, it is the one hypothesis" (existing `Final/*` files not edited per brief); `campaign/README.md`'s "Where it stands" not updated.

## Where to look hardest

- That the 39 variables in `MainSpecTProof.lean` are the legend's facts at the concrete `env` and nothing else (copied verbatim from `WalkT6`).
