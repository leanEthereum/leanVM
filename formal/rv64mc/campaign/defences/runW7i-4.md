# Defence: main's parts SSb, SPs, SFin (run W7i-4)

Base `99ac09182`. Branch `formal/rv64mc-total-main-t14`, worktree `/home/devops/leanEthereum/leanVM-t14`. Head `cc53c78f7`.

## Commits

- `8381b0742` feat(formal): main's part SPs, a path's header stored (MainT.SPs, MainT.SPsBase)
- `1c9ddd7da` feat(formal): main's part SSb, one sibling read and copied (MainT.SSb, MainT.SSbCall)
- `cc53c78f7` feat(formal): main's part SFin, the Proof stored and verify_execution (MainT.SFin)

Only new modules: `Proof/MainT/SPsBase.lean`, `SPs.lean`, `SSbCall.lean`, `SSb.lean`, `SFin.lean`. No existing file edited (README and `notes/total-status.md` left to the merge). No cut changed.

## Exact statements (namespace `Rv64mc.Proof.MainT`, `variable {env : Env}`)

```lean
theorem sPs (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) {need : Nat}
    (hn : 416 ≤ need) : SPs env p i need

theorem sSb (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needD needM : Nat} (hnD : 416 + needD ≤ need) (hnM : 416 + needM ≤ need)
    (hdg : InputDigestBSpecT env p L.digest.idx needD) (hcp : MemcpySpecT env p L.memcpy.idx needM) :
    SSb env p i need

theorem sFin (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needV : Nat} (hnV : 416 + needV ≤ need) (hve : WalkT.specT env p L.verifyExecution.idx needV)
    (hhalt : Aborts env p L.halt.idx 0) : SFin env p i need
```

`InputDigestBSpecT` is `Runtime.InputDigestT.InputDigestBSpecT` (instance `Table.RuntimeT7i.inputDigestB`), `MemcpySpecT` is `Runtime.MemcpyT.MemcpySpecT`, `WalkT.specT` at `verify_execution` is `WalkT.VerifyExecutionT.total` of walk's instance. Each pinned `#guard_msgs in #print axioms` to `[propext, Classical.choice, Quot.sound]`.

## D1. SPs (labels 154 to 167)

What: the seven stores at `Q + 56 i` (`Q = s0`, address `s0 + (s1 <<< 6 - s1 <<< 3)`, `addr56`), then `IPa k (i+1)` (`s1 + 1 ≠ s4`) or `IPe k`. Why it holds: `IPs`'s `PA` gives `i < n`, so `Ph`'s last disjunct is the allocated one (`next Mh ≤ Q`, `Q + 56 n ≤ next Mp`, aligned); the header lies in `[Q + 56 i, Q + 56 i + 56)`, above `next Mh` (so `Done`, `Grow Mh`, `Grow M0`, `Fr`, `PL` kept) and past the paths built (so `DoneP … i` kept, `PathT.keep`); the new path `PathT` from `ILe`'s leaf `MBuf` (`SliceKT` at `+8`) and the siblings' `MBuf` (`+32`, `+40`), both in the heap window since `next Mp ≥ next M0 ≥ 0x20000000`. The new `Mp` is the stored memory (`Grow.refl`). `Mem` by `MemOk.st7` (seven `MemOk.fresh`, `next m = 0x20000000 ≤ Q`).
Structure: `ips_next'` is stated over any memory `X` keeping `NEXT` and every word apart from the header, with the four reads `PathT` needs; `ips_next` instantiates it at `st7` (the executor's store chain, an `abbrev`) by `st7_next`, `st7_keep`, `st7_get`. The executor closes every store's window, alignment and no-code side goal from `ea`, `hq1'`, `hq2'`, `hq3`, `hcode` in context.

## D2. SSb (labels 219 to 231)

What: `Input::digest` (step 222) through `sbDgSealed` (pre `SbDgPre`: `sp`, `a0 = sp + 0xe8`, `a1 = sp + 0x48`, the reader `ReaderB`; post `SbDgPost`: `ReaderB` again; `Out = DigestOut`, bounded by `sbDgOut` to the reader's two words and `[sp + 0xe8, sp + 0x108)`); `memcpy` (step 227) through `sbCpSealed` (pre `SbCpPre`: `a0 = s10`, `a1 = sp + 0xe8`, `a2 = 32`; post `True`; `Out = CopyOut`, bounded by `sbCpOut` to `[s10, s10 + 32)` given `s10 % 8 = 0`). Then `ISb k i j` (`s8 - 1 ≠ 0`) or `IPs k i`.
`ISb`'s destination equation checked: entry `s10 + 32 (j+1) = s11 + 32 s3`, so `s11 ≤ s10` and `s10 + 32 ≤ s11 + 32 s3 ≤ next M`; after `s10 += 32`, `s8 -= 1` the equation holds with `j`; `s3 ≥ j + 1 ≥ 1` makes the siblings' `MBuf` the allocated disjunct, so `s10` is aligned and in `[next Mp, next M)`. From `SLe` (`s10 = s11`, `s8 = s3`) it holds trivially.
`DigestPreT` at the call: the slot and the reader in the frame, apart; `ptr + 32 ≤ stackLimit` from `ReaderB`'s `ptr + 8 len ≤ 0x20000000` and `stackLimit ≥ nextAddr + 8 > heapEnd = 0x78000000`. `memcpy`'s `CopyPreT`: destination in the heap window (`ha1`, `ha2`), source `sp + 0xe8` in the stack window (`inWindow_iff`, `stackLimit ≥ 0xa0000008` by `hW.nextAddr_ge`), apart.
After the calls (`isb_next'`, over any two frames with these write bounds): `Mem` by `MemOk.call_at` (digest, frame-only writes) and `MemOk.call` (memcpy, writes in `[next m, next M2)`, the `MayWrite` heap disjunct); `Fr` by `Fr.keepSR` (reader from the post, bytecode bytes and words below `next M0` kept); `PL`, `k`, `ph`, `P` words kept (not in the digest's out, above `sp`); `Grow Mh`, `Grow Mp` by `Grow.ofKeepS` (memcpy writes at `s10 ≥ next Mp`).

## D3. SFin (labels 237 to 253)

What: `halt` (`Aborts`) if `s0 ≠ 0`; the six stores of the `Proof` at `sp + 0xb8 .. 0xe0` (stream cap `s3`, ptr `s4`, len `s2`, openings cap `a1`, `P` from `sp + 0x30`, `ph = s1`); `verify_execution` through `veSealed` (pre `VePre`: `r .x2 = sp ∧ WalkT.Ctx env sp r M`, post `True`, `Out = WalkT.Out`, bounded by `veOut` to `[sp + 0xe8, sp + 0x138)`); `a0 = (M2[sp + 0xe8] + 1) <u 1`, `0` or `1` (`ult_01`); `X254`.
`ctx_of` builds `Ctx`: `wS`/`aS`/`hS` (slot in the stack window, aligned, at or above `sp`); `bc` by `BcT.keepG` from `Fr`'s `BcT M0` with `Grow M0 X` (`Grow M0 M` then the stack stores) and the 64 bytes kept (stores are at `sp + 0xb8` and up, bytecode `sp + 0x58 .. 0x98`); `wI`/`oI` (public input `sp + 0x98`, 32 bytes, stack window, at or above `sp`); `pT`: aligned, in a window, `StreamWin` from the stream's `MBuf env M0 M s4 (16 s2)` (empty, or in the heap window); `pO`: at or above `sp`; `pM`: `OpeningsT` from the outer `MBuf env M0 M P (24 ph)` and `Done env M P ph ph` (`.1` of each, `pathsT_grow` across the stores). `x254_of`: `Mem` by six `MemOk.slot` and `MemOk.call_at` (walk writes only the result, below the saved slots).

## Evidence

- `campaign/scripts/lean-check.sh Rv64mc/Proof/MainT/<f>.lean 300 20`: SPsBase `2.98 s`, SPs `3.80 s`, SSbCall `3.17 s`, SSb `4.11 s`, SFin `4.24 s, peak 4219116 KB`; no output (no warning, axioms pins pass).
- `lake build Rv64mc.Proof.MainT.SFin Rv64mc.Proof.MainT.SSb Rv64mc.Proof.MainT.SPs`: `Build completed successfully (5211 jobs)`, no warning from these modules.

## Decisions worth a second look

- Names: shared helpers carry an `S` suffix (`Fr.keepS`, `Fr.keepSR`, `PL.keepS`, `Grow.ofKeepS`, `MCtx.numsS`, `rdPtrS`, `rdLenS`) and the sealed contracts an `Sb`/`ve` prefix, to avoid clashes with the other workers' modules (t11's `SPaKeep.lean` defines `keep`, `keepR`, `PA.next_le`, `grow_call`; I did not cherry-pick it: my parts were done before its message and use different, non-clashing names). A golf after the merge could unify `Fr.keepS` with t11's `keep`.
- Frame bounds are stated additively (`top ≤ b + 344`, not `top - 344 ≤ b`): omega hit "maximum recursion depth" on `t - c1 ≤ a ⊢ t - c2 ≤ a` (lesson of batch 1), seen here in `isb_next'`.
- `SFin`'s reads of the stored `Proof` go through `st6P_get`, proved once over variables; rewriting them in place inside `ctx_of` made its kernel check take 68 s and 21 GB.
- `sPs` takes no `hL` (no calls).

## Not done

Nothing of the three parts. Not mine: README `Proof/` bullet and ledger row text for these modules (left to the merge, since the brief forbids editing existing files).

## Where to look hardest

- `isb_next'`'s `hd1` (digest's writes) is derived from `DigestOut` with `alignToDword (sp + 0xe8) = sp + 0xe8` (`top % 16 = 0`); and the counter's `toNat` (`s8 + (2^64 - 1)` is `j` from `s8 = j + 1`).
- `ctx_of`'s `OpeningsT`: `ph = 0` takes the empty disjunct regardless of `P`.
