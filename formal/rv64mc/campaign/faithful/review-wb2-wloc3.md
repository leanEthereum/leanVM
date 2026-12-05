# Review of `ec5f2e2e06`: side `2`'s weights in a window and aligned (`wloc`, `sw_loc`)

**Verdict: merge.** No blocking finding. Two low findings (defence wording, a twin gap) and two notes, none of which needs a change before merging.

The committed modules under `Bus/VerifyBusBalance/` (109) are up to date at this commit: `lake build --no-build` over all of them reports "All targets up-to-date", with no `sorry` in the log or the sources. Every proof in the diff has been checked by the kernel.

## 1. The gap is real

- `inWindow a w` (`Rv64mc/EndStatement.lean:111`) allows `[0x10000000, 0x78000000)` or `[0xa0000000, 0xc0000000)`. `memOk` needs it for every access, and `memOkSp1` rejects a misaligned access.
- `WindowsH` (`Rv64mc/CoreH/HoldsT.lean:37`) bounds the heap (`heapEnd_le`, at most `0x78000000`) and the allocator's static (`alloc_ge`, at least `0xa0000000`). `data_ok` constrains only `env.data`'s words.
- `EnvH.layout` (`Rv64mc/CoreH/Env.lean`) gives only `alloc.top <= staticLo <= staticHi <= stackLimit`, so `[staticLo, staticHi)` may lie inside `[0x78000000, 0xa0000000)`. Before this commit the `k = 2` conjunct was `forall M, env.Static M -> EsAt M ptr sw`. That conjunct does not even say that `ptr` lies in `[staticLo, staticHi)`. Take `Static M := M a = 1 /\ M (a + 8) = 0` with `a` in the gap and outside `env.data`: it satisfies `static_frame` and `static_data`, and with `m (sp + 0x118) = a + 8` it satisfies the old `sw_loc`.
- Listing `vbb.ann`: 2993 sets `x19 = m (sp + 0x110)`, which is `|sw| + 1` (2880 to 2882). 2994 sets `x10 = m (sp + 0x118)`. 2995 decrements `x19`, and 2996 exits to `panicBoundsCheck` (3556) when it is zero. 2997 and 2998 load `[x10 - 8]` and `[x10]`, and 2999 advances `x10` by 16. Side `2` has `sw = [1]`, so its first coordinate passes 2996 (`x19 = 1`) and loads `ptr` and `ptr + 8`. A second coordinate panics at 2996 before it loads anything. Side `2` therefore reaches these two loads and no others, and 16 bytes is exactly what it reads. The loop runs when `[x8 + 0x10]` (the coordinate count, 2978 and 2979) is nonzero.

## 2. The form is sufficient, not too strong, and as weak as it can usefully be

- **Sufficient.** `inWindow ptr 16` gives `ptr.toNat + 16 <= 0xc0000000`, so `ptr + 8` does not wrap. Each 8-byte half then lies in the same window, and `ptr % 8 = 0` makes both loads aligned. `x10 - 8 = ptr` is plain bitvector arithmetic.
- **Weakest.** It is equivalent to "each of the two 8-byte loads is in a window and aligned". Two adjacent 8-byte windows cannot straddle the gap, since the second would have to start at `0x78000000` or above and at the same time end at `0x78000000` or below, and `inWindow ptr 8` already rules out a wrap. A length-indexed form (`16 * |sw|`) is the same here, because `sw = [1]`. The fact depends on memory only through the pointer word, which every keep lemma already keeps.
- **Not too strong.** Its only producer, `b31_sinv`, proves it from hypotheses it already had (`hD : DataWords env L.d_c16_4cbbd8ca.addr ...` and `V.win.data_ok`), so the amendment adds no assumption. At the image, `hd16` puts the address at `0xa0000420`, which is in window 2 and 8-aligned.
- **`dwin` (`B31Recs.lean:166` to `173`).** `q0` is word 0 at `addr + 8 * 0`, simplified to `addr`. `q1` is word 1 at `addr + 8`, whose `toNat` is rewritten with `toNat_add_ofNat`, with the side condition taken from `w0`'s bound. `omega` then joins `addr` in some window with `addr + 8` in some window into `addr` and `addr + 16` in one window. The mixed case is infeasible for the reason above. The argument is sound, and the kernel has checked it.

## 3. Every producer and keep lemma carries the fact

- `b31_sinv` (`B31Recs.lean:247`): `rw [v4a0]; exact ⟨dwin.1, dwin.2, d1w⟩`. Here `v4a0` is `m (sp + 0x4a0) = L.d_c16_4cbbd8ca.addr`, from the store at 2786. Record 2's `+48` slot is `0x470 + 48 = 0x4a0`.
- `binv_mk` (`SideSelR5.lean:510`): `rw [i118, BitVec.add_sub_cancel, h.rg.1]; exact hl2 hk2`. `hl2` is record `k`'s whole `k = 2` conjunct, window included, and `i118` is the store of `x8 + 8` at 2879. The proof is unchanged, and only line 495 was rewrapped.
- `recs_keep` (`SideSelR5.lean:94`), `recs_keep2` (`BlkKeep.lean:101`): `rw [wo 48 ..]; exact hl2 hi2` passes the whole conjunct through after rewriting the pointer word. Both are unchanged.
- `recs_keep3` is `recs_keep2` plus `wts_keep`, which takes only the `EsAt` part through `recs_wloc`. `recs_wloc` (`BlkKeep.lean:191`) now projects `.2.2`, and its statement is unchanged. `BfPad.core_keep` (`BfPad.lean:257`) and `wtsKept_sinv` (`SideSelR5.lean:148`) project in the same way. `loopAt_keep` (`BlkKeep.lean:170`): `rw [e118]; exact sl2 hk2` carries the whole conjunct.
- B37 (records `k + 1` on): `SideNext.lean:204` and `SideAcc.lean:83` use `recs_keep3`, and `SideSelR5.lean:193` uses `recs_keep`. Each carries the conjunct, and nothing from 2797 to 3313 writes `sp + 0x4a0`. The only other stores to `[sp + 0x3d0, sp + 0x4c0)` in the listing are record 0's at 2758 and 3427, both outside side 2's slot.

## 4. No other statement changed

- Comparing Cut.lean before and after this commit token by token, ignoring whitespace, leaves three differences: the two new conjuncts and the `RecordAt` docstring. Every other hunk is a pure rewrap (the `loop : LoopAt ...` lines in `BInv`, `BOut`, `AsForm`, `Pw`, `EvCall`).
- The docstring's new "copied into the records at 2758 and 2770" matches the listing: `x18` goes to `sp + 0x400` (record 0) and `x8` to `sp + 0x450` (record 1).
- In the other Lean files only proof bodies changed. No theorem statement and no `Shared/` file is in the diff, and nothing outside `Bus/VerifyBusBalance/` mentions `RecordAt`, `LoopAt` or `sw_loc`. Changed lines are at most 120 characters.

## 5. Mini-sweep: reads through pointers into static data in vbb

These are the only static addresses vbb's body forms (`L.d_*` in `vbb.ann`):

| read | where the window and alignment come from |
| --- | --- |
| 651, `[d_c8_d6dfd6bc]` | `env.data` membership `hdat0` with `data_ok` (`Gkr0.lean:496`) |
| 963, `[d_c8_d07a1b83]` | `hdat` with `data_ok` (`Products.lean:360`, `GkrLoop`) |
| allocator fields through `x26`, `sp + 0x150` (2547, 2965, and so on) | the concrete `0xa0002008` (`allocW env`, `hae`), inside the stack window by `alloc_ge`, `stat_le_stack` |
| `d_c96_2ea9ab91` as `x15` into `sumcheck` (2324, 2328) | read by the callee. B26 (`BsPartD.s2a1`) discharges `SumcheckC`'s `InputOk` through `vbb_nones`: `DataWords` with `data_ok` for words 0 and 11, and `hNB` |
| `d_c16_4cbbd8ca`, stored at 2786, loaded at 2997 and 2998 on side `2` | this amendment's explicit conjunct, produced from `hD` with `data_ok` |
| `d_c24_*`, `d_c34_*` (2533, 3492 on) | panic arguments, which vbb does not read; they go to `panicFmt` and `panicBoundsCheck` |

Records' other fields are stack or heap pointers: record 2's layout pointer is `sp + 0x288`, loaded through `x18` at 2810 and 2812. The only `Static` clauses in Cut.lean are at 1212 and 1300. I found no other gap.

## 6. The twin

`wloc_ok` (`bus_b2_cuts.py:1647`) now requires `in_window(a, 16)` (the same bounds as Lean's `inWindow`, from `contracts.common`) and `a % 8 == 0` for `k = 2`, on both `records` and `sw_loc`. `run_fuzz_b2_cuts_fibonacci.log` passes 31 patches with 0 failures, holding `vbb-sinv` 28 and `vbb-binv` 995 times. `run_fuzz_b2_cuts_mutation_cut-wloc3.log` fails `records` at every cut that carries records (`SInv`, `BInv`, `AsForm`, `Pw`, `EvCall`, `BOut`). It fails `sw_loc` at every cut that carries `LoopAt`, except under `no-blocks-count`, where side 2 has no block loop. That is the expected pattern.

## Findings

**L1 (low). The defence wrongly says `ScCall.pre` restates `SumcheckC`'s precondition.** `wb2-defence.md`, the mini-sweep paragraph of "Side `2`'s weights are readable"; the code is `Cut.lean:1490` to `1492`, label 2328. The defence says "`ScCall.pre`'s pointer into static data (`x15`) is consumed by `SumcheckC`, whose precondition it restates". In fact `ScCall.pre` gives `x15`'s alignment, that it is off the heap, and `OptEAtH`, but not `InputOk` (`ReadOk`, the window), and no Lean proof consumes `ScCall`. B26 proves from `Ss` through the call, and its `InputOk` comes from `vbb_nones` (`hD`, `data_ok`). **Failure scenario.** A later wave makes `ScCall` a proof boundary, for example by splitting B26 at 2328, and trusts the defence. `ScCall` would then have the same gap this commit closes for `wloc`: an `env` whose static data lie in the gap satisfies `ScCall.pre` while `sumcheck` reads outside every window. The fix is to correct the sentence, saying that `ScCall` is a twin checkpoint and that B26 reads the window from `hD`. Optionally, the sentence can record that `ScCall` would need `InputOk` (or `x15 = L.d_c96_2ea9ab91.addr`) if it ever became a boundary. Cut.lean needs no change today.

**L2 (low). No mutation tests the twin's alignment conjunct.** `bus_b2_cuts.py:1653` to `1656`, label `cut-wloc3`. `cut-wloc3` negates only `in_window(a, 16)`, and no mutation drops or negates `a % 8 == 0`. **Failure scenario.** A later edit drops `and a % 8 == 0`, or misplaces it inside the `wloc2` branch only. The fuzz still passes, and the twin no longer mirrors the Lean conjunct field for field. Adding a `cut-wloc4` that requires `a % 8 != 0` would cover it. This is non-blocking, because the Lean conjunct is proved, not fuzzed.

**N1 (note). The defence cites line numbers from before the commit.** "Cut.lean has no other `Static` clause (1211, 1297 only)": at this commit the clauses are at 1212 and 1300.

**N2 (note). `recs_wloc` now drops the window.** It projects the `Static` part and so throws the new fact away (`BlkKeep.lean:191`). This is correct for its callers (`recs_keep3` through `wts_keep`), but a B33 proof that wants the window from a `RecordsAt` must take it from `.2.2 i` directly, not through `recs_wloc`. Worth a word in `recs_wloc`'s docstring at the final golf.
