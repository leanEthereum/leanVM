# Defence: walk's middle from `I524a` to `I661` (run W7g-b)

Base `74b77b5f7`. Branch `formal/rv64mc-total-t6-2b`, worktree `/home/devops/leanEthereum/leanVM-t11`. Head `2b53e028e`. Only new modules (`WalkT/CutsB`, `S6s`, `S7sDefs`, `S7sA`, `S7s`); no existing module edited.

## Commits

- `9bfbc5633` feat(formal): walk's cut I541s, I541 with H5 of the column claims' buffer (WalkT.CutsB)
- `afcbe92b2` feat(formal): walk's part S6 from I524a to I541s (WalkT.S6s: vk_sealedS, s6s)
- `4b38c193b` feat(formal): S7's cuts J559s, J569s and the push from H5 (WalkT.S7sDefs: push_okS)
- `704dfc32b` feat(formal): labels 541 to 585 from I541s (WalkT.S7sA: pa0s, pa1s, pa2s)
- `2b53e028e` feat(formal): walk's part S7 from I541s to I661 (WalkT.S7s: s7s) (also wraps one docstring line of `S7sDefs` to 120 columns)

## Result (exact statements)

```lean
-- CutsB.lean
def I541s : Inv := fun env ret top regs m R M =>
  I541 env ret top regs m R M ∧ M.getMem (top + 18446744073709551336#64) ≠ 0#64 ∧
    H5 env top regs m M (M.getMem (top + 18446744073709551320#64)) (M.getMem (top + 18446744073709551328#64))

-- S6s.lean
theorem s6s (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needB needS needK : Nat} (hnB : 1264 + needB ≤ need) (hnS : 1264 + needS ≤ need)
    (hnK : 1264 + needK ≤ need) (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx needB)
    (hsi : Runtime.Aborts env p L.sliceIndexFail.idx needS)
    (hvk : Keccak.VerifyKeccakT.specT env p L.verifyKeccak.idx needK) :
    Part env p i need 1048 I524a [(1082, I541s), (384, X192)]

-- S7s.lean
theorem s7s (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needG needR needC needB : Nat} (hnG : 1264 + needG ≤ need) (hnR : 1264 + needR ≤ need)
    (hnC : 1264 + needC ≤ need) (hnB : 1264 + needB ≤ need)
    (hgo : Runtime.GrowOneT.GrowOneSpecT env 8 48 p L.rawVecColumnClaim_GrowOne.idx needG)
    (hrs : Whir.RingSwitchT.specT env p L.ringSwitch.idx needR)
    (hcm : HoldsT env p L.committed.idx needC (CmPre env) (fun _ _ _ _ => True) Rv64mc.Spec.Layout.Committed.Out)
    (hbox : Runtime.BoxNewUninitT.BoxNewUninitSpecT env 80 p L.boxNewUninit.idx needB) :
    Part env p i need 1082 I541s [(1322, I661), (384, X192)]
```

`H5` is `S5Defs.H5` (the same form as in `I524a`), `I524a` is `S5J.I524a`, `I541`/`I661`/`X192`/`Part` are `Cuts.lean`'s. Callee hypotheses are exactly `s6`'s and `s7a`'s (same discharges: `hcm` by `cmSafe`, `hgo` by `GrowOnesT`'s column-claim instance, `hrs` by `RingSwitchT.total`, `hbox` by `BoxNewUninitT.total`, `hvk` by `VerifyKeccakT`'s total, `hpb`/`hsi` by the panic chain). Both axiom sets pinned by `#guard_msgs`: `[propext, Classical.choice, Quot.sound]`.

## D1. `I541s` and the `H5` lemmas (`CutsB.lean`)

- What: `I541s` as above; `Rl.of` (`Rl` from four parts with `W5` unfolded), `Rl.trans`, `H5.keep (h : H5 … M c q) (hr : Rl env top M X q.toNat (q.toNat + 48 * c.toNat)) : H5 … X c q`, `H5.reloc` (H5 of any `c' q'` at `X` when `NEXT m ≤ NEXT M ≤ q'`, `NEXT M ≤ NEXT X`, and `X` agrees with `M` below `NEXT M`, at and above `top`, and on `W5`).
- Why: review R1-1 (FreshC unsatisfiable). `H5`'s closure form is satisfiable when the buffer is 48's (it asks only "kept by agreement outside the buffer"), and S5 already ends with it (`I524a`).
- `busForms_congr` was not needed: `H5`'s closure gives `W3` (forms included) directly at every memory `Rl` to the current one outside the buffer, so the push (`push_okS`) gets `LayS`, `W3`, `OpeningsT` from `H5.get` with no piece-wise argument.

## D2. `S6s` (`S6s.lean`)

- Composition with `s6` is impossible: `Part … I524 [(1082, I541), …]` gives `Goes` at 1048 from `Goes` of every `I541` state; the end state is not related to the start, so the extra conjuncts cannot be threaded through. So `s6s` is `s6`'s proof (copied, same executor run) with a strengthened sealed contract.
- `vk_sealedS`: `VkPreS := VkPre ∧ [sp+0x3d8] ≠ 0 ∧ H5 …` and `VkPostS := VkPost ∧ [sp+0x3d8] ≠ 0 ∧ H5 …` (both `@[irreducible]`), proved by `TContract.mono` over the existing `vk_sealed` (reused, not copied): the extra conjuncts come from the call's `Frame`: the callee's `Out` (result `[top-560, top-472)`, sponge `[top-1112, top-784)`, stream word `top-776`) lies in `[top-1264, top-472)` and misses `W5` (`out_nat`, a pure `Nat` lemma proved by substituting `t = u + 1264` to dodge the `omega` recursion bug), so `m'` is `Rl` to `M'` (below `NEXT` by `getMem_below_next`, above by `getMem_above`), the header words at `top-296/-288/-280` are kept, and `H5.keep` applies.

## D3. `S7s` (`S7sDefs.lean`, `S7sA.lean`, `S7s.lean`)

- `J559s`, `J569s`: `J559`, `J569` with `FreshC env top regs m M [sp+0x3d0]` replaced by `H5 env top regs m M [sp+0x3c8] [sp+0x3d0]`; every other conjunct identical. `J585`, `J606`, `J632`, `J634` never mention the separation, so `pb1`, `pb2`, `pb3a`, `pb3b` are reused unchanged.
- `push_okS`: `push_ok` with `hfr : FreshC …` replaced by `hH : H5 … (M [sp+0x3c8]) (M [sp+0x3d0])`; same conclusion. Uses: `H5`'s first conjunct (the count `n < c` so `c ≠ 0`, hence `NEXT m ≤ q`) for `MemOk.fresh` of each of the six stores (walk's frame kept); `H5.get` with `Rl M X q (q + 48c)` (the six stores lie in `[q + 48n, q + 48n + 48) ⊆ [q, q + 48c)`, `NEXT` unchanged) for `LayS`, `W3`, `OpeningsT` at the new memory.
- `pa0s : Part … 1082 I541s [(1118, J559s), (384, X192)]`: `pa0`'s proof; `H5` across the five frame stores (labels 554 to 558, at `top-192..-152`) by `H5.keep (Rl.of …)`, the header words by `rd_ne`.
- `pa1s (hgo …) : Part … 1118 J559s [(1138, J569s), (1170, J585)]`: `pa1`'s proof; across `grow_one`, `H5.reloc` from `GoPost` (`NEXT M ≤ new pointer`, `NEXT` no lower, below `NEXT M` kept, frame words but the header's two kept) and `BaseM`'s `NEXT m ≤ NEXT M`.
- `pa2s : Part … 1138 J569s [(1170, J585)]`: `pa2`'s proof with `push_okS`.
- `s7s`: chains `pb3b`, `pb3a`, `pb2`, `pb1`, `pa2s`, `pa1s`, `pa0s` exactly as `s7a` does.

## Evidence

- `campaign/scripts/lean-slot.sh --timeout 1800 lake build Rv64mc.Proof.WalkT.CutsB Rv64mc.Proof.WalkT.S6s Rv64mc.Proof.WalkT.S7sDefs Rv64mc.Proof.WalkT.S7sA Rv64mc.Proof.WalkT.S7s` -> `Build completed successfully (5221 jobs).`, no warning from these modules (only the pre-existing `IntervalCases` module-system notes of other files).
- File checks (`lean-check.sh`): CutsB 2.4 s, S6s 3.7 s, S7sDefs 3.2 s, S7sA 6.7 s, S7s 2.4 s; peaks about 4.3 GB.
- `grep -n "sorry\|admit\|native_decide\|bv_decide\|maxHeartbeats"` over the five files: none. Lines at most 120 characters (Python, by characters), no em-dashes or en-dashes. `git status` clean.

## Not done / left for integration

- Plugging into `Total`: the chain is now `S5sa` (`I285s -> I524a`, t14) then `s6s` (`I524a -> I541s`) then `s7s` (`I541s -> I661`) then `S8`. A `totalB` variant of `Total.total` (or `totalA`) taking `S5sa`, `s6s`, `s7s` in place of `S5`, `S6`, `S7` is the coordinator's integration (needs `I285s` from `S4`'s side, the t3 worker's `S4s`).
- README `Proof/` bullet and `notes/total-status.md` not updated (row 42 stays `no`, as in earlier walk sessions).

## Where to look hardest

- `out_nat`'s ranges against `VerifyKeccakT.Out` (`Sponge.byteSize = 328`, `stream_offset` giving `top-776`).
- `H5.reloc`'s use in `pa1s`: `GoPost`'s frame clause covers `W5` words (they are at or above `top-1184`, below `top-560`, so neither header word).
