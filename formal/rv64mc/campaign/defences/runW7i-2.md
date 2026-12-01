# Defence: wave 7, `main`'s parts `S93`, `SPh`, `SPe` (run W7i-2)

Base: `99ac09182`. Branch `formal/rv64mc-total-main-t3`, worktree `/home/devops/leanEthereum/leanVM-t3`. Head: `0818fca9e`.

## Commits

- `6d2a5692a` feat(formal): main's part SPe (MainT.SPe), with the keep lemmas (MainT.SPeKeep, MainT.S93Keep)
- `59c06c904` feat(formal): main's part S93 (MainT.S93)
- `0818fca9e` feat(formal): main's part SPh (MainT.SPh)

Only new modules: `Rv64mc/Proof/MainT/{S93Keep,SPeKeep,SPe,S93,SPh}.lean`. No existing module, cut or statement changed; README and ledger not touched (left to the merge, since three other workers edit the same rows).

## Exact statements

Each is exactly its `MPart` type of `Cuts.lean`; every call goes through a callee contract taken as a hypothesis.

```lean
theorem Rv64mc.Proof.MainT.s93 (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needH : Nat} (hnA : 416 + needA ≤ need) (hnH : 416 + needH ≤ need)
    (hta : TryAllocRv64SpecT env p L.tryAllocateInInVerifierRv64.idx needA)
    (hhe : Aborts env p L.handleError.idx needH) : S93 env p i need

theorem Rv64mc.Proof.MainT.sPh (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needH : Nat} (hnA : 416 + needA ≤ need) (hnH : 416 + needH ≤ need)
    (hta : TryAllocRv64SpecT env p L.tryAllocateInInVerifierRv64.idx needA)
    (hhe : Aborts env p L.handleError.idx needH) (hhalt : Aborts env p L.halt.idx 0) : SPh env p i need

theorem Rv64mc.Proof.MainT.sPe (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} (hn : 416 ≤ need) : SPe env p i need
```

`sPe` takes no `L.WF p`: the part makes no call and reads no data, and an unused `hL` is a linter warning. At the binary: `hta := Table.AllocT.tryAllocateInRv64 env hnext hend`, `hhe := Table.RuntimeT.handleError env`, `hhalt := Table.RuntimeT.halt env` (as `S14` takes it), each raised to `need` by the `416 + need_` bounds. Each theorem has a `#guard_msgs in #print axioms` pin: `[propext, Classical.choice, Quot.sound]`.

## D1. The parts' proofs

Each part is one `rv_symT` run from its cut to its end cuts (`S93`: 5 stores and 1 call; `SPh`: 4 stores, 1 call, the halt; `SPe`: 3 heap stores), followed by a lemma that builds the end cut from the final state. The stores and the call's frame are discharged in lemmas whose memory is a variable or an `abbrev` chain (`hdr3`, `st2`), never by unfolding the executor's chain.

- `S93` (93 to 131/237): `K93.fr_reader2` (`Fr` across the reader's two stores, `ReaderB` of the new words by `readerB_of`: pointer `a1 + 8`, words left `a0 - 1`, `a0 ≠ 0` from `I93`, sum `a1 + 8 a0 ≤ 0x20000000`), `K93.fr_call` across `try_allocate_in`, `K93.mbuf_of` (the post on `Ok` gives `MBuf env M0 m1 P (24 ph)`, base `M0` since `NEXT` of the call's memory is at least `M0`'s by `Grow`). `ph = 0`: `s93_i237` (`x9 = 0`, so the outer `MBuf` is `n = 0` and `Done … 0 0` is vacuous; `x8 = sp[0x50]` read back through the call's frame). `ph ≠ 0`: `s93_iph` (six frame stores by `K93.fr_slot`, `PL` read through `simp` on distinct literal offsets, `x8 = 0`, `0 < ph`, `Done … 0` vacuous).
- `SPh` (131 to 168/117): the reader's facts from `Fr`'s `ReaderB` before the run (`hp1..hp3`, for the window of the load `[sp[0x48]]`); after the run, `fr_reader2`, `fr_call`, `Grow M m2` (the two frame stores, then `Grow.frame` with the result slot above `NEXT`), frame reads `m2 = M` below `top - 368`. `sph_core` adds the stores at `sp + 0x38`, `sp + 0x40`. **`Ph`'s `Mh` is `M`, the memory at the phase's entry** (not the memory before the call): `Done env M P ph k` is `IPh`'s own, `Grow M M5`, `next M0 ≤ next M` by `Fr`'s `Grow`, `P + 24 ph ≤ next M` by `PL`. `Mp` is the final memory with `DoneP … 0` vacuous and `Grow.refl`.
  - `n = 0` (`sph_ipe`, `IPe k`): `Ph`'s last conjunct by its `n = 0` disjunct; `Q` is the alignment `8`, never read.
  - `n ≠ 0` (`sph_ipa`, `IPa k 0`): `mbuf_of` with base `M` (the call's memory has the same `NEXT` as `M`: the reader stores are on the stack) gives `next M ≤ Q`, `Q + 56 n ≤ next m2 = next M5`, `Q % 8 = 0`; `x9 = 0`, `0 < n`.
- `SPe` (117 to 131/237): the address is `P + (k <<< 4 + k <<< 3)`; before the run, `hAn : toNat = P + 24 k` (no wrap: `P + 24 ph ≤ next M ≤ heapEnd`) and `P`'s `MBuf` bounds, with which the executor closed all six window and alignment goals itself. After the run, `generalize` names the address `A`, and `ipe_hdr` gives `Fr` (`KPe.fr_heap_store` thrice: above `M0`'s `NEXT` since `next M0 ≤ P`, below the current `NEXT`), `PL` (`KPe.pl_heap_store`), and `Done … (k + 1)` (`KPe.done_succ`: the phases `< k` by `Done.grow` from `Mh` then `Done.store` thrice; phase `k`'s `PathsT` from the stored `Q`, `n` and `DoneP Mp Q n` grown to `M` (`DoneP.grow`, `Q + 56 n ≤ next Mp`) and kept across the three stores by `KPe.doneP_store_below` (each store lies below `P + 24 ph ≤ next Mh ≤ Q`); the second conjunct of `Done` by `P + 24 ph ≤ Q`). `ipe_iph`: `x8 = k + 1` without wrap (`k + 1 ≤ ph < 2^64`), `k + 1 < ph` from the branch's `≠`. `ipe_i237`: `x9 = ph = k + 1` from the branch's `=`, the stream's and outer buffers from `PL` (the reloaded `x18`, `x20` are exactly `PL`'s frame words).

## D2. What the end cuts needed, checked against the coordinator's questions

- **`RdR`'s `x10 = 8 x22`** (not my part, checked as asked): label 188 sets `x10 = x22 <<< 3`; the copy loop 193 to 197 writes only `x11..x14`; the `x22 = 0` exit at 189 jumps to 198 with the same `x10`. `toNat` without wrap: `x22 ≤ x25` (the check at 175) and `x24 + 8 x25 ≤ 0x20000000`. Holds.
- **`IPe` reached with `n = 0`**: proved (`sph_ipe`); `Ph` needs nothing of `Q` then.
- `Fr` suffices for every store and call of the three parts; `PL`, `Ph`, `Done` as stated suffice for `SPe`'s header stores. No cut needed a change.

## D3. Callee preconditions at the calls

`try_allocate_in` (`TryAllocRv64Pre ∧ SretWin`), both calls: `Owned` by its frame disjunct (`sp ≤ sp + 0xe8`), `+24 < 2^64`; alignment `8 ∈ (0, 8]`; size `24` / `56 ∈ (0, 2^63)`; `InWin` by the stack window (`stackLimit ≤ top - 184`, `top - 160 ≤ 0xc0000000`); `top - 184 ≡ 0 mod 8`. All closed by `omega` with `e432`. Its `Out` (`[sp + 0xe8, +24)`) lies in `[top - 184, top - 120)`, which `K93.fr_call` asks: apart from the reader (`top - 344`, `top - 336`), the bytecode (`[top - 328, top - 264)`), the saved slots. `handle_error`, `halt`: `Aborts`, pre `True`.

## Evidence

- `campaign/scripts/lean-check.sh Rv64mc/Proof/MainT/<f>.lean 300 20`, no output but the time: `S93Keep` 2.79 s, `SPeKeep` 3.03 s, `SPe` 4.47 s (4.25 GB), `S93` 4.91 s (4.28 GB), `SPh` 5.09 s (4.36 GB).
- `campaign/scripts/lean-slot.sh --timeout 900 lake build Rv64mc.Proof.MainT.SPh Rv64mc.Proof.MainT.S93 Rv64mc.Proof.MainT.SPe`: `Build completed successfully (5209 jobs)`, no line from `MainT` but `Built` (no warning).
- No `sorry`, `admit`, `native_decide` in the five files; lines at most 120 columns.

## Pitfalls met (for the other parts)

- `rfl` on a goal `Tactic.rf … .x8 = v` where `v` reads a `setMem` chain ran the checker to 21 GB and was killed; `rw [Tactic.rf_get_x8]` closes it at once. Close the register arguments of a cut lemma with `rf_get_x*`, never `rfl`.
- `omega` hits "maximum recursion depth" on `b + 8 ≤ t - 344 ⊢ b + 8 ≤ t - 328` (as the brief warns); state frame bounds additively (`b + 352 ≤ top`).
- After `rv_symT` the callee's hypotheses are numbered by call order on the path: in `SPh` the halt's call comes first, so `try_allocate_in`'s are `hret2_*`, `m2`, `r2`.
- The helper names live in `MainT.K93` and `MainT.KPe` (and the `s93_*`, `sph_*`, `ipe_*` prefixes) to avoid clashes with the other workers' modules when `Total`'s instance imports all parts.

## Not done

Nothing of my three parts. README's `Proof/` bullet and the ledger's row for `main` (7) not updated (shared with the other workers; the merge should add the five modules).

## Where to look hardest

- `sph_ipa`'s choice `Mh := M` (the phase's entry memory) rather than the memory before the call: it relies on the reader's stores being on the stack (same `NEXT`), which `mbuf_of`'s `hB` gets from `fr_reader2`'s `next` equation.
- `KPe.done_succ`'s hypothesis `0x10000000 ≤ Q` (for `PathsT`'s `InWin`), from `next M0 ≥ 0x20000000` through `next M0 ≤ next Mh ≤ Q`.
- `ipe_i237` rewrites `ph` to `k + 1` using the branch equation read in the stored memory; check the reads `hrd` are at stack addresses (`stackLimit ≤ top - 376`).
