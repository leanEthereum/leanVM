# Defence: wave 7, `main` (7) parts `S28`, `S64`, `SCp` (track t12)

Base: `99ac09182`. Branch `formal/rv64mc-total-main-t12`, worktree `/home/devops/leanEthereum/leanVM-t12`. Head: `33c226e5c`.

## Commits

- `412382fae` feat(formal): main's part S28 (MainT.S28A, MainT.S28B: s28)
- `5e4fb59bb` feat(formal): main's part S64 (MainT.S64: s64, cp_words)
- `33c226e5c` feat(formal): main's part SCp (MainT.SCp: sCp, fr_heap)

Only new modules: `Rv64mc/Proof/MainT/S28A.lean`, `S28B.lean`, `S64.lean`, `SCp.lean`. No existing module, cut or statement changed. README and `notes/total-status.md` not touched (left to the merge, to avoid conflicts with the three parallel workers): the README's `Proof/` bullet should gain `MainT.S28A`, `MainT.S28B`, `MainT.S64`, `MainT.SCp`.

## Exact statements

Each part is exactly its `MPart` type from `Cuts.lean` (`S28`, `S64`, `SCp` unfolded by name in the conclusion).

```lean
theorem s28 (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needD needA needE : Nat} (hnD : 416 + needD ≤ need) (hnA : 416 + needA ≤ need)
    (hnE : 416 + needE ≤ need) (hdig : InputDigestBSpecT env p L.digest.idx needD)
    (hta : TryAllocRv64SpecT env p L.tryAllocateInInVerifierRv64.idx needA)
    (hhalt : Aborts env p L.halt.idx 0) (herr : Aborts env p L.handleError.idx needE) :
    S28 env p i need

theorem s64 (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need : Nat} (hn : 416 ≤ need) (hhalt : Aborts env p L.halt.idx 0) : S64 env p i need

theorem sCp (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need : Nat} (hn : 416 ≤ need) (hhalt : Aborts env p L.halt.idx 0) : SCp env p i need
```

`InputDigestBSpecT` is `Runtime.InputDigestT.InputDigestBSpecT` (instance `Table.RuntimeT7i.inputDigestB`), `TryAllocRv64SpecT` is `Runtime.TryAllocateInT.TryAllocRv64SpecT` (instance `Table.AllocT.tryAllocateInRv64`), the `Aborts` are `Table.RuntimeT.halt` (need `0`, as `S14` takes it) and `Table.RuntimeT.handleError` (need left general, `needE`). All three theorems pin `[propext, Classical.choice, Quot.sound]` by `#guard_msgs in #print axioms`.

## D1. `S28` split at label 47 (`S28A.lean`, `S28B.lean`)

What: `s28a : MPart env p i need 56 I28 [(94, I47), (508, X254)]` and `s28b : MPart env p i need 94 I47 [(128, I64)]`, composed in `s28`. New cut

```lean
def I47 : Inv := fun env ret top regs m R M =>
  R .x2 = sp top ∧ Mem env ret top regs m M ∧ Runtime.InputDigestT.ReaderB env (top + 18446744073709551272#64) M ∧
    BcT env M (sp top) (top + 18446744073709551288#64) ∧ 0x20000000 ≤ (env.next M).toNat
```

Why: `Fr`'s `M0` is the memory once the bytecode is moved; cutting there makes it a memory variable (`M0 := M` in `s28b`), so `Grow M0`, the 64 bytes kept and `BcT … M0` are reflexive or given, and no proof reads through the eight stores after the calls.

`s28a`: the niche branch (`[sp + 0xe8] = -1`) sets `a0 = 1` and jumps to 254: `X254` by `⟨rfl, hM, .inr rfl⟩`. Otherwise `I28`'s second disjunct (the first contradicts the branch) gives `VecT` and `BlocksT` at `sp + 0xe8`; the eight loads and stores move `[sp + 0xe8, sp + 0x128)` to `[sp + 0x58, sp + 0x98)` at the same offsets. `i47_of` builds `I47`: `Mem` and `Grow M X` by `st1` eight times (`mem_slot` = `MemOk.slot` for literal offsets, `Grow.setMem_stack`), the reader's two words and the header's three words read back by `simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]`, `BcT` by `bcT_move` (`WalkT.vecT_move` and `BlocksT.keep` under `Grow`, the blocks read only below `NEXT`), `NEXT >= 0x20000000` from `MCtx`'s `next m = heapStart` and `MemOk.next_le`.

`s28b`: calls go through sealed wrappers (`@[irreducible]` `DigP`, `DigQ`, `TaP`, `TaQ`; `digW`, `taW` convert the contracts), each pre discharged by one lemma: `digP_at` (result `sp + 0x98`, reader `sp + 0x48`: `DigestPre`'s disjointness by `toNat_alignToDword`, its `ptr + 32 <= stackLimit` from `ReaderB`'s `ptr + 8 len <= 0x20000000` and the layout with `heapEnd = 0x78000000`; `InWin` of the result in the stack window), `taP_at` (result `sp + 0xe8`, alignment 8, size `16`). The run stops at pc 102 after `digest`; `dig_ret` gives `Mem`, `Grow`, the frame's words outside `DigestOut` (`[sp + 0x98, sp + 0xb8)` and the two reader words) kept, `NEXT <= heapEnd`; the reader's numeric bounds (`ReaderB` of the callee's post via `DigQ.get`) are put in the context so the executor closes the window of the load `[x9]` at step 54 (it lies in the heap window even when the reader is empty: `ptr <= 0x20000000`). Second run to pc 128 with `taW`, `halt`, `handle_error`. At 128: `ta_ret` (result words `[sp + 0xe8, sp + 0x100)` the only frame words written), `MBuf env M m2 [sp + 0xf8] (16 * x18)` by `mbuf_of_taQ` (cap 0 gives `n = 0`; otherwise `Fresh` relative to the call's memory, whose `NEXT` is at least `M`'s by `Grow`), the reader's slots and the bytecode's 64 bytes kept by `rd` of both calls (`rd2` then `rd1`).

Claims: `I64`'s `x9 = M[sp + 0x48]`, `x8 = M[sp + 0x50]` (loaded before `try_allocate_in`, the slots kept by it), `x8 ≠ 0` (branch 52), `MBuf … (16 * x18)` with `x18` the stream length word read at 54.

## D2. `S64` (`S64.lean`)

No store, `halt` the only call. With `x18 ≠ 0`: `ICp` at 148. Its word equation at entry is `cp_words`: `a + (2^64 - 1) = a + (b <<< 1 ^^^ (2^64 - 1)) + b + b` (`xor_allOnes`, `not_eq_neg_add`, `b <<< 1 = b + b` by `toNat`, then `grind`); so the claim of the session-2 defence ("`ICp`'s word equation at entry") holds as stated. The other numeric conjuncts from `ReaderB` (`x9 >= 0x10000000`, aligned, `x9 + 8 x8 <= 0x20000000`), `x8 ≠ 0`, and `MBuf`'s second disjunct (forced by `x18 ≠ 0`) for `x13 = x20 + 8` without wrap. With `x18 = 0`: `x10 = x12 = x8 - 1`, not zero by branch 92 (else `halt`), `I93` with `x11 = x9 + 8`.

## D3. `SCp` (`SCp.lean`)

`Total.loop` with `Inv k R M := ICp … R M ∧ (R .x15).toNat = k`. In the body: the branches `x12 ≠ 1`, `x12 ≠ 0` give `x12 >= 2` (used in the continuation, not by the executor: both loads are in the heap window since `x11 <= 0x20000000` follows from `x11 + 8 x12 = x9 + 8 x8 <= 0x20000000`). The two stores at `x13 - 8` and `x13` lie in `[x20, x20 + 16 x18)`: `x13 + 16 x15 = x20 + 8 + 16 x18`, `1 <= x15 <= x18`, and `MBuf`'s `next M0 <= x20`, `x20 + 16 x18 <= next M`. `fr_heap` keeps `Fr` across a store in `[next M0, next M)` (`MemOk.fresh`, `ReaderB.of_eq`, `Grow.setMem`, the frame words kept), and returns `NEXT` unchanged and every word at or above `top - 416` kept (for the `x9`/`x8` slot equations). Back edge (`x15 - 1 ≠ 0`): `ICp` with `x12 - 2 = x10 + (x15 - 1) + (x15 - 1)` (`grind` after `rw [hw]`), measure `x15 - 1 < k`. Exit (`x15 - 1 = 0`, so `x15 = 1`, `x10 + 2 = x12` as numbers since `x12 >= 2`): `x10 ≠ 0` by branch 87 gives `I93` with `x11 + 16 + 8 x10 = x11 + 8 x12 <= 0x20000000`; `x10 = 0` goes to `halt`, whose `Windows` side goals (`Static`, `NEXT <= heapEnd` of the stored memory) come from `fr_heap`'s `Mem`.

## Which caller uses which conjunct

- `I47` (new, internal to `S28`): used only by `s28b`: `Mem` for the calls, `ReaderB` for `digP_at`, `BcT` passed to `Fr` unchanged, `NEXT >= 0x20000000` for `Fr`'s last conjunct.
- `DigQ`/`TaQ`: `ReaderB` of the reader after `digest` (the `Fr` at 128 and the load window); `TaQ` for `MBuf` at 128.

## Evidence

- `campaign/scripts/lean-check.sh Rv64mc/Proof/MainT/<f>.lean 600 24` at head, no output but the time: `S28A` `3.76 s, peak 4202956 KB`; `S28B` `4.84 s, peak 4295304 KB`; `S64` `2.94 s, peak 4179356 KB`; `SCp` `5.93 s, peak 4435768 KB`.
- `campaign/scripts/lean-slot.sh --timeout 1800 lake build Rv64mc.Proof.MainT.S28A Rv64mc.Proof.MainT.S28B` then `… Rv64mc.Proof.MainT.S64`, `… Rv64mc.Proof.MainT.SCp Rv64mc.Proof.MainT.S28B`: `Build completed successfully`, no warning from these modules.
- Lines at most 120 characters (checked by Python over the four files), no dashes, no `sorry`; scratch iterations were in the scratchpad, never under `Rv64mc/`.

## Not done

Every other part (`S93`, `SPh`, `SPa`, `SLf`, `SLe`, `SSb`, `SPs`, `SPe`, `SFin`, owned by other workers), `main`'s `Table` theorem and `MainSpecT`. README and ledger rows for the new modules (left to the merge).

## Where to look hardest

- `digP_at`'s `DigestPre` conjuncts: the disjointness of the reader `[sp + 0x48, sp + 0x58)` and the result `[sp + 0x98, sp + 0xb8)`, and `ptr + 32 <= stackLimit` resting on `heapEnd = 0x78000000` (from `MCtx`) and `env.layout`.
- `fr_heap`'s premise `next m <= next M0` (from `MCtx`'s `next m = 0x20000000` and `Fr`'s `0x20000000 <= next M0`): `MemOk.fresh` needs the store at or above the entry's `NEXT`.
- `I47` leaves out the bytecode's other five words (`[sp + 0x70, sp + 0x98)`): `BcT` reads only the vector header; `Fr` asks the 64 bytes kept from `M0`, which is the memory at 47 itself.
