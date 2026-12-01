# Defence: wave 7, track T6, run W7i: `main` (7) toward `MainSpecT`

Base: `f0f1cfb43` (walk (42) and `verify_execution` (214) total). Branch `formal/rv64mc-total-t6-3`, worktree `/home/devops/leanEthereum/leanVM-t12`. Head: `26081ee1b`.

## Commits

- `ce2b21ca5` feat(formal): Input::digest's second total contract with a bounded reader (InputDigestT.totalB, Table.RuntimeT7i.inputDigestB)
- `a13a20b5a` feat(formal): main's proof base and first cuts (MainT.Base, MainT.Cuts)
- `26081ee1b` docs(formal): README, ledger (obligation on 5's post), `campaign/wip/Rv64mc/Proof/MainT/S14.lean`

## Status

`main` is **not total** in this run. Done: the second contract of `Input::digest` (5) with a bounded reader (`InputDigestBT`, `Table/RuntimeT7i.inputDigestB`), and the base of `main`'s proof (`Proof/MainT/Base.lean`: the relations and keep lemmas the cuts carry). The cuts and parts below are the plan; none of the parts is proved yet.

## D1. Finding against `Input::digest`'s total contract (5)

`InputDigestT.DigestPostT` is only `ReaderT` of the reader, which says nothing of the reader's pointer once its slice is empty. `DigestPre` (the partial pre, part of `DigestPreT`) asks `ptr + 32 <= stackLimit` at every call. `main` calls `digest` in the siblings loop (template step 222) repeatedly; after one call that empties the slice, the next call's `DigestPre` cannot be shown from 5's post. So 5's contract is too weak for its caller. Fix: a second contract beside it, `InputDigestT.InputDigestBSpecT` (`Proof/Runtime/InputDigestBT.lean`): pre `DigestPreT ∧ ReaderB`, post `ReaderB`, where `ReaderB` adds to `ReaderT` the pointer at or above `0x10000000`, 8-aligned, and `ptr + 8 len <= 0x20000000` (the input lies below the heap's start; `main`'s reader is over at most `inputCapacity = 2^25` words at `0x10000000`). Proved over the template (`totalB`, `total`'s proof carrying `ReaderB`, `ReaderB.next` across each `Input::word`). Table: `Table.RuntimeT7i.inputDigestB`.

## D2. `main`'s contract

Exactly `MainSpecT`'s: `HoldsT env p i need (MainPre env words) MainPostT (Stop := MainStopT)` for every `words` shorter than `maxInputWords`; `MainStopT` is `AbortStop` by definition (`r' .x10 = 2`), so every callee's `AbortStop` is `main`'s stop unchanged; `Out` is the default `False`: `main` writes only its frame and the buffers it allocates (both in `Frame`'s `MayWrite`). The `Table` theorem's stack is `Needs.Main = 35920`, raised to `Final`'s `need` by `HoldsT.mono_need`.

## D3. The plan: cuts (template label `L`, pc `2 L`), frame `sp = top - 416`

Frame slots: `0x08` outer capacity, `0x10` stream pointer, `0x18` stream capacity, `0x20` stream length, `0x28` phases, `0x30` outer pointer `P`, `0x38` paths capacity, `0x40` phase index, `0x48/0x50` the reader (pointer, words left), `0x58..0x98` the `Bytecode` (moved from the result slot at steps 31 to 46), `0x98..0xb8` the public input, `0xb8..0xe8` the `Proof` (steps 238 to 244), `0xe8` the callees' result slot (`verify_execution`'s 80 bytes up to the saved slots at `0x138`).

Every cut carries: `R .x2 = sp`, `Mem` (`SavedT.MemOk` with `Out = False`, the 13 saved slots at `top - 8 .. top - 104`, `WalkT.offs`), `ReaderB` of the reader at `sp + 0x48` (except inside the two inline read loops, where the reader is in registers), and from L47 on `∃ M0, BcT env M0 sp (sp + 0x58) ∧ Grow M0 M ∧` the bytecode's 64 bytes as in `M0`; every buffer `main` allocates is `MBuf env M0 M p n` (at or above `M0`'s `NEXT`), so every heap store `main` makes keeps `Grow M0`.

Cuts and parts:
- `top` level: `rv_autoT` to L14 (prologue).
- `S14`: L14 to `I28` (after `Bytecode::new`, step 27; pre from the input: `INPUT + 8`, `WordsAt` of the memory's own words, `Live` below `NEXT = 0x20000000`); halt at 277.
- `S28`: `I28` to `X254` (result `-1`: `a0 = 1`, step 89) or `I64` (bytecode moved, `digest` at 50 into `sp + 0x98`, stream buffer by `try_allocate_in` at 60; error 279).
- `S64`: `I64` through the stream copy loop (74 to 85, `Total.loop` on words left) and the outer `try_allocate_in` (103; error 283) to `I237` (no phases) or `IPh 0`.
- Phase loop `IPh k` (L131): `Done env M P ph k` (phases `< k` built, each `PathsT`, its paths after the `ph` headers); body `SPh` (paths `try_allocate_in` at 144, error 284) to `IPe k` (no paths) or `IPa k 0`.
- Path loop `IPa k i` (L168): `∃ Mh, Done Mh ∧ Grow Mh M ∧ next Mh <= Q`, `∃ Mp, DoneP Mp Q i ∧ Grow Mp M ∧ Q + 56 n <= next Mp`; body `SPa` (leaf `try_allocate_in` 182, leaf copy loop 193 to 197, siblings `try_allocate_in` 211; errors 269, 273, halts 277) to `IPs k i` (no siblings) or `ISb k i j`.
- Siblings loop `ISb` (L219): `digest` (222, `inputDigestB`) into `sp + 0xe8`, `memcpy` (227) of its 32 bytes to the siblings buffer; to `ISb (j+1)` or `IPs`.
- `SPs`: `IPs k i` (L154): the path's seven words stored at `Q + 56 i` (`DoneP.store`, `pathT` of the new path from the leaf's and siblings' `MBuf`), to `IPa k (i+1)` or `IPe k`.
- `SPe`: `IPe k` (L117): the phase's header stored at `P + 24 k` (`Done.store`), to `IPh (k+1)` or `I232`.
- `SFin`: `I232`/`I237` (the input exhausted, else halt), the `Proof` stored, `verify_execution` (250) with `WalkT.Ctx` (`BcT` by `BcT.keepG` from `M0`, `ProofT` from the stream's `MBuf`, `OpeningsT` from `Done … ph ph`, the public input in `main`'s frame, `OffStack` by `sp <= sp + 0x98`), then `a0 = (tag + 1) <u 1 ∈ {0, 1}` and the epilogue `X254`.

Each loop is an induction on the measure (phases left, paths left, digests left, words left) over `Goes`-style statements, as `WalkT.S5O`.

## Evidence

- `lake build Rv64mc.Proof.Runtime.InputDigestBT Rv64mc.Table.RuntimeT7i Rv64mc.Proof.MainT.Base Rv64mc.Proof.MainT.Cuts`: all built, no warning from these modules.

- `campaign/scripts/lean-check.sh Rv64mc/Proof/MainT/Base.lean 1800 24`: `time 3.51 s`, no output (clean).
- `InputDigestBT.lean`, `RuntimeT7i.lean`: checked clean by lean-check.sh (subagent); built with `lake build` before the commit.

## D4. Part `S14` (in `campaign/wip/`)

The executor steps labels 14 to 27 with `Bytecode::new` through `newEx` (its `∀ ws` contract as one with `∃ ws` in the pre) and `halt`'s `Aborts`, leaving two goals. `Bytecode::new`'s pre closes (`newPre`: `ws` the memory's own words, `wordsAt_self`; `Live` from `NEXT = 0x20000000` and `n <= len - 1 <= 2^25 - 1`). The continuation into `I28` elaborates but the kernel reports deep recursion (130 s, 26 GB) once the reader's two slots are read back after the call (bisected to `hq0`/`hl0`; with them `sorry`ed the file checks in under 4 s). See `campaign/wip/README.md` for the suspects and the next step (seal the reader's stores as an `@[irreducible]` memory).

Evidence: `campaign/scripts/lean-check.sh <scratch>/S14.lean 500 30`: `(kernel) deep recursion detected`, `time 131.70 s, peak 26296592 KB`; with `hq`/`hl` and their reads `sorry`: `time 3.71 s`.

## Not done

Every part `S14` to `SFin`, the cut definitions, `main`'s `total`, its `Table` theorem (`Table/MainT7.lean`) and the `MainSpecT` theorem. Obligations on `main` in `notes/total-status.md` (rows naming 7) are not discharged.

## Where to look hardest

- `ReaderB`'s bound `<= 0x20000000`: it holds of `main`'s reader by `MainPre` (`words.length <= inputCapacity`); check it is what `DigestPre`'s `ptr + 32 <= stackLimit` needs (`stackLimit >= heapEnd + 8 > 0x20000000 + 32`).
- `Grow`'s use for the bytecode: `BcT.keepG` needs the 64 bytes kept and the words below `M0`'s `NEXT`; the blocks `Bytecode::new` allocated are below it.

# Session 2 (run W7j)

Base: `26081ee1b` merged with `54e387381` (`10a215a00`, README and ledger conflicts resolved by `resolve.py` then `merge3.py`, no conflict left). Branch `formal/rv64mc-total-t6-3`, worktree `/home/devops/leanEthereum/leanVM-t12`.

## Commits

- `10a215a00` Merge commit '54e387381'
- `c57a8d095` feat(formal): main's remaining cuts and parts stated, main total from its parts (MainT.Cuts, MainT.Exit, MainT.Total)
- `cd666aa7b` feat(formal): main's part S14 (MainT.S14), moved from `campaign/wip/`, wip entry removed
- `99ac09182` docs(formal): README and ledger

## D5. The cuts (`Proof/MainT/Cuts.lean`), exact definitions

Frame word `sp + o` is `top + (18446744073709551200 + o)`: `0x10` 216, `0x20` 232, `0x28` 240 (`ph`), `0x30` 248 (`P`), `0x40` 264 (`k`), `0x48` 272 (reader pointer), `0x50` 280 (words left), `0x58` 288 (`Bytecode`), `0xe8` 432, `0xf8` 448.

```lean
def Fr (env : Env) (ret top : Word) (regs : Reg → Word) (m M0 : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  R .x2 = sp top ∧ Mem env ret top regs m M ∧ Runtime.InputDigestT.ReaderB env (top + 18446744073709551272#64) M ∧
    BcT env M0 (sp top) (top + 18446744073709551288#64) ∧ Grow env M0 M ∧
    (∀ b : Word, (top + 18446744073709551288#64).toNat ≤ b.toNat →
      b.toNat < (top + 18446744073709551288#64).toNat + 64 → M.getMem b = M0.getMem b) ∧
    0x20000000 ≤ (env.next M0).toNat

/-- **The phase loop's frame words**: the stream's buffer (pointer `sp + 0x10`, length `sp + 0x20`, 16-byte elements)
    and the outer buffer `P` (`sp + 0x30`, `ph` 24-byte headers, `ph` at `sp + 0x28`) allocated after `M0`. -/
def PL (env : Env) (top : Word) (M0 M : MachineState) : Prop :=
  MBuf env M0 M (M.getMem (top + 18446744073709551216#64)) (16 * (M.getMem (top + 18446744073709551232#64)).toNat) ∧
    MBuf env M0 M (M.getMem (top + 18446744073709551248#64)) (24 * (M.getMem (top + 18446744073709551240#64)).toNat)

/-- **Phase `k`'s state while its paths are built**: the phases `< k` built in `Mh` (`Done`), every word below `Mh`'s
    `NEXT` kept since, `P`'s `ph` headers below it, `M0`'s `NEXT` not above it; the first `i` of the `n` paths at `Q`
    built in `Mp` (`DoneP`), every word below `Mp`'s `NEXT` kept since; unless `n = 0`, `Q` allocated after `Mh`, its
    `56 n` bytes below `Mp`'s `NEXT`, 8-byte aligned. -/
def Ph (env : Env) (M0 Mh Mp M : MachineState) (P Q : Word) (ph k n i : Nat) : Prop :=
  Done env Mh P ph k ∧ Grow env Mh M ∧ (env.next M0).toNat ≤ (env.next Mh).toNat ∧
    P.toNat + 24 * ph ≤ (env.next Mh).toNat ∧ DoneP env Mp Q i ∧ Grow env Mp M ∧
    (n = 0 ∨ ((env.next Mh).toNat ≤ Q.toNat ∧ Q.toNat + 56 * n ≤ (env.next Mp).toNat ∧ Q.toNat % 8 = 0))

/-- **Inside the path loop** at path `i` of phase `k`: `PL`, `k` at `sp + 0x40` below `ph`, `i` in `s1` below the
    paths' count `n` in `s4`, `Ph` with `Q` in `s0`. -/
def PA (env : Env) (top : Word) (M0 Mh Mp : MachineState) (k i : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  PL env top M0 M ∧ (M.getMem (top + 18446744073709551264#64)).toNat = k ∧
    k < (M.getMem (top + 18446744073709551240#64)).toNat ∧ (R .x9).toNat = i ∧ i < (R .x20).toNat ∧
    Ph env M0 Mh Mp M (M.getMem (top + 18446744073709551248#64)) (R .x8)
      (M.getMem (top + 18446744073709551240#64)).toNat k (R .x20).toNat i

/-- **The reader in registers** after a path's leaf was read: from `s8` (8-byte aligned, in the input), `s9` words
    left, at least the leaf's length `s6`; `a0` is `8 s6`. -/
def RdR (R : Reg → Word) : Prop :=
  0x10000000 ≤ (R .x24).toNat ∧ (R .x24).toNat % 8 = 0 ∧ (R .x24).toNat + 8 * (R .x25).toNat ≤ 0x20000000 ∧
    (R .x22).toNat ≤ (R .x25).toNat ∧ (R .x10).toNat = 8 * (R .x22).toNat


/-- Label 64 (pc 128), the stream's buffer allocated: `Fr`; the reader's pointer and words left (at least one) in `s1`
    and `s0`; the buffer's pointer at `sp + 0xf8`, of `s2` 16-byte elements, allocated after `M0`. -/
def I64 : Inv := fun env ret top regs m R M =>
  ∃ M0, Fr env ret top regs m M0 R M ∧ R .x9 = M.getMem (top + 18446744073709551272#64) ∧
    R .x8 = M.getMem (top + 18446744073709551280#64) ∧ R .x8 ≠ 0 ∧
    MBuf env M0 M (M.getMem (top + 18446744073709551448#64)) (16 * (R .x18).toNat)

/-- Label 74 (pc 148), the stream's copy loop's head: as `I64`, the buffer at `s4`; `a5` elements left (not none, at
    most `s2`), the source `a1` and the words left `a2` as the reader's, the destination `a3` past the elements copied;
    `a0` the words left after the loop (`a2 = a0 + 2 a5`), `a4 = 1`. -/
def ICp : Inv := fun env ret top regs m R M =>
  ∃ M0, Fr env ret top regs m M0 R M ∧ R .x9 = M.getMem (top + 18446744073709551272#64) ∧
    R .x8 = M.getMem (top + 18446744073709551280#64) ∧ MBuf env M0 M (R .x20) (16 * (R .x18).toNat) ∧
    R .x14 = 1#64 ∧ R .x12 = R .x10 + R .x15 + R .x15 ∧ R .x15 ≠ 0 ∧ (R .x15).toNat ≤ (R .x18).toNat ∧
    (R .x11).toNat + 8 * (R .x12).toNat = (R .x9).toNat + 8 * (R .x8).toNat ∧ (R .x9).toNat ≤ (R .x11).toNat ∧
    (R .x11).toNat % 8 = 0 ∧ (R .x13).toNat + 16 * (R .x15).toNat = (R .x20).toNat + 8 + 16 * (R .x18).toNat

/-- Label 93 (pc 186), the stream read: `Fr`, the buffer (`s4`, `s2` elements) allocated after `M0`; the reader in
    registers, from `a1` (in the input, 8-byte aligned), `a0` words left, not none. -/
def I93 : Inv := fun env ret top regs m R M =>
  ∃ M0, Fr env ret top regs m M0 R M ∧ MBuf env M0 M (R .x20) (16 * (R .x18).toNat) ∧ R .x10 ≠ 0 ∧
    0x10000000 ≤ (R .x11).toNat ∧ (R .x11).toNat % 8 = 0 ∧ (R .x11).toNat + 8 * (R .x10).toNat ≤ 0x20000000

/-- Label 131 (pc 262), the phase loop's head at phase `k`: `Fr`, `PL`, `k` in `s0` below `ph`, the phases `< k`
    built. -/
def IPh (k : Nat) : Inv := fun env ret top regs m R M =>
  ∃ M0, Fr env ret top regs m M0 R M ∧ PL env top M0 M ∧ (R .x8).toNat = k ∧
    k < (M.getMem (top + 18446744073709551240#64)).toNat ∧
    Done env M (M.getMem (top + 18446744073709551248#64)) (M.getMem (top + 18446744073709551240#64)).toNat k

/-- Label 168 (pc 336), the path loop's head at path `i` of phase `k`: `Fr`, `PA`. -/
def IPa (k i : Nat) : Inv := fun env ret top regs m R M =>
  ∃ M0 Mh Mp, Fr env ret top regs m M0 R M ∧ PA env top M0 Mh Mp k i R M

/-- Label 198 (pc 396), path `i`'s leaf copied: as `IPa`, the leaf's buffer (`s5`, `s6` words) allocated after `Mp`,
    the reader in registers (`RdR`). -/
def ILe (k i : Nat) : Inv := fun env ret top regs m R M =>
  ∃ M0 Mh Mp, Fr env ret top regs m M0 R M ∧ PA env top M0 Mh Mp k i R M ∧
    MBuf env Mp M (R .x21) (8 * (R .x22).toNat) ∧ RdR R

/-- Label 193 (pc 386), the leaf's copy loop's head: as `ILe`, the leaf not empty, its end in `a1`, `w` of its words
    copied from `s8` (source `a2`) to `s5` (destination `a3`). -/
def ILf (k i : Nat) : Inv := fun env ret top regs m R M =>
  ∃ M0 Mh Mp, Fr env ret top regs m M0 R M ∧ PA env top M0 Mh Mp k i R M ∧
    MBuf env Mp M (R .x21) (8 * (R .x22).toNat) ∧ RdR R ∧ R .x22 ≠ 0 ∧
    (R .x11).toNat = (R .x21).toNat + 8 * (R .x22).toNat ∧
    ∃ w, w < (R .x22).toNat ∧ (R .x12).toNat = (R .x24).toNat + 8 * w ∧ (R .x13).toNat = (R .x21).toNat + 8 * w

/-- Label 219 (pc 438), the siblings loop's head with `j` (not none) of the `s3` siblings left: as `IPa`, the leaf's
    buffer and the siblings' (`s11`, `s3` digests of 32 bytes) allocated after `Mp`, the destination `s10` past the
    siblings read. -/
def ISb (k i j : Nat) : Inv := fun env ret top regs m R M =>
  ∃ M0 Mh Mp, Fr env ret top regs m M0 R M ∧ PA env top M0 Mh Mp k i R M ∧
    MBuf env Mp M (R .x21) (8 * (R .x22).toNat) ∧ MBuf env Mp M (R .x27) (32 * (R .x19).toNat) ∧
    (R .x24).toNat = j ∧ R .x24 ≠ 0 ∧ j ≤ (R .x19).toNat ∧
    (R .x26).toNat + 32 * j = (R .x27).toNat + 32 * (R .x19).toNat

/-- The siblings loop's head with any number of siblings left. -/
def ISbA (k i : Nat) : Inv := fun env ret top regs m R M => ∃ j, ISb k i j env ret top regs m R M

/-- Label 154 (pc 308), path `i` read: as `IPa`, its leaf's buffer and its siblings' allocated after `Mp`. -/
def IPs (k i : Nat) : Inv := fun env ret top regs m R M =>
  ∃ M0 Mh Mp, Fr env ret top regs m M0 R M ∧ PA env top M0 Mh Mp k i R M ∧
    MBuf env Mp M (R .x21) (8 * (R .x22).toNat) ∧ MBuf env Mp M (R .x27) (32 * (R .x19).toNat)

/-- Label 117 (pc 234), phase `k`'s paths built: `Fr`, `PL`, `k` at `sp + 0x40` below `ph`, `Ph` with `Q` in `s0` and
    all `n` (`s4`) paths built. -/
def IPe (k : Nat) : Inv := fun env ret top regs m R M =>
  ∃ M0 Mh Mp, Fr env ret top regs m M0 R M ∧ PL env top M0 M ∧
    (M.getMem (top + 18446744073709551264#64)).toNat = k ∧ k < (M.getMem (top + 18446744073709551240#64)).toNat ∧
    Ph env M0 Mh Mp M (M.getMem (top + 18446744073709551248#64)) (R .x8)
      (M.getMem (top + 18446744073709551240#64)).toNat k (R .x20).toNat (R .x20).toNat

/-- Label 237 (pc 474), every phase built: `Fr`, the reader's words left in `s0`, the stream's buffer (`s4`, `s2`
    elements) and the outer one (`sp + 0x30`, `s1` headers) allocated after `M0`, all `s1` phases built. -/
def I237 : Inv := fun env ret top regs m R M =>
  ∃ M0, Fr env ret top regs m M0 R M ∧ R .x8 = M.getMem (top + 18446744073709551280#64) ∧
    MBuf env M0 M (R .x20) (16 * (R .x18).toNat) ∧
    MBuf env M0 M (M.getMem (top + 18446744073709551248#64)) (24 * (R .x9).toNat) ∧
    Done env M (M.getMem (top + 18446744073709551248#64)) (R .x9).toNat (R .x9).toNat

/-- Label 254 (pc 508), the epilogue: the stack pointer, the saved slots, `a0` the verdict `0` or `1`. -/
def X254 : Inv := fun env ret top regs m R M =>
  R .x2 = sp top ∧ Mem env ret top regs m M ∧ (R .x10 = 0 ∨ R .x10 = 1)

```

`I14`, `I28` unchanged from session 1. `MPart env p i need pc I outs` (session 1): from `I` at `pc`, given `AbortStop` handled, the stack bound, alignment, `Windows`, `regs .x2 = top`, `MCtx` (some `MainPre` words and `heapEnd = 0x78000000`), and `Goes` from each end cut.

## D6. The parts' `MPart` types

```lean
def S14 : Prop := MPart env p i need 28 I14 [(56, I28)]
def S28 : Prop := MPart env p i need 56 I28 [(128, I64), (508, X254)]
def S64 : Prop := MPart env p i need 128 I64 [(148, ICp), (186, I93)]
def SCp : Prop := MPart env p i need 148 ICp [(186, I93)]
def S93 : Prop := MPart env p i need 186 I93 [(262, IPh 0), (474, I237)]
def SPh : Prop := ∀ k, MPart env p i need 262 (IPh k) [(336, IPa k 0), (234, IPe k)]
def SPa : Prop := ∀ k i', MPart env p i need 336 (IPa k i') [(386, ILf k i'), (396, ILe k i')]
def SLf : Prop := ∀ k i', MPart env p i need 386 (ILf k i') [(396, ILe k i')]
def SLe : Prop := ∀ k i', MPart env p i need 396 (ILe k i') [(438, ISbA k i'), (308, IPs k i')]
def SSb : Prop := ∀ k i' j, MPart env p i need 438 (ISb k i' (j + 1)) [(438, ISb k i' j), (308, IPs k i')]
def SPs : Prop := ∀ k i', MPart env p i need 308 (IPs k i') [(336, IPa k (i' + 1)), (234, IPe k)]
def SPe : Prop := ∀ k, MPart env p i need 234 (IPe k) [(262, IPh (k + 1)), (474, I237)]
def SFin : Prop := MPart env p i need 474 I237 [(508, X254)]
```

`Total.total (hn : 416 ≤ need) (hend : heapEnd = 0x78000000) (h14 … hFin) : MainSpecT env p i need`, proved: the prologue by `rv_autoT` to pc 28, `ret_ok` (`Exit.lean`, proved) for `X254`, then the parts backwards; `IPh k` for all `k` by `goes_up` (the bound `k < ph < 2^64`, `iPh_lt`), inside it `IPa k j` for all `j` by `goes_up` (`iPa_lt`), inside that `ISb k j s` for all `s` by `goes_down` from `iSb_zero` (`ISb _ _ 0` is empty: `R .x24 ≠ 0` and `toNat = 0`), `ISbA` as `∃ s`. Axioms pinned: `[propext, Classical.choice, Quot.sound]`.

Why these cuts (claims a part prover relies on; each checked against the template listing, `scratchpad/runW7j/main.txt`):
- `Fr` is kept by every part from `I64` on: heap stores go into buffers allocated after `M0` (`Grow.setMem`), frame stores are into the stack (`Grow.setMem_stack`, `MemOk.slot`), calls by `Grow.frame` and `MemOk.call_at`; no store or callee touches `[sp + 0x58, sp + 0x98)` after the moves (digest writes `sp + 0x98` or `sp + 0xe8`, `try_allocate_in` `sp + 0xe8 .. 0x100`, memcpy the siblings' buffer). Memory is a word map (`getMem_setMem_ne` on address inequality), so the bytecode's `64` byte addresses are kept by stores at other addresses.
- The reader's slot is stale inside `ICp`/`I93`/`ILf`/`ILe` (the reader is in registers there), but stays `ReaderB`, so `Fr` holds unchanged; the registers carry the live reader (`I93`: `a1`, `a0`; `RdR`: `s8`, `s9`).
- `try_allocate_in` (the guest crate's, `TryAllocRv64SpecT`) gives cap `0` and pointer the alignment for zero bytes (so `MBuf`'s `n = 0` disjunct), else a `Fresh` 8-aligned block: `MBuf` with base the memory before the call, hence any base whose `NEXT` is lower (`Fresh` is relative to the call's memory, which grew from `M0`, `Mh`, `Mp`).
- `Ph`'s chain `next M0 <= next Mh <= Q`, `Q + 56 n <= next Mp` lets a store into a path buffer keep all three `Grow`s; a path header store at `Q + 56 i` breaks only `Grow Mp`, re-established with `Mp :=` the new memory (`DoneP.store` and the new `PathT` from the leaf's and siblings' `MBuf`). A phase header store at `P + 24 k` uses `Done.grow`, `Done.store`, and for phase `k` itself `DoneP.grow`, `pathT_store` (the store lies below `Q`: `P + 24 ph <= next Mh <= Q`).
- `ICp`'s word equation `a2 = a0 + a5 + a5` holds at entry (`x8 - 1 = (x8 + ~(x18 <<< 1)) + x18 + x18` as words) and makes `a0` the final words left at exit (`a5 = 0`); its `toNat` equations hold without wrap because every iteration passed `a2 ∉ {0, 1}` first.
- `SFin` builds `WalkT.Ctx` from `I237`: `BcT.keepG` from `Fr`, `ProofT`'s `StreamWin` from the stream's `MBuf`, `OpeningsT` from the outer `MBuf` and `Done … ph ph` (kept over the `Proof`'s stack stores by `Done.grow`).

## D7. `S14` fixed (`Proof/MainT/S14.lean`)

Cut at label 25 (`I25`: `sp`, `a1 = 0x10000008`, `a2 <= 2^25 - 1`, `Mem`, `ReaderB` of the slot, `NEXT >= 0x20000000`). `s14a` (14 to 25: the checks and the two stores; `ReaderB` of the stored memory by `readerB_of` on `getMem_setMem` reads) and `s14b` (25 to 28: `Bytecode::new` through `newEx`; `ReaderB` of the callee's memory by `ReaderB.of_eq` through `call_at`'s `rd` on a memory *variable*), composed in `s14 : S14 env p i need`. The second `rd`'s address is `inputLenAt a`, rewritten to `top + ...280` (`e2`), with its bound by `e280`; no `omega` on the unnormalized address. The kernel no longer sees the nested stores' read-back.

Evidence:
- `campaign/scripts/lean-check.sh Rv64mc/Proof/MainT/S14.lean 300 24`: `time 3.88 s, peak 4206868 KB`, no output.
- `lean-check.sh Rv64mc/Proof/MainT/Total.lean`: `time 3.25 s`, no output (the `#guard_msgs` axioms pin passes). `Exit.lean`: `3.13 s`, clean. `Cuts.lean`: `2.50 s`, clean.
- `lake build Rv64mc.Proof.MainT.Total` and `lake build Rv64mc.Proof.MainT.S14`: `Build completed successfully`, no warning from these modules.

## Not done (session 2)

Parts `S28`, `S64`, `SCp`, `S93`, `SPh`, `SPa`, `SLf`, `SLe`, `SSb`, `SPs`, `SPe`, `SFin`; then `main`'s `Table` theorem (`Table/MainT7.lean`: `Total.total` with the parts' instances at the binary, `HoldsT.mono_need` to `Final`'s `need`) and the `MainSpecT` instance. Callee instances each part needs: `S28` `Table.RuntimeT7i.inputDigestB` (5), the guest `try_allocate_in`'s `TryAllocRv64SpecT`, `handle_error` and `halt` `Aborts`; `SSb` `inputDigestB` and `MemcpySpecT`; `SFin` `VerifyExecutionT.total` (214).

## Where to look hardest (session 2)

- Whether each invariant is strong enough for its successor part: the claims in D6 were checked by hand against the template, not by a proof. The riskiest: `ICp`'s word equation at entry, `RdR`'s `a0 = 8 s6` (`x10` survives the leaf copy loop: the loop writes `a1` to `a4` only), `ISb`'s destination equation, and `IPe` reached from `SPh` with `n = 0` (`Q` the alignment `8`, `DoneP` vacuous).
- `I237` from `S93` with `ph = 0`: `x9 = 0`, `x18`/`x19`/`x20` the stream in registers, slot `0x30` = `P`; from `SPe` the same registers reloaded at 232 to 236.
