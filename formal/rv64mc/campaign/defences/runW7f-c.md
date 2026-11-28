# Defence: wave 7, track T6, session 1c (run W7f-c): `extend_desugared` (64)'s second contract; walk's `S8`..`S10`

Base: `cac1e7073`. Branch `formal/rv64mc-total-t6-1-t12`, worktree `/home/devops/leanEthereum/leanVM-t12`.

## Commits

- `f5e032d6a` feat(formal): extend_desugared's second contract and its lemmas (ExtendDesugaredWT.Defs)
- `38c05b16c` feat(formal): extend_desugared's second contract total (ExtendDesugaredWT.total, VecT7f.extendStackWeightsW)
- `fae20803a` cherry-pick of `3996aab3b` (walk cuts: I252, I524, I541 conjuncts), as the coordinator asked
- `dc9b20b4c` feat(formal): walk's part S10 (WalkT.s10) and finish's safety contract (WalkT.finishSafe)

Head: `dc9b20b4c`.

## D1. `ExtendDesugaredWT.specW` (`Proof/Runtime/ExtendDesugaredWT/Defs.lean`, `ExtendDesugaredWT.lean`)

```lean
def Elems (env : Env) (m : MachineState) (top a : Word) : Prop :=
  ∀ j, j < (vecLen m a).toNat → WeightT env m top (vecPtr m a + BitVec.ofNat 64 (80 * j))
def Ex (env : Env) (top a : Word) (m M : MachineState) (H0 : Prop) : Prop :=
  (vecLen m a).toNat ≤ (vecLen M a).toNat ∧
    (∀ b : Word, (vecPtr m a).toNat ≤ b.toNat → b.toNat + 8 ≤ (vecPtr m a).toNat + 80 * (vecLen m a).toNat →
      M.getMem b = m.getMem b) ∧
    (H0 → Elems env M top a)
def PostW env regs m r' m' := PostT env regs m r' m' ∧ Ex env (regs .x2) (regs .x10) m m' (Elems env m (regs .x2) (regs .x10))
def specW env p i need := HoldsT env p i need (PreW env) (PostW env) Out (Stop := AbortStop)   -- Out: ExtendDesugaredT.Out
theorem specW_specT (h : specW env p i need) : specT env p i need
theorem total ... (hos : OnStackT.specT ...) (hmc : MemcpySpecT ...) (hdr : DoReserveSpecT ...) : specW env p i need
theorem Table.VecT7f.extendStackWeightsW hnext hend : ExtendDesugaredWT.specW env (liftProg fns) Idx... Needs...
```

- **Finding against `ExtendDesugaredT.PreT`** (why `PreW` is not `PreT`): its conjunct for the claims' points is `∀ c : Word, start ≤ c → c + 48 ≤ end → OwnSlice env m sp (m.getMem (c + 8)) (m.getMem (c + 16)).toNat`, at **every** address `c` of the slice, not only at the claims (`start + 48 j`). At `c = start + 8` it asks the claim's length word and its `E` value's first limb to be a slice: no caller can give this, so `PreT` is unsatisfiable at walk's site (step 664) whenever there is a claim. `ExtendDesugaredT.loop` uses it only at the cursor (`start + 48 (K - k)`). `PreW` asks it at `start + 48 j` for `48 j + 48 ≤ end - start`; `preW_of : PreT → PreW` (so every site of the first discharges the second), `specW_specT` gives the first contract from the second. The coordinator asked for the same `Pre`; it cannot be used at walk, so I chose the weaker one.
- **Post**: `Ex` gives (a) the length no lower, (b) the entry's elements' words kept in place (the buffer's prefix `[ptr, ptr + 80 len)` at the entry): this is what lets walk's `S8` keep every other object across the call although `Out` includes the old buffer, since at walk's site `len = cap = 1`; (c) if every entry element is `WeightT` at the caller's `sp`, every element at the return is. `Out` is unchanged (`ExtendDesugaredT.Out`), so the frame lemmas `mem_store`, `mem_buf`, `head_ok` are reused.
- **Proof**: `ExtendDesugaredT`'s `push`/`loop`/`total` copied with invariants `LInvW = LInv ∧ (True → Ex ...)`, `PInvW = PInv ∧ (True → Ex ... ∧ SlotOk slot)` (hidden from the executor as `True → _`). `ex_push` (no executor) carries `Ex` across a push from abstract word facts: the move (`do_reserve_and_handle`'s `Grown` bytes, `words_of_bytes`), `memcpy`'s bytes, the length store; the new element is `wt_new` (tag `2^63`, point `VecT` from `on_stack`'s post, `OwnSlice.of_bufT`), the moved ones `wt_move` (eight words equal, `NEXT` no lower). `ex_keep` carries it across `on_stack` (frame below `NEXT`, header kept). The exit's `Holds.post` is no longer split by the executor (its closer gives up on `Ex`) and is closed by hand (`⟨?_, hM.1, hM.2.2.1, ⟨hV, hB⟩, Ex⟩`, `rv_closeT`).
- Evidence: `lake build Rv64mc.Table.VecT7f` -> `Build completed successfully (5704 jobs).`; the module checks in about 13 s; `#guard_msgs` pins `[propext, Classical.choice, Quot.sound]` on `ExtendDesugaredWT.total` and `VecT7f.extendStackWeightsW`; no `sorry`, no raised `maxHeartbeats` beyond the copied `loop`'s `400000` (same comment as the original).

## D2. Walk's `S9` cannot be proved against `I665` as `Cuts.lean` states it

`S9` (steps 665 to 691) stores the out-of-domain claim at `ptr + 80 len` of the stack claims' buffer (steps 678 to 688), into the existing buffer when `len < cap` (no `grow_one`). `I665` says only `VecT` and `Scl` of the stack claims and `K`, `LayS`, `W3`: nothing places the buffer apart from the heap objects `K`, `LayS`, `W3` read (the `Layout`'s tables and blocks, the OOD point's buffer, the bus forms, the proof's stream and openings). A memory satisfying `I665` where the spare capacity overlaps, say, a table's header is consistent with `I665`, and the store then breaks `LayS` at `I691`. So `S9` is unprovable as typed. Proposed: a stronger cut `I665'` = `I665 ∧ ∃ M0, G M0 ∧ env.Frame (sp top) Hdr M0 M ∧ ((vecLen < vecCap) → (env.next M0).toNat ≤ (vecPtr M scl).toNat)` with `G` the memory part of `K ∧ LayS ∧ W3` and `Hdr` the stack claims' header; `S8` establishes it with `M0` the state at `I661` (the post's buffer is the entry's with `len = cap`, or fresh), `S9` keeps it across `grow_one` and the stores. Since `I665'` implies `I665`, `S8` as typed follows from `S8'`; `Total` would take `S8'` and `S9'` (or their composite `Part 1322 I661 [(1382, I691), (384, X192)]`).

## D3. `I691` against `verify_stacked_opening` (66)'s `PreT` (commit `6b0166dfc`)

`SliceN a4 a5 80` follows from `Scl`'s `BufT` (`BufT.inWin`, `n ≤ c`); each claim's `WeightT` is `Scl`'s; its 64 bytes apart from the transcript and the root follow from the buffer being in the heap (`BufT`: at or above `0x10000000`, below `NEXT`) while the transcript and the root are in walk's frame. The transcript (`BaseM`), its proof's `OpeningsT` (`K`), the root (frame) are in `I691`. Nothing missing that I see.

## D4. `S10` (`Proof/WalkT/S10.lean`, `S10Finish.lean`)

```lean
def FinPre (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  InWin env (regs .x10) Layouts.Transcript.byteSize ∧ (regs .x10).toNat % 8 = 0 ∧
    InWin env (m.getMem (regs .x10 + 0x148#64)) Layouts.Proof.byteSize ∧ (m.getMem (regs .x10 + 0x148#64)).toNat % 8 = 0
theorem finishSafe (env) (p) (i) (L : Gen.Verifier.Transcript.Transcript.Finish.Link) (hp : p[i]? = some (...Finish.tmpl L))
    (need : Nat) : HoldsT env p i need (FinPre env) (fun _ _ _ _ => True)          -- Out: nothing, by `rv_autoT hp`
theorem s10 (p) (i) (L : Gen.Verifier.Walk.Link) (hp) (hL) {need needF} (hnF : 1264 + needF ≤ need)
    (hfin : HoldsT env p L.finish.idx needF (FinPre env) (fun _ _ _ _ => True)) : S10 env p i need
```

- **Why a new contract of `finish`**: `FinishT.specT` is `∀ t, HoldsT (PreT env t) (Post t)` with `PreT` asking `TranscriptAt env m a t`, the transcript's model state; walk carries only `TranscriptAtT` (safety). `FinPre` is what `FinishT.PreT` asks beyond the model state; `rv_autoT` proves it over the 13-instruction template with `Out` empty. The `Table` instance is `finishSafe env _ _ _ Verifier.Transcript.Transcript.Finish.tmpl_eq _` (one line, not written: it goes with walk's `Table` theorem).
- **Proof**: `FinPre` from `I702`'s `BaseM` (`TranscriptAtT`: the window, and `ProofT` of the proof at `+ 328`; alignment from `top % 16 = 0`). After `finish`, `Mem` by `MemOk.call_below`, `LayW` by `LayW.keep`, the bus forms' `BufT` by its frame words kept. Both outcomes (error, labels 706 to 711; `Summary`, labels 717 to 732) store only into the result: `qs_store` keeps `QS` (`Mem`, every word below `top`, `NEXT`) across each store into `Out`, `x712_of` gives `X712` from `QS`.
- Evidence: `lake build Rv64mc.Proof.WalkT.S10` -> `Build completed successfully (5139 jobs).`, module check about 5 s, axioms pinned for `s10` and `finishSafe`.

## Not done

- **`S8`** (not started in Lean). Plan: one executor run over the call at step 664 with `hext : ExtendDesugaredWT.specW env p L.extendDesugaredFilterMapH564fde45.idx needE`; `PreW` at `x10 = sp + 0x458`, `x11 = sp + 0x2c0` from `I661` (the iterator's words `q`, `q + 48 n`, `sp + 0x200`; `ClaimsV`'s `BufT` for the claims' window, `Away` given; each claim's point from `ClaimsV`'s `VecT` by `OwnSlice.of_bufT`; the layout's placements from `LayW`'s `VecT (a + 96) 24`). Across the call: shrink the callee's `Out` to the header (the old buffer is the prefix `Ex` keeps, since `len = cap = 1`), then `MemOk.call`, and a keep lemma for `BaseM` (`TranscriptAtT.of_get`, `OwnedT.of_next`), `OpeningsT` (`VerifyWhirT.openings_keep`), `LayS` (`LayW.keep`, the `stack_log` word), `W3` (frame words, `VecOk.mono`, `BusFormsT` by `vecT_keep` and `FormsT.keep_below`, `BufT.mono`) from "every word below `NEXT` or at or above `sp` but the header kept". `I665`'s `Scl` from `PostW`: `VecT` gives `BufT`, `len ≤ cap`, `cap * 80 < 2^63`; `Elems` from `Ex` applied to `I661`'s single `WeightT` (`add0`).
- **`S9`**: not provable against `I665` as stated (D2); needs `I665'` (proposed in D2) and then `S8'`, `S9'`.
- `Table` theorems for walk's parts go with walk's `Table` theorem (not written).

## Ledger rows to update (for the coordinator)

- Row 64 (`extend_desugared`): add module `Proof/Runtime/ExtendDesugaredWT` (+ `Defs`), `Table` theorem `VecT7f.extendStackWeightsW` (env).
- "Owed" item on 64 (elements pushed not stated): discharged by `ExtendDesugaredWT.specW` (`Ex`).
- Obligation 119 (walk calls 64 at step 664): `ExtendDesugaredT.PreT` is unsatisfiable there (D1's finding); walk discharges `PreW` instead; the "second contract of 64 is needed" sentence is met by `specW`.
- Row 67 (`finish`): add `Proof/WalkT/S10Finish` (`finishSafe`, safety from `FinPre`).
- Row 42 (`walk`): `S10` proved (`WalkT.s10`); `S9` blocked on `I665` (D2).
- README `Proof/` bullet: `Runtime/ExtendDesugaredWT`, `WalkT/S10`, `WalkT/S10Finish`; `Table/` list: `VecT7f`.

## Where to look hardest

- `PreW` versus `PreT` (D1): the claim that `PreT`'s point conjunct is unsatisfiable with any claim present.
- `Ex`'s second conjunct is stated for any address `b` of the prefix (words read by `getMem` at unaligned `b` included): it holds since every write is a whole aligned word outside the prefix or a fresh one.
- D2: whether some fact in `K`, `LayS`, `W3` already places the stack claims' buffer apart (I found none).

# Session 2 (run W7f-c, continued): `I665` strengthened, walk's `S8` and `S9`

Base: `dc9b20b4c`. Head: `8aa71f1f2`. Worktree `/home/devops/leanEthereum/leanVM-t12`, branch `formal/rv64mc-total-t6-1-t12`. Scratch: `runW7f-c2/`.

## Commits

- `8f08495a0` feat(formal): extend_desugared's Ex keeps the word at every address of the entry's elements
- `87ebe3edf` feat(formal): walk cuts: I665 carries a memory M0 where G holds, changed since only in the header (the cuts commit)
- `98dd469f6` feat(formal): walk's part S8 (WalkT.s8) and G's keep lemma (WalkT.G.keep)
- `8aa71f1f2` feat(formal): walk's part S9 (WalkT.s9): the out-of-domain claim pushed, grow_one when full

## E1. `Ex`'s prefix conjunct strengthened (`ExtendDesugaredWT/Defs.lean`, unmerged module of this branch)

- **What**: `Ex`'s second conjunct was `∀ b, ptr ≤ b → b + 8 ≤ ptr + 80 len → M.getMem b = m.getMem b`; it is now `∀ b, ptr ≤ b → b < ptr + 80 len → ...`. `ex_push`'s hypotheses `hG2` and `hck` take the same bound (`b < q + 80 n` in `hck`'s first disjunct).
- **Why**: memory is a map from addresses to words, so the seven unaligned words starting in `[end - 7, end)` are separate cells. Walk's `S8` shrinks the callee's `Out` to the header, which needs every word of the old one-element buffer kept; the old bound left those seven out, and then no keep lemma (they all quantify over every address below `NEXT`) could carry `K`, `LayS`, `W3` across the call. This is a hole in the previous defence's plan for `S8` ("the old buffer is the prefix `Ex` keeps"), not only in `S9`.
- **Claim**: nothing else changes: `memcpy`'s `CopyOut` is `DwordsOf dst n` (by aligned dword), which already excludes a word starting below `dst`, and `GrowOut` is two header words. Evidence: `lake build Rv64mc.Proof.Runtime.ExtendDesugaredWT` -> `Build completed successfully (5119 jobs).` with the proofs untouched; `lake build Rv64mc.Table.VecT7f` -> `Build completed successfully (5704 jobs).`. `specW` is not on the merged branch (`git branch -a --contains f5e032d6a` lists only this branch), so no merged statement changes.

## E2. The cuts commit: `I665` (`WalkT/Cuts.lean`, `87ebe3edf`)

```lean
def G (env : Env) (ret top : Word) (regs : Reg → Word) (m M : MachineState) : Prop :=
  BaseM env ret top regs m M ∧ OpeningsT env M (regs .x13) ∧ LayS env top regs M ∧ W3 env top M
def Hdr (top b : Word) : Prop := InRange (top + 18446744073709551464#64) 24 b
def I665 : Inv := fun env ret top regs m R M =>
  K env ret top regs m R M ∧ LayS env top regs M ∧ W3 env top M ∧ VecT env M scl 80 ∧
    Scl env M (sp top) (vecCap M scl) (vecPtr M scl) (vecLen M scl) ∧
    ∃ M0, G env ret top regs m M0 ∧ env.Frame (sp top) (Hdr top) M0 M ∧
      ((vecLen M scl).toNat < (vecCap M scl).toNat → (env.next M0).toNat ≤ (vecPtr M scl).toNat)
-- scl = top + 18446744073709551464#64 = sp + 0x458
```

- **Why** (D2 of session 1): `I665` alone does not place the stack claims' spare capacity apart from the heap objects `K`, `LayS`, `W3` read, so `S9`'s store into it (the no-`grow_one` branch) could break them. `M0` with `G` and the frame from it is what lets the store keep them: the store is at or above `NEXT M0`, so `Frame (sp top) Hdr M0 ·` survives it (the address is in `MayWrite`'s fresh range) and `G.keep` rebuilds `G` from `M0`. It is the previous defence's proposal with `G` named and the code and static facts left to `K`'s `Mem`.
- Only `S8` and `S9` read `I665` (`grep -rn I665 Rv64mc/` outside `Cuts.lean` was empty before the change); `Total.lean` needed no change. Evidence: `lake build Rv64mc.Proof.WalkT.Total Rv64mc.Proof.WalkT.S10 Rv64mc.Proof.WalkT.Drops` -> `Build completed successfully (5141 jobs).`

## E3. `G.keep` (`WalkT/KeepG.lean`)

```lean
theorem busForms_keep (h : BusFormsT env M q n) (hn : next M ≤ next X) (hk : ∀ b, b < next M → X b = M b) : BusFormsT env X q n
theorem G.keep (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (hC : Ctx env top regs m) (hG : G env ret top regs m M0)
    (hf : env.Frame (sp top) (Hdr top) M0 X) (hc : X.code = M0.code) (hst : env.Static X) : G env ret top regs m X
```

- `Mem` by `MemOk.call_at` (out `Hdr`, in the frame below the saved slots: `[top - 152, top - 128)`); the transcript by `TranscriptAtT.frame` (its words below `top - 752`, the proof's words owned at `top` by `Ctx.pO`, so outside `Hdr`); `OpeningsT` by `VerifyWhirT.openings_keep`; `LayW` by `LayW.keep`; `stack_log` and `W3`'s frame words (all below `top - 152`) kept; `VecOk.mono`, `busForms_keep`, `BufT.mono`.

## E4. `S8` (`WalkT/S8.lean`)

```lean
@[irreducible] def CallPre (top : Word) (M1 : MachineState) (r : Reg → Word) (M' : MachineState) : Prop :=
  r .x2 = sp top ∧ r .x10 = top + 18446744073709551464#64 ∧ r .x11 = top + 18446744073709551056#64 ∧ M' = M1
@[irreducible] def CallPost (env) (top) (M1) (_ _ _) (M') : Prop :=
  VecT env M' scl 80 ∧ (vecLen M' scl < vecCap M' scl → next M1 ≤ vecPtr M' scl) ∧ Elems env M' (sp top) scl
theorem preW_at (hlim) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) (hI : I661 env ret top regs m R M)
    (e2 : r .x2 = sp top) (e10 : r .x10 = scl) (e11 : r .x11 = top + 18446744073709551056#64) : PreW env r M
theorem elems_at (hI : I661 env ret top regs m R M) : Elems env M (sp top) scl
theorem sealed (hext : specW env p j needE) (hlim) (htop) (hal) (hI : I661 env ret top regs m R M1) :
    HoldsT env p j needE (CallPre top M1) (CallPost env top M1) (fun _ _ b => Hdr top b) (Stop := AbortStop)
theorem s8 (p i) (L : Gen.Verifier.Walk.Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p) {need needE : Nat}
    (hnE : 1264 + needE ≤ need) (hext : specW env p L.extendDesugaredFilterMapH564fde45.idx needE) : S8 env p i need
```

- **`PreW` at the site** (which `I661` fact discharges each conjunct): the vector `VecT` (`I661`'s), at or above `sp` (frame); the iterator `sp + 0x2c0` in the stack window, aligned, owned (frame); its words `q`, `q + 48 n`, `sp + 0x200` (`I661`'s three equations); the claims: `n = 0` gives `end = start`, else `ClaimsV`'s `BufT` gives the heap window, alignment, ownership below `NEXT`, and `Away` is `I661`'s; each claim's point `OwnSlice` from `ClaimsV`'s `VecT` (`vecT_buf`, `OwnSlice.of_bufT`); the layout in the frame, `Away` from the header by offsets and from the one-element buffer since it is below `NEXT` (heap) and the layout is in the stack; the placements from `LayW`'s `VecT (a + 96) 24` (`vecT_buf`).
- **Out shrunk** (`sealed`'s post map): a word not in `MayWrite (sp top) Hdr` is either in `[ptr1, ptr1 + 80)` (kept by `Ex`, `len = cap = 1`, E1) or not in the callee's `MayWrite` (its `Out` is the header, all of which is `Hdr`, or the old buffer of capacity `1`). `CallPost`'s freshness: `PostT` gives the buffer unchanged (then `cap = 1 ≤ len`, so never `len < cap`) or allocated after `M1`; `Elems` from `Ex`'s third conjunct with `I661`'s one `WeightT` (`elems_at`).
- **After the call**: `I665` with `M0 = M1` (`I661`'s memory): `G.keep` gives `K`'s `BaseM`, `OpeningsT`, `LayS`, `W3`; `scl_of` gives `Scl` from `VecT` and `Elems`.
- Evidence: `lake build Rv64mc.Proof.WalkT.S8` -> `Build completed successfully (5131 jobs).`, no warning; `#guard_msgs` pins `[propext, Classical.choice, Quot.sound]` on `s8`.

## E5. `S9` (`WalkT/S9.lean`)

```lean
@[irreducible] def GPre (top) (M1) (r) (M') : Prop := r .x2 = sp top ∧ r .x10 = scl ∧ M' = M1
@[irreducible] def GPost (env) (top) (M1) (_ _ _) (M') : Prop :=
  VecT env M' scl 80 ∧ vecLen M' scl = vecLen M1 scl ∧ vecCap M1 scl + 1 ≤ vecCap M' scl ∧ next M1 ≤ vecPtr M' scl ∧
    ∀ j < vecLen M1 scl, WeightT env M' (sp top) (vecPtr M' scl + 80 j)
theorem sealedG (hg : GrowOneSpecT env Layouts.StackClaim.byteAlign Layouts.StackClaim.byteSize p j needG) (hlim)
    (hV : VecT env M1 scl 80) (hS : Scl env M1 (sp top) (vecCap M1 scl) (vecPtr M1 scl) (vecLen M1 scl)) :
    HoldsT env p j needG (GPre top M1) (GPost env top M1) (fun _ _ b => Hdr top b) (Stop := AbortStop)
theorem fin691 ... : I691 env ret top regs m R' X'        -- from M0, a frame M0 -> X, X' differing from X only in [d, d + 80)
theorem fin691c ... : I691 env ret top regs m R' (the template's six stores at d)
theorem tail671 (p i L hp) (g691 : Goes env p i Q ret top rest regs m 1382 I691) (hlim) (hal) (hWX : Windows env top X)
    (hC) (hG0 : G env ret top regs m M0) (hf : env.Frame (sp top) (Hdr top) M0 X) (hc : X.code = M0.code) (hst)
    (hV : VecT env X scl 80) (hE : ∀ j < R1 .x22, WeightT ...) (hn : R1 .x22 + 1 ≤ vecCap X scl)
    (hfr : next M0 ≤ vecPtr X scl) (hR2 : R1 .x2 = sp top) (hR8 : R1 .x8 = regs .x10) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1342, ret, top⟩ :: rest, R1, X⟩
theorem s9 (p i) (L : Link) (hp) (hL : L.WF p) {need needG : Nat} (hnG : 1264 + needG ≤ need)
    (hg : GrowOneSpecT env Layouts.StackClaim.byteAlign Layouts.StackClaim.byteSize p L.rawVecTStackWeightEE_GrowOne.idx needG) :
    S9 env p i need
```

- **Shape**: one executor run from 1330 to the join at label 671 (pc 1342) over `grow_one`, then `tail671` (one executor run over the six stores to 1382). The no-grow branch (`len ≠ cap`, so `len < cap`) takes `X = M` and `I665`'s freshness conjunct; the grow branch takes `X = grow_one`'s memory, the frame `M0 -> X` by `Env.Frame.trans` (`GrowOut` is in `Hdr`), freshness from `Grown`'s `Fresh` and `NEXT M0 ≤ NEXT M`, room from `cap' ≥ cap + 1 = len + 1`.
- **`sealedG`'s post**: the length word (`scl + 16`) is not `GrowOut`, so kept; the moved weights by `wt_move` with words from `Grown`'s bytes (`words_of_bytes`, old buffer aligned and live from `Scl`'s `BufT`, the new one aligned from `RawVecT`).
- **Stores**: their window and alignment goals, left by the executor, are `st_ok0`/`st_ok` (the template's offset `len << 6 + len << 4` is `80 len`, `elt`). `fin691c` reads the stored values through the chain (`gne`), `fin691` gives `I691`: `Frame (sp top) Hdr M0 X'` (a word outside the fresh range is below `NEXT M0 ≤ ptr` or at or above `NEXT X ≥ ptr + 80 cap`, so outside the stores), `G.keep`; `Scl` with the capacity word kept, `BufT.mono`, the old weights by `wt_move` (their words below the store), the new one by `wt_new` with its point `Bus.GkrT.vecT_of` of `W3`'s `VecOk` (the frame words `sp + 0x50..0x60` kept).
- Evidence: `lake build Rv64mc.Proof.WalkT.S9` -> `Build completed successfully (5133 jobs).`; final `lake build Rv64mc.Proof.WalkT.Total Rv64mc.Proof.WalkT.S8 Rv64mc.Proof.WalkT.S9 Rv64mc.Proof.WalkT.S10 Rv64mc.Proof.WalkT.Drops Rv64mc.Table.VecT7f` -> `Build completed successfully (5734 jobs).`, no warning from these modules; `s9` pinned to `[propext, Classical.choice, Quot.sound]`; no `sorry`, no `maxHeartbeats` under `Proof/WalkT/` (`grep` empty); lines at most 120 characters.
- An executor note: closing the twelve store goals with one `first | exact (st_ok0 ..).1 | exact (st_ok ..).1 | ...` over `all_goals` ran out of heartbeats (unifying `P + off + k#64` against `P + off` unfolds `BitVec` addition); each goal is closed by its own `exact` with `k` given.

## Not done (session 2)

- `P66` and walk's parts `S0`..`S7` (other workers), `walk`'s `Table` theorem (with `s8`'s `ExtendDesugaredWT.specW` instance `VecT7f.extendStackWeightsW` and `s9`'s `AllocT.growOneStackClaim`, and `need` bounds `1264 + needE ≤ need`, `1264 + needG ≤ need`).
- `Total.lean` still takes `S8`, `S9` as hypotheses; `s8`, `s9` have exactly those types, to be plugged in with walk's `Table` theorem.

## Ledger rows to update (session 2)

- Row 64 (`extend_desugared`): `ExtendDesugaredWT.Ex`'s prefix now every address `b < ptr + 80 len` (E1).
- Row 42 (`walk`): `S8` proved (`WalkT.s8`, module `Proof/WalkT/S8`), `S9` proved (`WalkT.s9`, `Proof/WalkT/S9`), `G.keep` (`Proof/WalkT/KeepG`); `I665` strengthened (E2). Proved parts now `S8`, `S9`, `S10`, `E712`, `E192`, `E236`, the epilogue.
- Obligation 119 (walk calls 64 at step 664): discharged by `WalkT.preW_at` (through `WalkT.sealed`).
- Row 65 (`grow_one` of the stack claims): walk's call at step 670 discharged by `WalkT.sealedG` (`GrowPreT` from `I665`).
- README `Proof/` bullet: `WalkT/KeepG`, `WalkT/S8`, `WalkT/S9`.

## Where to look hardest (session 2)

- E1: the claim that the strengthened `Ex` needed no proof change (the build is the evidence) and that the old bound really blocked `S8` (seven unaligned cells; `getMem` is a word map, `RiscvZkvm/Rv64/Logic/ByteOps.lean`'s `getByte_eq` reads bytes through aligned words).
- `sealed`'s Out shrink: the case split on `[ptr1, ptr1 + 80)` uses `vecCap M1 scl = 1`; `Out`'s second disjunct is `InRange ptr1 (80 * cap1)`.
- `fin691`'s frame from `M0`: the stores are in `[NEXT M0, NEXT X)`, which needs both freshness (`NEXT M0 ≤ ptr`) and room (`ptr + 80 (len + 1) ≤ ptr + 80 cap ≤ NEXT X`).

# Session 3 (run W7f-c, continued): `P45` and `P66`

Base: `8aa71f1f2`, then the merge `8fb387b16` of `a20d827ad` (the PR branch with `build_layout` (45) and `verify_stacked_opening` (66) total; README and ledger conflicts resolved by `campaign/scripts/resolve.py`, `merge3.py` found none left). Head: `54d2e70e7`. Scratch: `runW7f-c3/`.

## Commits

- `8fb387b16` Merge commit 'a20d827ad' into formal/rv64mc-total-t6-1-t12
- `d24fb4757` feat(formal): walk's part P66 (WalkT.p66): verify_stacked_opening at step 697, sealed (sealed66)
- `54d2e70e7` feat(formal): walk's part P45 (WalkT.p45): build_layout at step 79, sealed (sealed45)

## F1. `P66` (`Proof/WalkT/P66.lean`)

```lean
def O66 (top b : Word) : Prop :=
  InRange (tr top) Layouts.Transcript.byteSize b ∨ InRange (top + 18446744073709551248#64) 32 b      -- sp + 0x380
@[irreducible] def CallPre66 (top q n : Word) (M1 : MachineState) (r : Reg → Word) (M' : MachineState) : Prop :=
  r .x2 = sp top ∧ r .x10 = tr top ∧ r .x11 = top + 18446744073709551248#64 ∧ r .x14 = q ∧ r .x15 = n ∧ M' = M1
@[irreducible] def CallPost66 (env) (ret top) (regs) (m) (_r _M _r') (M' : MachineState) : Prop :=
  BaseM env ret top regs m M' ∧ LayS env top regs M' ∧ W3 env top M'
theorem preT_at (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0)
    (hC : Ctx env top regs m) (hI : I691 env ret top regs m R M) (e2 : r .x2 = sp top) (e10 : r .x10 = tr top)
    (e11 : r .x11 = top + 18446744073709551248#64) (e14 : r .x14 = R .x21) (e15 : r .x15 = R .x22) :
    Whir.VerifyStackedOpeningT.PreT env r M
theorem post_keep (hlim) (hB : BaseM env ret top regs m M) (hL : LayS env top regs M) (hW : W3 env top M)
    (hf : env.Frame (sp top) (O66 top) M X) (hc : X.code = M.code) (hst : env.Static X)
    (hT : TranscriptAtT env X (tr top)) (hO : OwnedT env X (sp top) (tr top))
    (hP : X.getMem (tr top + 328#64) = M.getMem (tr top + 328#64)) :
    BaseM env ret top regs m X ∧ LayS env top regs X ∧ W3 env top X
theorem sealed66 (h66 : Whir.VerifyStackedOpeningT.specT env p j need66) (hlim) (htop) (hal) (hC : Ctx env top regs m)
    (hI : I691 env ret top regs m R M1) :
    HoldsT env p j need66 (CallPre66 top (R .x21) (R .x22) M1) (CallPost66 env ret top regs m)
      Whir.VerifyStackedOpeningT.Out (Stop := AbortStop)
theorem p66 (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need need66 : Nat} (hn : 1264 + need66 ≤ need)
    (h66 : Whir.VerifyStackedOpeningT.specT env p L.verifyStackedOpening.idx need66) : P66 env p i need
```

- **`PreT` at step 697** (which `I691` fact discharges each conjunct, as the review predicted): the transcript `TranscriptAtT` and `OwnedT` at `sp top` from `K`'s `BaseM`; `sp ≤ tr` by offsets; the openings at `[tr + 328]` from `BaseM`'s `[tr + 328] = regs .x13` and `K`'s `OpeningsT`; the root `sp + 0x380` (`top - 368`, 32 bytes) in the stack window, aligned (`top % 16 = 0`), at or above `sp`; apart from the transcript (`[top - 1112, top - 752)`) by offsets; apart from the proof by `Ctx.pO` (below `NEXT m ≤ heapEnd < stackLimit`, or at or above `top`); `SliceN` from `Scl`'s `BufT` (capacity `0` forces `n = 0`; else heap, `q + 80 n ≤ q + 80 cap ≤ NEXT ≤ heapEnd`, aligned); each claim's `WeightT` from `Scl`; each claim's 64 bytes apart from the transcript and the root since they lie below `NEXT` (heap) and both are in the frame.
- **The post**: 66's `PostT` gives the transcript and `OwnedT` again and `[tr + 328]` kept; the frame (`Out` = transcript or root, rewritten to `O66`) keeps every word below `NEXT` and every frame word outside `O66`: `Mem` by `MemOk.call_at` (`O66` lies in `[top - 1264, top - 104)`), `LayW` by `LayW.keep` (its 192 bytes `[top - 752, top - 560)` start where the transcript ends, below the root), `stack_log` (`top - 584`), `W3`'s words (`top - 1184` to `top - 1136`, below the transcript), `VecOk.mono`, `busForms_keep`, `BufT.mono`. This is `G.keep`'s proof with `O66` for `Hdr` and the transcript from the callee's post rather than `TranscriptAtT.frame`; `OpeningsT` is not needed after 66 (`I702` does not carry it).
- **After the call** (one executor run, label 691 to the two exits): `Ok` (`a0 = s7 = -1`) to `I702` with `x2`, `x8` (callee-saved, `h8`), `x23 = -1` (`h23`); else the three stores into the result (`x8 + 8`, `x8 + 16`, `x8`) kept by `qs_store`, then `X712` by `x712_of` (both from `S10`).
- Evidence: `campaign/scripts/lean-slot.sh --timeout 1800 lake build Rv64mc.Proof.WalkT.P66` -> `Build completed successfully (5183 jobs).`, no warning from the module; check about 4 s (`lean-check.sh`: `time 4.30 s, peak 4298528 KB`); `#guard_msgs` pins `[propext, Classical.choice, Quot.sound]` on `p66`.

## F2. `P45` (`Proof/WalkT/P45.lean`)

```lean
abbrev slot (top : Word) : Word := top + 18446744073709551056#64                                     -- sp + 0x2c0
theorem bcT_keepF (h : BcT env M top a) (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (kb : ∀ b : Word, b.toNat < (env.next M).toNat → X.getMem b = M.getMem b)
    (kt : ∀ b : Word, top.toNat ≤ b.toNat → X.getMem b = M.getMem b) : BcT env X top a
@[irreducible] def CallPre45 (top b q : Word) (M1 : MachineState) (r : Reg → Word) (M' : MachineState) : Prop :=
  r .x2 = sp top ∧ r .x10 = slot top ∧ r .x11 = b ∧ r .x13 = q ∧ r .x14 = 6#64 ∧ M' = M1
@[irreducible] def CallPost45 (env) (ret top) (regs) (m) (_r _M _r') (M' : MachineState) : Prop :=
  BaseM env ret top regs m M' ∧ OpeningsT env M' (regs .x13) ∧ BcT env M' top (regs .x11) ∧
    (M'.getMem (slot top) ≠ 18446744073709551615#64 → ∃ lm, LayW env M' (slot top) (regs .x11) lm 6)
theorem preT45_at (hlim) (htop) (hal) (hI : I73 env ret top regs m R M) (e2 : r .x2 = sp top) (e10 : r .x10 = slot top)
    (e11 : r .x11 = R .x19) (e13 : r .x13 = R .x9) (e14 : r .x14 = 6#64) : Layout.BuildLayoutT.PreT env r M
theorem post45_keep (hlim) (hC : Ctx env top regs m) (hB : BaseM env ret top regs m M) (hP : OpeningsT env M (regs .x13))
    (hb : BcT env M top (regs .x11)) (hf : env.Frame (sp top) (fun b => InRange (slot top) 192 b) M X)
    (hc : X.code = M.code) (hst : env.Static X) :
    BaseM env ret top regs m X ∧ OpeningsT env X (regs .x13) ∧ BcT env X top (regs .x11)
theorem sealed45 (h45 : Layout.BuildLayoutT.SpecT env p j need45) (hlim) (htop) (hal) (hC : Ctx env top regs m)
    (hI : I73 env ret top regs m R M1) :
    HoldsT env p j need45 (CallPre45 top (R .x19) (R .x9) M1) (CallPost45 env ret top regs m)
      Layout.BuildLayoutT.OutT (Stop := AbortStop)
theorem p45 (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need need45 : Nat} (hn : 1264 + need45 ≤ need)
    (h45 : Layout.BuildLayoutT.SpecT env p L.buildLayout.idx need45) : P45 env p i need
```

- **`PreT` at step 79** (the ledger's obligation "walk (42) calls 45"): `StackObj (sp top) (sp + 0x2c0) 192` by offsets and `top ≤ 0xc0000000`; the slot aligned; the bytecode `x11 = s3 = regs .x11` (`I73`) `InWin 32` from `BcT`'s `InWin 64`, aligned from `BcT`; the rows `x13 = s1`, `x14 = 6`: the second disjunct, `InWin 48` and aligned from `I73`.
- **The post**: `PostT` at `x10 = slot`, `x11 = regs .x11`, `x14 = 6` is `≠ -1 → LayT ... (regs .x12 as lm) (min 6 6)`, which is `LayW ... 6` by unfolding (`exact`, after rewriting `x14 = 6#64`; the `min` closes by definitional unfolding): confirms the earlier defence's claim that `LayW` is `LayT` word for word. The frame (`OutT` the slot, `[top - 560, top - 368)`): `Mem` by `MemOk.call_at`; the transcript by `TranscriptAtT.frame` (its words below `top - 752`; the proof's stream words owned at `top` by `Ctx.pO`, so not in the slot); `OpeningsT` by `VerifyWhirT.openings_keep` (the proof's words `+ 32`, `+ 40` owned at `top`); `BcT` by `bcT_keepF` (header owned at `top`, blocks and their members below `NEXT`). `bcT_keepF` is session 2a's `BcT.keep` (branch `formal/rv64mc-total-t6-1`, `KeepPre.lean`, not on this branch) restated over the two keep facts instead of `Agree`, under a new name so the two branches merge without a clash.
- **After the call** (one executor run, label 73 to the two exits): `x21`, `x20`, `x19` are the loads `[sp + 0x2c0/0x2c8/0x2d0]` (`rfl`); tag `≠ -1` to `I85` (`x22`, `x18` callee-saved, `I73`'s `h22`, `h18a`, `h18b`); tag `= -1` stores `-1`, `x20`, `x19` into the result (labels 216 to 218), kept by `qs_store`, then `X201` (`QS`'s `Mem`).
- Evidence: `campaign/scripts/lean-slot.sh --timeout 1800 lake build Rv64mc.Proof.WalkT.P45 Rv64mc.Proof.WalkT.P66` -> `Build completed successfully (5187 jobs).`, no warning from these modules; check about 3 s; `p45` pinned to `[propext, Classical.choice, Quot.sound]`. No `sorry` was ever written under `Rv64mc/` (probes with `sorry` ran from `runW7f-c3/`). Lines at most 120 characters (counted by characters); no em-dashes or en-dashes.
- Executor notes: `omega` again hit "maximum recursion depth" on `top - 560 ≤ a ⊢ top - 1264 ≤ a` inside `MemOk.call_at`'s out bound and `top - 752 ≤ b ⊢ top - 1264 ≤ b`; closed by `(Nat.sub_le_sub_left (by decide) _).trans h`. `Layouts.Transcript.byteSize` and `Layouts.Proof.byteSize` are atoms to `omega` inside `Apart`/`InRange`: `simp only [...]` first.

## Not done (session 3)

- `walk`'s parts `S0`..`S7` and `P48` on this branch (`S0`, `S1` and the keep lemmas are on `formal/rv64mc-total-t6-1`), `walk`'s `Table` theorem: it plugs `p45` with `LayoutT7a7.buildLayout` (env facts `hnext`, `hend`, `BuildLayoutT.tables` `InData`, `ClmulTable`, `KeccakTables` and three more `InData` words) and `p66` with `WhirT7b3.verifyStackedOpening` (`ClmulTable`, `KeccakTables`, ...), with `need` bounds `1264 + need45 ≤ need`, `1264 + need66 ≤ need`.

## Ledger rows to update (session 3)

- Row 42 (`walk`): `P45` proved (`WalkT.p45`, module `Proof/WalkT/P45`), `P66` proved (`WalkT.p66`, `Proof/WalkT/P66`).
- Obligation "walk (42) calls 45" (step 79): discharged by `WalkT.preT45_at` (through `WalkT.sealed45`).
- Obligation "walk (42) calls 66 at step 697": discharged by `WalkT.preT_at` (through `WalkT.sealed66`).
- README `Proof/` bullet (`Proof/WalkT`): `P45` (around `build_layout`), `P66` (around `verify_stacked_opening`).

## Where to look hardest (session 3)

- `preT_at`'s claims' apartness: it uses only that the slice's buffer lies below `NEXT` (heap) and the transcript and root are in the frame; a claim slice with `cap = 0` is empty, so its pointer (possibly dangling) is never asked anything.
- `post45_keep` relies on 45's `OutT` being exactly the 192-byte slot: everything else 45 writes is its own stack or fresh heap (`HoldsT`'s frame).
- `CallPost45`'s `LayW` uses `regs .x11` (walk's bytecode) for `LayT`'s `bc`, through `I73`'s `R .x19 = regs .x11`; `lm` is the argument `x12 = s4`, not asked anything by `I85`.
