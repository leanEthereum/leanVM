# Defence: batch A0 (automation for allocator sites and loops)

- **Worktree / branch:** `leanVM-t1`, `formal/rv64mc-faithful-a0`.
- **Base:** `9024c456e7` (`WFcommon` section 13).
- **Commits, oldest first:**
  - `8e08030df1` tool 1: `Auto/Site.lean`, and the re-proofs of `ord_run`, `drop_run`, `starts_run`.
  - `b2e27aa0a7` tool 2: `Auto/Loop.lean`, and the re-proof of `cnt2_ok`.
  - the commit that adds this file and `pilot-costs.md`'s section "Batch A0".
- **Brief:** the lead's message for batch A0 (two targets: allocator call sites, loop scaffolding; measure honestly).
- **Measurements:** `pilot-costs.md`, section "Batch A0".

One agent, no sub-agents (the host's budget for A0 was one). Every Lean command ran through `lean-slot.sh` with `LEAN_SLOTS=12 LEAN_SLOT_MIN_FREE=40 LEAN_SLOT_NOSCOPE=1` and a timeout. Nothing is left running.

## Summary

- **Allocator sites pay off**: four sites in three runs of `Bytecode::new`, re-proved with their statements unchanged, went from 241 to 139 proof lines (-42%) and from 220.8k to 88.1k heartbeats (-60%, the review's measurement in the committed files).
- **Loop scaffolding does not**: `cnt2_ok` went from 57 to 52 lines (-9%), `fill_ok` from 29 to 30 (+3%, not committed); heartbeats unchanged. The combinators are shipped because they cost nothing to use and remove the `k`/`j` measure bookkeeping, but waves should not expect a saving from them.

## Decision 1: site contracts for the executor, not a tactic

**What.** `Rv64mcFaithful/ProofF/Auto/Site.lean` restates each allocator contract as a *site contract*, a `HoldsTH` that a caller passes to the executor (`rv_symTH … using [...]`) in place of the raw contract:

| site contract | from | precondition (besides the ABI) | postcondition | write set | stop |
| --- | --- | --- | --- | --- | --- |
| `RustAllocSpecT.site hae hτ` | `RustAllocSpecT` | `AllocAtS env m g lv`, `8 % a1 = 0`, `a0 + a1 ≤ 2^63` | `∃ g', AllocNew env g lv τ a0 a1 a0' g' m'` | `StepW env lv sp` | `RustAllocStop g` (the model's `none`) |
| `AffSpecT.site hae hτ hA` | `AffSpecT` (inlined `GlobalAlloc::alloc`) | `AllocAtS`, `a1` the allocator's `HoleList`, the slot `a0` on the stack, `8 % a2 = 0`, `a3 + a2 ≤ 2^63` | `(∃ q g', AffNew …) ∨ AffErr …` | `StepW` and the slot's three words | none |
| `DeallocSpecTC.site hae hb hr hd hA` | `DeallocSpecTC` (inlined `GlobalAlloc::dealloc`) | `AllocAtS`, `a0` the `HoleList`, `a1 = b.addr`, `alignSize a3 = b.size`, `8 % a2 = 0` | `a1' = b.size`, `a0' = a2`, `AllocAtS env (m'.setMem A (m'.getMem A - a1')) ⟨l', used - b.size⟩ rest` | `StepW env rest sp` | none |
| `GrowSpecT.site hae hτ` | `GrowSpecT` (`grow_one`, `do_reserve_and_handle`) | `AllocAtS`, `GrowArgs` | `∃ q g', GrowNew … ∧` header words `∧ Copied` | `GrowW` | `GrowStop` |

The bundles: `AllocNew` (model equation, `AllocAt` with the block in use, fresh, inside the heap, 8-aligned, top `≤ τ + alignSize s`; `.postRel`, `.heapPost`, `.inHeap`, `.keep`, `.keepA`, `.stepW`), `AffNew` (pointer, nonzero alignment word, size word, and `AllocNew` after the caller's `used +=` for any word naming the size slot), `AffErr` (the model's `none`, the alignment word `0`), `AffNew.of_ne` and `AffErr.of_eq` (the branch the code takes on the alignment word), `GrowNew`, `free_postRel`. `AllocAtS` is `AllocAt` in a structure, `AllocAtS.keep` carries it through stores outside the static and the heap, `allocFacts` gives the executor's `omega` the four environment facts that carrying needs.

**Why.** P1's sites cost 90 to 360 lines because every caller re-read the callee's post: a `match` on the model's step over the callee's register file (`updReg (Tactic.rf …) .x1 ret`), `rust_post`/`ra_post2`/`alloc_site`/`dealloc_site` with register lookups simplified by hand in four to six arguments, `deallocPreC_of_allocAt` with a 12-line register file written out, `AllocAt` taken apart into seven components for the next callee's precondition (`try first | exact hA4.1.1 | …` in `drop_run`). A site contract does that reading once, under `HoldsTH.of_forall_frame`, so the executor hands the caller a post that is already the model's step. Three things make the executor close the rest by itself:

- `AllocAtS` is a structure: the executor unfolds every definition in a precondition (`unfoldHead?`), so `AllocAt` became seven goals; a structure is closed whole, by the hypothesis of the same memory, or carried (`transportGoal` with `AllocAtS.keep`).
- The free's post names the memory after the caller's `used -= size` (`DeallocSpecTC.site` takes the address word `A` the code stores to), so the next allocator call in the same run finds its `AllocAtS` precondition as a hypothesis: in `drop_run` the second call's precondition closed with no line of proof. That holds where the `used` store is the first store after the call; where the code stores to the stack in between (29 of the image's 176 inlined allocations, 1 of its 354 frees, review R1-1), one more line puts that store under the `used` store (`AllocAtS.under`, `AllocNew.under`).
- Alignment as `8 % a = 0` (not `a ∣ 8`, which the executor unfolds to `Nat.instDvd.1 …`), closed by `omega`.

Rejected: a tactic that recognises a site and applies `alloc_site`. The sites differ in what the code does between the call and the `used` store and in how it names words, so a tactic would either be as long as the lemmas it calls or fail on the next site; the site contract keeps the executor in charge of the code and only changes what the call gives it.

**Claims.** (1) Each site contract is implied by the contract it restates, with no new hypothesis but `env.alloc = AllocEnv.image` (which every raw contract already needs) and, for the free, `b ∈ lv`, `lv.erase b = rest`, the model's `deallocate` step named in advance, and `A.toNat = heap`. (2) No statement of an existing contract or proof changed. (3) The re-proofs keep their statements exactly.

**Evidence.**

- `lake build Rv64mcFaithful` at `b2e27aa0a7`: rc 0, 92 s wall, no warning from the new or changed modules.
- Axiom pins: every theorem of `Auto/Site.lean` and `Auto/Loop.lean` (38, since the review's fixes) has a `#guard_msgs in #print axioms`; all are within `[propext, Classical.choice, Quot.sound]`.
- Re-proofs: every theorem statement (the text from `theorem` to `:= by`) and every `def` of `Members/Run{Order,Drop,Starts,Count}.lean` is byte-identical to `9024c456e7`'s (compared by a script over `git show`); the diffs are imports, opens, module docstrings and proof bodies. Measurements: `pilot-costs.md`, "Batch A0".
- The carrying of `AllocAtS` through two stack stores is checked by an `example` in `Auto/Site.lean`; without `allocFacts` in the context it fails (tried).

### Usage

An inlined free then `__rust_alloc` in one run (`drop_run`, abridged):

```lean
  obtain ⟨l', hd', -, -, -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 (List.mem_cons_self ..)
  have hgD := F.hdea.site F.hae (b := ⟨S.toNat, alignSize (8 * (n + 2))⟩) (lv := _ :: lv) (List.mem_cons_self ..)
    (List.erase_cons_head ..) hd' eH
  have hgA := hra.site F.hae (g := ⟨l', g.used - alignSize (8 * (n + 2))⟩) (lv := lv) le_rfl
  have hA' := AllocAtS.intro hA
  rv_introT hR
  rv_symTH hp stop [1420, 1486] with [hL] using [hgD, hgA]
  -- the free's post `hret1_18 : AllocAtS env (m1.setMem … ) ⟨l', …⟩ lv` closed the second call's precondition
  · exact fun fr st r' m' hs => hstop l' (hd0 hc) hd' (by rw [← e32]; exact hs.2) fr st r' m' hs.1
  obtain ⟨g'', hN⟩ := hret3_16      -- `AllocNew …`: `hN.eq`, `hN.mem`, `hN.fresh`, `hN.lo`, `hN.hi`, `hN.al8`
```

An inlined allocation then `memset` into the block (`starts_run`, abridged):

```lean
  have ha := F.haff.site F.hae (g := g) (lv := lv) le_rfl e9     -- `e9 : (R .x9).toNat = heap`, the `used` word
  rv_symTH hp stop [1252, 1282] with [hL] using [ha, hs, hhalt]
  · exact fun fr st r' m' h2 =>
      hstop (by rw [← hsz]; exact AffErr.of_eq hret1_16 (by rw [e184, e176]) hc) fr st r' m' h2
  all_goals
    obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 (by rw [e184, e176]) (by assumption)
    have hD := hN.done (sp + 192#64) (by rw [e192, e176])    -- `AllocNew` after `used += [sp + 192]`
  …
    have hA3 := allocAt_frame hD.mem hret3_14 fun a ha => by
      rcases ha with ⟨h1, h2⟩ | ha
      · exact keepA_out hD.mem.1 (by omega)
      · exact hD.keepA (hblk a ha)
```

### A grow site (wave L1b)

Three forms, in `Auto/Site.lean` and `Auto/SiteGrow.lean`; `GrowSpecT.site` is unchanged.

- **`GrowSpecT.site`** states its pre, post and new capacity over `hdrCap`/`hdrPtr`/`oldBlocks` of the call's register file and stops with the raw `GrowStop`. Give the live set explicitly, `GrowSpecT.site (lv := lv) hG hae hτ` (it is not inferred); close its `AllocAtS` precondition with one `exact AllocAtS.intro hA`, never component by component; and in a bridge from its `GrowNew` post pass the register-file equation as `(hR2 := by rfl)`, since a bare `rfl` unifies the wrong register file.
- **`GrowSpecT.siteH`**: the same, with the stop `HeapStop env.alloc τ (alignSize (sz regs * nc regs m))`, read from `GrowStop` by `growStop_heapStop` (`GrowSpecT.summary`'s argument: `not_room_of_ovf`, `growStep_some`). A caller weakens it to its own peak with `HeapStop.mono`, or gets the `¬ Room` goal for its peak from the executor, and no longer re-derives `¬ Room` from the model's `none`.
- **`GrowSpecT.siteHdr`** (use this one): `siteH` at the caller's numbers, given `hown : oldBlocks cap ptr s = own`: the header `a`, capacity `cap`, pointer `ptr`, element size `s`, new capacity `n` and old buffer `own`. Its precondition is `AllocAtS`, `8 % al = 0`, `0 < s`, one `GrowHdr sz nc regs m a cap ptr s n` (the call's `x10 = a`, `hdrCap = cap`, `hdrPtr = ptr`, `sz = s`, `nc = n`), `HdrOk lv own sp a` and `own ⊆ lv`; its post is `∃ q g', GrowNew env g lv τ cap ptr n al s q g' m' ∧ memNat m' a = n ∧ memNat m' (a + 8) = q ∧ Copied m m' ptr q (s * cap)`; its write set is `GrowHdrW env lv own a`, which is `HeapW` with the header's two words; its stop is `HeapStop` at `alignSize (s * n)`. Keep `GrowHdr` one structure: stated as five conjuncts, the executor runs its side-goal closer on each and `spec_extend`'s `entry_ok` went from 155,583 to 413,307 heartbeats; as a structure it is left to the caller whole, closed by `⟨rfl, hcap, hptr, rfl, hnc⟩`.

```lean
  have hg := F.hres.siteHdr F.hae (g := h) (lv := live) hτ (a := R0 .x10) (s := 24)
    (n := max (max (2 * cap) (fs.length + src.length)) 4) (own_eq F hcapm)
  rv_symTH hp stop [62, 254] with [hL] using [hg]
  · exact ⟨rfl, (hdr_at F rfl hfr).1.trans hcapm, (hdr_at F rfl hfr).2, rfl, res_nc F hS0 … (by rfl) (by rfl) (by rfl)⟩
  · exact hdr_ok F                                         -- `HdrOk`'s disjunction, over `own`
  · exact res_stop F hS0 hcw hlen hle hcap64 hc hs_2       -- `hs_2 : ¬ Room env.alloc τ (alignSize (24 * n))`
```

Measured at `spec_extend`'s `do_reserve_and_handle` (`Layout/SpecExtend/Entry.lean`), `siteHdr` against `site`: `entry_ok` 155,808 heartbeats against 155,583. The bridges dropped from 183 lines to 143: `own_at` (19 lines, the header's `oldBlocks` in a later memory) became `own_eq` (4 lines, at entry); the stop's `res_stop` dropped from 60 lines to 13, since it no longer re-derives `¬ Room` from `GrowStop`; and `res_ot` dropped from 66 to 28, since the post is already in the caller's numbers. What remains is the caller's own work: `hdr_at` (the header in the call's memory, 20 lines), the new capacity in entry numbers (`res_nc`, 32 lines), and the branch condition (`res_room`, 33 lines). `Entry.lean` went from 478 lines to 447.

## Decision 2: loop combinators over `Total.loop`

**What.** `Rv64mcFaithful/ProofF/Auto/Loop.lean`:

- `loopUp n Inv hbody`: a loop counted up; `hbody j R M (hj : j < n) (hI : Inv j R M) ih`, with `ih R' M' (j + 1 < n) (Inv (j + 1) R' M')` the back edge; the measure is internal.
- `loopUpF`: the same with `FrameW W Me M`, `env.Static M` and `M.code = Me.code` as separate premises of the body and of the back edge, so the invariant states only the functional part and `rv_closeTH` discharges the three at the back edge (a write set given as `blkW` or a region of numbers reduces to `omega` there).
- `loopUpA`: `loopUpF` with `AllocAtS env M g lv` carried as well.
- `next_lt`, `last_eq` (and primed): an up-counter's branch condition, as the executor leaves it (`¬ ofNat n = ofNat j + 1#64`), to `j + 1 < n` or `j + 1 = n`.

Usage (`cnt2_ok`, abridged):

```lean
  have H := loopUpF (env := env) (p := p) (Q := Q) (fn := i) (pc := 1252) (rv := ret) (top := top) (rest := rest)
    (W := blkW (R0 .x27).toNat (8 * (n + 2))) (Me := Me) (n := d)
    (fun j R M => KeepS R0 R ∧ R .x18 = R0 .x18 ∧ R .x11 = BitVec.ofNat 64 (8 * (d - j)) ∧
      (R .x12).toNat = O.toNat + 8 * j ∧ StartsAt (n + 1) M (R0 .x27) (cntG (fk ky (List.range d)) j))
    fun j R M hjd hI hF hSt hcode ih => by
      …
      rv_symTH hp stop [1252, 1282] with [_hL]
      · …
        refine ih _ _ hlt ⟨⟨rfl, …⟩, rfl, ?_, e8, ?_⟩ ?_ ?_ ?_
        · …
        all_goals rv_closeTH       -- the frame, the static data, the code map
```

**Why.** P1 attributed most loop cost to scaffolding. Measured here, the scaffolding is a small share: the frame, static and code parts and the `k`/`j` bookkeeping were 5 to 15 lines of loops of 30 to 60, and the rest is the functional invariant and address arithmetic, which no combinator reaches. Rejected: a macro that generates the invariant's frame and register parts from a register list (`List.Forall` over `[.x2, .x8, …]`): the executor reads register facts only as plain equations, so the macro would have to expand to the same conjunction the proofs write now.

**Claims.** (1) `loopUp`, `loopUpF`, `loopUpA` are proved from `Total.loop` with no new hypothesis. (2) The re-proof of `cnt2_ok` keeps its statement. (3) The loop target does not pay off at the level the brief hoped (the measurements are in `pilot-costs.md`).

**Evidence.** As for decision 1 (build, pins). `fill_ok`'s trial re-proof checked (no `sorry`) and measured, then left out because it saved nothing.

## Not done

- **A grow site re-proved.** `GrowSpecT.site` is built and pinned (since the review: `GrowNew` also gives the new buffer's membership, bounds, alignment and the top's bound, and the precondition takes `8 % al = 0`), but the two `grow_one` sites of `Group/GGrow.lean` (499k and 791k heartbeats, about 300 lines each) were not re-proved: no measurement of its saving. A wave that uses it first should report its lines and heartbeats.
- **`finish_grow` and drop-glue calls.** No site contract: `finish_grow` is called only by the grow templates, whose contracts are proved; a call of a drop (`DropSpecT`, `ContractTH.call`) already returns `HeapPost`. The inlined free inside a drop's glue is `DeallocSpecTC.site`.
- **`HeapPost` composition.** `AllocNew.postRel`, `AllocNew.heapPost` and `free_postRel` give each step's `PostRel`; chaining them along a function is still `PostRel.trans`/`HeapPost.trans` by hand.
- **The IV's six sites** (`Front/Iv.lean`, 552 lines) were not re-proved: three runs were enough to measure the class, and `iv_pre` alone is 306k heartbeats.

## What each wave should now do differently

- At an allocator call, pass the site contract to the executor: `hra.site hae hτ` (`__rust_alloc`), `F.haff.site hae hτ hA` (inlined alloc), `F.hdea.site hae hb hr hd hA` (inlined free, its model step `hd` named first, from `deallocate_canon`), `hG.site hae hτ` (a grow); put `AllocAtS.intro hA` in the context before the run; if the code stores to the stack before the call, also `obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hw`.
- After the run: `obtain ⟨g', hN⟩ := hret_16` (an `AllocNew`), or for the inlined alloc `AffErr.of_eq` in the halt branch and `AffNew.of_ne` then `hN.done` elsewhere. Do not unfold the raw posts, do not write `updReg (Tactic.rf …)` register files, do not split `AllocAt` into components.
- In new statements, name an allocation's result as `AllocNew env g lv τ s al q g' M` (one hypothesis) rather than the allocator, freshness, bounds and alignment separately.
- A store into a fresh block: `hN.keepA` (the allocator kept) and `hN.stepW` (inside the caller's write set of the old live set).
- Where the code stores to the stack between the call's return and its `used` store (for example `Main.lean`'s instruction 187, `RingSwitch/RingSwitch.lean`'s 312 and 334, `Keccak/Open.lean`'s 52), the executor's memory is `(m'.setMem s w).setMem A v`, not the post's `m'.setMem A v`, and its closer does not bridge them. Close the next call's `AllocAtS` precondition with `hpost.under (by omega) (by omega)` (the store's address below the static or above it, and outside `[bottom, top)`, from `allocFacts env hw` and the address's `toNat`), and read an `AffNew.done` result with `(hN.done w hw).under …`. If the code reloads `used` after the stack store, rewrite that read first with `MachineState.getMem_setMem_ne`.
- A free's new top: `free_hi hA.1 hb hd : l'.hi ≤ g.list.hi`.
- Facts every branch of a run needs go in `have`s before `rv_symTH`: after it, `have` applies to the first goal only.
- Loops: `loopUpF` is optional. It removes the measure's bookkeeping and the frame, static and code parts of the invariant, which `rv_closeTH` then closes; it does not shorten the functional part, which is where a loop's cost is.
