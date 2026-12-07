# How to prove a function

This note is for repairing or extending the machine-code proofs of the image after a change to `crates/verifier` or the guest. Paths are relative to `formal/rv64mc`. Worked examples: `Rv64mc/Proof/Alloc/` (leaves: `Halt.lean` in a few lines, `AllocateFirstFit` and `Deallocate` with loops) and `Rv64mc/Proof/BytecodeNew/` (an allocating function with loops, cut into parts). `notes/heap-framework.md` gives the heap model's design.

## What a proof consists of

Every function the entry reaches has a generated template `Rv64mc/Gen/Tmpl/<M>.lean` (namespace `Rv64mc.Gen.<M>`): a structure `Link` holding every value that depends on where code and data sit (each callee's index and entry, each call site, each data reference), `tmpl L`, the lifted body over those fields, and `Link.WF`, what the link step proves of them. The link module `Rv64mc/Gen/Link/<P>.lean` (the `link` column of `Rv64mc/Gen/index.tsv` names it) holds the image's `link`, `tmpl_eq : (liftProg fns)[Idx.<M>]? = some (tmpl link)` and `wf : Link.WF (liftProg fns) link`. `Rv64mc/Gen/` is gitignored and written by `scripts/regen.sh`; never edit it.

A function's proof lives in `Rv64mc/Proof/<Area>/` in three layers:

- **The contract**: a `def` over `HoldsTH` or one of the shapes below, with its `Pre`, `Post`, write set, peak and drift. A contract other modules use goes in `Rv64mc/Proof/Shared/Contracts/<Area>.lean` (`ClmulC`, `EMulC`, `ReadOk`, `DstOk`, `MemcpyGH`); a function's own definitions and cut predicates go in `<Fn>Defs.lean` or `<Fn>/Defs.lean` (`Alloc/AllocateFirstFitDefs.lean`, `BytecodeNew/Cut.lean`). Representations of Rust values in memory (`VecAtH`, `EAtH`, `EVecAtH`) are in `Proof/Shared/Repr/`.
- **The proof over the template**: `theorem total` (or `<fn>_total`) in `<Fn>.lean`, its parts in `<Fn>/<Part>.lean`. It takes `hp : p[i]? = some (tmpl L)`, `hL : L.WF p`, each callee's contract at `L.<callee>.idx` as a hypothesis, each table it reads as `DataRef.Words env L.d_<key> d_<key>_words`, and a stack bound `frame + needC ≤ need` with `need` a parameter. It names no address, index or stack size of the image, so it survives any change that leaves this function's template alone. A proof never imports `Rv64mc/Gen/Needs.lean`.
- **The image theorem**: `total_image` in `<Fn>Image.lean`, the contract at `liftProg Gen.fns` and `Gen.Idx.<M>`, from `Gen.<M>.tmpl_eq`, `Gen.<M>.wf` (or its fields, such as `wf_d_ALLOCATOR`), the callees' image theorems, and `Gen.Needs.<M> ≤ need` (`HoldsTH.mono_need` lifts a proof at a smaller stack). Its only open hypotheses are environment facts (`env.alloc = AllocEnv.image`, data words in `env.data`) and the contracts of callees it does not prove at the image. Every image theorem carries its axioms pin, `/-- info: '…' depends on axioms: [propext, Classical.choice, Quot.sound] -/ #guard_msgs in #print axioms …`. See `Alloc/AllocateFirstFitImage.lean`, `Drop/DropGlueClaimImage.lean`, `Main/TotalImage.lean`.

Before writing a lemma, search `Proof/Shared/`, `Proof/Heap/`, `Proof/Auto/`, `Rv64mc/CoreH/` and `Rv64mc/Heap/`. A helper another function could use goes in `Proof/Shared/Lemmas/<topic>.lean`, never copied into a second proof. Split a long proof across modules so that Lake caches the finished parts.

## Contract shapes

All are in `Rv64mc/CoreH/Contract.lean` (read its header), over `HoldsTH` (`Rv64mc/CoreH/HoldsT.lean`) with a write set. `Pre` and `Post` take the ghost live set `live`, the owned blocks `own` and the top bound `τ` first.

| shape | use it when the function | heap post | stop |
| --- | --- | --- | --- |
| plain `HoldsTH`, write set `fun regs m a => StackW env (regs .x2) (Out regs m) a` (`MemsetGH`, `KeccakH`) | reaches no allocator | none: a caller keeps `AllocAt` by `allocAt_keep` when `Out` misses the allocator's static and the live blocks, and calls it through `HoldsTH.call_keep`, `HoldsTH.call_keep_apart` | none, or exactly `fun _ _ r' _ => r' .x10 = 2 ∧ Fail regs m` |
| `ScopedTH` | frees everything it allocates, returns no block and frees none it is given | `live' = live`, drift 0 | `HeapStop` at its peak `P` |
| `ContractTH` | returns a block, regrows one it is given (`&mut Vec`) or frees one (`own`) | `HeapPost` at drift `D` | `HeapStop` at `P` |
| `ContractXTH`, `ScopedXTH` | may panic on inputs meeting `Pre` | as above | `a0 = 2 ∧ (¬ Room ∨ Fail)` |
| `ContractH`, `ScopedH` (under `Room`) | only where the total form needs a model lemma that does not exist (the sort loop of `Bytecode::new`) | as above | none |

- Default to the total forms; the no-abort form follows (`ContractTH.toH`, `ScopedTH.toH`, `ContractXTH.toH`).
- Posts are the Model's value, case by case and two-sided. For a `Result`: `Ok` with the Model's value where the Model succeeds, `Err` (its tag pinned) exactly where it fails. For a plain value whose mirror is `Option`: `∃ v, Model = some v ∧ result = v`, never `∀ v, Model = some v → result = v`. A `Fail` is exactly the Model's failure on the arguments, and `Post` implies `¬ Fail`. A Rust-only panic where the Model falls back may be a `Fail` only with a stated Model lemma that it is unreachable on decodable input.
- Every conjunct of `Pre` must hold at every call site (read each caller's template: a frame slot, a heap vector, an empty vector, a static table), and every `Post` must give what each caller needs afterwards, inside its loops too.
- Calls go through `ContractTH.call`, `ScopedTH.call`, `ContractXTH.call` (and the `H` forms). Allocator calls go through `Proof/Auto/Site.lean`'s site forms (`AllocAtS`, `AllocNew`; at a grow, `GrowSpecT.siteHdr` in `Proof/Auto/SiteGrow.lean`) or `alloc_site`, `alloc_site_err`, `dealloc_site` (`Proof/Heap/Step.lean`). A callee's stop is discharged into the caller's at a peak at least as high (`HeapStop.mono`).

### Rules every contract follows

- A region the function writes, itself or through a callee, needs `DstOk` or ownership in `Pre`, not only `ReadOk`. Every region it loads through needs a window fact (`ReadOk`, `inWindow`, a stack bound): `KeptH` is not a window.
- Never constrain an empty buffer's pointer: `VecAtH` says nothing of a capacity-0 `Vec`'s pointer, so every alignment or window condition on it sits inside the nonempty case (`xs = [] ∨ …`).
- Every buffer read with a doubleword load has its alignment in `Pre`. Every region an allocating function writes or keeps reading across its allocations is `OffFree` (`Proof/Shared/Contracts/Mem.lean`), which also excludes the allocator's static.
- Every slot the code writes (`sret`, an out-pointer) is apart from every region the post restates: `xs = [] ∨ a + slotSize ≤ b ∨ b + |xs|·sz ≤ a`.
- A loop tested at the bottom runs its body once before its exit test: `Pre` excludes the empty case or gives what the first iteration reads.
- A contract that frees or consumes `own` asks `own.Nodup`. A function that may grow a buffer pins its capacity in the post. A callee that keeps a structure its caller passes again (a transcript, a `Vec` header) states in its post that the structure's addresses and representation are unchanged, so the caller can chain calls.
- Keep work separable by end theorem: what only `BoolVerdict` needs (budget sufficiency, `Fail` unreachable on decodable input, the room bound at `maxInputWords`) and what only `CompleteVerdict` needs (the `Err` side's Model equality) go in named lemmas; the `Ok` side and memory safety never use them.

## Heap and allocator

- **Summary, not trace.** The heap post is `HeapPost`: some ghost allocator in memory (`AllocAt`, `GhostOk`, `Rv64mc/Heap/Frame.lean`) whose live set is a `PostRel` of `live`. Name `live'` as a list expression (`live' ~ bufs ++ live.diff own`, or `live' = live` when scoped). An exact trace of the model only where summaries compound (`BytecodeNew`'s `newFullT`).
- **Provenance.** Every block a contract returns or regrows is in `bufs`, in `live'`, and fresh or recycled (`b ∉ live ∨ b ∈ own`); the result's representation takes those blocks as arguments, so a caller can hand them on (`HeapPost.trans`'s side condition) or free them (`deallocPreC_of_allocAt`). An empty `Vec` owns no block. A consumed block is in `own` and gone from `live'`.
- **Peak and drift.** `P` and `D` are `Nat` functions of the arguments, charging `alignSize` (`Rv64mc/Heap/Llff.lean`) for every allocation, never a raw size; growth loops are charged geometrically. Show the peak below the heap at the shapes the callers use, or the contract is vacuous.
- **Freeing.** `Proof/Shared/Lemmas/Free.lean` (`free_step`, `free_site`, `HS`) frees blocks in use on the image's allocator for any caller.

## Cutting a large function

- One executor run's cost grows much faster than its length. Cut a long function into parts at loop heads and after calls, each with a handful of calls; cut sooner where a part's heartbeats climb.
- A cut predicate is a `def` over the register file `R` and memory `M` at one label (`BytecodeNew/Cut.lean`'s `OutHd`, `BlkIn`, `GInv`; `BytecodeNew/Head.lean`'s `Hd`, `HdOut`): the registers the rest reads, the frame slots, the allocator in memory with the blocks in use named, the Model's state so far, `FrameW` from the region's entry memory, `env.Static M` and `M.code = M0.code`. Label `k` of a template is the executor's pc `2k`.
- A part is in continuation form, from the next cut's continuation to this cut's, its fixed facts bundled in a structure (`Fx`). `BytecodeNew/Head.lean`'s `head_ok` takes `hx : ∀ R M, HdOut … R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 840, ret, top⟩ :: rest, R, M⟩` and proves `∀ R M, Hd … R M → … ⟨⟨i, 796, ret, top⟩ :: rest, R, M⟩`. The composition (`BytecodeNew/Total.lean`) chains the parts. Parts may be stated as `def <Name>Goal : Prop` (`Proof/Whir/StackedOpening/Parts.lean`).
- A loop is `Total.loop` with a `Nat` measure that strictly decreases (`BytecodeNew/Count.lean`, `Proof/Mem/Memcpy/Loop.lean`). A part goal must not prove itself: state a loop goal with the index outside and the continuation at the next index only, never with a continuation hypothesis that is the goal's own conclusion.
- **A cut states every word the next part reads.** Check it with `scripts/liveness.py`: `python3 -I scripts/liveness.py Rv64mc/Gen/Tmpl/<M>.lean --cuts <Cut.lean> LABEL:Pred …` reports, at each cut label, the live registers and the frame slots loaded before their next store that the predicate does not mention, and exits 1 on a gap (`--dead FILE` lists what is dead on purpose, `--frees NAME` the capacity words a constant-size free needs pinned; the script's header lists every option). A constant-size free needs the capacity word equal to that constant, not `∃ cap ≥`.
- **A cut's facts are derivable and keepable, not only true**: every capacity, bound or length a later access needs, stated and derived from a callee post or a check on the path; every content fact tied to an owned live block, the frame or static data, so that callee frames and own stores keep it; every pointer into static data with its window and alignment; the frame stating the static data and the code as at entry. No cut sits between a `set x1` and the indirect call it feeds.

## The executor

- `rv_autoTH hp stop [pcs] through [heads] with [facts] using [contracts]` opens a contract and steps from the entry; `rv_symTH` steps from a state; `rv_introT h` puts a cut's facts into the register file; `rv_closeTH` closes side goals (`Rv64mc/TacticH/SymTH.lean`, `Rv64mc/Tactic/SymT.lean`). `rv_frameTH`, `rv_staticTH`, `rv_windowsTH` run one walker each and leave what they cannot close.
- `set_option rv_sym.heap true in` goes before a theorem that stores outside its own stack, calls with an `sret` or reads heap objects after stores; `set_option rv_sym.bind N in` keeps deep callee results as `hret` equations.
- Pitfalls: `clear` a branch's bit-vector equation before the next `rv_symTH`; no blanket `simp` over register files or memory after a call (read registers with `Tactic.rf_get_xN`, update with `Tactic.rf_set_xN`); never wrap `rv_closeT` or `rv_closeTH` in `try`, since a rolled-back attempt leaves the kernel an unknown constant; no `simp` with `BitVec.toNat_ofNat` on a literal near `2^64` (use `toNat_neg`, `Proof/Heap/Step.lean`, with `rfl`); keep closed `Nat` sums of budget constants as functions of their atoms, never unfolded under `omega` (`linarith` where `omega` recurses too deeply); `congr 1` on `getMem` goals recurses (use an address equality and `rw`); after a run, carry the register file to the next cut through a lemma instead of unifying register files.
- Speed: build the continuation from the cut's hypotheses, then clear them before `rv_introT`; stash the facts a run does not need in an `@[irreducible]` wrapper (`Stash`, `Proof/Whir/RingWeight/Lemmas.lean`) and `clear` them, since the closers' `omega` reads the whole context; seal a callee's pre and post as irreducible definitions read by lemmas.

## Heartbeats

Raise `maxHeartbeats` per declaration only, never per file: `set_option maxHeartbeats N in` directly before it, with a `--` comment giving the reason (what the declaration covers: one executor run, its calls and loops) and no number. Measure with `#count_heartbeats in` under `set_option Elab.async false` (asynchronous elaboration charges the statement elsewhere), and raise to about one and a half times the use; never copy a limit from another proof. A declaration that needs a large raise is cut smaller instead.

## Trust

No `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide` or `implemented_by`. Callee contracts are hypotheses, never axioms. Never weaken your own statement to dodge a callee's: if a callee's contract is false or unusable, show it (a concrete run checked by the kernel) and correct the callee's statement.

## Repairing after `scripts/regen.sh`

After a change to `crates/verifier` or `guest/`, run `scripts/regen.sh` (and `scripts/type-layouts.sh` if a type changed). `regen.sh` prints the templates that changed, were added or were removed (`gen.py --diff` over `Rv64mc/Gen/hashes.tsv`). Then run `lake build Rv64mc` under a `timeout` and repair each failure at the layer that owns it.

What does not change: a template whose function's own code and callees' names are the same keeps its hash, its `Link` fields and every proof over it, wherever the function sits in the image. Indices, entries, call-site offsets, data addresses and stack needs live only in `Rv64mc/Gen/Link/`, `Index.lean` and `Needs.lean`, so moved code rebuilds the link modules and the image theorems, not the proofs over templates.

What changes, and where it breaks:

- **A changed template** (its code, or a callee renamed): its proof over the template. Labels and pcs move (a part's `⟨⟨i, 840, …⟩ …⟩`, a `stop [pcs]`, a cut's label in its docstring), and registers and frame offsets may change. Diff the old and new `Rv64mc/Gen/Tmpl/<M>.lean`, move each cut to the corresponding label, rerun `scripts/liveness.py` on the cuts, then fix the parts in order.
- **Link fields**: a callee or site added or removed changes `Link` and `Link.WF`. A data reference is named by its symbol or by a hash of its bytes (`d_c9_3a1b317b`), so a table whose content changes gets a new field name and new `_words`, and so does `tables L`.
- **Layouts**: offsets and sizes come from `Gen.Layouts` (`Rv64mc/Gen/Layouts.lean`, from `layouts.txt` by `scripts/type-layouts.sh`). Proofs name them, never a literal offset, so a reordered field breaks only where a proof unfolds the constant.
- **Image theorems**: `Gen.Idx.<M>` and `Gen.Needs.<M>` are names, but an explicit stack sum (`BytecodeNew/Total.lean`'s `needNew`), a literal data address (`(0xa0000fc0#64, …) ∈ env.data`) or the allocator's address (`AllocEnv.image`'s `heap` in `Rv64mc/CoreH/Env.lean`, repeated as a literal where a proof needs the allocator's numbers) is updated by hand from the new `Rv64mc/Gen/Link/` modules and `Rv64mc/Gen/Image.lean`.
- **The Model**: a Rust change that alters behaviour changes `Rv64mc/Model/`, and every post that states the Model's value.
