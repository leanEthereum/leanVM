module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.Seams
public import Bridge.ProverAsm.Statement.Runtime.Pool
public import Bridge.ProverAsm.Statement.Runtime.Tls

/-!
# `step_sums`' `BitFold`s dispatch: the site's contracts (x86-64), open hypotheses

`step_sums` (`crates/prover/keccak_gkr/src/open.rs`) builds a `BitFold` per group by
`parallel::map_collect(groups.len(), |i| BitFold::new(&row(i)))`: a `for_each` over the groups
whose task `i` writes `BitFold::new(row_i)` into slot `i` of the output's buffer, 56 bytes a slot
(`imulq $56`, directive `707`). `Witness::prove` inlines the dispatch (directives `743`–`880`):
it publishes the job (`foldsJob`) and calls `drain`, or, with fewer than two tasks or threads, calls
the trampoline `foldsTramp` itself on `[0, n)`.

The job's environment, as the code lays it out in the frame (`FoldsLayout`, `FoldsMem`):

- `data` (`e`, code `328`, stored at `742`) holds the `for_each` closure's address `clo` (code `240`,
  `738`); the closure captures `&base` (code `168`, `736`–`738`) and `&f` (code `176`, `739`–`740`);
- `base`'s word (`bp`) is the output's buffer `buf` (`malloc(56 n)` or the dangling `8`);
- `f`, `step_sums`' closure, captures `&groups` (code `88`, `703`–`704`) and `&weights` (code `1032`,
  `705`–`706`);
- `groups`, a `Vec<(usize, &[usize])>`: its buffer `gp` at `8` and length `n` at `16`; entry `i` at
  `gp + 24 i`: the table `k`, the slots' pointer `sps[i]` and their count;
- `weights`, `[&[F192]; 2]` at `wa`: slice `k`'s pointer at `16 k`, its length at `16 k + 8`.

Task `i` reads group `i`'s table `k` and slots and writes `BitFold::new(row)` into slot `i`, `row`
the `64` weights of each slot (`ProverAsm.Model.KeccakGkr.groupRow`). `BitFold::new` allocates two
blocks (`ProverX64V3Clmul.BitFold.NewPost`), so the claims allocate.

## The open hypotheses

Two site contracts, one per entry of the dispatch's claims, with the same postcondition
(`FoldsPost`): every slot holds its group's `BitFold` (`FoldAt`), whose two blocks (`foldBl`) are
handed out by the dispatch (live, new or an old scratch line, none of the new lines, pairwise
apart); memory changes only on the scratch stack, in the buffer and in the memory the runtime may
change (`RtMem`), and for `drain` the pool's counter; the runtime stepped (`RtStep`).

- `FoldsInlineSpec`: the trampoline called on `[0, n)` by the dispatching thread (worker `w0`);
- `FoldsDrainSpec`: `drain(pool)` with the job published (`DrainPre`).

They should follow from the proved and stated contracts: the trampoline's `JobSpec` (the machine
proof of `for_each<map_collect<BitFold, step_sums::{closure}>>`'s trampoline, from
`ProverX64V3Clmul.BitFold.NewSpec`, `malloc`, `memcpy` and `free`), `drain`'s `DrainSpecRaceFree`,
and a site argument for an allocating job: an `UpToBlocks` renaming `Same` of the blocks
`BitFold::new` hands out, the claims' footprints (`Confined`: the claim's slots and its blocks),
`RaceFree` with no atomic word, `CommuteUpTo Same`, and `ProverAsm.Runtime.stepFolds_deterministic`
for the slots. No site lemma for a job whose claims allocate exists yet; these two hypotheses state
its conclusion, no stronger than `DrainPost`'s frame (`DrainFrame`) and `ClaimPost`'s, so that a
later proof replaces them without touching the machine proof that uses them.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open ProverAsm.Runtime
open ProverAsm.Statement (SliceAt F192At)
open ProverAsm.Statement.Commit (UsizeAt)
open ProverAsm.Statement.TranscriptTier (Region)

@[expose] public section

/-- The trampoline: the `call` of `map_collect`'s `for_each` closure for `step_sums`' `BitFold`s. -/
def foldsTramp : Label :=
  "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB4_11map_collectNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul8bit_fold7BitFoldNCINvNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul4open9step_sumsKj2_Es_0E0E0B1Y_"

/-- The closure's vtable (`787`). -/
def foldsVt : Label := ".Lanon.1c3fde9392cb6b7d548c96c127253740.16"

/-- **The folds job's layout**: the environment's words, the groups and the weights. -/
structure FoldsLayout where
  /-- The job's `data`: the word holding the `for_each` closure's address. -/
  e : BitVec 64
  /-- The `for_each` closure: `&base` at `0`, `&f` at `8`. -/
  clo : BitVec 64
  /-- The word holding the output's buffer. -/
  bp : BitVec 64
  /-- `step_sums`' closure: `&groups` at `0`, `&weights` at `8`. -/
  f : BitVec 64
  /-- The output's buffer, 56 bytes a slot. -/
  buf : BitVec 64
  /-- `groups`' `Vec` and its buffer. -/
  gv : BitVec 64
  gp : BitVec 64
  /-- The groups: the table and the slots. -/
  gs : List (Nat × List Nat)
  /-- Each group's slots' pointer. -/
  sps : List (BitVec 64)
  /-- The two weight slices' fat pointers, their pointers and their elements. -/
  wa : BitVec 64
  wps : List (BitVec 64)
  wts : List (Array LeanVM.Parameters.E)

namespace FoldsLayout

/-- The task count, the groups'. -/
abbrev n (y : FoldsLayout) : Nat := y.gs.length

/-- A group's row: the `64` weights of each of its slots in its table. -/
def row (y : FoldsLayout) (g : Nat × List Nat) : Array LeanVM.Parameters.E :=
  ProverAsm.Model.KeccakGkr.groupRow (y.wts.getD g.1 #[]) g.2

end FoldsLayout

variable [Kraken.Labels]

/-- The job: the environment `e`, the vtable, `n` tasks, the trampoline. -/
def foldsJob (y : FoldsLayout) : Job :=
  ⟨y.e, addrOf foldsVt, y.n, Kraken.label! foldsTramp⟩

/-- **The job's memory** `d`: the environment's words, the groups (`GroupsAt` with the slots'
pointers `sps`) and the two weight slices (`F192`s, 24 bytes each); the buffer `56 n` bytes of data
memory that do not wrap around. -/
structure FoldsMem (y : FoldsLayout) (d : DataMem) : Prop where
  e : WordAt d y.e 8 y.clo.toNat
  clo : WordAt d y.clo 8 y.bp.toNat ∧ WordAt d (y.clo + 8#64) 8 y.f.toNat
  bp : WordAt d y.bp 8 y.buf.toNat
  f : WordAt d y.f 8 y.gv.toNat ∧ WordAt d (y.f + 8#64) 8 y.wa.toNat
  gv : WordAt d (y.gv + 8#64) 8 y.gp.toNat ∧ WordAt d (y.gv + 16#64) 8 y.n
  sps : y.sps.length = y.n
  groups : y.gp.toNat + 24 * y.n ≤ 2 ^ 64 ∧
    ∀ i < y.n,
      UsizeAt d (y.gp + BitVec.ofNat 64 (24 * i)) (y.gs.getD i (0, [])).1 ∧
      UsizeAt d (y.gp + BitVec.ofNat 64 (24 * i + 8)) (y.sps.getD i 0).toNat ∧
      UsizeAt d (y.gp + BitVec.ofNat 64 (24 * i + 16)) (y.gs.getD i (0, [])).2.length ∧
      UsizesAt d (y.sps.getD i 0) (y.gs.getD i (0, [])).2
  wts : y.wps.length = 2 ∧ y.wts.length = 2 ∧
    ∀ k < 2,
      WordAt d (y.wa + BitVec.ofNat 64 (16 * k)) 8 (y.wps.getD k 0).toNat ∧
      WordAt d (y.wa + BitVec.ofNat 64 (16 * k + 8)) 8 (y.wts.getD k #[]).size ∧
      SliceAt 24 8 (F192At fun _ ↦ True) d (y.wps.getD k 0).toNat (y.wts.getD k #[]).toList
  buf : Mapped d y.buf (56 * y.n) ∧ NoWrap y.buf (56 * y.n)

/-- **The job's bytes**: the environment's words, the groups' `Vec`, buffer and slots, the weights'
fat pointers and elements, and the output's buffer. -/
def FoldsJ (y : FoldsLayout) (q : BitVec 64) : Prop :=
  InRange y.e 8 q ∨ InRange y.clo 16 q ∨ InRange y.bp 8 q ∨ InRange y.f 16 q ∨
    InRange y.gv 24 q ∨ InRange y.gp (24 * y.n) q ∨
    (∃ i < y.n, InRange (y.sps.getD i 0) (8 * (y.gs.getD i (0, [])).2.length) q) ∨
    InRange y.wa 32 q ∨
    (∃ k < 2, InRange (y.wps.getD k 0) (24 * (y.wts.getD k #[]).size) q) ∨
    InRange y.buf (56 * y.n) q

/-- The bytes the job reads: `FoldsJ` but the buffer. -/
def FoldsR (y : FoldsLayout) (q : BitVec 64) : Prop :=
  InRange y.e 8 q ∨ InRange y.clo 16 q ∨ InRange y.bp 8 q ∨ InRange y.f 16 q ∨
    InRange y.gv 24 q ∨ InRange y.gp (24 * y.n) q ∨
    (∃ i < y.n, InRange (y.sps.getD i 0) (8 * (y.gs.getD i (0, [])).2.length) q) ∨
    InRange y.wa 32 q ∨
    (∃ k < 2, InRange (y.wps.getD k 0) (24 * (y.wts.getD k #[]).size) q)

/-- The blocks the `BitFold`s `tns` hold, group by group. -/
def foldsBl (y : FoldsLayout) (tns : List (BitVec 64 × BitVec 64)) : List Region :=
  (y.gs.zip tns).flatMap fun x ↦ foldBl (y.row x.1) x.2

/-- **The dispatch's postcondition** from `m` to `m'`, `S` bytes of the caller's stack, `X` bytes
the entry itself may write besides (`drain`'s counter): the callee-saved registers and data memory
kept, the direction flag clear; for some runtime state `σ'`, workers' lines `lines'` and blocks
`tns`, the runtime stepped (`RtStep`); slot `i` holds group `i`'s `BitFold` with blocks `tns[i]`;
its rows of `8` to `128` bytes; the blocks live in `σ'`, handed out during the dispatch (not live in
`σ`, or an old scratch line), none of the new lines, pairwise apart; memory changed only on the
scratch stack, in `X`, in the buffer and in the memory the runtime may change (`RtMem`). -/
def FoldsPost (S : Nat) (X : BitVec 64 → Prop) (rt : Runtime) (σ : RtState) (T : Nat)
    (tbs : Nat → BitVec 64) (off : Nat) (lines : Nat → BitVec 64 × Nat) (y : FoldsLayout)
    (m m' : MachineData) : Prop :=
  Saved m m' ∧ m'.df = false ∧
    ∃ (σ' : RtState) (lines' : Nat → BitVec 64 × Nat) (tns : List (BitVec 64 × BitVec 64)),
      tns.length = y.n ∧
      RtStep rt T tbs off σ lines σ' lines' m m' ∧
      (∀ i < y.n,
        FoldAt m'.dmem (y.buf + BitVec.ofNat 64 (56 * i)) (y.row (y.gs.getD i (0, [])))
          (tns.getD i (0, 0)).1 (tns.getD i (0, 0)).2 ∧
        0 < (y.row (y.gs.getD i (0, []))).size / 8) ∧
      (∀ b ∈ foldsBl y tns, b ∈ σ'.live ∧ (b ∉ σ.live ∨ ∃ i < T, b = lineBlock (lines i)) ∧
        ∀ i < T, b ≠ lineBlock (lines' i)) ∧
      (foldsBl y tns).Pairwise (fun a b ↦ Apart a.1 a.2 b.1 b.2) ∧
      SameOutside m.dmem m'.dmem (fun q ↦ scratch m S q ∨ X q ∨ InRange y.buf (56 * y.n) q ∨
        RtMem σ T lines m.dmem q)

/-- What both entries take of memory and the runtime, with `S` bytes of stack: the job's memory,
the runtime's state, the workers' scratches, the job's bytes and the stack off the runtime's state,
the stack none of the job's bytes, the buffer apart from what the job reads. -/
def FoldsMemPre (S : Nat) (rt : Runtime) (σ : RtState) (T : Nat) (tbs : Nat → BitVec 64)
    (off : Nat) (lines : Nat → BitVec 64 × Nat) (y : FoldsLayout) (m : MachineData) : Prop :=
  FoldsMem y m.dmem ∧ RtAt rt σ m.dmem ∧ TlsScratch σ T tbs off lines m.dmem ∧
    (∀ p, FoldsJ y p ∨ scratchRet m S p → OffRt σ T tbs off lines p) ∧
    (∀ p, scratchRet m S p → ¬ FoldsJ y p) ∧
    ∀ p, InRange y.buf (56 * y.n) p → ¬ FoldsR y p

end

@[expose] public section
variable [Host]

/-- **The trampoline on `[0, n)`**, called by the dispatching thread (`WORKER_ID` `w0 < T` at
`cell`), with `S` bytes of stack: open hypothesis (see the module's docstring). -/
def FoldsInlineSpec (rt : Runtime) (S T : Nat) (tbs : Nat → BitVec 64) (off : Nat)
    (cell : BitVec 64) : Prop :=
  ∀ σ lines y w0, SpecOrStop (Kraken.label! foldsTramp)
    (fun m ↦ reg m .rdi = y.e ∧ reg m .rsi = 0#64 ∧ reg m .rdx = BitVec.ofNat 64 y.n ∧ 0 < y.n ∧
      StackOk m S ∧ (rspOf m).toNat % 16 = 8 ∧ m.df = false ∧ WordAt m.dmem cell 8 w0 ∧ w0 < T ∧
      FoldsMemPre S rt σ T tbs off lines y m)
    (FoldsPost S (fun _ ↦ False) rt σ T tbs off lines y)

/-- **`drain(pool)` on the published folds job** (`DrainPre` from the counter `0`), with `S` bytes
of stack for the claims and `drainFrame` for itself: open hypothesis (see the module's docstring). -/
def FoldsDrainSpec (rt : Runtime) (S T : Nat) (tbs : Nat → BitVec 64) (off : Nat)
    (cell : BitVec 64) : Prop :=
  ∀ σ lines y w0, SpecOrStop (Kraken.label! drainLabel)
    (fun m ↦ DrainPre S T (foldsJob y) cell 0 w0 m ∧ FoldsMemPre (S + drainFrame) rt σ T tbs off lines y m)
    (fun m m' ↦ FoldsPost (S + drainFrame) (InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8)
      rt σ T tbs off lines y m m')

end

end ProverX64V3Clmul.KeccakGkr.Prove
