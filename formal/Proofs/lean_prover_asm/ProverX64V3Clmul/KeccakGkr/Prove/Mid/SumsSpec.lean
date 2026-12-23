module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.Seams
public import Bridge.ProverAsm.Statement.Runtime.Pool
public import Bridge.ProverAsm.Statement.Runtime.Tls
public import ProverX64V3Clmul.KeccakGkr.Prove.Contract

/-!
# `step_sums`' sums dispatch: the site's contracts (x86-64), open hypotheses

`step_sums` (`crates/prover/keccak_gkr/src/open.rs`) fills `out = vec![[F192::ZERO; K]; n]` by
`parallel::chunks_mut(&mut out, STEP_CHUNK.min(n), |chunk, sums| …)`: a `for_each` over the
`⌈n / w⌉` chunks of `w = min 512 n` entries, task `t` adding, for every group and its `BitFold`,
each block of `64` steps' folded sums to its own entries. `Witness::prove` inlines the dispatch
(directives `974`–`1150`): it publishes the job (`sumsJob`) and calls `drain` (`1071`), or, with
fewer than two tasks or threads, calls the trampoline `sumsTramp` itself on `[0, ⌈n / w⌉)` (`1150`).

The job's environment, as the code lays it out in the frame (`SumsLayout`, `SumsMem`):

- `data` (`e`, code `168`, stored at `1017`) holds `pr` (code `328`, `1016`); `pr` holds `&fr`
  (code `552`, `1012`–`1013`) and `&view` (code `344`, `1014`–`1015`);
- `fr` holds `step_sums`' closure's address `f` (code `576`, `983`–`984`), which captures, from
  `f`: `&groups` (code `88`, `975`), `&folds` (code `240`, `976`–`977`), `committed`'s pointer
  (`978`–`979`) and length (`980`), `&n` (code `320`, `981`–`982`);
- `view`, the chunks' slice: the buffer `buf` (`991`), the width `w` (`992`), the length `n`
  (`993`);
- `groups`, a `Vec<(usize, &[usize])>`: its buffer `gp` at `8`, its length at `16`;
- `folds`, a `Vec<BitFold>`: its buffer `fp` at `8`, its length (the groups') at `16`; fold `i`
  (`56` bytes) at `fp + 56 i` is group `i`'s row's `BitFold` with blocks `tns[i]` (`FoldAt`);
- `committed`: `8`-byte words;
- the buffer: `48 n` bytes, all zero (`malloc`, `memset` and the last entry's two stores,
  `902`–`973`);
- the constants the trampoline and `fold_group` read: the permutation table (`permLabel`) and
  `fold_group::<N>`'s masks (`FoldGroup.maskLabel`).

Task `t` reads the groups, the folds and `committed`, and writes chunk `t`'s entries of the buffer.
The model of the whole dispatch is `ProverAsm.Model.KeccakGkr.stepSums sh committed wts`, flat
(`2` an entry), which `ProverAsm.Runtime.stepSums_deterministic` shows every tiling computes.

## The open hypotheses

Two site contracts, one per entry of the dispatch's claims, with the same postcondition
(`SumsPost`): the buffer holds `stepSums` (`PairsAt`); memory changes only on the scratch stack, in
the buffer and in the memory the runtime may change (`RtMem`), and for `drain` the pool's counter;
the runtime stepped (`RtStep`).

- `SumsInlineSpec`: the trampoline called on `[0, ⌈n / w⌉)` by the dispatching thread (worker
  `w0`);
- `SumsDrainSpec`: `drain(pool)` with the job published (`DrainPre`), the buffer apart from
  `WORKER_ID`'s word and the pool's counter.

`Mid/SumsDrain.lean` proves both from the trampoline's `JobSpec` (`SumsTrampSpec`, the machine
proof of `for_each<for_each_chunks_mut<[F192; 2], chunks_mut<step_sums::{closure}>>>`'s trampoline)
and, for `drain`, `DrainSpecRaceFree` (claims that do not allocate: `Same` equality; footprints the
chunks' entries, `SumsLayout.taskRegions`; nothing atomic): `sumsInlineSpec`, `sumsDrainSpec`. They
are no stronger than `DrainPost`'s frame and `ClaimPost`'s.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open ProverAsm.Runtime
open ProverAsm.Statement (SliceAt F192At KAt)
open ProverAsm.Statement.Commit (UsizeAt)
open ProverAsm.Statement.TranscriptTier (Region)

@[expose] public section

/-- The trampoline: the `call` of `chunks_mut`'s `for_each` closure for `step_sums`' sums. -/
def sumsTramp : Label :=
  "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB4_19for_each_chunks_mutANtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x34F192j2_Kj1_NCINvB4_10chunks_mutB13_NCINvNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul4open9step_sumsKB25_Es0_0E0E0E0B2H_"

/-- The closure's vtable (`1054`). -/
def sumsVt : Label := ".Lanon.1c3fde9392cb6b7d548c96c127253740.18"

/-- **The sums job's layout**: the environment's words, the buffer, the groups, the folds and
`committed`. -/
structure SumsLayout where
  /-- The job's `data`: the word holding `pr`. -/
  e : BitVec 64
  /-- `&fr` at `0`, `&view` at `8`. -/
  pr : BitVec 64
  /-- The word holding `f`. -/
  fr : BitVec 64
  /-- `step_sums`' closure: `&groups`, `&folds`, `committed`'s pointer and length, `&n`. -/
  f : BitVec 64
  /-- The chunks' slice: the buffer, the width, the length. -/
  view : BitVec 64
  /-- The word holding `n`. -/
  np : BitVec 64
  /-- The buffer, `48` bytes an entry. -/
  buf : BitVec 64
  /-- The shape: `n = sh.n` entries. -/
  sh : ProverAsm.Model.KeccakGkr.Shape
  /-- `groups`' `Vec` and its buffer, the groups and their slots' pointers. -/
  gv : BitVec 64
  gp : BitVec 64
  gs : List (Nat × List Nat)
  sps : List (BitVec 64)
  /-- `folds`' `Vec` and its buffer, the folds' blocks. -/
  fv : BitVec 64
  fp : BitVec 64
  tns : List (BitVec 64 × BitVec 64)
  /-- The weight tables the groups' rows come from. -/
  wts : List (Array LeanVM.Parameters.E)
  /-- `committed`'s pointer and words. -/
  cp : BitVec 64
  committed : Array LeanVM.Parameters.K

namespace SumsLayout

/-- The entries, `2^n_log`. -/
abbrev n (y : SumsLayout) : Nat := y.sh.n

/-- The chunks' width, `min 512 n`. -/
abbrev w (y : SumsLayout) : Nat := min 512 y.n

/-- The task count, `⌈n / w⌉`. -/
abbrev tasks (y : SumsLayout) : Nat := (y.n + y.w - 1) / y.w

/-- A group's row: the `64` weights of each of its slots in its table. -/
def row (y : SumsLayout) (g : Nat × List Nat) : Array LeanVM.Parameters.E :=
  ProverAsm.Model.KeccakGkr.groupRow (y.wts.getD g.1 #[]) g.2

/-- The model's sums, flat: `stepSums sh committed wts`. -/
def sums (y : SumsLayout) : Array LeanVM.Parameters.E :=
  ProverAsm.Model.KeccakGkr.stepSums y.sh y.committed y.wts

/-- The folds' blocks. -/
def foldBls (y : SumsLayout) : List Region :=
  (y.gs.zip y.tns).flatMap fun x ↦ foldBl (y.row x.1) x.2

end SumsLayout

variable [Kraken.Labels]

/-- The job: the environment `e`, the vtable, `⌈n / w⌉` tasks, the trampoline. -/
def sumsJob (y : SumsLayout) : Job :=
  ⟨y.e, addrOf sumsVt, y.tasks, Kraken.label! sumsTramp⟩

/-- **The job's memory** `d`: the environment's words, the groups (`GroupsAt`'s words, with the
slots' pointers `sps`), the folds (`FoldAt`), `committed`; the buffer `48 n` bytes of zeros that do
not wrap around; the groups those of the tables `wts` (`stepGroups`), `n` positive. -/
structure SumsMem (y : SumsLayout) (d : DataMem) : Prop where
  e : WordAt d y.e 8 y.pr.toNat
  pr : WordAt d y.pr 8 y.fr.toNat ∧ WordAt d (y.pr + 8#64) 8 y.view.toNat
  fr : WordAt d y.fr 8 y.f.toNat
  f : WordAt d y.f 8 y.gv.toNat ∧ WordAt d (y.f + 8#64) 8 y.fv.toNat ∧
    WordAt d (y.f + 16#64) 8 y.cp.toNat ∧ WordAt d (y.f + 24#64) 8 y.committed.size ∧
    WordAt d (y.f + 32#64) 8 y.np.toNat
  view : WordAt d y.view 8 y.buf.toNat ∧ WordAt d (y.view + 8#64) 8 y.w ∧
    WordAt d (y.view + 16#64) 8 y.n
  np : WordAt d y.np 8 y.n
  n_pos : 0 < y.n
  gv : WordAt d (y.gv + 8#64) 8 y.gp.toNat ∧ WordAt d (y.gv + 16#64) 8 y.gs.length
  gs : y.gs = ProverAsm.Model.KeccakGkr.stepGroups y.wts
  sps : y.sps.length = y.gs.length
  groups : y.gp.toNat + 24 * y.gs.length ≤ 2 ^ 64 ∧
    ∀ i < y.gs.length,
      UsizeAt d (y.gp + BitVec.ofNat 64 (24 * i)) (y.gs.getD i (0, [])).1 ∧
      UsizeAt d (y.gp + BitVec.ofNat 64 (24 * i + 8)) (y.sps.getD i 0).toNat ∧
      UsizeAt d (y.gp + BitVec.ofNat 64 (24 * i + 16)) (y.gs.getD i (0, [])).2.length ∧
      UsizesAt d (y.sps.getD i 0) (y.gs.getD i (0, [])).2
  fv : WordAt d (y.fv + 8#64) 8 y.fp.toNat ∧ WordAt d (y.fv + 16#64) 8 y.gs.length
  tns : y.tns.length = y.gs.length
  folds : y.fp.toNat + 56 * y.gs.length ≤ 2 ^ 64 ∧
    ∀ i < y.gs.length, FoldAt d (y.fp + BitVec.ofNat 64 (56 * i)) (y.row (y.gs.getD i (0, [])))
      (y.tns.getD i (0, 0)).1 (y.tns.getD i (0, 0)).2
  committed : SliceAt 8 8 (KAt fun _ ↦ True) d y.cp.toNat y.committed.toList
  buf : BytesAt d y.buf (List.replicate (48 * y.n) 0) ∧ NoWrap y.buf (48 * y.n)
  /-- The two weight tables (`[&[F192]; 2]`). -/
  wts : y.wts.length = 2
  /-- The folds' blocks do not wrap around (`fold_group`'s `FoldBitFoldAt`). -/
  foldNw : ∀ b ∈ y.foldBls, NoWrap b.1 b.2
  /-- Each group's slot `s` has its `n` words in `committed`, so `fold_group`'s `s · n + start`
  (`start < n`) is below `2 ^ 64`. -/
  slots : ∀ g ∈ y.gs, ∀ s ∈ g.2, (s + 1) * y.n ≤ y.committed.size
  /-- The shape's steps, `2 ^ n_log`, are whole chunks of `512` (`Shape.Valid`). -/
  nLog9 : 9 ≤ y.sh.nLog
  /-- The permutation table and `fold_group`'s masks. -/
  perm : ConstAt (fun _ ↦ True) d permLabel 512 permValue
  masks : ∀ N ∈ FoldGroup.chunkCounts, ConstAt (fun _ ↦ True) d (FoldGroup.maskLabel N) 1 15

/-- **The bytes the job reads**: the environment's words, the groups' `Vec`, buffer and slots, the
folds' `Vec`, buffer and blocks, `n`'s word, `committed`, the permutation table and the masks. -/
def SumsR (y : SumsLayout) (q : BitVec 64) : Prop :=
  InRange y.e 8 q ∨ InRange y.pr 16 q ∨ InRange y.fr 8 q ∨ InRange y.f 40 q ∨
    InRange y.view 24 q ∨ InRange y.np 8 q ∨ InRange y.gv 24 q ∨
    InRange y.gp (24 * y.gs.length) q ∨
    (∃ i < y.gs.length, InRange (y.sps.getD i 0) (8 * (y.gs.getD i (0, [])).2.length) q) ∨
    InRange y.fv 24 q ∨ InRange y.fp (56 * y.gs.length) q ∨
    (∃ b ∈ y.foldBls, InRange b.1 b.2 q) ∨ InRange y.cp (8 * y.committed.size) q ∨
    InRange (addrOf permLabel) 512 q ∨
    ∃ N ∈ FoldGroup.chunkCounts, q = addrOf (FoldGroup.maskLabel N)

/-- **The job's bytes**: what it reads and the buffer. -/
def SumsJ (y : SumsLayout) (q : BitVec 64) : Prop := SumsR y q ∨ InRange y.buf (48 * y.n) q

/-- **The dispatch's postcondition** from `m` to `m'`, `S` bytes of the caller's stack, `X` bytes
the entry itself may write besides (`drain`'s counter): the callee-saved registers and data memory
kept, the direction flag clear; for some runtime state `σ'` and workers' lines `lines'`, the
runtime stepped (`RtStep`); the buffer holds `stepSums` (entry `t`'s two `F192`s at `48 t` and
`48 t + 24`); memory changed only on the scratch stack, in `X`, in the buffer and in the memory the
runtime may change (`RtMem`). -/
def SumsPost (S : Nat) (X : BitVec 64 → Prop) (rt : Runtime) (σ : RtState) (T : Nat)
    (tbs : Nat → BitVec 64) (off : Nat) (lines : Nat → BitVec 64 × Nat) (y : SumsLayout)
    (m m' : MachineData) : Prop :=
  Saved m m' ∧ m'.df = false ∧
    ∃ (σ' : RtState) (lines' : Nat → BitVec 64 × Nat),
      RtStep rt T tbs off σ lines σ' lines' m m' ∧
      PairsAt (fun _ ↦ True) m'.dmem y.buf.toNat y.sums ∧
      SameOutside m.dmem m'.dmem (fun q ↦ scratch m S q ∨ X q ∨ InRange y.buf (48 * y.n) q ∨
        RtMem σ T lines m.dmem q)

/-- What both entries take of memory and the runtime, with `S` bytes of stack: the job's memory,
the runtime's state, the workers' scratches, the job's bytes and the stack off the runtime's state,
the stack none of the job's bytes, the buffer apart from what the job reads. -/
def SumsMemPre (S : Nat) (rt : Runtime) (σ : RtState) (T : Nat) (tbs : Nat → BitVec 64)
    (off : Nat) (lines : Nat → BitVec 64 × Nat) (y : SumsLayout) (m : MachineData) : Prop :=
  SumsMem y m.dmem ∧ RtAt rt σ m.dmem ∧ TlsScratch σ T tbs off lines m.dmem ∧
    (∀ p, SumsJ y p ∨ scratchRet m S p → OffRt σ T tbs off lines p) ∧
    (∀ p, scratchRet m S p → ¬ SumsJ y p) ∧
    ∀ p, InRange y.buf (48 * y.n) p → ¬ SumsR y p

end

@[expose] public section
variable [Host]

/-- **The trampoline on `[0, ⌈n / w⌉)`**, called by the dispatching thread (`WORKER_ID` `w0 < T` at
`cell`), with `S` bytes of stack: open hypothesis (see the module's docstring). -/
def SumsInlineSpec (rt : Runtime) (S T : Nat) (tbs : Nat → BitVec 64) (off : Nat)
    (cell : BitVec 64) : Prop :=
  ∀ σ lines y w0, SpecOrStop (Kraken.label! sumsTramp)
    (fun m ↦ reg m .rdi = y.e ∧ reg m .rsi = 0#64 ∧ reg m .rdx = BitVec.ofNat 64 y.tasks ∧
      StackOk m S ∧ (rspOf m).toNat % 16 = 8 ∧ m.df = false ∧ WordAt m.dmem cell 8 w0 ∧ w0 < T ∧
      SumsMemPre S rt σ T tbs off lines y m)
    (SumsPost S (fun _ ↦ False) rt σ T tbs off lines y)

/-- **`drain(pool)` on the published sums job** (`DrainPre` from the counter `0`), with `S` bytes
of stack for the claims and `drainFrame` for itself, the buffer apart from `WORKER_ID`'s word at
`cell` (which the claims must not write) and from the pool's counter (which `drain` writes): open
hypothesis (see the module's docstring). -/
def SumsDrainSpec (rt : Runtime) (S T : Nat) (tbs : Nat → BitVec 64) (off : Nat)
    (cell : BitVec 64) : Prop :=
  ∀ σ lines y w0, SpecOrStop (Kraken.label! drainLabel)
    (fun m ↦ DrainPre S T (sumsJob y) cell 0 w0 m ∧ SumsMemPre (S + drainFrame) rt σ T tbs off lines y m ∧
      ∀ q, InRange y.buf (48 * y.n) q →
        ¬ InRange cell 8 q ∧ ¬ InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 q)
    (fun m m' ↦ SumsPost (S + drainFrame) (InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8)
      rt σ T tbs off lines y m m')

end

end ProverX64V3Clmul.KeccakGkr.Prove
