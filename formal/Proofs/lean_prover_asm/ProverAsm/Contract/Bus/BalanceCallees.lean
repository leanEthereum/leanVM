module

public import ProverAsm.Contract.Bus.Callees
public import ProverAsm.Model.Bus.Leaves.Apart
public import ProverAsm.Runtime.GPowersSite
public import Bridge.ProverAsm.Statement.RawVec
public import Bridge.ProverAsm.Statement.TranscriptTier.Contracts

/-!
# The machine-code contracts of `prove_balance`'s remaining small callees

The out-of-line functions that `leaf::prove_balance` calls on its normal path in the pinned `x86v3clmul` tier and
that no other module states, each on its Rust-shaped model:

| symbol | arguments | contract |
| --- | --- | --- |
| `RawVec<LeafBlock>::grow_one` | RDI | `GrowOneSpecFor` at `88`, `8` |
| `RawVec<(Source, F192)>::grow_one` | RDI | `GrowOneSpecFor` at `48`, `8` |
| `RawVec<(usize, usize)>::grow_one` | RDI | `GrowOneSpecFor` at `16`, `8` |
| `RawVec<ColumnClaim>::grow_one` | RDI | `GrowOneSpecFor` at `56`, `8` |
| `ProverState::send(&mut self, [u64; 3])` | RDI; RSI the words' address | `SendSpec` |
| `FlatMap<…build_leaves…>::next` | RDI the result; RSI the iterator | `TasksNextSpec`, on `Model.Bus.Leaves.tasks` |
| `Vec<F192>::from_iter` of `prove_bytecode_share`'s fold | RDI the result; RSI the iterator | `FoldHalvesSpec`, on `Model.Bus.Balance.foldHalves` |
| `drop_glue::<Enumerate<Zip<Zip<array::IntoIter<Vec<…>, 3>, …>>>>` | RDI | `LevelsDropSpec` |
| `build_leaves`' `for_each` job | RDI the environment; RSI, RDX the tasks | `BuildLeavesJobSpec`, on `Model.Bus.Leaves.runTask` |

`eq_eval` is stated and proved in `ProverX64V3Clmul.Mle.EqEval`; the sorts, `products_into` and the dispatch's runtime
calls in their own modules. Every other `drop_glue` that `prove_balance` calls is on an unwinding path.

The layouts are the pinned toolchain's, read off the tier's assembly:

| type | bytes | fields |
| --- | --- | --- |
| the tasks' `FlatMap` | 152 | the shapes' buffer `0`, the groups' buffer `16`, the zip's index `32` and length `40`, the enumeration's count `48`; the front iterator `56` (`g` `56`, `rows` `64`, the next start `72`, the steps left `80`, `rows - 1` `88`, its tag byte `96`, `2` for none); the back iterator `104` (its tag byte `144`) |
| `Option<(usize, Range<usize>)>` | 32 | the tag word `0`, `g` `8`, the range `16`, `24` |
| `build_leaves`' captures | 32 | `&tasks` `0`, `&groups` `8`, `&cols` `16`, `&ptrs` `24` |
| `levels` (`Enumerate<Zip<Zip<…>>>`) | 288 | the three arrays' iterators at `0`, `88`, `192`, each its live range's start and end first |
-/

@[expose] public section

namespace ProverAsm.Contract.Bus.BalanceCallees

open NativeRustcX64 LeanVM.Parameters LeanVM.Protocol.Compile
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverAsm.Contract.Bus.Callees
open ProverAsm.Model.Bus.Leaves

/-! ## Labels -/

/-- `RawVec<LeafBlock>::grow_one`. -/
def leafBlockGrowOneLabel : Label :=
  "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVecNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul4leaf9LeafBlockE8grow_oneBQ_"

/-- `RawVec<(Source, F192)>::grow_one`, a `LeafBlock`'s terms. -/
def termGrowOneLabel : Label :=
  "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVecTNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul4leaf6SourceNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x34F192EE8grow_oneBR_"

/-- `RawVec<(usize, usize)>::grow_one`, the shapes. -/
def pairGrowOneLabel : Label :=
  "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVecTjjEE8grow_oneCsfRVUItdVKpH_23lean_vm_core_x86v3clmul"

/-- `RawVec<ColumnClaim>::grow_one`. -/
def columnClaimGrowOneLabel : Label :=
  "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVecNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul4leaf11ColumnClaimE8grow_oneBQ_"

/-- `ProverState::send`. -/
def sendLabel : Label :=
  "_RNvMNtCsfJm4CibwiLm_29fiat_shamir_prover_x86v3clmul10transcriptNtB2_11ProverState4send"

/-- `Iterator::next` of `build_leaves`' tasks (`FlatMap<Enumerate<Zip<…>>, Map<StepBy<Range<usize>>, …>, …>`). -/
def tasksNextLabel : Label :=
  "_RNvXs1_NtNtNtCskADBYZwJmSU_4core4iter8adapters7flattenINtB5_7FlatMapINtNtB7_9enumerate9EnumerateINtNtB7_3zip3ZipINtNtNtBb_5slice4iter4IterTjjEEIB1N_INtNtCsgFX3jaOk65H_5alloc3vec3VecNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul4leaf9LeafBlockEEEEINtNtB7_3map3MapINtNtB7_7step_by6StepByINtNtNtBb_3ops5range5RangejEENCNCNvB2V_12build_leavess4_00ENCB53_s4_0ENtNtNtB9_6traits8iterator8Iterator4nextB2X_"

/-- `Vec<F192>::from_iter` of `prove_bytecode_share`'s fold (`v.as_chunks::<2>().0.iter().map(|h| interp(…))`). -/
def foldHalvesLabel : Label :=
  "_RNvXs_NtNtCsgFX3jaOk65H_5alloc3vec21spec_from_iter_nestedINtB6_3VecNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x34F192EINtB4_18SpecFromIterNestedB13_INtNtNtNtCskADBYZwJmSU_4core4iter8adapters3map3MapINtNtNtB2I_5slice4iter4IterAB13_j2_ENCNCNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul4leaf20prove_bytecode_shares5_00EE9from_iterB45_"

/-- `drop_glue` of `build_leaves`' `levels`. -/
def levelsDropLabel : Label :=
  "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueINtNtNtNtB4_4iter8adapters9enumerate9EnumerateINtNtBG_3zip3ZipIB1m_INtNtNtB4_5array4iter8IntoIterINtNtCsgFX3jaOk65H_5alloc3vec3VecINtNtNtB4_3mem12maybe_uninit11MaybeUninitNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x34F192EEKj3_EB1G_EB1G_EEECsfRVUItdVKpH_23lean_vm_core_x86v3clmul"

/-- `build_leaves`' `for_each` closure, the job's entry (`Statement.Bus.X64.balanceVtables`). -/
def buildLeavesEntryLabel : Label :=
  "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul4leaf12build_leavess6_0E0BG_"

/-- `F192::ONE`'s 24 bytes, which the job's closure copies into the stages' identity products. -/
def oneLabel : Label := ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.51"

/-! ## `grow_one` -/

/-- **`RawVec<LeafBlock>::grow_one`'s contract.** -/
abbrev LeafBlockGrowOneSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  GrowOneSpecFor leafBlockGrowOneLabel 88 8 rt S

/-- **`RawVec<(Source, F192)>::grow_one`'s contract.** -/
abbrev TermGrowOneSpec [Host] (rt : Runtime) (S : Nat) : Prop := GrowOneSpecFor termGrowOneLabel 48 8 rt S

/-- **`RawVec<(usize, usize)>::grow_one`'s contract.** -/
abbrev PairGrowOneSpec [Host] (rt : Runtime) (S : Nat) : Prop := GrowOneSpecFor pairGrowOneLabel 16 8 rt S

/-- **`RawVec<ColumnClaim>::grow_one`'s contract.** -/
abbrev ColumnClaimGrowOneSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  GrowOneSpecFor columnClaimGrowOneLabel 56 8 rt S

/-! ## `ProverState::send` -/

/-- `send(ps, &words)`'s precondition: a call on the `ProverState` at RDI (`PsCallPre`), the 24 bytes `bs` at RSI
(the three words, `E::new(c0, c1, c2).to_bytes()`). -/
def SendPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (sponge : Sponge) (proof : List UInt8)
    (openings : List (List UInt8)) (h : PsHeap) (bs : List UInt8) (m : MachineData) : Prop :=
  let xa := reg m .rsi
  PsCallPre rt S σ (reg m .rdi) sponge proof openings h [(xa, 24)] m ∧ bs.length = 24 ∧ BytesAt m.dmem xa bs

/-- `send`'s postcondition: the bytes appended to the proof, the sponge as it was. -/
def SendPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (sponge : Sponge) (proof : List UInt8)
    (openings : List (List UInt8)) (h : PsHeap) (bs : List UInt8) (m m' : MachineData) : Prop :=
  ProofGrown rt S σ (reg m .rdi) h (fun _ ↦ False) sponge (proof ++ bs) openings m m'

/-- **`send`'s contract**: it returns as `SendPost`, or stops when the proof's growth fails. -/
def SendSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ sponge proof openings h bs, SpecOrStop (Kraken.label! sendLabel)
    (SendPre rt S σ sponge proof openings h bs) (SendPost rt S σ sponge proof openings h bs)

/-! ## The tasks' iterator -/

/-- The state of `build_leaves`' tasks iterator: the shapes' and groups' buffers, the next group `idx` (the zip's
index and the enumeration's count), and the front iterator, if any: its group, rows, next start and steps left. -/
structure TasksIt where
  sp : BitVec 64
  gp : BitVec 64
  idx : Nat
  front : Option (Nat × Nat × Nat × Nat)

/-- The tasks the iterator `it` has left: the front iterator's, then the model's of the groups from `idx` on. -/
def TasksIt.rest (shapes : List (Nat × Nat)) (groups : List (List LeafBlock)) (it : TasksIt) :
    List (Nat × Nat × Nat) :=
  (match it.front with
    | none => []
    | some (g, rows, z, k) => (List.range k).map fun j ↦ (g, z + j * rows, z + j * rows + rows)) ++
  (tasks (shapes.drop it.idx) (groups.drop it.idx)).map fun t ↦ (t.1 + it.idx, t.2)

/-- **The tasks iterator at `a`** is `it` over `shapes` and `groups`: the shapes (16 bytes each, `kappa` first) and
the groups (`Vec<LeafBlock>`s, their lengths at `16`) in their buffers, none past the last group, the front
iterator's runs below `2^64`, no back iterator. -/
def TasksItAt (d : DataMem) (a : BitVec 64) (shapes : List (Nat × Nat)) (groups : List (List LeafBlock))
    (it : TasksIt) : Prop :=
  UsizeAt d a it.sp.toNat ∧ UsizeAt d (off a 16) it.gp.toNat ∧ UsizeAt d (off a 32) it.idx ∧
    UsizeAt d (off a 40) shapes.length ∧ UsizeAt d (off a 48) it.idx ∧ it.idx ≤ shapes.length ∧
    (match it.front with
      | none => BytesAt d (off a 96) [2]
      | some (g, rows, z, k) =>
        UsizeAt d (off a 56) g ∧ UsizeAt d (off a 64) rows ∧ UsizeAt d (off a 72) z ∧ UsizeAt d (off a 80) k ∧
          UsizeAt d (off a 88) (rows - 1) ∧ 0 < rows ∧ z + k * rows < 2 ^ 64 ∧
          (BytesAt d (off a 96) [0] ∨ BytesAt d (off a 96) [1])) ∧
    BytesAt d (off a 144) [2] ∧ it.sp ≠ 0 ∧ groups.length = shapes.length ∧
    NoWrap it.sp (16 * shapes.length) ∧ NoWrap it.gp (24 * groups.length) ∧
    (∀ i (h : i < shapes.length), UsizeAt d (off it.sp (16 * i)) shapes[i].1) ∧
    ∀ i (h : i < groups.length), UsizeAt d (off it.gp (24 * i + 16)) groups[i].length

/-- `next`'s entry state: the runtime at `σ`; the result's 32 bytes at RDI; the iterator at RSI, `it` over `shapes`
(each `kappa` below `64`) and `groups`; the result, the iterator and the buffers it reads apart, off the stack,
none of the runtime's. -/
def TasksNextPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (shapes : List (Nat × Nat))
    (groups : List (List LeafBlock)) (it : TasksIt) (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ m.df = false ∧ Mapped m.dmem (reg m .rdi) 32 ∧ Mapped m.dmem (reg m .rsi) 152 ∧
    TasksItAt m.dmem (reg m .rsi) shapes groups it ∧ (∀ sh ∈ shapes, sh.1 < 64) ∧
    Regions σ m S [(reg m .rdi, 32), (reg m .rsi, 152), (it.sp, 16 * shapes.length),
      (it.gp, 24 * groups.length)]

/-- `next`'s return: memory changed only in the result and the iterator; with no task left the result `None` (its
tag word `0`), else `Some` of the first, the iterator over the rest. -/
def TasksNextPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (shapes : List (Nat × Nat))
    (groups : List (List LeafBlock)) (it : TasksIt) (m m' : MachineData) : Prop :=
  let r := reg m .rdi; let a := reg m .rsi
  RtPost rt S σ σ (fun p ↦ InRange r 32 p ∨ InRange a 152 p) m m' ∧ m'.df = false ∧
    ∃ it', TasksItAt m'.dmem a shapes groups it' ∧
      match it.rest shapes groups with
      | [] => UsizeAt m'.dmem r 0 ∧ it'.rest shapes groups = []
      | (g, z, z') :: rest =>
        UsizeAt m'.dmem r 1 ∧ UsizeAt m'.dmem (off r 8) g ∧ UsizeAt m'.dmem (off r 16) z ∧
          UsizeAt m'.dmem (off r 24) z' ∧ it'.rest shapes groups = rest

/-- **`next`'s contract**: it returns as `TasksNextPost`, or stops where the Rust panics (a group's height below
`16`, an empty group). -/
def TasksNextSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ shapes groups it, SpecOrStop (Kraken.label! tasksNextLabel) (TasksNextPre rt S σ shapes groups it)
    (TasksNextPost rt S σ shapes groups it)

/-! ## `prove_bytecode_share`'s fold -/

/-- The read-only data `from_iter` reads: the reduction's nibble table, which it loads with `vmovdqa`. -/
def foldHalvesTables : List (Label × List UInt8) := [(".LCPI385_0", reduceNibbles)]

/-- `from_iter(&mut iter)`'s entry state: the runtime at `σ`; its read-only data at its labels (`foldHalvesTables`),
none of the runtime's, which its allocation may write, and apart from the result it writes; the result's 24 bytes at
RDI; at RSI the iterator: the pairs' start `ptr` and end, then the address of `r`; the scalars `v`, an even number,
at `ptr`; `r` at `rp`; the four apart, off the stack, none of the runtime's. -/
def FoldHalvesPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (v : List E) (r : E) (ptr rp : BitVec 64)
    (m : MachineData) : Prop :=
  let it := reg m .rsi
  RtPre rt S σ m ∧ m.df = false ∧ Statement.TablesAt m S foldHalvesTables ∧
    (∀ t ∈ Statement.tableRegions foldHalvesTables, ∀ i < t.2, ¬ σ.own (t.1 + BitVec.ofNat 64 i)) ∧
    Statement.ApartTables (reg m .rdi) 24 foldHalvesTables ∧ Mapped m.dmem (reg m .rdi) 24 ∧
    UsizeAt m.dmem it ptr.toNat ∧
    UsizeAt m.dmem (off it 8) (ptr.toNat + 24 * v.length) ∧ UsizeAt m.dmem (off it 16) rp.toNat ∧
    v.length % 2 = 0 ∧ 24 * v.length < 2 ^ 63 ∧ EsAt m.dmem ptr v ∧ EsAt m.dmem rp [r] ∧
    Regions σ m S [(reg m .rdi, 24), (it, 24), (ptr, 24 * v.length), (rp, 24)]

/-- `from_iter`'s return: at RDI a `Vec<F192>` of capacity `n = |v| / 2` holding the model's `foldHalves r v`, its
buffer a block of `24 n` bytes handed out during the call and the one new live block (none for no pairs);
memory changed only in the result and the runtime's. -/
def FoldHalvesPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (v : List E) (r : E)
    (m m' : MachineData) : Prop :=
  let a := reg m .rdi; let n := v.length / 2
  ∃ (σ' : RtState) (p : BitVec 64), RtPost rt S σ σ' (InRange a 24) m m' ∧
    VecEAt m'.dmem a p (ProverAsm.Model.Bus.Balance.foldHalves r v.toArray).toList ∧ UsizeAt m'.dmem a n ∧
    (n = 0 ∧ σ'.live = σ.live ∨ 0 < n ∧ Fresh S σ σ' m m' p (24 * n) ∧ σ'.live = (p, 24 * n) :: σ.live) ∧
    m'.df = false

/-- **`from_iter`'s contract**: it returns as `FoldHalvesPost`, or stops when the allocation fails. -/
def FoldHalvesSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ v r ptr rp, SpecOrStop (Kraken.label! foldHalvesLabel) (FoldHalvesPre rt S σ v r ptr rp)
    (FoldHalvesPost rt S σ v r)

/-! ## `drop(levels)` -/

/-- The `levels` iterator's three arrays' iterators at `a`, each with no element left (`build_leaves` takes the
three level triples before it drops them). -/
def LevelsDoneAt (d : DataMem) (a : BitVec 64) : Prop :=
  ∀ o ∈ [0, 88, 192], ∃ k, UsizeAt d (off a o) k ∧ UsizeAt d (off a (o + 8)) k

/-- `drop_glue::<levels>`'s entry state: the runtime at `σ`, the iterator at RDI with no element left. -/
def LevelsDropPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ m.df = false ∧ Mapped m.dmem (reg m .rdi) 288 ∧ LevelsDoneAt m.dmem (reg m .rdi) ∧
    Regions σ m S [(reg m .rdi, 288)]

/-- `drop_glue::<levels>`'s return: nothing freed, memory as it was but for the stack. -/
def LevelsDropPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m m' : MachineData) : Prop :=
  RtPost rt S σ σ (fun _ ↦ False) m m' ∧ m'.df = false

/-- **`drop_glue::<levels>`'s contract.** -/
def LevelsDropSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, SpecOrStop (Kraken.label! levelsDropLabel) (LevelsDropPre rt S σ) (LevelsDropPost rt S σ)

/-! ## `build_leaves`' job -/

/-- The job `build_leaves` publishes: the model's tasks (`(g, start, end)`), groups, columns and per side its leaf
count; and where they are. The environment `data` holds the captures' address `c`, whose four words are the
addresses of the tasks' `Vec` (`tv`), the groups' (`gv`), the columns' (`cv`) and the level pointers' table
(`pv`); `tp`, `gp`, `cp` their buffers; `bps g` group `g`'s blocks' buffer, `tps g j` its block `j`'s terms'; `cs`
the columns' words; `bases l s` level `l`'s (leaves, fours, sixteens) buffer of side `s`; `ins` the regions that
hold all of it but the output. -/
structure LeavesJob where
  tasks : List (Nat × Nat × Nat)
  groups : List (List LeafBlock)
  cols : List (List K)
  lens : Nat → Nat
  data : BitVec 64
  c : BitVec 64
  tv : BitVec 64
  gv : BitVec 64
  cv : BitVec 64
  pv : BitVec 64
  tp : BitVec 64
  gp : BitVec 64
  cp : BitVec 64
  bps : Nat → BitVec 64
  tps : Nat → Nat → BitVec 64
  cs : List (BitVec 64)
  bases : Nat → Nat → BitVec 64
  ins : List (BitVec 64 × Nat)

namespace LeavesJob

variable (y : LeavesJob)

/-- The bytes that hold what the job reads: those of the regions `ins`. -/
def inputs (p : BitVec 64) : Prop := Statement.Commit.X64.InRegions y.ins p

/-- Level `l`'s length of side `s`: its leaves, fours or sixteens. -/
def levelLen (l s : Nat) : Nat := y.lens s / 4 ^ l

/-- The output's bytes: every level's buffer of every side. -/
def Out (p : BitVec 64) : Prop := ∃ l < 3, ∃ s < 3, InRange (y.bases l s) (24 * y.levelLen l s) p

/-- What the job reads, at `d`: the environment, the tasks, the groups' blocks, the columns, the level
pointers, `F192::ONE` and `products_into`'s constants. -/
def ReadsAt [Kraken.Labels] (d : DataMem) : Prop :=
  UsizeAt d y.data y.c.toNat ∧ UsizeAt d y.c y.tv.toNat ∧ UsizeAt d (off y.c 8) y.gv.toNat ∧
    UsizeAt d (off y.c 16) y.cv.toNat ∧ UsizeAt d (off y.c 24) y.pv.toNat ∧
    NoWrap y.data 8 ∧ NoWrap y.c 32 ∧ NoWrap y.tv 24 ∧ NoWrap y.gv 24 ∧ NoWrap y.cv 24 ∧ NoWrap y.pv 72 ∧
    UsizeAt d (off y.tv 8) y.tp.toNat ∧ UsizeAt d (off y.tv 16) y.tasks.length ∧ NoWrap y.tp (24 * y.tasks.length) ∧
    (∀ i (h : i < y.tasks.length), UsizeAt d (off y.tp (24 * i)) y.tasks[i].1 ∧
      UsizeAt d (off y.tp (24 * i + 8)) y.tasks[i].2.1 ∧ UsizeAt d (off y.tp (24 * i + 16)) y.tasks[i].2.2) ∧
    UsizeAt d (off y.gv 8) y.gp.toNat ∧ UsizeAt d (off y.gv 16) y.groups.length ∧
    NoWrap y.gp (24 * y.groups.length) ∧
    (∀ g (h : g < y.groups.length), UsizeAt d (off y.gp (24 * g + 8)) (y.bps g).toNat ∧
      UsizeAt d (off y.gp (24 * g + 16)) y.groups[g].length ∧ NoWrap (y.bps g) (88 * y.groups[g].length) ∧
      ∀ j (h' : j < y.groups[g].length), LeafBlockAt d (off (y.bps g) (88 * j)) (y.tps g j) y.groups[g][j]) ∧
    UsizeAt d (off y.cv 8) y.cp.toNat ∧ UsizeAt d (off y.cv 16) y.cols.length ∧ ColsAt d y.cp y.cs y.cols ∧
    (∀ l < 3, ∀ s < 3, UsizeAt d (off y.pv (24 * l + 8 * s)) (y.bases l s).toNat) ∧
    BytesAt d (addrOf oneLabel) (1 : E).toBytes ∧ ∀ t ∈ productsIntoRodata, BytesAt d (addrOf t.1) t.2

end LeavesJob

/-- **The job's invariant**: what it reads holds in every memory that agrees with `d` on `inputs`; the input regions
mapped and not wrapping around (none of their bytes the runtime's: they are the job's bytes, `LeavesJ`, which a
claim's precondition puts off the runtime, `JobSpec`'s `OffRt`); `F192::ONE`'s bytes and `products_into`'s
constants among `inputs`, not wrapping around, the constants aligned (`products_into`'s `RodataPre`); the output's
buffers mapped, not wrapping around, 8-aligned
(`malloc`'s), apart from each other and from `inputs`; every chunk a task copies inside its side
(`Model.Bus.Leaves.TasksFit`, `Model.Bus.Leaves.buildLeaves_tasksFit`); every block's `rows` such that
`next_multiple_of(16)` does not overflow (`Model.Bus.Leaves.group_rows`). -/
def LeavesInv [Kraken.Labels] (y : LeavesJob) (d : DataMem) : Prop :=
  y.ReadsAt d ∧ (∀ d', (∀ p, y.inputs p → d'.get? p = d.get? p) → y.ReadsAt d') ∧
    (∀ r ∈ y.ins, Mapped d r.1 r.2 ∧ NoWrap r.1 r.2) ∧
    (∀ p, y.Out p → ¬ y.inputs p) ∧ (∀ i < 24, y.inputs (addrOf oneLabel + BitVec.ofNat 64 i)) ∧
    NoWrap (addrOf oneLabel) 24 ∧
    (∀ t ∈ productsIntoRodata, NoWrap (addrOf t.1) t.2.length ∧ (addrOf t.1).toNat % Statement.tableAlign t.1 = 0 ∧
      ∀ i < t.2.length, y.inputs (addrOf t.1 + BitVec.ofNat 64 i)) ∧
    TasksFit y.tasks y.groups y.lens ∧ (∀ grp ∈ y.groups, ∀ blk ∈ grp, blk.rows + 15 < 2 ^ 64) ∧
    ∀ l < 3, ∀ s < 3, Mapped d (y.bases l s) (24 * y.levelLen l s) ∧ NoWrap (y.bases l s) (24 * y.levelLen l s) ∧
      (y.bases l s).toNat % 8 = 0 ∧
      ∀ l' < 3, ∀ s' < 3, (l, s) ≠ (l', s') →
        Apart (y.bases l s) (24 * y.levelLen l s) (y.bases l' s') (24 * y.levelLen l' s')

/-- The job's bytes, which a claim's stack must not hold: what it reads and the output. -/
def LeavesJ (y : LeavesJob) (p : BitVec 64) : Prop := y.inputs p ∨ y.Out p

/-- The job that `build_leaves` publishes, one task per `(g, start, end)`. -/
def leavesJob [Kraken.Labels] (y : LeavesJob) (vt : BitVec 64) : Job :=
  ⟨y.data, vt, y.tasks.length, Kraken.label! buildLeavesEntryLabel⟩

/-- The slots `xs` written from `base`, 24 bytes each: a written slot (`some`) its scalar's bytes, an unwritten one
as it was. -/
def slotsWrite (base : BitVec 64) (xs : Array (Option E)) (d : DataMem) : DataMem :=
  xs.toList.zipIdx.foldl (fun d xi ↦ match xi.1 with
    | some v => writeBytes d (off base (24 * xi.2)) (fun j ↦ v.toBytes.getD j 0) 24
    | none => d) d

/-- No slot of any level written, at each side's lengths. -/
def noLevels (lens : Nat → Nat) : Levels :=
  ⟨fun s ↦ Array.replicate (lens s) none, fun s ↦ Array.replicate (lens s / 4) none,
    fun s ↦ Array.replicate (lens s / 16) none⟩

/-- Task `t`: the slots the model's `runTask` writes on fresh levels, into their sides' buffers. `build_leaves`'
tasks write apart (`Model.Bus.Leaves.buildLeaves_tasksApart`). -/
def leavesTask (y : LeavesJob) (t : Nat) (d : DataMem) : DataMem :=
  let lv := runTask (y.cols.map List.toArray).toArray y.groups (noLevels y.lens) (y.tasks.getD t (0, 0, 0))
  (List.range 3).foldl (fun d s ↦ slotsWrite (y.bases 2 s) (lv.sixteens s)
    (slotsWrite (y.bases 1 s) (lv.fours s) (slotsWrite (y.bases 0 s) (lv.values s) d))) d

/-- **Every group's first block is not `onto`**: a task's first block of a chunk fills the whole chunk, so every
slot the closure copies out of its stages is written (`Model.Bus.Leaves.group_written`: the Rust's
`assume_init_ref` and `stream.copy` read only written slots, and `slotsWrite` writes every slot they copy).
`build_leaves`' groups meet it (`Model.Bus.Leaves.buildLeaves_groupsFilled`). -/
def LeavesFilled (y : LeavesJob) : Prop := ∀ grp ∈ y.groups, GroupFilled grp

/-- A claim's effect: its tasks in order. -/
def leavesEff (y : LeavesJob) : Claim → DataMem → DataMem := loopEff (leavesTask y)

/-- **`build_leaves`' job meets the pool's contract** with `S` bytes of stack, on every pool, job and readiness: a
claim writes its tasks' slots (`leavesEff`), stopping where the Rust panics (an index out of bounds, a slice past a
stage), each group's first block not `onto` (`LeavesFilled`). -/
def BuildLeavesJobSpec [Host] (rt : Runtime) (S off : Nat) (cell : BitVec 64) : Prop :=
  ∀ T tbs y vt Ready, LeavesFilled y →
    JobSpec rt S T tbs off (leavesJob y vt) cell (LeavesInv y) (LeavesJ y) Ready (leavesEff y) Eq (fun _ ↦ [])

end ProverAsm.Contract.Bus.BalanceCallees

end
