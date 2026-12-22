module

public import ProverAsm.Contract.Bus.Callees
public import ProverAsm.Runtime.Bytes
public import ProverAsm.Runtime.Order
public import ProverAsm.Runtime.Sites.BusGkr
public import ProverX64V3Clmul.Mle.EqTab.Contract
public import Bridge.ProverAsm.Statement.Bus.X64
public import Bridge.ProverAsm.Statement.RawVec
public import Bridge.ProverAsm.Statement.TranscriptTier.Reserve
public import Bridge.ProverAsm.Statement.Runtime.Pool
public import Bridge.Elf.X64.Spec.Got

/-!
# The contracts of `prove_products_with`'s callees

`gkr::prove_products_with` (`ProductsSpec`) calls, besides the runtime and the transcript, these
functions of the pinned tier, whose contracts its proof takes as hypotheses and other proofs
discharge. Each layout below is the pinned assembly's (`formal/Bridge/rustc_prover/shim/asm/
prover-x86v3clmul.s`, read at the callee's loads and at the caller's stores).

**The closures**, which `sum_tasks`' serial branch, `fold_scalar`'s serial window and the
trampolines call; none allocates or calls the runtime but `memcpy` and `memset`:

| closure | arguments | model |
| --- | --- | --- |
| `round_message_scalar::{closure#0}` (the window) | RDI the `[F192; 4]`; RSI the environment (`RmsEnvAt`); RDX the window | `rmsWindow` |
| `fold_and_message_scalar::{closure#0}` (the task) | RDI; RSI (`FamsEnvAt`); RDX the task | `LayerState.foldAndMessageTask` |
| `vertical::message::{closure#0}` | RDI; RSI (`VMessageEnvAt`); RDX the task | `Vertical.messageTask` |
| `vertical::fold::{closure#2}` (the task) | RDI the `[[F192; 4]; 3]`; RSI (`VFoldEnvAt`); RDX the task | `vfoldValue`, `Vertical.foldGroup` |
| `fold_scalar::{closure#2}` (the window) | RDI (`FoldWindowEnvAt`); RSI the first row; RDX, RCX the output | `LayerState.foldedRows` |

Each reads its environment only through the bytes `inputs` (`Reads`), apart from what it writes and
from its stack (`TaskPre`), and changes memory only there (`TaskPost`). The vertical closures read
`F192x8`s, whose bytes mean their lanes through `Callees.LaneReps`, and call `Message::flush`
(`Callees.FlushSpec`).

**The six jobs** that the dispatches publish (`gkrVtables`), each a `JobSpec` instance: the four
`map_reduce`s' `drain_into_slots` trampolines (`SlotView`: the environment's view of the workers'
slots, each an `Option` of the value, and the closures' environment), and the two `chunks_mut`
`for_each` trampolines (`ChunksView`). The dispatcher also calls each trampoline itself on one
thread, a claim of every task; `next_level`'s is its only call of `next_level::{closure#0}`.

**The others:** `QuaternaryLayerState::leave_groups` (`Callees.LeaveGroupsSpec`); `eq_table`
(`ProverX64V3Clmul.Mle.EqTab.EqTableSpec`); `do_reserve_and_handle` of `lean_vm_core` for `F192`s
(`RawVec.ReserveSpecFor coreReserveSym 24 8 true`) and of `fiat_shamir` for bytes
(`TranscriptTier.ReserveSpec`); `RawVec<F192>::grow_one` (`RawVec.GrowOneSpecFor growOneLabel 24 8`);
and six drop glues, each freeing the buffers of the `Vec`s it reaches (`DropVecsSpec`).
-/

namespace ProverAsm.Bus.X64.Products

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Model.Gkr
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement.Bus.X64 ProverAsm.Contract.Bus.Callees ProverAsm.Contract.Bus.Balance
open ProverAsm.Statement.RawVec ProverX64V3Clmul.Mle.EqTab
open ProverX64V3Clmul.Mle.FillTab (Disp)
open ProverAsm.Statement.TranscriptTier (VecHdr BlocksLive stackRegion NotOwned)

@[expose] public section

/-! ## Labels -/

/-- `round_message_scalar::{closure#0}`, the window. -/
def rmsLabel : Label :=
  "_RNCNvMs0_NtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3gkrNtB7_20QuaternaryLayerState20round_message_scalars_0B9_"

/-- `fold_and_message_scalar::{closure#0}`, the task. -/
def famsLabel : Label :=
  "_RNCNvMs0_NtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3gkrNtB7_20QuaternaryLayerState23fold_and_message_scalar0B9_"

/-- `vertical::message::{closure#0}`. -/
def vMessageLabel : Label := "_RNCNvNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3gkr8vertical7message0B7_"

/-- `vertical::fold::{closure#2}`, the task. -/
def vFoldLabel : Label := "_RNCNvNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3gkr8vertical4folds2_0B7_"

/-- `fold_scalar::{closure#2}`, the window. -/
def foldWindowLabel : Label :=
  "_RNCNvMs0_NtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3gkrNtB7_20QuaternaryLayerState11fold_scalars0_0B9_"

/-- The trampoline of the job whose vtable is `gkrVtables[i]`: `0` `vertical::fold`, `1`
`round_message_scalar`, `2` `fold_and_message_scalar`, `3` `vertical::message`, `4` `fold_scalar`,
`5` `next_level`. -/
def trampoline (i : Fin 6) : Label := (gkrVtables[i]'(by simp [gkrVtables])).2

/-- `RawVec<F192>::grow_one`. -/
def growOneLabel : Label :=
  "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVecNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x34F192E8grow_oneBS_"

/-- `drop_glue::<[Leaves]>`. -/
def dropLeavesLabel : Label :=
  "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueSNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3gkr6LeavesEBG_"

/-- `drop_glue::<[QuaternaryLayerState]>`. -/
def dropLayersLabel : Label :=
  "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueSNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3gkr20QuaternaryLayerStateEBG_"

/-- `drop_glue::<SplitEq>`. -/
def dropSplitEqLabel : Label :=
  "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3gkr7SplitEqEBF_"

/-- `drop_glue::<[Vec<Vec<F192>>; 3]>`. -/
def dropLayerVecsLabel : Label :=
  "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueAINtNtCsgFX3jaOk65H_5alloc3vec3VecIBD_NtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x34F192EEj3_ECsfRVUItdVKpH_23lean_vm_core_x86v3clmul"

/-- `drop_glue::<array::Guard<Vec<Range<usize>>>>`: the slice at RDI of RSI `Vec`s. -/
def dropGuardLabel : Label :=
  "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueINtNtB4_5array5GuardINtNtCsgFX3jaOk65H_5alloc3vec3VecINtNtNtB4_3ops5range5RangejEEEECsfRVUItdVKpH_23lean_vm_core_x86v3clmul"

/-- `drop_glue::<Vec<Vec<MaybeUninit<F64>>>>`, which the tier's code shares for every `Vec` of `Vec`s. -/
def dropVecVecLabel : Label :=
  "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueINtNtCsgFX3jaOk65H_5alloc3vec3VecIBC_INtNtNtB4_3mem12maybe_uninit11MaybeUninitNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field6gf2_643F64EEEECsfRVUItdVKpH_23lean_vm_core_x86v3clmul"

/-! ## A closure's frame -/

/-- `P` holds in every memory that agrees with `d` on the bytes `inputs`. -/
def Reads (inputs : BitVec 64 → Prop) (P : DataMem → Prop) (d : DataMem) : Prop :=
  ∀ d', (∀ p, inputs p → d'.get? p = d.get? p) → P d'

/-- A closure's entry state, with `S` bytes of stack: the direction flag clear, RSP `8` modulo `16`;
the products' constants (`productsRodata`) and `memcpy`'s and `memset`'s GOT slots apart from what it
writes, the regions `outs`; its environment `P` read from the bytes `inputs` (`Reads`); the regions
mapped, off the stack and pairwise apart; the inputs apart from them and from the stack. -/
def TaskPre [Kraken.Labels] (S : Nat) (inputs : BitVec 64 → Prop) (P : DataMem → Prop)
    (outs : List (BitVec 64 × Nat)) (m : MachineData) : Prop :=
  m.df = false ∧ StackOk m S ∧ (rspOf m).toNat % 16 = 8 ∧ RodataPre S productsRodata outs m ∧
    GotAt m S outs ["memcpy", "memset"] ∧ Reads inputs P m.dmem ∧
    (∀ r ∈ outs, Mapped m.dmem r.1 r.2 ∧ OffStack m S r.1 r.2) ∧
    outs.Pairwise (fun a b ↦ Apart a.1 a.2 b.1 b.2) ∧
    ∀ p, inputs p → ¬ scratchRet m S p ∧ ¬ InRegions outs p

/-- A closure's return: the direction flag clear, the callee-saved registers and mapped memory kept,
memory changed only in `outs` and the stack, `Q` of the memory after. -/
def TaskPost (S : Nat) (outs : List (BitVec 64 × Nat)) (Q : DataMem → Prop) (m m' : MachineData) :
    Prop :=
  m'.df = false ∧ Saved m m' ∧ SameOutside m.dmem m'.dmem (fun p ↦ InRegions outs p ∨ scratch m S p) ∧
    Q m'.dmem

/-- The `[F192; 4]` at `a` is `v`. -/
def MsgAt (d : DataMem) (a : BitVec 64) (v : Msg) : Prop := EsAt d a (List.ofFn v)

/-- The `n` bytes from `a` are among the bytes `inp` a closure reads (`TaskPre`'s `inputs`): a
closure's environment names each object its code reads, so that the objects lie apart from the stack
and the outputs. -/
def Within (inp : BitVec 64 → Prop) (a : BitVec 64) (n : Nat) : Prop := ∀ i < n, inp (off a i)

/-- A `Vec<Range<usize>>` at `a` holding `rs`, its header and buffer within `inp`. -/
def RangesVecAt (inp : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64) (rs : List (Nat × Nat)) : Prop :=
  ∃ p, VecAt d a p rs.length ∧ RangesAt d p rs ∧ Within inp a 24 ∧ Within inp p (16 * rs.length)

/-- A `Vec<F192>` at `a` holding `v`, its header and buffer within `inp`. -/
def EVecAt (inp : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64) (v : Array E) : Prop :=
  ∃ p, VecEAt d a p v.toList ∧ Within inp a 24 ∧ Within inp p (24 * v.size)

/-- The `SplitEq` at `a` is `eq`, its header and `lo`'s and `hi`'s buffers within `inp`. -/
def SplitEqIn (inp : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64) (eq : SplitEq) : Prop :=
  SplitEqAt d a eq ∧ Within inp a 80 ∧ ∃ lp hp, VecEAt d a lp eq.lo.toList ∧
    VecEAt d (off a 24) hp eq.hi.toList ∧ Within inp lp (24 * eq.lo.size) ∧ Within inp hp (24 * eq.hi.size)

/-- The word at `a` points to `b`. -/
def PtrAt (d : DataMem) (a b : BitVec 64) : Prop := UsizeAt d a b.toNat

/-- The bytes of a group (`[F192x8; 8]`, 1536 bytes) as the vertical kernels store it: a function, so
that a job's effect is one, whose bytes mean the group through `R`. -/
structure GroupEnc (R : LaneReps) where
  enc : Vertical.Group → List UInt8
  length : ∀ g, (enc g).length = 1536
  rep : ∀ d a g, BytesAt d a (enc g) → GroupAt R d a (some g)

/-- The `SplitEq` at `a` is `eq`, with its `lo8` (the word `48`): `lo` eight entries at a time, as
`F192x8`s whose bytes mean their lanes through `R`; the header's 80 bytes and `lo8`'s buffer not
wrapping, the buffer 32-aligned (`F192x8`'s alignment, which the readers' `vmovdqa` needs); the
header and the buffers within `inp` (`SplitEqIn`). -/
def SplitEq8At (R : LaneReps) (inp : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64) (eq : SplitEq) : Prop :=
  SplitEqIn inp d a eq ∧ NoWrap a 80 ∧ ∃ p, VecAt d (off a 48) p (eq.lo.size / 8) ∧
    NoWrap p (192 * (eq.lo.size / 8)) ∧ p.toNat % 32 = 0 ∧ Within inp p (192 * (eq.lo.size / 8)) ∧
    ∀ i < eq.lo.size / 8, X8At R d (off p (192 * i)) fun q ↦ eq.lo.getD (8 * i + q) 0

/-! ## `round_message_scalar`'s window -/

/-- The window's message: the identity's runs skipped, `eq`'s sum of the pairs' quartic summands
over the pairs `index · R .. min (index · R + R) fullPairs`. -/
def rmsWindow (R fullPairs : Nat) (identity : List (Nat × Nat)) (eq : SplitEq) (values : Array E)
    (index : Nat) : Msg :=
  sumOpenRuns (index * R, min (index * R + R) fullPairs) identity fun run ↦
    eq.sum run fun pair w ↦ quarticSummand
      (LayerState.lines values pair fun c ↦ values.getD (8 * pair + 4 + c) 0) w

/-- The window's environment at `env`, five words: the window width `R`, the full pairs, the
identity's runs, the `SplitEq`, and the summand's environment, whose word holds the rows' `Vec`; each
object the code reads not wrapping (the env block, the words, the headers) and within `inp`. -/
def RmsEnvAt (inp : BitVec 64 → Prop) (d : DataMem) (env : BitVec 64) (R fullPairs : Nat)
    (identity : List (Nat × Nat)) (eq : SplitEq) (values : Array E) : Prop :=
  ∃ a b c e w v : BitVec 64, PtrAt d env a ∧ PtrAt d (off env 8) b ∧ PtrAt d (off env 16) c ∧
    PtrAt d (off env 24) e ∧ PtrAt d (off env 32) w ∧ UsizeAt d a R ∧ UsizeAt d b fullPairs ∧
    RangesVecAt inp d c identity ∧ SplitEqIn inp d e eq ∧ PtrAt d w v ∧ EVecAt inp d v values ∧
    NoWrap env 40 ∧ NoWrap a 8 ∧ NoWrap b 8 ∧ NoWrap c 24 ∧ NoWrap e 80 ∧ NoWrap w 8 ∧ NoWrap v 24 ∧
    Within inp env 40 ∧ Within inp a 8 ∧ Within inp b 8 ∧ Within inp w 8

/-- The window's entry state: the window `index` in RDX, its first pair at most the full pairs; the
identity's runs sorted (`runs` finds the first by `partition_point`); `eq`'s low bits below `64`
(`SplitEq::sum` shifts by `loBits & 63`, `shlx`/`shrx`, the model by `loBits`); the full pairs
within the rows (`SplitEq::sum`'s block end `((p >> loBits) + 1) << loBits` is a 64-bit word, which
wraps to a loop without end at a pair of `2 ^ 63`). -/
def RmsPre [Kraken.Labels] (S : Nat) (R fullPairs : Nat) (identity : List (Nat × Nat)) (eq : SplitEq)
    (values : Array E) (index : Nat) (inputs : BitVec 64 → Prop) (m : MachineData) : Prop :=
  TaskPre S inputs (fun d ↦ RmsEnvAt inputs d (reg m .rsi) R fullPairs identity eq values)
      [(reg m .rdi, 96)] m ∧
    (reg m .rdx).toNat = index ∧ 0 < R ∧ R ≤ 2 ^ 10 ∧ index * R ≤ fullPairs ∧ 24 * values.size < 2 ^ 63 ∧
    Sorted identity ∧ eq.loBits < 64 ∧ 8 * fullPairs ≤ values.size

/-- **`round_message_scalar`'s window's contract**: its message at RDI. -/
def RmsSpec [Host] (S : Nat) : Prop :=
  ∀ R fullPairs identity eq values index inputs, SpecOrStop (Kraken.label! rmsLabel)
    (RmsPre S R fullPairs identity eq values index inputs)
    (fun m m' ↦ TaskPost S [(reg m .rdi, 96)]
      (fun d ↦ MsgAt d (reg m .rdi) (rmsWindow R fullPairs identity eq values index)) m m')

/-! ## `fold_and_message_scalar`'s task -/

/-- The task's environment at `env`, eight words: the pairs, the folded rows, the identity's runs,
the rows' `Vec`, the challenge, the identity pairs' runs, the `SplitEq`, the output's address; each
object the code reads not wrapping (the env block, the words, the headers, the challenge) and within
`inp`. -/
def FamsEnvAt (inp : BitVec 64 → Prop) (d : DataMem) (env : BitVec 64) (pairs rows : Nat)
    (identity : List (Nat × Nat)) (values : Array E) (r : E) (identityPairs : List (Nat × Nat))
    (eq : SplitEq) (dst : BitVec 64) : Prop :=
  ∃ a b c v x ip e o : BitVec 64, PtrAt d env a ∧ PtrAt d (off env 8) b ∧ PtrAt d (off env 16) c ∧
    PtrAt d (off env 24) v ∧ PtrAt d (off env 32) x ∧ PtrAt d (off env 40) ip ∧ PtrAt d (off env 48) e ∧
    PtrAt d (off env 56) o ∧ UsizeAt d a pairs ∧ UsizeAt d b rows ∧ RangesVecAt inp d c identity ∧
    EVecAt inp d v values ∧ BytesAt d x r.toBytes ∧ RangesVecAt inp d ip identityPairs ∧
    SplitEqIn inp d e eq ∧ PtrAt d o dst ∧ NoWrap env 64 ∧ NoWrap a 8 ∧ NoWrap b 8 ∧ NoWrap c 24 ∧
    NoWrap v 24 ∧ NoWrap x 24 ∧ NoWrap ip 24 ∧ NoWrap e 80 ∧ NoWrap o 8 ∧ Within inp env 64 ∧
    Within inp a 8 ∧ Within inp b 8 ∧ Within inp x 24 ∧ Within inp o 8

/-- The rows task `index` publishes: `3072 · index` bytes into the output. -/
def famsOut (dst : BitVec 64) (r : E) (eq : SplitEq) (values : Array E) (rows pairs : Nat)
    (identity identityPairs : List (Nat × Nat)) (index : Nat) : BitVec 64 × Nat :=
  (off dst (3072 * index),
    24 * (LayerState.foldAndMessageTask r eq values rows pairs identity identityPairs index).1.size)

/-- The task's entry state: the task `index` in RDX, its first pair below the pairs; both runs
sorted; the output 8-aligned (`Stream::copy` copies the bytes past its streamed blocks as
`rest & 56`); `eq`'s low bits below `64` (`SplitEq::sum` shifts by `loBits & 63`); the pairs at
most the scalars (`SplitEq::sum`'s 64-bit block end wraps at a pair of `2 ^ 63`). -/
def FamsPre [Kraken.Labels] (S : Nat) (pairs rows : Nat) (identity : List (Nat × Nat)) (values : Array E)
    (r : E) (identityPairs : List (Nat × Nat)) (eq : SplitEq) (dst : BitVec 64) (index : Nat)
    (inputs : BitVec 64 → Prop) (m : MachineData) : Prop :=
  TaskPre S inputs (fun d ↦ FamsEnvAt inputs d (reg m .rsi) pairs rows identity values r identityPairs eq dst)
      [(reg m .rdi, 96), famsOut dst r eq values rows pairs identity identityPairs index] m ∧
    (reg m .rdx).toNat = index ∧ 16 * index < pairs ∧ 24 * values.size < 2 ^ 63 ∧ Sorted identity ∧
    Sorted identityPairs ∧ dst.toNat % 8 = 0 ∧ eq.loBits < 64 ∧ pairs ≤ values.size

/-- **`fold_and_message_scalar`'s task's contract**: its rows at the output, its message at RDI. -/
def FamsSpec [Host] (S : Nat) : Prop :=
  ∀ pairs rows identity values r identityPairs eq dst index inputs, SpecOrStop (Kraken.label! famsLabel)
    (FamsPre S pairs rows identity values r identityPairs eq dst index inputs)
    (fun m m' ↦
      let res := LayerState.foldAndMessageTask r eq values rows pairs identity identityPairs index
      TaskPost S [(reg m .rdi, 96), famsOut dst r eq values rows pairs identity identityPairs index]
        (fun d ↦ MsgAt d (reg m .rdi) res.2 ∧ EsAt d (off dst (3072 * index)) res.1.toList) m m')

/-! ## `vertical::message`'s task -/

/-- The task's environment at `env`: the word of the groups' count, the `SplitEq`'s address, the
identity's runs and the rows as slices (an address and a length each); the env block and the count's
word not wrapping; each object the code reads within `inp`. -/
def VMessageEnvAt (R : LaneReps) (inp : BitVec 64 → Prop) (d : DataMem) (env : BitVec 64)
    (values : Array E) (ones : List (Nat × Nat)) (eq : SplitEq) : Prop :=
  ∃ g e op vp : BitVec 64, PtrAt d env g ∧ PtrAt d (off env 8) e ∧ PtrAt d (off env 16) op ∧
    NoWrap env 48 ∧ NoWrap g 8 ∧
    UsizeAt d (off env 24) ones.length ∧ PtrAt d (off env 32) vp ∧ UsizeAt d (off env 40) values.size ∧
    UsizeAt d g ((values.size + 63) / 64) ∧ SplitEq8At R inp d e eq ∧ RangesAt d op ones ∧
    EsAt d vp values.toList ∧ Within inp env 48 ∧ Within inp g 8 ∧ Within inp op (16 * ones.length) ∧
    Within inp vp (24 * values.size)

/-- The `SplitEq` fits the groups: the code shifts a group by `loBits - 3` modulo `64` (`shrx`,
`bzhi`), the model by `loBits - 3`, and every block a task flushes is below `hi`'s size
(`FlushPre`). -/
def EqFits (eq : SplitEq) (groups : Nat) : Prop :=
  3 ≤ eq.loBits ∧ eq.loBits < 67 ∧ (groups - 1) / 2 ^ (eq.loBits - 3) < eq.hi.size

/-- The task's entry state: the task in RDX, below the tasks; the `SplitEq` fitting the groups; the
identity's runs sorted (the code finds a group's run by binary search, `partition_point`). -/
def VMessagePre [Kraken.Labels] (R : LaneReps) (S : Nat) (values : Array E) (ones : List (Nat × Nat))
    (eq : SplitEq) (task : Nat) (inputs : BitVec 64 → Prop) (m : MachineData) : Prop :=
  TaskPre S inputs (fun d ↦ VMessageEnvAt R inputs d (reg m .rsi) values ones eq) [(reg m .rdi, 96)] m ∧
    (reg m .rdx).toNat = task ∧ task * Vertical.TASK < (values.size + 63) / 64 ∧
    24 * values.size < 2 ^ 63 ∧ EqFits eq ((values.size + 63) / 64) ∧ Sorted ones

/-- **`vertical::message`'s task's contract**: its message at RDI. -/
def VMessageSpec [Host] (R : LaneReps) (S : Nat) : Prop :=
  ∀ values ones eq task inputs, SpecOrStop (Kraken.label! vMessageLabel)
    (VMessagePre R S values ones eq task inputs)
    (fun m m' ↦ TaskPost S [(reg m .rdi, 96)]
      (fun d ↦ MsgAt d (reg m .rdi) (Vertical.messageTask values ones eq task)) m m')

/-! ## `vertical::fold`'s task -/

/-- The `vertical::Input` at `a` (40 bytes, mapped, the tag's padding included) is `x`: its `Data`'s
tag (`0` rows, `1` groups, four bytes) at `0` and its slice at `8`, the identity's runs as a slice at
`24`; the slices within `inp`. -/
def InputAt (R : LaneReps) (inp : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64) (x : Vertical.Input) :
    Prop :=
  Mapped d a 40 ∧ (match x.data with
    | .rows v => WordAt d a 4 0 ∧ ∃ p, PtrAt d (off a 8) p ∧ UsizeAt d (off a 16) v.size ∧
      EsAt d p v.toList ∧ Within inp p (24 * v.size)
    | .groups gs => WordAt d a 4 1 ∧ ∃ p, PtrAt d (off a 8) p ∧ UsizeAt d (off a 16) gs.size ∧
      NoWrap p (1536 * gs.size) ∧ Within inp p (1536 * gs.size) ∧
      ∀ i (h : i < gs.size), GroupAt R d (off p (1536 * i)) gs[i]) ∧
    ∃ p, PtrAt d (off a 24) p ∧ UsizeAt d (off a 32) x.ones.length ∧ RangesAt d p x.ones ∧
      Within inp p (16 * x.ones.length)

/-- What a fold's input must satisfy for the code to read it as the model: its runs sorted (the code's
`covered` is `partition_point`, a binary search), and every group of `.groups` that the runs do not
cover written (the Rust's `assume_init`). -/
def VInputOk (x : Vertical.Input) : Prop :=
  Sorted x.ones ∧ ∀ gs, x.data = .groups gs → ∀ i (h : i < gs.size), gs[i] = none →
    Vertical.covered x.ones (16 * i) (16 * i + 16) = true

/-- The task's environment at `env`, seven words: the task list's `Vec` (`(tree, first group)`s,
`vfoldTasks`), the `SplitEq`, the three trees' output counts, their identity's runs coarsened once
(three `Vec`s), the three inputs, the challenge as an `F192x8`, the three outputs' addresses; each object the code
reads not wrapping (the env block, the headers, the arrays of words) and within `inp`; the challenge
32-aligned (`vmovaps`). -/
def VFoldEnvAt (R : LaneReps) (inp : BitVec 64 → Prop) (d : DataMem) (env : BitVec 64)
    (inputs : Fin 3 → Vertical.Input) (r : E) (eq : SplitEq) (dst : Fin 3 → BitVec 64) : Prop :=
  let tasks := vfoldTasks (vNOut inputs)
  ∃ tv e n o i x q tp : BitVec 64, PtrAt d env tv ∧ PtrAt d (off env 8) e ∧ PtrAt d (off env 16) n ∧
    PtrAt d (off env 24) o ∧ PtrAt d (off env 32) i ∧ PtrAt d (off env 40) x ∧ PtrAt d (off env 48) q ∧
    VecAt d tv tp tasks.length ∧ NoWrap env 56 ∧ NoWrap tv 24 ∧ NoWrap tp (16 * tasks.length) ∧
    NoWrap n 24 ∧ NoWrap o 72 ∧ NoWrap i 120 ∧ NoWrap x 192 ∧ NoWrap q 24 ∧ x.toNat % 32 = 0 ∧
    Within inp env 56 ∧ Within inp tv 24 ∧ Within inp tp (16 * tasks.length) ∧ Within inp n 24 ∧
    Within inp o 72 ∧ Within inp i 120 ∧ Within inp x 192 ∧ Within inp q 24 ∧
    (∀ k (h : k < tasks.length), UsizeAt d (off tp (16 * k)) tasks[k].1 ∧
      UsizeAt d (off tp (16 * k + 8)) tasks[k].2) ∧
    SplitEq8At R inp d e eq ∧ X8At R d x (fun _ ↦ r) ∧
    ∀ t : Fin 3, UsizeAt d (off n (8 * t.val)) (Vertical.nOutOf inputs t) ∧
      RangesVecAt inp d (off o (24 * t.val)) (coarsen (inputs t).ones 1) ∧
      InputAt R inp d (off i (40 * t.val)) (inputs t) ∧ PtrAt d (off q (8 * t.val)) (dst t)

/-- The groups task `i` folds: its tree `t`'s output groups from `first`, those the identity's runs
do not cover. -/
def vfoldGroups (inputs : Fin 3 → Vertical.Input) (i : Nat) : List (Fin 3 × Nat) :=
  let task := (vfoldTasks (vNOut inputs)).getD i (0, 0)
  if h : task.1 < 3 then
    ((List.range' task.2 (min (task.2 + Vertical.TASK) (vNOut inputs task.1) - task.2)).filter
      fun g ↦ !Vertical.covered (coarsen (inputs ⟨task.1, h⟩).ones 1) (16 * g) (16 * g + 16)).map
      fun g ↦ (⟨task.1, h⟩, g)
  else []

/-- The output group `g` of tree `t`: 1536 bytes from `dst t`. -/
def vfoldOut (dst : Fin 3 → BitVec 64) (j : Fin 3 × Nat) : BitVec 64 × Nat := (off (dst j.1) (1536 * j.2), 1536)

/-- The task's entry state: the task in RDX, below the tasks; the outputs 32-aligned (the groups'
`vmovntdq` stores); `eq` fits each tree's output groups (`EqFits`); each input as the code reads it (`VInputOk`). -/
def VFoldPre [Kraken.Labels] (R : LaneReps) (S : Nat) (inputs : Fin 3 → Vertical.Input) (r : E)
    (eq : SplitEq) (dst : Fin 3 → BitVec 64) (i : Nat) (inp : BitVec 64 → Prop) (m : MachineData) :
    Prop :=
  TaskPre S inp (fun d ↦ VFoldEnvAt R inp d (reg m .rsi) inputs r eq dst)
      ((reg m .rdi, 288) :: (vfoldGroups inputs i).map (vfoldOut dst)) m ∧
    (reg m .rdx).toNat = i ∧ i < (vfoldTasks (vNOut inputs)).length ∧ ∀ t, (dst t).toNat % 32 = 0 ∧
      EqFits eq (Vertical.nOutOf inputs t) ∧ VInputOk (inputs t)

/-- **`vertical::fold`'s task's contract**: each group it folds written (`Vertical.foldGroup`, its
bytes `enc`), its three messages at RDI (`vfoldValue`), tree by tree. -/
def VFoldSpec [Host] (R : LaneReps) (enc : GroupEnc R) (S : Nat) : Prop :=
  ∀ inputs r eq dst i inp, SpecOrStop (Kraken.label! vFoldLabel) (VFoldPre R S inputs r eq dst i inp)
    (fun m m' ↦ TaskPost S ((reg m .rdi, 288) :: (vfoldGroups inputs i).map (vfoldOut dst))
      (fun d ↦ EsAt d (reg m .rdi) ((List.finRange 3).flatMap fun t ↦ List.ofFn (vfoldValue inputs r eq i t)) ∧
        ∀ j ∈ vfoldGroups inputs i,
          BytesAt d (vfoldOut dst j).1 (enc.enc (Vertical.foldGroup inputs (Vertical.splat r) j.1 j.2))) m m')

/-! ## `fold_scalar`'s window -/

/-- The window's environment at `env`: the identity's runs, and the row fold's environment, two
words: the rows' `Vec`, the challenge; each object the code reads not wrapping (the env block, the
fold's environment, the headers, the challenge) and within `inp`. -/
def FoldWindowEnvAt (inp : BitVec 64 → Prop) (d : DataMem) (env : BitVec 64) (identity : List (Nat × Nat))
    (values : Array E) (r : E) : Prop :=
  ∃ c f v x : BitVec 64, PtrAt d env c ∧ PtrAt d (off env 8) f ∧ PtrAt d f v ∧ PtrAt d (off f 8) x ∧
    RangesVecAt inp d c identity ∧ EVecAt inp d v values ∧ BytesAt d x r.toBytes ∧ NoWrap env 16 ∧
    NoWrap c 24 ∧ NoWrap f 16 ∧ NoWrap v 24 ∧ NoWrap x 24 ∧ Within inp env 16 ∧ Within inp f 16 ∧
    Within inp x 24

/-- The window's entry state: the first row `base` in RSI, the output's `4·n` slots at RDX, RCX; the
identity's runs sorted; the output 8-aligned (`Stream::copy` copies the bytes past its streamed
blocks as `rest & 56`). -/
def FoldWindowPre [Kraken.Labels] (S : Nat) (identity : List (Nat × Nat)) (values : Array E) (r : E)
    (base n : Nat) (inputs : BitVec 64 → Prop) (m : MachineData) : Prop :=
  TaskPre S inputs (fun d ↦ FoldWindowEnvAt inputs d (reg m .rdi) identity values r)
      [(reg m .rdx, 24 * (4 * n))] m ∧
    (reg m .rsi).toNat = base ∧ (reg m .rcx).toNat = 4 * n ∧ 2 * (base + n) ≤ values.size / 4 ∧
    24 * values.size < 2 ^ 63 ∧ Sorted identity ∧ (reg m .rdx).toNat % 8 = 0

/-- **`fold_scalar`'s window's contract**: the folded rows `base .. base + n` at the output. -/
def FoldWindowSpec [Host] (S : Nat) : Prop :=
  ∀ identity values r base n inputs, SpecOrStop (Kraken.label! foldWindowLabel)
    (FoldWindowPre S identity values r base n inputs)
    (fun m m' ↦ TaskPost S [(reg m .rdx, 24 * (4 * n))]
      (fun d ↦ EsAt d (reg m .rdx) (LayerState.foldedRows values r identity base n).toList) m m')

/-! ## The jobs -/

/-- The `tls_index` of the trampolines' local-dynamic access to `WORKER_ID`. -/
def tlsIndex : Label :=
  "_RNvNCNKNvCsbEINLP2WzYj_8parallel9WORKER_ID0s_023___RUST_STD_INTERNAL_VAL@TLSLD"

/-- The `tls_index` in place: mapped, not wrapping around, its offset word `0`. -/
def TlsIndexAt [Kraken.Labels] (d : DataMem) : Prop :=
  Mapped d (addrOf tlsIndex) 16 ∧ NoWrap (addrOf tlsIndex) 16 ∧ WordAt d (addrOf tlsIndex + 8#64) 8 0

/-- The `F192` whose three limbs are at `a`. -/
def eOf (d : DataMem) (a : BitVec 64) : E :=
  E.ofLimbs (K.ofLane (wordOf d a 8).toUInt64) (K.ofLane (wordOf d (off a 8) 8).toUInt64)
    (K.ofLane (wordOf d (off a 16) 8).toUInt64)

/-- `bs` written from `a`. -/
def putBytes (d : DataMem) (a : BitVec 64) (bs : List UInt8) : DataMem :=
  writeBytes d a (fun i ↦ bs.getD i 0) bs.length

/-- The products' constants (`productsRodata`) in place: their bytes, not wrapping around, aligned
(`TableAt` without the stack, which `JobSpec`'s `J` keeps apart). -/
def RodataIn [Kraken.Labels] (d : DataMem) : Prop :=
  ∀ t ∈ productsRodata, BytesAt d (Kraken.label! t.1).toBitVec t.2 ∧
    NoWrap (Kraken.label! t.1).toBitVec t.2.length ∧ (Kraken.label! t.1).toBitVec.toNat % tableAlign t.1 = 0

/-- The constants' bytes. -/
def RodataBytes [Kraken.Labels] (p : BitVec 64) : Prop := InRegions (tableRegions productsRodata) p

/-! ### `map_reduce`'s slots -/

/-- A `drain_into_slots` job's environment: `data` holds the slots' view `v` (the slots' address,
the width `1`, the count `T`) and the closures `rc`, whose word is the map closure's environment
`env`; `T` slots of `stride` bytes, each an `Option` of `k` `F192`s (its tag word, the values). -/
structure SlotView where
  data : BitVec 64
  v : BitVec 64
  rc : BitVec 64
  env : BitVec 64
  slots : BitVec 64
  T : Nat
  stride : Nat
  k : Nat

namespace SlotView

/-- The words the trampoline reads, with their values. -/
def words (y : SlotView) : List (BitVec 64 × Nat) :=
  [(y.data, y.v.toNat), (off y.data 8, y.rc.toNat), (y.v, y.slots.toNat), (off y.v 8, 1),
    (off y.v 16, y.T), (y.rc, y.env.toNat)]

/-- Slot `w`'s address. -/
def slot (y : SlotView) (w : Nat) : BitVec 64 := off y.slots (y.stride * w)

/-- The slots' bytes. -/
def Slots (y : SlotView) (p : BitVec 64) : Prop := InRange y.slots (y.stride * y.T) p

/-- Slot `a`'s values: its `k` `F192`s if its tag's low bit is set, else zeros. -/
def vals (y : SlotView) (d : DataMem) (a : BitVec 64) : List E :=
  if wordOf d a 8 % 2 = 1 then (List.range y.k).map fun j ↦ eOf d (off a (8 + 24 * j))
  else List.replicate y.k 0

/-- A claim's effect on its worker's slot, from the values `val` of the tasks: `Some` of the slot's
values plus those of the claim's tasks, in order. -/
def slotEff (y : SlotView) (val : Nat → List E) (c : Claim) (d : DataMem) : DataMem :=
  let acc := (List.range' c.start (c.stop - c.start)).foldl
    (fun acc i ↦ List.zipWith (· + ·) acc (val i)) (y.vals d (y.slot c.worker))
  putBytes d (y.slot c.worker) (LeanVM.Protocol.KeccakHash.wordBytes (1 : UInt64) ++ acc.flatMap E.toBytes)

/-- The slots' invariant: the words, the slots mapped, not wrapping around and each `8 + 24·k`
bytes within its stride, the words not wrapping around and apart from the slots, the `tls_index` in
place and apart from them; `data`'s two words and `v`'s three not wrapping around, as the trampoline
reads each pair off one pointer. -/
def Inv [Kraken.Labels] (y : SlotView) (d : DataMem) : Prop :=
  (∀ w ∈ y.words, WordAt d w.1 8 w.2 ∧ w.1.toNat + 8 ≤ 2 ^ 64 ∧
      ∀ i < 8, ¬ y.Slots (w.1 + BitVec.ofNat 64 i)) ∧
    Mapped d y.slots (y.stride * y.T) ∧ y.slots.toNat + y.stride * y.T < 2 ^ 64 ∧ 8 + 24 * y.k ≤ y.stride ∧
    TlsIndexAt d ∧ (∀ i < 16, ¬ y.Slots (addrOf tlsIndex + BitVec.ofNat 64 i)) ∧
    NoWrap y.data 16 ∧ NoWrap y.v 24

/-- The bytes the trampoline reads or writes: the words, the slots, the `tls_index`, the running
thread's `WORKER_ID` at `cell`. -/
def J [Kraken.Labels] (y : SlotView) (cell : BitVec 64) (p : BitVec 64) : Prop :=
  y.Slots p ∨ (∃ w ∈ y.words, InRange w.1 8 p) ∨ InRange (addrOf tlsIndex) 16 p ∨ InRange cell 8 p

end SlotView

/-- **A `drain_into_slots` job's contract**, trampoline `i`, `tasks` tasks on the `y.T` workers'
slots: from the map closure's environment `P`, read from the bytes `inputs` apart from the slots, a
claim writes each of its tasks' outputs (`out`, its bytes `W`, apart from the rest) and folds their
values `val` into its worker's slot. The outputs miss the slots: the trampoline writes its slot back
after the tasks, the model reads the slot after their outputs. Every byte of `inputs` and `W` is
mapped: the closures' `TaskPre` needs their outputs mapped, and `__tls_get_addr`'s `RtPost` may change
unmapped bytes. -/
def SlotJobSpec [Host] (rt : Runtime) (S dtp : Nat) (cell : BitVec 64) (i : Fin 6) (y : SlotView)
    (vt : BitVec 64) (tasks : Nat) (P : DataMem → Prop) (inputs : BitVec 64 → Prop)
    (val : Nat → List E) (out : Nat → DataMem → DataMem) (W : BitVec 64 → Prop) : Prop :=
  ∀ tbs, JobSpec rt S y.T tbs dtp ⟨y.data, vt, tasks, Kraken.label! (trampoline i)⟩ cell
    (fun d ↦ y.Inv d ∧ RodataIn d ∧ Reads inputs P d ∧
      (∀ p, inputs p ∨ RodataBytes p → ¬ y.Slots p ∧ ¬ W p) ∧ (∀ p, W p → ¬ y.Slots p) ∧
      ∀ p, inputs p ∨ W p → (d.get? p).isSome)
    (fun p ↦ y.J cell p ∨ RodataBytes p ∨ inputs p ∨ W p) (fun _ _ ↦ True)
    (fun c d ↦ y.slotEff val c (loopEff out c d)) Eq (fun _ ↦ [])

/-- **`round_message_scalar`'s job** (trampoline `1`): windows of `R` pairs, slots of 128 bytes
holding an `Option<[F192; 4]>`. -/
def RmsJobSpec [Host] (rt : Runtime) (S dtp : Nat) (cell : BitVec 64) : Prop :=
  ∀ (y : SlotView) vt R fullPairs identity eq values inputs, y.stride = 128 → y.k = 4 →
    Sorted identity → eq.loBits < 64 → 8 * fullPairs ≤ values.size → 0 < R →
    R ≤ 2 ^ 10 → 24 * values.size < 2 ^ 63 →
    SlotJobSpec rt S dtp cell 1 y vt ((fullPairs + R - 1) / R)
      (fun d ↦ RmsEnvAt inputs d y.env R fullPairs identity eq values) inputs
      (fun i ↦ List.ofFn (rmsWindow R fullPairs identity eq values i)) (fun _ d ↦ d) (fun _ ↦ False)

/-- The output rows of `fold_and_message_scalar`'s tasks, `128` scalars a task from `dst`. -/
def famsRows (dst : BitVec 64) (rows : Nat) (p : BitVec 64) : Prop := InRange dst (24 * (4 * rows)) p

/-- **`fold_and_message_scalar`'s job** (trampoline `2`): tasks of sixteen pairs, each publishing
its rows into the output and adding its message to its slot (128 bytes, an `Option<[F192; 4]>`). -/
def FamsJobSpec [Host] (rt : Runtime) (S dtp : Nat) (cell : BitVec 64) : Prop :=
  ∀ (y : SlotView) vt pairs rows identity values r identityPairs eq dst inputs, y.stride = 128 → y.k = 4 →
    Sorted identity → Sorted identityPairs → dst.toNat % 8 = 0 → eq.loBits < 64 →
    pairs = (rows + 1) / 2 → rows = (values.size / 4 + 1) / 2 → 24 * values.size < 2 ^ 63 →
    NoWrap dst (24 * (4 * rows)) →
    let task := LayerState.foldAndMessageTask r eq values rows pairs identity identityPairs
    SlotJobSpec rt S dtp cell 2 y vt ((pairs + 15) / 16)
      (fun d ↦ FamsEnvAt inputs d y.env pairs rows identity values r identityPairs eq dst) inputs
      (fun i ↦ List.ofFn (task i).2)
      (fun i d ↦ putBytes d (off dst (3072 * i)) ((task i).1.toList.flatMap E.toBytes)) (famsRows dst rows)

/-- **`vertical::message`'s job** (trampoline `3`): tasks of `TASK` groups, slots of 128 bytes
holding an `Option<[F192; 4]>`. -/
def VMessageJobSpec [Host] (R : LaneReps) (rt : Runtime) (S dtp : Nat) (cell : BitVec 64) : Prop :=
  ∀ (y : SlotView) vt values ones eq inputs, y.stride = 128 → y.k = 4 → 24 * values.size < 2 ^ 63 →
    EqFits eq ((values.size + 63) / 64) → Sorted ones →
    SlotJobSpec rt S dtp cell 3 y vt (((values.size + 63) / 64 + Vertical.TASK - 1) / Vertical.TASK)
      (fun d ↦ VMessageEnvAt R inputs d y.env values ones eq) inputs
      (fun i ↦ List.ofFn (Vertical.messageTask values ones eq i)) (fun _ d ↦ d) (fun _ ↦ False)

/-- The output groups of every tree. -/
def vfoldW (inputs : Fin 3 → Vertical.Input) (dst : Fin 3 → BitVec 64) (p : BitVec 64) : Prop :=
  ∃ t : Fin 3, InRange (dst t) (1536 * Vertical.nOutOf inputs t) p

/-- **`vertical::fold`'s job** (trampoline `0`): its tasks (`vfoldTasks`), each writing the groups
it folds (`enc`) and adding its three messages to its slot (384 bytes, an `Option<[[F192; 4]; 3]>`). -/
def VFoldJobSpec [Host] (R : LaneReps) (enc : GroupEnc R) (rt : Runtime) (S dtp : Nat) (cell : BitVec 64) :
    Prop :=
  ∀ (y : SlotView) vt inputs r eq dst inp, y.stride = 384 → y.k = 12 →
    (∀ t : Fin 3, NoWrap (dst t) (1536 * Vertical.nOutOf inputs t)) → (∀ t, (dst t).toNat % 32 = 0) →
    (∀ t, EqFits eq (Vertical.nOutOf inputs t)) → (∀ t, VInputOk (inputs t)) →
    SlotJobSpec rt S dtp cell 0 y vt (vfoldTasks (vNOut inputs)).length
      (fun d ↦ VFoldEnvAt R inp d y.env inputs r eq dst) inp
      (fun i ↦ (List.finRange 3).flatMap fun t ↦ List.ofFn (vfoldValue inputs r eq i t))
      (fun i d ↦ (vfoldGroups inputs i).foldl (fun d j ↦
        putBytes d (vfoldOut dst j).1 (enc.enc (Vertical.foldGroup inputs (Vertical.splat r) j.1 j.2))) d)
      (vfoldW inputs dst)

/-! ### `chunks_mut`'s chunks -/

/-- A `for_each_chunks_mut` job's environment: `data` holds `w0`, whose word `8` is the chunks'
view `v` (the destination `dst`, the chunk's width and the length, in `F192`s), and whose word `0`
starts the closure's chain (`chain`, words and their values). Task `t` writes chunk `t`. -/
structure ChunksView where
  data : BitVec 64
  w0 : BitVec 64
  v : BitVec 64
  dst : BitVec 64
  width : Nat
  len : Nat
  chain : List (BitVec 64 × Nat)

namespace ChunksView

/-- The words the trampoline reads, with their values. -/
def words (y : ChunksView) : List (BitVec 64 × Nat) :=
  [(y.data, y.w0.toNat), (off y.w0 8, y.v.toNat), (y.v, y.dst.toNat), (off y.v 8, y.width),
    (off y.v 16, y.len)] ++ y.chain

/-- Chunk `t`: its first scalar and its scalars. -/
def chunk (y : ChunksView) (t : Nat) : Nat × Nat := (y.width * t, min y.width (y.len - y.width * t))

/-- The destination's bytes. -/
def Dst (y : ChunksView) (p : BitVec 64) : Prop := InRange y.dst (24 * y.len) p

/-- The job's tasks. -/
def tasks (y : ChunksView) : Nat := (y.len + y.width - 1) / y.width

/-- The invariant: the words in place, not wrapping around and apart from the destination; the
destination mapped and not wrapping around; the width positive; `w0`'s two words and `v`'s three
not wrapping around, as the trampoline reads each pair off one pointer. -/
def Inv (y : ChunksView) (d : DataMem) : Prop :=
  (∀ w ∈ y.words, WordAt d w.1 8 w.2 ∧ w.1.toNat + 8 ≤ 2 ^ 64 ∧
      ∀ i < 8, ¬ y.Dst (w.1 + BitVec.ofNat 64 i)) ∧
    Mapped d y.dst (24 * y.len) ∧ y.dst.toNat + 24 * y.len < 2 ^ 64 ∧ 0 < y.width ∧
    NoWrap y.w0 16 ∧ NoWrap y.v 24

/-- The words and the destination. -/
def J (y : ChunksView) (p : BitVec 64) : Prop := y.Dst p ∨ ∃ w ∈ y.words, InRange w.1 8 p

/-- A claim: its tasks in order, task `t` writing `vals t` at its chunk. -/
def eff (y : ChunksView) (vals : Nat → List E) : Claim → DataMem → DataMem :=
  loopEff fun t d ↦ putBytes d (off y.dst (24 * (y.chunk t).1)) ((vals t).flatMap E.toBytes)

end ChunksView

/-- **A `for_each_chunks_mut` job's contract**, trampoline `i` on `T` workers: from the closure's
environment `P`, read from the bytes `inputs` apart from the destination, task `t` writes `vals t`
at its chunk. -/
def ChunksJobSpec [Host] (rt : Runtime) (S dtp : Nat) (cell : BitVec 64) (i : Fin 6) (y : ChunksView)
    (vt : BitVec 64) (P : DataMem → Prop) (inputs : BitVec 64 → Prop) (vals : Nat → List E) : Prop :=
  ∀ T tbs, JobSpec rt S T tbs dtp ⟨y.data, vt, y.tasks, Kraken.label! (trampoline i)⟩ cell
    (fun d ↦ y.Inv d ∧ RodataIn d ∧ Reads inputs P d ∧ ∀ p, inputs p ∨ RodataBytes p → ¬ y.Dst p)
    (fun p ↦ y.J p ∨ RodataBytes p ∨ inputs p) (fun _ _ ↦ True) (y.eff vals) Eq (fun _ ↦ [])

/-- **`fold_scalar`'s job** (trampoline `4`): windows of `R` rows, `4·R` scalars a chunk, the
window's closure environment at `e`, reached by the chain `w0 → a`, `a → b`, `b → p`, `b + 8 → c`,
`c → R`, `p → e`; `b`'s two words not wrapping around. -/
def FoldScalarJobSpec [Host] (rt : Runtime) (S dtp : Nat) (cell : BitVec 64) : Prop :=
  ∀ (y : ChunksView) vt (a b p c e : BitVec 64) R fullRows identity values r inputs,
    y.chain = [(y.w0, a.toNat), (a, b.toNat), (b, p.toNat), (off b 8, c.toNat), (c, R), (p, e.toNat)] →
    NoWrap b 16 →
    y.width = 4 * R → y.len = 4 * fullRows → y.dst.toNat % 8 = 0 → Sorted identity → 0 < R →
    2 * fullRows ≤ values.size / 4 → 24 * values.size < 2 ^ 63 →
    ChunksJobSpec rt S dtp cell 4 y vt (fun d ↦ FoldWindowEnvAt inputs d e identity values r) inputs
      fun t ↦ (LayerState.foldedRows values r identity (t * R) (min R (fullRows - t * R))).toList

/-- **`next_level`'s job** (trampoline `5`): chunks of `512` products, the level `cur` at `cp`,
reached by the chain `w0 → a`, `a → h`, `h → cp`, `h + 8 → |cur|` (`h`'s two words not wrapping
around); task `t`'s products those of the four-tuples of its chunk (`products_into` through a
stage, then `memcpy` and streaming stores). The inputs are none of the constants' bytes
(`products_into` reads its constants apart from its input slice). -/
def NextLevelJobSpec [Host] (rt : Runtime) (S dtp : Nat) (cell : BitVec 64) : Prop :=
  ∀ (y : ChunksView) vt (a h cp : BitVec 64) (cur : List E) inputs,
    y.chain = [(y.w0, a.toNat), (a, h.toNat), (h, cp.toNat), (off h 8, cur.length)] → NoWrap h 16 →
    (∀ p, inputs p → ¬ RodataBytes p) →
    y.width = 512 → y.dst.toNat % 8 = 0 → 4 * y.len ≤ cur.length → 24 * cur.length < 2 ^ 63 →
    ChunksJobSpec rt S dtp cell 5 y vt (fun d ↦ EsAt d cp cur) inputs fun t ↦
      (LeanVM.Prover.mulPairsA (LeanVM.Prover.mulPairsA
        (cur.toArray.extract (4 * (y.chunk t).1) (4 * ((y.chunk t).1 + (y.chunk t).2))))).toList

/-! ## The drop glues -/

/-- The buffers of the `Vec`s with headers `vs` at `hs` (address, element size). -/
def vecBlocks (hs : List (BitVec 64 × Nat)) (vs : List VecHdr) : List (BitVec 64 × Nat) :=
  (hs.zip vs).flatMap fun p ↦ p.2.block p.1.2

/-- A drop glue's entry state: the runtime at `σ`, the direction flag clear; at each of the
addresses `hs m` the glue reads a `Vec` header `vs` (capacity, pointer), its buffer of the
header's element size live; the buffers apart from each other and the stack; the headers none of
the runtime's and off the stack. -/
def DropVecsPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState)
    (hs : MachineData → List (BitVec 64 × Nat)) (vs : List VecHdr) (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ m.df = false ∧ (hs m).length = vs.length ∧
    (∀ p ∈ (hs m).zip vs, RawVecAt m.dmem p.1.1 p.2 ∧ p.1.2 * p.2.cap.toNat < 2 ^ 63 ∧
      OffStack m S p.1.1 16 ∧ NotOwned σ [(p.1.1, 16)]) ∧
    BlocksLive σ m.dmem (vecBlocks (hs m) vs) ∧ TranscriptTier.Disjoint (stackRegion m S :: vecBlocks (hs m) vs)

/-- A drop glue's return: the runtime took the buffers back, memory changed only in them, its
memory and the stack. -/
def DropVecsPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState)
    (hs : MachineData → List (BitVec 64 × Nat)) (vs : List VecHdr) (m m' : MachineData) : Prop :=
  ∃ σ', RtPost rt S σ σ' (InRegions (vecBlocks (hs m) vs)) m m' ∧ m'.df = false ∧
    σ.live.Perm (vecBlocks (hs m) vs ++ σ'.live)

/-- **A drop glue's contract**: it frees the buffers of the `Vec`s whose headers are at `hs`. -/
def DropVecsSpec [Host] (sym : Label) (hs : MachineData → List (BitVec 64 × Nat)) (rt : Runtime) (S : Nat) :
    Prop :=
  ∀ σ vs, Spec (Kraken.label! sym) (DropVecsPre rt S σ hs vs) (DropVecsPost rt S σ hs vs)

/-- The `n` records of `stride` bytes from `a`, the `Vec`s at the offsets `fs` (offset, element
size) of each. -/
def recordHdrs (a : BitVec 64) (n stride : Nat) (fs : List (Nat × Nat)) : List (BitVec 64 × Nat) :=
  (List.range n).flatMap fun i ↦ fs.map fun f ↦ (off a (stride * i + f.1), f.2)

/-- The headers of a `Vec<Vec<_>>` at `a`, inner elements of `size` bytes: the inner `Vec`s in its
buffer, then itself. -/
def vecVecHdrs (d : DataMem) (a : BitVec 64) (size : Nat) : List (BitVec 64 × Nat) :=
  recordHdrs (BitVec.ofNat 64 (wordOf d (off a 8) 8)) (wordOf d (off a 16) 8) 24 [(0, size)] ++ [(a, 24)]

/-- `drop_glue::<[Leaves]>` (RDI, RSI): `values`, `fours`, `sixteens`, `ones`. -/
def leavesHdrs (m : MachineData) : List (BitVec 64 × Nat) :=
  recordHdrs (reg m .rdi) (reg m .rsi).toNat 96 [(0, 24), (24, 24), (48, 24), (72, 16)]

/-- `drop_glue::<[QuaternaryLayerState]>` (RDI, RSI): `values`, `groups`, `spare`, `ones`. -/
def layersHdrs (m : MachineData) : List (BitVec 64 × Nat) :=
  recordHdrs (reg m .rdi) (reg m .rsi).toNat 104 [(0, 24), (24, 1536), (48, 1536), (72, 16)]

/-- `drop_glue::<SplitEq>` (RDI): `lo`, `hi`, `lo8`. -/
def splitEqHdrs (m : MachineData) : List (BitVec 64 × Nat) := recordHdrs (reg m .rdi) 1 80 [(0, 24), (24, 24), (48, 192)]

/-- `drop_glue::<[Vec<Vec<F192>>; 3]>` (RDI). -/
def layerVecsHdrs (m : MachineData) : List (BitVec 64 × Nat) :=
  (List.range 3).flatMap fun k ↦ vecVecHdrs m.dmem (off (reg m .rdi) (24 * k)) 24

/-- `drop_glue::<array::Guard<Vec<Range<usize>>>>` (RDI, RSI): a slice of `Vec<Range<usize>>`s. -/
def guardHdrs (m : MachineData) : List (BitVec 64 × Nat) := recordHdrs (reg m .rdi) (reg m .rsi).toNat 24 [(0, 16)]

/-- `drop_glue::<Vec<Vec<_>>>` (RDI), inner elements of `size` bytes. -/
def vecVecHdrsAt (size : Nat) (m : MachineData) : List (BitVec 64 × Nat) := vecVecHdrs m.dmem (reg m .rdi) size

/-! ## The callees' contracts together -/

/-- The stack each callee uses. -/
structure Frames where
  task : Nat
  job : Nat
  flush : Nat
  leaveGroups : Nat
  eqTable : Nat
  coarsen : Nat
  productsInto : Nat
  growOne : Nat
  reserve : Nat
  drop : Nat

/-- **The contracts of `prove_products_with`'s callees** that are code of the pinned tier, with the
lanes' meaning `R` and the groups' bytes `enc`, on the runtime `rt`, the dispatch's shared memory
`X` for `eq_table`, `WORKER_ID` at `cell`, `SCRATCH` at `@DTPOFF` `dtp`. -/
structure Callees [Host] (R : LaneReps) (enc : GroupEnc R) (rt : Runtime) (F : Frames) (X : Disp)
    (cell : BitVec 64) (dtp : Nat) : Prop where
  rms : RmsSpec F.task
  fams : FamsSpec F.task
  vMessage : VMessageSpec R F.task
  vFold : VFoldSpec R enc F.task
  foldWindow : FoldWindowSpec F.task
  flush : FlushSpec R F.flush
  leaveGroups : LeaveGroupsSpec R rt F.leaveGroups
  eqTable : EqTableSpec rt F.eqTable X
  coarsen : CoarsenSpec rt F.coarsen
  productsInto : ProductsIntoSpec F.productsInto
  rmsJob : RmsJobSpec rt F.job dtp cell
  famsJob : FamsJobSpec rt F.job dtp cell
  vMessageJob : VMessageJobSpec R rt F.job dtp cell
  vFoldJob : VFoldJobSpec R enc rt F.job dtp cell
  foldScalarJob : FoldScalarJobSpec rt F.job dtp cell
  nextLevelJob : NextLevelJobSpec rt F.job dtp cell
  growOne : RawVec.GrowOneSpecFor growOneLabel 24 8 rt F.growOne
  reserveCore : RawVec.ReserveSpecFor RawVec.coreReserveSym 24 8 true rt F.reserve
  reserveFs : TranscriptTier.ReserveSpec rt F.reserve
  dropLeaves : DropVecsSpec dropLeavesLabel leavesHdrs rt F.drop
  dropLayers : DropVecsSpec dropLayersLabel layersHdrs rt F.drop
  dropSplitEq : DropVecsSpec dropSplitEqLabel splitEqHdrs rt F.drop
  dropLayerVecs : DropVecsSpec dropLayerVecsLabel layerVecsHdrs rt F.drop
  dropGuard : DropVecsSpec dropGuardLabel guardHdrs rt F.drop
  dropVecVec : DropVecsSpec dropVecVecLabel (vecVecHdrsAt 24) rt F.drop

end

end ProverAsm.Bus.X64.Products
