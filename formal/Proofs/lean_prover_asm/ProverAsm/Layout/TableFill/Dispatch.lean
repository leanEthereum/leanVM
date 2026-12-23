module

public import ProverAsm.Contract.Layout.BuildCallees

/-!
# `Table::fill`'s dispatch: its interface

Each fill dispatches its job (`fillJob`) inline: `FillCtx::runs` calls `parallel::for_each_chunk`, which the
compiler inlines into the fill. From `__tls_get_addr`'s return (`Site.head`, RAX the thread's block of thread-local
storage, R15 the tasks' count) the code checks `IN_TASK` clear and sets it, reads `TOPOLOGY`, and with fewer than two
tasks or threads calls the trampoline on all the tasks; otherwise it checks `POOL`, takes the dispatch lock,
publishes the job, wakes the parked workers, calls `drain`, joins the workers and releases the locks. Both paths end
at the block that clears `IN_TASK` (`Site.back`, RBP holding `IN_TASK`'s address). The sequence is the pool's
(`ProverX64V3Clmul.Runtime.{Publish,WakeLoop,Join}`), the same in each fill but for its registers and frame slots.

`FillDispatchSpec` states it from `Site.head` to `Site.back`, for a fill entered with `TableFillPre`. A fill's proof
takes it as a hypothesis; a separate machine proof discharges it from `drain`'s contract, the futex wake's and the
fill's job's (`FillJobSpec`), with lane B's dispatch kit (`ProverX64V3Clmul.KeccakGkr.Prove.DispKit*`) once that is
on the branch.

The frame, at RSP `F` at the head (`F` is `fsz - 8` below the entry's RSP, and the frame's `fsz` bytes from `F` end
with the entry's return address): the job's environment (`FillEnvAt`, its addresses in the frame: `Site.env`); the
dispatch writes the frame's `lowW` lowest bytes (the lock's guard, the payload's words) and none of the frame's
others.
-/

namespace ProverAsm.Layout.TableFill

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Statement.Commit ProverAsm.Contract.Layout
open ProverAsm.Model.Witness.Tables (TableKind)

@[expose] public section

/-- **A fill's dispatch site**: the head and the end (directives), the frame's size from its bottom (8 bytes below the
head's RSP) to the entry's return address (`fsz`, `Offs.fsz`), the bytes of the frame the dispatch writes (`lowW`), and the job's environment the fill
built in the frame at `F` (`env F`, with the context `ctx` and the trace `ta`). -/
structure Site where
  head : Nat
  back : Nat
  fsz : Nat
  lowW : Nat
  env : (F ctx ta : BitVec 64) → FillEnv

/-- The frame's base at the head, from the entry's data `m0`. -/
def Site.F (s : Site) (m0 : MachineData) : BitVec 64 := rspOf m0 - BitVec.ofNat 64 (s.fsz - 8)

/-- The bytes the fill writes besides its frame and `filled` (which it writes before the dispatch): the windows and,
when `TABLES` was not built at `m0`, its 56 bytes and its buffers after the call (`TableFillPost`'s). -/
def FillW [Kraken.Labels] (a : FillArgs) (m0 : DataMem) (d' : DataMem) (p : BitVec 64) : Prop :=
  InRegions a.regions p ∨
    (¬ TablesBuilt m0 ∧ (InRange (addrOf gPowTablesLabel) 56 p ∨ InRegions (gPowBlocks d') p))

/-- **At the dispatch's head** (`Site.head` of the fill placed at `k`), the fill entered at `m0` with `S` bytes of stack:
RSP the frame's base, RAX the thread's block `tb`, R15 the tasks' count `⌈height / 32⌉`, the direction flag clear;
the mapped memory kept; the runtime and the pool after a call that only read the pool (`__tls_get_addr`'s,
`DispatchRt` with no new lines); memory as at the entry but where code that dispatches may write (`DispatchMem`: the
frame is on the stack) and `filled`, which holds the column count; the job's environment in the frame
(`FillEnvAt`), its trace the context's (`ta`, at `24`). -/
structure AtHead [Host] (s : Site) (k : Nat) (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat)
    (pool wp cell tb : BitVec 64) (sc : Scratches) (kind : TableKind) (a : FillArgs) (m0 : MachineData)
    (ta : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + s.head)
  rsp : rspOf st.data = s.F m0
  rax : reg st.data .rax = tb
  r15 : (reg st.data .r15).toNat = (a.height + ProverAsm.Model.Witness.Tables.runRows - 1) /
    ProverAsm.Model.Witness.Tables.runRows
  df : st.data.df = false
  kept : Kept m0.dmem st.data.dmem
  rt : ∃ σ1, DispatchRt rt σ σ1 pool wp cell T sc [] sc.lines m0 st.data
  same : SameOutside m0.dmem st.data.dmem
    (fun p ↦ DispatchMem S σ pool wp T sc m0 p ∨ InRange (off (reg m0 .rsi) 96) 8 p)
  filled : UsizeAt st.data.dmem (off (reg m0 .rsi) 96) kind.nCommittedColumns
  env : FillEnvAt st.data.dmem kind (s.env (s.F m0) (reg m0 .rsi) ta) a
  ta : UsizeAt m0.dmem (off (reg m0 .rsi) 24) ta.toNat

/-- **At the dispatch's end** (`Site.back`), from the head `st`, the fill entered at `m0` with `S` bytes of stack:
RSP as at the head, RBP `IN_TASK`'s address, `IN_TASK` set, the direction flag clear; the mapped memory kept, and the
frame's bytes above the `lowW` lowest (to the return address) as at the head; the runtime and the pool after a call
that dispatches, from `m0` (`DispatchRt`, nothing freed); memory changed from `m0` only where code that dispatches may
write (`DispatchMem`, the heap blocks it hands out and keeps holding `m0`'s bytes, `NewLive`), in `IN_TASK`, in
`filled` and where the fill writes (`FillW`); `TABLES` built or not, its buffers new if built (`GPowBuiltFresh`);
each window of the height holding its column of the model's `TableKind.fill`. -/
def AtBack [Host] (s : Site) (k : Nat) (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat)
    (pool wp cell tb : BitVec 64) (sc : Scratches) (kind : TableKind) (a : FillArgs) (m0 : MachineData)
    (st st' : MachineState) : Prop :=
  let it := tb + addrOf inTaskDtpoffLabel
  st'.pc = Host.addrOf (k + s.back) ∧ rspOf st'.data = s.F m0 ∧ reg st'.data .rbp = it ∧ st'.data.df = false ∧
    ProverAsm.Runtime.WordAt st'.data.dmem it 1 1 ∧ Kept st.data.dmem st'.data.dmem ∧
    (∀ p, InRange (s.F m0) s.fsz p → ¬ InRange (s.F m0) s.lowW p → st'.data.dmem.get? p = st.data.dmem.get? p) ∧
    ∃ σ' lines', DispatchRt rt σ σ' pool wp cell T sc [] lines' m0 st'.data ∧
      SameOutside m0.dmem st'.data.dmem (fun p ↦
        (DispatchMem S σ pool wp T sc m0 p ∧ ¬ NewLive σ σ' T sc.lines lines' p) ∨ p = it ∨
          InRange (off (reg m0 .rsi) 96) 8 p ∨ FillW a m0.dmem st'.data.dmem p) ∧
      GPowTablesAt σ' st'.data.dmem ∧ GPowBuiltFresh σ m0.dmem st'.data.dmem ∧
      ∀ i (h : i < a.windows.length), a.windows[i].2 = a.height →
        KsAt st'.data.dmem a.windows[i].1 ((kind.fill (a.ctx kind) a.out).getD i #[]).toList

/-- **A fill's dispatch meets its interface**: for the fill placed at `k` and entered at `m0` with `TableFillPre`
(`S` bytes of stack), from the head the machine reaches the end (`AtBack`) or a stop entry. -/
def FillDispatchSpec [Host] (s : Site) (k : Nat) (rt : Runtime) (S : Nat) (cell tb : BitVec 64) (kind : TableKind) :
    Prop :=
  ∀ σ T pool wp (sc : Scratches) a m0 ta st, sc.tbs 0 = tb →
    TableFillPre rt S σ T pool wp cell tb sc kind a m0 → TableFill.AtHead s k rt S σ T pool wp cell tb sc kind a m0 ta st →
    Eventually (step1 Host.exe) (fun st' ↦ AtBack s k rt S σ T pool wp cell tb sc kind a m0 st st' ∨ AtStop st') st

end

end ProverAsm.Layout.TableFill
