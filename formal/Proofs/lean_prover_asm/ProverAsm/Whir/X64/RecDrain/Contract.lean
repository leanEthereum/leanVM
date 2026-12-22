module

public import Bridge.ProverAsm.Statement.Runtime.Pool
public import Bridge.ProverAsm.Statement.Whir.Layout
public import ProverAsm.Whir.X64.FoldRows.Contract
public import Bridge.Elf.X64.Spec.Got

/-!
# `recursive_prover_with_prepared_basis`'s pool job, a local contract

The level loop of `whir::recursive_prover_with_prepared_basis` draws the OOD value
`y = Σ_t Σ_{i ∈ chunk t} p[i]·eq[i]` by `parallel::map_reduce` over the chunks of `ROUND_CHUNK = 2048`
rows. Its dispatch publishes the `drain_into_slots` closure; the closure's `call` (the trampoline,
`recDrainLabel`) runs a claim `[start, stop)` on its worker's slot: it reads the running thread's
`WORKER_ID` (`__tls_get_addr`), takes the worker's `Option<F192>` and folds the claim's chunk sums
into it (`slotSum`).

This file states the trampoline's contract in the shape of `prover-fv/a`'s `JobSpec`
(`Bridge/ProverAsm/Statement/Runtime/Pool.lean` there: `ClaimPre` with RSP's alignment, `ClaimPost`
and `RtStep` over `RtFrame`), which this branch's runtime statement predates. The copies below
(`ClaimPreA`, `RtMemA`, `NewLiveA`, `RtFrameA`, `ClaimPostA`, `InScratchA`, `ScratchAtA`, `TlsScratchA`, `OffRtA`,
`RtStepA`, `JobSpecA`, `TlsGetAddrSpecA`) are that branch's text over this branch's `RtAt`
(`rt.Inv`, `LiveApart`) and without the GOT clauses (the trampoline calls no GOT slot);
`TlsScratchA` is `prover-fv/a`'s `TlsScratch`, whose last clause (no byte of a `SCRATCH` cell is the
runtime's) this branch's lacks; `ScratchAtA` is `b-int`'s `ScratchAt` (46d500c929: the whole cell
mapped); `PltJmpA` is `b-pltstub`'s `PltJmp` (9fc18c8faf); `TlsGotA` is the part of
`prover-fv/a`'s precondition (`GotSlots` in `RtAt`, `GotApart` in `OffRt`) that the call to
`__tls_get_addr@PLT` needs: its GOT slot holds it, off the runtime's memory and the stack; `TlsGetAddrSpecA` is `b-int`'s (`σ'.live = σ.live`). On the merge
with `prover-fv/a` they go and the proof states `JobSpec`. The job's own definitions
(`RecDrainInv`, `recDrainEff`, …) stay.
-/

namespace ProverAsm.Whir.X64.RecDrain

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Whir

@[expose] public section

/-! ## `prover-fv/a`'s trampoline contract, copied -/

/-- `prover-fv/a`'s `ClaimPre`: as this branch's, with RSP `8` modulo `16`. -/
def ClaimPreA (S : Nat) (job : Job) (cell : BitVec 64) (Inv : DataMem → Prop)
    (J : BitVec 64 → Prop) (Ready : Claim → DataMem → Prop) (c : Claim) (m : MachineData) : Prop :=
  reg m .rdi = job.data ∧ (reg m .rsi).toNat = c.start ∧ (reg m .rdx).toNat = c.stop ∧
    StackOk m S ∧ (rspOf m).toNat % 16 = 8 ∧ (∀ p, scratchRet m S p → ¬ J p) ∧
    WordAt m.dmem cell 8 c.worker ∧ Inv m.dmem ∧ Ready c m.dmem ∧ m.df = false

/-- The runtime's state in memory: its invariant, its live blocks apart (`prover-fv/a`'s `RtAt`
without `GotSlots`). -/
def RtAtA (rt : Runtime) (σ : RtState) (d : DataMem) : Prop := rt.Inv σ d ∧ LiveApart σ

/-- `prover-fv/a`'s `RtMem`. -/
def RtMemA (σ : RtState) (T : Nat) (lines : Nat → BitVec 64 × Nat) (d : DataMem) (p : BitVec 64) :
    Prop :=
  σ.own p ∨ (d.get? p).isNone ∨ ∃ i < T, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 p

/-- `prover-fv/a`'s `NewLive`. -/
def NewLiveA (σ σ' : RtState) (T : Nat) (lines lines' : Nat → BitVec 64 × Nat) (p : BitVec 64) :
    Prop :=
  ∃ b ∈ σ'.live, (b ∉ σ.live ∨ ∃ i < T, b = lineBlock (lines i)) ∧
    (∀ i < T, b ≠ lineBlock (lines' i)) ∧ InRange b.1 b.2 p

/-- `prover-fv/a`'s `RtFrame`. -/
def RtFrameA (S : Nat) (σ σ' : RtState) (T : Nat) (lines lines' : Nat → BitVec 64 × Nat)
    (m : MachineData) (p : BitVec 64) : Prop :=
  scratch m S p ∨ (RtMemA σ T lines m.dmem p ∧ ¬ NewLiveA σ σ' T lines lines' p)

/-- `prover-fv/a`'s `ClaimPost`. -/
def ClaimPostA (S : Nat) (eff : Claim → DataMem → DataMem) (Same : DataMem → DataMem → Prop)
    (σ σ' : RtState) (T : Nat) (lines lines' : Nat → BitVec 64 × Nat) (c : Claim)
    (m m' : MachineData) : Prop :=
  (∃ d, Same d (eff c m.dmem) ∧ SameOutside d m'.dmem (RtFrameA S σ σ' T lines lines' m)) ∧
    Saved m m' ∧ m'.df = false

/-- `prover-fv/a`'s `InScratch`: `p` is in the scratch at `cell` with the lines `line`. -/
def InScratchA (cell : BitVec 64) (line : BitVec 64 × Nat) (p : BitVec 64) : Prop :=
  InRange cell scratchCellBytes p ∨ InRange (lineBlock line).1 (lineBlock line).2 p

/-- `b-int`'s `ScratchAt`: as this branch's, and the cell's `scratchCellBytes` bytes data memory. -/
def ScratchAtA (d : DataMem) (cell : BitVec 64) (line : BitVec 64 × Nat) : Prop :=
  ScratchAt d cell line ∧ Mapped d cell scratchCellBytes

/-- `prover-fv/a`'s `TlsScratch` over `ScratchAtA`: as this branch's, and no byte of a `SCRATCH`
cell is the runtime's. -/
def TlsScratchA (σ : RtState) (T : Nat) (tbs : Nat → BitVec 64) (off : Nat)
    (lines : Nat → BitVec 64 × Nat) (d : DataMem) : Prop :=
  ∀ i < T, ScratchAtA d (scratchCell (tbs i) off) (lines i) ∧
    (0 < (lines i).2 → lineBlock (lines i) ∈ σ.live) ∧
    (∀ j < T, i ≠ j → ∀ p, InScratchA (scratchCell (tbs i) off) (lines i) p →
      ¬ InScratchA (scratchCell (tbs j) off) (lines j) p) ∧
    ∀ p, InRange (scratchCell (tbs i) off) scratchCellBytes p → ¬ σ.own p

/-- `prover-fv/a`'s `OffRt` without `GotApart`. -/
def OffRtA (σ : RtState) (T : Nat) (tbs : Nat → BitVec 64) (off : Nat)
    (lines : Nat → BitVec 64 × Nat) (p : BitVec 64) : Prop :=
  ¬ σ.own p ∧ ∀ i < T, ¬ InScratchA (scratchCell (tbs i) off) (lines i) p

/-- `prover-fv/a`'s `RtStep` over `RtAtA`. -/
def RtStepA (rt : Runtime) (T : Nat) (tbs : Nat → BitVec 64) (off : Nat)
    (σ : RtState) (lines : Nat → BitVec 64 × Nat) (σ' : RtState) (lines' : Nat → BitVec 64 × Nat)
    (m m' : MachineData) : Prop :=
  RtAtA rt σ' m'.dmem ∧ TlsScratchA σ' T tbs off lines' m'.dmem ∧
    (∀ i < T, ∀ p, InRange (lineBlock (lines' i)).1 (lineBlock (lines' i)).2 p →
      RtMemA σ T lines m.dmem p) ∧
    (∀ b ∈ σ.live, (∀ i < T, b ≠ lineBlock (lines i)) → b ∈ σ'.live) ∧
    ∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone ∨
      ∃ i < T, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 p

/-- `__tls_get_addr`'s GOT slot holds its address and is neither the runtime's nor on the stack
(`prover-fv/a`'s `GotSlots` and `GotApart`, for this slot). -/
def TlsGotA [Kraken.Labels] (σ : RtState) (S : Nat) (m : MachineData) : Prop :=
  WordAt m.dmem (gotAddr "__tls_get_addr") 8 (Kraken.label! "__tls_get_addr").toBitVec.toNat ∧
    ∀ i < 8, ¬ σ.own (gotAddr "__tls_get_addr" + BitVec.ofNat 64 i) ∧
      ¬ scratchRet m S (gotAddr "__tls_get_addr" + BitVec.ofNat 64 i)

/-- `b-pltstub`'s `PltJmp`: `l@PLT` jumps through `l`'s GOT slot, from a state whose slot holds
`l`'s address, to `l` in the same state. -/
def PltJmpA [Host] (l : Label) : Prop :=
  ∀ m : MachineData, WordAt m.dmem (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat →
    Eventually (step1 Host.exe) (fun st ↦ st = ⟨m, Kraken.label! l⟩)
      ⟨m, Kraken.label! (l ++ "@PLT")⟩

/-- **`prover-fv/a`'s `JobSpec`**, over the copies above. -/
def JobSpecA [Host] (rt : Runtime) (S T : Nat) (tbs : Nat → BitVec 64) (off : Nat) (job : Job)
    (cell : BitVec 64) (Inv : DataMem → Prop) (J : BitVec 64 → Prop)
    (Ready : Claim → DataMem → Prop) (eff : Claim → DataMem → DataMem)
    (Same : DataMem → DataMem → Prop) : Prop :=
  ∀ c, ClaimOf T job.tasks c → ∀ σ lines, SpecOrStop job.entry
    (fun m ↦ ClaimPreA S job cell Inv J Ready c m ∧ RtAtA rt σ m.dmem ∧
      TlsScratchA σ T tbs off lines m.dmem ∧
      (∀ p, J p ∨ scratchRet m S p → OffRtA σ T tbs off lines p) ∧ TlsGotA σ S m)
    (fun m m' ↦ ∃ σ' lines', ClaimPostA S eff Same σ σ' T lines lines' c m m' ∧
      RtStepA rt T tbs off σ lines σ' lines' m m')

/-- `b-int`'s `TlsGetAddrSpec` (`Runtime/Libc.lean` there, 93fba5fda6: the live blocks kept as they
were), over this branch's `RtPre`/`RtPost`. -/
def TlsGetAddrSpecA [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) : Prop :=
  ∀ σ, Spec (Kraken.label! "__tls_get_addr")
    (fun m ↦ RtPre rt S σ m ∧ Mapped m.dmem (reg m .rdi) 16 ∧ NoWrap (reg m .rdi) 16 ∧ m.df = false)
    (fun m m' ↦ (∃ σ', RtPost rt S σ σ' (fun _ ↦ False) m m' ∧ σ'.live = σ.live ∧
      reg m' .rax = tb + BitVec.ofNat 64 (wordOf m.dmem (reg m .rdi + 8#64) 8)) ∧ m'.df = false)

/-! ## The job -/

/-- The trampoline: `drain_into_slots`'s closure for `map_reduce` at the OOD value. -/
def recDrainLabel : Label :=
  "_RNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x34F192NCINvB4_10map_reduceBJ_NCNvNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul4whir36recursive_prover_with_prepared_basiss0_0NCB29_s1_0NCB29_s2_0E0Es_0B2d_"

/-- `WORKER_ID`'s thread-local. -/
def workerIdLabel : Label :=
  "_RNvNCNKNvCsbEINLP2WzYj_8parallel9WORKER_ID0s_023___RUST_STD_INTERNAL_VAL"

/-- The `tls_index` the access names (`@TLSLD`: the module, offset `0`). -/
def tlsIdxLabel : Label := workerIdLabel ++ "@TLSLD"

/-- `WORKER_ID`'s offset in the thread's block (`@DTPOFF`). -/
def dtpoffLabel : Label := workerIdLabel ++ "@DTPOFF"

/-- The byte shuffle `.LCPI677_0` (`.rodata.cst16`, `.p2align 4`), `fold_rows`' table. -/
def tabLabel : Label := ".LCPI677_0"

/-- `ROUND_CHUNK`. -/
def roundChunk : Nat := 2048

/-- A slot's stride (`#[repr(align(128))]`). -/
def slotBytes : Nat := 128

/-- The rows of chunk `t`: `[2048 t, min n (2048 (t + 1)))`. -/
def chunkLo (t : Nat) : Nat := roundChunk * t
def chunkHi (n t : Nat) : Nat := min n (roundChunk * (t + 1))

/-- **Chunk `t`'s sum** `Σ p[i]·eq[i]`, left to right from `0` (`.sum()`). -/
def dotChunk (p eq : List E) (t : Nat) : E :=
  (List.range' (chunkLo t) (chunkHi p.length t - chunkLo t)).foldl
    (fun a i => a + p.getD i 0 * eq.getD i 0) 0

/-- **A claim on a slot**, as `map_reduce`'s closure folds it:
`(start..end).fold(slot.take(), |acc, i| Some(acc.map_or_else(|| map(i), |s| s + map(i))))`. -/
def slotSum (p eq : List E) (old : Option E) (s e : Nat) : Option E :=
  (List.range' s (e - s)).foldl (fun acc t => some (match acc with
    | none => dotChunk p eq t
    | some a => a + dotChunk p eq t)) old

/-- An `Option<F192>` at `a`: its tag word (`0` or `1`), the value's 24 bytes at `a + 8`. -/
def OptEAt (d : DataMem) (a : BitVec 64) : Option E → Prop
  | none => WordAt d a 8 0
  | some x => WordAt d a 8 1 ∧ BytesAt d (a + 8#64) x.toBytes

/-- The `Option<F192>` memory holds at `a`: the tag word's low bit, the value's limbs. -/
def optOf (d : DataMem) (a : BitVec 64) : Option E :=
  if wordOf d a 8 % 2 = 0 then none
  else some (E.ofLimbs (K.ofLane (wordOf d (a + 8#64) 8).toUInt64)
    (K.ofLane (wordOf d (a + 16#64) 8).toUInt64) (K.ofLane (wordOf d (a + 24#64) 8).toUInt64))

/-- The bytes of an `Option<F192>` holding `o` (32 bytes: the tag word, the value or zeros). -/
def optBytes : Option E → List UInt8
  | none => LeanVM.Protocol.KeccakHash.wordBytes (0 : UInt64) ++ List.replicate 24 0
  | some x => LeanVM.Protocol.KeccakHash.wordBytes (1 : UInt64) ++ x.toBytes

/-- Memory with the bytes `bs` from `a`. -/
def putBytes (d : DataMem) (a : BitVec 64) (bs : List UInt8) : DataMem :=
  bs.zipIdx.foldl (fun d q => d.insert (a + BitVec.ofNat 64 q.2) q.1) d

/-- Worker `i`'s slot. -/
def slotAddr (base : BitVec 64) (i : Nat) : BitVec 64 := base + BitVec.ofNat 64 (slotBytes * i)

/-- **The claim's effect**: its worker's slot folds the claim's chunk sums; an empty claim keeps
it. -/
def recDrainEff (base : BitVec 64) (p eq : List E) (c : Claim) (d : DataMem) : DataMem :=
  if c.start < c.stop then
    putBytes d (slotAddr base c.worker)
      (optBytes (slotSum p eq (optOf d (slotAddr base c.worker)) c.start c.stop))
  else d

/-- The ranges of words the trampoline reads: the environment's two at `data` (the slots' view `v`,
the run closure `rc`), the view's three, the run closure's map closure `mc`, the map closure's two
(the vectors `pv`, `ev`), each vector's pointer and length; `WORKER_ID` at `cell`. -/
def envRegions (data v rc mc pv ev cell : BitVec 64) : List (BitVec 64 × Nat) :=
  [(data, 16), (v, 24), (rc, 8), (mc, 16), (pv + 8#64, 16), (ev + 8#64, 16), (cell, 8)]

/-- **The job's invariant**: the environment's chain (`data → v, rc`; `rc → mc`; `mc → pv, ev`),
the view of `T` slots at `base`, one per chunk (`1`); the vectors `p` at `pp`, `eq` at `ep`, `eq` at
least as long; each slot an `Option<F192>` of 32 bytes of data memory; the `tls_index` of
`WORKER_ID`'s module (`tlsIdxLabel`, offset `0`); the table `.LCPI677_0`, `16`-aligned; the words,
the table, the slots and the rows not wrapping and apart. -/
def RecDrainInv [Kraken.Labels] (T : Nat) (data v rc mc pv ev cell base pp ep : BitVec 64) (p eq : List E)
    (d : DataMem) : Prop :=
  WordAt d data 8 v.toNat ∧ WordAt d (data + 8#64) 8 rc.toNat ∧ WordAt d v 8 base.toNat ∧
    WordAt d (v + 8#64) 8 1 ∧ WordAt d (v + 16#64) 8 T ∧ WordAt d rc 8 mc.toNat ∧
    WordAt d mc 8 pv.toNat ∧ WordAt d (mc + 8#64) 8 ev.toNat ∧
    WordAt d (pv + 8#64) 8 pp.toNat ∧ WordAt d (pv + 16#64) 8 p.length ∧
    WordAt d (ev + 8#64) 8 ep.toNat ∧ WordAt d (ev + 16#64) 8 eq.length ∧
    p.length ≤ eq.length ∧ EsAt d pp p ∧ EsAt d ep eq ∧
    NoWrap base (slotBytes * T) ∧ base.toNat % slotBytes = 0 ∧
    (∀ i < T, (∃ o, OptEAt d (slotAddr base i) o) ∧ Mapped d (slotAddr base i) 32) ∧
    Mapped d (Kraken.label! tlsIdxLabel).toBitVec 16 ∧ NoWrap (Kraken.label! tlsIdxLabel).toBitVec 16 ∧
    WordAt d ((Kraken.label! tlsIdxLabel).toBitVec + 8#64) 8 0 ∧
    BytesAt d (Kraken.label! tabLabel).toBitVec ProverAsm.Whir.X64.FoldRows.shuffleA ∧
    (Kraken.label! tabLabel).toBitVec.toNat % 16 = 0 ∧ NoWrap (Kraken.label! tabLabel).toBitVec 16 ∧
    Apart (Kraken.label! tabLabel).toBitVec 16 base (slotBytes * T) ∧
    (∀ r ∈ envRegions data v rc mc pv ev cell, NoWrap r.1 r.2 ∧ Apart r.1 r.2 base (slotBytes * T)) ∧
    Apart pp (24 * p.length) base (slotBytes * T) ∧ Apart ep (24 * eq.length) base (slotBytes * T)

/-- The job's bytes: the words, `WORKER_ID`, the `tls_index`, the table, the slots, the rows. -/
def RecDrainJ [Kraken.Labels] (T : Nat) (data v rc mc pv ev cell base pp ep : BitVec 64) (p eq : List E)
    (a : BitVec 64) : Prop :=
  (∃ r ∈ envRegions data v rc mc pv ev cell, InRange r.1 r.2 a) ∨
    InRange (Kraken.label! tlsIdxLabel).toBitVec 16 a ∨ InRange (Kraken.label! tabLabel).toBitVec 16 a ∨
    InRange base (slotBytes * T) a ∨
    InRange pp (24 * p.length) a ∨ InRange ep (24 * eq.length) a

/-- The job the dispatch publishes: `⌈n / 2048⌉` tasks. -/
def recDrainJob [Kraken.Labels] (data vt : BitVec 64) (n : Nat) : Job :=
  ⟨data, vt, (n + roundChunk - 1) / roundChunk, Kraken.label! recDrainLabel⟩

/-- **The trampoline's contract**, on a pool of `T` threads, `WORKER_ID` at `cell` (the dispatcher's
block of thread-local storage `tb` plus `WORKER_ID`'s `@DTPOFF`), claims not allocating
(`Same` is equality). -/
def RecDrainSpec [Host] (rt : Runtime) (S T : Nat) (tbs : Nat → BitVec 64) (off : Nat)
    (cell data vt v rc mc pv ev base pp ep : BitVec 64) (p eq : List E) : Prop :=
  JobSpecA rt S T tbs off (recDrainJob data vt p.length) cell
    (RecDrainInv T data v rc mc pv ev cell base pp ep p eq)
    (RecDrainJ T data v rc mc pv ev cell base pp ep p eq) (fun _ _ ↦ True) (recDrainEff base p eq) Eq

end

end ProverAsm.Whir.X64.RecDrain
