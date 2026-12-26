module

public import ProverX64V3Clmul.Mle.FillTab.Contract
public import ProverAsm.Contract.Commit.MleEvalPar
public import ProverAsm.Runtime.DispatchRt
public import ProverAsm.Runtime.ThereOf
public import ProverX64V3Clmul.Mle.FillTab.Disp
public import ProverAsm.Runtime.Bytes
public import ProverAsm.Heavy

/-!
# From `mle_eval`'s and `mle_eval_par`'s contracts to `fill_eq_table`'s dispatch

`mle_eval` and `mle_eval_par` reach `fill_eq_table`'s dispatch (through `packed_eq` and `eq_table`), whose
contract states the shared memory it reads as `DispAt X σ lines d` (`FillTab/Contract`). Their preconditions
state the same memory as the statement's pieces: `PoolReady`, `SharedApart`, `Regions`, `ScratchPre`,
`RodataSafe`, the `tls_index`, `IN_TASK` and the vtables. This module turns one into the other, and the
dispatch's effect back into the statement's return (`DispatchPost`).

- `mleDisp`: the dispatch's parameters, `tb := sc.tbs 0`, the `tls_index`'s offset word `dtp := 0`, the
  workers' blocks and `SCRATCH`'s `@DTPOFF` the scratches'. `mleDisp_it`: `IN_TASK` at `sc.tbs 0 + @DTPOFF`.
- `DispParts`: the pieces of a precondition the bridge reads, generic over the writable regions `rs`, the
  read-only ones `ts` (`RegionsRo`: two of them may share bytes; `ScratchPre`, `SharedApart` of both) and `ro`
  (`RodataSafe`) with the shared regions among them;
  `MleEvalPre.parts` and `MleEvalParPre.parts` give them, `IN_TASK`'s `tls_index` and `@DTPOFF` at their labels
  (`inTaskTlsIndexLabel`, `inTaskDtpoffLabel`).
- `DispParts.dispAt`: `DispAt` at the entry, the pool's `PoolPre` from `PoolReady` (`DispParts.poolPre`, with two
  threads or more).
- `DispParts.stack`, `DispParts.area`: the stack and a region of `rs` hold none of the dispatch's shared
  bytes (`FillTabPre.stack`, `Area`); `DispParts.areaRo`: a read-only region holds none of the bytes the dispatch
  writes (`AreaRo`).
- `DispParts.dispatchPost`, `DispParts.post`: from the composed `Frame`, the final `DispAt` and `LinesKept`
  (every block live after the call that was not, or was an old scratch line, is a new scratch line),
  `DispatchPost` and `MleEvalParPost`'s memory clause.
-/

namespace ProverX64V3Clmul.Mle.FillTab

open NativeRustcX64 LeanVM.Parameters LeanVM.Prover ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.MleEvalPar (MleEvalPre MleEvalParPre MleEvalParPost mleRegions mleValue)
open ProverX64V3Clmul.KeccakGkr (Frame not_isNone_of_isSome toNat_add_of_lt)
open ProverX64V3Clmul.Runtime (inRange_iff poolMem_congr_of)

@[expose] public section

/-- **The dispatch's parameters** under `mle_eval` and `mle_eval_par`: `T` threads, the pool at `pool` with its
workers at `wp`, the dispatcher's block of thread-local storage `sc.tbs 0` with the `tls_index`'s offset word
`0` (the loader's for the executable's module), `WORKER_ID` at `cell` holding `0`, the scratches' blocks and
`SCRATCH`'s `@DTPOFF`. -/
def mleDisp (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (thr : Nat → BitVec 64) : Disp :=
  { T, p := pool, wp, tb := sc.tbs 0, dtp := 0, cell, w0 := 0, tbs := sc.tbs, off := sc.off, thr }

section
variable [Kraken.Labels]

/-- `IN_TASK` is at the dispatcher's block plus its `@DTPOFF`. -/
theorem mleDisp_it (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (thr : Nat → BitVec 64) :
    (mleDisp T pool wp cell sc thr).it = sc.tbs 0 + addrOf inTaskDtpoffLabel := by
  show sc.tbs 0 + BitVec.ofNat 64 0 + addrOf inTaskDtpoffLabel = _
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]

end

/-! ## Bytes of ranges -/

theorem eq_of_inRange_one {x q : BitVec 64} (h : InRange x 1 q) : q = x := by
  have h0 : q - x = 0#64 := BitVec.eq_of_toNat_eq (by unfold InRange at h; show (q - x).toNat = 0; omega)
  rw [← BitVec.sub_add_cancel q x, h0, BitVec.zero_add]

theorem inRange_add_of_lt {a : BitVec 64} {n i : Nat} (hi : i < n) : InRange a n (a + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi

theorem inRange_one_self (x : BitVec 64) : InRange x 1 x := by
  have := inRange_add_of_lt (a := x) (i := 0) Nat.one_pos
  rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this

theorem mapped_at {d : DataMem} {a q : BitVec 64} {n : Nat} (h : Mapped d a n) (hq : InRange a n q) :
    (d.get? q).isSome := by
  have := h _ hq
  rwa [eq_add_off] at this

/-- `n` bytes at offset `o` of `N ≥ o + n` bytes that do not wrap are among them. -/
theorem inRange_of_sub {a q : BitVec 64} {o n N : Nat} (hN : NoWrap a N) (hn : 0 < n) (hle : o + n ≤ N)
    (h : InRange (a + BitVec.ofNat 64 o) n q) : InRange a N q := by
  unfold NoWrap at hN
  have ho : (a + BitVec.ofNat 64 o).toNat = a.toNat + o := toNat_add_of_lt (by omega)
  rw [inRange_iff (by rw [ho]; omega), ho] at h
  rw [inRange_iff hN]
  omega

theorem scratchRet_of_scratch {m : MachineData} {S : Nat} {p : BitVec 64} (h : scratch m S p) :
    scratchRet m S p := by
  unfold scratch InRange at h
  unfold scratchRet InRange
  omega

theorem cell_mem {T i : Nat} (sc : Scratches) (hi : i < T) :
    (scratchCell (sc.tbs i) sc.off, scratchCellBytes) ∈ sc.regions T :=
  List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩

theorem line_mem {T i : Nat} (sc : Scratches) (hi : i < T) : lineBlock (sc.lines i) ∈ sc.regions T :=
  List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_of_mem _ List.mem_cons_self⟩

/-- A byte of a scratch's lines is in a block of at least one line. -/
theorem lines_pos {l : BitVec 64 × Nat} {q : BitVec 64} (h : InRange (lineBlock l).1 (lineBlock l).2 q) :
    0 < l.2 :=
  Nat.pos_of_ne_zero fun h0 ↦ by
    unfold lineBlock InRange at h
    rw [h0, Nat.mul_zero] at h
    exact Nat.not_lt_zero _ h

/-! ## The pieces of the preconditions -/

/-- **No block left live that the dispatch's state does not account for**: each block live after the call that
was not live before it, or was a worker's old scratch line, is a worker's new scratch line. -/
def LinesKept (σ σ' : RtState) (T : Nat) (lines lines' : Nat → BitVec 64 × Nat) : Prop :=
  ∀ b ∈ σ'.live, (b ∉ σ.live ∨ ∃ i < T, b = lineBlock (lines i)) → ∃ i < T, b = lineBlock (lines' i)

/-- `LinesKept` from a live-keeping job's `drain` (`DrainPost`'s `Keep`: the new blocks are new lines) and the
old lines still live being new lines. -/
theorem LinesKept.of_keep {σ σ' : RtState} {T : Nat} {lines lines' : Nat → BitVec 64 × Nat}
    (hk : ∀ b ∈ σ'.live, b ∉ σ.live → ∃ i < T, b = lineBlock (lines' i))
    (hold : ∀ i < T, lineBlock (lines i) ∈ σ'.live → ∃ j < T, lineBlock (lines i) = lineBlock (lines' j)) :
    LinesKept σ σ' T lines lines' := by
  rintro b hb (hn | ⟨i, hi, rfl⟩)
  · exact hk b hb hn
  · exact hold i hi hb

theorem LinesKept.not_newLive {σ σ' : RtState} {T : Nat} {lines lines' : Nat → BitVec 64 × Nat}
    (h : LinesKept σ σ' T lines lines') (p : BitVec 64) : ¬ NewLive σ σ' T lines lines' p := by
  rintro ⟨b, hb, hc, hn, -⟩
  obtain ⟨i, hi, rfl⟩ := h b hb hc
  exact hn i hi rfl

section
variable [Kraken.Labels]

/-- **What the bridge reads of `mle_eval`'s or `mle_eval_par`'s precondition**: the runtime, the pool ready, the
writable regions `rs` apart and the read-only ones `ts` apart from them (`RegionsRo`: two of `ts` may share bytes), both
apart from the scratches (`ScratchPre`) and from what a dispatch reads (`SharedApart`); the regions `ro` none of
the runtime's or the pool's (`RodataSafe`); the scratches off the stack; `IN_TASK` clear; the `tls_index`; and
`fill_eq_table`'s vtable slot and its trampoline's constant. `IN_TASK`'s byte is a region of `rs`, the `tls_index`,
the vtable and the constant regions of `ts`; the last three are also regions of `ro`. The dispatcher's `WORKER_ID`
is `0` (`PoolReady`). -/
structure DispParts (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches) (rs ts ro : List (BitVec 64 × Nat)) (m : MachineData) : Prop where
  rt : RtPre rt S σ m
  ready : PoolReady σ T pool wp cell sc m.dmem
  regions : RegionsRo σ m S rs ts
  scratchPre : ScratchPre T sc (rs ++ ts)
  shared : SharedApart σ S pool wp T cell sc (rs ++ ts) m ts
  rodata : RodataSafe σ pool wp T m.dmem ro
  offStack : ∀ p, InRegions (sc.regions T) p → ¬ scratchRet m S p
  panicNw : NoWrap (addrOf globalPanicCountLabel) 8
  inTask : WordAt m.dmem (sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 0
  itMem : (sc.tbs 0 + addrOf inTaskDtpoffLabel, 1) ∈ rs
  tlsMem : (addrOf inTaskTlsIndexLabel, 16) ∈ ts ∧ (addrOf inTaskTlsIndexLabel, 16) ∈ ro
  tlsWord : WordAt m.dmem (addrOf inTaskTlsIndexLabel + 8#64) 8 0
  tlsMapped : Mapped m.dmem (addrOf inTaskTlsIndexLabel) 16
  vtMem : (addrOf vtLabel, vtableCall + 8) ∈ ts ∧ (addrOf vtLabel, vtableCall + 8) ∈ ro
  vt : VtableSlotAt m.dmem (addrOf vtLabel) vtableCall (Kraken.label! fillTrampoline)
  constMem : (addrOf fillConst, 32) ∈ ts ∧ (addrOf fillConst, 32) ∈ ro
  const : WordAt m.dmem (addrOf fillConst) 32 fillConstWord ∧ (addrOf fillConst).toNat % 32 = 0

namespace DispParts

variable {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {rs ts ro : List (BitVec 64 × Nat)} {m : MachineData}

/-- **The pool at the dispatch** (`PoolPre`, `IN_TASK` at `sc.tbs 0 + @DTPOFF`), from `PoolReady`, with two threads
or more. -/
theorem poolPre (h : DispParts rt S σ T pool wp cell sc rs ts ro m) (hT : 2 ≤ T) :
    PoolPre pool wp T (sc.tbs 0 + addrOf inTaskDtpoffLabel) cell σ m.dmem :=
  h.ready.1.2.1 hT

/-- The pool between two dispatches, with two threads or more. -/
theorem poolAt (h : DispParts rt S σ T pool wp cell sc rs ts ro m) (hT : 2 ≤ T) : PoolAt pool wp T m.dmem :=
  (h.poolPre hT).pool

/-- A byte a dispatch reads is off the stack, none of the runtime's or a GOT slot's, and in no scratch, region
of `rs` or table of `ts`. -/
theorem reads (h : DispParts rt S σ T pool wp cell sc rs ts ro m) {q : BitVec 64}
    (hq : DispatchReads pool wp T cell m.dmem q) :
    ¬ scratchRet m S q ∧ ¬ σ.own q ∧ GotApart q 1 ∧ ¬ InRegions (sc.regions T ++ (rs ++ ts)) q :=
  h.shared.2.2.2.1 q (.inl hq)

/-- The threads' own bytes are data memory, off the stack, none of the runtime's or a GOT slot's, and in no scratch,
region of `rs` or table of `ts`. -/
theorem work (h : DispParts rt S σ T pool wp cell sc rs ts ro m) {q : BitVec 64}
    (hq : WorkerMem σ wp T sc.tbs m.dmem q) :
    (m.dmem.get? q).isSome ∧ ¬ scratchRet m S q ∧ ¬ σ.own q ∧ GotApart q 1 ∧
      ¬ InRegions (sc.regions T ++ (rs ++ ts)) q := by
  refine ⟨?_, h.shared.2.2.2.1 q (.inr hq)⟩
  rcases hq with ⟨i, hi, ⟨hT, -, ho, hin⟩ | hin⟩ | ⟨hT, hq⟩
  · exact mapped_at
      (h.rt.2.2.1.2.2 _ ((h.ready.1.2.2.2.2.2.2.1 hT).2.2.1 i hi ho).1).1 hin
  · exact ((h.ready.1.2.2.2.1 i hi).2.2.2.2.2.1 q (.inl hin)).1
  · exact (h.shared.2.2.2.2.2 hT).1 q (.inl hq)

/-- The threads' own bytes are in no region of `rs`, no table of `ts` and no scratch. -/
theorem work_not (h : DispParts rt S σ T pool wp cell sc rs ts ro m) {q : BitVec 64}
    (hq : WorkerMem σ wp T sc.tbs m.dmem q) {r : BitVec 64 × Nat} (hr : r ∈ sc.regions T ∨ r ∈ rs ∨ r ∈ ts)
    (hin : InRange r.1 r.2 q) : False :=
  (h.work hq).2.2.2.2 ⟨r, List.mem_append.mpr (hr.imp_right List.mem_append.mpr), hin⟩

/-- No worker's `WORKER_ID` is where the pool's threads write: the pool's blocks and the threads' records are live
blocks, which hold no thread-local word, and `StartApart` says it of what a worker's start writes. -/
theorem ids (h : DispParts rt S σ T pool wp cell sc rs ts ro m) {q : BitVec 64}
    (hq : (mleDisp T pool wp cell sc σ.thr).Bar m.dmem q) {i : Nat} (hi : i < T)
    (hid : InRange (sc.tbs i + addrOf workerIdDtpoffLabel) 8 q) : False := by
  have hno := (h.ready.1.2.2.2.1 i hi).2.2.2.2.2.2 q (.inr (.inl hid))
  have hrec : ∀ j < T, 2 ≤ T → WordAt m.dmem (onceAddr wp j) 4 0 → ¬ InRange (threadOf m.dmem wp j) threadBytes q :=
    fun j hj hT ho hin ↦ hno _ ((h.ready.1.2.2.2.2.2.2.1 hT).2.2.1 j hj ho).1 hin
  rcases hq with ⟨hT, hq | hq | ⟨j, hj, ho, hq⟩⟩ | ⟨j, hj, hT, -, ho, hq⟩ | ⟨hT, hq⟩
  · exact hno _ (h.ready.1.2.2.2.2.2.2.1 hT).1 hq
  · exact hno _ (h.ready.1.2.2.2.2.2.2.1 hT).2.1 hq
  · refine hrec j hj hT ho ?_
    have hq' : InRange (threadOf m.dmem wp j + BitVec.ofNat 64 threadParker) 4 q := hq
    generalize threadOf m.dmem wp j = a at hq' ⊢
    have h1 : threadParker + 4 ≤ threadBytes := by decide
    have h2 : threadBytes ≤ 2 ^ 32 := by decide
    unfold InRange at hq' ⊢
    bv_omega
  · exact hrec j hj hT ho hq
  · exact (h.shared.2.2.2.2.2 hT).2.1.1 q hq i hi hid

theorem statics_reads {pool wp cell : BitVec 64} {T : Nat} {d : DataMem} {q : BitVec 64} (hq : Statics q) :
    DispatchReads pool wp T cell d q := by
  rcases hq with h | h | h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inr h)))

/-- A byte a dispatch reads is in no region of `rs`. -/
theorem reads_not_rs (h : DispParts rt S σ T pool wp cell sc rs ts ro m) {q : BitVec 64}
    (hq : DispatchReads pool wp T cell m.dmem q) {r : BitVec 64 × Nat} (hr : r ∈ rs)
    (hin : InRange r.1 r.2 q) : False :=
  (h.reads hq).2.2.2 ⟨r, List.mem_append_right _ (List.mem_append_left _ hr), hin⟩

/-- A byte a dispatch reads is in no table of `ts`. -/
theorem reads_not_ts (h : DispParts rt S σ T pool wp cell sc rs ts ro m) {q : BitVec 64}
    (hq : DispatchReads pool wp T cell m.dmem q) {t : BitVec 64 × Nat} (ht : t ∈ ts)
    (hin : InRange t.1 t.2 q) : False :=
  (h.reads hq).2.2.2 ⟨t, List.mem_append_right _ (List.mem_append_right _ ht), hin⟩

/-- A byte a dispatch reads is in no scratch. -/
theorem reads_not_sc (h : DispParts rt S σ T pool wp cell sc rs ts ro m) {q : BitVec 64}
    (hq : DispatchReads pool wp T cell m.dmem q) {r : BitVec 64 × Nat} (hr : r ∈ sc.regions T)
    (hin : InRange r.1 r.2 q) : False :=
  (h.reads hq).2.2.2 ⟨r, List.mem_append_left _ hr, hin⟩

/-- A byte of a region of `rs` is none of the runtime's or a GOT slot's. -/
theorem region_own (h : DispParts rt S σ T pool wp cell sc rs ts ro m) {r : BitVec 64 × Nat} (hr : r ∈ rs)
    {q : BitVec 64} (hq : InRange r.1 r.2 q) : ¬ σ.own q ∧ GotApart q 1 := by
  obtain ⟨-, ho, hg⟩ := h.regions.1.1 r hr
  refine ⟨?_, GotApart.mono hg fun p hp ↦ by rw [eq_of_inRange_one hp]; exact hq⟩
  rw [← eq_add_off (a := r.1) (q := q)]
  exact ho _ hq

/-- A byte of a table of `ts` is none of the runtime's or a GOT slot's. -/
theorem table_own (h : DispParts rt S σ T pool wp cell sc rs ts ro m) {t : BitVec 64 × Nat} (ht : t ∈ ts)
    {q : BitVec 64} (hq : InRange t.1 t.2 q) : ¬ σ.own q ∧ GotApart q 1 := by
  obtain ⟨-, ho, hg⟩ := h.regions.2.1 t ht
  refine ⟨?_, GotApart.mono hg fun p hp ↦ by rw [eq_of_inRange_one hp]; exact hq⟩
  rw [← eq_add_off (a := t.1) (q := q)]
  exact ho _ hq

/-- Two distinct regions of `rs` share no byte. -/
theorem region_apart (h : DispParts rt S σ T pool wp cell sc rs ts ro m) {r r' : BitVec 64 × Nat} (hr : r ∈ rs)
    (hr' : r' ∈ rs) (hne : r ≠ r') {q : BitVec 64} (hq : InRange r.1 r.2 q) (hq' : InRange r'.1 r'.2 q) :
    False :=
  not_both_of_apart (pairwise_of_mem (fun _ _ h ↦ by unfold Apart at *; omega) h.regions.1.2 hr hr' hne)
    (h.regions.1.1 r hr).1.1 (h.regions.1.1 r' hr').1.1 hq hq'

/-- A region of `rs` and a table of `ts` share no byte. -/
theorem region_table_apart (h : DispParts rt S σ T pool wp cell sc rs ts ro m) {r t : BitVec 64 × Nat}
    (hr : r ∈ rs) (ht : t ∈ ts) {q : BitVec 64} (hq : InRange r.1 r.2 q) (hq' : InRange t.1 t.2 q) : False :=
  have hap := h.regions.2.2 t ht r hr
  not_both_of_apart (a := r.1) (b := t.1) (by unfold Apart at *; omega) (h.regions.1.1 r hr).1.1
    (h.regions.2.1 t ht).1.1 hq hq'

/-- A byte of a scratch is in no region of `rs`. -/
theorem sc_not_rs (h : DispParts rt S σ T pool wp cell sc rs ts ro m) {s r : BitVec 64 × Nat}
    (hs : s ∈ sc.regions T) (hr : r ∈ rs) {q : BitVec 64} (hqs : InRange s.1 s.2 q) (hqr : InRange r.1 r.2 q) :
    False :=
  h.scratchPre q ⟨s, hs, hqs⟩ ⟨r, List.mem_append_left _ hr, hqr⟩

/-- A byte of a scratch is in no table of `ts`. -/
theorem sc_not_ts (h : DispParts rt S σ T pool wp cell sc rs ts ro m) {s t : BitVec 64 × Nat}
    (hs : s ∈ sc.regions T) (ht : t ∈ ts) {q : BitVec 64} (hqs : InRange s.1 s.2 q) (hqt : InRange t.1 t.2 q) :
    False :=
  h.scratchPre q ⟨s, hs, hqs⟩ ⟨t, List.mem_append_right _ ht, hqt⟩

/-- A byte of a region of `ro` is not the pool's. -/
theorem ro_not_pool (h : DispParts rt S σ T pool wp cell sc rs ts ro m) {r : BitVec 64 × Nat} (hr : r ∈ ro)
    {q : BitVec 64} (hq : InRange r.1 r.2 q) : ¬ PoolMem pool wp T m.dmem q := by
  rw [← eq_add_off (a := r.1) (q := q)]
  exact ((h.rodata r hr).2 _ hq).2

/-- A byte of a worker's scratch lines is none of the runtime's or a GOT slot's: the lines are a live block. -/
theorem line_own (h : DispParts rt S σ T pool wp cell sc rs ts ro m) {i : Nat} (hi : i < T) {q : BitVec 64}
    (hq : InRange (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 q) : ¬ σ.own q ∧ GotApart q 1 := by
  have hb := (h.ready.1.2.2.2.1 i hi).2.1 (lines_pos hq)
  refine ⟨?_, GotApart.mono (h.rt.2.2.2.2.1.2.1 _ hb) fun p hp ↦ by rw [eq_of_inRange_one hp]; exact hq⟩
  rw [← eq_add_off (a := (lineBlock (sc.lines i)).1) (q := q)]
  exact h.rt.2.2.1.1 _ hb _ hq

/-- The vtable's `call` slot is in the vtable. -/
theorem vtSlot_sub (h : DispParts rt S σ T pool wp cell sc rs ts ro m) {q : BitVec 64} (hq : InRange vtSlot 8 q) :
    InRange (addrOf vtLabel) (vtableCall + 8) q :=
  inRange_of_sub (h.regions.2.1 _ h.vtMem.1).1.1 (by decide) (Nat.le_refl _) hq

theorem it_ne_const (sc : Scratches) :
    (sc.tbs 0 + addrOf inTaskDtpoffLabel, 1) ≠ (addrOf fillConst, 32) := fun e ↦ by
  cases congrArg Prod.snd e

/-- The trampoline's constant, a table of `ts` and a region of `ro`, as `DispAt.const` states it. -/
theorem constAt (h : DispParts rt S σ T pool wp cell sc rs ts ro m) :
    WordAt m.dmem (addrOf fillConst) 32 fillConstWord ∧ (addrOf fillConst).toNat % 32 = 0 ∧
      NoWrap (addrOf fillConst) 32 :=
  ⟨h.const.1, h.const.2, (h.regions.2.1 _ h.constMem.1).1.1⟩

/-- **The threads' own bytes and the words that only their code reads** are data memory, off the stack, none of the runtime's or a GOT slot's,
and in no scratch and no region of `rs`. -/
theorem workRo (h : DispParts rt S σ T pool wp cell sc rs ts ro m) {q : BitVec 64}
    (hq : WorkerMem σ wp T sc.tbs m.dmem q ∨ (2 ≤ T ∧ ThreadRo q)) :
    (m.dmem.get? q).isSome ∧ ¬ scratchRet m S q ∧ ¬ σ.own q ∧ GotApart q 1 ∧ ¬ InRegions (sc.regions T) q ∧
      ∀ r ∈ rs, ¬ InRange r.1 r.2 q := by
  rcases hq with hq | ⟨hT, hq⟩
  · obtain ⟨a, b, c, d, e⟩ := h.work hq
    exact ⟨a, b, c, d, fun ⟨r, hr, hin⟩ ↦ e ⟨r, List.mem_append_left _ hr, hin⟩,
      fun r hr hin ↦ e ⟨r, List.mem_append_right _ (List.mem_append_left _ hr), hin⟩⟩
  · obtain ⟨b, c, d, e, f⟩ := h.shared.2.2.2.2.1 hT q hq
    exact ⟨(h.shared.2.2.2.2.2 hT).1 q (.inr hq), b, c, d, e,
      fun r hr hin ↦ h.region_table_apart hr (f r (List.mem_append_left _ hr) hin) hin hin⟩

/-- **The pool ready for the dispatch**, at the entry. -/
theorem there (h : DispParts rt S σ T pool wp cell sc rs ts ro m) (hT : 2 ≤ T) :
    (mleDisp T pool wp cell sc σ.thr).There σ sc.lines m.dmem := by
  have hX := mleDisp_it T pool wp cell sc σ.thr
  refine ⟨hX, h.ready, h.shared.2.2.2.2.2, fun hr ↦ ?_, fun i hi q hc hr ↦ (h.workRo (.inr ⟨hT, hr⟩)).2.2.2.2.1 ⟨_, cell_mem sc hi, hc⟩,
    fun q hq ↦ ⟨fun hs ↦ h.reads_not_ts (statics_reads hs) h.constMem.1 hq, fun hc ↦ h.reads_not_ts (.inr (.inr (.inr (.inl hc)))) h.constMem.1 hq⟩⟩
  exact (h.workRo (.inr ⟨hT, hr⟩)).2.2.2.2.2 _ h.itMem (by rw [hX]; exact inRange_self _)

/-- **`DispAt` at the entry.** -/
theorem dispAt (h : DispParts rt S σ T pool wp cell sc rs ts ro m) :
    DispAt (mleDisp T pool wp cell sc σ.thr) σ sc.lines m.dmem := by
  have hX := mleDisp_it T pool wp cell sc σ.thr
  have hw0 := h.ready.1.2.2.1
  have hlt : 0 < T := by
    obtain ⟨_, _, -, -, -, -, h1⟩ := h.ready.1.1
    exact h1
  set it := sc.tbs 0 + addrOf inTaskDtpoffLabel
  have hitIn : InRange it 1 it := inRange_one_self it
  -- The bytes of `IN_TASK` and of the three read-only regions.
  have hItR : ∀ q, InRange it 1 q → ¬ σ.own q ∧ GotApart q 1 := fun q hq ↦ h.region_own h.itMem hq
  have hTlsR : ∀ q, InRange (addrOf inTaskTlsIndexLabel) 16 q → ¬ σ.own q ∧ GotApart q 1 :=
    fun q hq ↦ h.table_own h.tlsMem.1 hq
  have hVtR : ∀ q, InRange vtSlot 8 q → ¬ σ.own q ∧ GotApart q 1 :=
    fun q hq ↦ h.table_own h.vtMem.1 (h.vtSlot_sub hq)
  have hCR : ∀ q, InRange (addrOf fillConst) 32 q → ¬ σ.own q ∧ GotApart q 1 :=
    fun q hq ↦ h.table_own h.constMem.1 hq
  -- `IN_TASK` is apart from the other three.
  have hItTls : ∀ q, InRange it 1 q → ¬ InRange (addrOf inTaskTlsIndexLabel) 16 q := fun q hq hq' ↦
    h.region_table_apart h.itMem h.tlsMem.1 hq hq'
  have hItVt : ∀ q, InRange it 1 q → ¬ InRange vtSlot 8 q := fun q hq hq' ↦
    h.region_table_apart h.itMem h.vtMem.1 hq (h.vtSlot_sub hq')
  have hItC : ∀ q, InRange it 1 q → ¬ InRange (addrOf fillConst) 32 q := fun q hq hq' ↦
    h.region_table_apart h.itMem h.constMem.1 hq hq'
  have hItCell : ∀ q, InRange it 1 q → ∀ i < T, ¬ InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q :=
    fun q hq i hi hc ↦ h.sc_not_rs (cell_mem sc hi) h.itMem hc hq
  -- A worker's lines are apart from the regions of `rs` and `ts`, and from every `SCRATCH` cell.
  have hLR : ∀ i < T, ∀ q, InRange (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 q →
      ∀ r ∈ rs, ¬ InRange r.1 r.2 q := fun i hi q hq r hr hr' ↦ h.sc_not_rs (line_mem sc hi) hr hq hr'
  have hLT : ∀ i < T, ∀ q, InRange (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 q →
      ∀ t ∈ ts, ¬ InRange t.1 t.2 q := fun i hi q hq t ht ht' ↦ h.sc_not_ts (line_mem sc hi) ht hq ht'
  have hLCell : ∀ i < T, ∀ q, InRange (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 q →
      ∀ j < T, ¬ InRange (scratchCell (sc.tbs j) sc.off) scratchCellBytes q := fun i hi q hq j hj hc ↦ by
    obtain ⟨-, -, hdj, hno, -⟩ := h.ready.1.2.2.2.1 i hi
    by_cases e : i = j
    · subst e
      exact (hno q hc).2 hq
    · exact hdj j hj e q (.inr hq) (.inl hc)
  -- A byte a dispatch reads.
  have hRd : ∀ q, DispatchReads pool wp T cell m.dmem q → ¬ σ.own q ∧ GotApart q 1 :=
    fun q hq ↦ ⟨(h.reads hq).2.1, (h.reads hq).2.2.1⟩
  refine ⟨?pub, ?pool, h.ready.1.2.2.2.1, ⟨h.tlsWord, h.tlsMapped, (h.regions.2.1 _ h.tlsMem.1).1.1⟩, h.vt,
    h.constAt, ?own, ?mapped, ?apart, ?linesApart, ?constCell, h.ready.2.1, rfl, rfl, h.ready.1.2.2.2.2.1,
    fun j hj hw ↦ h.work_not hw (.inr (.inr h.constMem.1)) (inRange_add_of_lt hj), ?cellsApart,
    fun q hq i hi ↦ h.ids hq hi, fun hT ↦ by rw [hX]; exact (h.ready.2.2.2 hT).1⟩
  case pub =>
    rw [hX]
    exact { topo := h.ready.1.1, inTask := h.inTask, cellW := hw0, w0 := hlt, topoNw := h.shared.2.1,
            poolNw := h.shared.2.2.1, panicNw := h.panicNw,
            itStatics := fun hs ↦ h.reads_not_rs (statics_reads hs) h.itMem hitIn,
            itCell := fun hc ↦ h.reads_not_rs (.inr (.inr (.inr (.inl hc)))) h.itMem hitIn,
            itOwn := (hItR it hitIn).1, itGot := (hItR it hitIn).2 }
  case pool =>
    intro hT
    rw [hX]
    exact h.poolPre hT
  case own =>
    intro q hq
    unfold Disp.Shared Disp.W PubBytes at hq
    rw [hX] at hq
    rcases hq with (⟨hT, hpm | hl⟩ | hq | ⟨i, hi, hl⟩) | (hs | hq | hc) | hq | hq | hq | hq | hq
    · exact ⟨(hRd q (.inl hpm)).1, fun _ ↦ (hRd q (.inl hpm)).2⟩
    · have hw := h.work (Disp.late_work hT hl)
      exact ⟨hw.2.2.1, fun _ ↦ hw.2.2.2.1⟩
    · exact ⟨(hItR q hq).1, fun _ ↦ (hItR q hq).2⟩
    · exact ⟨(h.line_own hi hl).1, fun _ ↦ (h.line_own hi hl).2⟩
    · exact ⟨(hRd q (statics_reads hs)).1, fun _ ↦ (hRd q (statics_reads hs)).2⟩
    · exact ⟨(hItR q hq).1, fun _ ↦ (hItR q hq).2⟩
    · exact ⟨(hRd q (.inr (.inr (.inr (.inl hc))))).1, fun _ ↦ (hRd q (.inr (.inr (.inr (.inl hc))))).2⟩
    · exact ⟨(hTlsR q hq).1, fun _ ↦ (hTlsR q hq).2⟩
    · obtain ⟨i, hi, hc⟩ := hq
      exact ⟨((h.ready.1.2.2.2.1 i hi).2.2.2.1 q hc).1, fun hn ↦ absurd hc (hn i hi)⟩
    · exact ⟨(hVtR q hq).1, fun _ ↦ (hVtR q hq).2⟩
    · exact ⟨(hCR q hq).1, fun _ ↦ (hCR q hq).2⟩
    · exact ⟨(h.workRo hq).2.2.1, fun _ ↦ (h.workRo hq).2.2.2.1⟩
  case mapped =>
    intro q hq
    unfold Disp.Shared Disp.W PubBytes at hq
    rw [hX] at hq
    have hpm : ∀ q, PoolMem pool wp T m.dmem q → (m.dmem.get? q).isSome := fun q hq ↦
      (h.poolAt hq.1).2.2.2.2.2.2.2.2.2.2.2.1 q hq
    rcases hq with (⟨hT, hp | hl⟩ | hq | ⟨i, hi, hl⟩) | ((hs | hs | hs) | hq | hc) | hq | ⟨i, hi, hc⟩ | hq | hq | hq
    · exact hpm q hp
    · exact (h.work (Disp.late_work hT hl)).1
    · exact mapped_at h.inTask.1 hq
    · exact mapped_at (h.ready.1.2.2.2.1 i hi).1.2.2.2.2.2.2.2.1 hl
    · exact mapped_at (ProverX64V3Clmul.Runtime.TopologyAt.mapped h.ready.1.1) hs
    · exact mapped_at h.ready.1.2.2.2.2.2.2.2.1 hs
    · exact mapped_at h.ready.1.2.2.2.2.2.2.2.2.1 hs
    · exact mapped_at h.inTask.1 hq
    · exact mapped_at hw0.1 hc
    · exact mapped_at h.tlsMapped hq
    · exact mapped_at (h.ready.1.2.2.2.1 i hi).1.2.2.2.2.2.2.2.2.1 hc
    · exact mapped_at h.vt.1.1 hq
    · exact mapped_at h.const.1.1 hq
    · exact (h.workRo hq).1
  case apart =>
    intro q hq
    unfold Disp.W at hq
    rw [hX] at hq
    rcases hq with ⟨hT, hpm | hl⟩ | hq | ⟨i, hi, hl⟩
    · have hpp' := h.poolPre hpm.1
      refine ⟨hpp'.not_statics hpm, fun hc ↦ (hpp'.statics q hpm).1 (.inr (.inr hc)),
        fun ht ↦ h.ro_not_pool h.tlsMem.2 ht hpm, fun i hi hc ↦ h.reads_not_sc (.inl hpm) (cell_mem sc hi) hc,
        fun hv ↦ h.ro_not_pool h.vtMem.2 (h.vtSlot_sub hv) hpm, fun hc ↦ h.ro_not_pool h.constMem.2 hc hpm⟩
    · have hw : WorkerMem σ wp T sc.tbs m.dmem q := Disp.late_work hT hl
      obtain ⟨-, -, O1, O2⟩ := h.ready.2.2.1 hT q hl
      exact ⟨fun hs ↦ hs.elim (fun h' ↦ O1 (.inl h')) fun h' ↦ h'.elim (fun h' ↦ O1 (.inr (.inl h'))) O2,
        fun hc ↦ O1 (.inr (.inr hc)), fun ht ↦ h.work_not hw (.inr (.inr h.tlsMem.1)) ht,
        fun i hi hc ↦ h.work_not hw (.inl (cell_mem sc hi)) hc,
        fun hv ↦ h.work_not hw (.inr (.inr h.vtMem.1)) (h.vtSlot_sub hv),
        fun hc ↦ h.work_not hw (.inr (.inr h.constMem.1)) hc⟩
    · exact ⟨fun hs ↦ h.reads_not_rs (statics_reads hs) h.itMem hq,
        fun hc ↦ h.reads_not_rs (.inr (.inr (.inr (.inl hc)))) h.itMem hq, hItTls q hq, hItCell q hq,
        hItVt q hq, hItC q hq⟩
    · exact ⟨fun hs ↦ h.reads_not_sc (statics_reads hs) (line_mem sc hi) hl,
        fun hc ↦ h.reads_not_sc (.inr (.inr (.inr (.inl hc)))) (line_mem sc hi) hl,
        hLT i hi q hl _ h.tlsMem.1, hLCell i hi q hl, fun hv ↦ hLT i hi q hl _ h.vtMem.1 (h.vtSlot_sub hv),
        hLT i hi q hl _ h.constMem.1⟩
  case linesApart =>
    intro i hi q hl hq
    unfold Disp.Fixed PubBytes at hq
    rw [hX] at hq
    rcases hq with ⟨-, hpm⟩ | hq | (hs | hq | hc) | hq | ⟨j, hj, hc⟩ | hq | hq | hq
    · exact h.reads_not_sc (.inl hpm) (line_mem sc hi) hl
    · exact hLR i hi q hl _ h.itMem hq
    · exact h.reads_not_sc (statics_reads hs) (line_mem sc hi) hl
    · exact hLR i hi q hl _ h.itMem hq
    · exact h.reads_not_sc (.inr (.inr (.inr (.inl hc)))) (line_mem sc hi) hl
    · exact hLT i hi q hl _ h.tlsMem.1 hq
    · exact hLCell i hi q hl j hj hc
    · exact hLT i hi q hl _ h.vtMem.1 (h.vtSlot_sub hq)
    · exact hLT i hi q hl _ h.constMem.1 hq
    · exact (h.workRo hq).2.2.2.2.1 ⟨_, line_mem sc hi, hl⟩
  case cellsApart =>
    intro i hi q hq
    rw [hX]
    refine ⟨fun hb ↦ ?_, fun hv ↦ h.sc_not_ts (cell_mem sc hi) h.vtMem.1 hq (h.vtSlot_sub hv),
      fun hw ↦ h.work_not hw (.inl (cell_mem sc hi)) hq⟩
    rcases hb with hs | hin | hc
    · exact h.reads_not_sc (statics_reads hs) (cell_mem sc hi) hq
    · exact h.sc_not_rs (cell_mem sc hi) h.itMem hq hin
    · exact h.reads_not_sc (.inr (.inr (.inr (.inl hc)))) (cell_mem sc hi) hq
  case constCell =>
    intro i hi j hj hc
    exact h.sc_not_ts (cell_mem sc hi) h.constMem.1 hc (inRange_add_of_lt hj)

/-- **The stack holds none of the dispatch's shared bytes** (`FillTabPre.stack`). -/
theorem stack (h : DispParts rt S σ T pool wp cell sc rs ts ro m) (q : BitVec 64)
    (hs : scratchRet m S q) : ¬ (mleDisp T pool wp cell sc σ.thr).Shared sc.lines m.dmem q := by
  have hX := mleDisp_it T pool wp cell sc σ.thr
  have hst : StackOk m S := h.rt.1
  have hR : ∀ {r}, r ∈ rs → ¬ InRange r.1 r.2 q := fun hr hq ↦
    Fragment.not_scratchRet_of_offStack hst (h.regions.1.1 _ hr).1 hq hs
  have hRo : ∀ {t}, t ∈ ts → ¬ InRange t.1 t.2 q := fun ht hq ↦
    Fragment.not_scratchRet_of_offStack hst (h.regions.2.1 _ ht).1 hq hs
  have hSc : ∀ {r}, r ∈ sc.regions T → ¬ InRange r.1 r.2 q := fun hr hq ↦
    h.offStack q ⟨_, hr, hq⟩ hs
  have hRd : ¬ DispatchReads pool wp T cell m.dmem q := fun hq ↦ (h.reads hq).1 hs
  intro hq
  unfold Disp.Shared Disp.W PubBytes at hq
  rw [hX] at hq
  rcases hq with (⟨hT, hpm | hl⟩ | hq | ⟨i, hi, hl⟩) | (hst' | hq | hc) | hq | ⟨i, hi, hc⟩ | hq | hq | hq
  · exact hRd (.inl hpm)
  · exact (h.work (Disp.late_work hT hl)).2.1 hs
  · exact hR h.itMem hq
  · exact hSc (line_mem sc hi) hl
  · exact hRd (statics_reads hst')
  · exact hR h.itMem hq
  · exact hRd (.inr (.inr (.inr (.inl hc))))
  · exact hRo h.tlsMem.1 hq
  · exact hSc (cell_mem sc hi) hc
  · exact hRo h.vtMem.1 (h.vtSlot_sub hq)
  · exact hRo h.constMem.1 hq
  · exact (h.workRo hq).2.1 hs

/-- **A region of `rs` other than `IN_TASK`'s byte is an `Area`**, from its first `n` mapped bytes. -/
theorem area (h : DispParts rt S σ T pool wp cell sc rs ts ro m) {r : BitVec 64 × Nat} (hr : r ∈ rs)
    (hit : r ≠ (sc.tbs 0 + addrOf inTaskDtpoffLabel, 1)) {n : Nat} (hn : n ≤ r.2)
    (hm : Mapped m.dmem r.1 n) : Area S σ (mleDisp T pool wp cell sc σ.thr) sc.lines m r.1 n := by
  have hX := mleDisp_it T pool wp cell sc σ.thr
  obtain ⟨⟨hnw, hap⟩, ho, hg⟩ := h.regions.1.1 r hr
  have hin : ∀ i < n, InRange r.1 r.2 (r.1 + BitVec.ofNat 64 i) := fun i hi ↦ inRange_add_of_lt (by omega)
  refine ⟨hm, by unfold NoWrap at *; omega, fun i hi ↦
    Fragment.not_scratchRet_of_offStack h.rt.1 ⟨hnw, hap⟩ (hin i hi), GotApart.mono hg fun p hp ↦ ?_,
    fun i hi ↦ ⟨ho i (by omega), fun hq ↦ ?_⟩⟩
  · unfold InRange at hp ⊢
    omega
  · have hq' := hin i hi
    set q := r.1 + BitVec.ofNat 64 i
    unfold Disp.Shared Disp.W PubBytes at hq
    rw [hX] at hq
    rcases hq with (⟨hT, hpm | hl⟩ | hq | ⟨j, hj, hl⟩) | (hs | hq | hcl) | hq | ⟨j, hj, hcl⟩ | hq | hq | hq
    · exact h.reads_not_rs (.inl hpm) hr hq'
    · exact h.work_not (Disp.late_work hT hl) (.inr (.inl hr)) hq'
    · exact h.region_apart hr h.itMem hit hq' hq
    · exact h.sc_not_rs (line_mem sc hj) hr hl hq'
    · exact h.reads_not_rs (statics_reads hs) hr hq'
    · exact h.region_apart hr h.itMem hit hq' hq
    · exact h.reads_not_rs (.inr (.inr (.inr (.inl hcl)))) hr hq'
    · exact h.region_table_apart hr h.tlsMem.1 hq' hq
    · exact h.sc_not_rs (cell_mem sc hj) hr hcl hq'
    · exact h.region_table_apart hr h.vtMem.1 hq' (h.vtSlot_sub hq)
    · exact h.region_table_apart hr h.constMem.1 hq' hq
    · exact (h.workRo hq).2.2.2.2.2 r hr hq'

/-- **A region of `ts` is an `AreaRo`**, from its first `n` mapped bytes: it holds no byte the dispatch writes
(`Disp.W`), though it may share bytes with another, the trampoline's constant among them. -/
theorem areaRo (h : DispParts rt S σ T pool wp cell sc rs ts ro m) {t : BitVec 64 × Nat}
    (ht : t ∈ ts) {n : Nat} (hn : n ≤ t.2) (hm : Mapped m.dmem t.1 n) :
    AreaRo S σ (mleDisp T pool wp cell sc σ.thr) sc.lines m t.1 n := by
  have hX := mleDisp_it T pool wp cell sc σ.thr
  obtain ⟨⟨hnw, hap⟩, ho, hg⟩ := h.regions.2.1 t ht
  have hin : ∀ i < n, InRange t.1 t.2 (t.1 + BitVec.ofNat 64 i) := fun i hi ↦ inRange_add_of_lt (by omega)
  refine ⟨hm, by unfold NoWrap at *; omega, fun i hi ↦
    Fragment.not_scratchRet_of_offStack h.rt.1 ⟨hnw, hap⟩ (hin i hi), GotApart.mono hg fun p hp ↦ ?_,
    fun i hi ↦ ⟨ho i (by omega), fun hq ↦ ?_⟩⟩
  · unfold InRange at hp ⊢
    omega
  · have hq' := hin i hi
    unfold Disp.W at hq
    rw [hX] at hq
    rcases hq with ⟨hT, hpm | hl⟩ | hq | ⟨j, hj, hl⟩
    · exact h.reads_not_ts (.inl hpm) ht hq'
    · exact h.work_not (Disp.late_work hT hl) (.inr (.inr ht)) hq'
    · exact h.region_table_apart h.itMem ht hq hq'
    · exact h.sc_not_ts (line_mem sc hj) ht hl hq'

/-! ## The return -/

/-- **The pool's bytes at the entry** (`EntryOk`); a function with these pieces gives no block back that it did not allocate
itself. -/
theorem entryOk (h : DispParts rt S σ T pool wp cell sc rs ts ro m) :
    EntryOk rt S σ T pool wp cell sc [] (addrOf vtLabel) m := by
  refine ⟨h.rt, h.ready, SharedApart.of_sub h.shared (fun _ h' ↦ absurd h' List.not_mem_nil) fun _ h' ↦ absurd h' List.not_mem_nil,
    h.offStack, fun q ⟨_, h', _⟩ ↦ absurd h' List.not_mem_nil, fun _ _ _ ⟨_, h', _⟩ ↦ absurd h' List.not_mem_nil, fun q hq ↦ ?_⟩
  have hq' := h.vtSlot_sub hq
  refine ⟨mapped_at h.vt.1.1 hq, (h.table_own h.vtMem.1 hq').1,
    Fragment.not_scratchRet_of_offStack h.rt.1 (h.regions.2.1 _ h.vtMem.1).1 hq', fun ⟨r, hr, hin⟩ ↦ ?_⟩
  rw [List.append_nil] at hr
  exact h.sc_not_ts hr h.vtMem.1 hin hq'

/-- **`DispatchPost` from the composed effect**: the call's `Frame` from the entry `m` writes the stack, bytes `W`
of `rs` (with `IN_TASK`'s) and what the dispatch may write (`Disp.W`), and gives the runtime the workers' old
scratch lines; it keeps the live blocks but the old lines; the dispatch's state holds at the return with the new
lines `lines'` (`DispAt`), the workers' array as `CallSince` says, the new lines in the memory the runtime could change,
and no block left live unaccounted for (`LinesKept`). -/
theorem dispatchPost (h : DispParts rt S σ T pool wp cell sc rs ts ro m) {σ' : RtState}
    {lines' : Nat → BitVec 64 × Nat} {W Wf G : BitVec 64 → Prop} {m' : MachineData}
    (hW : ∀ q, W q → InRegions rs q) (hit : ∀ q, InRange (sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 q → W q)
    (hf : Frame rt σ σ' Wf G m m')
    (hWf : ∀ q, Wf q → scratch m S q ∨ W q ∨ (mleDisp T pool wp cell sc σ.thr).W sc.lines m.dmem q)
    (hG : ∀ q, G q → ∃ i < T, InRange (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 q)
    (hsv : SavedOff (RtMem σ T sc.lines m.dmem) m m') (hdf : m'.df = false)
    (hlive : ∀ b ∈ σ.live, b ∉ sc.blocks T → b ∈ σ'.live)
    (hD : DispAt (mleDisp T pool wp cell sc σ.thr) σ' lines' m'.dmem)
    (hsi : 2 ≤ T → CallSince T pool wp [] σ sc.lines m.dmem σ' lines' m'.dmem)
    (hlines : ∀ i < T, ∀ q, InRange (lineBlock (lines' i)).1 (lineBlock (lines' i)).2 q →
      RtMem σ T sc.lines m.dmem q)
    (hkept : LinesKept σ σ' T sc.lines lines') :
    DispatchPost rt S σ σ' pool wp cell T sc W m.dmem m m' := by
  have hX := mleDisp_it T pool wp cell sc σ.thr
  obtain ⟨-, hinv, hla, hso, hown, hgot, hthr⟩ := hf
  have hD0 := h.dispAt
  have hnl := hkept.not_newLive
  -- The statics are kept: the call writes none of them.
  have hkeep : ∀ q, Statics q → m'.dmem.get? q = m.dmem.get? q := fun q hs ↦ hso q fun hc ↦ by
    have hq := statics_reads (pool := pool) (wp := wp) (cell := cell) (T := T) (d := m.dmem) hs
    have hr := h.reads hq
    rcases hc with hc | hc | hc | hc
    · exact hr.2.1 hc
    · rcases hWf q hc with hc | hc | hc
      · exact hr.1 (scratchRet_of_scratch hc)
      · obtain ⟨r, hrm, hin⟩ := hW q hc
        exact h.reads_not_rs hq hrm hin
      · exact (hD0.apart q hc).1 hs
    · obtain ⟨i, hi, hl⟩ := hG q hc
      exact h.reads_not_sc hq (line_mem sc hi) hl
    · exact not_isNone_of_isSome (hD0.mapped q (.inr (.inl (.inl hs)))) hc
  -- The pool's blocks stay live, and so do the records of the workers that started since.
  have hpl : 2 ≤ T → PoolLive σ' pool wp T m'.dmem := fun hT ↦
    (since_facts hT h.entryOk (hsi hT) fun b hb hne _ ↦ hlive b hb fun hbs ↦ by
      simp only [Scratches.blocks, List.mem_map, List.mem_range] at hbs
      obtain ⟨i, hi, he⟩ := hbs
      exact hne i hi he.symm).live
  refine ⟨lines', ⟨⟨hinv, hla, hgot⟩, fun b hb hs _ ↦ hlive b hb hs,
      ⟨⟨hD.pub.topo, fun hT ↦ by have hp := hD.pool hT; rw [hX] at hp; exact hp,
        hD.pub.cellW, hD.tls,
        h.ready.1.2.2.2.2.1, h.ready.1.2.2.2.2.2.1, hpl,
        fun i hi ↦ by
          rw [hkeep _ (.inr (.inl (inRange_add_of_lt hi)))]
          exact h.ready.1.2.2.2.2.2.2.2.1 i hi,
        h.ready.1.2.2.2.2.2.2.2.2.of_agree fun i hi ↦ hkeep _ (.inr (.inr (inRange_add_of_lt hi)))⟩, h.ready.2.1,
        fun hT q hq ↦ h.ready.2.2.1 hT q (ProverAsm.Runtime.lateMem_threads hthr hq),
        fun hT ↦ ⟨fun hq ↦ (h.ready.2.2.2 hT).1 (ProverAsm.Runtime.lateMem_threads hthr hq),
          fun i h0 hi ↦ by rw [hthr.1]; exact (h.ready.2.2.2 hT).2.1 i h0 hi,
          fun q hr ↦ have H := (h.ready.2.2.2 hT).2.2 q hr
            ⟨fun hq ↦ (poolMem_since hT (hsi hT) hq).elim H.1 fun hs ↦ H.2 (.inl hs),
              fun hq ↦ H.2 (ProverAsm.Runtime.lateMem_threads hthr hq)⟩⟩⟩,
      fun q hq ↦ poolMem_thr hq.1 (hsi hq.1) hq,
      fun i hi q hq ↦ .inl (hlines i hi q hq), fun b hb hnb q hq ↦ ?_, fun q hq ↦ ?_, hthr⟩, hsv, hdf,
    fun p hp ↦ hso p fun hc ↦ hp ?_⟩
  · obtain ⟨i, hi, rfl⟩ := hkept b hb (.inl hnb)
    exact .inl (hlines i hi q hq)
  · rcases hown q hq with hq | hq | hq
    · exact .inl hq
    · exact .inr (.inl hq)
    · obtain ⟨i, hi, hl⟩ := hG q hq
      exact .inr (.inr ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩), hl⟩)
  · rcases hc with hc | hc | hc | hc
    · exact .inl ⟨.inr (.inl hc), hnl p⟩
    · rcases hWf p hc with hc | hc | hc
      · exact .inl ⟨.inl hc, hnl p⟩
      · exact .inr hc
      · unfold Disp.W at hc
        rw [hX] at hc
        rcases hc with ⟨hT, hpm | hl⟩ | hc | ⟨i, hi, hl⟩
        · exact .inl ⟨.inr (.inr (.inr (.inl (.inl hpm)))), hnl p⟩
        · exact .inl ⟨.inr (.inr (.inr (.inl (.inr ⟨hT, hl⟩)))), hnl p⟩
        · exact .inr (hit p hc)
        · exact .inl ⟨.inr (.inr (.inr (.inr (.inl ⟨i, hi, .inr hl⟩)))), hnl p⟩
    · obtain ⟨i, hi, hl⟩ := hG p hc
      exact .inl ⟨.inr (.inr (.inr (.inr (.inl ⟨i, hi, .inr hl⟩)))), hnl p⟩
    · exact .inl ⟨.inr (.inr (.inl hc)), hnl p⟩

/-- **`mle_eval_par`'s return** (`MleEvalParPost`) from the composed effect, as `dispatchPost`, the result's 24
bytes a region of `rs`, with the hole left alone, `IN_TASK` clear again and the value at the result. -/
theorem post (h : DispParts rt S σ T pool wp cell sc rs ts ro m) {σ' : RtState}
    {lines' : Nat → BitVec 64 × Nat} {Wf G : BitVec 64 → Prop} {m' : MachineData} {table : List K}
    {point : List E} (hrdi : (reg m .rdi, 24) ∈ rs) (hf : Frame rt σ σ' Wf G m m')
    (hWf : ∀ q, Wf q → scratch m S q ∨ InRange (reg m .rdi) 24 q ∨
      (mleDisp T pool wp cell sc σ.thr).W sc.lines m.dmem q)
    (hG : ∀ q, G q → ∃ i < T, InRange (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 q)
    (hsv : SavedOff (RtMem σ T sc.lines m.dmem) m m') (hdf : m'.df = false)
    (hlive : ∀ b ∈ σ.live, b ∉ sc.blocks T → b ∈ σ'.live)
    (hD : DispAt (mleDisp T pool wp cell sc σ.thr) σ' lines' m'.dmem)
    (hsi : 2 ≤ T → CallSince T pool wp [] σ sc.lines m.dmem σ' lines' m'.dmem)
    (hlines : ∀ i < T, ∀ q, InRange (lineBlock (lines' i)).1 (lineBlock (lines' i)).2 q →
      RtMem σ T sc.lines m.dmem q)
    (hkept : LinesKept σ σ' T sc.lines lines') (hhk : HoleKept m m')
    (hin : WordAt m'.dmem (sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 0)
    (hval : BytesAt m'.dmem (reg m .rdi) (mleValue table point).toBytes) :
    MleEvalParPost rt S σ T pool wp cell sc table point m m' :=
  ⟨⟨σ', h.dispatchPost (fun _ hq ↦ hq.elim (fun hq ↦ ⟨_, hrdi, hq⟩) fun hq ↦ ⟨_, h.itMem, hq⟩)
      (fun _ hq ↦ .inr hq) hf (fun q hq ↦ (hWf q hq).imp_right (Or.imp_left .inl)) hG hsv hdf hlive hD hsi
      hlines hkept, hin, hval⟩, hhk⟩

end DispParts

/-! ## The preconditions' pieces -/

omit [Kraken.Labels] in
theorem wordAt_fillConst {d : DataMem} {a : BitVec 64} (h : BytesAt d a layersShuffleBytes) :
    WordAt d a 32 fillConstWord := by
  have hL : layersShuffleBytes = (List.range 32).map fun i ↦ UInt8.ofNat (fillConstWord / 256 ^ i) := by
    decide
  rw [hL] at h
  refine wordAt_of_digits (by decide) fun i hi ↦ ?_
  rw [h i (by simpa using hi), List.getElem_map, List.getElem_range]

/-- `fill_eq_table`'s constant, from `oodTables`. -/
theorem fillConst_of_tables {m : MachineData} {S : Nat} (h : TablesAt m S oodTables) :
    WordAt m.dmem (addrOf fillConst) 32 fillConstWord ∧ (addrOf fillConst).toNat % 32 = 0 := by
  have ht := h (".LCPI759_0", layersShuffleBytes) (by simp [oodTables])
  have hal : tableAlign ".LCPI759_0" = 32 := by decide
  exact ⟨wordAt_fillConst ht.1.1, hal ▸ ht.1.2⟩

theorem constMem_tables :
    (addrOf fillConst, 32) ∈ tableRegions oodTables :=
  List.mem_map.mpr ⟨(".LCPI759_0", layersShuffleBytes), by simp [oodTables], by
    simp [fillConst, addrOf, layersShuffleBytes, reduceShuffleBytes]⟩

theorem vtMem_fillEq : (addrOf vtLabel, vtableCall + 8) ∈ vtableRegions (dispatchVtables fillEqVtables) := by
  simp [vtableRegions, dispatchVtables, fillEqVtables, vtLabel, fillEqVtableLabel]

theorem vtMem_mleEval :
    (addrOf vtLabel, vtableCall + 8) ∈ vtableRegions (dispatchVtables (mleEvalVtables ++ fillEqVtables)) := by
  simp [vtableRegions, dispatchVtables, fillEqVtables, vtLabel, fillEqVtableLabel]

/-- **`mle_eval`'s precondition gives the bridge's pieces**, `rs` its writable regions, `ts` its read-only ones,
`ro` those and the panic count. -/
theorem _root_.ProverAsm.Contract.Commit.MleEvalPar.MleEvalPre.parts {rt : Runtime} {S : Nat} {σ : RtState}
    {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {table : List K} {point : List E} {m : MachineData}
    (h : MleEvalPre rt S σ T pool wp cell sc table point m) :
    DispParts rt S σ T pool wp cell sc
      (mleRegions m table.length point.length ++ [(sc.tbs 0 + addrOf inTaskDtpoffLabel, 1)])
      (tableRegions oodTables ++ vtableRegions (dispatchVtables fillEqVtables) ++
        tlsIndexRegions [addrOf inTaskTlsIndexLabel])
      (tableRegions oodTables ++ vtableRegions (dispatchVtables fillEqVtables) ++
        tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ [(TranscriptTier.panicCountAddr, 8)]) m := by
  obtain ⟨-, -, hrt, hpr, -, -, -, -, -, -, htab, hvt, hro, hrg, hsp, hpf, hsa, hss, htm, htw, hin⟩ := h
  exact { rt := hrt, ready := hpr, regions := hrg, scratchPre := hsp, shared := hsa, rodata := hro,
          offStack := hss, panicNw := hpf.1.1, inTask := hin, itMem := by simp,
          tlsMem := ⟨by simp [tlsIndexRegions], by simp [tlsIndexRegions]⟩, tlsWord := htw, tlsMapped := htm,
          vtMem := ⟨List.mem_append_left _ (List.mem_append_right _ vtMem_fillEq),
            by simp only [List.mem_append]; exact .inl (.inl (.inr vtMem_fillEq))⟩,
          vt := hvt (vtLabel, fillTrampoline) (by simp [fillEqVtables, vtLabel, fillTrampoline, fillEqVtableLabel]),
          constMem := ⟨List.mem_append_left _ (List.mem_append_left _ constMem_tables),
            by simp only [List.mem_append]; exact .inl (.inl (.inl constMem_tables))⟩,
          const := fillConst_of_tables htab }

/-- **`mle_eval_par`'s precondition gives the bridge's pieces**, `rs` its writable regions, `ts` its read-only ones,
`ro` those and the panic count. -/
theorem _root_.ProverAsm.Contract.Commit.MleEvalPar.MleEvalParPre.parts {rt : Runtime} {S : Nat}
    {σ : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {table : List K} {point : List E}
    {m : MachineData}
    (h : MleEvalParPre rt S σ T pool wp cell sc table point m) :
    DispParts rt S σ T pool wp cell sc
      (mleRegions m table.length point.length ++ [(sc.tbs 0 + addrOf inTaskDtpoffLabel, 1)])
      (tableRegions oodTables ++ vtableRegions (dispatchVtables (mleEvalVtables ++ fillEqVtables)) ++
        tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf workerIdTlsIndexLabel])
      (tableRegions oodTables ++ vtableRegions (dispatchVtables (mleEvalVtables ++ fillEqVtables)) ++
        tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf workerIdTlsIndexLabel] ++ [(TranscriptTier.panicCountAddr, 8)]) m := by
  obtain ⟨-, -, hrt, hpr, -, -, -, -, -, -, htab, hvt, hro, hrg, hsp, hpf, hsa, hss, htm, htw, hin, -⟩ := h
  exact { rt := hrt, ready := hpr, regions := hrg, scratchPre := hsp, shared := hsa, rodata := hro,
          offStack := hss, panicNw := hpf.1.1, inTask := hin, itMem := by simp,
          tlsMem := ⟨by simp [tlsIndexRegions], by simp [tlsIndexRegions]⟩, tlsWord := htw, tlsMapped := htm,
          vtMem := ⟨List.mem_append_left _ (List.mem_append_right _ vtMem_mleEval),
            by simp only [List.mem_append]; exact .inl (.inl (.inr vtMem_mleEval))⟩,
          vt := hvt (vtLabel, fillTrampoline)
            (by simp [mleEvalVtables, fillEqVtables, vtLabel, fillTrampoline, fillEqVtableLabel]),
          constMem := ⟨List.mem_append_left _ (List.mem_append_left _ constMem_tables),
            by simp only [List.mem_append]; exact .inl (.inl (.inl constMem_tables))⟩,
          const := fillConst_of_tables htab }

end

end

#guard_axioms DispParts.dispAt
#guard_axioms DispParts.stack
#guard_axioms DispParts.area
#guard_axioms DispParts.dispatchPost
#guard_axioms DispParts.post
#guard_axioms ProverAsm.Contract.Commit.MleEvalPar.MleEvalPre.parts
#guard_axioms ProverAsm.Contract.Commit.MleEvalPar.MleEvalParPre.parts

end ProverX64V3Clmul.Mle.FillTab
