module

public import ProverX64V3Clmul.Ntt.ReplicateFn.Job
public import ProverX64V3Clmul.Runtime.Publish
public import ProverX64V3Clmul.Runtime.Join
public import ProverAsm.Runtime.DispatchRt
public import ProverAsm.Runtime.Fragment
public import ProverAsm.Runtime.FirstDispatch

/-!
# `source::replicate`'s run: its parameters and what holds along it (x86-64)

`RX` bundles a call's parameters: the stack `S`, the runtime at `σ`, the pool (`T` threads at `pool`, its
workers at `wp`, the dispatcher's `WORKER_ID` at `cell`), the workers' scratches `sc`, the window's shape and
the message's words, and the entry `m0`. From them: the frame (`fb`, the `176` bytes below the entry's RSP and
the return address), the window (`w`, `winB` bytes), the message (`msgA`, in place or held apart), `IN_TASK`
(`it`), the closure's captures in the frame (`cap`, `env`) and the message's bytes (`B`).

`Chg` is what the run may change: the stack below the entry, `IN_TASK`, the window, the runtime's memory, what
was unmapped, the pool's memory and the scratches' lines. `RInv` is what holds of memory `d` with the runtime at
`σc` and the scratches holding `lc`, from the entry to the return: memory agrees with the entry's off `Chg`, and
the runtime is as a call that dispatches leaves it (`DispatchRt`'s clauses). `RInv.writes` carries it across
writes to the stack, `IN_TASK`, the window and the pool's memory; `RInv.rtPost` across `__tls_get_addr`.
-/

namespace ProverX64V3Clmul.Ntt.ReplicateFn

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.TransformJobs ProverX64V3Clmul.Runtime LeanVM.Parameters
open ProverX64V3Clmul.Ntt.Replicate (Capture)

@[expose] public section

/-- **A call of `replicate`**: `S` bytes of stack, the runtime at `σ`, `T` threads, the pool at `pool` with
its workers at `wp`, the dispatcher's `WORKER_ID` at `cell`, the workers' scratches `sc`, the window of `held`
rows of `numNtts` words, the message of `msgRows` rows (`msgW` its words when held apart), the entry `m0`. -/
structure RX where
  S : Nat
  σ : RtState
  T : Nat
  pool : BitVec 64
  wp : BitVec 64
  cell : BitVec 64
  sc : Scratches
  numNtts : Nat
  held : Nat
  msgRows : Nat
  msgW : List K
  m0 : MachineData

namespace RX

variable (X : RX)

/-- The frame: `176` bytes below the entry's RSP (the six pushes, `120` bytes of locals, the calls' return
slot), then the return address. -/
def fb : BitVec 64 := rspOf X.m0 - BitVec.ofNat 64 176

/-- The window's base. -/
def w : BitVec 64 := reg X.m0 .rdi

/-- The window's bytes. -/
def winB : Nat := 8 * (X.held * X.numNtts)

/-- Whether the message is the window's first replica (RDX `0`). -/
def inPlace : Bool := decide (reg X.m0 .rdx = 0)

/-- The message's address: the window's base in place, else RDX. -/
def msgA : BitVec 64 := if reg X.m0 .rdx = 0 then reg X.m0 .rdi else reg X.m0 .rdx

/-- The replicas, `held / msgRows`. -/
def R : Nat := X.held / X.msgRows

/-- The message's words, `msgRows · numNtts`. -/
def L : Nat := X.msgRows * X.numNtts

/-- **The closure's captures in the frame**: the closure at `fb + 88`, its five words the addresses of
`replicas` (`fb + 64`), `in_place` (`fb + 23`), `msg_len` (`fb + 56`), the window's base (`fb + 72`) and
the message's address (`fb + 80`). -/
def cap : Capture where
  cl := X.fb + BitVec.ofNat 64 88
  pR := X.fb + BitVec.ofNat 64 64
  pI := X.fb + BitVec.ofNat 64 23
  pL := X.fb + BitVec.ofNat 64 56
  pD := X.fb + BitVec.ofNat 64 72
  pM := X.fb + BitVec.ofNat 64 80
  replicas := X.R
  inPlace := X.inPlace
  msgLen := X.L
  dst := X.w
  msg := X.msgA

/-- The job's environment: the frame's word at `fb + 48`, the closure's address. -/
def env : BitVec 64 := X.fb + BitVec.ofNat 64 48

/-- The message's bytes at the entry. -/
def B : Nat → UInt8 := msgBytes X.m0.dmem X.msgA

section
variable [Kraken.Labels]

/-- The dispatcher's `IN_TASK`. -/
def it : BitVec 64 := X.sc.tbs 0 + addrOf inTaskDtpoffLabel

/-- A byte of the scratches' lines at the entry. -/
def Lines (q : BitVec 64) : Prop :=
  ∃ i < X.T, InRange (lineBlock (X.sc.lines i)).1 (lineBlock (X.sc.lines i)).2 q

/-- What the run itself writes: the stack, `IN_TASK`, the window, the pool's memory (with two threads). -/
def Wr (q : BitVec 64) : Prop :=
  scratch X.m0 X.S q ∨ q = X.it ∨ InRange X.w X.winB q ∨ (2 ≤ X.T ∧ PoolMem X.pool X.wp X.T X.m0.dmem q)

/-- **What the run may change**: what it writes (`Wr`), the runtime's memory, what was unmapped, the
scratches' lines. -/
def Chg (q : BitVec 64) : Prop :=
  X.Wr q ∨ X.σ.own q ∨ (X.m0.dmem.get? q).isNone ∨ X.Lines q

/-- **`replicate`'s precondition** for these parameters. -/
def Pre (rt : Runtime) : Prop :=
  ReplicateFnPre rt X.S X.σ X.T X.pool X.wp X.cell X.sc X.numNtts X.held X.msgRows X.msgW X.m0

/-- The regions `replicate` writes and reads. -/
def rs : List (BitVec 64 × Nat) := replRegions X.m0 X.numNtts X.held X.msgW (X.sc.tbs 0)

end

end RX

/-- `replicate`'s read-only regions: the job's vtable. -/
def replRo [Kraken.Labels] : List (BitVec 64 × Nat) := vtableRegions (dispatchVtables replicateVtables)

/-! ## The precondition's parts -/

section
variable [Kraken.Labels] {rt : Runtime} {X : RX}

namespace RX.Pre

theorem df (h : X.Pre rt) : X.m0.df = false := h.1
theorem rsp16 (h : X.Pre rt) : (rspOf X.m0).toNat % 16 = 8 := h.2.1
theorem rtPre (h : X.Pre rt) : RtPre rt X.S X.σ X.m0 := h.2.2.1
theorem ready (h : X.Pre rt) : PoolReady X.σ X.T X.pool X.wp X.cell X.sc X.m0.dmem := h.2.2.2.1
theorem rsi (h : X.Pre rt) : (reg X.m0 .rsi).toNat = X.held * X.numNtts := h.2.2.2.2.1
theorem rcx (h : X.Pre rt) : (reg X.m0 .rcx).toNat = X.msgRows * X.numNtts := h.2.2.2.2.2.1
theorem nPos (h : X.Pre rt) : 0 < X.numNtts := h.2.2.2.2.2.2.1
theorem mPos (h : X.Pre rt) : 0 < X.msgRows := h.2.2.2.2.2.2.2.1
theorem dvd (h : X.Pre rt) : X.msgRows ∣ X.held := h.2.2.2.2.2.2.2.2.1
theorem winMapped (h : X.Pre rt) : Mapped X.m0.dmem X.w X.winB := h.2.2.2.2.2.2.2.2.2.1
theorem winNw (h : X.Pre rt) : NoWrap X.w X.winB := h.2.2.2.2.2.2.2.2.2.2.1
theorem msg (h : X.Pre rt) : reg X.m0 .rdx ≠ 0 →
    KsAt X.m0.dmem (reg X.m0 .rdx) X.msgW ∧ X.msgW.length = X.msgRows * X.numNtts :=
  h.2.2.2.2.2.2.2.2.2.2.2.1
theorem vt (h : X.Pre rt) : VtablesAt X.m0.dmem replicateVtables := h.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem rodata (h : X.Pre rt) : RodataSafe X.σ X.pool X.wp X.T X.m0.dmem
    (replRo ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ [(TranscriptTier.panicCountAddr, 8)]) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem regions (h : X.Pre rt) : Regions X.σ X.m0 X.S (X.rs ++ replRo) := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem scratchPre (h : X.Pre rt) : ScratchPre X.T X.sc (X.rs ++ replRo) := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem panicFree (h : X.Pre rt) : PanicFree X.S (X.rs ++ replRo ++ X.sc.regions X.T) X.m0 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem shared (h : X.Pre rt) : SharedApart X.σ X.S X.pool X.wp X.T X.cell X.sc (X.rs ++ replRo) X.m0 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem offStack (h : X.Pre rt) : ∀ r ∈ X.sc.regions X.T, OffStack X.m0 X.S r.1 r.2 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem tlsMapped (h : X.Pre rt) : Mapped X.m0.dmem (addrOf inTaskTlsIndexLabel) 16 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem tlsWord (h : X.Pre rt) : WordAt X.m0.dmem (addrOf inTaskTlsIndexLabel + 8#64) 8 0 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem inTask (h : X.Pre rt) : WordAt X.m0.dmem X.it 1 0 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem poolPre (h : X.Pre rt) : PoolPre X.pool X.wp X.T X.it X.cell X.σ X.m0.dmem := h.ready.2.1
theorem poolAt (h : X.Pre rt) : PoolAt X.pool X.wp X.T X.m0.dmem := h.poolPre.pool
theorem tlsScratch (h : X.Pre rt) : TlsScratch X.σ X.T X.sc.tbs X.sc.off X.sc.lines X.m0.dmem := h.ready.2.2.2.1
theorem stackOk (h : X.Pre rt) : StackOk X.m0 X.S := h.rtPre.1

/-! ### The regions -/

theorem win_mem : winRegion X.w X.numNtts X.held ∈ X.rs ++ replRo := by
  simp [RX.rs, replRegions, RX.w]

theorem it_mem : (X.it, 1) ∈ X.rs ++ replRo := by
  simp [RX.rs, replRegions, RX.it]

theorem tls_mem : (addrOf inTaskTlsIndexLabel, 16) ∈ X.rs ++ replRo := by
  simp [RX.rs, replRegions, tlsIndexRegions]

theorem msg_mem (hd : reg X.m0 .rdx ≠ 0) : (reg X.m0 .rdx, 8 * X.msgW.length) ∈ X.rs ++ replRo := by
  unfold RX.rs replRegions
  rw [ite_eq_right hd]
  simp

theorem vt_mem : (addrOf replicateVtableLabel, vtableCall + 8) ∈ X.rs ++ replRo := by
  simp [replRo, vtableRegions, dispatchVtables, replicateVtables]

theorem vt_mem_ro : (addrOf replicateVtableLabel, vtableCall + 8) ∈
    replRo ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ [(TranscriptTier.panicCountAddr, 8)] := by
  simp [replRo, vtableRegions, dispatchVtables, replicateVtables]

theorem tls_mem_ro : (addrOf inTaskTlsIndexLabel, 16) ∈
    replRo ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ [(TranscriptTier.panicCountAddr, 8)] := by
  simp [tlsIndexRegions]

omit [Kraken.Labels] in
/-- A byte of a mapped run is mapped. -/
theorem mapped_at {d : DataMem} {a q : BitVec 64} {n : Nat} (hm : Mapped d a n) (hq : InRange a n q) :
    (d.get? q).isSome := by
  have := hm _ hq
  rwa [eq_add_off] at this

/-- A region's byte: off the stack, not the runtime's, off the GOT. -/
theorem region_byte (h : X.Pre rt) {r : BitVec 64 × Nat} (hr : r ∈ X.rs ++ replRo) {q : BitVec 64}
    (hq : InRange r.1 r.2 q) : ¬ scratchRet X.m0 X.S q ∧ ¬ X.σ.own q ∧ GotApart q 1 := by
  obtain ⟨ho, hown, hg⟩ := h.regions.1 r hr
  refine ⟨Fragment.not_scratchRet_of_offStack h.stackOk ho hq, ?_, GotApart.mono hg fun p hp ↦ by
    rw [ProverX64V3Clmul.Runtime.eq_of_inRange_one hp]; exact hq⟩
  rw [← eq_add_off (a := r.1) (q := q)]
  exact hown _ hq

/-- Two distinct regions share no byte. -/
theorem region_apart (h : X.Pre rt) {r r' : BitVec 64 × Nat} (hr : r ∈ X.rs ++ replRo) (hr' : r' ∈ X.rs ++ replRo)
    (hne : r ≠ r') {q : BitVec 64} (hq : InRange r.1 r.2 q) (hq' : InRange r'.1 r'.2 q) : False :=
  not_both_of_apart (pairwise_of_mem (fun _ _ h ↦ by unfold Apart at *; omega) h.regions.2 hr hr' hne)
    (h.regions.1 r hr).1.1 (h.regions.1 r' hr').1.1 hq hq'

/-- A region's byte is in no scratch. -/
theorem region_sc (h : X.Pre rt) {r s : BitVec 64 × Nat} (hr : r ∈ X.rs ++ replRo) (hs : s ∈ X.sc.regions X.T)
    {q : BitVec 64} (hq : InRange r.1 r.2 q) (hqs : InRange s.1 s.2 q) : False :=
  h.scratchPre q ⟨s, hs, hqs⟩ ⟨r, hr, hq⟩

/-- A byte a dispatch reads is off the stack, not the runtime's, off the GOT, in no scratch or region. -/
theorem reads (h : X.Pre rt) {q : BitVec 64} (hq : DispatchReads X.pool X.wp X.T X.cell X.m0.dmem q) :
    ¬ scratchRet X.m0 X.S q ∧ ¬ X.σ.own q ∧ GotApart q 1 ∧ ¬ InRegions (X.sc.regions X.T ++ (X.rs ++ replRo)) q :=
  h.shared.2.2.2 q hq

omit [Kraken.Labels] in
theorem cell_mem {i : Nat} (hi : i < X.T) :
    (scratchCell (X.sc.tbs i) X.sc.off, scratchCellBytes) ∈ X.sc.regions X.T :=
  List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩

omit [Kraken.Labels] in
theorem line_mem {i : Nat} (hi : i < X.T) : lineBlock (X.sc.lines i) ∈ X.sc.regions X.T :=
  List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_of_mem _ List.mem_cons_self⟩

/-- A scratch's byte is off the stack. -/
theorem sc_stack (h : X.Pre rt) {s : BitVec 64 × Nat} (hs : s ∈ X.sc.regions X.T) {q : BitVec 64}
    (hq : InRange s.1 s.2 q) : ¬ scratchRet X.m0 X.S q :=
  Fragment.not_scratchRet_of_offStack h.stackOk (h.offStack s hs) hq

/-- **What the run writes is mapped, not the runtime's, off the GOT and in no scratch.** -/
theorem wr_byte (h : X.Pre rt) {q : BitVec 64} (hq : X.Wr q) :
    (X.m0.dmem.get? q).isSome ∧ ¬ X.σ.own q ∧ GotApart q 1 ∧ ∀ s ∈ X.sc.regions X.T, ¬ InRange s.1 s.2 q := by
  rcases hq with hq | hq | hq | ⟨hT, hq⟩
  · have hr := Trace.scratchRet_of_scratch hq
    refine ⟨mapped_at h.stackOk.2.2 hr, h.rtPre.2.2.2.1 q hr, fun l hl i hi hin ↦ ?_,
      fun s hs hqs ↦ h.sc_stack hs hqs hr⟩
    rw [← ProverX64V3Clmul.Runtime.eq_of_inRange_one hin] at hr
    exact h.rtPre.2.2.2.2.2 l hl i hi hr
  · subst hq
    have hin : InRange X.it 1 X.it := by simp [InRange]
    obtain ⟨-, ho, hg⟩ := h.region_byte it_mem hin
    have := h.inTask.1 0 (by decide)
    rw [BitVec.add_zero] at this
    exact ⟨this, ho, hg, fun s hs hqs ↦ h.region_sc it_mem hs hin hqs⟩
  · obtain ⟨-, ho, hg⟩ := h.region_byte win_mem hq
    exact ⟨mapped_at h.winMapped hq, ho, hg, fun s hs hqs ↦ h.region_sc win_mem hs hq hqs⟩
  · obtain ⟨-, ho, hg, hn⟩ := h.reads (.inl hq)
    exact ⟨h.poolAt.2.2.2.2.2.2.2.2.2.2.2.1 q hq, ho, hg,
      fun s hs hqs ↦ hn ⟨s, List.mem_append_left _ hs, hqs⟩⟩

omit [Kraken.Labels] in
/-- A byte of an entry's line is a scratch's. -/
theorem lines_sc {q : BitVec 64} (hq : X.Lines q) : ∃ s ∈ X.sc.regions X.T, InRange s.1 s.2 q :=
  let ⟨_, hi, hl⟩ := hq
  ⟨_, line_mem hi, hl⟩

end RX.Pre

/-! ## The invariant -/

/-- **What holds along the run** of memory `d`, the runtime at `σc`, the scratches holding `lc`: memory kept
mapped and the entry's off `Chg`; the runtime's state (`RtAt`); every block live at the entry but the old lines
still live; the runtime owns only what it owned, what was unmapped and the old lines; the scratches in place
with `lc`, their lines and the blocks newly live made of the memory the runtime could change at the entry
(`RtMem`); every block newly live, or an old line still live, a new line (`NewLiveIn`). -/
structure RInv (rt : Runtime) (X : RX) (σc : RtState) (lc : Nat → BitVec 64 × Nat) (d : DataMem) :
    Prop where
  kept : Kept X.m0.dmem d
  same : ∀ q, ¬ X.Chg q → d.get? q = X.m0.dmem.get? q
  rtAt : RtAt rt σc d
  live : ∀ b ∈ X.σ.live, b ∉ X.sc.blocks X.T → b ∈ σc.live
  own : ∀ q, σc.own q → X.σ.own q ∨ (X.m0.dmem.get? q).isNone ∨ X.Lines q
  tls : TlsScratch σc X.T X.sc.tbs X.sc.off lc d
  newLines : ∀ i < X.T, ∀ q, InRange (lineBlock (lc i)).1 (lineBlock (lc i)).2 q →
    RtMem X.σ X.T X.sc.lines X.m0.dmem q
  newLive : ∀ b ∈ σc.live, b ∉ X.σ.live → ∀ q, InRange b.1 b.2 q → RtMem X.σ X.T X.sc.lines X.m0.dmem q
  newIn : NewLiveIn X.σ σc X.T X.sc.lines lc []

namespace RInv

variable {σc : RtState} {lc : Nat → BitVec 64 × Nat} {d d' : DataMem}

/-- At the entry. -/
theorem start (h : X.Pre rt) : RInv rt X X.σ X.sc.lines X.m0.dmem where
  kept := fun _ h ↦ h
  same := fun _ _ ↦ rfl
  rtAt := ⟨h.rtPre.2.1, h.rtPre.2.2.1, h.rtPre.2.2.2.2.1⟩
  live := fun _ hb _ ↦ hb
  own := fun _ h ↦ .inl h
  tls := h.tlsScratch
  newLines := fun i hi _ hq ↦ .inr (.inr ⟨i, hi, hq⟩)
  newLive := fun _ hb hn ↦ absurd hb hn
  newIn := fun _ _ hc ↦ .inr (hc.resolve_left (fun hn ↦ hn ‹_›))

/-- A byte of the memory the runtime could change at the entry is no byte the run writes. -/
theorem rtMem_not_wr (h : X.Pre rt) {q : BitVec 64} (hm : RtMem X.σ X.T X.sc.lines X.m0.dmem q) : ¬ X.Wr q :=
  fun hw ↦ by
    obtain ⟨hmap, hown, -, hsc⟩ := h.wr_byte hw
    rcases hm with ho | hu | ⟨i, hi, hl⟩
    · exact hown ho
    · rw [Option.isNone_iff_eq_none] at hu; rw [hu] at hmap; cases hmap
    · exact hsc _ (RX.Pre.line_mem hi) hl

/-- **Across the run's own writes**: memory kept mapped and changed only where the run writes (`Wr`). -/
theorem writes (h : X.Pre rt) (hi : RInv rt X σc lc d) (hk : Kept d d')
    (hs : SameOutside d d' X.Wr) : RInv rt X σc lc d' := by
  have hnown : ∀ q, X.Wr q → ¬ σc.own q := fun q hq ho ↦ by
    obtain ⟨hmap, hown, -, hsc⟩ := h.wr_byte hq
    rcases hi.own q ho with ho | hu | hl
    · exact hown ho
    · rw [Option.isNone_iff_eq_none] at hu; rw [hu] at hmap; cases hmap
    · obtain ⟨s, hs', hqs⟩ := RX.Pre.lines_sc hl
      exact hsc s hs' hqs
  have hcell : ∀ i < X.T, ∀ q, InRange (scratchCell (X.sc.tbs i) X.sc.off) scratchCellBytes q → ¬ X.Wr q :=
    fun i hi' q hq hw ↦ (h.wr_byte hw).2.2.2 _ (RX.Pre.cell_mem hi') hq
  refine { hi with
    kept := fun q hq ↦ hk q (hi.kept q hq)
    same := fun q hq ↦ (hs q fun hw ↦ hq (.inl hw)).trans (hi.same q hq)
    rtAt := RtAt.of_same hi.rtAt hk hs hnown fun l hl j hj hw ↦ (h.wr_byte hw).2.2.1 l hl j hj (by simp [InRange])
    tls := fun i hi' ↦
      ⟨(hi.tls i hi').1.of_sameOutside hk hs fun j hj _ ↦ hcell i hi' _ (ProverX64V3Clmul.Runtime.inRange_add (by decide) hj),
        (hi.tls i hi').2.1, (hi.tls i hi').2.2.1, (hi.tls i hi').2.2.2⟩ }

end RInv

end

end

end ProverX64V3Clmul.Ntt.ReplicateFn
