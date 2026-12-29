module

public import ProverAsm.Runtime.DispatchRt
public import ProverAsm.Runtime.FirstDispatch
public import ProverAsm.Runtime.Ranges
import ProverAsm.Heavy

/-!
# The pool ready after its setup

`poolReady_of_init`: a relation between two states of memory. `m` is a state before `POOL`'s setup and `m'` a state after it.

- `ColdPool`: the facts of `m`: the number of threads, `WORKER_ID` at `0`, the dispatcher's `SCRATCH`, and where the program's
  own bytes lie.
- `PoolSetUp`: the facts of `m'`: the clauses of `PoolInitSpec`'s postcondition that the proof reads.
- The conclusion: `PoolReady` at `m'`, for the `Pool` and the workers that `PoolSetUp` names. Worker `0` keeps its scratch,
  and each other worker has an empty one (`setUpScratches`).

`ColdPool` and `PoolSetUp` are hypotheses. This module does not prove that a run of the prover calls the setup, that `ColdPool`
holds there, or `PoolInitSpec` itself.

`PoolReady` names each worker's record and thread-local words, started or not (`LateOff`, `PoolLive`).
-/

namespace ProverAsm.Runtime

open NativeRustcX64 ProverAsm.Statement.Commit.X64

@[expose] public section

variable [Kraken.Labels]

/-- The bytes that `PoolSetUp` lets the setup write of the program's memory: `POOL`, and std's statics that a spawn writes. -/
def PoolInitWrites (T : Nat) (tb q : BitVec 64) : Prop :=
  InRange (addrOf poolLabel) 16 q ∨ (2 ≤ T ∧ InStatics (spawnStatics tb) q)

/-- **The program's bytes that a pool ready for a dispatch names**, beside `SCRATCH`: the statics that a dispatch
reads, the count of panics, `IN_TASK`, what a worker's start only reads, and the statics that it writes. -/
def PoolProg (tb cell q : BitVec 64) : Prop :=
  DispatchStatics cell q ∨ InRange (addrOf globalPanicCountLabel) 8 q ∨ q = tb + addrOf inTaskDtpoffLabel ∨
    ThreadRo q ∨ ∃ l ∈ startStatics, InRange (addrOf l.1) l.2 q

/-- **The dispatcher at the setup's entry `m`**, with `S` bytes of stack and the runtime at `σ`: `num_threads()` is `T`;
its `WORKER_ID` at `cell` is `0`; its `SCRATCH` holds `line`, apart from the GOT slots;

- `prog`: the program's bytes that the pool names are data memory and none of the runtime's;
- `starts`: the statics that a worker's start writes are none of those that a dispatch reads, not the count of panics,
  not `IN_TASK`, and nothing that a start only reads;
- `keeps`: `TOPOLOGY`, `WORKER_ID` and the scratch are off the setup's stack, and off what the setup writes. -/
structure ColdPool (S : Nat) (σ : RtState) (T : Nat) (tb cell : BitVec 64) (off : Nat) (line : BitVec 64 × Nat)
    (m : MachineData) : Prop where
  topology : TopologyAt T m.dmem
  worker : WordAt m.dmem cell 8 0
  cellAt : cell = tb + addrOf workerIdDtpoffLabel
  cellNoWrap : NoWrap cell 8
  scratch : TlsScratch σ 1 (fun _ ↦ tb) off (fun _ ↦ line) m.dmem
  cells : CellsGot 1 (fun _ ↦ tb) off
  live : LiveApart σ m.dmem
  got : GotSlots σ m.dmem
  prog : ∀ q, PoolProg tb cell q → (m.dmem.get? q).isSome ∧ ¬ σ.own q
  starts : ∀ l ∈ startStatics, ∀ q, InRange (addrOf l.1) l.2 q → ¬ DispatchStatics cell q ∧
    ¬ InRange (addrOf globalPanicCountLabel) 8 q ∧ q ≠ tb + addrOf inTaskDtpoffLabel ∧ ¬ ThreadRo q
  keeps : ∀ q, InRange (addrOf topologyLabel) topoBytes q ∨ InRange cell 8 q ∨ InScratch (scratchCell tb off) line q →
    ¬ ProverAsm.Runtime.scratch m S q ∧ ¬ PoolInitWrites T tb q

/-- **Clauses of `PoolInitSpec`'s postcondition**, for the runtime `σ'` after it, the `Pool` at `p` and the workers' array at `wp`:
those that `poolReady_of_init` reads. -/
structure PoolSetUp (rt : Runtime) (S : Nat) (σ σ' : RtState) (T : Nat) (tb p wp : BitVec 64) (off : Nat)
    (m m' : MachineData) : Prop where
  post : RtPost rt S { σ with tls := σ'.tls, thr := σ'.thr } σ' (PoolInitWrites T tb) m m'
  main : σ'.tls 0 = tb
  keeps : KeepsLive σ σ'
  new : NewFromRt σ σ' m
  pool : PoolAt p wp T m'.dmem
  align : p.toNat % 128 = 0
  closed : ∃ v, entryClosed ≤ v ∧ WordAt m'.dmem (p + BitVec.ofNat 64 poolEntry) 8 v
  fresh : ∀ q, PoolMem p wp T m'.dmem q ∨ (∃ i, 0 < i ∧ i < T ∧ InRange (σ'.thr i) threadBytes q) →
    (σ.own q ∨ (m.dmem.get? q).isNone) ∧ ¬ σ'.own q ∧ ¬ scratchRet m S q
  live : PoolLive σ' p wp T m'.dmem
  workers : WorkersFresh S σ σ' p wp T σ'.tls off m m'
  threads : ∀ i, 0 < i → i < T → σ'.tls i ≠ 0

/-- **The scratches after the setup**: worker `0`'s holds `line` as before, each other worker's is empty. -/
def setUpScratches (σ' : RtState) (off : Nat) (line : BitVec 64 × Nat) : Scratches where
  tbs := σ'.tls
  off := off
  lines i := if i = 0 then line else scratchEmpty

end

public section

variable [Kraken.Labels] {rt : Runtime} {S T : Nat} {σ σ' : RtState} {tb cell p wp : BitVec 64} {off : Nat}
  {line : BitVec 64 × Nat} {m m' : MachineData}

omit [Kraken.Labels] in
/-- A mapped byte that the runtime does not own was not taken from the runtime. -/
theorem not_taken {q : BitVec 64} (hm : (m.dmem.get? q).isSome) (ho : ¬ σ.own q) :
    ¬ (σ.own q ∨ (m.dmem.get? q).isNone) := fun h => h.elim ho (not_none_of_some hm)

/-- **A byte that the setup keeps**: data memory, not the runtime's, off its stack and off what it writes. -/
theorem PoolSetUp.kept (h : PoolSetUp rt S σ σ' T tb p wp off m m') {q : BitVec 64} (hm : (m.dmem.get? q).isSome)
    (ho : ¬ σ.own q) (hs : ¬ ProverAsm.Runtime.scratch m S q) (hw : ¬ PoolInitWrites T tb q) :
    m'.dmem.get? q = m.dmem.get? q :=
  h.post.2.2.2.1 q fun hx => hx.elim ho fun hx => hx.elim hs fun hx => hx.elim hw (not_none_of_some hm)

/-- **What the pool's threads write after the setup** was the runtime's or unmapped before it, or is in one of the
statics of a start. -/
theorem PoolSetUp.late (h : PoolSetUp rt S σ σ' T tb p wp off m m') {q : BitVec 64} (hq : LateMem σ' T σ'.tls q) :
    ((σ.own q ∨ (m.dmem.get? q).isNone) ∧ ((∃ i, 0 < i ∧ i < T ∧ InRange (σ'.thr i) threadBytes q) ∨
      ¬ PoolMem p wp T m'.dmem q)) ∨ ∃ l ∈ startStatics, InRange (addrOf l.1) l.2 q := by
  have word : ∀ i, 0 < i → i < T → ThreadWord σ'.tls i q →
      (σ.own q ∨ (m.dmem.get? q).isNone) ∧ ¬ PoolMem p wp T m'.dmem q := fun i h0 hi hq =>
    ⟨((h.workers i h0 hi).2.2.1 q hq).1, ((h.workers i h0 hi).2.2.1 q hq).2.2.2.2.1⟩
  rcases hq with (⟨i, h0, hi, hq | ⟨l, hl, hq⟩⟩ | hq) | ⟨i, h0, hi, hq⟩
  · exact .inl ⟨(h.fresh q (.inr ⟨i, h0, hi, hq⟩)).1, .inl ⟨i, h0, hi, hq⟩⟩
  · exact .inl ((word i h0 hi (.inr ⟨h0, l, hl, hq⟩)).imp_right .inr)
  · exact .inr hq
  · exact .inl ((word i h0 hi (.inl hq)).imp_right .inr)

/-- **The pool's facts after its setup** (`PoolPre`), with two threads or more. -/
theorem PoolSetUp.pre (h : PoolSetUp rt S σ σ' T tb p wp off m m') (hc : ColdPool S σ T tb cell off line m) :
    PoolPre p wp T (tb + addrOf inTaskDtpoffLabel) cell σ' m'.dmem := by
  have hla : LiveApart σ' m'.dmem := h.post.2.2.1
  have hlive := h.live
  have offF : ∀ q, PoolMem p wp T m'.dmem q → ¬ PoolProg tb cell q := fun q hq hx =>
    not_taken (hc.prog q hx).1 (hc.prog q hx).2 (h.fresh q (.inl hq)).1
  have hpw : ((p, poolBytes) : BitVec 64 × Nat) ≠ (wp, workerBytes * T) := fun e ↦ by
    have := (congrArg Prod.snd e : poolBytes = workerBytes * T)
    unfold poolBytes workerBytes at this
    omega
  refine {
    align := h.align
    closed := h.closed
    pool := h.pool
    workers := pairwise_of_mem (fun _ _ h ↦ by unfold Apart at *; omega) hla.2.1 hlive.1 hlive.2.1 hpw
    statics := fun q hq ↦ ⟨fun hs ↦ offF q hq (.inl hs), fun hs ↦ offF q hq (.inr (.inl hs))⟩
    itApart := fun hq ↦ offF _ hq (.inr (.inr (.inl rfl)))
    cellApart := fun i hi hq ↦ offF _ hq (.inl (.inr (.inr (inRange_add hi))))
    own := fun q hq ↦ (h.fresh q (.inl hq)).2.1
    got := fun l hl i hi hq ↦ not_taken ((hc.got.1 l hl).1.1 i hi) ((hc.got.1 l hl).2.2 i hi) (h.fresh _ (.inl hq)).1
    parker := fun i hi ho ↦ ?_ }
  obtain ⟨hb, hbw⟩ := hlive.2.2.1 i hi ho
  have hbp : ((threadOf m'.dmem wp i, threadBytes) : BitVec 64 × Nat) ≠ (p, poolBytes) := fun e ↦
    absurd (show threadBytes = poolBytes from congrArg Prod.snd e) (by decide)
  have hlt : (threadOf m'.dmem wp i).toNat + threadBytes < 2 ^ 64 := (hla.2.2 _ hb).2.2.2.2.2
  refine ⟨?_, fun j hj ↦ ?_⟩
  · unfold NoWrap
    rw [show parkerOf m'.dmem wp i = threadOf m'.dmem wp i + BitVec.ofNat 64 threadParker from rfl, BitVec.toNat_add,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show threadParker < 2 ^ 64 by decide),
      Nat.mod_eq_of_lt (by unfold threadParker threadBytes at *; omega)]
    unfold threadParker threadBytes at *
    omega
  · have hqt : InRange (threadOf m'.dmem wp i) threadBytes (parkerOf m'.dmem wp i + BitVec.ofNat 64 j) :=
      inRange_parker (inRange_add hj)
    exact ⟨fun hqp ↦ live_not_both hla hb hlive.1 hbp hqt hqp, fun hqw ↦ live_not_both hla hb hlive.2.1 hbw hqt hqw⟩

/-- **What the pool's threads write is off what a dispatch reads.** -/
theorem PoolSetUp.lateOff (h : PoolSetUp rt S σ σ' T tb p wp off m m') (hc : ColdPool S σ T tb cell off line m) :
    LateOff σ' p wp T σ'.tls cell := fun h2 q hq => by
  have hla : LiveApart σ' m'.dmem := h.post.2.2.1
  rcases h.late hq with ⟨ht, hp⟩ | ⟨l, hl, hs⟩
  · have hprog : ¬ PoolProg tb cell q := fun hx => not_taken (hc.prog q hx).1 (hc.prog q hx).2 ht
    have hpool : ¬ InRange p poolBytes q ∧ ¬ InRange wp (workerBytes * T) q := by
      rcases hp with ⟨i, h0, hi, hr⟩ | hp
      · obtain ⟨hb, hbw, -⟩ := h.live.2.2.2 i h0 hi
        have hbp : ((σ'.thr i, threadBytes) : BitVec 64 × Nat) ≠ (p, poolBytes) := fun e ↦
          absurd (show threadBytes = poolBytes from congrArg Prod.snd e) (by decide)
        exact ⟨fun hx => live_not_both hla hb h.live.1 hbp hr hx, fun hx => live_not_both hla hb h.live.2.1 hbw hr hx⟩
      · exact ⟨fun hx => hp ⟨h2, .inl hx⟩, fun hx => hp ⟨h2, .inr (.inl hx)⟩⟩
    exact ⟨hpool.1, hpool.2, fun hx => hprog (.inl hx), fun hx => hprog (.inr (.inl hx))⟩
  · have hm := hc.prog q (.inr (.inr (.inr (.inr ⟨l, hl, hs⟩))))
    have hn : ¬ PoolMem p wp T m'.dmem q := fun hx => not_taken hm.1 hm.2 (h.fresh q (.inl hx)).1
    obtain ⟨h1, h3, -⟩ := hc.starts l hl q hs
    exact ⟨fun hx => hn ⟨h2, .inl hx⟩, fun hx => hn ⟨h2, .inr (.inl hx)⟩, h1, h3⟩

/-- The scratches after the setup, in the form of `FirstDispatch.lean`. -/
theorem PoolSetUp.tbs (h : PoolSetUp rt S σ σ' T tb p wp off m m') :
    (fun i ↦ if i = 0 then tb else σ'.tls i) = σ'.tls := funext fun i => by
  by_cases h0 : i = 0
  · rw [ite_eq_left h0, h0, h.main]
  · rw [ite_eq_right h0]

/-- **The workers' scratches after the setup.** -/
theorem PoolSetUp.scratches (h : PoolSetUp rt S σ σ' T tb p wp off m m') (hc : ColdPool S σ T tb cell off line m) :
    TlsScratch σ' T σ'.tls off (setUpScratches σ' off line).lines m'.dmem := by
  obtain ⟨hsc, hsl, -, hcl, -, hword, hlv⟩ := hc.scratch 0 Nat.one_pos
  have cellMap : ∀ q, InRange (scratchCell tb off) scratchCellBytes q → (m.dmem.get? q).isSome := fun q hq => by
    have := hsc.2.2.2.2.2.2.2.2.1 _ hq
    rwa [eq_add_off] at this
  have hfix : ∀ q, InRange (scratchCell tb off) scratchCellBytes q ∨ ThreadWord (fun _ ↦ tb) 0 q →
      (m.dmem.get? q).isSome ∧ ¬ σ.own q := fun q hq => hq.elim (fun hq => ⟨cellMap q hq, (hcl q hq).1⟩)
    fun hq => ⟨(hword q hq).1, (hword q hq).2.1⟩
  have hst := tlsScratch_of_poolInit (tbs := σ'.tls) h.post (fun i _ => (congrFun h.tbs i).symm) h.keeps h.workers
    hsc hsl
    (fun q hq => (hcl q hq).2) (fun q hq => ?_) (fun q hq => ?_) fun q hq b hb hin => ?_
  · rwa [h.tbs] at hst
  · have hk := hc.keeps q (.inr (.inr hq))
    refine ⟨?_, ?_, hk.1, hk.2⟩
    · rcases hq with hq | hq
      · exact cellMap q hq
      · have hpos : 0 < line.2 := Nat.pos_of_ne_zero fun h0 ↦ by simp [InRange, lineBlock, h0] at hq
        have := (hc.live.2.2 _ (hsl hpos)).1 _ hq
        rwa [eq_add_off] at this
    · rcases hq with hq | hq
      · exact (hcl q hq).1
      · have hpos : 0 < line.2 := Nat.pos_of_ne_zero fun h0 ↦ by simp [InRange, lineBlock, h0] at hq
        have := hc.live.1 _ (hsl hpos) _ hq
        rwa [eq_add_off] at this
  · have hw := hword q (.inl hq)
    exact ⟨hw.1, hw.2.1, (hc.keeps q (.inr (.inl (hc.cellAt ▸ hq)))).2, hw.2.2 0 Nat.one_pos⟩
  · have hq : InRange (scratchCell tb off) scratchCellBytes q ∨ ThreadWord (fun _ ↦ tb) 0 q := hq.imp_right .inl
    by_cases ho : b ∈ σ.live
    · exact hlv q hq b ho hin
    · exact not_taken (hfix q hq).1 (hfix q hq).2 (h.new b hb ho q hin)

/-- **The pool is ready after its setup**, from `ColdPool` before it and `PoolSetUp` after it. -/
theorem poolReady_of_init (hc : ColdPool S σ T tb cell off line m)
    (h : PoolSetUp rt S σ σ' T tb p wp off m m') :
    PoolReady σ' T p wp cell (setUpScratches σ' off line) m'.dmem := by
  have hkeep : ∀ q, InRange (addrOf topologyLabel) topoBytes q ∨ InRange cell 8 q →
      m'.dmem.get? q = m.dmem.get? q := fun q hq => by
    have hp := hc.prog q (.inl (hq.imp_right .inr))
    have hk := hc.keeps q (hq.imp_right .inl)
    exact h.kept hp.1 hp.2 hk.1 hk.2
  have main : (setUpScratches σ' off line).tbs 0 = tb := h.main
  have hpl := h.pool
  refine ⟨⟨ProverX64V3Clmul.Runtime.TopologyAt.of_agree hc.topology fun i hi => hkeep _ (.inl (inRange_add hi)),
    fun _ => main.symm ▸ h.pre hc, hc.worker.of_agree fun i hi => hkeep _ (.inr (inRange_add hi)), h.scratches hc,
    main.symm ▸ hc.cellAt, hc.cellNoWrap, fun _ => h.live, fun i hi => ?_, hpl.2.2.2.2.2.2.2.2.2.2.2.2⟩, ?_,
    h.lateOff hc, fun _ => ⟨?_, h.threads, fun q hq => ?_⟩⟩
  · by_cases h8 : i < 8
    · exact hpl.1.1 i h8
    · have := hpl.2.1.1 (i - 8) (by unfold poolStaticBytes at hi; omega)
      rwa [show addrOf poolLabel + 8#64 = addrOf poolLabel + BitVec.ofNat 64 8 from rfl, BitVec.add_assoc,
        ← BitVec.ofNat_add, show 8 + (i - 8) = i by omega] at this
  · have := cellsGot_of_poolInit (hc.cells 0 Nat.one_pos).1 (fun q hq => (hc.cells 0 Nat.one_pos).2 q (.inl hq)) hc.got
      h.workers
    rwa [h.tbs] at this
  · rw [main]
    intro hq
    rcases h.late hq with ⟨ht, -⟩ | ⟨l, hl, hs⟩
    · have hp := hc.prog _ (.inr (.inr (.inl rfl)))
      exact not_taken hp.1 hp.2 ht
    · exact (hc.starts l hl _ hs).2.2.1 rfl
  · have hp := hc.prog q (.inr (.inr (.inr (.inl hq))))
    refine ⟨fun hx => not_taken hp.1 hp.2 (h.fresh q (.inl hx)).1, fun hx => ?_⟩
    rcases h.late hx with ⟨ht, -⟩ | ⟨l, hl, hs⟩
    · exact not_taken hp.1 hp.2 ht
    · exact (hc.starts l hl q hs).2.2.2 hq

end

#guard_axioms poolReady_of_init

end ProverAsm.Runtime
