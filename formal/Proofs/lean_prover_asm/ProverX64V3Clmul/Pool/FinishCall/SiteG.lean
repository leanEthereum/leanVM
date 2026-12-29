module

public import ProverX64V3Clmul.Pool.FinishCall.Frame
public import ProverX64V3Clmul.Runtime.EntryLater
public import ProverX64V3Clmul.Trace.Append.Tasks
public import ProverAsm.Runtime.FinishSite
public import ProverAsm.Runtime.ThereOf
public import ProverAsm.Runtime.FirstDispatch

/-!
# A dispatch site of `segments::run`: its values (x86-64)

`segments::run` dispatches at three sites: the segments, and `finish`'s fixups and counts. `SiteG` has what the three name: the frame, the
stack, the runtime's state and the pool, at the memory `d` where the site starts. `RtReach`: from one memory to a later one;
`SiteG.Still`: a byte that only the site's job may write; `SiteG.FixG`: the bytes that a dispatch leaves unstated.
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.Commit.X64 (Scratches)
open ProverX64V3Clmul.Trace.Append (InLive not_own_of_live)

@[expose] public section

/-- **The values at a dispatch site**: `m0` has the memory where the site starts, and the RSP and the stack of `S0` bytes of the call that the
pool's precondition is stated for. `run`'s frame is at `R`, with `S` bytes of stack below it, of which `drain` has `Sd`. The pool: `T`
threads, the `Pool` at `p`, its workers at `wp`, `WORKER_ID` at `cell`, the threads' blocks of thread-local storage `tbs`, `SCRATCH` at
`@DTPOFF` `off`, their lines `lines`; the runtime at `σ`. -/
structure SiteG where
  m0 : MachineData
  S0 : Nat
  R : BitVec 64
  T : Nat
  p : BitVec 64
  wp : BitVec 64
  cell : BitVec 64
  tbs : Nat → BitVec 64
  off : Nat
  lines : Nat → BitVec 64 × Nat
  σ : RtState
  S : Nat
  Sd : Nat

/-- **From one memory of `segments::run` to a later one**, with the runtime's states and the workers' lines there: only the
runtime's bytes may be unmapped, owned or a line's; the live blocks that are no line stay live, and a new one is of the
runtime's bytes; the threads are the same. With two threads or more the pool is between two dispatches again, and its
workers' array has changed only as `CallSince` says. -/
structure RtReach (T : Nat) (p wp : BitVec 64) (σ : RtState) (lines : Nat → BitVec 64 × Nat) (d : DataMem)
    (σ' : RtState) (lines' : Nat → BitVec 64 × Nat) (d' : DataMem) : Prop where
  kept : KeptOff (RtMem σ T lines d) d d'
  own : ∀ q, σ'.own q → RtMem σ T lines d q
  newLines : ∀ i < T, ∀ q, InRange (lineBlock (lines' i)).1 (lineBlock (lines' i)).2 q → RtMem σ T lines d q
  newLive : ∀ b ∈ σ'.live, b ∉ σ.live → ∀ q, InRange b.1 b.2 q → RtMem σ T lines d q
  keep : ∀ b ∈ σ.live, (∀ i < T, b ≠ lineBlock (lines i)) → b ∈ σ'.live
  threads : SameThreads σ σ'
  pool : 2 ≤ T → CallSince T p wp [] σ lines d σ' lines' d' ∧ PoolIdle p wp T d'

namespace SiteG

section
variable (F : SiteG)

/-- The memory where the site starts. -/
abbrev d : DataMem := F.m0.dmem

/-- The workers' scratches. -/
abbrev sc : Scratches := ⟨F.tbs, F.off, F.lines⟩

/-- **The site at a later memory** `d1`, with the runtime at `σ1` and the scratches' lines `l1`. -/
abbrev move (σ1 : RtState) (l1 : Nat → BitVec 64 × Nat) (d1 : DataMem) : SiteG :=
  { F with m0 := { F.m0 with dmem := d1 }, σ := σ1, lines := l1 }

variable [Kraken.Labels]

/-- `IN_TASK`'s address. -/
abbrev it : BitVec 64 := F.tbs 0 + addrOf inTaskDtpoffLabel

/-- **What a dispatch leaves unstated**, from memory `d1`, the runtime at `σ1`, the scratches' lines `l1`: `run`'s stack and
frame, `IN_TASK`, the pool's memory and its threads', the scratches, the runtime's memory and what was unmapped. -/
def FixG (σ1 : RtState) (l1 : Nat → BitVec 64 × Nat) (d1 : DataMem) (q : BitVec 64) : Prop :=
  stk F.R F.S q ∨ InRange F.it 1 q ∨
    (2 ≤ F.T ∧ (PoolMem F.p F.wp F.T d1 q ∨ LateMem σ1 F.T F.tbs q)) ∨ ScratchFree σ1 F.T F.tbs F.off l1 d1 q

/-- **A byte that only a dispatch's job may write**, and that no part of the dispatch maps or unmaps: data memory at the site's start, not
the runtime's, no GOT slot's, in no scratch, off the stack and the frame, `IN_TASK`, the pool's memory and its
threads'. -/
structure Still (q : BitVec 64) : Prop where
  m : (F.d.get? q).isSome
  off : OffRt F.σ F.T F.tbs F.off F.lines q
  stk : ¬ stk F.R F.S q
  it : ¬ InRange F.it 1 q
  pool : 2 ≤ F.T → ¬ PoolMem F.p F.wp F.T F.d q ∧ ¬ LateMem F.σ F.T F.tbs q

end

end SiteG

end

public section

theorem callSince_mono {T : Nat} {p wp : BitVec 64} {σ σ' : RtState} {l l' : Nat → BitVec 64 × Nat} {d d' : DataMem}
    {rs : List (BitVec 64 × Nat)} (h : CallSince T p wp [] σ l d σ' l' d') : CallSince T p wp rs σ l d σ' l' d' := by
  have hl : ∀ {q}, Loose σ T l [] d q → Loose σ T l rs d q := fun h ↦
    h.elim .inl fun ⟨r, hr, _⟩ ↦ absurd hr List.not_mem_nil
  exact ⟨h.kept.mono fun _ ↦ hl, fun q hq ↦ hl (h.own q hq), fun w hw q hq ↦ hl (h.lines w hw q hq), h.threads, h.workers,
    h.started⟩

/-- A scratch survives where its cell's bytes are the same and its lines stay mapped. -/
theorem scratchAt_keep {d d' : DataMem} {cell : BitVec 64} {line : BitVec 64 × Nat} (h : ScratchAt d cell line)
    (hc : ∀ q, InRange cell scratchCellBytes q → d'.get? q = d.get? q)
    (hl : ∀ q, InRange (lineBlock line).1 (lineBlock line).2 q → (d'.get? q).isSome) : ScratchAt d' cell line := by
  refine h.of_inScratch (R := fun q ↦ d'.get? q ≠ d.get? q) (fun q hq hm ↦ ?_)
    (fun q hq ↦ Classical.not_not.mp hq) fun i hi _ hne ↦ hne (hc _ (inRange_add (by decide) hi))
  rcases hq with hq | hq
  · rw [hc q hq]; exact hm
  · exact hl q hq

/-! ## The runtime's memory -/

section
variable {T : Nat} {p wp : BitVec 64} {σ σ' σ'' : RtState} {l l' l'' : Nat → BitVec 64 × Nat} {d d' d'' : DataMem}

theorem inRange_first {b : BitVec 64 × Nat} (h : 0 < b.2) : InRange b.1 b.2 b.1 := by
  show (b.1 - b.1).toNat < b.2
  simpa [BitVec.sub_self] using h

/-- Two live blocks with a common byte are one. -/
theorem live_eq (h : LiveApart σ d) {b b' : BitVec 64 × Nat} (hb : b ∈ σ.live) (hb' : b' ∈ σ.live) {q : BitVec 64}
    (h1 : InRange b.1 b.2 q) (h2 : InRange b'.1 b'.2 q) : b = b' := by
  refine Classical.byContradiction fun hne ↦ ?_
  have n1 := (h.2.2 b hb).2.1
  have n2 := (h.2.2 b' hb').2.1
  rcases pairwise_mem' h.2.1 hb hb' hne with ha | ha
  · exact not_inRange_of_apart ha n1 n2 h2 h1
  · exact not_inRange_of_apart ha n2 n1 h1 h2

theorem linePos {b : BitVec 64 × Nat} {q : BitVec 64} (h : InRange (lineBlock b).1 (lineBlock b).2 q) : 0 < b.2 :=
  Nat.pos_of_ne_zero fun h0 ↦ by simp [InRange, lineBlock, h0] at h

theorem mapped_of_not_rtMem {q : BitVec 64} (h : ¬ RtMem σ T l d q) : (d.get? q).isSome := by
  cases e : d.get? q with
  | some _ => rfl
  | none => exact absurd (.inr (.inl (by rw [e]; rfl))) h

theorem live_mapped (h : LiveApart σ d) {b : BitVec 64 × Nat} (hb : b ∈ σ.live) {q : BitVec 64}
    (hq : InRange b.1 b.2 q) : (d.get? q).isSome := by
  have := (h.2.2 b hb).1 _ hq
  rwa [addr_of_sub'] at this

theorem RtReach.rtMem (h : RtReach T p wp σ l d σ' l' d') {q : BitVec 64} (hq : RtMem σ' T l' d' q) :
    RtMem σ T l d q := by
  rcases hq with ho | hu | ⟨i, hi, hl⟩
  · exact h.own q ho
  · refine Classical.byContradiction fun hn ↦ ?_
    have := h.kept q hn (mapped_of_not_rtMem hn)
    rw [Option.isNone_iff_eq_none.mp hu] at this
    exact absurd this (by simp)
  · exact h.newLines i hi q hl

variable [Kraken.Labels] {tbs : Nat → BitVec 64} {off : Nat}

theorem offRt_not_rtMem {q : BitVec 64} (h : OffRt σ T tbs off l q) (hm : (d.get? q).isSome) : ¬ RtMem σ T l d q := by
  rintro (ho | hu | ⟨i, hi, hl⟩)
  · exact h.1 ho
  · rw [Option.isNone_iff_eq_none.mp hu] at hm
    exact absurd hm (by simp)
  · exact h.2.2 i hi (.inr hl)

/-- A mapped byte that is neither the runtime's nor in a live block is not of the runtime's memory: the lines are live. -/
theorem free_not_rtMem (ht : TlsScratch σ T tbs off l d) {q : BitVec 64} (hm : (d.get? q).isSome) (ho : ¬ σ.own q)
    (hl : ¬ InLive σ q) : ¬ RtMem σ T l d q := by
  rintro (h | h | ⟨i, hi, h⟩)
  · exact ho h
  · rw [Option.isNone_iff_eq_none.mp h] at hm
    exact absurd hm (by simp)
  · exact hl ⟨_, (ht i hi).2.1 (linePos h), h⟩

/-- A live block that is no line holds no byte of the runtime's memory. -/
theorem live_not_rtMem (hla : LiveApart σ d) (ht : TlsScratch σ T tbs off l d) {b : BitVec 64 × Nat}
    (hb : b ∈ σ.live) (hn : ∀ i < T, b ≠ lineBlock (l i)) {q : BitVec 64} (hq : InRange b.1 b.2 q) :
    ¬ RtMem σ T l d q := by
  rintro (h | h | ⟨i, hi, h⟩)
  · exact not_own_of_live hla hb hq h
  · have := live_mapped hla hb hq
    rw [Option.isNone_iff_eq_none.mp h] at this
    exact absurd this (by simp)
  · exact hn i hi (live_eq hla hb ((ht i hi).2.1 (linePos h)) hq h)

omit [Kraken.Labels] in
/-- A byte of a worker's scratch is one of the scratches' regions. -/
theorem inScratch_regions {sc : ProverAsm.Statement.Commit.X64.Scratches} {i : Nat} (hi : i < T) {q : BitVec 64}
    (h : InScratch (scratchCell (sc.tbs i) sc.off) (sc.lines i) q) :
    ProverAsm.Statement.Commit.X64.InRegions (sc.regions T) q := by
  rcases h with h | h
  · exact ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_self⟩, h⟩
  · exact ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, h⟩

/-- **Two stretches, one after the other.** -/
theorem RtReach.trans (h1 : RtReach T p wp σ l d σ' l' d') (h2 : RtReach T p wp σ' l' d' σ'' l'' d'')
    (hla : LiveApart σ d) (ht : TlsScratch σ T tbs off l d) : RtReach T p wp σ l d σ'' l'' d'' where
  kept q hn hm := h2.kept q (fun h ↦ hn (h1.rtMem h)) (h1.kept q hn hm)
  own q hq := h1.rtMem (h2.own q hq)
  newLines i hi q hq := h1.rtMem (h2.newLines i hi q hq)
  newLive b hb hn q hq := by
    by_cases hb' : b ∈ σ'.live
    · exact h1.newLive b hb' hn q hq
    · exact h1.rtMem (h2.newLive b hb hb' q hq)
  keep b hb hnl := by
    refine h2.keep b (h1.keep b hb hnl) fun i hi e ↦ ?_
    have hpos : 0 < b.2 := (hla.2.2 b hb).2.2.2.2.1
    exact live_not_rtMem hla ht hb hnl (inRange_first hpos) (h1.newLines i hi _ (by rw [← e]; exact inRange_first hpos))
  threads := h1.threads.trans h2.threads
  pool hT := ⟨(h1.pool hT).1.trans (h2.pool hT).1, (h2.pool hT).2⟩

end

namespace SiteG

variable [Kraken.Labels] {F : SiteG} {σ1 : RtState} {l1 : Nat → BitVec 64 × Nat} {m1 : DataMem}

theorem Still.notRt {q : BitVec 64} (h : F.Still q) : ¬ RtMem F.σ F.T F.lines F.d q := offRt_not_rtMem h.off h.m

/-- A `Still` byte is off what a pass leaves unstated, from a memory whose runtime's bytes and pool's are `L567`'s. -/
theorem Still.not_fixG {q : BitVec 64} (h : F.Still q) (hr : RtMem σ1 F.T l1 m1 q → RtMem F.σ F.T F.lines F.d q)
    (hp : 2 ≤ F.T → PoolMem F.p F.wp F.T m1 q → PoolMem F.p F.wp F.T F.d q ∨ LateMem F.σ F.T F.tbs q)
    (hl : LateMem σ1 F.T F.tbs q → LateMem F.σ F.T F.tbs q) : ¬ F.FixG σ1 l1 m1 q := by
  rintro (h' | h' | ⟨hT, h' | h'⟩ | ⟨i, hi, h' | h'⟩ | h' | h')
  · exact h.stk h'
  · exact h.it h'
  · exact (hp hT h').elim (h.pool hT).1 (h.pool hT).2
  · exact (h.pool hT).2 (hl h')
  · exact h.off.2.2 i hi (.inl h')
  · exact h.notRt (hr (.inr (.inr ⟨i, hi, h'⟩)))
  · exact h.notRt (hr (.inl h'))
  · exact h.notRt (hr (.inr (.inl h')))

end SiteG

end

end ProverX64V3Clmul.Pool.FinishCall
