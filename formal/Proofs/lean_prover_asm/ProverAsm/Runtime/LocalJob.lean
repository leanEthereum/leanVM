module

public import ProverAsm.Runtime.EndState
public import ProverAsm.Runtime.Order

/-! # Jobs whose claims share nothing that one of them writes

`U` says whether the claims use their workers' scratches, `A` that no call of the job unmaps memory. `LocalJob`: claim `c` writes only its own bytes `W c`, its stack, its worker's scratch and the blocks it is handed, and
reads only these and `R c`; no claim on another range touches `W c`. Its code runs in at most `n c` segments, each step
within these bytes (the CONFINED walk), and establishes a fact `Q c bs` of what it wrote and of the blocks `bs` it kept.

`LocalJob.safe` (`SlotJob.lean`, the case without slots): such a job is safe on the machine, and at the END every claim's fact holds and each new live block is a
claim's or a scratch line (`LocalPost`). This is the race-free route as a proved corollary, and it covers claims that keep
the blocks they allocate. -/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

/-- Bytes of worker `w`'s scratch: its cell, and the blocks `tk` it holds. -/
def Scr (tbs : Nat → BitVec 64) (off w : Nat) (tk : List (BitVec 64 × Nat)) (q : BitVec 64) : Prop :=
  InRange (scratchCell (tbs w) off) scratchCellBytes q ∨ InWords tk q

/-- `drain`'s entry with the memory that the machine starts from. -/
abbrev _root_.ProverAsm.Runtime.Disp.ent (D : Disp) : MachineData := { D.m with dmem := D.mem }

/-- **What such a job leaves**, from the entry `e` to the memory `M`: a tiling of the tasks, the blocks `gs c` that each claim kept, every claim's fact of them,
the runtime's step, the new live blocks (the claims' and the scratches' lines), the hole, and memory changed only in the
claims' bytes, the scratches, `X` and the memory blocks come from. Two claims keep no block in common. A job that does
not use its workers' scratches (`¬ U`) leaves the cells and the lines as they were; it can hold and write other blocks. -/
def LocalEnd [Kraken.Labels] (e : MachineData) (X : BitVec 64 → Prop) (D : Disp) (U A : Prop) (W : Claim → BitVec 64 → Prop)
    (Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop) (γ : Ghost) (M : DataMem) : Prop :=
  ∃ (cs : List Claim) (gs : Claim → List (BitVec 64 × Nat)) (lines' : Nat → BitVec 64 × Nat),
    Tiles D.T D.first D.job.tasks cs ∧ (∀ c ∈ cs, Q c (gs c) M ∧
      ∀ b ∈ gs c, b ∈ γ.rt.live ∧ (∀ w < D.T, b ∉ lineTok (lines' w)) ∧ (b ∉ D.σ.live ∨ ∃ w < D.T, b ∈ lineTok (D.lines w))) ∧
    (∀ c ∈ cs, ∀ c' ∈ cs, c ≠ c' → ∀ b ∈ gs c, b ∉ gs c') ∧
    (¬ U → (∀ w < D.T, lines' w = D.lines w) ∧ ∀ w < D.T, ∀ q,
      InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q → M.get? q = e.dmem.get? q) ∧
    RtStep D.rt D.T D.tbs D.off D.σ D.lines γ.rt lines' e { e with dmem := M } ∧
    NewLiveIn D.σ γ.rt D.T D.lines lines' (cs.flatMap gs) ∧ HoleKept e { e with dmem := M } ∧
    KeptOff (RtMem D.σ D.T D.lines e.dmem) e.dmem M ∧ (A → Kept e.dmem M) ∧
    SameOutside e.dmem M (fun q ↦ X q ∨ RtMem D.σ D.T D.lines e.dmem q ∨
      (∃ w < D.T, InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q) ∨ ∃ c ∈ cs, W c q)

/-- `LocalEnd` at the machine's END, and in the real memory without the claims' stacks (`EndMem`). -/
abbrev LocalPost [Kraken.Labels] (D : Disp) := LocalEnd D.ent (fun q ↦ D.Stacks q ∨ D.Ctr q) D
abbrev LocalMid [Kraken.Labels] (D : Disp) :=
  LocalEnd D.m (fun q ↦ scratch D.m (D.S + drainFrame) q ∨ D.Ctr q ∨ Counts (reg D.m .rdi) q) D

/-- **What a `LocalJob` leaves when the site's wait is over**: `LocalEnd`, with the bytes that the pool's threads may write at a late start or while they wait
among those that may have changed, and the entries of the workers' array as `Woken` says. That nothing was unmapped (`A`) does not hold any more: a
worker's start frees blocks. -/
def LocalReal [Kraken.Labels] (D : Disp) (U : Prop) (W : Claim → BitVec 64 → Prop)
    (Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop) (γ : Ghost) (d : DataMem) : Prop :=
  LocalEnd D.m (fun q ↦ scratch D.m (D.S + drainFrame) q ∨ InRange (reg D.m .rdi + BitVec.ofNat 64 poolCounter) 8 q ∨ Counts (reg D.m .rdi) q ∨ LateFree D.σ D.wp D.T D.tbs q) D U False W Q γ d ∧
    Woken D.T D.wp D.σ.thr D.m.dmem d

/-- The footprint of claim `c`. -/
def jWr (D : Disp) (U : Prop) (W : Claim → BitVec 64 → Prop) (c : Claim) (m0 : MachineData) (γ : Ghost) (q : BitVec 64) : Prop :=
  W c q ∨ scratchRet m0 D.S q ∨ (U ∧ InRange (scratchCell (D.tbs c.worker) D.off) scratchCellBytes q) ∨
    ∃ b ∈ γ.tok c.worker, (U ∨ b ∉ lineTok (D.lines c.worker)) ∧ InRange b.1 b.2 q
def jRd (D : Disp) (U : Prop) (R W : Claim → BitVec 64 → Prop) (c : Claim) (m0 : MachineData) (γ : Ghost) (q : BitVec 64) : Prop :=
  R c q ∨ (D.idsOk ∧ InRange (D.idAt c.worker) 8 q) ∨ jWr D U W c m0 γ q

/-- **The end of a segment** of claim `c`, from its boundary `i` at `st` with the ghost state `γ`, the bytes `fr` freed, at
`st'`: the next boundary, and what the segment did: `bs` are the new blocks that it leaves live out of the worker's hands,
which only the last segment may, with the claim's fact `Q`. -/
def SegPost [Kraken.Labels] (D : Disp) (U A : Prop) (W : Claim → BitVec 64 → Prop)
    (Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop) (n : Claim → Nat)
    (B : Claim → MachineData → Nat → List (BitVec 64 × Nat) → MachineState → Prop) (c : Claim) (m0 : MachineData)
    (i : Nat) (γ : Ghost) (st : MachineState) (fr : BitVec 64 → Prop) (st' : MachineState) : Prop :=
  ∃ (γ' : Ghost) (bs : List (BitVec 64 × Nat)),
    B c m0 (i + 1) (γ'.tok c.worker) st' ∧ GhostOk D.rt D.T γ' st'.data.dmem ∧
    GhostStep c.worker γ γ' st.data.dmem st'.data.dmem ∧ (∀ q, fr q → γ'.gone q) ∧
    (¬ U → ∀ b ∈ lineTok (D.lines c.worker), b ∈ γ'.tok c.worker) ∧ (A → Kept st.data.dmem st'.data.dmem) ∧
    (∀ q, γ'.gone q → γ.gone q ∨ InWords (γ.tok c.worker) q) ∧
    (∀ b ∈ γ'.rt.live, b ∉ γ.rt.live ∨ b ∈ γ.tok c.worker → b ∈ bs ∨ b ∈ γ'.tok c.worker) ∧
    (∀ b ∈ bs, b ∈ γ'.rt.live ∧ b ∉ γ'.tok c.worker ∧ (b ∉ γ.rt.live ∨ b ∈ γ.tok c.worker)) ∧
    (∀ p, InHole p → (st.data.dmem.get? p).isNone → (st'.data.dmem.get? p).isNone) ∧
    SameOutside st.data.dmem st'.data.dmem
      (fun q ↦ (jWr D U W c m0 γ q ∧ ¬ D.Id q) ∨ γ.rt.own q ∨ (st.data.dmem.get? q).isNone) ∧
    if i + 1 = n c then Q c bs st'.data.dmem else bs = []

/-- **A job whose claims share nothing that one of them writes**, by the boundaries `B c m0 i tk` of claim `c`, entered
from `m0`, with the blocks `tk` in its worker's hands. -/
structure LocalJob [Host] (D : Disp) (U A : Prop) (R W : Claim → BitVec 64 → Prop)
    (Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop) (n : Claim → Nat)
    (B : Claim → MachineData → Nat → List (BitVec 64 × Nat) → MachineState → Prop) : Prop where
  pos : ∀ c, 0 < n c
  apart : ∀ c c', ClaimOf D.T D.job.tasks c → ClaimOf D.T D.job.tasks c' → RangesApart c c' → ∀ q, W c q →
    ¬ W c' q ∧ ¬ R c' q
  bytes : ∀ c q, ClaimOf D.T D.job.tasks c → R c q ∨ W c q → ¬ D.Local q ∧ (D.mem.get? q).isSome ∧
    ¬ RtMem D.σ D.T D.lines D.mem q ∧ ¬ D.Barred q ∧
    ∀ w < D.T, ¬ InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q
  fixed : ∀ c q, ClaimOf D.T D.job.tasks c → W c q → ¬ D.Fixed q
  frame : ∀ c bs d d', ClaimOf D.T D.job.tasks c → Q c bs d →
    (∀ q, R c q ∨ W c q ∨ InWords bs q → d'.get? q = d.get? q) → Q c bs d'
  start : ∀ c m0 tk, ClaimOf D.T D.job.tasks c →
    ClaimPre D.S D.job D.cell (fun _ ↦ True) (fun _ ↦ False) (fun _ _ ↦ True) c m0 →
    rspOf m0 = D.stk c.worker →
    (D.idsOk → WordAt m0.dmem (D.idAt c.worker) 8 c.worker) →
    (∀ q, R c q ∨ W c q → m0.dmem.get? q = D.mem.get? q) →
    KeptOff (RtMem D.σ D.T D.lines D.mem) D.mem m0.dmem →
    (∃ line, ScratchAt m0.dmem (scratchCell (D.tbs c.worker) D.off) line ∧ tk = lineTok line) →
    B c m0 0 tk ⟨m0, D.job.entry⟩
  stable : ∀ c m0 i tk st M', ClaimOf D.T D.job.tasks c → B c m0 i tk st →
    (∀ b ∈ tk, Mapped M' b.1 b.2) → KeptOff (RtMem D.σ D.T D.lines D.mem) D.mem M' →
    (∀ q, D.Local q ∨ R c q ∨ W c q ∨ Scr D.tbs D.off c.worker tk q → M'.get? q = st.data.dmem.get? q) →
    B c m0 i tk ⟨{ st.data with dmem := M' }, st.pc⟩
  walk : ∀ c m0 i γ st, ClaimOf D.T D.job.tasks c → i < n c → B c m0 i (γ.tok c.worker) st →
    GhostOk D.rt D.T γ st.data.dmem → rspOf m0 = D.stk c.worker →
    (∀ q, (D.mem.get? q).isSome → ¬ RtMem D.σ D.T D.lines D.mem q →
      (st.data.dmem.get? q).isSome ∧ ¬ γ.rt.own q ∧ ¬ γ.gone q) →
    (∀ q, InWords (γ.tok c.worker) q → RtMem D.σ D.T D.lines D.mem q) →
    (∀ b ∈ γ.rt.live, b ∉ D.σ.live → ∀ q, InRange b.1 b.2 q → RtMem D.σ D.T D.lines D.mem q) → SameThreads D.σ γ.rt →
    (¬ U → ∀ b ∈ lineTok (D.lines c.worker), b ∈ γ.tok c.worker) →
    (∀ p, InHole p → (D.mem.get? p).isNone → (st.data.dmem.get? p).isNone) →
    Eventually (RunStepIn Host.exe D.rt (jRd D U R W c m0 γ) (jWr D U W c m0 γ))
      (fun st₁ ↦ D.stop st₁ ∨ SegPost D U A W Q n B c m0 i γ st (fun _ ↦ False) st₁ ∨
        FreeIn (D.rt.at γ.rt) (jRd D U R W c m0 γ) (jWr D U W c m0 γ) st₁ (SegPost D U A W Q n B c m0 i γ st) ∨
        ReallocIn (D.rt.at γ.rt) (jRd D U R W c m0 γ) (jWr D U W c m0 γ) st₁ (SegPost D U A W Q n B c m0 i γ st) ∨
        RtCallIn (D.rt.at γ.rt) (D.tbs c.worker) (jRd D U R W c m0 γ) (jWr D U W c m0 γ) st₁
          (SegPost D U A W Q n B c m0 i γ st fun _ ↦ False)) st
  done : ∀ c m0 tk st, ClaimOf D.T D.job.tasks c → B c m0 (n c) tk st →
    st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
      (∀ g, calleeSaved g = true → st.data.regs.get64 g = m0.regs.get64 g) ∧ st.data.df = false ∧
      ∃ line, ScratchAt st.data.dmem (scratchCell (D.tbs c.worker) D.off) line ∧ tk = lineTok line

namespace LocalJob

/-- The model: each claim counts its segments. -/
def tick (x : DataMem × Nat) : DataMem × Nat := (x.1, x.2 + 1)

/-- What `drain`'s precondition says of the entry (`DrainSpecMachine`), and that the pool's memory and what the pool's code
reads are off `drain`'s stack, the runtime's memory and the scratches. -/
structure EntryOk [Kraken.Labels] (D : Disp) : Prop where
  rt : RtAt D.rt D.σ D.mem
  tls : TlsScratch D.σ D.T D.tbs D.off D.lines D.mem
  loc : ∀ q, D.Local q → OffRt D.σ D.T D.tbs D.off D.lines q ∧ (D.mem.get? q).isSome
  cell : ∀ q, D.Id q → ¬ D.Stacks q
  bar : ∀ q, D.Barred q → ¬ D.Stacks q ∧ ¬ D.Id q ∧
    ¬ RtMem D.σ D.T D.lines D.mem q ∧ ∀ w < D.T, ¬ InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q
  fix : ∀ q, D.Fixed q → ¬ D.Stacks q ∧
    ¬ RtMem D.σ D.T D.lines D.mem q ∧ ∀ w < D.T, ¬ InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q

theorem wordAt_congr {d d' : DataMem} {a : BitVec 64} {n v : Nat} (h : WordAt d a n v)
    (he : ∀ i < n, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : WordAt d' a n v := by
  refine ⟨fun i hi ↦ by rw [he i hi]; exact h.1 i hi, h.2 ▸ ?_⟩
  unfold wordOf
  congr 1
  exact List.map_congr_left fun i hi ↦ by rw [he i (List.mem_range.1 hi)]

theorem inRange_add {a : BitVec 64} {k n i : Nat} (hi : k + i < n) (hn : n ≤ 2 ^ 32) :
    InRange a n (a + BitVec.ofNat 64 k + BitVec.ofNat 64 i) := by
  unfold InRange
  bv_omega

theorem inRange_add0 {a : BitVec 64} {n i : Nat} (hi : i < n) (hn : n ≤ 2 ^ 32) : InRange a n (a + BitVec.ofNat 64 i) := by
  unfold InRange
  bv_omega

theorem scratchAt_congr {d d' : DataMem} {cell : BitVec 64} {line : BitVec 64 × Nat} (h : ScratchAt d cell line)
    (he : ∀ q, InRange cell scratchCellBytes q → d'.get? q = d.get? q)
    (hm : Mapped d' line.1 (lineBytes * line.2)) : ScratchAt d' cell line := by
  obtain ⟨h1, h2, h3, ⟨l, h4, h5⟩, ⟨s, h6, h7⟩, h8, h9, -, h10, h11⟩ := h
  refine ⟨wordAt_congr h1 fun i hi ↦ he _ (inRange_add0 (by unfold scratchCellBytes; omega) (by decide)),
    wordAt_congr h2 fun i hi ↦ he _ (inRange_add (k := 8) (by unfold scratchCellBytes; omega) (by decide)),
    wordAt_congr h3 fun i hi ↦ he _ (inRange_add (k := 16) (by unfold scratchCellBytes; omega) (by decide)),
    ⟨l, wordAt_congr h4 fun i hi ↦ he _ (inRange_add (k := 24) (by unfold scratchCellBytes; omega) (by decide)), h5⟩,
    ⟨s, wordAt_congr h6 fun i hi ↦ he _ (inRange_add (k := 32) (by unfold scratchCellBytes; omega) (by decide)), h7⟩,
    h8, h9, hm, fun i hi ↦ by rw [he _ (inRange_add0 hi (by decide))]; exact h10 i hi, h11⟩

theorem mapped_at {d : DataMem} {a p : BitVec 64} {n : Nat} (h : Mapped d a n) (hp : InRange a n p) :
    (d.get? p).isSome := by
  have := h (p - a).toNat hp
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this

theorem mapped_line {d : DataMem} {γ : Ghost} {w : Nat} {line : BitVec 64 × Nat} (ht : γ.tok w = lineTok line)
    (h : ∀ b ∈ γ.tok w, Mapped d b.1 b.2) : Mapped d line.1 (lineBytes * line.2) := by
  by_cases hp : 0 < line.2
  · exact h (lineBlock line) (ht ▸ mem_lineTok.2 ⟨rfl, hp⟩)
  · intro i hi
    have : line.2 = 0 := by omega
    rw [this] at hi; omega

section
variable [Host] {D : Disp} {U A : Prop} {R W : Claim → BitVec 64 → Prop}
  {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop} {n : Claim → Nat}
  {B : Claim → MachineData → Nat → List (BitVec 64 × Nat) → MachineState → Prop}

/-- Where blocks come from. -/
abbrev S0 (D : Disp) (q : BitVec 64) : Prop :=
  Src D.T ⟨D.σ, fun w ↦ lineTok (D.lines w), fun _ ↦ False⟩ D.mem q

theorem EntryOk.loc_src (E : EntryOk D) {q : BitVec 64} (h : D.Local q) : ¬ S0 D q := by
  obtain ⟨⟨h1, -, h3⟩, h2⟩ := E.loc q h
  rw [S0, src_iff]
  rintro (h4 | h4 | ⟨w, hw, h4⟩)
  · exact h1 h4
  · rw [← Option.not_isSome, h2] at h4; cases h4
  · exact h3 w hw (.inr h4)

theorem EntryOk.cell_src (E : EntryOk D) {w : Nat} (hw : w < D.T) {q : BitVec 64}
    (h : InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q) : ¬ S0 D q := cell_off E.tls hw h

theorem EntryOk.cell_loc (E : EntryOk D) {w : Nat} (hw : w < D.T) {q : BitVec 64}
    (h : InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q) : ¬ D.Local q :=
  fun hl ↦ (E.loc q hl).1.2.2 w hw (.inl h)

theorem EntryOk.cell_apart (E : EntryOk D) {w v : Nat} (hw : w < D.T) (hv : v < D.T) (hne : w ≠ v) {q : BitVec 64}
    (h : InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q) :
    ¬ InRange (scratchCell (D.tbs v) D.off) scratchCellBytes q :=
  fun h' ↦ (E.tls w hw).2.2.1 v hv hne q (.inl h) (.inl h')

theorem EntryOk.cell_mapped (E : EntryOk D) {w : Nat} (hw : w < D.T) {q : BitVec 64}
    (h : InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q) : (D.mem.get? q).isSome :=
  mapped_at (E.tls w hw).1.2.2.2.2.2.2.2.2.1 h

variable {M : DataMem} {γ : Ghost}

/-- The ghost state holds in memory that agrees on the runtime's bytes and the GOT slots, and keeps blocks mapped. -/
theorem ghostOk_congr {rt : Runtime} {T : Nat} {d d' : DataMem} (h : GhostOk rt T γ d)
    (ho : ∀ q, γ.rt.own q → d'.get? q = d.get? q) (hk : ∀ q, (d.get? q).isSome → (d'.get? q).isSome)
    (hg : ∀ l ∈ runtimeSyms, ∀ i < 8, d'.get? (gotAddr l + BitVec.ofNat 64 i) = d.get? (gotAddr l + BitVec.ofNat 64 i)) :
    GhostOk rt T γ d' := by
  obtain ⟨⟨hi, ⟨hl1, hl2, hl3⟩, hg1, hg2⟩, hr⟩ := h
  exact ⟨⟨rt.inv_frame _ _ _ hi ho, ⟨hl1, hl2, fun b hb ↦ ⟨fun i hi ↦ hk _ ((hl3 b hb).1 i hi), (hl3 b hb).2⟩⟩,
    fun l hl ↦ ⟨wordAt_congr (hg1 l hl).1 (hg l hl), (hg1 l hl).2⟩, hg2⟩, hr⟩

omit [Host] in
theorem ne_of_apart {c c' : Claim} (hc : c.start < c.stop) (hc' : c'.start < c'.stop) (h : RangesApart c c') : c ≠ c' := by
  rintro rfl
  unfold RangesApart at h
  omega

omit [Host] in
theorem run_tick (c : Claim) (s : DataMem × (Claim → Nat)) (c' : Claim) :
    (runSteps ([tick].map (liftStep c)) s).2 c' = if c' = c then s.2 c + 1 else s.2 c' := rfl

omit [Host] in
theorem getD_rep {n i : Nat} (h : i < n) :
    (List.replicate n [tick]).getD i [] = [tick] := by
  simp [List.getD_eq_getElem?_getD, h]

omit [Host] in
theorem scratch_stk {m0 : MachineData} {w : Nat} (h : rspOf m0 = D.stk w) {q : BitVec 64} (hq : scratchRet m0 D.S q) :
    D.Stk w q := by unfold scratchRet at hq; rwa [h] at hq

omit [Host] in
theorem scratch_local {m0 : MachineData} {c : Claim} (h : rspOf m0 = D.stk c.worker) (hc : ClaimOf D.T D.job.tasks c)
    {q : BitVec 64} (hq : scratchRet m0 D.S q) : D.Local q := .inl (.inl ⟨_, hc.2.2, scratch_stk h hq⟩)

omit [Host] in
/-- The footprint is the claim's bytes, its stack, its scratch's cell and its blocks. -/
theorem jWr_cases {c : Claim} {m0 : MachineData} {q : BitVec 64} (h : jWr D U W c m0 γ q) :
    W c q ∨ scratchRet m0 D.S q ∨ (U ∧ InRange (scratchCell (D.tbs c.worker) D.off) scratchCellBytes q) ∨
      InWords (γ.tok c.worker) q :=
  h.imp id (Or.imp id (Or.imp id fun ⟨b, hb, _, hq⟩ ↦ ⟨b, hb, hq⟩))

theorem segEnd_of {rt : Runtime} {tb : BitVec 64} {on : Option OnceRun} {rd wr oR oW held Sh : BitVec 64 → Prop} {st : MachineState}
    {G : (BitVec 64 → Prop) → MachineState → Prop} {G' : (BitVec 64 → Prop) → Option OnceRun → MachineState → Prop}
    (hG : ∀ fr st', G fr st' → G' fr on st')
    (h : G (fun _ ↦ False) st ∨ FreeIn rt rd wr st G ∨ ReallocIn rt rd wr st G ∨ RtCallIn rt tb rd wr st (G fun _ ↦ False)) :
    SegEnd Host.exe rt tb on rd wr oR oW held Sh st G' := by
  rcases h with h | ⟨S, σ, k, hb, h1, h2, h3, h4, h5⟩ | ⟨S, σ, k, hb, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ | h
  · exact .inl (hG _ _ h)
  · exact .inr (.inr (.inl ⟨S, σ, k, hb, h1, h2, h3, h4, fun st' h ↦ hG _ _ (h5 st' h)⟩))
  · exact .inr (.inr (.inr (.inl ⟨S, σ, k, hb, h1, h2, h3, h4, h5, h6, h7, h8, h9, fun st' h ↦ hG _ _ (h10 st' h)⟩)))
  · exact .inr (.inr (.inr (.inr (.inl (h.mono fun _ h ↦ hG _ _ h)))))

end

end LocalJob

/-! ## The post that the race-free jobs' callers use -/

/-- Claims on ranges apart, each writing only its own bytes from its own bytes: run one after the other, each writes what
it writes alone. -/
theorem runClaims_local {eff : Claim → DataMem → DataMem} {W R : Claim → BitVec 64 → Prop} {cell : BitVec 64}
    (hc : Confined eff W R cell) {n T : Nat}
    (hap : ∀ c c', ClaimOf T n c → ClaimOf T n c' → RangesApart c c' → ∀ q, W c q → ¬ W c' q ∧ ¬ R c' q) (d : DataMem) :
    ∀ cs : List Claim, (∀ c ∈ cs, ClaimOf T n c) → cs.Pairwise RangesApart → ∀ e : DataMem,
      (∀ c ∈ cs, ∀ q, R c q ∨ W c q → e.get? q = d.get? q) →
      (∀ q, (∀ c ∈ cs, ¬ W c q) → (runClaims eff cs e).get? q = e.get? q) ∧
        ∀ c ∈ cs, ∀ q, W c q → (runClaims eff cs e).get? q = (eff c d).get? q
  | [], _, _, _, _ => ⟨fun _ _ ↦ rfl, fun _ h ↦ (nomatch h)⟩
  | c :: cs, hof, hp, e, he => by
    obtain ⟨hp1, hp2⟩ := List.pairwise_cons.1 hp
    have h0 := hof c List.mem_cons_self
    have keep : ∀ c' ∈ cs, ∀ q, R c' q ∨ W c' q → ¬ W c q := fun c' h' q hq hw ↦
      (hap c c' h0 (hof c' (List.mem_cons_of_mem _ h')) (hp1 c' h') q hw).elim fun x y ↦ hq.elim y x
    obtain ⟨ih1, ih2⟩ := runClaims_local hc hap d cs (fun c' h' ↦ hof c' (List.mem_cons_of_mem _ h')) hp2 (eff c e)
      fun c' h' q hq ↦ (hc.1 c e q (keep c' h' q hq)).trans (he c' (List.mem_cons_of_mem _ h') q hq)
    refine ⟨fun q hq ↦ ?_, fun c' h' q hq ↦ ?_⟩
    · exact (ih1 q fun c' h' ↦ hq c' (List.mem_cons_of_mem _ h')).trans (hc.1 c e q (hq c List.mem_cons_self))
    · rcases List.mem_cons.1 h' with rfl | h'
      · refine (ih1 q fun c' h'' hw ↦ keep c' h'' q (.inr hw) hq).trans ?_
        exact hc.2.1 c' e d (fun p hp ↦ he c' List.mem_cons_self p hp) q hq
      · exact ih2 c' h' q hq

/-- **`DrainPost` from the machine's END**, for a job with an effect `eff` whose claims keep no block: `LocalJob`'s fact
is that the claim's bytes hold what `eff` writes from the entry's memory. `Free` is the scratches' cells, and what the pool's threads write. -/
theorem drainPost_of_local [Kraken.Labels] {D : Disp} {U : Prop} {R W : Claim → BitVec 64 → Prop} {eff : Claim → DataMem → DataMem}
    {γ : Ghost} {m' : MachineData} {Keep : Prop} (hc : Confined eff W R D.cell)
    (hap : ∀ c c', ClaimOf D.T D.job.tasks c → ClaimOf D.T D.job.tasks c' → RangesApart c c' → ∀ q, W c q →
      ¬ W c' q ∧ ¬ R c' q)
    (h : LocalReal D U W (fun c bs M ↦ bs = [] ∧ ∀ q, W c q → M.get? q = (eff c D.m.dmem).get? q) γ m'.dmem)
    (hregs : ∀ r, calleeSaved r = true → m'.regs.get64 r = D.m.regs.get64 r) (hdf : m'.df = false) :
    DrainPost D.S D.T D.job D.first eff Eq
      (fun q ↦ (∃ w < D.T, InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q) ∨ LateFree D.σ D.wp D.T D.tbs q) D.rt D.σ D.tbs D.off D.lines
      (fun _ ↦ []) Keep D.m m' := by
  obtain ⟨⟨cs, gs, lines', h1, h2, -, -, h3, h4, h5, h6, -, h7⟩, -⟩ := h
  have hgs : cs.flatMap gs = [] := by
    rw [List.flatMap_eq_nil_iff]
    exact fun c hc ↦ (h2 c hc).1.1
  rw [hgs] at h4
  obtain ⟨r1, r2⟩ := runClaims_local hc hap D.m.dmem cs h1.claimOf h1.pairwise D.m.dmem fun _ _ _ _ ↦ rfl
  refine ⟨⟨cs, cs, _, γ.rt, lines', h1, .refl _, rfl, fun q hq ↦ ?_, h3, fun _ h ↦ (nomatch h), fun _ ↦ h4, h5⟩,
    ⟨hregs, h6⟩, hdf⟩
  simp only [not_or, not_and, Classical.not_not] at hq
  have hrt : ¬ RtMem D.σ D.T D.lines D.m.dmem q := by
    intro h
    obtain ⟨b, hb, hb', hn, -⟩ := hq.2.2.2 h
    rcases h4 b hb hb' with h | ⟨i, hi, e⟩
    · cases h
    · exact hn i hi e
  by_cases hw : ∃ c ∈ cs, W c q
  · obtain ⟨c, hcs, hw⟩ := hw
    rw [r2 c hcs q hw]
    exact (h2 c hcs).1.2 q hw
  · rw [r1 q fun c hcs h ↦ hw ⟨c, hcs, h⟩]
    refine h7 q ?_
    rintro ((h | h | h | h) | h | h | h)
    · exact hq.1 h
    · exact hq.2.1.1 h
    · exact hq.2.1.2 h
    · exact hq.2.2.1.2 h
    · exact hrt h
    · exact hq.2.2.1.1 h
    · exact hw h

end

end ProverAsm.Runtime
