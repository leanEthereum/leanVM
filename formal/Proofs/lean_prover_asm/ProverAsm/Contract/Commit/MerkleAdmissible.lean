module

public import ProverAsm.Contract.Commit.MerklePre

/-!
# The Merkle sink's calls are admissible for the pool's contract

`merkle_sinkAdmissible`: `transform`'s window of `wt` blocks of `2^b` rows from task `first0`, the Merkle
job (`merkleJob` with the claims' effect `merkleEff` and `MerklePre`), meets `SinkAdmissible` on its
linearizable branch, from what only the fragment's `J` instance knows (the job's bytes `J` hold the
builder's header words and nodes and counters, off the runtime and off the regions `rs`; the heap `H`
lists the flags' block; the worker's cell and the scratch cells `Free` off the header, the nodes and
counters and `Arena`):

- `UpToBlocks` with the blocks `B` the flags' block (`FlagsBlk`) and `P` the memory the allocator manages
  during the dispatch (`Arena`), the scratch cells and the flags' pointer: a real run and the model differ
  there beyond the block (the allocator's own bookkeeping); `congr` is `eff_same`;
- `ConfinedB` with the footprints `W` the header words and the nodes and counters (`eff_footB`) and the
  reads `R` all but the worker's cell (`eff_agree`);
- `InvFrame`, `InvSame`, `ReadySame`, `FreeFrame`;
- `Linearizable` from the window's readiness: every block at its first step and the rest quiet, a dispatch's
  start (`quiet_of_window`), as `merkle_obligations` gives it;
- `ReadySteps` with the run invariant `MQ`: `Inv`, a representation from the window's first task with every
  task outside the window quiet, each task held by one claim at most. A claim's step either skips (another
  claim holds its task) or represents the model's step (`simulates`); the other claims' blocks stay at their
  first step, so their readiness stays.
-/

namespace ProverAsm.Contract.Commit.Merkle

open NativeRustcX64 LeanVM.Parameters LeanVM.Semantics ProverAsm.Runtime ProverAsm.Runtime.MerkleInst
  ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Model.Merkle
  ProverAsm.Model.Merkle.Builder

@[expose] public section

/-- Each task held by one claim at most. -/
def HoldOne (ls : Claim → MLoc) : Prop := ∀ c c' t, held (ls c) t → held (ls c') t → c = c'

/-- **The run invariant of a window's dispatch** (`ReadySteps`'s `Q`), the window the `wt` tasks from
`first0`: the sink's invariant, and a representation, from some start memory, with the claims' states, in
which every task outside the window is at its first step or done and each task held by one claim at most. -/
def MQ (cx : Ctx) (p base units : BitVec 64) (uptr : Nat → BitVec 64) (N cut : Nat) (lh : LeafHasher)
    (tabs : List (BitVec 64 × List UInt8)) (Arena Free : BitVec 64 → Prop) (first0 wt : Nat)
    (s : DataMem × (Claim → MLoc)) : Prop :=
  MerkleInv p base units uptr N cut lh tabs Arena Free s.1 ∧
    ∃ d0 x, Rep cx p base uptr N cut d0 Arena Free first0 s x ∧
      (∀ t, t / wt ≠ first0 / wt → AtStart (x.2 t) ∨ x.2 t = .done) ∧ HoldOne s.2

section
variable {cx : Ctx} {p base units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat}
  {lh : LeafHasher} {tabs : List (BitVec 64 × List UInt8)} {Arena Free : BitVec 64 → Prop}
  {a : BitVec 64}

/-! ## The block effect is the claims' -/

/-- A one-task claim's steps: its task's `131` steps. -/
theorem mStepsL_one (first i w : Nat) :
    Ctx.mStepsL (cstep cx p base uptr N cut Arena (fun _ ↦ a)) first ⟨i, i + 1, w⟩ =
      List.replicate 131 (cstep cx p base uptr N cut Arena (fun _ ↦ a) ⟨0, 0, 0⟩ (first + i)) := by
  simp [Ctx.mStepsL, claimLabels, claimTasks]
  rfl

/-- **The window's block effect is the claims' steps**: block `i` of the window from task `first0`. -/
theorem claimEff_eq (aT : TransformArgs) {first0 wt : Nat} {blk : Nat → List K}
    (hfirst : aT.firstRow = first0 * 2 ^ cx.sh.b) (c : Claim) (d : DataMem) :
    claimEff (aT.blockEff (merkleJob p base units uptr N cut lh tabs Arena Free
        (merkleEff cx p base uptr N cut Arena a) (MerklePre cx p base uptr N cut Arena Free wt blk))
        cx.sh.b) c d =
      (runSteps (Ctx.mStepsL (cstep cx p base uptr N cut Arena (fun _ ↦ a)) first0 c) (d, l0 c)).1 := by
  rw [eff_blocks]
  unfold claimEff claimTasks
  refine congrArg (fun g ↦ List.foldl g d _) (funext₂ fun d i ↦ ?_)
  have e : (aT.firstRow + i * 2 ^ cx.sh.b) / 2 ^ cx.sh.b = first0 + i := by
    rw [hfirst, ← Nat.add_mul, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  unfold TransformArgs.blockEff
  dsimp only [merkleJob]
  unfold merkleEff
  rw [e, show blockClaim (first0 + i) = ⟨first0 + i, first0 + i + 1, 0⟩ from rfl, mStepsL_one, mStepsL_one,
    Nat.zero_add]
  rfl

/-! ## Facts of the invariant -/

theorem hdr_of_F {q : BitVec 64} (h : MerkleInst.F p q) : Hdr p q :=
  hdr_of_sub (o := mbFlagsLen) (n := 12) (by decide) h

theorem hdr_of_hdrW {q : BitVec 64} (h : HdrW p q) : Hdr p q :=
  h.elim hdr_of_ptrWord hdr_of_F

/-- **The bytes the sink's invariant reads are no header word a claim writes.** -/
theorem merkleRead_not_hdrW {d : DataMem} {q : BitVec 64}
    (hi : MerkleInv p base units uptr N cut lh tabs Arena Free d) (hq : MerkleRead p units N tabs q)
    (hw : HdrW p q) : False := by
  obtain ⟨i, hi', e⟩ := hdr_of_hdrW hw
  have hiW : 288 ≤ i ∧ i < 308 := by
    rcases hw with hw | hw
    · have := (ptrWord_hdr p hi').mp (e ▸ hw); unfold mbFlagsPtr at this; omega
    · have h12 : (q - (p + BitVec.ofNat 64 mbFlagsLen)).toNat < 12 := hw
      rw [e] at h12
      have := p.isLt
      simp only [mbFlagsLen, mbBytes, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at h12 hi' ⊢
      omega
  obtain ⟨-, -, -, -, hnw, hap⟩ := hi
  unfold merkleRegions at hnw hap
  have hw0 := hnw _ List.mem_cons_self
  have hw2 := hnw _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hmT : ∀ t ∈ tabs, (t.1, t.2.length) ∈ tabs.map fun t ↦ (t.1, t.2.length) :=
    fun t ht ↦ List.mem_map.mpr ⟨t, ht, rfl⟩
  have hwt : ∀ t ∈ tabs, NoWrap t.1 t.2.length := fun t ht ↦
    hnw _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_right _ (hmT t ht)))))
  obtain ⟨h0r, -⟩ := List.pairwise_cons.mp hap
  have hq0 : InRange p mbBytes q := e ▸ inRange_add hi'
  rcases hq with ⟨i', hi'', hn, rfl⟩ | ⟨j, hj, hr⟩ | ⟨t, ht, hr⟩
  · have := p.isLt
    have hii : i' = i := by
      have e' := congrArg BitVec.toNat e
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at e'
      unfold mbBytes at hi' hi''
      omega
    subst hii
    exact hn ⟨by unfold mbFlagsPtr; omega, by unfold mbOnce; omega⟩
  · exact not_inRange_both (h0r _ (List.mem_cons_of_mem _ List.mem_cons_self)) hw0 hw2 hq0
      (InRange.of_off hw2 (by omega) hr)
  · exact not_inRange_both (h0r _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_right _ (hmT t ht))))) hw0 (hwt t ht) hq0 hr

/-- **The invariant survives a change that keeps the bytes it reads**, memory kept mapped. -/
theorem inv_of_read {d d' : DataMem} (hi : MerkleInv p base units uptr N cut lh tabs Arena Free d)
    (hk : Kept d d') (h : ∀ q, MerkleRead p units N tabs q → d'.get? q = d.get? q) :
    MerkleInv p base units uptr N cut lh tabs Arena Free d' :=
  merkle_invFrame (W := fun _ q ↦ ¬ MerkleRead p units N tabs q) base units uptr N cut lh tabs
    (fun _ _ h ↦ h) d d' hi hk fun q hq ↦ h q (Classical.byContradiction fun h ↦ hq ⟨⟨0, 0, 0⟩, h⟩)

/-- **The builder's invariant from what a claim reads**, across a change that may unmap bytes of `Free` (the runtime's
memory and the workers' old lines): none of the builder's own bytes is one. -/
theorem inv_of_read_free (hL : Layout p base uptr N cut Arena Free) {d d' : DataMem}
    (hi : MerkleInv p base units uptr N cut lh tabs Arena Free d) (hk : KeptOff Free d d')
    (h : ∀ q, MerkleRead p units N tabs q → d'.get? q = d.get? q) :
    MerkleInv p base units uptr N cut lh tabs Arena Free d' := by
  have hag : ∀ q, MerkleRead p units N tabs q → d.get? q = d'.get? q := fun q hq ↦ (h q hq).symm
  obtain ⟨hown, hat, hptr, htab, hnw, hap⟩ := hi
  refine ⟨fun q hq ↦ ?_, hat.congr hag,
    fun i hi' ↦ hk _ (hL.hdr _ (by unfold mbFlagsPtr mbBytes; omega)).2.2 (hptr i hi'),
    fun t ht ↦ bytesAt_congr (htab t ht) fun i hi' ↦ (hag _ (.inr (.inr ⟨t, ht, inRange_add hi'⟩))).symm, hnw, hap⟩
  obtain ⟨h1, h2, h3, h4⟩ := hown q hq
  exact ⟨h1, h2, h3, hk q h2 h4⟩

/-! ## A step of the window's claims -/

/-- A claim's step changes its state only at its task. -/
theorem cstep_snd_ne (c : Claim) {t t' : Nat} (h : t' ≠ t) (s : DataMem × MLoc) :
    (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t s).2 t' = s.2 t' := by
  unfold cstep
  split
  · simp [setAt, h]
  · split
    · rfl
    · simp [setAt, h]

/-- **A step of the window's claims from the run invariant**: it skips, when another claim holds its task,
or represents the model's step, no other claim holding the task, each task held by one claim at most. -/
theorem step_cases (hL : Layout p base uptr N cut Arena Free)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) {first0 : Nat} {c : Claim} {t : Nat}
    (ht : t ∈ Ctx.claimBlocks first0 c) {d d0 : DataMem} {ls : Claim → MLoc} {x : MerkleConf}
    (hR : Rep cx p base uptr N cut d0 Arena Free first0 (d, ls) x) (h1 : HoldOne ls) :
    liftStep c (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t) (d, ls) = (d, ls) ∨
      (Rep cx p base uptr N cut d0 Arena Free first0
          (liftStep c (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t) (d, ls)) (cx.advStep t x) ∧
        HoldOne (liftStep c (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t) (d, ls)).2) := by
  by_cases hother : ∃ c', c' ≠ c ∧ held (ls c') t
  · left
    obtain ⟨c', hne, hh⟩ := hother
    have hc : ls c t = none := by
      cases e : ls c t with
      | none => rfl
      | some _ => exact absurd (h1 c c' t (by simp [held, e]) hh) (Ne.symm hne)
    obtain ⟨pc, hpc⟩ := Option.isSome_iff_exists.mp hh
    obtain ⟨-, hx, hns⟩ := hR.2.2.2.2.1.1 c' t pc hpc
    have hskip : Skip cx p Arena d t := by
      by_cases hG : cx.G0 ≤ t
      · exact .inl hG
      · have hlt : t < cx.G0 := Nat.lt_of_not_le hG
        have hb : Begun cx x.2 := ⟨t, hlt, by rw [hx]; exact hns⟩
        have ho := (onceDone_iff hL.hdr hR).mpr hb
        have hlen : flagsLen p d = cx.G0 := (len_word hL.hdr hR hb).2
        refine .inr ⟨ho, .inl fun h0 ↦ ?_⟩
        unfold flagByte at h0
        rw [(hR.2.2.2.1 ho).2.2 t (by rw [hlen]; exact hlt)] at h0
        simp [OutFlags, hx, hns] at h0
    have e : cstep cx p base uptr N cut Arena (fun _ ↦ a) c t (d, ls c) = (d, ls c) := by
      unfold cstep; simp only [hc]; rw [ite_eq_left hskip]
    show ((cstep cx p base uptr N cut Arena (fun _ ↦ a) c t (d, ls c)).1,
        fun c' ↦ if c' = c then (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t (d, ls c)).2 else ls c') = (d, ls)
    rw [e]
    exact Prod.ext rfl (funext fun c' ↦ by by_cases h : c' = c <;> simp [h])
  · right
    have hfree : ∀ c', c' ≠ c → ¬ held (ls c') t := fun c' hne hh ↦ hother ⟨c', hne, hh⟩
    have hs := simulates (d0 := d0) (first := first0) hL (fa := fun _ ↦ a) fun _ ↦ hfa
    refine ⟨hs c t ht d ls x hR hfree, fun c1 c2 t1 hh1 hh2 ↦ ?_⟩
    have hent : ∀ c' t1, held ((liftStep c (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t) (d, ls)).2 c') t1 →
        (t1 ≠ t → held (ls c') t1) ∧ (c' ≠ c → held (ls c') t1) := fun c' t1 h ↦ by
      unfold held at h ⊢
      simp only [liftStep] at h
      split at h
      · rename_i e
        subst e
        exact ⟨fun hne ↦ by rwa [cstep_snd_ne c' hne] at h, fun hne ↦ absurd rfl hne⟩
      · exact ⟨fun _ ↦ h, fun _ ↦ h⟩
    by_cases e : t1 = t
    · subst e
      have hc : ∀ c', held ((liftStep c (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t1) (d, ls)).2 c') t1 →
          c' = c := fun c' h ↦ Classical.byContradiction fun hne ↦ hfree c' hne ((hent c' t1 h).2 hne)
      rw [hc c1 hh1, hc c2 hh2]
    · exact h1 c1 c2 t1 ((hent c1 t1 hh1).1 e) ((hent c2 t1 hh2).1 e)

/-! ## The window's start -/

/-- A task of the window of `wt` tasks from `first0`, `wt ∣ first0`, has the window's index. -/
theorem div_window {first0 wt t : Nat} (hw0 : 0 < wt) (hw : wt ∣ first0) (h1 : first0 ≤ t)
    (h2 : t < first0 + wt) : t / wt = first0 / wt := by
  obtain ⟨q, rfl⟩ := hw
  rw [Nat.mul_div_cancel_left _ hw0]
  have e : t = (t - wt * q) + wt * q := by omega
  rw [e, Nat.add_mul_div_left _ _ hw0, Nat.div_eq_of_lt (by omega), Nat.zero_add]

/-- A task with the window's index is one of the window's. -/
theorem window_of_div {first0 wt t : Nat} (hw0 : 0 < wt) (hw : wt ∣ first0) (h : t / wt = first0 / wt) :
    first0 ≤ t ∧ t < first0 + wt := by
  obtain ⟨q, rfl⟩ := hw
  rw [Nat.mul_div_cancel_left _ hw0] at h
  have e := Nat.div_add_mod t wt
  have hm := Nat.mod_lt t hw0
  rw [h] at e
  omega

/-- A claim's block is `first + i` for one of its tasks `i`. -/
theorem mem_claimBlocks {first t : Nat} {c : Claim} (h : t ∈ Ctx.claimBlocks first c) :
    ∃ i, c.start ≤ i ∧ i < c.stop ∧ t = first + i := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
  rw [claimTasks, List.mem_range'_1] at hi
  exact ⟨i, hi.1, by omega, rfl⟩

/-- Block `i` of the window from task `first0`: its first row's task. -/
theorem row_div {aT : TransformArgs} {first0 : Nat} (hfirst : aT.firstRow = first0 * 2 ^ cx.sh.b) (i : Nat) :
    (aT.firstRow + i * 2 ^ cx.sh.b) / 2 ^ cx.sh.b = first0 + i := by
  rw [hfirst, ← Nat.add_mul, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]

/-- **The window's readiness is a quiet start**: memory with every block of the window at its first step (its
`Pre`) represents a run with every task at its first step or done, the window's ones by their blocks' `Pre`
(`atStart_det`), the others by the first block's. -/
theorem quiet_of_window (hL : Layout p base uptr N cut Arena Free) {eff : Nat → List K → DataMem → DataMem}
    {aT : TransformArgs} {first0 wt : Nat} {blk blkR : Nat → List K}
    (hfirst : aT.firstRow = first0 * 2 ^ cx.sh.b) (hwt : aT.windowRows / 2 ^ cx.sh.b = wt) (hw0 : 0 < wt)
    (hw : wt ∣ first0) {d : DataMem}
    (h : (merkleJob p base units uptr N cut lh tabs Arena Free eff
      (MerklePre cx p base uptr N cut Arena Free wt blk)).Ready aT.firstRow aT.windowRows cx.sh.b blkR d) :
    ∃ d0 x, Rep cx p base uptr N cut d0 Arena Free 0 (d, canonLs x.2) x ∧ Quiet x.2 := by
  dsimp only [SinkJob.Ready, merkleJob] at h
  obtain ⟨-, -, hpre⟩ := h
  rw [hwt] at hpre
  obtain ⟨-, d0, x, hR, -, hout⟩ := hpre 0 hw0
  rw [row_div hfirst 0, Nat.add_zero] at hout
  refine ⟨d0, x, hR, fun t ↦ ?_⟩
  by_cases ht : t / wt = first0 / wt
  · -- a task of the window: at its first step, by its block's `Pre`
    obtain ⟨h1, h2⟩ := window_of_div hw0 hw ht
    obtain ⟨-, d1, y, hRy, hy, -⟩ := hpre (t - first0) (by omega)
    rw [row_div hfirst, Nat.add_sub_cancel' h1] at hy
    exact .inl ((atStart_det hL hRy hR (lt_of_atStart hRy hy)).mp hy)
  · exact hout t ht

/-! ## The run invariant -/

/-- A byte of the flags' block of memory a run represents is one of `Arena`. -/
theorem arena_of_flagsBlk {first : Nat} {d0 d : DataMem} {ls : Claim → MLoc} {x : MerkleConf}
    (hR : Rep cx p base uptr N cut d0 Arena Free first (d, ls) x) {q : BitVec 64} (hB : FlagsBlk p d q) :
    Arena q := by
  rw [eq_add_of_inRange hB.2]
  exact (hR.2.2.2.1 hB.1).2.1 _ hB.2

/-- **The run invariant holds at the window's start**, every claim at its first state. -/
theorem mq_of_window (hL : Layout p base uptr N cut Arena Free) {eff : Nat → List K → DataMem → DataMem}
    {aT : TransformArgs} {first0 wt : Nat} {blk blkR : Nat → List K}
    (hfirst : aT.firstRow = first0 * 2 ^ cx.sh.b) (hwt : aT.windowRows / 2 ^ cx.sh.b = wt) (hw0 : 0 < wt)
    (hw : wt ∣ first0) {d : DataMem}
    (h : (merkleJob p base units uptr N cut lh tabs Arena Free eff
      (MerklePre cx p base uptr N cut Arena Free wt blk)).Ready aT.firstRow aT.windowRows cx.sh.b blkR d) :
    MQ cx p base units uptr N cut lh tabs Arena Free first0 wt (d, l0) := by
  have hi : MerkleInv p base units uptr N cut lh tabs Arena Free d := by
    dsimp only [SinkJob.Ready, merkleJob] at h; exact h.1
  obtain ⟨d0, x, hR, hq⟩ := quiet_of_window hL hfirst hwt hw0 hw h
  obtain ⟨h1, h2, h3, h4, -, h6⟩ := hR
  exact ⟨hi, d0, x, ⟨h1, h2, h3, h4, loc_l0 hq, h6⟩, fun t _ ↦ hq t, fun c _ t h ↦ absurd h (held_l0 c t)⟩

/-- **A step of the window's claims is represented**: by the same configuration when it skips, else by the
model's step of its task; the other tasks keep their places, each task held by one claim at most. -/
theorem step_rep (hL : Layout p base uptr N cut Arena Free)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) {first0 : Nat} {c : Claim} {t : Nat}
    (ht : t ∈ Ctx.claimBlocks first0 c) {s : DataMem × (Claim → MLoc)} {d0 : DataMem} {x : MerkleConf}
    (hR : Rep cx p base uptr N cut d0 Arena Free first0 s x) (h1 : HoldOne s.2) :
    ∃ x', Rep cx p base uptr N cut d0 Arena Free first0
        (liftStep c (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t) s) x' ∧
      HoldOne (liftStep c (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t) s).2 ∧
      ∀ β, β ≠ t → x'.2 β = x.2 β := by
  obtain ⟨d, ls⟩ := s
  rcases step_cases hL hfa ht hR h1 with e | ⟨hR', h1'⟩
  · exact ⟨x, by rw [e]; exact hR, by rw [e]; exact h1, fun _ _ ↦ rfl⟩
  · exact ⟨_, hR', h1', fun _ hβ ↦ Ctx.advStep_other x hβ⟩

/-- **A claim's step keeps the sink's invariant**, in memory a run represents: it writes the header words, the
nodes and counters and the flags' block, which is the one before (in `Arena`) or the `G0` bytes at `a`
(in `Arena`); the invariant reads none of them. -/
theorem inv_step (hL : Layout p base uptr N cut Arena Free) (hfa : ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i))
    {first : Nat} {c : Claim} {t : Nat} {s : DataMem × (Claim → MLoc)} {d0 : DataMem} {x : MerkleConf}
    (hi : MerkleInv p base units uptr N cut lh tabs Arena Free s.1)
    (hR : Rep cx p base uptr N cut d0 Arena Free first s x) :
    MerkleInv p base units uptr N cut lh tabs Arena Free
      (liftStep c (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t) s).1 := by
  show MerkleInv p base units uptr N cut lh tabs Arena Free
    (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t (s.1, s.2 c)).1
  refine inv_of_read hi (cstep_kept cx p base uptr N cut Arena (fun _ ↦ a) c t (s.1, s.2 c)) fun q hq ↦
    (cstep_foot hL hfa c t (s.1, s.2 c)).1 q (merkleRead_not_hdrW hi hq) (merkleRead_not_inBuilder hi hq)
      fun hB ↦ ?_
  have hA : ¬ Arena q := (hi.1 q (merkleRead_own hq)).1
  rcases cstep_flagsBlk hL hfa c t (s.1, s.2 c) hB with hB | ⟨i, hi', rfl⟩
  · obtain ⟨d, ls⟩ := s
    exact hA (arena_of_flagsBlk hR hB)
  · exact hA (hfa i hi')

/-- **A step of the window's claims keeps the run invariant.** -/
theorem mq_step (hL : Layout p base uptr N cut Arena Free)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) {first0 wt : Nat} (hw0 : 0 < wt)
    (hw : wt ∣ first0) {c : Claim} (hc : c.stop ≤ wt) {t : Nat} (ht : t ∈ Ctx.claimBlocks first0 c)
    {s : DataMem × (Claim → MLoc)} (hQ : MQ cx p base units uptr N cut lh tabs Arena Free first0 wt s) :
    MQ cx p base units uptr N cut lh tabs Arena Free first0 wt
      (liftStep c (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t) s) := by
  obtain ⟨hi, d0, x, hR, hout, h1⟩ := hQ
  obtain ⟨x', hR', h1', hx'⟩ := step_rep hL hfa ht hR h1
  obtain ⟨i, -, hi2, rfl⟩ := mem_claimBlocks ht
  have htw : (first0 + i) / wt = first0 / wt := div_window hw0 hw (by omega) (by omega)
  refine ⟨inv_step hL hfa.2 hi hR, d0, x', hR', fun t' ht' ↦ ?_, h1'⟩
  rw [hx' t' fun e ↦ ht' (by rw [e]; exact htw)]
  exact hout t' ht'

/-- **A step of a window's claim keeps the readiness of a claim on a range apart**: each of its blocks stays at
its first step (its task is not the step's), so not done, fitting (the header words the invariant fixes, and the
flags' count once allocated) and with its `Pre` (the run invariant's representation, quiet outside the window).
-/
theorem ready_step (hL : Layout p base uptr N cut Arena Free)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) (hN : N = 2 ^ cx.sh.h)
    {eff : Nat → List K → DataMem → DataMem} {aT : TransformArgs} {first0 wt : Nat} {blk : Nat → List K}
    (hfirst : aT.firstRow = first0 * 2 ^ cx.sh.b) (hw0 : 0 < wt) (hw : wt ∣ first0) {c c' : Claim}
    (hc : c.stop ≤ wt) (hc' : c'.stop ≤ wt) (hap : RangesApart c c') {t : Nat}
    (ht : t ∈ Ctx.claimBlocks first0 c') {s : DataMem × (Claim → MLoc)}
    (hQ : MQ cx p base units uptr N cut lh tabs Arena Free first0 wt s)
    (hr : aT.claimReady (merkleJob p base units uptr N cut lh tabs Arena Free eff
      (MerklePre cx p base uptr N cut Arena Free wt blk)) cx.sh.b c s.1) :
    aT.claimReady (merkleJob p base units uptr N cut lh tabs Arena Free eff
      (MerklePre cx p base uptr N cut Arena Free wt blk)) cx.sh.b c
      (liftStep c' (cstep cx p base uptr N cut Arena (fun _ ↦ a) c' t) s).1 := by
  obtain ⟨d, ls⟩ := s
  have hi' := (mq_step hL hfa hw0 hw hc' ht hQ).1
  obtain ⟨hi, d0, x, hR, hout, h1⟩ := hQ
  obtain ⟨x', hR', -, hx'⟩ := step_rep hL hfa ht hR h1
  obtain ⟨j', hj1, hj2, rfl⟩ := mem_claimBlocks ht
  generalize liftStep c' (cstep cx p base uptr N cut Arena (fun _ ↦ a) c' (first0 + j')) (d, ls) = s'
    at hi' hR' ⊢
  obtain ⟨d', ls'⟩ := s'
  dsimp only [TransformArgs.claimReady, merkleJob] at hr hi' ⊢
  intro i h1 h2
  obtain ⟨-, hfit, hxs, d1, y, hRy, hy, -⟩ := hr i h1 h2
  rw [row_div hfirst] at hy
  have hne : first0 + i ≠ first0 + j' := by unfold RangesApart at hap; omega
  have hx2 : AtStart (x'.2 (first0 + i)) := by
    rw [hx' _ hne]; exact (atStart_det hL hRy hR (lt_of_atStart hRy hy)).mp hy
  have hlv := (inv_leaves hi').trans hN
  have htw : (first0 + i) / wt = first0 / wt := div_window hw0 hw (by omega) (by omega)
  refine ⟨fun hd ↦ ?_, ?_, hxs, d0, x', rep_canon hR', by rw [row_div hfirst]; exact hx2, fun t' ht' ↦ ?_⟩
  · have := ((merkleDone_iff_at hL hR' hlv _).mp hd).2
    rw [row_div hfirst] at this
    exact this hx2
  · obtain ⟨a1, a2, a3, -, a5⟩ := (hfit : MerkleFits p cx.sh.b _ _ d)
    refine ⟨?_, a2, ?_, fun ho ↦ ?_, ?_⟩
    · rw [inv_rows hi']; rwa [inv_rows hi] at a1
    · rw [inv_leaves hi']; rwa [inv_leaves hi] at a3
    · have hlen : flagsLen p d' = cx.G0 := (len_word hL.hdr hR' ((onceDone_iff hL.hdr hR').mp ho)).2
      rw [hlen, hlv, ← G0_mul cx,
        Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
    · rw [inv_cut hi']; rwa [inv_cut hi] at a5
  · rw [row_div hfirst, htw] at ht'
    have hj : (first0 + j') / wt = first0 / wt := div_window hw0 hw (by omega) (by omega)
    rw [hx' t' fun e ↦ ht' (by rw [e]; exact hj)]
    exact hout t' ht'

/-! ## The workers' scratch cells -/

include cx in
/-- **A change confined to the scratch cells `Free` is a renaming**, the flags, once allocated, in `Arena`, which
is off `Free` as the header is. -/
theorem same_of_free (hL : Layout p base uptr N cut Arena Free) (hAF : ∀ q, Arena q → ¬ Free q)
    {d d' : DataMem} (hfl : OnceDone p d → FlagsIn p Arena d) (hs : SameOutside d d' Free) :
    MerkleSame p Arena Free d d' := by
  have hh : ∀ i < mbBytes, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i) :=
    fun i hi ↦ hs _ (hL.hdr i hi).2.2
  obtain ⟨-, e2, -, e4, -⟩ := hdr_words (cx := cx) (Arena := Arena) hh
  refine ⟨fun q _ h _ ↦ (hs q h).symm, fun i hi _ ↦ (hh i hi).symm,
    fun i hi ↦ by rw [hh _ (by unfold mbFlagsPtr mbBytes; omega)], fun ho i hi ↦ ?_, fun _ ↦ e4.symm⟩
  rw [e2]
  exact (hs _ (hAF _ ((hfl ho).2 i hi))).symm

/-! ## The job's bytes and heap -/

/-- **The Merkle sink's job bytes** (`SinkSpec`'s `J`): the header words the claims write and the nodes and
counters. -/
abbrev merkleBytes (p base : BitVec 64) (uptr : Nat → BitVec 64) (N cut : Nat) (q : BitVec 64) : Prop :=
  HdrW p q ∨ InBuilder base uptr N cut q

/-- **The Merkle sink's heap** at the builder `p`: the flags' block once allocated. -/
def merkleHeap (p : BitVec 64) (d : DataMem) : List (BitVec 64 × Nat) :=
  if wordOf d (p + BitVec.ofNat 64 mbOnce) 4 = 0 then [(flagsPtr p d, flagsLen p d)] else []

/-- The flags' block is in the heap once allocated. -/
theorem mem_merkleHeap {d : DataMem} (h : OnceDone p d) : (flagsPtr p d, flagsLen p d) ∈ merkleHeap p d := by
  unfold merkleHeap OnceDone at *
  rw [ite_eq_left h]
  exact List.mem_singleton_self _

/-- **The heap reads only the header words** (`HeapReads`), for job's bytes `J` holding them. -/
theorem merkleHeap_reads {J : BitVec 64 → Prop} (hJ : ∀ q, HdrW p q → J q) : HeapReads J (merkleHeap p) := by
  intro d d' h
  have hw : ∀ o n, (∀ i < n, HdrW p (p + BitVec.ofNat 64 o + BitVec.ofNat 64 i)) →
      wordOf d (p + BitVec.ofNat 64 o) n = wordOf d' (p + BitVec.ofNat 64 o) n :=
    fun o n hH ↦ wordOf_congr fun i hi ↦ h _ (.inl (hJ _ (hH i hi)))
  have e1 := hw mbOnce 4 fun i hi ↦ .inr (inRange_once_F (inRange_add hi))
  have e2 := hw mbFlagsPtr 8 fun i hi ↦ .inl (inRange_add hi)
  have e3 := hw mbFlagsLen 8 fun i hi ↦ .inr (inRange_add (by omega))
  simp only [merkleHeap, flagsPtr, flagsLen, e1, e2, e3]

/-! ## The sink's calls are admissible -/

/-- **Decision 8's frame of the invariant**: an invariant's frame up to the claims' blocks (as
`SinkAdmissible`'s linearizable branch takes it, with `ConfinedB`), for the
footprints and blocks of `merkle_sinkAdmissible`: the invariant survives a change of memory confined to the
header words, the nodes and counters and the bytes of `Arena` in the flags' block of the memory after it.
Stated out in full: the statement this branch builds on has no `InvFrameB`. -/
theorem merkle_invFrameB {d d' : DataMem} (hi : MerkleInv p base units uptr N cut lh tabs Arena Free d)
    (hk : Kept d d')
    (hs : SameOutside d d' fun q ↦ (∃ _ : Claim, HdrW p q ∨ InBuilder base uptr N cut q) ∨
      (FlagsBlk p d' q ∧ Arena q)) :
    MerkleInv p base units uptr N cut lh tabs Arena Free d' :=
  inv_of_read hi hk fun q hq ↦ hs q fun h ↦ h.elim
    (fun ⟨_, hw⟩ ↦ hw.elim (merkleRead_not_hdrW hi hq) (merkleRead_not_inBuilder hi hq))
    fun h ↦ (hi.1 q (merkleRead_own hq)).1 h.2

/-- **The Merkle sink's calls on the window are admissible** (`SinkAdmissible`, its linearizable branch), the
window of `wt` blocks of `2^b` rows from task `first0` (`wt ∣ first0`), the flags placed at `a` in `Arena`
(ruling (c): the window's words), for a builder laid out as the steps need (`Layout`) of `N = 2^h` leaves; the
job's bytes `J` holding the header words and the nodes and counters, off the runtime and the regions `rs`; the
heap `H` holding the flags' block in `Arena`; the worker's cell off the header, the nodes and counters and
`Arena`; the scratch cells `Free` off the nodes and counters and `Arena`. The blocks `B` the claims allocate
are the bytes of `Arena` in the flags' block; `P` is `Arena`, `Free` and the flags' pointer; the footprints are
the header words and the nodes and counters, the reads all but the cell. The claims synchronize through the
aligned words `L` and `O`, and the sink's code realizes the steps in `exe` (`hreal`, the machine side:
`SinkCodeSteps`). `merkle_invFrameB` gives decision 8's extra clause for the same choice. -/
theorem merkle_sinkAdmissible [Kraken.Labels] (σ : RtState) (T : Nat) (sc : Scratches) (cell : BitVec 64)
    (aT : TransformArgs) (k first0 wt : Nat) (blk blkR : Nat → List K) (J : BitVec 64 → Prop)
    (H : DataMem → List (BitVec 64 × Nat)) (rs : List (BitVec 64 × Nat))
    (hL : Layout p base uptr N cut Arena Free) (hF : ∀ q, InBuilder base uptr N cut q → ¬ Free q)
    (hAF : ∀ q, Arena q → ¬ Free q) (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i))
    (hN : N = 2 ^ cx.sh.h) (hk : k = cx.sh.b) (hfirst : aT.firstRow = first0 * 2 ^ cx.sh.b)
    (hwt : aT.windowRows / 2 ^ cx.sh.b = wt) (hw0 : 0 < wt) (hw : wt ∣ first0)
    (hJ : ∀ q, HdrW p q ∨ InBuilder base uptr N cut q → J q ∧ ¬ InRegions rs q)
    (hJrt : ∀ q, J q → OffRt σ T sc.tbs sc.off sc.lines q)
    (hH : ∀ d q, FlagsBlk p d q → Arena q → ∃ b ∈ H d, InRange b.1 b.2 q)
    (hcell : ∀ i < 8, ¬ Hdr p (cell + BitVec.ofNat 64 i) ∧
      ¬ InBuilder base uptr N cut (cell + BitVec.ofNat 64 i) ∧ ¬ Arena (cell + BitVec.ofNat 64 i))
    (exe : Executable) (rt : Runtime) (Ss : Nat) (L : DataMem → List (BitVec 64 × Nat))
    (O : List (BitVec 64 × Nat)) (hLa : ∀ d, AlignedWords (L d)) (hOa : AlignedWords O)
    (hreal : SinkStepsRealized exe rt Ss aT.sink (merkleJob p base units uptr N cut lh tabs Arena Free
      (merkleEff cx p base uptr N cut Arena a) (MerklePre cx p base uptr N cut Arena Free wt blk)) J H T wt
      aT.firstRow k blkR L O (Ctx.mStepsL (cstep cx p base uptr N cut Arena (fun _ ↦ a)) first0) l0
      ((merkleJob p base units uptr N cut lh tabs Arena Free (merkleEff cx p base uptr N cut Arena a)
        (MerklePre cx p base uptr N cut Arena Free wt blk)).Ready aT.firstRow aT.windowRows k blkR)
      (MerkleSame p Arena Free)) :
    SinkAdmissible exe rt Ss aT.sink (merkleJob p base units uptr N cut lh tabs Arena Free
      (merkleEff cx p base uptr N cut Arena a) (MerklePre cx p base uptr N cut Arena Free wt blk)) aT.firstRow k blkR
      σ T sc cell
      (aT.blockEff (merkleJob p base units uptr N cut lh tabs Arena Free (merkleEff cx p base uptr N cut Arena a)
        (MerklePre cx p base uptr N cut Arena Free wt blk)) k)
      (MerkleSame p Arena Free)
      ((merkleJob p base units uptr N cut lh tabs Arena Free (merkleEff cx p base uptr N cut Arena a)
        (MerklePre cx p base uptr N cut Arena Free wt blk)).Ready aT.firstRow aT.windowRows k blkR)
      (MerkleInv p base units uptr N cut lh tabs Arena Free) J H
      (aT.claimReady (merkleJob p base units uptr N cut lh tabs Arena Free (merkleEff cx p base uptr N cut Arena a)
        (MerklePre cx p base uptr N cut Arena Free wt blk)) k) Free rs wt := by
  subst hk
  have hEff := claimEff_eq (cx := cx) (p := p) (base := base) (units := units) (uptr := uptr) (N := N)
    (cut := cut) (lh := lh) (tabs := tabs) (Arena := Arena) (Free := Free) (a := a) (wt := wt) (blk := blk)
    aT hfirst
  have hEffF : claimEff (aT.blockEff (merkleJob p base units uptr N cut lh tabs Arena Free
      (merkleEff cx p base uptr N cut Arena a) (MerklePre cx p base uptr N cut Arena Free wt blk)) cx.sh.b) =
      fun c d ↦ (runSteps (Ctx.mStepsL (cstep cx p base uptr N cut Arena (fun _ ↦ a)) first0 c) (d, l0 c)).1 :=
    funext₂ hEff
  -- the worker's cell is off the header, the nodes and counters and `Arena`
  have hc : ∀ q, InRange cell 8 q → ¬ Hdr p q ∧ ¬ InBuilder base uptr N cut q ∧ ¬ Arena q := fun q hr ↦ by
    have := hcell _ hr
    rwa [← eq_add_of_inRange hr] at this
  have hHdrF : ∀ q, Hdr p q → ¬ Free q := fun q ⟨i, hi, e⟩ ↦ by rw [e]; exact (hL.hdr i hi).2.2
  -- the linearizable branch: the site's obligations from the window's quiet start
  have hlin : Linearizable ((merkleJob p base units uptr N cut lh tabs Arena Free
      (merkleEff cx p base uptr N cut Arena a) (MerklePre cx p base uptr N cut Arena Free wt blk)).Ready
        aT.firstRow aT.windowRows cx.sh.b blkR) (MerkleSame p Arena Free)
      (Ctx.mStepsL (cstep cx p base uptr N cut Arena (fun _ ↦ a)) first0) l0
      (claimEff (aT.blockEff (merkleJob p base units uptr N cut lh tabs Arena Free
        (merkleEff cx p base uptr N cut Arena a) (MerklePre cx p base uptr N cut Arena Free wt blk)) cx.sh.b)) T := by
    rw [hEffF]
    refine ⟨fun _ _ ↦ rfl, fun c n cs ht ι hι d hd ↦ ?_⟩
    obtain ⟨d0, x, hR, hq⟩ := quiet_of_window hL hfirst hwt hw0 hw hd
    obtain ⟨hob, -, -⟩ := merkle_obligations (cx := cx) (d0 := d0) (first := first0)
      (fun i hi ↦ ⟨(hL.hdr i hi).2.1, (hL.hdr i hi).2.2⟩) (simulates hL fun _ ↦ hfa) heldOk l0 held_l0 T
    exact hob.2 c n cs ht ι hι d (mpre_of_quiet hR hq)
  refine ⟨fun d q ↦ FlagsBlk p d q ∧ Arena q, fun q ↦ Arena q ∨ Free q ∨ PtrWord p q,
    fun _ q ↦ HdrW p q ∨ InBuilder base uptr N cut q, fun _ q ↦ ¬ InRange cell 8 q,
    ⟨MerkleSame.refl, fun _ _ h ↦ h.symm, fun _ _ _ h h' ↦ h.trans h', fun c d d' h ↦ ?_,
      fun d d' h q _ _ hP ↦ h.outside q (fun h' ↦ hP (.inl h')) (fun h' ↦ hP (.inr (.inl h')))
        fun h' ↦ hP (.inr (.inr h'))⟩,
    ⟨fun c d q hq ↦ ?_, fun c d d' h q hq ↦ ?_, fun c i hi ↦ ⟨fun hW ↦ ?_, fun hR ↦ hR (inRange_add hi)⟩⟩,
    fun d q h ↦ hH d q h.1 h.2,
    fun d d' hi hk hs ↦ inv_of_read hi hk fun q hq ↦ hs q fun ⟨_, hw⟩ ↦
      hw.elim (merkleRead_not_hdrW hi hq) (merkleRead_not_inBuilder hi hq),
    merkle_invSame base units uptr N cut lh tabs,
    merkle_readySame base units uptr N cut lh tabs _ (Pre := MerklePre cx p base uptr N cut Arena Free wt blk)
      (fun _ _ _ _ h hp ↦ merklePre_same hL hF h hp) aT cx.sh.b,
    ⟨fun d d' hi hk hs ↦ inv_of_read_free hL hi hk fun q hq ↦ hs q (hi.1 q (merkleRead_own hq)).2.1,
      fun c d d' hr _ hs ↦ ?_, fun c d d' hs q hq ↦ ?_⟩,
    hJrt, fun _ q hq ↦ hJ q hq,
    .inr ⟨MLoc, Ctx.mStepsL (cstep cx p base uptr N cut Arena (fun _ ↦ a)) first0, l0, L, O, hlin,
      ⟨MQ cx p base units uptr N cut lh tabs Arena Free first0 wt,
        fun d hd ↦ mq_of_window hL hfirst hwt hw0 hw hd, fun _ hs ↦ hs.1, fun c hc f hf s hs ↦ ?_,
        fun c c' hc hc' hap f hf s hs hr ↦ ?_⟩, hLa, hOa, hreal⟩⟩
  · -- `congr`
    rw [hEff, hEff]; exact eff_same hL hF hfa first0 c h
  · -- a claim writes its footprint and the flags' block of `Arena`
    beta_reduce at hq
    rw [hEff] at hq ⊢
    by_cases hB : FlagsBlk p (runSteps (Ctx.mStepsL (cstep cx p base uptr N cut Arena (fun _ ↦ a)) first0 c)
      (d, l0 c)).1 q
    · have hA : ¬ Arena q := fun ha ↦ hq (.inr ⟨hB, ha⟩)
      by_cases hg : MerkleInst.Good cx p Arena d
      · rcases eff_flagsBlk_cases hL hfa.2 first0 c d hB with hB0 | ⟨i, hi, rfl⟩
        · refine absurd ?_ hA
          rw [eq_add_of_inRange hB0.2]
          exact (hg hB0.1).1.2 _ hB0.2
        · exact absurd (hfa.2 i hi) hA
      · show (runSteps ((claimLabels first0 c).map (cstep cx p base uptr N cut Arena (fun _ ↦ a) c))
          (d, fun _ ↦ none)).1.get? q = d.get? q
        rw [steps_bad hg c]
    · exact eff_footB hL hfa.2 first0 c d q fun h ↦ h.elim (fun h ↦ hq (.inl (.inl h)))
        fun h ↦ h.elim (fun h ↦ hq (.inl (.inr h))) hB
  · -- what a claim writes depends only on all but the cell
    rw [hEff, hEff]
    refine eff_agree (X := fun q ↦ ¬ InRange cell 8 q) (fun q hh hr ↦ (hc q hr).1 hh)
      (fun q hb hr ↦ (hc q hr).2.1 hb) (fun q ha hr ↦ (hc q hr).2.2 ha) first0 c (fun q hq ↦ h q (.inl hq)) q
      fun hr ↦ ?_
    rcases hq with hq | hq
    · exact (hc q hr).1 (hdr_of_hdrW hq)
    · exact (hc q hr).2.1 hq
  · rcases hW with hW | hW
    · exact (hcell i hi).1 (hdr_of_hdrW hW)
    · exact (hcell i hi).2.1 hW
  · -- `FreeFrame`'s readiness: a change of the scratch cells is a renaming, the flags in `Arena` (`Pre`)
    by_cases hcs : c.start < c.stop
    · have hr' := hr
      dsimp only [TransformArgs.claimReady, merkleJob] at hr'
      obtain ⟨-, -, -, d0, x, hR, -⟩ := hr' c.start le_rfl hcs
      exact merkle_readySame base units uptr N cut lh tabs _ (Pre := MerklePre cx p base uptr N cut Arena Free wt blk)
        (fun _ _ _ _ h hp ↦ merklePre_same hL hF h hp)
        aT cx.sh.b c d d' (same_of_free (cx := cx) hL hAF (fun ho ↦ ⟨(hR.2.2.2.1 ho).1, (hR.2.2.2.1 ho).2.1⟩) hs) hr
    · intro i h1 h2; omega
  · -- what a claim writes outside the scratch cells does not depend on them
    rw [hEff, hEff]
    exact eff_agree (X := fun q ↦ ¬ Free q) (fun q hh ↦ hHdrF q hh) hF hAF first0 c
      (fun q hq ↦ (hs q hq).symm) q hq
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hf
    exact mq_step hL hfa hw0 hw hc (Ctx.mem_claimBlocks_of_labels ht) hs
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hf
    exact ready_step hL hfa hN hfirst hw0 hw hc hc' hap (Ctx.mem_claimBlocks_of_labels ht) hs hr

end

end

#guard_axioms quiet_of_window
#guard_axioms mq_step
#guard_axioms ready_step
#guard_axioms merkle_invFrameB
#guard_axioms merkle_sinkAdmissible

end ProverAsm.Contract.Commit.Merkle
