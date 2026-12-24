module

public import ProverX64V3Clmul.Ntt.Transform.ValHoRun
public import ProverX64V3Clmul.Ntt.Transform.ValHoDrain
public import ProverX64V3Clmul.Ntt.Transform.ValPM

/-!
# The hand-over's end: the sink's calls against the model's run

`Call.ho_model`: the model's part of the hand-over's end. At the dispatch's entry `m` the job is ready for the
window (`Call.preS`), and `m` agrees on the sink's bytes `J` and on its heap's blocks with `e0`, a memory that is
the entry's up to `Same` (the head's `Call.DoneAt` with no block handed to the sink). The claims of a tiling, in
any order, leave `dd` up to `Same`. Then `dd` is the sink's calls on the window's blocks from the entry up to
`Same` (`sinkRun`), but for bytes `G` where `m` and `e0` differ, off `J` and off the heap's blocks in `dd`; and
the blocks are the window's (`Blocks`).

The proof runs the sink's calls from `m` against the same calls from `e0` (`sinkSeq_run_rel`, each call finding
its block's `Pre` by `callPre_of_steps`), then carries `Same` from `e0` to the entry (`runClaims_congr`).
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 hiding rcAddr
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.TransformJobs LeanVM.Parameters

@[expose] public section

namespace Call
variable (c : Call)

/-- The window's block of task `i`: its first row. -/
abbrev blkF (i : Nat) : Nat := c.a.firstRow + i * 2 ^ c.kL

/-- The blocks the claims `π` hand the sink, in order. -/
abbrev hoBs (π : List Claim) : List Nat := (π.flatMap tasksOf).map c.blkF

end Call

section
variable {c : Call}

/-- A task below `rows / 2^k` has its block's first row below `rows`. -/
theorem mul_lt_of_lt_div' {i rows k : Nat} (hi : i < rows / 2 ^ k) : i * 2 ^ k < rows := by
  have h1 : (i + 1) * 2 ^ k ≤ rows / 2 ^ k * 2 ^ k := Nat.mul_le_mul_right _ hi
  have h2 := Nat.div_mul_le_self rows (2 ^ k)
  have h3 := Nat.two_pow_pos k
  rw [Nat.succ_mul] at h1
  omega

/-- **The hand-over's model run**: from the dispatch's entry `m`, the job ready for the window and agreeing with
`e0` (the entry's memory up to `Same`) on `J` and on the heap's blocks, the claims `π` (an order of a tiling of
the window's tasks) leaving `dd` up to `Same`: `dd` is the sink's calls on the window's blocks from the entry up
to `Same`, but for bytes `G` where `m` and `e0` differ, off `J` and off `dd`'s heap; and the blocks are the
window's. -/
theorem Call.ho_model {x : HoLinW} (hx : c.HoLinOk x) {Out : BitVec 64 → Prop} (hs : SinkSeq c.j c.J c.H Out)
    (hst : c.j.Steps) {e0 m dd : DataMem} (he0 : c.j.Same e0 c.m0.dmem)
    (hm : ∀ p, c.J p ∨ ProverAsm.Statement.Commit.X64.HeapAt c.H m p → m.get? p = e0.get? p) (hready : c.preS m)
    (hfit : ∀ i < c.a.windowRows / 2 ^ c.kL, c.j.Fits c.kL (c.blkF i) (2 ^ c.kL * c.a.numNtts) m)
    (hdvd : 2 ^ c.kL ∣ c.a.firstRow) (hrows : c.a.windowRows % 2 ^ c.kL = 0)
    (hpos : 0 < c.a.windowRows / 2 ^ c.kL) {cs π : List Claim} (ht : Tiles c.T 0 (c.a.windowRows / 2 ^ c.kL) cs)
    (hp : π.Perm cs) (hdd : c.j.Same dd (runClaims c.hoEff π m)) :
    ∃ (e : DataMem) (G : BitVec 64 → Prop),
      c.j.Same e (sinkRun c.j.eff c.a.N c.a.start c.a.numNtts c.kL c.a.lane (c.hoBs π) c.m0.dmem) ∧
      (∀ p, G p → m.get? p ≠ e0.get? p) ∧ (∀ p, G p → ¬ c.J p ∧ ¬ ProverAsm.Statement.Commit.X64.HeapAt c.H dd p) ∧ SameOutside e dd G ∧
      Blocks c.a.firstRow c.a.windowRows c.kL (c.hoBs π) := by
  set X : Nat → List K := fun i ↦ blockRows c.a.N c.a.start c.a.numNtts c.kL c.a.lane (c.blkF i) with hX
  have hperm := tiles_tasks_perm ht hp
  -- the claims' effects and the model's run are the sink's calls on the tasks
  have hrun : ∀ d, runClaims c.hoEff π d = callRun c.j c.blkF X (π.flatMap tasksOf) d := fun d ↦
    runClaims_claimEff _ π d
  have hsink : sinkRun c.j.eff c.a.N c.a.start c.a.numNtts c.kL c.a.lane (c.hoBs π) c.m0.dmem =
      runClaims c.hoEff π c.m0.dmem := by
    rw [hrun, sinkRun_map]
    rfl
  -- each call finds its block's `Pre`
  obtain ⟨hinv, hnd, hpre⟩ := hready
  have hcp : CallPre c.j c.blkF X (π.flatMap tasksOf) m := by
    refine callPre_of_steps hst (k := c.kL) c.blkF X _ m (nodup_blocks (hperm.nodup_iff.mpr List.nodup_range))
      hinv fun i hi ↦ ?_
    have hi' : i < c.a.windowRows / 2 ^ c.kL := List.mem_range.mp (hperm.mem_iff.mp hi)
    have hlt := mul_lt_of_lt_div' hi'
    refine ⟨Nat.dvd_add hdvd (Nat.dvd_mul_left _ _), hnd _ (Nat.le_add_right _ _) (by unfold Call.blkF; omega), ?_, hpre i hi'⟩
    have hl : (X i).length = 2 ^ c.kL * c.a.numNtts := by simp [hX, blockRows]
    rw [hl]
    exact hfit i hi'
  -- the calls from `m` against the calls from `e0`
  obtain ⟨i0, is, his⟩ : ∃ i0 is, π.flatMap tasksOf = i0 :: is := by
    match h : π.flatMap tasksOf with
    | [] =>
      have := hperm.length_eq
      rw [h, List.length_range, List.length_nil] at this
      omega
    | i0 :: is => exact ⟨i0, is, rfl⟩
  rw [his] at hcp hrun
  obtain ⟨G, hGG, hGJ, d, hd, hdo⟩ := sinkSeq_run_rel hs c.blkF X i0 is (fun p ↦ m.get? p ≠ e0.get? p) m e0 hcp
    (fun p hp ↦ ⟨fun hJ ↦ hp (hm p (.inl hJ)), fun hH ↦ hp (hm p (.inr hH))⟩)
    ⟨e0, hs.refl e0, fun p hp ↦ not_not.mp hp⟩ dd (by rw [← hrun]; exact hdd)
  refine ⟨d, G, ?_, hGG, hGJ, hdo, ?_⟩
  · -- `Same` from `e0` to the entry
    rw [hsink]
    have hc : c.j.Same (runClaims c.hoEff π e0) (runClaims c.hoEff π c.m0.dmem) :=
      runClaims_congr hx.hu.congr π he0
    rw [hrun e0] at hc
    exact hx.hu.trans _ _ _ hd hc
  · exact blocks_of_tasks hperm hrows

end

/-! ## The fact after the hand-over -/

section
variable [Kraken.Labels] {c : Call} {g : Nat → BitVec 64} {d0 d : MachineData}

/-- **Across the hand-over's dispatch, the base part**: the ghosts are kept. -/
theorem BaseAt.ho_hop (h : BaseAt c 1231 g d0) (hdf : d.df = false) : BaseAt c 1417 g d :=
  ⟨⟨hdf, h.b0.logd, h.b0.num⟩, fun _ ↦ h.g22 (by decide), fun _ ↦ h.g23 (by decide),
    fun h' ↦ absurd h' (by decide), fun _ ↦ h.g25 (by decide), fun _ ↦ h.g26 (by decide),
    fun _ ↦ h.g27 (by decide), fun h' ↦ absurd h' (by decide), fun h' ↦ absurd h' (by decide),
    fun h' ↦ absurd h' (by decide), fun h' ↦ absurd h' (by decide), fun h' ↦ absurd h' (by decide),
    fun h' ↦ absurd h' (by decide), fun _ ↦ h.g40 (by decide),
    fun _ h' ↦ absurd h' (by decide), fun h' ↦ absurd h' (by decide), fun h' ↦ absurd h' (by decide),
    SegAt.none (by decide), SrcF.none (by decide)⟩

/-- **The fact after the hand-over** (`c1417`): the base part kept from `c1231` (`BaseAt.ho_hop`), and the
phase-memory part the return's, `Call.Ends`: the dispatches' facts with the blocks handed to the sink, the job's
heap, the blocks the window's, the window holding its final rows, `IN_TASK` clear. -/
theorem Call.ho_fact1417 (h1231 : fact c c.pm 1231 g d0) (hdf : d.df = false) (hE : c.Ends d) :
    fact c c.pm 1417 g d := by
  obtain ⟨⟨-, hb⟩, h, h17, h8, -⟩ := h1231
  refine ⟨⟨by decide, hb.ho_hop hdf⟩, h, h17, h8, ?_⟩
  rw [c.memAt_eq (i := 1417) (by decide)]
  exact hE

end

end

end ProverX64V3Clmul.Ntt.Transform
