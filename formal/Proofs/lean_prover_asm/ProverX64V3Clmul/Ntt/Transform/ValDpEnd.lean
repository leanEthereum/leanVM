module

public import ProverX64V3Clmul.Ntt.Transform.ValDpSeg
public import ProverX64V3Clmul.Ntt.Transform.ValDpPre
public import ProverX64V3Clmul.Ntt.Transform.ValGaOut
public import ProverX64V3Clmul.Ntt.Transform.ValGaWin
public import ProverX64V3Clmul.Ntt.Transform.ValHoJob
public import ProverAsm.Runtime.Sites.NttDrivers

/-!
# The deep pass's end: the model and the fact at `c1158`

The parts of `Call.seg_dp`'s `hout` (slice (iii)) that do not read the dispatch's run.

The model:

- `Call.s3_replicas`: on `transform`'s lane-major message the stages before the deep pass leave the source's
  replicas. So the model's deep pass is `in_place` (`deepInPlace`), never `with_message`.
- `Call.s4_inPlace`: with a deep pass, the model's window after `transform` (`Call.s4`) is `deepInPlace`'s on the
  window `replicate` left (`Call.s3`), its sink and its defer flag both the plan's `fuses_rows`.
- `Call.dp_modelNF`: not fusing rows, the deep claims' buffer-level run over a tiling, in index order
  (`deepInPlace_site`), is `Call.s4` on the window. With no deep pass (`has_deep` false) the layers are none and
  `Call.s4` is `Call.s3`'s window (`Call.s4_noDeep`).
- `Call.dp_modelF`: fusing rows, the model defers: `Call.s4` is `Call.s3`'s window (`deepInPlace_eq`).

The window:

- `Call.winAt_dpRun`: not deferred and with no sink, the claims' memory-level effect (`deepTaskEff`) on a window
  holding `V` leaves it holding the buffer-level run on `V`. Each task writes the whole window back
  (`writeWin`); its rows are the layers from `deep_start` on its own block, which read only the window
  (`layers_congr_win`, the window whole blocks of `2^log_task` rows).
- `Pre.dp_dvd`: not fusing rows, the window is the domain from row `0` (`Pre.win_dom`), so `2^log_task` divides
  its first row and its rows.

The fact:

- `BaseAt.dp_hop`, `Call.dp_fact1158`: across the dispatch the ghosts are kept; the fact at `c1158` is the base part
  and the phase-memory part of phase `4` (`Call.PhN 4`).
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Model.Ntt LeanVM.Parameters ProverX64V3Clmul.DispKit
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.TransformJobs

@[expose] public section

namespace Call
variable [Kraken.Labels] (c : Call)

/-- The deep layers, from `deep_start` to `log_d` (`deepTaskEff`'s). -/
abbrev dpG : Buf → Buf :=
  layers (AdditiveNtt.standard c.plan.logD).twiddle c.plan.logD c.plan.deepStart (c.plan.logD - c.plan.deepStart)

/-- The owner of a row in the deep pass: its block of `2^log_task` rows, less the window's first task. -/
abbrev dpOwn : Nat → Option Nat := deepOwn c.dpLt (c.a.firstRow / 2 ^ c.dpLt)

/-- The deep claims on the model's buffer: each task sets its block's rows to the deep layers. -/
abbrev dpBody : Claim → Buf → Buf := loopEff (ownEff c.dpOwn c.dpG)

/-- The deep claims' effect with no sink and not deferred (`Call.dpEff` when the plan does not fuse rows). -/
abbrev dpEffN : Claim → DataMem → DataMem :=
  loopEff (deepTaskEff c.plan c.dpLt c.a.firstRow c.a.windowRows c.a.w none false)

end Call

/-! ## The model's deep pass -/

section
variable {c : Call}

/-- **On the lane-major message, `replicate` leaves the source's replicas**: a plan that reads the lanes has a
gathered pass, whose source is the replicas after it; else the transpose leaves `inPlace`, which `replicate` turns
into the replicas (`transform_defer_lanes`'s argument). -/
theorem Call.s3_replicas (pool : Pool) (f z : Buf) : (c.s3 pool f z).1 = .replicas := by
  unfold Call.s3 Call.s2 Call.s1 Call.msrc
  rw [gatheredPasses_fst]
  unfold prepSource
  by_cases hr : c.plan.readsLanes = true
  · simp only [gathered_ne_nil_of_readsLanes hr, ↓reduceIte, hr]
    rfl
  · simp only [hr, Bool.false_eq_true, ↓reduceIte]
    split <;> rfl

/-- **With a deep pass, the model's window after `transform` is `in_place`'s** on the window `replicate` left
(`Call.s3`), its sink and its defer flag the plan's `fuses_rows` (`transform` with the sink set and `defer`, the
source the replicas: `Call.s3_replicas`); the hand-over after it does not change the window. -/
theorem Call.s4_inPlace {pool : Pool} (hT : pool.threads = c.T) (hd : c.plan.hasDeep = true) (f z : Buf) :
    c.s4 pool f z = (deepInPlace (AdditiveNtt.standard c.a.N) c.plan (c.plan.logTask c.T) c.a.firstRow
      c.a.windowRows c.plan.fusesRows c.plan.fusesRows ((c.s3 pool f z).2, (c.s2 pool f z).2.2, [])).1 := by
  have e : c.s4 pool f z = (match (c.s3 pool f z).1 with
      | .rows m => deepWithMessage (AdditiveNtt.standard c.a.N) c.plan (c.plan.logTask c.T) m (c.a.N - c.a.start)
          true (true && c.plan.fusesRows) (pool.chunks (2 ^ (c.a.N - c.plan.logTask c.T)))
          ((c.s3 pool f z).2, (c.s2 pool f z).2.2, [])
      | _ => deepInPlace (AdditiveNtt.standard c.a.N) c.plan (c.plan.logTask c.T) c.a.firstRow c.a.windowRows
          (true && c.plan.fusesRows) (true && (true && c.plan.fusesRows) && (c.s3 pool f z).1.isReplicas)
          ((c.s3 pool f z).2, (c.s2 pool f z).2.2, [])).1 := by
    unfold Call.s4 transform
    simp only [hT, show (Plan.new c.T c.a.N c.a.numNtts c.a.start).hasDeep = true from hd, ↓reduceIte]
    split <;> rfl
  rw [e, c.s3_replicas pool f z]
  cases c.plan.fusesRows <;> rfl

end

section
variable [Kraken.Labels] {c : Call}

/-- **Not fusing rows, `2^log_task` divides the window's first row and its rows**: the window is the domain from
row `0` (`Pre.win_dom`), and `log_task ≤ log_d`. -/
theorem Pre.dp_dvd (h : Pre c) (hnf : c.plan.fusesRows = false) :
    2 ^ c.dpLt ∣ c.a.firstRow ∧ 2 ^ c.dpLt ∣ c.a.windowRows := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, -, -, -, -, hsN, -, -, -, hfl, -⟩ := h.pre
  have hw := h.win_dom hnf
  have h0 : c.a.firstRow = 0 := by
    rw [hw] at hfl
    generalize 2 ^ c.a.N = P at hfl
    omega
  have hlt : c.dpLt ≤ c.a.N := Plan.logTask_le c.T c.plan h.dp_deepStart_le
  exact ⟨by rw [h0]; exact Nat.dvd_zero _, by rw [hw]; exact Nat.pow_dvd_pow 2 hlt⟩

/-- **Not fusing rows, the deep claims over a tiling, in index order, leave the window as the model's `transform`**
(`Call.s4`), from `replicate`'s window (`Call.s3`): `deepInPlace_site` with no sink and not deferred, which
`Call.s4_inPlace` is with a deep pass; with none, the deep layers are none and `Call.s4` is `Call.s3`'s window
(`Call.s4_noDeep`, `deepInPlace_eq`). -/
theorem Call.dp_modelNF (h : Pre c) (hnf : c.plan.fusesRows = false) {pool : Pool} (hT : pool.threads = c.T)
    (f z : Buf) {cs : List Claim} (ht : Tiles c.T 0 c.dpN cs) :
    c.WinEq (runClaims c.dpBody cs (c.s3 pool f z).2) (c.s4 pool f z) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, -, -, -, -, hsN, -⟩ := h.pre
  have hdv := h.dp_dvd hnf
  have hds := h.dp_deepStart_le
  intro r hr l hl
  have hq1 : c.a.firstRow ≤ c.a.firstRow + r := Nat.le_add_right _ _
  have hq2 : c.a.firstRow + r < c.a.firstRow + c.a.windowRows := Nat.add_lt_add_left hr _
  have hsite := deepInPlace_site c.T c.a.N c.a.numNtts c.a.start c.a.firstRow c.a.windowRows hsN false hdv.1
    hdv.2 ht (Reorder.refl cs) ((c.s3 pool f z).2, (c.s2 pool f z).2.2, []) (c.a.firstRow + r) l hq1 hq2
  refine hsite.trans ?_
  by_cases hd : c.plan.hasDeep = true
  · -- the model runs `in_place` with no sink, not deferred
    rw [c.s4_inPlace hT hd f z, hnf]
    rfl
  · -- no deep pass: no layer from `deep_start`
    have hd' : c.plan.hasDeep = false := Bool.eq_false_iff.mpr hd
    rw [Call.s4_noDeep hT hd' f z]
    have h0 : c.plan.logD - c.plan.deepStart = 0 := by
      simp only [Plan.hasDeep, decide_eq_true_eq] at hd
      omega
    have k1 := (deepInPlace_eq c.plan c.dpLt c.a.firstRow c.a.windowRows false false
      (Plan.logSub_le_logTask c.T c.plan) (Plan.logTask_le c.T c.plan hds) hds hdv.1 hdv.2
      ((c.s3 pool f z).2, (c.s2 pool f z).2.2, [])).1 (c.a.firstRow + r) l hq1 hq2
    refine k1.trans ?_
    rw [if_neg Bool.false_ne_true, h0]
    rfl

/-- **Fusing rows, the model defers**: `Call.s4` is `replicate`'s window (`Call.s3`) on the window
(`Call.s4_inPlace`, `deepInPlace_eq` deferred), for `2^log_task` dividing the window's first row and its rows. -/
theorem Call.dp_modelF (h : Pre c) (hfr : c.plan.fusesRows = true)
    (hdv : 2 ^ c.dpLt ∣ c.a.firstRow ∧ 2 ^ c.dpLt ∣ c.a.windowRows) {pool : Pool} (hT : pool.threads = c.T)
    (f z : Buf) : c.WinEq (c.s3 pool f z).2 (c.s4 pool f z) := by
  have hds := h.dp_deepStart_le
  intro r hr l hl
  rw [c.s4_inPlace hT (Call.hasDeep_of_fuses hfr) f z]
  have k1 := (deepInPlace_eq c.plan c.dpLt c.a.firstRow c.a.windowRows c.plan.fusesRows c.plan.fusesRows
    (Plan.logSub_le_logTask c.T c.plan) (Plan.logTask_le c.T c.plan hds) hds hdv.1 hdv.2
    ((c.s3 pool f z).2, (c.s2 pool f z).2.2, [])).1 (c.a.firstRow + r) l (Nat.le_add_right _ _)
    (Nat.add_lt_add_left hr _)
  refine Eq.symm (k1.trans ?_)
  exact if_pos hfr

end

/-! ## The deep claims on the window -/

section
variable [Kraken.Labels] {c : Call}

/-- **A deep task's rows on the window read only the window**: the layers from `deep_start` at a row read its
block of `2^log_task` rows (`log_d - deep_start ≤ log_task`), which the window holds whole. -/
theorem Call.dpOwnEff_congr (h : Pre c) (hdv : 2 ^ c.dpLt ∣ c.a.firstRow ∧ 2 ^ c.dpLt ∣ c.a.windowRows)
    (i : Nat) {F V : Buf} (he : c.WinEq F V) : c.WinEq (ownEff c.dpOwn c.dpG i F) (ownEff c.dpOwn c.dpG i V) := by
  have hds := h.dp_deepStart_le
  intro r hr l hl
  simp only [ownEff]
  split
  · refine layers_congr_win (D := c.plan.logD) (m := c.dpLt) (L := c.plan.deepStart)
      (count := c.plan.logD - c.plan.deepStart) _ hdv.1 hdv.2 (Plan.logSub_le_logTask c.T c.plan) (by omega) F V l
      (fun q hq ↦ ?_) _ (inWin_iff.mpr ⟨r, hr, rfl⟩)
    obtain ⟨r', hr', rfl⟩ := inWin_iff.mp hq
    exact he r' hr' l hl
  · exact he r hr l hl

/-- **A deep task on a window holding `V`**, no sink and not deferred, leaves it holding the task on `V`: the task
writes the window back (`writeWin`) with its rows from the window (`Call.dpOwnEff_congr`). -/
theorem Call.winAt_dpTask (h : Pre c) (hdv : 2 ^ c.dpLt ∣ c.a.firstRow ∧ 2 ^ c.dpLt ∣ c.a.windowRows) (i : Nat)
    {V : Buf} {d : DataMem} (hw : c.WinAt V d) :
    c.WinAt (ownEff c.dpOwn c.dpG i V) (deepTaskEff c.plan c.dpLt c.a.firstRow c.a.windowRows c.a.w none false i d) := by
  show c.WinAt _ (writeWin d c.a.w c.a.numNtts c.a.firstRow c.a.windowRows
    (ownEff c.dpOwn c.dpG i (winBuf d c.a.w c.a.numNtts c.a.firstRow)))
  exact (Call.winAt_writeWin h.win_noWrap d _).of_eq (c.dpOwnEff_congr h hdv i hw.winEq)

/-- **A deep claim on a window holding `V`** leaves it holding the claim on `V` (`Call.winAt_dpTask`, task by task). -/
theorem Call.winAt_dpLoop (h : Pre c) (hdv : 2 ^ c.dpLt ∣ c.a.firstRow ∧ 2 ^ c.dpLt ∣ c.a.windowRows)
    (cl : Claim) : ∀ {V : Buf} {d : DataMem}, c.WinAt V d → c.WinAt (c.dpBody cl V) (c.dpEffN cl d) := by
  show ∀ {V : Buf} {d : DataMem}, c.WinAt V d →
    c.WinAt ((List.range' cl.start (cl.stop - cl.start)).foldl (fun V i ↦ ownEff c.dpOwn c.dpG i V) V)
      ((List.range' cl.start (cl.stop - cl.start)).foldl
        (fun d i ↦ deepTaskEff c.plan c.dpLt c.a.firstRow c.a.windowRows c.a.w none false i d) d)
  generalize List.range' cl.start (cl.stop - cl.start) = ts
  induction ts with
  | nil => exact fun hw ↦ hw
  | cons t ts ih => exact fun hw ↦ ih (c.winAt_dpTask h hdv t hw)

/-- **The deep claims on a window holding `V`**, in any order, no sink and not deferred, leave it holding the
claims on `V` (`Call.winAt_dpLoop`, claim by claim). -/
theorem Call.winAt_dpRun (h : Pre c) (hdv : 2 ^ c.dpLt ∣ c.a.firstRow ∧ 2 ^ c.dpLt ∣ c.a.windowRows) :
    ∀ (cs : List Claim) {V : Buf} {d : DataMem}, c.WinAt V d →
      c.WinAt (runClaims c.dpBody cs V) (runClaims c.dpEffN cs d)
  | [], _, _, hw => hw
  | cl :: cs, _, _, hw => Call.winAt_dpRun h hdv cs (c.winAt_dpLoop h hdv cl hw)

/-- Not fusing rows, the deep job's effect is `Call.dpEffN` (no sink, not deferred). -/
theorem Call.dpEff_nf (hnf : c.plan.fusesRows = false) : c.dpEff = c.dpEffN := by
  unfold Call.dpEff Call.dpEffN Call.dpSink
  rw [hnf]
  rfl

end

/-! ## The fact after the deep pass -/

section
variable [Kraken.Labels] {c : Call} {g : Nat → BitVec 64} {d0 d : MachineData}

/-- **Across the deep pass's dispatch, the base part**: the ghosts are kept. -/
theorem BaseAt.dp_hop (h : BaseAt c 1022 g d0) (hdf : d.df = false) : BaseAt c 1158 g d :=
  ⟨⟨hdf, h.b0.logd, h.b0.num⟩, fun _ ↦ h.g22 (by decide), fun _ ↦ h.g23 (by decide),
    fun h' ↦ absurd h' (by decide), fun _ ↦ h.g25 (by decide), fun _ ↦ h.g26 (by decide),
    fun _ ↦ h.g27 (by decide), fun h' ↦ absurd h' (by decide), fun h' ↦ absurd h' (by decide),
    fun h' ↦ absurd h' (by decide), fun h' ↦ absurd h' (by decide), fun h' ↦ absurd h' (by decide),
    fun h' ↦ absurd h' (by decide), fun _ ↦ h.g40 (by decide),
    fun _ h' ↦ absurd h' (by decide), fun h' ↦ absurd h' (by decide), fun h' ↦ absurd h' (by decide),
    SegAt.none (by decide), SrcF.none (by decide)⟩

/-- **The fact after the deep pass** (`c1158`): the base part kept from `c1022` (`BaseAt.dp_hop`), and the
phase-memory part phase `4`'s (`Call.PhN 4`): fusing rows, the return's (`Call.Ends`) with the read-only bytes as at
the entry; else between two dispatches with the window holding the model's `transform` (`Call.s4`). -/
theorem Call.dp_fact1158 (h1022 : fact c c.pm 1022 g d0) (hdf : d.df = false) (hP : c.PhN 4 d) :
    fact c c.pm 1158 g d := by
  obtain ⟨⟨-, hb⟩, h, h17, h8, -⟩ := h1022
  refine ⟨⟨by decide, hb.dp_hop hdf⟩, h, h17, h8, ?_⟩
  rw [c.memAt_eq (i := 1158) (by decide)]
  exact hP

end

end

end ProverX64V3Clmul.Ntt.Transform
