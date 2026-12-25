module

public import ProverX64V3Clmul.Ntt.Transform.ValDpSeg
public import ProverX64V3Clmul.Ntt.Transform.ValDpPre
public import ProverX64V3Clmul.Ntt.Transform.ValGaOut
public import ProverX64V3Clmul.Ntt.Transform.ValGaWin
public import ProverX64V3Clmul.Ntt.Transform.ValHoJob
public import ProverX64V3Clmul.Ntt.Transform.ValHoEnd
public import ProverAsm.Runtime.Sites.NttDrivers

/-!
# The deep pass's end: the model and the fact at `c1158`

The parts of `Call.seg_dp`'s `hout` (slice (iii)) that do not read the dispatch's run.

The model:

- `Call.s3_replicas`: on `transform`'s lane-major message the stages before the deep pass leave the source's
  replicas (`transform_s3_replicas`). So the model's deep pass is `in_place` (`deepInPlace`), never
  `with_message`.
- `Call.s4_inPlace`: with a deep pass, the model's window after `transform` (`Call.s4`) is `deepInPlace`'s on the
  window `replicate` left (`Call.s3`), its sink and its defer flag both the plan's `fuses_rows`.
- `Call.dp_modelNF`: not fusing rows, the deep claims' buffer-level run over a tiling, in index order
  (`deepInPlace_site`), is `Call.s4` on the window. With no deep pass (`has_deep` false) the layers are none and
  `Call.s4` is `Call.s3`'s window (`Call.s4_noDeep`).
- `Call.dp_modelF`: fusing rows, the model defers: `Call.s4` is `Call.s3`'s window (`deepInPlace_eq`).

The window:

- `Call.dp_runClaims_winEq`: the model's deep claims keep two buffers equal on the window equal on it
  (`Call.dp_foldl_winEq`, `ValDpRace`). With `Call.dp_run_eq` (`ValDpRace`: the claims `Call.dpEffS` write the
  window back once with the model's claims on the window read once) this gives the window after the no-sink
  dispatch.
- `Pre.dp_dvd`: not fusing rows, the window is the domain from row `0` (`Pre.win_dom`), so `2^log_task` divides
  its first row and its rows.

The return's window, fusing rows:

- `Call.final` is then `beforeDeepAt`: the layers before `deep_start`, the window `transform` keeps. The deep
  layers' rows go to the sink, `codewordAt` (`blockRows`, in `Call.DoneAt`'s `sinkRun`), not to the window.
- `Call.dp_finF`: a window holding `Call.s4` holds `Call.final` (`Call.winAt_final_s4`), its side conditions from
  `TransformPre` (the window the domain, or its half when the plan rebuilds from the lanes) and `2^log_task`
  dividing the window's first row and its rows.
- `Call.kL_fuses`: fusing rows, the sink's block size (`Call.kL`) is `log_task`.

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


/-! ## The model's deep pass -/

section
variable {c : Call}

/-- A source that is the replicas by `Source.isReplicas` is `.replicas`. -/
theorem Source.eq_replicas {s : Source} (h : s.isReplicas = true) : s = .replicas := by
  cases s <;> first | rfl | cases h

/-- **On the lane-major message, `replicate` leaves the source's replicas** (`transform_s3_replicas`), on a pool
of `transform`'s threads. -/
theorem Call.s3_replicas {pool : Pool} (hT : pool.threads = c.T) (f z : ProverAsm.Model.Ntt.Buf) :
    (c.s3 pool f z).1 = .replicas := by
  have h := transform_s3_replicas pool c.a.N c.a.numNtts c.a.firstRow c.a.windowRows c.a.start c.a.msg.toArray
    c.a.nLanes (f, z, []) ((c.s1 f).2, z)
  rw [hT] at h
  exact Source.eq_replicas h

/-- **With a deep pass, the model's window after `transform` is `in_place`'s** on the window `replicate` left
(`Call.s3`), its sink and its defer flag the plan's `fuses_rows` (`transform` with the sink set and `defer`, the
source the replicas: `Call.s3_replicas`); the hand-over after it does not change the window. -/
theorem Call.s4_inPlace {pool : Pool} (hT : pool.threads = c.T) (hd : c.plan.hasDeep = true)
    (f z : ProverAsm.Model.Ntt.Buf) :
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
  rw [e, c.s3_replicas hT f z]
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
    (f z : ProverAsm.Model.Ntt.Buf) {cs : List Claim} (ht : Tiles c.T 0 c.dpN cs) :
    c.WinEq (runClaims (loopEff (ownEff (deepOwn c.dpL c.dpK0) c.dpG)) cs (c.s3 pool f z).2) (c.s4 pool f z) := by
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
    rw [ite_eq_right Bool.false_ne_true, h0]
    rfl

/-- **Fusing rows, the model defers**: `Call.s4` is `replicate`'s window (`Call.s3`) on the window
(`Call.s4_inPlace`, `deepInPlace_eq` deferred), for `2^log_task` dividing the window's first row and its rows. -/
theorem Call.dp_modelF (h : Pre c) (hfr : c.plan.fusesRows = true)
    (hdv : 2 ^ c.dpLt ∣ c.a.firstRow ∧ 2 ^ c.dpLt ∣ c.a.windowRows) {pool : Pool} (hT : pool.threads = c.T)
    (f z : ProverAsm.Model.Ntt.Buf) : c.WinEq (c.s3 pool f z).2 (c.s4 pool f z) := by
  have hds := h.dp_deepStart_le
  intro r hr l hl
  rw [c.s4_inPlace hT (Call.hasDeep_of_fuses hfr) f z]
  have k1 := (deepInPlace_eq c.plan c.dpLt c.a.firstRow c.a.windowRows c.plan.fusesRows c.plan.fusesRows
    (Plan.logSub_le_logTask c.T c.plan) (Plan.logTask_le c.T c.plan hds) hds hdv.1 hdv.2
    ((c.s3 pool f z).2, (c.s2 pool f z).2.2, [])).1 (c.a.firstRow + r) l (Nat.le_add_right _ _)
    (Nat.add_lt_add_left hr _)
  refine Eq.symm (k1.trans ?_)
  exact ite_eq_left hfr

end

/-! ## The model's claims on the window, and the return's window -/

section
variable [Kraken.Labels] {c : Call}

omit [Kraken.Labels] in
/-- **The model's deep claims keep two buffers equal on the window equal on it** (`Call.dp_foldl_winEq`, claim by
claim). -/
theorem Call.dp_runClaims_winEq (hfr : 2 ^ c.dpL ∣ c.a.firstRow) (hheld : 2 ^ c.dpL ∣ c.a.windowRows) :
    ∀ (cs : List Claim) {f g : ProverAsm.Model.Ntt.Buf}, c.WinEq f g →
      c.WinEq (runClaims (loopEff (ownEff (deepOwn c.dpL c.dpK0) c.dpG)) cs f)
        (runClaims (loopEff (ownEff (deepOwn c.dpL c.dpK0) c.dpG)) cs g)
  | [], _, _, he => he
  | cl :: cs, _, _, he =>
    Call.dp_runClaims_winEq hfr hheld cs (c.dp_foldl_winEq hfr hheld (List.range' cl.start (cl.stop - cl.start)) he)

omit [Kraken.Labels] in
/-- **Fusing rows, the sink's block size is `log_task`** (`blockLog_eq`: `Plan::log_task` when the plan fuses rows). -/
theorem Call.kL_fuses (hfr : c.plan.fusesRows = true) : c.kL = c.dpLt := by
  show c.a.blockLog c.T = c.dpLt
  rw [ProverAsm.Contract.Commit.BlockLog.blockLog_eq]
  exact ite_eq_left hfr

end

section
variable [Host] {c : Call}

/-- **A window holding the model's `transform` holds `Call.final`** (`Call.winAt_final_s4`), for `2^log_task`
dividing the window's first row and its rows. The other side conditions are `TransformPre`'s: `num_ntts` positive
(the lanes), the window the domain from row `0`, or its half (from a multiple of it) when the plan rebuilds from the
lanes (`rebuildsFromLanes_iff`), so it reads the lanes; `2^(N - start)` divides both as `start ≥ 1`. Fusing rows,
`Call.final` is the window before the deep layers (`beforeDeepAt`), which the model keeps (it defers). -/
theorem Call.dp_finF (h : Pre c) (hdv : 2 ^ c.dpLt ∣ c.a.firstRow ∧ 2 ^ c.dpLt ∣ c.a.windowRows) {pool : Pool}
    (hT : pool.threads = c.T) {f z : ProverAsm.Model.Ntt.Buf} {dm : DataMem} (hw : c.WinAt (c.s4 pool f z) dm) :
    c.WinAt c.final dm := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, -, -, -, hs1, hsN, -, hrows, hmod, hfl, -, -, -, -, -, -, -,
    hnl, hnn, -⟩ := h.pre
  have hk : c.a.N - c.a.start ≤ c.a.N - 1 := by omega
  have hwin : (c.a.firstRow = 0 ∧ c.a.windowRows = 2 ^ c.a.N) ∨
      (c.a.windowRows = 2 ^ (c.a.N - 1) ∧ c.plan.readsLanes = true) := by
    rcases hrows with he | ⟨he, hr⟩
    · refine .inl ⟨?_, he⟩
      rw [he] at hfl
      generalize 2 ^ c.a.N = P at hfl
      omega
    · have h1 := (ProverAsm.Contract.Commit.BlockLog.rebuildsFromLanes_iff _ _ _ _).2 hr
      simp only [Plan.rebuildsFromLanes, Bool.and_eq_true] at h1
      exact .inr ⟨he, h1.1⟩
  have hfh : 2 ^ (c.a.N - c.a.start) ∣ c.a.firstRow ∧ 2 ^ (c.a.N - c.a.start) ∣ c.a.windowRows := by
    rcases hwin with ⟨h0, he⟩ | ⟨he, -⟩
    · exact ⟨by rw [h0]; exact Nat.dvd_zero _, by rw [he]; exact Nat.pow_dvd_pow 2 (Nat.sub_le _ _)⟩
    · have hd : c.a.windowRows ∣ c.a.firstRow := Nat.dvd_of_mod_eq_zero hmod
      rw [he] at hd
      exact ⟨(Nat.pow_dvd_pow 2 hk).trans hd, by rw [he]; exact Nat.pow_dvd_pow 2 hk⟩
  refine c.winAt_final_s4 h (by omega) hfh.1 hfh.2 (fun pool' hT' ↦ ?_) (fun pool' hT' ↦ ?_) hT hw
  · rcases hwin with h0 | ⟨-, hr⟩
    · exact .inl h0
    · exact .inr ⟨_, _, rfl, by rw [hT']; exact hr⟩
  · rw [hT']
    exact hdv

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
