module

public import ProverX64V3Clmul.Ntt.Transform.ValDpEnd

/-!
# The deep pass's end: `Call.seg_dp`'s `hout`

`Call.dp_hout`: from the fact at `c1022` and the kit's end (`KitDone`), the fact at `c1158` (`Call.dp_fact1158`),
for any `drain`'s precondition `PreD`. It splits by the plan's `fuses_rows`, as `Call.dpBfD` and `Call.dpValK` do.

With no sink (`fuses_rows` false, the race-free route, `Call.dp_outNF`): between two dispatches with the window
holding the model's `transform` (`Call.Mid` of `Call.s4`). The dispatches' facts and `transform`'s heap cross the
dispatch outside the kit (`Call.DoneAt.kitJob`, as the transpose's and the gathered passes'): the output is the
window's words, `transform`'s writes, and the workers' `SCRATCH` cells; the job keeps the live blocks (`Keep` is
`True`). The window's words are the claims' over a tiling in index order (`JobVal`), up to worker `0`'s cell and
then `Eq`; the claims leave the window as the model (`Call.winAt_dpRun`, `Call.dp_modelNF`). The read-only bytes
and `IN_TASK` as in `Call.ga_out`.

What this route takes from the drain (`JobVal` at `Call.dpValK`'s no-sink branch, and the kit's `AtDoneK`):
- a tiling `cs` of the `held / 2^log_task` tasks, run in index order, and `e` with `SameAfterCell … Eq e
  (runClaims dpEff cs m)`;
- the window's bytes at the call's return `e`'s (off the cells and the runtime's memory);
- `Keep → NewLiveIn … []` (no block new and kept but a scratch line);
- from `AtDoneK`: the direction flag, `DispEff`'s `s1`, `s2`, `s3`, `k1`, `it`. The empty heap (`JobHeap … []`)
  is not used.

With a sink (`fuses_rows` true, the linearizable route): the return's (`Call.Ends`) with the read-only bytes as at
the entry. The model part is proved: the model defers (`Call.dp_modelF`), so the window holds `Call.s4` at the head,
hence `Call.final` (`hfinF`). The run's part is named, as the hand-over's `hDone` (`Call.ho_hout_of`):
- `hDoneF`: the dispatches' facts with the window's blocks handed to the sink (`Call.DoneAt` with blocks `bs`,
  `Call.HeapAt`, `Blocks`). OPEN: the deep counterpart of `Call.ho_done` (`ValHoSink`), from `JobValLin`'s
  permutation `π` (the claims' effect up to the sink's `Same`), `HeapOld` (as `HoHeapOld`), the sink's
  `SinkSeq`/`Steps`, and the deep rows of the window equal to the model's blocks (`deepRows (winBuf …) =
  blockRows … log_task`, needing `log_task = kL` when fusing rows).
- `hKeepF`: the deferred dispatch keeps the window's words and the read-only bytes. OPEN: the deep counterpart of
  `Call.ho_winKept`, from the claims' footprints (`J`, `Fresh`), `UpToBlocks` of the sink's `Same`, the heap off
  the window, and `J`, the heap and `Fresh` off the read-only regions.
- `hdvdF`: `2^log_task` divides the window's first row and its rows. Producer: slice (ii) (`DeepInPlaceSpec`'s
  premises at `Call.dpArgs`).
- `hfinF`: a window holding `Call.s4` holds `Call.final` (`Call.winAt_final_s4`'s side conditions on a plan that
  fuses rows). OPEN.
Besides, both routes: `hS`, `fsz + 8 ≤ S` (the kit's call's stack inside `transform`'s, `Call.kitStkK`), as the
hand-over's `Call.ho_hout_of`; producer: the segment's stack budget (`Sd + drainFrame + 8 + fsz ≤ S`).
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Model.Ntt LeanVM.Parameters ProverX64V3Clmul.DispKit
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.TransformJobs

@[expose] public section

/-! ## No sink: the race-free route -/

section
variable [Host] {c : Call} {K : DispSite} {k : Nat} {kc : DispCtx} {σc σ' : RtState}
  {lines lines' : Nat → BitVec 64 × Nat} {d0 : MachineData}

/-- **Across the deep pass's dispatch with no sink**: from the head, between two dispatches with the window holding
`replicate`'s window (`Call.s3`) and the read-only bytes as at the entry, to the end of a dispatch of the job whose
claims are the deep pass's with no sink, not deferred (`JobVal` of `Call.dpEff`, its output the window's words and
the cells): between two dispatches, the window holding the model's `transform` (`Call.s4`). -/
theorem Call.dp_outNF (h : Pre c) (hnf : c.plan.fusesRows = false) {pool : Pool} {f z : Buf}
    (hT : pool.threads = c.T) {stt : MachineState} (hkc : c.KitCtx kc) (hd : c.DoneAt [] σc lines d0)
    (hJH : c.HeapAt σc lines d0) (hw : c.WinAt (c.s3 pool f z).2 d0.dmem) (hro : c.RoAt d0.dmem)
    (hI : HeadInv K kc σc lines d0)
    (hA : AtDoneK K k kc σc lines (fun q ↦ c.dpWin q ∨ c.dpFree q)
      (JobVal c.T c.dpN c.dpEff (SameAfterCell (c.sc.tbs 0) c.sc.off Eq) (fun q ↦ c.dpWin q ∨ c.dpFree q)
        c.dpFree c.sc.tbs c.sc.off (fun _ ↦ []) True) d0 σ' lines' stt)
    (hStk : c.KitStk K kc d0) : c.Mid (c.s4 pool f z) stt.data := by
  obtain ⟨hD', hH'⟩ := Call.DoneAt.kitJob h hkc hd hJH hI hA trivial hStk fun q hq ↦
    hq.elim (fun hw ↦ .inl (.inr (.inl hw))) fun hc ↦ .inr hc
  obtain ⟨m, m', hv, -, hE⟩ := hA.eff
  obtain ⟨⟨cs, e, ht, ⟨e', hce, he'⟩, hval⟩, -, -⟩ := hv
  subst he'
  have hTk : kc.X.T = c.T := hkc.2.1
  have kept : ∀ q, c.ArgSafe q → stt.data.dmem.get? q = m'.dmem.get? q ∧ m.dmem.get? q = d0.dmem.get? q :=
    fun q hs ↦ ⟨hE.s3 q (hs.kit hkc hd hI hStk hE.k1).1, hE.s1 q (hs.kit hkc hd hI hStk hE.k1).1⟩
  have notCell : ∀ q, c.ArgSafe q → ¬ c.dpFree q := fun q hs ⟨i, hi, hc⟩ ↦
    hs.scr ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hc⟩
  have offBf : ∀ q, c.ArgSafe q → ¬ c.dpWin q → m'.dmem.get? q = m.dmem.get? q := by
    intro q hs hb
    refine hE.s2 q fun h1 ↦ ?_
    rcases h1 with h1 | h1 | h1 | h1 | h1
    · exact (hs.kit hkc hd hI hStk hE.k1).2 (.inl h1)
    · exact (hs.kit hkc hd hI hStk hE.k1).2 (.inr (.inl h1))
    · exact (hs.kit hkc hd hI hStk hE.k1).2 (.inr (.inr (.inl h1)))
    · exact h1.elim hb (notCell q hs)
    · exact (hs.kit hkc hd hI hStk hE.k1).2 (.inr (.inr (.inr h1)))
  have winSafe : ∀ q, c.dpWin q → c.ArgSafe q := fun q hq ↦ h.argSafe (.inl hq)
  -- the window at the call's entry
  have hwm : c.WinAt (c.s3 pool f z).2 m.dmem := hw.congr fun q hq ↦ (kept q (winSafe q hq)).2
  -- the claims on the window: the buffer-level claims
  have hwc := Call.winAt_dpRun h (h.dp_dvd hnf) cs hwm
  rw [← c.dpEff_nf hnf] at hwc
  -- the window's bytes at the end: the claims'
  have hout : ∀ q, c.dpWin q → stt.data.dmem.get? q = (runClaims c.dpEff cs m.dmem).get? q := by
    intro q hq
    have hs := winSafe q hq
    rw [(kept q hs).1, hval q (.inl hq) (notCell q hs) (fun hr ↦ (hs.kit hkc hd hI hStk hE.k1).2
      (.inr (.inr (.inr (hTk ▸ hr))))), hce q fun hc ↦ notCell q hs ⟨0, h.T_pos, hc⟩]
  refine ⟨σ', lines', hD', hH', ?_, (hwc.congr hout).of_eq (c.dp_modelNF h hnf hT f z ht), fun q hq ↦ ?_⟩
  · refine wordAt_one_of_get ?_
    show stt.data.dmem.get? (c.sc.tbs 0 + addrOf inTaskDtpoffLabel) = some 0
    rw [← hkc.2.2.2.2.1]
    exact hE.it
  · obtain ⟨hs, hnw'⟩ := h.argSafe_ro hq
    rw [(kept q hs).1, offBf q hs hnw', (kept q hs).2]
    exact hro q hq

/-- Not fusing rows, the deep dispatch's output's bytes are the window's words and the cells. -/
theorem Call.dpBfD_nf (hnf : c.plan.fusesRows = false) (d : MachineData) :
    c.dpBfD d = fun q ↦ c.dpWin q ∨ c.dpFree q := by
  funext q
  simp only [Call.dpBfD, hnf, Bool.false_eq_true, ↓reduceIte]

/-- Not fusing rows, the deep dispatch's site facts are the race-free route's (`JobVal`). -/
theorem Call.dpValK_nf (hnf : c.plan.fusesRows = false) :
    c.dpValK = JobVal c.T c.dpN c.dpEff (SameAfterCell (c.sc.tbs 0) c.sc.off Eq) (fun q ↦ c.dpWin q ∨ c.dpFree q)
      c.dpFree c.sc.tbs c.sc.off (fun _ ↦ []) True := by
  funext σ l σ' l' m m'
  simp only [Call.dpValK, hnf, Bool.false_eq_true, ↓reduceIte]

end

/-! ## The end -/

section
variable [Host] {c : Call}

/-- **The deep dispatch's end, as the hand-over's `hDone` sees it**: the caller's facts at the head, the kit's head
invariant and stack, and the kit's end, at the kit's context `transform`'s (worker `w0` the dispatcher). -/
def Call.DpEnd (c : Call) (k : Nat) (g : Nat → BitVec 64) (w0 : Nat) (σc : RtState)
    (lines : Nat → BitVec 64 × Nat) (σ' : RtState) (lines' : Nat → BitVec 64 × Nat) (d0 : MachineData)
    (st : MachineState) : Prop :=
  c.DpHd g (c.kctx w0) σc lines d0 ∧ HeadInv dpK (c.kctx w0) σc lines d0 ∧ c.KitStk dpK (c.kctx w0) d0 ∧
    AtDoneK dpK k (c.kctx w0) σc lines (c.dpBfD d0) c.dpValK d0 σ' lines' st

/-- **The deep pass's segment's end** (`Call.seg_dp`'s `hout`), for any `drain`'s precondition `PreD`: from the fact
at `c1022` and the kit's end, the fact at `c1158` (`Call.dp_fact1158`).

Not fusing rows: `Call.dp_outNF` on the race-free route (`Call.dpBfD_nf`, `Call.dpValK_nf`), the window at the head
`replicate`'s (`Call.PhN 3` at `c1022`).

Fusing rows: `Call.Ends` and the read-only bytes. The window at the head holds `Call.s4` (`Call.dp_modelF`, the
model deferred), so `Call.final` (`hfinF`), kept across the dispatch (`hKeepF`); `IN_TASK` clear (the join's); the
dispatches' facts with the window's blocks handed to the sink (`hDoneF`).

Named: `hS` (the kit's stack inside `transform`'s); fusing rows only: `hdvdF`, `hfinF`, `hDoneF`, `hKeepF`. -/
theorem Call.dp_hout {k : Nat} {PreD : RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop}
    (hS : fsz + 8 ≤ c.S)
    (hdvdF : c.plan.fusesRows = true → 2 ^ c.dpLt ∣ c.a.firstRow ∧ 2 ^ c.dpLt ∣ c.a.windowRows)
    (hfinF : c.plan.fusesRows = true → ∀ pool f z, pool.threads = c.T → ∀ dm, c.WinAt (c.s4 pool f z) dm →
      c.WinAt c.final dm)
    (hDoneF : ∀ g w0 σc lines σ' lines' d0 st, c.plan.fusesRows = true →
      c.DpEnd k g w0 σc lines σ' lines' d0 st →
      ∃ bs, c.DoneAt bs σ' lines' st.data ∧ c.HeapAt σ' lines' st.data ∧
        Blocks c.a.firstRow c.a.windowRows c.kL bs)
    (hKeepF : ∀ g w0 σc lines σ' lines' d0 st, c.plan.fusesRows = true →
      c.DpEnd k g w0 σc lines σ' lines' d0 st →
      (∀ q, c.dpWin q → st.data.dmem.get? q = d0.dmem.get? q) ∧ c.RoAt st.data.dmem) :
    ∀ g st d, At2 k c.m0 fsz c.Out (c.heap 1022) c1022 (fact c c.pm 1022) g st →
      KitDone dpK k c.Out (c.dpBfD st.data) c.dpValK PreD g (g 8) c.rt c.tpX
        (fun kc σ l d1 ↦ c.DpHd g kc σ l d1 ∧ d1 = st.data) d → fact c c.pm 1158 g d := by
  intro g st d hA hKD
  obtain ⟨kc, σc, lines, n, Sd, Sw, d0, σ', lines', hK, ⟨hHd, rfl⟩, hD⟩ := hKD
  have hHd' := hHd
  obtain ⟨h, ⟨w0, rfl⟩, -, hd, hJH, -, -⟩ := hHd
  -- the window at the head: `replicate`'s
  have hP := hA.p.2.2.2.2
  rw [c.memAt_eq (i := 1022) (by decide)] at hP
  obtain ⟨pool, f, z, hT, -, -, -, -, -, hw, hro⟩ := hP
  have hkc : c.KitCtx (c.kctx w0) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hStk : c.KitStk dpK (c.kctx w0) st.data :=
    c.kitStkK h rfl (by decide) hK.inv hkc hd rfl (by show c.S - fsz + fsz ≤ c.S; omega)
  have hP4 : (c.plan.fusesRows = true → c.Ends d ∧ c.RoAt d.dmem) ∧
      (c.plan.fusesRows = false → ∃ pool f z, pool.threads = c.T ∧ c.Mid (c.s4 pool f z) d) := by
    refine ⟨fun hfr ↦ ?_, fun hnf ↦ ?_⟩
    · -- the sink's route: the model defers, the run's part named
      have hE0 : c.DpEnd k g w0 σc lines σ' lines' st.data _ := ⟨hHd', hK.inv, hStk, hD⟩
      obtain ⟨bs, hDn, hHp, hBl⟩ := hDoneF g w0 σc lines σ' lines' st.data _ hfr hE0
      obtain ⟨hkw, hro'⟩ := hKeepF g w0 σc lines σ' lines' st.data _ hfr hE0
      have hw4 : c.WinAt (c.s4 pool f z) st.data.dmem := hw.of_eq (c.dp_modelF h hfr (hdvdF hfr) hT f z)
      have hwF : c.WinAt c.final d.dmem := (hfinF hfr pool f z hT _ hw4).congr fun q hq ↦ hkw q hq
      obtain ⟨m, m', -, -, hE⟩ := hD.eff
      exact ⟨⟨bs, σ', lines', hDn, hHp, hBl, hwF, wordAt_one_of_get hE.it⟩, hro'⟩
    · -- no sink: the race-free route
      rw [c.dpBfD_nf hnf, c.dpValK_nf hnf] at hD
      exact ⟨pool, f, z, hT, c.dp_outNF h hnf hT hkc hd hJH hw hro hK.inv hD hStk⟩
  exact c.dp_fact1158 hA.p hD.df hP4

/-- **The deep pass's segment** (`c1022` to `c1158`) with its end discharged (`Call.dp_hout`), for the head's facts
`hin` (slice (ii)) and `Call.dp_hout`'s named hypotheses. -/
theorem Call.seg_dpE {k : Nat} (hk : Placed AdditiveNttF64Transform.code k)
    {PreD PreI : RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop}
    (hin : ∀ g st, At2 k c.m0 fsz c.Out (c.heap 1022) c1022 (fact c c.pm 1022) g st →
      KitIn dpK k c.Out (c.dpBfD st.data) c.dpValK PreD PreI g (g 8) c.rt c.tpX (c.DpHd g) st.data)
    (hS : fsz + 8 ≤ c.S)
    (hdvdF : c.plan.fusesRows = true → 2 ^ c.dpLt ∣ c.a.firstRow ∧ 2 ^ c.dpLt ∣ c.a.windowRows)
    (hfinF : c.plan.fusesRows = true → ∀ pool f z, pool.threads = c.T → ∀ dm, c.WinAt (c.s4 pool f z) dm →
      c.WinAt c.final dm)
    (hDoneF : ∀ g w0 σc lines σ' lines' d0 st, c.plan.fusesRows = true →
      c.DpEnd k g w0 σc lines σ' lines' d0 st →
      ∃ bs, c.DoneAt bs σ' lines' st.data ∧ c.HeapAt σ' lines' st.data ∧
        Blocks c.a.firstRow c.a.windowRows c.kL bs)
    (hKeepF : ∀ g w0 σc lines σ' lines' d0 st, c.plan.fusesRows = true →
      c.DpEnd k g w0 σc lines σ' lines' d0 st →
      (∀ q, c.dpWin q → st.data.dmem.get? q = d0.dmem.get? q) ∧ c.RoAt st.data.dmem) :
    SegSpec k c.m0 c.Out c.heap (fact c c.pm) AtStop c1022 c1158 :=
  Call.seg_dp hk hin (c.dp_hout hS hdvdF hfinF hDoneF hKeepF)

end

end

end ProverX64V3Clmul.Ntt.Transform
