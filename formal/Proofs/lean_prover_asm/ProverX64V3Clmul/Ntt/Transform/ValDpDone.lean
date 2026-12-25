module

public import ProverX64V3Clmul.Ntt.Transform.ValDpEnd

/-!
# The deep pass's end: `Call.seg_dp`'s `hout`

`Call.dp_hout`: from the fact at `c1022` and the kit's end (`KitDone`), the fact at `c1158` (`Call.dp_fact1158`),
for any `drain`'s precondition `PreD`. It splits by the plan's `fuses_rows`, as `Call.dpBfD` and `Call.dpValK` do.

## No sink (`fuses_rows` false, the race-free route)

`Call.dp_outNF`: between two dispatches with the window holding the model's `transform` (`Call.Mid` of `Call.s4`).
The dispatches' facts and `transform`'s heap cross the dispatch outside the kit (`Call.DoneAt.kitJob`, as the
transpose's and the gathered passes'): the output is the window's words, `transform`'s writes, and the workers'
`SCRATCH` cells; the job keeps the live blocks (`Keep` is `True`). The window's words are the claims `Call.dpEffS`
over a tiling in index order (`JobVal`), up to worker `0`'s cell (`CellSame`); on the mapped window they are the
window written back once with the model's claims (`Call.dp_run_eq`), which leave it as the model
(`Call.dp_runClaims_winEq`, `Call.dp_modelNF`). The read-only bytes and `IN_TASK` as in `Call.ga_out`.

What this route takes from the drain (`JobVal` at `Call.dpValK`'s no-sink branch, and the kit's `AtDoneK`):
- a tiling `cs` of the `held / 2^log_task` tasks, run in index order, and `e` with `CellSame e (runClaims dpEffS cs m)`;
- the window's bytes at the call's return `e`'s (off the cells and the runtime's memory);
- `Keep → NewLiveIn … []` (no block new and kept but a scratch line);
- from `AtDoneK`: the direction flag, `DispEff`'s `s1`, `s2`, `s3`, `k1`, `it`. The empty heap (`JobHeap … []`)
  is not used.

## With a sink (`fuses_rows` true, the linearizable route)

The return's (`Call.Ends`) with the read-only bytes as at the entry.

The window `transform` keeps is `Call.final`, which fusing rows is `beforeDeepAt`: the layers before `deep_start`.
The model defers (`Call.dp_modelF`): `Call.s4` is `Call.s3`'s window, so the window holds `Call.final` at the head
(`Call.dp_finF`). The deferred dispatch keeps the window's words (`Call.dp_winKeptF`, the deep `Call.ho_winKept`):
the claims only call the sink, which writes its bytes `J` and its heap's blocks, old or `Fresh`, none of them the
window's; the sink's `Same` renames none of the window's bytes (`UpToBlocks`).

The sink's output is apart from that window: each block's rows after the deep layers, `codewordAt` (`blockRows`,
`Call.DoneAt`'s `sinkRun` on the blocks `bs`). That part stays named (`hDoneF`).

Named, with their producers:
- `hDoneF`: the dispatches' facts with the window's blocks handed to the sink (`Call.DoneAt` with blocks `bs`,
  `Call.HeapAt`, `Blocks`). OPEN: the deep counterpart of `Call.ho_done` (`ValHoSink`), from `JobValLin`'s
  permutation `π`, a `HeapOld`-type fact from the linearizable drain, the sink's `SinkSeq`/`Steps`, and `hRowsF`
  (`Call.DpRows`, the deep counterpart of `hoEff_eq`'s rows: OPEN, producer slices (i)/(ii)).
- `hdvdF`: `2^log_task` divides the window's first row and its rows. Producer: slice (ii) (`DeepInPlaceSpec`'s
  premises at `Call.dpArgs`).
- `hU`, `hB`, `hP`: `UpToBlocks` of the claims' effect and the job's `Same`, its blocks `B` in `Fresh`, its renamed
  bytes `P` in `J`, `Fresh` or the cells. Producer: slice (ii) (`kit_drain_lin`'s `hu`, as `Call.HoLinOk`).
- `hcomp`: the sink's calls compose (`SinkJob.Composes`). Producer: `Call.Of` (`hc.composes.1`).
- `hFw`: `Fresh` off the window. Producer: as the hand-over's `hFrs`.
- `hHw`: after the publication, the heap's blocks off the window. OPEN (the hand-over's `HoHead.heapOff_pub`).
- `hRoF`: the deferred dispatch keeps the read-only bytes. OPEN: `J`, the heap and `Fresh` off `roRs`.

Both routes: `hS`, `fsz + 8 ≤ S` (the kit's call's stack inside `transform`'s, `Call.kitStkK`), as the hand-over's
`Call.ho_hout_of`; producer: the segment's stack budget (`Sd + drainFrame + 8 + fsz ≤ S`).
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Model.Ntt LeanVM.Parameters ProverX64V3Clmul.DispKit
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.TransformJobs

@[expose] public section

/-! ## No sink: the race-free route -/

section
variable [Host] {c : Call} {K : DispSite} {k : Nat} {kc : DispCtx} {σc σ' : RtState}
  {lines lines' : Nat → BitVec 64 × Nat} {d0 : MachineData}

/-- **Across the deep pass's dispatch with no sink**: from the head, between two dispatches with the window holding
`replicate`'s window (`Call.s3`) and the read-only bytes as at the entry, to the end of a dispatch of the job whose
claims are the deep pass's with no sink, not deferred (`JobVal` of `Call.dpEffS`, its output the window's words and
the cells): between two dispatches, the window holding the model's `transform` (`Call.s4`). -/
theorem Call.dp_outNF (h : Pre c) (hnf : c.plan.fusesRows = false) {pool : Pool} {f z : ProverAsm.Model.Ntt.Buf}
    (hT : pool.threads = c.T) {stt : MachineState} (hkc : c.KitCtx kc) (hd : c.DoneAt [] σc lines d0)
    (hJH : c.HeapAt σc lines d0) (hw : c.WinAt (c.s3 pool f z).2 d0.dmem) (hro : c.RoAt d0.dmem)
    (hI : HeadInv K kc σc lines d0)
    (hA : AtDoneK K k kc σc lines (fun q ↦ c.dpWin q ∨ c.dpFree q)
      (JobVal c.T c.dpN c.dpEffS (CellSame (c.sc.tbs 0) c.sc.off) (fun q ↦ c.dpWin q ∨ c.dpFree q)
        c.dpFree c.sc.tbs c.sc.off (fun _ ↦ []) True) d0 σ' lines' stt)
    (hStk : c.KitStk K kc d0) : c.Mid (c.s4 pool f z) stt.data := by
  have hN : c.dpNB ≤ 2 ^ 64 := Nat.le_trans (Nat.le_add_left _ _) h.win_noWrap
  have hdv := h.dp_dvd hnf
  obtain ⟨hD', hH'⟩ := Call.DoneAt.kitJob h hkc hd hJH hI hA trivial hStk fun q hq ↦
    hq.elim (fun hw ↦ .inl (.inr (.inl hw))) fun hc ↦ .inr hc
  obtain ⟨m, m', hv, -, hE⟩ := hA.eff
  obtain ⟨⟨cs, e, ht, hce, hval⟩, -, -⟩ := hv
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
  -- the window at the call's entry, mapped
  have hwm : c.WinAt (c.s3 pool f z).2 m.dmem := hw.congr fun q hq ↦ (kept q (winSafe q hq)).2
  have hmap : Mapped m.dmem c.a.w c.dpNB := fun i hi ↦ by
    have hq : c.dpWin (c.a.w + BitVec.ofNat 64 i) := ProverAsm.Commit.X64.inRange_add _ hi
    rw [(kept _ (winSafe _ hq)).2]
    exact hd.choose_spec.2.2.2 _ (winSafe _ hq).mapped
  -- the claims on the window: the window written back with the model's claims, which leave it as the model
  have hwX : c.WinAt (runClaims (loopEff (ownEff (deepOwn c.dpL c.dpK0) c.dpG)) cs
      (winBuf m.dmem c.a.w c.a.numNtts c.a.firstRow)) (runClaims c.dpEffS cs m.dmem) := by
    rw [c.dp_run_eq hN hdv.1 hdv.2 ht hmap]
    exact Call.winAt_writeWin h.win_noWrap m.dmem _
  have heq := (c.dp_runClaims_winEq hdv.1 hdv.2 cs hwm.winEq).trans (c.dp_modelNF h hnf hT f z ht)
  -- the window's bytes at the end: the claims'
  have hout : ∀ q, c.dpWin q → stt.data.dmem.get? q = (runClaims c.dpEffS cs m.dmem).get? q := by
    intro q hq
    have hs := winSafe q hq
    rw [(kept q hs).1, hval q (.inl hq) (notCell q hs) (fun hr ↦ (hs.kit hkc hd hI hStk hE.k1).2
      (.inr (.inr (.inr (hTk ▸ hr))))), hce q fun hc ↦ notCell q hs ⟨0, h.T_pos, hc⟩]
  refine ⟨σ', lines', hD', hH', ?_, (hwX.congr hout).of_eq heq, fun q hq ↦ ?_⟩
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
    c.dpValK = JobVal c.T c.dpN c.dpEffS (CellSame (c.sc.tbs 0) c.sc.off) (fun q ↦ c.dpWin q ∨ c.dpFree q)
      c.dpFree c.sc.tbs c.sc.off (fun _ ↦ []) True := by
  funext σ l σ' l' m m'
  simp only [Call.dpValK, hnf, Bool.false_eq_true, ↓reduceIte]

end

/-! ## With a sink: the window kept -/

section
variable [Host] {c : Call}

omit [Host] in
/-- Fusing rows, the deep job's effect: the tasks deferred, each the sink's call on its block. -/
theorem Call.dpEff_f (hfr : c.plan.fusesRows = true) :
    c.dpEff = loopEff (deepTaskEff c.plan c.dpLt c.a.firstRow c.a.windowRows c.a.w (some c.j) true) := by
  unfold Call.dpEff Call.dpSink
  rw [hfr]
  rfl

/-- Fusing rows, the deep dispatch's site facts are the linearizable route's (`JobValLin`). -/
theorem Call.dpValK_f (hfr : c.plan.fusesRows = true) :
    c.dpValK = JobValLin c.T c.dpN c.dpEff c.dpBase
      (fun _ q ↦ dpK.Stk (c.kctx 0) q ∨ InRange (c.pool + BitVec.ofNat 64 poolCounter) 8 q) c.dpFree c.sc.tbs
      c.sc.off c.H := by
  funext σ l σ' l' m m'
  unfold Call.dpValK
  rw [ite_eq_left hfr]

/-- **The deferred deep dispatch keeps the window's words** (the deep `Call.ho_winKept`). The byte is safe, so the
publication and the join leave it. The call's memory is the claims' up to the job's `Same` off its own bytes, the
cells and the runtime's memory (`JobValLin`); `Same` renames no byte of the window (`hU`: not a block, in `Fresh`,
nor a renamed byte, in `J`, `Fresh` or the cells). The claims are the sink's calls only (deferred): each writes `J`
and its heap's blocks (`hcomp`), and the window is off `J` (`Pre.win_off_J`), off `Fresh` (`hFw`) and so off the
heap after each call, from the heap at the call (`hHw`). -/
theorem Call.dp_winKeptF (h : Pre c) (hS : fsz + 8 ≤ c.S) (hfr : c.plan.fusesRows = true)
    {B : DataMem → BitVec 64 → Prop} {P : BitVec 64 → Prop} (hU : UpToBlocks c.dpEff c.dpBase B P)
    (hB : ∀ d q, B d q → c.j.Fresh q) (hP : ∀ q, P q → c.J q ∨ c.j.Fresh q ∨ c.dpFree q)
    (hcomp : c.j.Composes c.J c.H) (hFw : ∀ q, c.dpWin q → ¬ c.j.Fresh q)
    {w0 k : Nat} {σc σ' : RtState} {lines lines' : Nat → BitVec 64 × Nat} {bs : List Nat} {d0 : MachineData}
    {st : MachineState} {Bf : BitVec 64 → Prop} (hd : c.DoneAt bs σc lines d0)
    (hI : HeadInv dpK (c.kctx w0) σc lines d0) (hStk : c.KitStk dpK (c.kctx w0) d0)
    (hA : AtDoneK dpK k (c.kctx w0) σc lines Bf c.dpValK d0 σ' lines' st)
    (hHw : ∀ m : MachineData, SameOutside d0.dmem m.dmem (PubSet dpK (c.kctx w0) d0) →
      ∀ q, c.dpWin q → ¬ ProverAsm.Statement.Commit.X64.HeapAt c.H m.dmem q)
    {q : BitVec 64} (hq : c.dpWin q) : st.data.dmem.get? q = d0.dmem.get? q := by
  have hkc : c.KitCtx (c.kctx w0) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hs := h.argSafe (.inl hq)
  obtain ⟨m, m', hv, -, hE⟩ := hA.eff
  obtain ⟨hPub, hK⟩ := hs.kit hkc hd hI hStk hE.k1
  have hcell : ¬ c.dpFree q := fun ⟨i, hi, hc⟩ ↦
    hs.scr ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hc⟩
  have hJ : ¬ c.J q := h.win_off_J hq
  have hBq : ∀ d, ¬ B d q := fun d hb ↦ hFw q hq (hB d q hb)
  have hPq : ¬ P q := fun hp ↦ (hP q hp).elim hJ fun h' ↦ h'.elim (hFw q hq) hcell
  -- a deferred task is the sink's call; it keeps the byte, off the heap
  have task : ∀ i (d : DataMem), d.get? q = m.dmem.get? q ∧ ¬ ProverAsm.Statement.Commit.X64.HeapAt c.H d q →
      (deepTaskEff c.plan c.dpLt c.a.firstRow c.a.windowRows c.a.w (some c.j) true i d).get? q = m.dmem.get? q ∧
        ¬ ProverAsm.Statement.Commit.X64.HeapAt c.H
          (deepTaskEff c.plan c.dpLt c.a.firstRow c.a.windowRows c.a.w (some c.j) true i d) q := by
    intro i d ⟨h1, h2⟩
    have e : deepTaskEff c.plan c.dpLt c.a.firstRow c.a.windowRows c.a.w (some c.j) true i d =
        c.j.eff ((c.a.firstRow / 2 ^ c.dpLt + i) * 2 ^ c.dpLt)
          (deepRows c.plan c.dpLt (c.a.firstRow / 2 ^ c.dpLt + i) (winBuf d c.a.w c.plan.numNtts c.a.firstRow)) d :=
      rfl
    rw [e]
    have hh : ¬ ProverAsm.Statement.Commit.X64.HeapAt c.H (c.j.eff ((c.a.firstRow / 2 ^ c.dpLt + i) * 2 ^ c.dpLt)
        (deepRows c.plan c.dpLt (c.a.firstRow / 2 ^ c.dpLt + i) (winBuf d c.a.w c.plan.numNtts c.a.firstRow)) d) q :=
      fun hh' ↦ (hcomp.heap _ _ _ q hh').elim h2 (hFw q hq)
    exact ⟨(hcomp.writes _ _ d q fun h' ↦ h'.elim hJ hh).trans h1, hh⟩
  rw [hE.s3 q hPub, ← hE.s1 q hPub]
  rw [c.dpValK_f hfr] at hv
  obtain ⟨⟨cs, π, dd, -, -, hsame, hso⟩, -, -⟩ := hv
  rw [hso q ?_, hU.agree _ _ hsame q (hBq _) (hBq _) hPq]
  · rw [c.dpEff_f hfr]
    exact (runClaims_keep (G := fun d ↦ d.get? q = m.dmem.get? q ∧
        ¬ ProverAsm.Statement.Commit.X64.HeapAt c.H d q)
      (fun cl d hd ↦ loopEff_keep task cl d hd) π m.dmem ⟨rfl, hHw m hE.s1 q hq⟩).1
  · rintro (h1 | h1 | ⟨h1, -⟩)
    · rcases h1 with h1 | h1
      · exact hs.notStk hS rfl 0 h1
      · exact hs.reads (.inl (.inl (cnt_pool h1)))
    · exact hcell h1
    · exact hK (.inr (.inr (.inr h1)))

/-- **`hRowsF`, the deep counterpart of `hoEff_eq`'s rows** (OPEN, for `hDoneF`'s producer; slices (i)/(ii)):
fusing rows, on memory whose window holds the window `transform` keeps (`Call.final`, then `beforeDeepAt`), each of
the window's tasks hands the sink its block's codeword rows (`blockRows`). Fusing rows the sink's block size
`Call.kL` is `log_task` (`Call.kL_fuses`). -/
def Call.DpRows (c : Call) : Prop :=
  c.plan.fusesRows = true → ∀ d : DataMem, c.WinAt c.final d → ∀ i < c.dpN,
    deepRows c.plan c.dpLt (c.dpK0 + i) (winBuf d c.a.w c.a.numNtts c.a.firstRow) =
      blockRows c.a.N c.a.start c.a.numNtts c.kL c.a.lane ((c.dpK0 + i) * 2 ^ c.dpLt)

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
model deferred), so `Call.final` (`Call.dp_finF`), kept across the dispatch (`Call.dp_winKeptF`); `IN_TASK` clear
(the join's); the dispatches' facts with the window's blocks handed to the sink (`hDoneF`); the read-only bytes
(`hRoF`).

Named: `hS`; fusing rows only: `hdvdF`, `hDoneF`, `hU`, `hB`, `hP`, `hcomp`, `hFw`, `hHw`, `hRoF`. -/
theorem Call.dp_hout {k : Nat} {PreD : RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop}
    (hS : fsz + 8 ≤ c.S)
    (hdvdF : c.plan.fusesRows = true → 2 ^ c.dpLt ∣ c.a.firstRow ∧ 2 ^ c.dpLt ∣ c.a.windowRows)
    (hDoneF : ∀ g w0 σc lines σ' lines' d0 st, c.plan.fusesRows = true →
      c.DpEnd k g w0 σc lines σ' lines' d0 st →
      ∃ bs, c.DoneAt bs σ' lines' st.data ∧ c.HeapAt σ' lines' st.data ∧
        Blocks c.a.firstRow c.a.windowRows c.kL bs)
    {B : DataMem → BitVec 64 → Prop} {P : BitVec 64 → Prop}
    (hU : c.plan.fusesRows = true → UpToBlocks c.dpEff c.dpBase B P)
    (hB : ∀ d q, B d q → c.j.Fresh q) (hP : ∀ q, P q → c.J q ∨ c.j.Fresh q ∨ c.dpFree q)
    (hcomp : c.plan.fusesRows = true → c.j.Composes c.J c.H) (hFw : ∀ q, c.dpWin q → ¬ c.j.Fresh q)
    (hHw : ∀ g w0 σc lines d0 (m : MachineData), c.plan.fusesRows = true →
      c.DpHd g (c.kctx w0) σc lines d0 → SameOutside d0.dmem m.dmem (PubSet dpK (c.kctx w0) d0) →
      ∀ q, c.dpWin q → ¬ ProverAsm.Statement.Commit.X64.HeapAt c.H m.dmem q)
    (hRoF : ∀ g w0 σc lines σ' lines' d0 st, c.plan.fusesRows = true →
      c.DpEnd k g w0 σc lines σ' lines' d0 st → c.RoAt st.data.dmem) :
    ∀ g st d, At2 k c.m0 fsz c.Out (c.heap 1022) c1022 (fact c c.pm 1022) g st →
      KitDone dpK k c.Out (c.dpBfD st.data) c.dpValK PreD g (g 8) c.rt c.tpX
        (fun kc σ l d1 ↦ c.DpHd g kc σ l d1 ∧ d1 = st.data) d → fact c c.pm 1158 g d := by
  intro g st d hA hKD
  obtain ⟨kc, σc, lines, n, Sd, Sw, d0, σ', lines', hK, ⟨hHd, rfl⟩, hD⟩ := hKD
  have hHd' := hHd
  obtain ⟨h, ⟨w0, rfl⟩, -, hd, hJH, -, -⟩ := hHd
  -- the window at the head: `replicate`'s
  have hP3 := hA.p.2.2.2.2
  rw [c.memAt_eq (i := 1022) (by decide)] at hP3
  obtain ⟨⟨pool, f, z, hT, -, -, -, -, -, hw, hro⟩, -⟩ := hP3
  have hkc : c.KitCtx (c.kctx w0) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hStk : c.KitStk dpK (c.kctx w0) st.data :=
    c.kitStkK h rfl (by decide) hK.inv hkc hd rfl (by show c.S - fsz + fsz ≤ c.S; omega)
  have hP4 : (c.plan.fusesRows = true → c.Ends d ∧ c.RoAt d.dmem) ∧
      (c.plan.fusesRows = false → ∃ pool f z, pool.threads = c.T ∧ c.Mid (c.s4 pool f z) d) := by
    refine ⟨fun hfr ↦ ?_, fun hnf ↦ ?_⟩
    · -- the sink's route: the window kept is `Call.final`, the sink's part named
      have hE0 : c.DpEnd k g w0 σc lines σ' lines' st.data _ := ⟨hHd', hK.inv, hStk, hD⟩
      obtain ⟨bs, hDn, hHp, hBl⟩ := hDoneF g w0 σc lines σ' lines' st.data _ hfr hE0
      have hw4 : c.WinAt (c.s4 pool f z) st.data.dmem := hw.of_eq (c.dp_modelF h hfr (hdvdF hfr) hT f z)
      have hwF : c.WinAt c.final d.dmem := (c.dp_finF h (hdvdF hfr) hT hw4).congr fun q hq ↦
        c.dp_winKeptF h hS hfr (hU hfr) hB hP (hcomp hfr) hFw hd hK.inv hStk hD
          (fun m hs1 ↦ hHw g w0 σc lines st.data m hfr hHd' hs1) hq
      obtain ⟨m, m', -, -, hE⟩ := hD.eff
      exact ⟨⟨bs, σ', lines', hDn, hHp, hBl, hwF, wordAt_one_of_get hE.it⟩,
        hRoF g w0 σc lines σ' lines' st.data _ hfr hE0⟩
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
    (hDoneF : ∀ g w0 σc lines σ' lines' d0 st, c.plan.fusesRows = true →
      c.DpEnd k g w0 σc lines σ' lines' d0 st →
      ∃ bs, c.DoneAt bs σ' lines' st.data ∧ c.HeapAt σ' lines' st.data ∧
        Blocks c.a.firstRow c.a.windowRows c.kL bs)
    {B : DataMem → BitVec 64 → Prop} {P : BitVec 64 → Prop}
    (hU : c.plan.fusesRows = true → UpToBlocks c.dpEff c.dpBase B P)
    (hB : ∀ d q, B d q → c.j.Fresh q) (hP : ∀ q, P q → c.J q ∨ c.j.Fresh q ∨ c.dpFree q)
    (hcomp : c.plan.fusesRows = true → c.j.Composes c.J c.H) (hFw : ∀ q, c.dpWin q → ¬ c.j.Fresh q)
    (hHw : ∀ g w0 σc lines d0 (m : MachineData), c.plan.fusesRows = true →
      c.DpHd g (c.kctx w0) σc lines d0 → SameOutside d0.dmem m.dmem (PubSet dpK (c.kctx w0) d0) →
      ∀ q, c.dpWin q → ¬ ProverAsm.Statement.Commit.X64.HeapAt c.H m.dmem q)
    (hRoF : ∀ g w0 σc lines σ' lines' d0 st, c.plan.fusesRows = true →
      c.DpEnd k g w0 σc lines σ' lines' d0 st → c.RoAt st.data.dmem) :
    SegSpec k c.m0 c.Out c.heap (fact c c.pm) AtStop c1022 c1158 :=
  Call.seg_dp hk hin (c.dp_hout hS hdvdF hDoneF hU hB hP hcomp hFw hHw hRoF)

end

end

end ProverX64V3Clmul.Ntt.Transform
