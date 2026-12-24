module

public import ProverX64V3Clmul.Ntt.Deep.Loop

/-!
# `DeepPass::in_place`'s closure: what the claim did, at its return

`Ok.post_of_run`: from the claim after all its tasks (`Run x.c.stop`), the trampoline's postcondition: memory the
tasks' effects up to the sink's `Same` and worker `0`'s cell (`SameAfterCell`) outside the claim's frame
(`RtFrame`: its stack, and the memory the runtime could change outside the blocks handed out since and kept);
the runtime stepped (`RtStep`) with worker `0`'s line now `l`; the job's heap in place (`JobHeap`), old or new
(`HeapOld`), holding every new live block that is no line (`LiveInHeap`).
-/

namespace ProverX64V3Clmul.Ntt.Deep

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.TransformJobs
open ProverX64V3Clmul.Ntt.HandOver (Safe inRange_base inRange_add' live_not_rtMem inRange_one)

set_option Elab.async false

public section

namespace DCtx

variable {x : DCtx} [Host]

/-- A byte of a live block holds no byte of the runtime's GOT slots. -/
theorem gotApart_live {rt : Runtime} {σ : RtState} {d : DataMem} (hrt : RtAt rt σ d) {b : BitVec 64 × Nat}
    (hb : b ∈ σ.live) {p : BitVec 64} (hp : InRange b.1 b.2 p) : GotApart p 1 :=
  ProverX64V3Clmul.Runtime.GotApart.mono (hrt.2.2.2.1 b hb) fun q hq ↦ by rw [inRange_one.mp hq]; exact hp

omit [Host] in
/-- The sink's `Same`, as `DeepInPlaceSpec` states it. -/
theorem j_same : x.j.Same = (match x.sink with | some s => s.2.Same | none => Eq) := by
  unfold j
  cases x.sink <;> rfl

/-- **The claim's return's postcondition**, from the claim after all its tasks. -/
theorem Ok.post_of_run (hx : x.Ok) {m' : MachineData} (hsv : Saved x.m0 m') (hrun : x.Run x.c.stop m') :
    ∃ σ' lines', ClaimPost x.S (loopEff x.body) (SameAfterCell (x.tbs 0) x.off x.j.Same) x.σ0 σ' x.T x.lines
        lines' x.c x.m0 m' ∧
      RtStep x.rt x.T x.tbs x.off x.σ0 x.lines σ' lines' x.m0 m' ∧
      JobHeap σ' x.T x.tbs x.off lines' x.H m'.dmem ∧ HeapOld x.H x.σ0 x.T x.lines lines' x.m0 m' ∧
      LiveInHeap x.T x.H x.σ0 x.lines σ' lines' x.m0 m' := by
  obtain ⟨G, σ, l, h⟩ := hrun
  have acc := h.acc
  have hT := hx.T_pos
  have hL0 : Function.update x.lines 0 l 0 = l := by simp
  have hLi : ∀ i, i ≠ 0 → Function.update x.lines 0 l i = x.lines i := fun i hi ↦ by simp [hi]
  -- worker `0`'s line now: the start's, or a block handed out since, from memory the runtime could change then
  have hnew : ∀ p, InRange (lineBlock l).1 (lineBlock l).2 p → lineBlock l = lineBlock (x.lines 0) ∨
      (lineBlock l ∉ x.σ0.live ∧ lineBlock l ∈ σ.live ∧ RtMem x.σ0 x.T x.lines x.m0.dmem p) := fun p hp ↦ by
    by_cases he : lineBlock l = lineBlock (x.lines 0)
    · exact .inl he
    · have hlive : lineBlock l ∈ σ.live := by
        have := acc.linesLive 0 hT (by rw [hL0]; exact line_pos hp)
        rwa [hL0] at this
      have hn0 : lineBlock l ∉ x.σ0.live := fun h0 ↦ he (by
        have := acc.linesNew 0 hT (by rw [hL0]; exact h0)
        rwa [hL0] at this)
      exact .inr ⟨hn0, hlive, acc.newMem _ hlive hn0 p hp⟩
  -- a line of worker `i`, if nonempty, is live
  have hlv : ∀ i < x.T, ∀ p, InRange (lineBlock (Function.update x.lines 0 l i)).1
      (lineBlock (Function.update x.lines 0 l i)).2 p → lineBlock (Function.update x.lines 0 l i) ∈ σ.live :=
    fun i hi p hp ↦ acc.linesLive i hi (line_pos hp)
  -- worker `0`'s scratch now is apart from worker `j`'s
  have hsep : ∀ j < x.T, j ≠ 0 → ∀ p, InScratch x.cell0 l p →
      ¬ InScratch (scratchCell (x.tbs j) x.off) (x.lines j) p := fun j hj hj0 p h0 hj' ↦ by
    have hm0 := (hx.tls 0 hT).2.2.1 j hj (Ne.symm hj0) p
    rcases h0 with hc | hl
    · exact hm0 (.inl hc) hj'
    · rcases hnew p hl with he | ⟨hn0, hlive, hrm⟩
      · exact hm0 (.inr (by rw [← he]; exact hl)) hj'
      · rcases hj' with hc | hlj
        · exact (hx.cell_safe hj hc).not_rtMem hrm
        · have hpos := line_pos hlj
          have hlj0 : lineBlock (x.lines j) ∈ x.σ0.live := (hx.tls j hj).2.1 hpos
          have hljv : lineBlock (x.lines j) ∈ σ.live := by
            have := acc.linesLive j hj (by rw [hLi j hj0]; exact hpos)
            rwa [hLi j hj0] at this
          exact live_apart acc.rtAt hlive hljv (fun e ↦ hn0 (e ▸ hlj0)) hl hlj
  -- the other workers' cells are none of the claim's changes
  have hcellW : ∀ i < x.T, i ≠ 0 → ∀ p, InRange (scratchCell (x.tbs i) x.off) scratchCellBytes p → ¬ x.Wr p := by
    intro i hi hi0 p hc hw
    have hsf := hx.cell_safe hi hc
    rcases hw with (h1 | h1) | h1 | h1 | h1 | h1
    · exact (hx.offRt p (.inr (hx.scratch_ret h1))).2.2 i hi (.inl hc)
    · exact (hx.tls 0 hT).2.2.1 i hi (Ne.symm hi0) p (.inl h1) (.inl hc)
    · exact (hx.offRt p (.inl (.inl (win_mem h1)))).2.2 i hi (.inl hc)
    · exact hsf.1 h1
    · obtain ⟨b, hb, hin⟩ := h1
      exact hsf.2.2.2.1 b hb hin
    · exact hsf.not_rtMem h1
  -- the witness: the accumulator's, with worker `0`'s cell as now
  obtain ⟨d, hd, ho⟩ := acc.rel
  have hn40 : scratchCellBytes ≤ 2 ^ 64 := by show 40 ≤ 2 ^ 64; decide
  have hcm : ∀ p, InRange x.cell0 scratchCellBytes p → (m'.dmem.get? p).isSome := fun p hp ↦
    acc.kept p (hx.cell_safe hT hp).2.2.1
  let cb : DataMem := writeBytes d x.cell0 (fun i ↦ (m'.dmem.get? (x.cell0 + BitVec.ofNat 64 i)).getD 0)
    scratchCellBytes
  have hcb : ∀ p, cb.get? p = if (p - x.cell0).toNat < scratchCellBytes then m'.dmem.get? p else d.get? p :=
    fun p ↦ by
      show (writeBytes d x.cell0 _ scratchCellBytes).get? p = _
      rw [get?_writeBytes _ _ _ _ _ hn40]
      split
      · rename_i hr
        rw [(inRange_base (n := scratchCellBytes) hr).1]
        cases hm : m'.dmem.get? p with
        | none => have := hcm p hr; rw [hm] at this; cases this
        | some v => rfl
      · rfl
  refine ⟨σ, Function.update x.lines 0 l,
    ⟨⟨cb, ⟨d, fun p hp ↦ ?_, hd⟩, fun p hp ↦ ?_⟩, hsv, h.df, acc.hole⟩,
    ⟨acc.rtAt, fun i hi ↦ ?_, fun i hi p hp ↦ ?_, acc.keeps, acc.own, acc.newMem⟩,
    fun b hb ↦ ⟨acc.heapLive b hb, fun p hin ↦ ⟨(live_not_rtMem acc.rtAt (acc.heapLive b hb) hin).1,
      gotApart_live acc.rtAt (acc.heapLive b hb) hin, fun i hi hsc ↦ ?_⟩⟩,
    acc.heapOld, fun b hb hn ↦ ?_, acc.heapMono⟩
  · -- the witness is the accumulator's but on worker `0`'s cell
    rw [hcb p]
    split
    · exact absurd ‹_› hp
    · rfl
  · -- outside the claim's frame, memory is the witness
    rw [hcb p]
    split
    · rfl
    · rename_i hnc
      refine ho p fun hg ↦ ?_
      rcases acc.sub p hg with (hs | hc) | hr
      · exact hp (.inl hs)
      · exact hnc hc
      · exact hp (.inr hr)
  · -- the workers' scratches: worker `0`'s with its line now, the others' as at the start
    by_cases hi0 : i = 0
    · subst hi0
      rw [hL0]
      refine ⟨h.scr, fun hpos ↦ ?_, fun j hj hij p h0 ↦ ?_, fun p hc ↦
        ⟨acc.safe_not_own (hx.cell_safe hT hc), ((hx.tls 0 hT).2.2.2 p hc).2.1, fun hl ↦ ?_⟩⟩
      · have := acc.linesLive 0 hT (by rw [hL0]; exact hpos)
        rwa [hL0] at this
      · rw [hLi j (Ne.symm hij)]
        exact hsep j hj (Ne.symm hij) p h0
      · rcases hnew p hl with he | ⟨-, -, hrm⟩
        · exact ((hx.tls 0 hT).2.2.2 p hc).2.2 (by rw [← he]; exact hl)
        · exact (hx.cell_safe hT hc).not_rtMem hrm
    · rw [hLi i hi0]
      refine ⟨(hx.tls i hi).1.of_sameOutside acc.kept h.wr fun j hj _ ↦ hcellW i hi hi0 _ (inRange_add' hj),
        fun hpos ↦ ?_, fun j hj hij p hpi ↦ ?_, fun p hc ↦
        ⟨acc.safe_not_own (hx.cell_safe hi hc), ((hx.tls i hi).2.2.2 p hc).2.1, ((hx.tls i hi).2.2.2 p hc).2.2⟩⟩
      · have := acc.linesLive i hi (by rw [hLi i hi0]; exact hpos)
        rwa [hLi i hi0] at this
      · by_cases hj0 : j = 0
        · subst hj0
          rw [hL0]
          exact fun h0 ↦ hsep i hi hi0 p h0 hpi
        · rw [hLi j hj0]
          exact (hx.tls i hi).2.2.1 j hj hij p hpi
  · -- each line now comes from memory the runtime could change at the start
    by_cases hi0 : i = 0
    · subst hi0
      rw [hL0] at hp
      rcases hnew p hp with he | ⟨-, -, hrm⟩
      · exact .inr (.inr ⟨0, hT, by rw [← he]; exact hp⟩)
      · exact hrm
    · rw [hLi i hi0] at hp
      exact .inr (.inr ⟨i, hi, hp⟩)
  · -- the heap's blocks are off the workers' scratches now
    rcases hsc with hc | hl
    · exact acc.safe_not_heap (hx.cell_safe hi hc) b hb hin
    · have hbv := acc.heapLive b hb
      by_cases hbe : b = lineBlock (Function.update x.lines 0 l i)
      · rcases acc.heapOld b hb with h1 | h1 | ⟨j, hj, -, hne⟩
        · -- a block of the start's heap: live then, so the line is the start's
          have hb0 := (hx.heap.1 b h1).1
          have he := acc.linesNew i hi (hbe ▸ hb0)
          exact ((hx.heap.1 b h1).2 p hin).2.2 i hi (.inr (by rw [← he, ← hbe]; exact hin))
        · by_cases hi0 : i = 0
          · subst hi0
            rw [hL0] at hbe
            exact h.lineHeap b hb h1 p hin (hbe ▸ hin)
          · rw [hLi i hi0] at hbe
            exact h1 (hbe ▸ (hx.tls i hi).2.1 (line_pos (hbe ▸ hin)))
        · exact hne i hi hbe
      · exact live_apart acc.rtAt hbv (hlv i hi p hl) hbe hin hl
  · -- a new live block is in the heap or a line now
    rcases hn with hn | ⟨i, hi, rfl⟩
    · exact acc.newInH _ hb hn
    · by_cases hi0 : i = 0
      · subst hi0
        rcases h.lineOld hb with he | hH
        · exact .inr ⟨0, hT, by rw [hL0]; exact he⟩
        · exact .inl hH
      · exact .inr ⟨i, hi, by rw [hLi i hi0]⟩

variable {k : Nat}

/-- **A claim of the closure**: from the trampoline's call, the prologue, the task loop (each task running as
`TaskRun` has it) and the return, to the trampoline's postcondition or a stop. -/
theorem claim (hp : Placed DeepDeepPassClosure0.code k) (hx : x.Ok) (htls : TlsGetAddrSpec x.rt x.Sc (x.tbs 0))
    (hplt : PltJmp "__tls_get_addr") (hrunT : x.TaskRun k) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf x.m0 ∧ rspOf st.data = rspOf x.m0 + 8#64 ∧
      ∃ σ' lines', ClaimPost x.S (loopEff x.body) (SameAfterCell (x.tbs 0) x.off x.j.Same) x.σ0 σ' x.T x.lines
          lines' x.c x.m0 st.data ∧
        RtStep x.rt x.T x.tbs x.off x.σ0 x.lines σ' lines' x.m0 st.data ∧
        JobHeap σ' x.T x.tbs x.off lines' x.H st.data.dmem ∧ HeapOld x.H x.σ0 x.T x.lines lines' x.m0 st.data ∧
        LiveInHeap x.T x.H x.σ0 x.lines σ' lines' x.m0 st.data) ∨ AtStop st) ⟨x.m0, Host.addrOf k⟩ :=
  (pro_c29 hp hx htls hplt rfl).bind fun st ⟨g, hA⟩ ↦
    (loop hp hx hrunT _ x.c.start g st le_rfl hA).mono fun _ h ↦
      h.elim .inr fun ⟨hpc, hrsp, hsv, _, hrun⟩ ↦ .inl ⟨hpc, hrsp, hx.post_of_run hsv hrun⟩

end DCtx

end

end ProverX64V3Clmul.Ntt.Deep
