module

public import ProverX64V3Clmul.Pool.SegRun.Site

/-!
# The segments' dispatch in `segments::run` (x86-64)

`seg_dispatch`: from the site's start (`2006`) with the pool set up and `IN_TASK` clear, the pinned code reaches a stop entry (a claim's), the inline
path (`2019`, with fewer than two threads), or the site's end (`2131`) with `SegOut`, for ANY end `End` of the job: what the segments' claims do is the
one premise about the job (`JobRuns`).
-/

namespace ProverX64V3Clmul.Pool.SegRun

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Execute.SegmentsRun (code)
open ProverX64V3Clmul.Pool.FinishCall
open ProverX64V3Clmul.Pool.FinishCall.Fix (headS cTopo cIn tSum)
open ProverX64V3Clmul.Trace (eval_load ult_apply add_ofNat_apply add_ofNat_zero writesIn get?_of_unwritten apart_of_not_inRange apart_symm)

@[expose] public section

/-- **The segments' dispatch has ended** (`2131`), from the memory `F.d` at its start: RSP the frame, the direction flag clear, RBX `b`; the frame but for
the word at `16`; `IN_TASK` clear; each `Still` byte that the job does not write; and, for the runtime's state `σ'` and the scratches' lines `l'`: the
runtime and the pool since the start, up to the memory `d2` where `IN_TASK` is cleared, from which the site's context holds again (`PassCtx`, so the next
dispatch can start); and the job's end `End`, from a view `m` of `drain`'s call to the memory `d` at the end of the wait, which `d2` agrees with but for
the `Pool`'s bytes. -/
structure SegOut [Kraken.Labels] (F : SiteG) (rt : Runtime) (j : PassJob)
    (End : MachineData → DataMem → RtState → (Nat → BitVec 64 × Nat) → Prop) (b : BitVec 64) (st : MachineData) : Prop where
  rsp : reg st .rsp = F.R
  df : st.df = false
  rbx : reg st .rbx = b
  fr : ∀ o < 2448, o < 16 ∨ 24 ≤ o → st.dmem.get? (F.R + BitVec.ofNat 64 o) = F.d.get? (F.R + BitVec.ofNat 64 o)
  it : WordAt st.dmem F.it 1 0
  still : ∀ q, F.Still q → ¬ j.Wr q → st.dmem.get? q = F.d.get? q
  next : ∃ (σ' : RtState) (l' : Nat → BitVec 64 × Nat) (d2 : DataMem), RtReach F.T F.p F.wp F.σ F.lines F.d σ' l' d2 ∧
    (F.move σ' l' d2).PassCtx rt ∧ (F.move σ' l' d2).Near st.dmem ∧ SameOutside d2 st.dmem (InRange F.it 1) ∧
    ∃ (m : MachineData) (d : DataMem), F.Near m.dmem ∧ rspOf m = F.R - 8#64 ∧ End m d σ' l' ∧ Kept d d2 ∧ SameOutside d d2 (InRange F.p poolBytes)

/-- **What the site's head needs**, with a pool or without one: `run`'s stack is data memory; `TOPOLOGY` holds the number of threads, off the stack; and
`IN_TASK` is neither on the stack nor in `TOPOLOGY`. -/
structure HeadPlace [Kraken.Labels] (F : SiteG) : Prop where
  frame : FrameFit F.S F.R
  map : ∀ q, FinishCall.stk F.R F.S q → (F.d.get? q).isSome
  topo : TopologyAt F.T F.d
  topoNw : NoWrap (addrOf topologyLabel) topoBytes
  tlt : F.T < 2 ^ 64
  topoOff : ∀ q, InRange (addrOf topologyLabel) topoBytes q → ¬ FinishCall.stk F.R F.S q ∧ ¬ InRange F.it 1 q
  itStk : ¬ FinishCall.stk F.R F.S F.it

end

public section

variable [Host] {k : Nat} {F : SiteG} {rt : Runtime}

theorem headPlace (h : F.PassCtx rt) : HeadPlace F :=
  ⟨h.stack.frame, fun _ hq ↦ (h.stk_off hq).1, h.topo, h.topoNw, h.tlt, fun _ hq ↦ ⟨(h.stat (.inl (.inl hq))).stk, (h.stat (.inl (.inl hq))).it⟩, h.itStk⟩

/-- `IN_TASK`'s byte is off the frame. -/
theorem frame_it (hF : FrameFit F.S F.R) (hi : ¬ FinishCall.stk F.R F.S F.it) : Apart (F.R - 8#64) 2456 F.it 1 :=
  hF.apart (by decide) fun i hi' ↦ by
    obtain rfl : i = 0 := by omega
    rw [add_ofNat_zero]
    exact hi

theorem it_nw : NoWrap F.it 1 := by
  unfold NoWrap
  have := F.it.isLt
  omega

/-- A frame's byte is not `IN_TASK`'s. -/
theorem frame_not_it (h : F.PassCtx rt) {o : Nat} (ho : o < 2448) : ¬ InRange F.it 1 (F.R + BitVec.ofNat 64 o) := fun hin ↦
  h.itStk (BarFix.one hin ▸ (h.frame_byte ho).2)

/-- **The site's head**: `IN_TASK` found clear and set, `TOPOLOGY`'s threads: two or more, `POOL`'s test (`2024`); else the inline path (`2019`). -/
theorem seg_head (hp : NativeRustcX64.Placed code k) (h : HeadPlace F) (hit : WordAt F.d F.it 1 0)
    (hwit : WordAt F.d (F.R + BitVec.ofNat 64 64) 8 F.it.toNat) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 2006))
    (hrsp : reg st.data .rsp = F.R) (hmem : st.data.dmem = F.d) :
    Eventually (step1 Host.exe) (fun st' ↦ ((st'.pc = Host.addrOf (k + 2024) ∧ 2 ≤ F.T) ∨ (st'.pc = Host.addrOf (k + 2019) ∧ F.T < 2)) ∧
      reg st'.data .rsp = F.R ∧ st'.data.df = st.data.df ∧ reg st'.data .rbx = reg st.data .rbx ∧ Kept F.d st'.data.dmem ∧
      SameOutside F.d st'.data.dmem (InRange F.it 1)) st := by
  have hF := h.frame
  have hTs : ∀ i < topoBytes, _ := fun i hi ↦ h.topoOff _ (inRange_add (by decide) hi)
  obtain ⟨perf, eff, hperf, heff, hT, hT1⟩ := TopologyAt.counts h.topo
  have hT64 := h.tlt
  let env : Env := renv F.R st.data [(addrOf topologyLabel, topoBytes), (F.it, 1)] [1]
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨fun i hi ↦ by show (st.data.dmem.get? _).isSome; rw [hmem]; exact h.map _ (hF.frame_stk hi), hF.noWrap⟩,
      ⟨by show Mapped st.data.dmem _ _; rw [hmem]; exact TopologyAt.mapped h.topo, h.topoNw⟩, ⟨by show Mapped st.data.dmem _ _; rw [hmem]; exact hit.1, it_nw⟩, trivial⟩ ?_
    intro r r' b b' n n' hr hne h1 h2
    have hr3 : r < 3 := (List.getElem?_eq_some_iff.mp h1).1
    have hr3' : r' < 3 := (List.getElem?_eq_some_iff.mp h2).1
    have hr02 : r = 0 ∨ r = 2 := by
      simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    have h01 : Apart (F.R - 8#64) 2456 (addrOf topologyLabel) topoBytes := hF.apart (by decide) fun i hi ↦ (hTs i hi).1
    have h21 : Apart F.it 1 (addrOf topologyLabel) topoBytes := apart_of_not_inRange (by decide) (by decide) fun i hi ↦ (hTs i hi).2
    rcases hr02 with rfl | rfl <;> cases h1
    · rcases (show r' = 1 ∨ r' = 2 by omega) with rfl | rfl <;> cases h2
      · exact h01
      · exact frame_it hF h.itStk
    · rcases (show r' = 0 ∨ r' = 1 by omega) with rfl | rfl <;> cases h2
      · exact apart_symm (frame_it hF h.itStk)
      · exact h21
  have hm0 : Match env headS st.data := by
    refine match_ofMachine_ro (ro := [1]) ⟨rfl, rfl, rfl, trivial⟩ ⟨renv_rsp hrsp, trivial⟩ ⟨rfl, trivial⟩ trivial ⟨?_, trivial⟩
    show env.load 0 72 8 = F.it + BitVec.ofInt 64 0
    rw [show env.load 0 72 8 = (Sym.load 0 (64 + 8) 8).eval env from rfl, renv_word (hmem ▸ hwit), BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact (BitVec.add_zero _).symm
  have hLp : env.load 1 0 8 = BitVec.ofNat 64 perf :=
    eval_load (by show WordAt st.data.dmem (addrOf topologyLabel + BitVec.ofNat 64 0) 8 perf
                  rw [add_ofNat_zero, hmem]; exact hperf)
  have hLe : env.load 1 8 8 = BitVec.ofNat 64 eff := eval_load (by rw [← hmem] at heff; exact heff)
  have hLo : env.load 1 16 4 = BitVec.ofNat 64 0 := eval_load (by
    have := TopologyAt.once h.topo; rw [← hmem] at this; exact this)
  have hLi : env.load 2 0 1 = BitVec.ofNat 64 0 := eval_load (by
    show WordAt st.data.dmem (F.it + BitVec.ofNat 64 0) 1 0
    rw [add_ofNat_zero, hmem]; exact hit)
  have c_in : cIn.eval env = false := by simp only [cIn, SBool.eval, Sym.eval, hLi]; decide
  have c_topo : cTopo.eval env = false := by simp only [cTopo, SBool.eval, Sym.eval, hLo]; decide
  have c_T : cT2.eval env = !decide (F.T < 2) := by
    show (!CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (env.load 1 8 8) (env.load 1 0 8)) (BitVec.ofNat 64 2)) = _
    rw [hLe, hLp, add_ofNat_apply, ult_apply (by omega) (by decide)]
    congr 1
    exact decide_eq_decide.mpr (by omega)
  obtain ⟨hs, -, hbx, hwi⟩ := sH_S
  have hb2 : env.regions[2]? = some (F.it, 1) := rfl
  have post : ∀ {d : MachineData}, Match env sH.S2 d → reg d .rsp = F.R ∧ d.df = st.data.df ∧ reg d .rbx = reg st.data .rbx ∧ Kept F.d d.dmem ∧
      SameOutside F.d d.dmem (InRange F.it 1) := fun hm ↦
    ⟨(hm.regs .rsp _ hs).trans (rsp8 F.R), hm.df, hm.regs .rbx _ hbx, fun q hq ↦ hm.kept_ro hwf q (by rw [← hmem] at hq; exact hq), fun q hq ↦ by
      refine (get?_of_unwritten hm hwf hwi fun r hr b sz hb hin ↦ ?_).trans (by show st.data.dmem.get? q = _; rw [hmem])
      rw [List.mem_singleton] at hr; subst hr; rw [hb2] at hb; cases hb
      exact hq hin⟩
  refine walk_then hp sH_eq hwf ⟨trivial, trivial, trivial, trivial, trivial⟩ hpc hm0 ⟨?_, ?_, ?_, ?_, trivial⟩
  · rintro st' ⟨-, ⟨hc, -⟩, -⟩; rw [c_in] at hc; cases hc
  · rintro st' ⟨-, ⟨hc, -⟩, -⟩; rw [c_topo] at hc; cases hc
  · rintro ⟨d, pc⟩ ⟨hm', ⟨hc, -⟩, hpc'⟩
    rw [c_T] at hc
    exact .done _ ⟨.inl ⟨hpc', by simpa using hc⟩, post hm'⟩
  · rintro ⟨d, pc⟩ ⟨hm', ⟨hc, -⟩, hpc'⟩
    rw [c_T] at hc
    exact .done _ ⟨.inr ⟨hpc', by simpa using hc⟩, post hm'⟩

/-- **The site's last step**: `IN_TASK` cleared. -/
theorem seg_clear (hp : NativeRustcX64.Placed code k) (h : F.PassCtx rt) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 2128))
    (hrsp : reg st.data .rsp = F.R) (hfm : Mapped st.data.dmem (F.R - 8#64) 2456) (him : (st.data.dmem.get? F.it).isSome)
    (hwit : WordAt st.data.dmem (F.R + BitVec.ofNat 64 64) 8 F.it.toNat) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 2131) ∧ reg st'.data .rsp = F.R ∧ st'.data.df = st.data.df ∧
      reg st'.data .rbx = reg st.data .rbx ∧ WordAt st'.data.dmem F.it 1 0 ∧ Kept st.data.dmem st'.data.dmem ∧
      SameOutside st.data.dmem st'.data.dmem (InRange F.it 1)) st := by
  let env : Env := renv F.R st.data [(F.it, 1)] []
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨hfm, h.stack.frame.noWrap⟩, ⟨fun i hi ↦ by
      obtain rfl : i = 0 := by omega
      rw [add_ofNat_zero]
      exact him, it_nw⟩, trivial⟩ ?_
    intro r r' b b' n n' hr hne h1 h2
    have hr2 : r < 2 := (List.getElem?_eq_some_iff.mp h1).1
    have hr2' : r' < 2 := (List.getElem?_eq_some_iff.mp h2).1
    rcases (show r = 0 ∧ r' = 1 ∨ r = 1 ∧ r' = 0 by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases h1 <;> cases h2
    · exact frame_it h.stack.frame h.itStk
    · exact apart_symm (frame_it h.stack.frame h.itStk)
  have hm0 : Match env clearS st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨renv_rsp hrsp, trivial⟩ trivial trivial ⟨?_, trivial⟩
    show env.load 0 72 8 = F.it + BitVec.ofInt 64 0
    rw [show env.load 0 72 8 = (Sym.load 0 (64 + 8) 8).eval env from rfl, renv_word hwit, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact (BitVec.add_zero _).symm
  obtain ⟨hs, hmem, hbx, hwi⟩ := sC_S
  have hb1 : env.regions[1]? = some (F.it, 1) := rfl
  refine walk_then hp sC_eq hwf ⟨trivial, trivial⟩ hpc hm0 ⟨?_, trivial⟩
  rintro ⟨d, pc⟩ ⟨hm', -, hpc'⟩
  refine .done _ ⟨hpc', (hm'.regs .rsp _ hs).trans (rsp8 F.R), hm'.df, hm'.regs .rbx _ hbx, ?_, fun q hq ↦ hm'.kept_ro hwf q hq, fun q hq ↦ ?_⟩
  · have hw := ProverX64V3Clmul.Pool.Fixups.wordAt_of_write hm' hb1 (off := 0) (n := 1) (v := .lit 0) (x := 0) (by decide)
      (wroteAt_get (by rw [hmem]; decide)) rfl (by decide) (by decide)
    rwa [add_ofNat_zero] at hw
  · refine get?_of_unwritten hm' hwf hwi fun r hr b sz hb hin ↦ ?_
    rw [List.mem_singleton] at hr; subst hr; rw [hb1] at hb; cases hb
    exact hq hin

/-- **A dispatch code of the segments' site**: its lock and release at the site's places, its count the frame's word at `72`. -/
@[expose] def SegPass (C : PassCode) : Prop :=
  C.lock.vt = segVt ∧ C.lock.ed = 448 ∧ C.lock.lo = 16 ∧ C.lock.nS = .load 0 (72 + 8) 8 ∧ C.unlock.out = 2128 ∧ C.win.kb = true

/-- **From the lock to the site's end**, with two threads or more, at a memory that differs from the site's start in `IN_TASK` only. -/
theorem seg_pass (C : PassCode) (hC : SegPass C) (hp : NativeRustcX64.Placed code k) (hbud : rt.budget ≤ F.Sd) (h : F.PassCtx rt) (hT : 2 ≤ F.T)
    (hwit : WordAt F.d (F.R + BitVec.ofNat 64 64) 8 F.it.toNat) {n : Nat} {J Rd Wr : BitVec 64 → Prop} {W : Claim → BitVec 64 → Prop}
    (hn : WordAt F.d (F.R + BitVec.ofNat 64 72) 8 n) (hj : F.JobPreWide (segJob n J Rd Wr W))
    {End : MachineData → DataMem → RtState → (Nat → BitVec 64 × Nat) → Prop}
    (hrun : ∀ e, Kept F.d e → SameOutside F.d e (InRange F.it 1) → F.JobRuns rt (segJob n J Rd Wr W) 16 e End)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + C.lock.start)) (hrsp : reg st.data .rsp = F.R) (hdf : st.data.df = false)
    (hk1 : Kept F.d st.data.dmem) (hs1 : SameOutside F.d st.data.dmem (InRange F.it 1)) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      (st'.pc = Host.addrOf (k + 2131) ∧ SegOut F rt (segJob n J Rd Wr W) End (reg st.data .rbx) st'.data)) st := by
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hC
  have N1 : F.Near st.data.dmem := ⟨hk1, fun q hq ↦ hs1 q fun hin ↦ hq (.inr (.inl hin))⟩
  have hw1 : ∀ {o v : Nat}, o + 8 ≤ 2448 → WordAt F.d (F.R + BitVec.ofNat 64 o) 8 v → WordAt st.data.dmem (F.R + BitVec.ofNat 64 o) 8 v :=
    fun ho hw ↦ hw.of_agree fun i hi ↦ by
      rw [ProverAsm.Runtime.add_ofNat_add_ofNat]
      exact hs1 _ (frame_not_it h (by omega))
  refine (SiteG.pool_pass C c1 c2 hp hbud h hj hT hpc hrsp hdf (.inr ⟨72, c4, hw1 (by decide) hn⟩) N1
    (fun i hi ↦ hs1 _ (h.pool_clean hT ⟨hT, .inl (inRange_ofLt hi)⟩).2.2) (c3 ▸ hrun _ hk1 hs1)).bind fun st2 h2 ↦ ?_
  rcases h2 with h2 | ⟨hpc2, hrsp2, hdf2, hbx2, hfr2, hst2, σ', l', m, d, hr, hrt, htl, hN, hrspm, hE, hkd, hsd⟩
  · exact .done _ (.inl h2)
  rw [c5] at hpc2
  have hfr : ∀ o < 2448, o < 16 ∨ 24 ≤ o → st2.data.dmem.get? (F.R + BitVec.ofNat 64 o) = F.d.get? (F.R + BitVec.ofNat 64 o) := fun o ho hl ↦
    (hfr2 o ho (by rw [c3]; exact hl)).trans (hs1 _ (frame_not_it h ho))
  have kept : ∀ {q}, F.NearW q → (st2.data.dmem.get? q).isSome := fun hq ↦
    have hs := h.near_off hq
    hr.kept _ (offRt_not_rtMem hs.2 hs.1) hs.1
  have hC := h.move hr hrt htl fun q hq ↦ by
    rcases hq with hq | hq | ⟨-, hq⟩
    · exact hst2 q (h.stat (.inl hq)) fun hw ↦ (hj.wrJ q hw).2.2.1 (.inl hq)
    · exact hst2 q (h.stat (.inr hq)) fun hw ↦ (hj.wrJ q hw).2.2.1 (.inr hq)
    · exact hst2 q (h.ro hT hq) fun hw ↦ (hj.wrJ q hw).2.2.2 hT hq
  refine (seg_clear hp h hpc2 hrsp2 (fun i hi ↦ kept (.inl (h.stack.frame.frame_stk hi))) (kept (.inr (.inl (BarFix.self _)))) (hwit.of_agree fun i hi ↦ ?_)).mono
    fun st3 ⟨hpc3, hrsp3, hdf3, hbx3, hit3, hk3, hs3⟩ ↦ .inr ⟨hpc3, ?_⟩
  · rw [ProverAsm.Runtime.add_ofNat_add_ofNat]
    exact hfr _ (by omega) (by omega)
  exact
    { rsp := hrsp3
      df := hdf3.trans hdf2
      rbx := hbx3.trans (hbx2 c6)
      fr := fun o ho hl ↦ (hs3 _ (frame_not_it h ho)).trans (hfr o ho hl)
      it := hit3
      still := fun q hq hw ↦ (hs3 q hq.it).trans (hst2 q hq hw)
      next := ⟨σ', l', st2.data.dmem, hr, hC, ⟨hk3, fun q hq ↦ hs3 q fun hin ↦ hq (.inr (.inl hin))⟩, hs3, m, d, hN, hrspm, hE, hkd, hsd⟩ }

/-- **The segments' dispatch**: from the site's start (`2006`), with `IN_TASK` clear, the pool set up (`PassCtx`), the task count `j.n` the frame's word at
`72`, the pinned code reaches a stop entry (a claim's), the inline path (`2019`) with fewer than two threads and only `IN_TASK` changed, or the site's end
(`2131`) with `SegOut`. `hj`: the job's bytes, the environment in the frame from byte `24` on; `hrun`: its dispatch theorem at each memory that the site can publish it in, to any end `End`. -/
theorem seg_dispatch_wide (hp : NativeRustcX64.Placed code k) (hbud : rt.budget ≤ F.Sd) (h : F.PassCtx rt) (hit : WordAt F.d F.it 1 0)
    (hwit : WordAt F.d (F.R + BitVec.ofNat 64 64) 8 F.it.toNat) {n : Nat} {J Rd Wr : BitVec 64 → Prop} {W : Claim → BitVec 64 → Prop}
    (hn : WordAt F.d (F.R + BitVec.ofNat 64 72) 8 n) (hj : F.JobPreWide (segJob n J Rd Wr W))
    {End : MachineData → DataMem → RtState → (Nat → BitVec 64 × Nat) → Prop}
    (hrun : 2 ≤ F.T → ∀ e, Kept F.d e → SameOutside F.d e (InRange F.it 1) → F.JobRuns rt (segJob n J Rd Wr W) 16 e End)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 2006)) (hrsp : reg st.data .rsp = F.R) (hdf : st.data.df = false) (hmem : st.data.dmem = F.d) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      (st'.pc = Host.addrOf (k + 2019) ∧ F.T < 2 ∧ reg st'.data .rsp = F.R ∧ st'.data.df = false ∧ reg st'.data .rbx = reg st.data .rbx ∧
        Kept F.d st'.data.dmem ∧ SameOutside F.d st'.data.dmem (InRange F.it 1)) ∨
      (st'.pc = Host.addrOf (k + 2131) ∧ 2 ≤ F.T ∧ SegOut F rt (segJob n J Rd Wr W) End (reg st.data .rbx) st'.data)) st := by
  refine (seg_head hp (headPlace h) hit hwit hpc hrsp hmem).bind fun st1 ⟨hpc1, hrsp1, hdf1, hbx1, hk1, hs1⟩ ↦ ?_
  rcases hpc1 with ⟨hpc1, hT⟩ | ⟨hpc1, hT⟩
  swap
  · exact .done _ (.inr (.inl ⟨hpc1, hT, hrsp1, hdf1.trans hdf, hbx1, hk1, hs1⟩))
  exact (seg_pass segCode ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hp hbud h hT hwit hn hj (hrun hT) hpc1 hrsp1 (hdf1.trans hdf) hk1 hs1).mono fun _ h' ↦
    h'.imp_right fun h' ↦ .inr ⟨h'.1, hT, hbx1 ▸ h'.2⟩

/-- **`seg_dispatch_wide` for an environment from byte `448` on** (`JobPre`). -/
theorem seg_dispatch (hp : NativeRustcX64.Placed code k) (hbud : rt.budget ≤ F.Sd) (h : F.PassCtx rt) (hit : WordAt F.d F.it 1 0)
    (hwit : WordAt F.d (F.R + BitVec.ofNat 64 64) 8 F.it.toNat) {n : Nat} {J Rd Wr : BitVec 64 → Prop} {W : Claim → BitVec 64 → Prop}
    (hn : WordAt F.d (F.R + BitVec.ofNat 64 72) 8 n) (hj : F.JobPre (segJob n J Rd Wr W))
    {End : MachineData → DataMem → RtState → (Nat → BitVec 64 × Nat) → Prop}
    (hrun : 2 ≤ F.T → ∀ e, Kept F.d e → SameOutside F.d e (InRange F.it 1) → F.JobRuns rt (segJob n J Rd Wr W) 16 e End)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 2006)) (hrsp : reg st.data .rsp = F.R) (hdf : st.data.df = false) (hmem : st.data.dmem = F.d) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      (st'.pc = Host.addrOf (k + 2019) ∧ F.T < 2 ∧ reg st'.data .rsp = F.R ∧ st'.data.df = false ∧ reg st'.data .rbx = reg st.data .rbx ∧
        Kept F.d st'.data.dmem ∧ SameOutside F.d st'.data.dmem (InRange F.it 1)) ∨
      (st'.pc = Host.addrOf (k + 2131) ∧ 2 ≤ F.T ∧ SegOut F rt (segJob n J Rd Wr W) End (reg st.data .rbx) st'.data)) st :=
  seg_dispatch_wide hp hbud h hit hwit hn hj.wide hrun hpc hrsp hdf hmem

end

end ProverX64V3Clmul.Pool.SegRun

#guard_axioms ProverX64V3Clmul.Pool.SegRun.seg_dispatch
#guard_axioms ProverX64V3Clmul.Pool.SegRun.seg_dispatch_wide
