module

public import ProverX64V3Clmul.Ntt.Transform.ValTls
public import ProverX64V3Clmul.Ntt.Transform.ValRepl
public import ProverX64V3Clmul.Ntt.Transform.SegGa
public import ProverX64V3Clmul.Ntt.Transform.Tls
public import ProverX64V3Clmul.Ntt.Transform.ValGaWin

/-!
# `transform`'s phase memory across `replicate`

`Call.pm_repl`: at `replicate`'s call (directive 840, from `c820` to `c841`), RSP the frame's base, RDI the
window's words, RSI their count, RCX the message's (`windowRows · numNtts / 2^start`), RDX `0` (the window's
first replica), when no gathered pass ran (the source `InPlace`): the phase-memory part `Call.pm` at `c820` gives
`replicate`'s precondition (`ReplicateFnPre`, `Call.replPre`) for the runtime and the scratch lines of the
dispatches so far; after its return (`ReplicateFnPost`) the mapped memory is kept, a byte it changed is in the
outer memory or was not data memory at the entry (`Call.repl_out`), and the part at `c841` holds: the window
holds the model's `replicate` (`Call.s3`, `Call.s3_inPlace`), the dispatches' facts at the runtime it leaves.

A byte safe from the dispatches (`Call.ArgSafe`) is none `replicate` may write but the window
(`Call.ArgSafe.not_dispMem`); the bytes a dispatch reads and the scratches' are none of the cuts' regions
(`Pre.out_of_rt`).
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverX64V3Clmul.DispKit ProverAsm.Contract.Commit.TransformJobs
open ProverAsm.Model.Ntt LeanVM.Parameters

set_option Elab.async false

@[expose] public section

section
variable [Host] {c : Call} {bs : List Nat} {σc : RtState} {lines : Nat → BitVec 64 × Nat} {d : MachineData}

/-! ## The plan with no gathered pass -/

omit [Host] in
/-- With no gathered pass the plan does not read the lanes. -/
theorem Call.readsLanes_of_no (hno : ¬ c.a.start < c.plan.deepStart) : c.plan.readsLanes = false := by
  cases h : c.plan.readsLanes
  · rfl
  · exact absurd (Plan.start_lt_of_readsLanes h) hno

/-- With no gathered pass the window is the whole domain (a window of half reads the lanes). -/
theorem Pre.win_full (h : Pre c) (hno : ¬ c.a.start < c.plan.deepStart) : c.a.windowRows = 2 ^ c.a.N := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, -, -, -, -, -, -, hrows, -⟩ := h.pre
  rcases hrows with he | ⟨-, hr⟩
  · exact he
  have hr' := (ProverAsm.Contract.Commit.BlockLog.rebuildsFromLanes_iff _ _ _ _).2 hr
  simp only [Plan.rebuildsFromLanes, Bool.and_eq_true] at hr'
  have := Call.readsLanes_of_no hno
  simp_all

omit [Host] in
/-- **With no gathered pass `replicate` builds the replicas** from the transpose's window. -/
theorem Call.s3_inPlace (hno : ¬ c.a.start < c.plan.deepStart) (pool : Pool) (f z : ProverAsm.Model.Ntt.Buf) :
    (c.s3 pool f z).2 = replicate none c.a.numNtts (2 ^ (c.a.N - c.a.start)) c.a.firstRow c.a.windowRows
      (c.s2 pool f z).2.1 := by
  have h1 : (c.s1 f).1 = .inPlace := by
    simp [Call.s1, prepSource, Call.readsLanes_of_no hno]
  have h2 : (c.s2 pool f z).1 = .inPlace := by
    rw [Call.s2, gathered_nil hno]
    exact h1
  rw [Call.s3, h2]
  rfl

end

section
variable [Host] {c : Call} {bs : List Nat} {σc : RtState} {lines : Nat → BitVec 64 × Nat} {d : MachineData}

/-! ## The bytes `replicate` may write -/

/-- **A byte none `replicate` may write**, from a call at the frame's base after the dispatches so far: off
`transform`'s stack, none the runtime could change at the entry, none a dispatch reads, no scratch's. -/
theorem Call.DoneAt.not_dispMem (h : Pre c) (hd : c.DoneAt bs σc lines d)
    (hr : rspOf d = rspOf c.m0 - BitVec.ofNat 64 fsz) {q : BitVec 64} (hst : ¬ scratchRet c.m0 c.S q)
    (hrt : ¬ RtMem c.σ c.T c.sc.lines c.m0.dmem q) (hrd : ¬ DispatchReads c.pool c.wp c.T c.cell c.m0.dmem q)
    (hscr : ¬ InRegions (c.sc.regions c.T) q) :
    ¬ DispatchMem (c.S - fsz) σc c.pool c.wp c.T ⟨c.sc.tbs, c.sc.off, lines⟩ d q := by
  have hD := hd.choose_spec.1
  rintro (h1 | h1 | h1 | h1 | (⟨i, hi, h1 | h1⟩ | h1 | h1))
  · exact hst (scratch_ret (h.below_frame' hr h1))
  · exact hrt (hd.rtMem (.inl h1))
  · exact hrt (hd.rtMem (.inr (.inl h1)))
  · exact hrd (.inl (hD.2.2.2.1 q h1))
  · exact hscr ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, h1⟩
  · exact hrt (hd.rtMem (.inr (.inr ⟨i, hi, h1⟩)))
  · exact hrt (hd.rtMem (.inl h1))
  · exact hrt (hd.rtMem (.inr (.inl h1)))

/-- A safe byte is none `replicate` may write. -/
theorem Call.ArgSafe.not_dispMem (h : Pre c) {q : BitVec 64} (hs : c.ArgSafe q) (hd : c.DoneAt bs σc lines d)
    (hr : rspOf d = rspOf c.m0 - BitVec.ofNat 64 fsz) :
    ¬ DispatchMem (c.S - fsz) σc c.pool c.wp c.T ⟨c.sc.tbs, c.sc.off, lines⟩ d q :=
  hd.not_dispMem h hr hs.stk hs.rt0 hs.reads hs.scr

/-- The dispatcher's `IN_TASK` byte is none a dispatch reads and no scratch's. -/
theorem Pre.it_reads (h : Pre c) :
    ¬ DispatchReads c.pool c.wp c.T c.cell c.m0.dmem c.itA ∧ ¬ InRegions (c.sc.regions c.T) c.itA := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, hR, hSP, -, -, -, -, -, -, hSA, -⟩ := h.pre
  have mI : (c.itA, 1) ∈ c.rs ev tb := List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
  have := h.rs_off hR hSP hSA mI (ProverX64V3Clmul.DispKit.inRange_self _)
  exact ⟨this.2.2.2.2, this.2.2.2.1⟩

/-- **A byte off `transform`'s stack, the stack argument, the arguments' headers and `TOPOLOGY`** is in the outer
memory. -/
theorem Pre.out_of (h : Pre c) {q : BitVec 64} (hst : ¬ scratchRet c.m0 c.S q)
    (hrs : ∀ r ∈ [(off (rspOf c.m0) 8, 8), (reg c.m0 .rdi, 48), (c.a.win, windowBytes), (c.a.src, 32),
      (reg c.m0 .rsi, nttBytes)], ¬ InRange r.1 r.2 q)
    (htopo : ¬ InRange (addrOf topologyLabel) 20 q) : c.Out q := by
  obtain ⟨-, -, hRt, -, -, -, -, -, -, -, ev, tb, -, hrdx, -, -, -, -, -, -, -, -, hr8, -⟩ := h.pre
  rintro ⟨r, hr, hin⟩
  simp only [Call.regs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · -- the frame: the stack at the entry, or the stack argument above the return address
    have hS0 := hRt.1.1
    have hS := h.stack
    have hr8' := hRt.1.2.1
    by_cases ha : InRange (off (rspOf c.m0) 8) 8 q
    · exact hrs _ List.mem_cons_self ha
    refine hst ?_
    unfold InRange at hin ha
    unfold scratchRet InRange
    simp only [off, fsz] at hin hS ha
    have : c.S < 2 ^ 64 := by omega
    bv_omega
  · exact hrs (c.a.win, windowBytes) (by simp) (by
      rw [← hrdx]
      unfold InRange at hin ⊢
      simp only [windowBytes] at hin ⊢
      omega)
  · exact hrs (reg c.m0 .rsi, nttBytes) (by simp) (by
      unfold InRange at hin ⊢
      simp only [nttBytes] at hin ⊢
      omega)
  · exact hrs (c.a.src, 32) (by simp) (by rw [← hr8]; exact hin)
  · exact hrs (reg c.m0 .rdi, 48) (by simp) hin
  · exact htopo hin

/-- **A byte of the window's words** is in the outer memory. -/
theorem Pre.win_out (h : Pre c) {q : BitVec 64} (hq : InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q) :
    c.Out q := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, hR, -, -, -, -, -, -, -, hSA, -⟩ := h.pre
  have hs := h.argSafe (.inl hq)
  let rW : BitVec 64 × Nat := (c.a.w, 8 * (c.a.windowRows * c.a.numNtts))
  have mA : ∀ r ∈ c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb, r ∈ c.rs ev tb := fun r hr ↦
    List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hr))
  have mWA : rW ∈ c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb := by simp [TransformArgs.regions, rW]
  have mW : rW ∈ c.rs ev tb := mA _ mWA
  have hW := (hR.1 _ mW).1.1
  have apart : ∀ r ∈ c.rs ev tb, (Apart r.1 r.2 rW.1 rW.2 ∨ Apart rW.1 rW.2 r.1 r.2) →
      ¬ InRange r.1 r.2 q := fun r hr hap hin ↦ by
    rcases hap with hap | hap
    · exact not_both_of_apart hap (hR.1 r hr).1.1 hW hin hq
    · exact not_both_of_apart hap hW (hR.1 r hr).1.1 hq hin
  have hpA := (List.pairwise_append.mp (List.pairwise_append.mp (List.pairwise_cons.mp hR.2).2).1).1
  have hA5 : (c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb).Pairwise fun x y ↦ Apart x.1 x.2 y.1 y.2 := hpA
  simp only [TransformArgs.regions, nttRegions, List.cons_append, List.nil_append, List.pairwise_cons,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hA5
  refine h.out_of hs.stk ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact apart _ List.mem_cons_self (.inl ((List.pairwise_cons.mp hR.2).1 _ (List.mem_append_left _ (List.mem_append_left _ mWA))))
    · exact apart _ (mA _ (by simp [TransformArgs.regions])) (.inl hA5.1.2.1)
    · exact apart _ (mA _ (by simp [TransformArgs.regions])) (.inl hA5.2.1.1)
    · exact apart _ (mA _ (by simp [TransformArgs.regions])) (.inr hA5.2.2.1.1)
    · exact apart _ (mA _ (by simp [TransformArgs.regions, nttRegions])) (.inr hA5.2.2.1.2.2.1)
  · exact fun hin ↦ (hSA.2.2.2 q (.inr (.inl hin))).2.2.2 ⟨_, List.mem_append_right _ mW, hq⟩

/-- **A byte of the pool's memory at the entry** is in the outer memory. -/
theorem Pre.pool_out (h : Pre c) {q : BitVec 64} (hq : PoolMem c.pool c.wp c.T c.m0.dmem q) : c.Out q := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, hSA, -⟩ := h.pre
  obtain ⟨hst, -, -, hn⟩ := hSA.2.2.2 q (.inl hq)
  have mA : ∀ r ∈ c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb, r ∈ c.rs ev tb := fun r hr ↦
    List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hr))
  refine h.out_of hst (fun r hr hin ↦ hn ⟨r, List.mem_append_right _ ?_, hin⟩) fun hin ↦ hSA.1 q hq (.inl hin)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact List.mem_cons_self
  · exact mA _ (by simp [TransformArgs.regions])
  · exact mA _ (by simp [TransformArgs.regions])
  · exact mA _ (by simp [TransformArgs.regions])
  · exact mA _ (by simp [TransformArgs.regions, nttRegions])

/-- **What the runtime could change at the entry, or a scratch's byte**, is in the outer memory or was not data
memory at the entry. -/
theorem Pre.out_of_rt (h : Pre c) {q : BitVec 64}
    (hq : RtMem c.σ c.T c.sc.lines c.m0.dmem q ∨ InRegions (c.sc.regions c.T) q) : c.Out q ∨ Unm c.m0 q := by
  by_cases hu : Unm c.m0 q
  · exact .inr hu
  refine .inl fun hr ↦ ?_
  obtain ⟨hown, hscr, -⟩ := h.regs_safe hr
  rcases hq with (h1 | h1 | ⟨i, hi, h1⟩) | h1
  · exact hown h1
  · exact hu h1
  · exact hscr ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
      List.mem_cons_of_mem _ List.mem_cons_self⟩, h1⟩
  · exact hscr h1

omit [Host] in
/-- `replicate`'s vtable is one of `transform`'s. -/
theorem repl_vt : (replicateVtableLabel, (transformVtables.lookup replicateVtableLabel).getD "") ∈ transformVtables :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))

/-- **`replicate`'s precondition** at its call from the frame's base after the dispatches so far, the read-only
bytes as at the entry, `IN_TASK` clear, RDI the window's words, RSI their count, RCX the message's, RDX `0`, with
no gathered pass: for the runtime and the scratch lines of the dispatches so far, the window's rows held, the
message's `2^(N - start)`. Its regions (`replRegions`: the window's words, `IN_TASK`'s byte, its `tls_index`, and
`replicate`'s vtable) are `TransformPre`'s, so the entry's `Regions`, `ScratchPre`, `PanicFree` and `SharedApart`
give theirs, and the entry's `InlineDispatchPre` for `transform`'s vtables gives the one for `replicate`'s. -/
theorem Call.replPre (h : Pre c) (hno : ¬ c.a.start < c.plan.deepStart) (hd : c.DoneAt bs σc lines d)
    (hro : c.RoAt d.dmem) (hit : WordAt d.dmem c.itA 1 0) (hr : rspOf d = rspOf c.m0 - BitVec.ofNat 64 fsz)
    (hdi : reg d .rdi = c.a.w)
    (hsi : (reg d .rsi).toNat = c.a.windowRows * c.a.numNtts)
    (hcx : (reg d .rcx).toNat = c.a.windowRows * c.a.numNtts / 2 ^ c.a.start) (hdx : reg d .rdx = 0)
    (hdf : d.df = false) :
    ReplicateFnPre c.rt (c.S - fsz) σc c.T c.pool c.wp c.cell ⟨c.sc.tbs, c.sc.off, lines⟩ c.a.numNtts
      c.a.windowRows (2 ^ (c.a.N - c.a.start)) [] d := by
  have ⟨_, hD, _, _, hK⟩ := hd
  obtain ⟨-, h16, hRt, -, -, -, -, -, -, hVts, ev, tb, -, -, -, -, -, hsN, -, -, -, -, -, -, -, -, -, -, -, hnl,
    hnlle, -, -, -, -, -, -, hR, hSP, hPF, -, hIDP, -, -, -, hSA, -⟩ := h.pre
  have hwf := h.win_full hno
  have hpos : 0 < c.a.numNtts := by omega
  have mW : (c.a.w, 8 * (c.a.windowRows * c.a.numNtts)) ∈ c.rs ev tb :=
    List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  have hwreg := hR.1 _ mW
  have hnw : NoWrap c.a.w (8 * (c.a.windowRows * c.a.numNtts)) := hwreg.1.1
  -- a scratch's byte at the call: a scratch's at the entry, or one the runtime could change at the call
  have scr' : ∀ p, InRegions (Scratches.regions ⟨c.sc.tbs, c.sc.off, lines⟩ c.T) p →
      InRegions (c.sc.regions c.T) p ∨ RtMem σc c.T lines d.dmem p := by
    rintro p ⟨r, hr', hin⟩
    obtain ⟨i, hi, hr'⟩ := List.mem_flatMap.mp hr'
    rcases List.mem_cons.mp hr' with rfl | hr'
    · exact .inl ⟨_, List.mem_flatMap.mpr ⟨i, hi, List.mem_cons_self⟩, hin⟩
    · rw [List.mem_singleton] at hr'
      subst hr'
      exact .inr (.inr (.inr ⟨i, List.mem_range.mp hi, hin⟩))
  -- a byte a dispatch reads: none the runtime could change at the entry
  have drNot : ∀ p, DispatchReads c.pool c.wp c.T c.cell c.m0.dmem p → ¬ RtMem c.σ c.T c.sc.lines c.m0.dmem p := by
    intro p hp
    obtain ⟨hm, -, hown, -, hscr⟩ := h.reads_off hp
    rintro (h1 | h1 | ⟨i, hi, h1⟩)
    · exact hown h1
    · exact not_isNone_of_isSome hm h1
    · exact hscr ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
        List.mem_cons_of_mem _ List.mem_cons_self⟩, h1⟩
  have hvr0 : (addrOf replicateVtableLabel, vtableCall + 8) ∈ vtableRegions (dispatchVtables transformVtables) :=
    List.mem_map.mpr ⟨(replicateVtableLabel, vtableCall + 8), List.mem_map.mpr ⟨_, repl_vt, rfl⟩, rfl⟩
  have hvr : (addrOf replicateVtableLabel, vtableCall + 8) ∈ roRs := List.mem_append_left _ (List.mem_append_left _ hvr0)
  have hT0 : (addrOf inTaskTlsIndexLabel, 16) ∈ roRs := List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
  have e2 : 2 ^ c.a.N = 2 ^ (c.a.N - c.a.start) * 2 ^ c.a.start := by
    rw [← Nat.pow_add, Nat.sub_add_cancel hsN]
  -- `replicate`'s regions: the window's words, `IN_TASK`'s byte, its `tls_index`, the vtable
  have hL : replRegions d c.a.numNtts c.a.windowRows [] (c.sc.tbs 0) ++
      vtableRegions (dispatchVtables replicateVtables) =
      [(c.a.w, 8 * (c.a.windowRows * c.a.numNtts)), (c.itA, 1), (addrOf inTaskTlsIndexLabel, 16),
        (addrOf replicateVtableLabel, vtableCall + 8)] := by
    unfold replRegions
    rw [hdi, hdx, ite_eq_left rfl]
    rfl
  -- each one of `TransformPre`'s regions, data memory at the entry
  have mI : (c.itA, 1) ∈ c.rs ev tb := List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
  have mT : (addrOf inTaskTlsIndexLabel, 16) ∈ c.rs ev tb := List.mem_cons_of_mem _ (List.mem_append_right _ (mem_ro hT0))
  have mV : (addrOf replicateVtableLabel, vtableCall + 8) ∈ c.rs ev tb :=
    List.mem_cons_of_mem _ (List.mem_append_right _ (mem_ro hvr))
  have memL : ∀ r ∈ [(c.a.w, 8 * (c.a.windowRows * c.a.numNtts)), (c.itA, 1), (addrOf inTaskTlsIndexLabel, 16),
      (addrOf replicateVtableLabel, vtableCall + 8)], r ∈ c.rs ev tb ∧ Mapped c.m0.dmem r.1 r.2 := by
    intro r hr'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl
    · exact ⟨mW, fun i hi ↦ (h.argSafe (.inl (ProverAsm.Commit.X64.inRange_add _ hi))).mapped⟩
    · exact ⟨mI, fun i hi ↦ by
        obtain rfl : i = 0 := by omega
        exact hIDP.2.2.2.2.1 0 (by decide)⟩
    · exact ⟨mT, hIDP.2.2.1⟩
    · exact ⟨mV, (hIDP.1 _ (List.mem_append_left _ hvr0)).1⟩
  -- a byte of them: none the runtime could change at the entry, no scratch's, none a dispatch reads, off the stack
  have safeL : ∀ r ∈ [(c.a.w, 8 * (c.a.windowRows * c.a.numNtts)), (c.itA, 1), (addrOf inTaskTlsIndexLabel, 16),
      (addrOf replicateVtableLabel, vtableCall + 8)], ∀ q, InRange r.1 r.2 q →
      ¬ RtMem c.σ c.T c.sc.lines c.m0.dmem q ∧ ¬ InRegions (c.sc.regions c.T) q ∧
        ¬ DispatchReads c.pool c.wp c.T c.cell c.m0.dmem q ∧ ¬ scratchRet c.m0 c.S q := by
    intro r hr' q hq
    obtain ⟨hst, hown, -, hscr, hrd⟩ := h.rs_off hR hSP hSA (memL r hr').1 hq
    have hmap : (c.m0.dmem.get? q).isSome := by
      obtain ⟨j, hj, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
      exact (memL r hr').2 j hj
    refine ⟨?_, hscr, hrd, hst⟩
    rintro (h1 | h1 | ⟨i, hi, h1⟩)
    · exact hown h1
    · exact not_isNone_of_isSome hmap h1
    · exact hscr ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
        List.mem_cons_of_mem _ List.mem_cons_self⟩, h1⟩
  -- what the runtime could change at the entry is off the stack
  have rtStk : ∀ q, RtMem c.σ c.T c.sc.lines c.m0.dmem q → ¬ scratchRet c.m0 c.S q := by
    rintro q (h1 | h1 | ⟨i, hi, h1⟩) hs
    · exact hRt.2.2.2.1 q hs h1
    · obtain ⟨j, hj, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hs
      exact not_isNone_of_isSome (hRt.1.2.2 j hj) h1
    · exact hIDP.2.1 q ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
        List.mem_cons_of_mem _ List.mem_cons_self⟩, h1⟩ hs
  -- what the dispatch `replicate` inlines needs: the entry's for `transform`'s vtables, at the call
  have hIL : InlineDispatchPre (c.S - fsz) σc c.T c.pool c.wp ⟨c.sc.tbs, c.sc.off, lines⟩ replicateVtables d := by
    have hro2 : vtableRegions (dispatchVtables replicateVtables) ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] =
        [(addrOf replicateVtableLabel, vtableCall + 8), (addrOf inTaskTlsIndexLabel, 16)] := rfl
    have key : ∀ r, r ∈ vtableRegions (dispatchVtables transformVtables) ++
        tlsIndexRegions [addrOf inTaskTlsIndexLabel] →
        r ∈ [(c.a.w, 8 * (c.a.windowRows * c.a.numNtts)), (c.itA, 1), (addrOf inTaskTlsIndexLabel, 16),
          (addrOf replicateVtableLabel, vtableCall + 8)] →
        Mapped d.dmem r.1 r.2 ∧ ∀ i < r.2, ¬ σc.own (r.1 + BitVec.ofNat 64 i) ∧
          ¬ PoolMem c.pool c.wp c.T d.dmem (r.1 + BitVec.ofNat 64 i) := fun r hr0 hrL ↦
      ⟨fun i hi ↦ hK _ ((hIDP.1 r hr0).1 i hi), fun i hi ↦
        ⟨fun ho ↦ (safeL r hrL _ (ProverAsm.Commit.X64.inRange_add _ hi)).1 (hd.rtMem (.inl ho)),
          fun hpm ↦ ((hIDP.1 r hr0).2 i hi).2 (hD.2.2.2.1 _ hpm)⟩⟩
    refine ⟨?_, fun p hp hs ↦ ?_, fun i hi ↦ hK _ (hIDP.2.2.1 i hi), ?_, hit⟩
    · rw [hro2]
      intro r hr'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl
      · exact key _ (List.mem_append_left _ hvr0) (by simp)
      · exact key _ (List.mem_append_right _ List.mem_cons_self) (by simp)
    · have hs0 := h.below_frame hr hs
      rcases scr' p hp with h1 | h1
      · exact hIDP.2.1 p h1 hs0
      · exact rtStk p (hd.rtMem h1) hs0
    · refine hIDP.2.2.2.1.of_agree fun i hi ↦ ?_
      refine hro _ ⟨_, hT0, ?_⟩
      show ((addrOf inTaskTlsIndexLabel + 8#64 + BitVec.ofNat 64 i) - addrOf inTaskTlsIndexLabel).toNat < 16
      rw [BitVec.add_assoc, BitVec.add_comm, BitVec.add_sub_cancel,
        show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add, BitVec.toNat_ofNat]
      omega
  -- the regions: off the stack below the frame, none of the runtime's, apart from the GOT slots, pairwise apart
  have hRL : Regions σc d (c.S - fsz) [(c.a.w, 8 * (c.a.windowRows * c.a.numNtts)), (c.itA, 1),
      (addrOf inTaskTlsIndexLabel, 16), (addrOf replicateVtableLabel, vtableCall + 8)] := by
    refine ⟨fun r hr' ↦ ⟨⟨(hR.1 r (memL r hr').1).1.1, ?_⟩, fun i hi ho ↦
      (safeL r hr' _ (ProverAsm.Commit.X64.inRange_add _ hi)).1 (hd.rtMem (.inl ho)),
      (hR.1 r (memL r hr').1).2.2⟩, ?_⟩
    · have := (hR.1 r (memL r hr').1).1.2
      have := h.stack
      rw [hr, h.frame_base]
      unfold Apart at *
      omega
    · have hAI := List.pairwise_append.mp (List.pairwise_cons.mp hR.2).2
      have hI := List.pairwise_cons.mp hAI.2.1
      have hRo := List.pairwise_append.mp (List.pairwise_append.mp hI.2).1
      have mWA : (c.a.w, 8 * (c.a.windowRows * c.a.numNtts)) ∈
          c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb ++ tableRegions transformTables :=
        List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      have hTV : Apart (addrOf replicateVtableLabel) (vtableCall + 8) (addrOf inTaskTlsIndexLabel) 16 :=
        hRo.2.2 _ hvr0 _ List.mem_cons_self
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
      refine ⟨⟨hAI.2.2 _ mWA _ List.mem_cons_self, hAI.2.2 _ mWA _ (mem_ro hT0), hAI.2.2 _ mWA _ (mem_ro hvr)⟩,
        ⟨hI.1 _ hT0, hI.1 _ hvr⟩, ?_⟩
      unfold Apart at hTV ⊢
      omega
  unfold ReplicateFnPre
  dsimp only
  rw [hL, hdi]
  refine ⟨hdf, by rw [hr]; exact fbase_mod h16, hd.rtPre h hr, hD.2.2.1, hsi, ?_, hpos, Nat.two_pow_pos _,
    by rw [hwf]; exact Nat.pow_dvd_pow 2 (Nat.sub_le _ _),
    fun i hi ↦ hK _ (h.argSafe (.inl (ProverAsm.Commit.X64.inRange_add _ hi))).mapped, hnw,
    fun h0 ↦ absurd hdx h0, ?_, hIL, hRL, ?_, ⟨⟨hPF.1.1, ?_⟩, ?_⟩,
    ⟨fun q hq ↦ hSA.1 q (hD.2.2.2.1 q hq), hSA.2.1, hSA.2.2.1, fun q hq ↦ ?_⟩⟩
  · rw [hcx, hwf, e2, Nat.mul_assoc, Nat.mul_comm (2 ^ c.a.start), ← Nat.mul_assoc,
      Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  · -- the vtable, as at the entry
    intro v hv
    simp only [replicateVtables, List.mem_singleton] at hv
    subst hv
    have hvs := hVts _ repl_vt
    refine ⟨hvs.1.of_agree fun i hi ↦ hro _ ⟨_, hvr, ?_⟩, hvs.2⟩
    rw [add_add_ofNat]
    exact ProverAsm.Commit.X64.inRange_add _ (by unfold vtableCall; omega)
  · -- the scratches apart from the regions
    rintro p hp ⟨r, hr', hin⟩
    have hs := safeL r hr' p hin
    rcases scr' p hp with h1 | h1
    · exact hs.2.1 h1
    · exact hs.1 (hd.rtMem h1)
  · rw [hr, h.frame_base]
    have := hPF.1.2
    have := h.stack
    unfold Apart at *
    omega
  · -- `GLOBAL_PANIC_COUNT` apart from the regions and the scratches
    intro p hp hq
    have hdr : DispatchReads c.pool c.wp c.T c.cell c.m0.dmem p := by
      obtain ⟨r, hr', hin⟩ := hp
      rw [List.mem_singleton] at hr'
      subst hr'
      rw [ProverAsm.Runtime.panicCountAddr_eq] at hin
      exact .inr (.inr (.inr (.inr hin)))
    rcases List.mem_append.mp hq.choose_spec.1 with hr' | hr'
    · exact hPF.2 p hp ⟨_, List.mem_append_left _ (memL _ hr').1, hq.choose_spec.2⟩
    · rcases scr' p ⟨_, hr', hq.choose_spec.2⟩ with h1 | h1
      · exact hPF.2 p hp (by obtain ⟨r, hr, hin⟩ := h1; exact ⟨r, List.mem_append_right _ hr, hin⟩)
      · exact drNot p hdr (hd.rtMem h1)
  · -- a byte a dispatch reads: off the stack below the frame, none of the runtime's, apart from the GOT slots,
    -- the scratches and the regions
    have hq0 : DispatchReads c.pool c.wp c.T c.cell c.m0.dmem q := hq.imp_left (hD.2.2.2.1 q)
    obtain ⟨hst, -, hgot, hn⟩ := hSA.2.2.2 q hq0
    refine ⟨fun hs ↦ hst (h.below_frame hr hs), fun ho ↦ drNot q hq0 (hd.rtMem (.inl ho)), hgot, ?_⟩
    rintro ⟨r, hr', hin⟩
    rcases List.mem_append.mp hr' with hr' | hr'
    · rcases scr' q ⟨_, hr', hin⟩ with h1 | h1
      · exact hn (by obtain ⟨r, hr, hin⟩ := h1; exact ⟨r, List.mem_append_left _ hr, hin⟩)
      · exact drNot q hq0 (hd.rtMem h1)
    · exact hn ⟨_, List.mem_append_right _ (memL _ hr').1, hin⟩

/-- **Across `replicate`**, called from the frame's base at `c820` with no gathered pass run, RDI the window's
words, RSI their count, RCX the message's, RDX `0`: the phase-memory part gives `replicate`'s precondition for the
runtime and the scratch lines of the dispatches so far; after its return the mapped memory is kept, a byte it
changed is in the outer memory or was not data memory at the entry, and the part at `c841` holds, the ghosts
below `20` kept. -/
theorem Call.pm_repl_at {g : Nat → BitVec 64} (hP : c.pm 820 g d) (hno : ¬ c.a.start < c.plan.deepStart)
    (hr : rspOf d = g 17) (hdi : reg d .rdi = c.a.w) (hsi : (reg d .rsi).toNat = c.a.windowRows * c.a.numNtts)
    (hcx : (reg d .rcx).toNat = c.a.windowRows * c.a.numNtts / 2 ^ c.a.start) (hdx : reg d .rdx = 0)
    (hdf : d.df = false) :
    ∃ σ lines held msgRows, ReplicateFnPre c.rt (c.S - fsz) σ c.T c.pool c.wp c.cell ⟨c.sc.tbs, c.sc.off, lines⟩
        c.a.numNtts held msgRows [] d ∧
      ∀ g' d', (∀ n < 20, g' n = g n) →
        ReplicateFnPost c.rt (c.S - fsz) σ c.T c.pool c.wp c.cell ⟨c.sc.tbs, c.sc.off, lines⟩ c.a.numNtts
          c.a.firstRow held msgRows [] d d' →
        Kept d.dmem d'.dmem ∧ (∀ a, d'.dmem.get? a ≠ d.dmem.get? a → c.Out a ∨ Unm c.m0 a) ∧ c.pm 841 g' d' := by
  obtain ⟨h, h17, h8, hP2⟩ := hP
  have hP2' : c.PhN 2 d := hP2
  obtain ⟨⟨pool, f, z, hT, σc, lines, hD, hH, hit, hw, hro⟩, hmsg⟩ := hP2'
  rw [h17] at hr
  refine ⟨σc, lines, c.a.windowRows, 2 ^ (c.a.N - c.a.start),
    c.replPre h hno hD hro hit hr hdi hsi hcx hdx hdf, fun g' d' hg hpost ↦ ?_⟩
  have hnw := h.win_noWrap
  have hwf := h.win_full hno
  have hpos : 0 < c.a.numNtts := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hnl, hnlle, -⟩ :=
      h.pre
    omega
  have hM : 0 < 2 ^ (c.a.N - c.a.start) := Nat.two_pow_pos _
  have hMd : 2 ^ (c.a.N - c.a.start) ∣ c.a.windowRows := by rw [hwf]; exact Nat.pow_dvd_pow 2 (Nat.sub_le _ _)
  have hMle : 2 ^ (c.a.N - c.a.start) ≤ c.a.windowRows := Nat.le_of_dvd (by rw [hwf]; exact Nat.two_pow_pos _) hMd
  obtain ⟨σ2, lines2, hD2, hH2⟩ := hD.replicate h hH hpost (by unfold NoWrap at hnw; omega)
    (fun q hq ↦ .inr (.inl (by rwa [hdi] at hq))) fun q hq ↦ h.below_frame' hr hq
  simp only [ReplicateFnPost, hdi, hdx, ↓reduceIte] at hpost
  obtain ⟨σ', lines', hpa, -⟩ := hpost
  have hk : Kept d.dmem d'.dmem := hpa.2.1.2
  -- the memory `replicate` states: the window written, the rest `d`'s
  have he : ∀ q, ¬ InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q →
      (writeWin d.dmem c.a.w c.a.numNtts c.a.firstRow c.a.windowRows
        (replicate none c.a.numNtts (2 ^ (c.a.N - c.a.start)) c.a.firstRow c.a.windowRows
          (winBuf d.dmem c.a.w c.a.numNtts c.a.firstRow))).get? q = d.dmem.get? q := fun q hq ↦ by
    unfold writeWin
    rw [get?_writeBytes _ _ _ _ _ (by unfold NoWrap at hnw; omega)]
    split
    · next hin => exact absurd hin hq
    · rfl
  -- a byte `replicate` may not write keeps its value, but the window's, which is the stated memory's
  have same : ∀ q, ¬ InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q →
      ¬ DispatchMem (c.S - fsz) σc c.pool c.wp c.T ⟨c.sc.tbs, c.sc.off, lines⟩ d q →
      d'.dmem.get? q = d.dmem.get? q := fun q hq hm ↦
    (hpa.2.2.2 q (by rintro (⟨h1, -⟩ | h1); exacts [hm h1, h1])).trans (he q hq)
  refine ⟨hk, fun a ha ↦ ?_, h, (hg 17 (by decide)).trans h17, (hg 8 (by decide)).trans h8, ?_⟩
  · -- a byte `replicate` changed: the window's, or one code that dispatches may write
    by_cases hwa : InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) a
    · exact .inl (h.win_out hwa)
    by_cases hm : DispatchMem (c.S - fsz) σc c.pool c.wp c.T ⟨c.sc.tbs, c.sc.off, lines⟩ d a
    · rcases hm with h1 | h1 | h1 | h1 | (⟨i, hi, h1 | h1⟩ | h1 | h1)
      · -- the stack below the frame
        refine .inl (h.stack_out (scratch_ret (h.below_frame' hr h1)) ?_)
        obtain ⟨-, -, hRt, -⟩ := h.pre
        have hS := h.stack
        have hS0 := hRt.1.1
        have e1 : (rspOf c.m0 - BitVec.ofNat 64 fsz).toNat = (rspOf c.m0).toNat - fsz :=
          ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)
        have e3 : (rspOf c.m0 - BitVec.ofNat 64 c.S).toNat = (rspOf c.m0).toNat - c.S :=
          ProverAsm.Commit.X64.toNat_sub_ofNat hS0
        unfold scratch InRange at h1
        rw [hr, h.frame_base, BitVec.toNat_sub, e3] at h1
        rw [e1]
        have := a.isLt
        have := hRt.1.2.1
        omega
      · exact h.out_of_rt (.inl (hD.rtMem (.inl h1)))
      · exact h.out_of_rt (.inl (hD.rtMem (.inr (.inl h1))))
      · exact .inl (h.pool_out (hD.choose_spec.1.2.2.2.1 a h1))
      · exact h.out_of_rt (.inr ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, h1⟩)
      · exact h.out_of_rt (.inl (hD.rtMem (.inr (.inr ⟨i, hi, h1⟩))))
      · exact h.out_of_rt (.inl (hD.rtMem (.inl h1)))
      · exact h.out_of_rt (.inl (hD.rtMem (.inr (.inl h1))))
    · exact absurd (same a hwa hm) ha
  · -- the part at `c841`: the window holds the model's `replicate`
    show c.PhN 3 d'
    refine ⟨⟨pool, f, z, hT, σ2, lines2, hD2, hH2, ?_, ?_, ?_⟩, ?_⟩
    · have hI := h.it_rt
      refine hit.of_agree fun i hi ↦ ?_
      obtain rfl : i = 0 := by omega
      rw [show c.itA + BitVec.ofNat 64 0 = c.itA from BitVec.add_zero _]
      exact same _ (fun hq ↦ (h.argSafe (.inl hq)).it rfl)
        (hD.not_dispMem h hr hI.2 hI.1 h.it_reads.1 h.it_reads.2)
    · rw [Call.s3_inPlace hno]
      have hE := Call.winAt_writeWin hnw d.dmem
        (replicate none c.a.numNtts (2 ^ (c.a.N - c.a.start)) c.a.firstRow c.a.windowRows
          (winBuf d.dmem c.a.w c.a.numNtts c.a.firstRow))
      refine (hE.congr fun q hq ↦ hpa.2.2.2 q ?_).of_eq fun r hr l hl ↦ ?_
      · rintro (⟨h1, -⟩ | h1)
        exacts [(h.argSafe (.inl hq)).not_dispMem h hD hr h1, h1]
      · rw [replicate_eq none _ _ _ _ hpos hM hMd _ _ _ (by omega) (by omega) hl,
          replicate_eq none _ _ _ _ hpos hM hMd _ _ _ (by omega) (by omega) hl]
        simp only [msgWord, Nat.add_sub_cancel_left]
        have hdiv : (r % 2 ^ (c.a.N - c.a.start) * c.a.numNtts + l) / c.a.numNtts = r % 2 ^ (c.a.N - c.a.start) := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hl, Nat.zero_add]
        have hmod : (r % 2 ^ (c.a.N - c.a.start) * c.a.numNtts + l) % c.a.numNtts = l := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl]
        rw [hdiv, hmod]
        exact hw.winEq _ (Nat.lt_of_lt_of_le (Nat.mod_lt _ hM) hMle) l hl
    · exact fun q hq ↦ (same q (h.argSafe_ro hq).2 ((h.argSafe_ro hq).1.not_dispMem h hD hr)).trans (hro q hq)
    · -- the window's header and the tables: `replicate` writes none of their bytes
      exact hmsg.2.congr fun q hs hw' _ ↦ same q hw' (hs.not_dispMem h hD hr)

end

end

end ProverX64V3Clmul.Ntt.Transform
