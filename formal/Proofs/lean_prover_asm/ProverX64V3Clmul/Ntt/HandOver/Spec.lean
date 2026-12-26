module

public import ProverX64V3Clmul.Ntt.HandOver.Loop
public import ProverX64V3Clmul.Ntt.HandOver.Claim
public import NativeRustcX64.KeccakF.Inv
public import ProverAsm.Heavy

/-!
# `hand_over`'s task closure on x86-64

**`handOver_spec`**: the closure (`TwiddlesAdditiveNttF64Closure0.code`, `handOverVtableLabel`'s
trampoline), placed anywhere in the program, meets its contract (`HandOverSpec`), the sink's contract
read as `SinkSpecR` (`sinkSpecR_of_sinkSpec`). From the entry: the pushes (`wEntry`, `entry_step`) to
the head of the claim's first task, the task loop (`loop`, at the closure's site `site`) to its exit,
the pops and the return (`wExit`, `exit_step`), and from the closure's return (`Final`) the
trampoline's postcondition (`post_of_final`): memory the sink's calls' effects up to `Same` but for
the claim's frame (`ClaimPost`), the runtime's step (`RtStep`, the workers' scratches kept), the
job's heap in place (`JobHeap`) and gaining only blocks the claim allocated (`HeapOld`), each block it
leaves newly live in the heap or a line and the heap dropping none (`LiveInHeap`).
-/

namespace ProverX64V3Clmul.Ntt.HandOver

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs LeanVM.Parameters
open ProverX64V3Clmul.Ntt.TwiddlesAdditiveNttF64Closure0 (code)

@[expose] public section

namespace CCtx

variable (x : CCtx)

/-- The entry's environment: the frame (40 bytes from `F`), the word at RDI. -/
def entryEnv : Env := { Env.ofMachine x.m0 [(x.F, 40), (x.env, 8)] with roRegions := [1] }

/-- The pushed registers in the frame: RBX, R14, R15 at `F + 8` to `F + 24`. -/
def Pushed (d : DataMem) : Prop :=
  KeccakF.WordAt d (x.F + 8#64) (reg x.m0 .rbx) ∧ KeccakF.WordAt d (x.F + 16#64) (reg x.m0 .r14) ∧
    KeccakF.WordAt d (x.F + 24#64) (reg x.m0 .r15)

end CCtx

/-- **After the closure's return**: the calls' effects up to `Same` but for the claim's frame, the
callee-saved registers and the mapped memory but the runtime's (`RtMem`) kept, the direction flag clear, the kept bytes the
entry's. -/
structure Final [Kraken.Labels] (x : CCtx) (m : MachineData) : Prop where
  acc : ∃ G σ, Acc x.rt (scratch x.m0 x.S) x.σ0 x.T x.lines x.lines x.m0 x.j x.J x.H G σ m.dmem (x.y.E x.c.stop)
  saved : SavedOff (RtMem x.σ0 x.T x.lines x.m0.dmem) x.m0 m
  df : m.df = false
  keep : ∀ p, x.y.Keep p → m.dmem.get? p = x.m0.dmem.get? p

end

public section

section
variable [Host] {x : CCtx} {k : Nat}

namespace CCtx.Ok
variable (h : x.Ok)
include h

/-- **The entry's environment is well formed.** -/
theorem entryEnv_wf : x.entryEnv.WFRo := by
  have hF := (h.loop x.m0.dmem).frNw
  have hmem : (x.env, 8) ∈ x.rs := List.mem_cons_self
  refine Env.wf_of_ro ⟨⟨fun i hi ↦ (h.stack_safe (h.frame_stack hi)).2.2.1, by unfold NoWrap; exact hF⟩,
    ⟨(h.loop x.m0.dmem).rs_mapped_at (fun _ _ hp ↦ hp) hmem, h.nw _ hmem⟩, trivial⟩ ?_
  intro r r' b b' n n' hr hne h1 h2
  change [(x.F, 40), (x.env, 8)][r]? = some (b, n) at h1
  change [(x.F, 40), (x.env, 8)][r']? = some (b', n') at h2
  change r ∉ [1] at hr
  have hr2 := (List.getElem?_eq_some_iff.mp h1).1
  have hr2' := (List.getElem?_eq_some_iff.mp h2).1
  simp only [List.mem_singleton, List.length_cons, List.length_nil] at hr hr2 hr2'
  obtain rfl : r = 0 := by omega
  obtain rfl : r' = 1 := by omega
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq] at h1 h2
  obtain ⟨rfl, rfl⟩ := h1
  obtain ⟨rfl, rfl⟩ := h2
  exact apart_of_ne hF (by decide) (by decide) fun i hi j hj he ↦
    h.stackJ _ (h.frame_stack hi) (.inl ⟨(x.env, 8), hmem, he ▸ inRange_add' hj⟩)

omit [Host] h in
theorem F_add32 : x.F + BitVec.ofInt 64 32 = rspOf x.m0 := by
  show rspOf x.m0 - 32#64 + BitVec.ofInt 64 32 = _
  rw [show BitVec.ofInt 64 32 = 32#64 by decide, BitVec.sub_add_cancel]

/-- **The entry's machine is `entryS`'s.** -/
theorem match_entry : Match x.entryEnv entryS x.m0 :=
  match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨F_add32.symm, by
    show reg x.m0 .rdi = x.env + BitVec.ofInt 64 0
    rw [h.pre.1]; exact (BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial

end CCtx.Ok

omit [Host] in
/-- The pushed registers stay where the frame's bytes from `8` do. -/
theorem pushed_of {d d' : DataMem} (hp : x.Pushed d)
    (he : ∀ i, 8 ≤ i → i < 32 → d'.get? (x.F + BitVec.ofNat 64 i) = d.get? (x.F + BitVec.ofNat 64 i)) :
    x.Pushed d' := by
  have w : ∀ o, 8 ≤ o → o + 8 ≤ 32 → ∀ v, KeccakF.WordAt d (x.F + BitVec.ofNat 64 o) v →
      KeccakF.WordAt d' (x.F + BitVec.ofNat 64 o) v := fun o h1 h2 v hv ↦
    ProverX64V3Clmul.Runtime.BytesAt.of_same hv fun i hi ↦ by
      simp only [List.length_map, List.length_range] at hi
      rw [Sym.addr_add, he _ (by omega) (by omega)]
  exact ⟨w 8 (by decide) (by decide) _ hp.1, w 16 (by decide) (by decide) _ hp.2.1,
    w 24 (by decide) (by decide) _ hp.2.2⟩

/-- **The exit**: the pops and the closure's return. -/
theorem exit_step (h : x.Ok) (hp : Placed code k) {mf : DataMem} (hpush : x.Pushed mf)
    (hret : ∀ j < 8, mf.get? (rspOf x.m0 + BitVec.ofNat 64 j) = x.m0.dmem.get? (rspOf x.m0 + BitVec.ofNat 64 j))
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 64)) (he : Exit (x.loopCtx mf) st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      (st'.pc = retOf x.m0 ∧ rspOf st'.data = rspOf x.m0 + 8#64 ∧ Final x st'.data)) st := by
  have hl := h.loop mf
  have hFn := hl.frNw
  have hrsp := h.rsp_lt; have hS := h.S_le; have hFt := h.F_toNat; have hss := h.ss
  obtain ⟨⟨G, σ, acc⟩, ersp, hsv, hfr, hkeep, hwr, hdf⟩ := he
  have hfr : ∀ i, 8 ≤ i → i < 40 → st.data.dmem.get? (x.F + BitVec.ofNat 64 i) = mf.get? (x.F + BitVec.ofNat 64 i) :=
    hfr
  have hwf : ((x.loopCtx mf).retEnv st.data).WF :=
    Env.wf_of ⟨⟨fun i hi ↦ acc.kept _ (hl.frSafe i hi).not_rtMem (hl.frSafe i hi).2.2.1, by unfold NoWrap; exact hFn⟩, trivial⟩
      (List.pairwise_singleton _ _)
  have hm : Match ((x.loopCtx mf).retEnv st.data) site.retS st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨by
      show rspOf st.data = x.F + BitVec.ofInt 64 8
      exact ersp, trivial⟩ trivial trivial trivial
  have hpush' : x.Pushed st.data.dmem := pushed_of hpush fun i h1 h2 ↦ hfr i h1 (by omega)
  have hload : ∀ o v, KeccakF.WordAt st.data.dmem (x.F + BitVec.ofNat 64 o) v →
      ((x.loopCtx mf).retEnv st.data).load 0 o 8 = v := fun o v hv ↦ KeccakF.load_of_wordAt hv
  obtain ⟨hrbx, hr14, hr15, hrsp4, hrbp, hr12, hr13, hmem⟩ := exit_ok
  refine walk_then hp wExit hwf.toWFRo ⟨trivial, trivial⟩ hpc hm
    ⟨fun st4 ⟨hm4, _, hpc4⟩ ↦ .done _ (.inr ?_), trivial⟩
  have hd4 : st4.data.dmem = st.data.dmem := hm4.dmem_eq hwf hmem
  refine ⟨?_, ?_, ⟨⟨G, σ, by rw [hd4]; exact acc⟩, ⟨fun r hr ↦ ?_, by rw [hd4]; exact acc.kept⟩,
    hm4.df.trans hdf, fun p hp' ↦ by rw [hd4]; exact hkeep p hp'⟩⟩
  · rw [hpc4]
    show Int64.ofBitVec (((x.loopCtx mf).retEnv st.data).load 0 32 8) = _
    refine ret_load (by
      rw [show ((x.loopCtx mf).retEnv st.data).base 0 = x.F from rfl, ← CCtx.Ok.F_add32]; rfl)
      (fun j hj ↦ ?_) fun j hj ↦ ?_
    · have hti : rspOf x.m0 + BitVec.ofNat 64 j = x.F + BitVec.ofNat 64 (32 + j) := by
        apply BitVec.eq_of_toNat_eq
        rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
        omega
      show st.data.dmem.get? _ = _
      rw [hti, hfr (32 + j) (by omega) (by omega), ← hti]
      exact hret j hj
    · have : scratchRet x.m0 x.S (rspOf x.m0 + BitVec.ofNat 64 j) := by
        rw [h.scratchRet_iff, toNat_add_ofNat _ _ (by omega)]; omega
      exact (h.stack_safe this).2.2.1
  · show st4.data.regs.get64 .rsp = _
    rw [hm4.regs _ _ hrsp4]
    show x.F + BitVec.ofInt 64 40 = _
    rw [← CCtx.Ok.F_add32, BitVec.add_assoc]; rfl
  · cases r <;> simp only [calleeSaved, Bool.false_eq_true] at hr
    · rw [hm4.regs _ _ hrbx]; exact hload 8 _ hpush'.1
    · rw [hm4.regs _ _ hrbp]; exact hsv .rbp (by simp)
    · rw [hm4.regs _ _ hr12]; exact hsv .r12 (by simp)
    · rw [hm4.regs _ _ hr13]; exact hsv .r13 (by simp)
    · rw [hm4.regs _ _ hr14]; exact hload 16 _ hpush'.2.1
    · rw [hm4.regs _ _ hr15]; exact hload 24 _ hpush'.2.2

/-- **The entry**: the pushes, then the claim's tasks, then the exit. -/
theorem entry_step (h : x.Ok) (hp : Placed code k) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      (st'.pc = retOf x.m0 ∧ rspOf st'.data = rspOf x.m0 + 8#64 ∧ Final x st'.data)) ⟨x.m0, Host.addrOf (k + 0)⟩ := by
  have hwf := h.entryEnv_wf
  have hm := h.match_entry
  obtain ⟨hrbx, hr14, hr15, hrsp, hrbp, hr12, hr13, hmem⟩ := entry_ok
  have hs : (reg x.m0 .rsi).toNat = x.c.start := h.pre.2.1
  have he : (reg x.m0 .rdx).toNat = x.c.stop := h.pre.2.2.1
  have hlt := h.claim.1
  refine walk_then hp wEntry hwf ⟨trivial, trivial, trivial⟩ rfl hm
    ⟨fun st1 ⟨_, hc1, _⟩ ↦ ?_, fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  · -- No task: none, the claim is not empty.
    exfalso
    have := hc1.1
    change (!CmpOp.apply .ult .W64 (reg x.m0 .rsi) (reg x.m0 .rdx)) = true at this
    simp only [CmpOp.apply, low_W64, BitVec.ult, hs, he, Bool.not_eq_true', decide_eq_false_iff_not] at this
    exact this hlt
  · -- The first task's head.
    have hl := h.loop st1.data.dmem
    have hFt := h.F_toNat; have := h.S_le; have := h.ss; have := h.rsp_lt
    have hsame : SameOutside x.m0.dmem st1.data.dmem (scratch x.m0 x.S) := fun p hp' ↦
      hm1.get?_mem0_ro hwf fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ hp' (by
        rw [hmem] at hw
        have hw0 : w.r = 0 ∧ 8 ≤ w.off ∧ w.off + w.n ≤ 32 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | rfl <;> decide
        rw [hw0.1] at hb
        change [(x.F, 40), (x.env, 8)][0]? = some (b, sz) at hb
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        change x.F.toNat + w.off ≤ p.toNat at h1
        change p.toNat < x.F.toNat + w.off + w.n at h2
        rw [h.scratch_iff]
        omega)
    have hk1 : Kept x.m0.dmem st1.data.dmem := hm1.kept_ro hwf
    obtain ⟨acc, -⟩ := acc_stack (Stk := scratch x.m0 x.S) (T := x.T) (lines := x.lines) (J := x.J)
      (acc_start h.seq.refl h.rtAt hl.heapLive fun i hi hpos ↦ (hl.tls i hi).2.1 hpos) h.heapReads hl.stkSafe hl.stkGot hsame hk1
    have hE : (x.loopCtx st1.data.dmem).E x.c.start = x.m0.dmem := by simp [Ctx.E, CCtx.loopCtx]
    have hreg : ∀ r, wEntry.S1.reg r = some (.reg r) → reg st1.data r = reg x.m0 r := fun r hr ↦ hm1.regs _ _ hr
    have hw : ∀ o (r : Reg64), o + 8 ≤ 40 → firstOverlap 0 o 8 wEntry.S1.mem = some ⟨0, o, 8, .reg r⟩ →
        KeccakF.WordAt st1.data.dmem (x.F + BitVec.ofNat 64 o) (reg x.m0 r) := fun o r ho hf ↦
      KeccakF.wordAt_write hm1 (r := 0) (b := x.F) (sz := 40) rfl ho hf
    have hpush : x.Pushed st1.data.dmem := ⟨hw 8 .rbx (by decide) (by rw [hmem]; rfl),
      hw 16 .r14 (by decide) (by rw [hmem]; rfl), hw 24 .r15 (by decide) (by rw [hmem]; rfl)⟩
    have hret : ∀ j < 8, st1.data.dmem.get? (rspOf x.m0 + BitVec.ofNat 64 j) =
        x.m0.dmem.get? (rspOf x.m0 + BitVec.ofNat 64 j) := fun j hj ↦ hsame _ fun hsc ↦ by
      rw [h.scratch_iff, toNat_add_ofNat _ _ (by omega)] at hsc
      omega
    have hd : Head (x.loopCtx st1.data.dmem) (fun p ↦ False ∨ scratch x.m0 x.S p) x.σ0 x.c.start
        st1.data := by
      refine ⟨Nat.le_refl _, hlt, ?_, ?_, ?_, (hm1.regs _ _ hrsp).trans rfl, fun r hr ↦ ?_, fun _ _ _ ↦ rfl,
        fun p hp' ↦ hsame p (hl.keep_not_stk hp'), fun p hp' ↦ hsame p fun hs' ↦ hp' (.inl hs'),
        by rw [hE]; exact acc, hm1.df.trans h.df⟩
      · refine (hm1.regs _ _ hr14).trans ?_; show reg x.m0 .rsi = _; rw [← hs, ofNat_toNat']
      · refine (hm1.regs _ _ hrbx).trans ?_; show reg x.m0 .rdx = BitVec.ofNat 64 x.c.stop; rw [← he, ofNat_toNat']
      · refine (hm1.regs _ _ hr15).trans ?_
        show x.entryEnv.load 1 0 8 = x.e
        rw [load_usize (by rw [add_ofNat_zero]; exact h.inv.1.1), ofNat_toNat']
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact hreg _ hrbp
        · exact hreg _ hr12
        · exact hreg _ hr13
    refine (loop hl hoCode hp _ x.c.start _ _ st1 (Nat.le_refl _) hd hpc1 hl.readyE_start).bind
      fun st2 h2 ↦ ?_
    rcases h2 with hs2 | ⟨hpc2, hx⟩
    · exact .done _ (.inl hs2)
    · exact exit_step h hp hpush hret hpc2 hx

/-- **The closure's return**: the trampoline's postcondition. -/
theorem post_of_final (h : x.Ok) {m' : MachineData} (hf : Final x m') :
    ∃ σ' lines', ClaimPost x.S (loopEff x.body) x.j.Same x.σ0 σ' x.T x.lines lines' x.c x.m0 m' ∧
      RtStep x.rt x.T x.tbs x.off x.σ0 x.lines σ' lines' x.m0 m' ∧
      JobHeap σ' x.T x.tbs x.off lines' x.H m'.dmem ∧ HeapOld x.H x.σ0 x.T x.lines lines' x.m0 m' ∧
      LiveInHeap x.T x.H x.σ0 x.lines σ' lines' x.m0 m' := by
  obtain ⟨⟨G, σ', acc⟩, hsaved, hdf, hkeep⟩ := hf
  obtain ⟨hrel, hst, hheap, hold, hnl, hmono⟩ := (h.loop x.m0.dmem).exit_post (mm := m') acc hkeep
  exact ⟨σ', x.lines, ⟨hrel, hsaved, hdf, acc.hole⟩, hst, hheap, fun b hb ↦ (hold b hb).imp_right .inl, hnl,
    hmono⟩

end

/-- The trampoline `handOverVtableLabel`'s vtable holds: the closure. -/
theorem vtEntry_eq [Kraken.Labels] : vtEntry handOverVtableLabel = Kraken.label!
    "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB4_19for_each_chunks_mutNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field6gf2_643F64Kj1_NCINvB4_10chunks_mutB13_NCNvMs_NtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt6encodeNtNtB2C_8twiddles14AdditiveNttF649hand_over0E0E0E0B2E_" := by
  unfold vtEntry
  congr 1

variable [Host] {k : Nat}

/-- **`hand_over`'s task closure meets its contract.** -/
theorem handOver_spec (hp : Placed code k) {rt : Runtime} {S Ss : Nat} {cell : BitVec 64}
    {tbs : Nat → BitVec 64} {off : Nat} :
    HandOverSpec rt S Ss cell tbs off := by
  intro T numNtts firstRow held lr env e clp hs view w pf pl s j J H _ hlr hdh hdf hfh hss hnw hrsJ hsink hsteps
    hcomp hA hHR _ _ c hc σ lines m hpre
  let x : CCtx := { toHoArgs := ⟨rt, Ss, T, tbs, off, numNtts, firstRow, held, lr, env, e, clp, hs, view, w, pf,
    pl, s, j, J, H⟩, S := S, cell := cell, c := c, σ0 := σ, lines := lines, m0 := m }
  have hrsJ' : ∀ p, InRegions x.rs p → ¬ J p := hrsJ
  have hseq : SinkSeq j J H (InRange w (8 * (held * numNtts))) :=
    SinkSeq.of_composes hcomp hHR (fun p hp ↦ hrsJ' p ⟨winRegion x.w x.numNtts x.held, by simp [HoArgs.rs], hp⟩)
      fun p hp ha ↦ hA p ha hp
  have h : CCtx.Ok x := CCtx.Ok.mk hlr hdh hdf hfh hss hnw hrsJ (sinkSpecR_of_sinkSpec hsink) hsteps hseq hHR hc
    hpre.1.1 hpre.1.2.1 hpre.1.2.2.1 hpre.1.2.2.2.1 hpre.1.2.2.2.2 hpre.2
  show Eventually (step1 Host.exe) _ { data := m, pc := vtEntry handOverVtableLabel }
  rw [vtEntry_eq, hp.label code_0]
  refine (entry_step h hp).mono fun _ h' ↦ ?_
  rcases h' with hs | ⟨hpc, hrsp, hf⟩
  · exact .inr hs
  · obtain ⟨σ', lines', h1, h2, h3, h4, -⟩ := post_of_final h hf
    exact .inl ⟨hpc, hrsp, σ', lines', h1, h2, h3, h4⟩

end

#guard_axioms handOver_spec

end ProverX64V3Clmul.Ntt.HandOver
