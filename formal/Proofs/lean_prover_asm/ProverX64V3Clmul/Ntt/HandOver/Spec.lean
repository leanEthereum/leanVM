module

public import ProverX64V3Clmul.Ntt.HandOver.Loop
public import NativeRustcX64.KeccakF.Inv
public import ProverAsm.Heavy

/-!
# `hand_over`'s task closure on x86-64

**`handOver_spec`**: the closure (`TwiddlesAdditiveNttF64Closure0.code`, `handOverVtableLabel`'s
trampoline), placed anywhere in the program, meets its contract (`HandOverSpec`), the sink's contract
read as `SinkSpecR` (`sinkSpecR_of_sinkSpec`). From
the entry: the pushes (`wEntry`, `entry_step`) to the head of the claim's first task, the task loop
(`loop`), and from the closure's return (`Final`) the trampoline's postcondition (`post_of_final`):
memory the sink's calls' effects up to `Same` but for the claim's frame (`ClaimPost`), the runtime's
step (`RtStep`, the workers' scratches kept) and the job's heap in place (`JobHeap`).
-/

namespace ProverX64V3Clmul.Ntt.HandOver

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs LeanVM.Parameters
open ProverX64V3Clmul.Ntt.TwiddlesAdditiveNttF64Closure0

public section

section
variable [Host] {x : Ctx} {k : Nat}

/-- **The entry**: the pushes, then the claim's tasks. -/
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
    have hF := h.F_nw; have hFt := h.F_toNat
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
        have := h.S_le; have := h.ss; have := h.rsp_lt
        change x.F.toNat + w.off ≤ p.toNat at h1
        change p.toNat < x.F.toNat + w.off + w.n at h2
        rw [h.scratch_iff]
        omega)
    have hk1 : Kept x.m0.dmem st1.data.dmem := hm1.kept_ro hwf
    have hss : ∀ p, scratch x.m0 x.S p → Safe x.σ0 x.m0 x.J x.H p := fun p hp' ↦ h.stack_safe (h.scratch_ret hp')
    have hsg : ∀ p, scratch x.m0 x.S p → GotApart p 1 := fun p hp' ↦ h.stack_got (h.scratch_ret hp')
    obtain ⟨acc, -⟩ := acc_stack (acc_start (S := x.S) (T := x.T) (lines := x.lines) (J := x.J) h.seq.refl h.rtAt
      fun b hb ↦ (h.heap.1 b hb).1) h.heapReads hss hsg hsame hk1
    have hE : x.E x.c.start = x.m0.dmem := by simp [Ctx.E]
    have hreg : ∀ r, wEntry.S1.reg r = some (.reg r) → reg st1.data r = reg x.m0 r := fun r hr ↦ hm1.regs _ _ hr
    have hw : ∀ o (r : Reg64), o + 8 ≤ 40 → firstOverlap 0 o 8 wEntry.S1.mem = some ⟨0, o, 8, .reg r⟩ →
        KeccakF.WordAt st1.data.dmem (x.F + BitVec.ofNat 64 o) (reg x.m0 r) := fun o r ho hf ↦
      KeccakF.wordAt_write hm1 (r := 0) (b := x.F) (sz := 40) rfl ho hf
    refine loop h hp _ x.c.start _ _ st1 (Nat.le_refl _) ⟨Nat.le_refl _, hlt, ?_, ?_, ?_, ?_, fun r hr ↦ ?_,
      ⟨hw 8 .rbx (by decide) (by rw [hmem]; rfl), hw 16 .r14 (by decide) (by rw [hmem]; rfl),
        hw 24 .r15 (by decide) (by rw [hmem]; rfl)⟩,
      fun p hp' ↦ hsame p (h.keep_not_scratch hp'), by rw [hE]; exact acc, hm1.df.trans h.df⟩ hpc1 h.readyE_start
    · refine (hm1.regs _ _ hr14).trans ?_; show reg x.m0 .rsi = _; rw [← hs, ofNat_toNat']
    · refine (hm1.regs _ _ hrbx).trans ?_; show reg x.m0 .rdx = _; rw [← he, ofNat_toNat']
    · refine (hm1.regs _ _ hr15).trans ?_
      show x.entryEnv.load 1 0 8 = x.e
      rw [load_usize (by rw [add_ofNat_zero]; exact h.inv.1.1), ofNat_toNat']
    · exact (hm1.regs _ _ hrsp).trans rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact hreg _ hrbp
      · exact hreg _ hr12
      · exact hreg _ hr13

/-- A byte of a live block holds no byte of the runtime's GOT slots. -/
theorem gotApart_live {rt : Runtime} {σ : RtState} {d : DataMem} (hrt : RtAt rt σ d) {b : BitVec 64 × Nat}
    (hb : b ∈ σ.live) {p : BitVec 64} (hp : InRange b.1 b.2 p) : GotApart p 1 :=
  ProverX64V3Clmul.Runtime.GotApart.mono (hrt.2.2.2.1 b hb) fun q hq ↦ by rw [inRange_one.mp hq]; exact hp

/-- **The closure's return**: the trampoline's postcondition. -/
theorem post_of_final (h : x.Ok) {m' : MachineData} (hf : Final x m') :
    ∃ σ' lines', ClaimPost x.S (loopEff x.body) x.j.Same x.σ0 σ' x.T x.lines lines' x.c x.m0 m' ∧
      RtStep x.rt x.T x.tbs x.off x.σ0 x.lines σ' lines' x.m0 m' ∧
      JobHeap σ' x.T x.tbs x.off lines' x.H m'.dmem := by
  obtain ⟨⟨G, σ', acc⟩, hsaved, hdf, hkeep⟩ := hf
  obtain ⟨d, hd, ho⟩ := acc.rel
  have hk : Kept x.m0.dmem m'.dmem := acc.kept
  have hso : SameOutside x.m0.dmem m'.dmem (fun p ↦ ¬ x.Keep p) := fun p hp' ↦ hkeep p (not_not.mp hp')
  refine ⟨σ', x.lines, ⟨⟨d, hd, fun p hp' ↦ ho p fun hg ↦ hp' (acc.sub p hg)⟩, hsaved, hdf, acc.hole⟩,
    ⟨acc.rtAt, fun i hi ↦ ⟨?_, fun hpos ↦ acc.keeps _ ((h.tls i hi).2.1 hpos), (h.tls i hi).2.2.1,
      fun p hp' ↦ ⟨acc.safe_not_own (h.cell_safe hi hp'), ((h.tls i hi).2.2.2 p hp').2⟩⟩,
      fun i hi _ hp' ↦ .inr (.inr ⟨i, hi, hp'⟩), fun b hb _ ↦ acc.keeps b hb,
      fun p hp' ↦ (acc.own p hp').imp_right .inl,
      fun b hb hn p hin ↦ (acc.newMem b hb hn p hin).imp_right .inl⟩,
    fun b hb ↦ ⟨acc.heapLive b hb, fun p hin ↦ ⟨(live_not_rtMem acc.rtAt (acc.heapLive b hb) hin).1,
      gotApart_live acc.rtAt (acc.heapLive b hb) hin, fun i hi hsc ↦ ?_⟩⟩⟩
  · exact ScratchAt.of_sameOutside (h.tls i hi).1 hk hso fun j hj _ hn ↦
      hn (.inr (.inl ⟨i, hi, inRange_add' hj⟩))
  · rcases acc.heapOld b hb with hbm | hbs
    · exact ((h.heap.1 b hbm).2 p hin).2.2 i hi hsc
    · have hnot : x.σ0.own p ∨ (x.m0.dmem.get? p).isNone := acc.newMem b (acc.heapLive b hb) hbs p hin
      rcases hsc with hc | hl
      · have hown := ((h.tls i hi).2.2.2 p hc).1
        obtain ⟨e, hj⟩ := inRange_base hc
        have hmap : (x.m0.dmem.get? p).isSome := by
          rw [← e]; exact (h.tls i hi).1.2.2.2.2.2.2.2.2.1 _ hj
        rcases hnot with h1 | h1
        · exact hown h1
        · exact some_none hmap h1
      · have hpos : 0 < (x.lines i).2 := by
          rcases Nat.eq_zero_or_pos (x.lines i).2 with h0 | h0
          · exfalso; unfold InRange lineBlock at hl; simp [h0] at hl
          · exact h0
        have hlive := (h.tls i hi).2.1 hpos
        obtain ⟨hno, hmap⟩ := live_not_rtMem h.rtAt hlive hl
        rcases hnot with h1 | h1
        · exact hno h1
        · exact some_none hmap h1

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
    hcomp hA hHR _ c hc σ lines m hpre
  let x : Ctx := ⟨rt, S, Ss, T, tbs, off, cell, numNtts, firstRow, held, lr, env, e, clp, hs, view, w, pf, pl, s, j,
    J, H, c, σ, lines, m⟩
  have hrsJ' : ∀ p, InRegions x.rs p → ¬ J p := hrsJ
  have hseq : SinkSeq j J H (InRange w (8 * (held * numNtts))) :=
    SinkSeq.of_composes hcomp hHR (fun p hp ↦ hrsJ' p ⟨winRegion x.w x.numNtts x.held, by simp [Ctx.rs], hp⟩)
      fun p hp ha ↦ hA p ha hp
  have h : Ctx.Ok x := Ctx.Ok.mk hlr hdh hdf hfh hss hnw hrsJ (sinkSpecR_of_sinkSpec hsink) hsteps hseq hHR hc
    hpre.1.1 hpre.1.2.1 hpre.1.2.2.1 hpre.1.2.2.2.1 hpre.1.2.2.2.2 hpre.2
  show Eventually (step1 Host.exe) _ { data := m, pc := vtEntry handOverVtableLabel }
  rw [vtEntry_eq, hp.label code_0]
  refine (entry_step h hp).mono fun _ h' ↦ ?_
  rcases h' with hs | ⟨hpc, hrsp, hf⟩
  · exact .inr hs
  · exact .inl ⟨hpc, hrsp, post_of_final h hf⟩

end

#guard_axioms handOver_spec

end ProverX64V3Clmul.Ntt.HandOver
