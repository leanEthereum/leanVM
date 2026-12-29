module

public import ProverX64V3Clmul.Pool.FinishCall.CntPre
public import ProverX64V3Clmul.Pool.FinishCounts.Local

/-!
# The count pass of `finish` in the pinned `segments::run` (x86-64)

`FinG.count_pass`: from `L608` (directive `3847`), the pinned code reaches a stop entry, or `L731` (`4567`) with `CntOut`: the state after the count
pass that `append_call_of_passes` takes. The code clears `IN_TASK`, allocates the buffer of the count arrays' addresses and fills it, writes the
environment and sets `IN_TASK`; then, by one of two paths:
- `4097` pcs and two threads or more: the pool's dispatch (`pool_pass`, under `ClaimDrains`), the claims by the trampoline's confined walk
  (`counts_dispatch`);
- else the scan in place (`Cnt.cnt_inline`).

Both paths start from a second context, `F.move` at the memory where the tasks start (`Mid`): the allocation is the runtime's step between the two
dispatches of `finish`, so the pool's facts are carried over it from its post, not assumed again.
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Execute.SegmentsRun (code)
open ProverX64V3Clmul.Trace.Append (not_own_of_live)

public section

/-! ## The counts -/

namespace Cnt

/-- Pc `j`'s serial counts depend only on its words. -/
theorem slotNew_congr {tot : BitVec 64} {seg : Nat → BitVec 64} {K j : Nat} {d d' : DataMem}
    (h : ∀ q < K + 1, ∀ i < 4, d'.get? (countAddr tot seg j q + BitVec.ofNat 64 i) =
      d.get? (countAddr tot seg j q + BitVec.ofNat 64 i)) :
    slotNew tot seg K j d' = slotNew tot seg K j d := by
  have hw : ∀ q < K + 1, wordOf d' (countAddr tot seg j q) 4 = wordOf d (countAddr tot seg j q) 4 :=
    fun q hq ↦ wordOf_congr fun i hi ↦ h q hq i hi
  have hl : (List.range K).map (fun k ↦ wordOf d' (countAddr tot seg j (k + 1)) 4) =
      (List.range K).map (fun k ↦ wordOf d (countAddr tot seg j (k + 1)) 4) :=
    List.map_congr_left fun k hk ↦ hw (k + 1) (by simp only [List.mem_range] at hk; omega)
  simp only [slotNew, countSlotVals, hw 0 (by omega), hl]

/-- **A count after the pass**, from `CountsBytes`: word `q` of pc `j` its serial value modulo
`2^32`, where its bytes are outside `G`. -/
theorem CountsBytes.word {tot : BitVec 64} {seg : Nat → BitVec 64} {K P : Nat}
    {G : BitVec 64 → Prop} {d d' : DataMem} (h : CountsBytes tot seg K P G d d') {j q : Nat}
    (hj : j < P) (hq : q < K + 1) (hf : ∀ i < 4, ¬ G (countAddr tot seg j q + BitVec.ofNat 64 i)) :
    WordAt d' (countAddr tot seg j q) 4 ((slotNew tot seg K j d).getD q 0 % 2 ^ 32) := by
  refine wordAt_of_digits (Nat.mod_lt _ (by decide)) fun i hi ↦ ?_
  have hk : (countAddr tot seg j q + BitVec.ofNat 64 i - countAddr tot seg j q).toNat = i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega
  rw [(h _ (hf i hi)).1 j hj q hq (by simp only [InRange]; rw [hk]; exact hi), hk,
    u32Byte_mod _ _ hi]

theorem kept_tasks {f : Nat → DataMem → DataMem} (hf : ∀ t d, Kept d (f t d)) :
    ∀ (l : List Nat) (d : DataMem), Kept d (l.foldl (fun d t ↦ f t d) d)
  | [], _ => fun _ h ↦ h
  | t :: l, d => fun p hp ↦ by
    rw [List.foldl_cons]
    exact kept_tasks hf l _ p (hf t d p hp)

/-- Byte `i` of pc `j`'s word `q` is pc `j`'s. -/
theorem slotReg_of {tot : BitVec 64} {seg : Nat → BitVec 64} {K j q i : Nat} (hq : q < K + 1)
    (hi : i < 4) : slotReg tot seg K j (countAddr tot seg j q + BitVec.ofNat 64 i) :=
  ⟨q, Nat.zero_le _, by omega, hq,
    show InRange (countAddr tot seg j q) 4 _ from inRange_add (by decide) hi⟩

/-- The tasks unmap no byte. -/
theorem kept_countsRun {R tot b : BitVec 64} {seg : Nat → BitVec 64} {L P : Nat} {cell : BitVec 64} (hc : CountsApart tot seg L P cell) (d : DataMem) :
    Kept d (tasksRun (countsTask tot seg L P) ((P + 4096 - 1) / 4096) d) :=
  kept_tasks (fun t d ↦ FinishCounts.kept_countsTask (C := cntLayout R tot b seg L P) hc t d) _ _

/-- The count pass writes only its counts. -/
theorem countsRun_off {tot : BitVec 64} {seg : Nat → BitVec 64} {L P : Nat} {cell : BitVec 64} (hc : CountsApart tot seg L P cell) (d : DataMem)
    {q : BitVec 64} (hq : ¬ ∃ j < P, slotReg tot seg L j q) :
    (tasksRun (countsTask tot seg L P) ((P + 4096 - 1) / 4096) d).get? q = d.get? q :=
  (countsBytes_of_tasksRun hc (G := fun _ ↦ False) (fun _ _ ↦ rfl) q (fun h ↦ h)).2 fun j hj hs ↦ hq ⟨j, hj, hs⟩

end Cnt

end

namespace FinG

@[expose] public section

variable [Kraken.Labels] (F : FinG)

/-- **The state where the count pass's tasks start**: the runtime at `σa` after the allocation, the buffer `b`, the memory `da` with the environment
written. A byte that was data memory where the pass started, not the runtime's, off the stack and `IN_TASK`, is as there; the buffer's bytes were the
runtime's or unmapped. -/
structure Mid (rt : Runtime) (σa : RtState) (b : BitVec 64) (da : DataMem) : Prop where
  reach : RtReach F.T F.p F.wp F.σ F.lines F.d σa F.lines da
  rt : RtAt rt σa da
  tls : TlsScratch σa F.T F.tbs F.off F.lines da
  same : ∀ q, (F.d.get? q).isSome → ¬ F.σ.own q → ¬ stk F.R F.S q → ¬ InRange F.it 1 q → da.get? q = F.d.get? q
  notBuf : ∀ q, (F.d.get? q).isSome → ¬ F.σ.own q → ¬ InRange b (8 * F.L) q
  buf : F.L ≠ 0 → (b, 8 * F.L) ∈ σa.live ∧ ∀ q, InRange b (8 * F.L) q → RtMem F.σ F.T F.lines F.d q
  frame : FWords F.R F.d da
  wIt : WordAt da (F.R + BitVec.ofNat 64 64) 8 F.it.toNat
  cap : WordAt da (F.R + BitVec.ofNat 64 528) 8 F.L
  bufW : WordAt da (F.R + BitVec.ofNat 64 536) 8 b.toNat

/-- The count pass's layout, over the buffer `b`. -/
abbrev cntL (b : BitVec 64) : CountsLayout := Cnt.cntLayout F.R F.tot b F.seg F.L F.P

/-- The count pass's job. -/
abbrev cntJob (b : BitVec 64) : PassJob where
  vt := Cnt.cntVt
  entry := finishCountsTrampoline
  n := (F.P + 4096 - 1) / 4096
  ed := 704
  J := (F.cntL b).J
  Rd := (F.cntL b).Reads
  Wr := F.CntW
  W := countsW F.tot F.seg F.L F.P

/-- The counts made serial, in order. -/
abbrev cntRun (d : DataMem) : DataMem := tasksRun (countsTask F.tot F.seg F.L F.P) ((F.P + 4096 - 1) / 4096) d

end

/-! ## The dispatch's start -/

public section

variable [Host] {k : Nat} {F : FinG} {rt : Runtime} {rs : BitVec 64}

/-- **From the allocation's post to where the tasks start.** -/
theorem CntIn.mid (hc : F.CntIn rs) (h : F.PassCtx rt) {st0 st : MachineState}
    {m : MachineData} (hH : Cnt.CHead k rt F.Sa F.R F.it F.base F.L F.σ F.d st0 st)
    (hO : Cnt.ChainOut F.R F.it (reg st.data .rax) F.tot F.seg F.L F.P st.data.dmem m) :
    ∃ σa, F.Mid rt σa (reg st.data .rax) m.dmem := by
  have hF := h.stack.frame
  have hhi := hF.hi
  have hsa := hc.sa
  have hS := hc.site h
  have hsame : ∀ q, (F.d.get? q).isSome → ¬ F.σ.own q → ¬ stk F.R F.S q → ¬ InRange F.it 1 q → m.dmem.get? q = F.d.get? q :=
    fun q h1 h2 h3 h4 ↦ Cnt.chain_keep hF hsa hH hO h1 h2 h3 h4
  have hnb := hH.notBuf
  have hkept : KeptOff (F.σ.own ·) F.d m.dmem := fun q hn hq ↦ hO.kept q (hH.kept q hn hq)
  have hfrm : FWords F.R F.d m.dmem := fun o ho ↦ by
    have hc' : ((o < 80 ∨ (88 ≤ o ∧ o < 448) ∨ 1048 ≤ o) ∨ (712 ≤ o ∧ o < 800) ∨ (816 ≤ o ∧ o < 1024) ∨
        (656 ≤ o ∧ o < 664)) ∧ o < 2448 := by omega
    obtain ⟨e, hst⟩ := h.frame_byte hc'.2
    have hit : ¬ InRange F.it 1 (F.R + BitVec.ofNat 64 o) := fun hin ↦ h.itStk (BarFix.one hin ▸ hst)
    refine Eq.trans ?_ (hH.same _ (h.stk_off hst).1 (h.stk_off hst).2.1 hit (fun hw ↦ ?_) fun hw ↦ ?_).2
    · rcases hc'.1 with hc' | hc'
      · refine hO.same _ fun hq ↦ hq.elim (fun hq ↦ ?_) hit
        rcases hq with hq | hq
        · have := hF.win_ge (lo := 80) (n := 8) (by decide) (by decide) hq
          omega
        · have := hF.win_ge (lo := 448) (n := 600) (by decide) (by decide) hq
          omega
      · refine hO.rm _ ?_
        refine hc'.imp (fun hc' ↦ ?_) (Or.imp (fun hc' ↦ ?_) fun hc' ↦ ?_)
        · show InRange (F.R + BitVec.ofNat 64 712) 88 _
          rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hF.off_toNat (by decide)]; omega), e, hF.off_toNat (by decide)]
          omega
        · show InRange (F.R + BitVec.ofNat 64 816) 208 _
          rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hF.off_toNat (by decide)]; omega), e, hF.off_toNat (by decide)]
          omega
        · show InRange (F.R + BitVec.ofNat 64 656) 8 _
          rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hF.off_toNat (by decide)]; omega), e, hF.off_toNat (by decide)]
          omega
    · have := Cnt.wakeSt_lt hF hsa hw
      omega
    · have := hF.win_ge (lo := 312) (n := 8) (by decide) (by decide) hw
      omega
  have hwIt : WordAt m.dmem (F.R + BitVec.ofNat 64 64) 8 F.it.toNat := Cnt.chain_frame hS hH hO (o := 64) (.inl (by decide)) (by decide) hc.wIt
  obtain ⟨-, -, -, -, -, σa, d1, ha, -, hcs, hck⟩ := hH
  -- What the runtime has after the allocation, it had before, or nobody had.
  have hun : ∀ {q}, (F.d.get? q).isSome → ¬ F.σ.own q → ¬ σa.own q := fun hm ho ho' ↦ (ha.own _ ho').elim ho fun hn ↦ by
    rw [Option.isNone_iff_eq_none.mp hn] at hm
    exact absurd hm (by simp)
  have hstko : ∀ {q}, stk F.R F.S q → ¬ σa.own q := fun hq ↦ hun (h.stk_off hq).1 (h.stk_off hq).2.1
  have hito : ∀ {q}, InRange F.it 1 q → ¬ σa.own q := fun hq ↦ BarFix.one hq ▸ hun h.itM h.itOff.1
  have hbo : ∀ q, InRange (reg st.data .rax) (8 * F.L) q → (reg st.data .rax, 8 * F.L) ∈ σa.live ∧
      (F.σ.own q ∨ (F.d.get? q).isNone) := fun q hq ↦ by
    rcases ha.blk with hL | ⟨hl, -, hbb⟩
    · unfold InRange at hq
      omega
    · have := (hbb _ hq).1
      rw [addr_of_sub'] at this
      exact ⟨hl, this⟩
  have hrt1 : RtAt rt σa st.data.dmem := RtAt.of_same ha.rt hck hcs (fun q hq ↦ not_own_of_live ha.rt.2.1 (hbo q hq).1 hq)
    fun l hl i hi hq ↦ ha.rt.2.2.2.1 _ (hbo _ hq).1 l hl i hi hq
  have hrt2 : RtAt rt σa m.dmem := by
    refine RtAt.of_same hrt1 hO.kept hO.same (fun q hq ↦ hq.elim (fun hq ↦ hstko (Cnt.chainW_stk hF hq)) hito) fun l hl i hi hq ↦ ?_
    rcases hq with hq | hq
    · exact (h.stk_off (Cnt.chainW_stk hF hq)).2.2.1 l hl i hi (BarFix.self _)
    · exact h.itOff.2.1 l hl i hi (BarFix.one hq ▸ BarFix.self _)
  have hnew : ∀ x ∈ σa.live, x ∉ F.σ.live → ∀ q, InRange x.1 x.2 q → F.σ.own q ∨ (F.d.get? q).isNone := fun x hx hn q hq ↦ by
    rcases ha.liveNew x hx with hx | rfl
    · exact absurd hx hn
    · exact (hbo q hq).2
  have htls : TlsScratch σa F.T F.tbs F.off F.lines m.dmem := fun i hi ↦ by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h.tls i hi
    have hcm : ∀ {q}, InRange (scratchCell (F.tbs i) F.off) scratchCellBytes q → (F.d.get? q).isSome := fun hq ↦ BarFix.mapped h1.2.2.2.2.2.2.2.2.1 hq
    refine ⟨scratchAt_keep h1 (fun q hq ↦ hsame q (hcm hq) (h4 q hq).1 (fun hs ↦ (h.stk_off hs).2.2.2 i hi (.inl hq))
        fun hq' ↦ h.itOff.2.2 i hi (.inl (BarFix.one hq' ▸ hq))) (fun q hq ↦ live_mapped hrt2.2.1 (ha.live _ (h2 (linePos hq))) hq),
      fun hp ↦ ha.live _ (h2 hp), h3, fun q hq ↦ ⟨hun (hcm hq) (h4 q hq).1, (h4 q hq).2⟩, (congrFun ha.threads.1 i).trans h5,
      fun q hq ↦ ⟨hkept q (h6 q hq).2.1 (h6 q hq).1, hun (h6 q hq).1 (h6 q hq).2.1, (h6 q hq).2.2⟩, fun q hq x hx hin ↦ ?_⟩
    by_cases hx0 : x ∈ F.σ.live
    · exact h7 q hq x hx0 hin
    · have hm : (F.d.get? q).isSome ∧ ¬ F.σ.own q := hq.elim (fun hq ↦ ⟨hcm hq, (h4 q hq).1⟩) fun hq ↦ ⟨(h6 q hq).1, (h6 q hq).2.1⟩
      rcases hnew x hx hx0 q hin with h' | h'
      · exact hm.2 h'
      · have := hm.1
        rw [Option.isNone_iff_eq_none.mp h'] at this
        exact absurd this (by simp)
  have hPm : 2 ≤ F.T → ∀ q, PoolMem F.p F.wp F.T F.d q → m.dmem.get? q = F.d.get? q := fun hT q hq ↦ by
    obtain ⟨c1, c2, c3⟩ := h.pool_clean hT hq
    exact hsame q (mapped_of_not_rtMem c1) (fun ho ↦ c1 (.inl ho)) c2 c3
  have rtm : ∀ {q}, F.σ.own q ∨ (F.d.get? q).isNone → RtMem F.σ F.T F.lines F.d q := fun hq ↦ hq.elim .inl fun hq ↦ .inr (.inl hq)
  refine ⟨σa, ⟨fun q hn hm ↦ hkept q (fun ho ↦ hn (.inl ho)) hm, fun q hq ↦ rtm (ha.own q hq), fun i hi q hq ↦ .inr (.inr ⟨i, hi, hq⟩),
    fun x hx hn q hq ↦ rtm (hnew x hx hn q hq), fun x hx _ ↦ ha.live x hx, ha.threads, fun hT ↦ ⟨?_, ?_⟩⟩, hrt2, htls, hsame, hnb,
    fun hL ↦ ⟨?_, fun q hq ↦ rtm (hbo q hq).2⟩, hfrm, hwIt, hO.cap, ?_⟩
  · refine .of_agree (fun q hn hm ↦ hkept q (fun ho ↦ hn (.inl (.inl ho))) hm) (fun q hq ↦ .inl (rtm (ha.own q hq)))
      (fun w hw _ h ↦ .inl (.inr (.inr ⟨w, hw, h⟩))) ha.threads (PoolAt.array (h.poolPre hT).pool).2 fun q hq ↦ hPm hT q ?_
    exact hq.elim (fun hq ↦ ⟨hT, .inl (BarFix.sub hq (by decide) (by decide))⟩) fun hq ↦ ⟨hT, .inr (.inl hq)⟩
  · exact (PoolIdle.of_pre (h.poolPre hT)).of_agree fun i hi ↦ hPm hT _ ⟨hT, .inl (inRange_add (by decide) hi)⟩
  · exact (ha.blk.resolve_left hL).1
  · have := hO.env.buf
    show WordAt m.dmem (F.R + 536#64) 8 _
    rwa [show F.R + 536#64 = F.R + 528#64 + 8#64 by rw [BitVec.add_assoc]; rfl]

end

public section

variable [Kraken.Labels] {F : FinG} {rt : Runtime} {rs b : BitVec 64} {σa : RtState} {da : DataMem}

section
variable (M : F.Mid rt σa b da)
include M

/-- **A pass's context where the tasks start.** -/
theorem Mid.ctx (h : F.PassCtx rt) : (F.move σa F.lines da).PassCtx rt := by
  have key : ∀ {q}, F.Still q → da.get? q = F.d.get? q := fun hq ↦ M.same _ hq.m hq.off.1 hq.stk hq.it
  refine h.move M.reach M.rt M.tls fun q hq ↦ ?_
  rcases hq with hq | hq | ⟨hT, hq⟩
  · exact key (h.stat (.inl hq))
  · exact key (h.stat (.inr hq))
  · exact key (h.ro hT hq)

/-- The pool's bytes where the tasks start are the pass's start's. -/
theorem Mid.poolBytes (h : F.PassCtx rt) (hT : 2 ≤ F.T) {q : BitVec 64} (hq : PoolBytes σa F.T F.p F.wp F.cell F.tbs da q) :
    PoolBytes F.σ F.T F.p F.wp F.cell F.tbs F.d q :=
  poolBytes_since (sc := F.sc) hT (h.ex hT).choose_spec (M.reach.pool hT).1 (fun b hb hn _ ↦ M.reach.keep b hb hn) hq

/-- **The buffer's bytes are `Still`** where the tasks start, and none of the pool's. -/
theorem Mid.buf_still (h : F.PassCtx rt) {q : BitVec 64} (hq : InRange b (8 * F.L) q) :
    (F.move σa F.lines da).Still q ∧ (2 ≤ F.T → ¬ PoolBytes σa F.T F.p F.wp F.cell F.tbs da q) := by
  have hL : F.L ≠ 0 := fun h0 ↦ by
    unfold InRange at hq
    omega
  obtain ⟨hl, -⟩ := M.buf hL
  have hfree : 2 ≤ F.T → ¬ PoolBytes σa F.T F.p F.wp F.cell F.tbs da q := fun hT hp ↦ by
    have hp := M.poolBytes h hT hp
    obtain ⟨_, E⟩ := h.ex hT
    exact M.notBuf q (E.poolBytes_mapped hT hp) (E.shared.2.2.2.1 q hp).2.1 hq
  refine ⟨⟨live_mapped M.rt.2.1 hl hq, ⟨not_own_of_live M.rt.2.1 hl hq, fun l hs i hi hin ↦ ?_, fun i hi hin ↦ ?_⟩, fun hs ↦ ?_, fun hi ↦ ?_,
    fun hT ↦ ⟨fun hm ↦ hfree hT (.inl (.inl hm)), fun hm ↦ hfree hT (SiteG.lateFree_pool (M.ctx h) hT (.inl hm)).1⟩⟩, hfree⟩
  · exact M.rt.2.2.2.1 _ hl l hs i hi (BarFix.one hin ▸ hq)
  · obtain ⟨h1, h2, -, h4, -⟩ := h.tls i hi
    rcases hin with hin | hin
    · exact M.notBuf q (BarFix.mapped h1.2.2.2.2.2.2.2.2.1 hin) (h4 q hin).1 hq
    · exact M.notBuf q (live_mapped h.live (h2 (linePos hin)) hin) (not_own_of_live h.live (h2 (linePos hin)) hin) hq
  · exact M.notBuf q (h.stk_off hs).1 (h.stk_off hs).2.1 hq
  · have e := BarFix.one hi
    exact M.notBuf F.it h.itM h.itOff.1 (e ▸ hq)

/-- **The count pass's job, for the pool.** -/
theorem Mid.job (hc : F.CntIn rs) (h : F.PassCtx rt) : (F.move σa F.lines da).JobPre (F.cntJob b) := by
  have mv : ∀ {q}, F.Still q → (F.move σa F.lines da).Still q := fun hq ↦ hq.move M.reach
  have hL8 : 8 * F.L < 2 ^ 64 := by have := hc.outNw; omega
  have hF := h.stack.frame
  have rd : ∀ q, (F.cntL b).Reads q → InRange (F.R + BitVec.ofNat 64 448) 2000 q ∨ InRange b (8 * F.L) q := fun q hq ↦ by
    rcases Cnt.cntReads hL8 hq with ⟨o, h1, h2, hin⟩ | hq
    · refine .inl ?_
      have hhi := hF.hi
      have := hF.win_ge (lo := o) (n := 8) (by omega) (by decide) hin
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hF.off_toNat (by decide)]; omega), hF.off_toNat (by decide)]
      omega
    · exact .inr hq
  exact
  { at_ := fun q hq ↦ hq.elim (fun hq ↦ (rd q hq).imp_right fun hq ↦ (M.buf_still h hq).1) fun hq ↦ .inr (mv (hc.cnt q hq).1)
    free := fun hT q hq hs ↦ hq.elim (fun hq ↦ (rd q hq).elim (fun hq ↦ absurd (hF.win_stk (by decide) (by decide) hq) hs.stk)
      fun hq ↦ (M.buf_still h hq).2 hT) fun hq hp ↦ hc.cntPool hT q hq (M.poolBytes h hT hp)
    rd := fun _ hq ↦ .inl hq
    wr := fun _ _ ⟨_, _, _, _, e, _, _, he, hr⟩ ↦ ⟨e, he, hr⟩
    wrJ := fun q hq ↦ ⟨.inr hq, mv (hc.cnt q hq).1, (hc.cnt q hq).2.1, (hc.cnt q hq).2.2⟩
    vt := hc.vt.of_agree fun i hi ↦ have hs := (hc.vtOff _ (inRange_ofLt hi)).1; M.same _ hs.m hs.off.1 hs.stk hs.it
    vtNw := hc.vtNw
    vtOff := fun q hq ↦ ⟨mv (hc.vtOff q hq).1, (hc.vtOff q hq).2⟩
    tasks := by
      show (F.P + 4096 - 1) / 4096 < 2 ^ 55
      have := hc.totNw
      omega
    ed := show (704 : Nat) < 2448 by decide }

/-- **After the tasks**: the runtime at `σ2` and the lines `l2` in the memory `m2`, reached from where the tasks start; but for what a pass leaves
unstated, `m2` is the tasks run in order from a memory `dm` of the pass; the frame but for the word at `128`. Then `CntOut`, from where the pass starts. -/
theorem Mid.out (hc : F.CntIn rs) (h : F.PassCtx rt) {σ2 : RtState} {l2 : Nat → BitVec 64 × Nat} {m2 dm : DataMem}
    (hr : RtReach F.T F.p F.wp σa F.lines da σ2 l2 m2) (hrt : RtAt rt σ2 m2) (htls : TlsScratch σ2 F.T F.tbs F.off l2 m2)
    (hN : (F.move σa F.lines da).Near dm) (hb : ∀ q, ¬ F.FixG σa F.lines da q → m2.get? q = (F.cntRun dm).get? q)
    (hfr : ∀ o < 2448, o < 128 ∨ 136 ≤ o → m2.get? (F.R + BitVec.ofNat 64 o) = da.get? (F.R + BitVec.ofNat 64 o)) :
    F.CntOut rt F.σ F.lines F.d σ2 l2 m2 b := by
  have hG := M.ctx h
  have hfw : ∀ {o v : Nat}, o + 8 ≤ 2448 ∧ 136 ≤ o → WordAt da (F.R + BitVec.ofNat 64 o) 8 v → WordAt m2 (F.R + BitVec.ofNat 64 o) 8 v :=
    fun ho hw ↦ hw.of_agree fun i hi ↦ by
      rw [ProverAsm.Runtime.add_ofNat_add_ofNat]
      exact hfr _ (by omega) (by omega)
  have still : ∀ {q}, F.Still q → ¬ F.FixG σa F.lines da q ∧ dm.get? q = F.d.get? q := fun {q} hq ↦ by
    have hq' : (F.move σa F.lines da).Still q := hq.move M.reach
    exact ⟨hq'.not_fixG id (fun _ ↦ .inl) id, (hN.still hq').trans (M.same q hq.m hq.off.1 hq.stk hq.it)⟩
  have hbytes : CountsBytes F.tot F.seg F.L F.P (F.FixG σa F.lines da) dm m2 := countsBytes_of_tasksRun hc.apart hb
  refine ⟨M.reach.trans hr h.live h.tls, hrt, htls, M.frame.trans fun o ho ↦ hfr _ (by omega) (by omega), fun q hq ↦ ?_, fun j hj q hq ↦ ?_,
    hfw (by decide) M.cap, hfw (by decide) M.bufW, fun hL ↦ ?_⟩
  · -- A byte that the pass leaves stated, and no count.
    obtain ⟨hg, hw⟩ := not_or.mp hq
    have hm : (F.d.get? q).isSome := by
      cases e : F.d.get? q with
      | none => exact absurd (.inr (.inr (.inr (.inr (.inr (by rw [e]; rfl)))))) hg
      | some _ => rfl
    have ho : ¬ F.σ.own q := fun ho ↦ hg (.inr (.inr (.inr (.inr (.inl ho)))))
    have hs : ¬ stk F.R F.S q := fun hs ↦ hg (.inl hs)
    have hi : ¬ InRange F.it 1 q := fun hi ↦ hg (.inr (.inl hi))
    have hda := M.same q hm ho hs hi
    have hpl : 2 ≤ F.T → ¬ PoolMem F.p F.wp F.T da q ∧ ¬ LateMem σa F.T F.tbs q := fun hT ↦
      ⟨fun hp ↦ (poolMem_since (sc := F.sc) (m := F.m0) hT (M.reach.pool hT).1 hp).elim (fun hp ↦ hg (.inr (.inr (.inl ⟨hT, .inl hp⟩))))
        fun hp ↦ hg (.inr (.inr (.inl ⟨hT, .inr (.inl hp)⟩))), fun hl ↦ hg (.inr (.inr (.inl ⟨hT, .inr (lateMem_same M.reach.threads hl)⟩)))⟩
    have hg' : ¬ F.FixG σa F.lines da q := by
      rintro (h' | h' | ⟨hT, h' | h'⟩ | h' | h' | h')
      · exact hs h'
      · exact hi h'
      · exact (hpl hT).1 h'
      · exact (hpl hT).2 h'
      · exact hg (.inr (.inr (.inr (.inl h'))))
      · exact (M.reach.own q h').elim ho fun h' ↦ h'.elim (fun h' ↦ by
          rw [Option.isNone_iff_eq_none.mp h'] at hm
          exact absurd hm (by simp)) fun ⟨i, hi, h'⟩ ↦ hg (.inr (.inr (.inr (.inl ⟨i, hi, .inr h'⟩))))
      · rw [hda] at h'
        rw [Option.isNone_iff_eq_none.mp h'] at hm
        exact absurd hm (by simp)
    refine (((hb q hg').trans (Cnt.countsRun_off hc.apart dm hw)).trans (hN.same q ?_)).trans hda
    rintro (h' | h' | ⟨hT, h'⟩)
    · exact hs h'
    · exact hi h'
    · exact (hpl hT).1 ⟨hT, .inl h'⟩
  · -- A count.
    have hst : ∀ q < F.L + 1, ∀ i < 4, F.Still (countAddr F.tot F.seg j q + BitVec.ofNat 64 i) := fun q hq i hi ↦
      (hc.cnt _ ⟨j, hj, Cnt.slotReg_of hq hi⟩).1
    rw [← Cnt.slotNew_congr (d := F.d) (d' := dm) fun q hq i hi ↦ (still (hst q hq i hi)).2]
    exact Cnt.CountsBytes.word hbytes hj hq fun i hi ↦ (still (hst q hq i hi)).1
  · -- The buffer.
    obtain ⟨hl, hrm⟩ := M.buf hL
    have h0 : InRange b (8 * F.L) b := inRange_first (b := (b, 8 * F.L)) (show 0 < 8 * F.L by omega)
    have hL8 : 8 * F.L < 2 ^ 64 := by have := hc.outNw; omega
    -- A line of the workers' does not hold a byte of the buffer.
    have hnl : ∀ {i}, i < F.T → ¬ InRange (lineBlock (F.lines i)).1 (lineBlock (F.lines i)).2 b := fun {i} hi hin ↦ by
      obtain ⟨-, h2, -⟩ := h.tls i hi
      exact M.notBuf b (live_mapped h.live (h2 (linePos hin)) hin) (not_own_of_live h.live (h2 (linePos hin)) hin) h0
    refine ⟨hr.keep _ hl fun i hi e ↦ hnl hi (by rw [← e]; exact h0), fun i hi ↦ hrm _ (inRange_add hL8 hi), fun i hi e ↦ ?_⟩
    rcases hr.newLines i hi b (by rw [← e]; exact h0) with h' | h' | ⟨w, hw, h'⟩
    · exact not_own_of_live M.rt.2.1 hl h0 h'
    · have := live_mapped M.rt.2.1 hl h0
      rw [Option.isNone_iff_eq_none.mp h'] at this
      exact absurd this (by simp)
    · exact hnl hw h'

/-- **In place**: the tasks run on the memory where they start, and nothing else. -/
theorem Mid.out_local (hc : F.CntIn rs) (h : F.PassCtx rt) : F.CntOut rt F.σ F.lines F.d σa F.lines (F.cntRun da) b := by
  have hG := M.ctx h
  have mv : ∀ {q}, F.CntW q → (F.move σa F.lines da).Still q := fun hq ↦ (hc.cnt _ hq).1.move M.reach
  have hk : Kept da (F.cntRun da) := Cnt.kept_countsRun (R := F.R) (b := b) hc.apart da
  have hs : SameOutside da (F.cntRun da) F.CntW := fun q hq ↦ Cnt.countsRun_off hc.apart da hq
  refine M.out hc h (dm := da) ⟨fun q _ hm ↦ hk q hm, fun q hq ↦ .inl hq, fun i hi q hq ↦ .inr (.inr ⟨i, hi, hq⟩), fun x hx hn ↦ absurd hx hn,
    fun x hx _ ↦ hx, ⟨rfl, rfl⟩, fun hT ↦ ⟨?_, ?_⟩⟩ ?_ (fun i hi ↦ ?_) ⟨fun _ hq ↦ hq, fun _ _ ↦ rfl⟩ (fun _ _ ↦ rfl)
    fun o ho _ ↦ hs _ fun hw ↦ (mv hw).stk (h.frame_byte ho).2
  · exact .write hk (PoolAt.array (hG.poolPre hT).pool).2 fun q hq ↦ hs q fun hw ↦ ((mv hw).pool hT).1
      (hq.elim (fun hq ↦ ⟨hT, .inl (BarFix.sub hq (by decide) (by decide))⟩) fun hq ↦ ⟨hT, .inr (.inl hq)⟩)
  · exact (M.reach.pool hT).2.of_agree fun i hi ↦ hs _ fun hw ↦ ((mv hw).pool hT).1 ⟨hT, .inl (inRange_add (by decide) hi)⟩
  · exact RtAt.of_same M.rt hk hs (fun _ hq ↦ (mv hq).off.1) fun l hl i hi hq ↦ (mv hq).off.2.1 l hl i hi (BarFix.self _)
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := M.tls i hi
    exact ⟨scratchAt_keep h1 (fun q hq ↦ hs q fun hn ↦ (mv hn).off.2.2 i hi (.inl hq)) fun q hq ↦ hk q (live_mapped M.rt.2.1 (h2 (linePos hq)) hq),
      h2, h3, h4, h5, fun q hq ↦ ⟨hk q (h6 q hq).1, (h6 q hq).2⟩, h7⟩

end

end

/-! ## The pass -/

public section

variable [Host] {k kc : Nat} {F : FinG} {rt : Runtime} {rs : BitVec 64}

/-- **The count pass's dispatch**, at a memory where its environment holds. -/
theorem Mid.runs {b : BitVec 64} {σa : RtState} {da : DataMem} (M : F.Mid rt σa b da)
    (hpC : NativeRustcX64.Placed Execute.FinishClosure2Closure0.code kc) (hd : ClaimDrains rt F.Sd F.cell F.off) (h56 : 56 ≤ F.Sd)
    (hc : F.CntIn rs) (h : F.PassCtx rt) (hT : 2 ≤ F.T) (hinv : CountsInv (F.cntL b) da) (hnw : CountsNoWrap (F.cntL b)) :
    (F.move σa F.lines da).JobRuns rt (F.cntJob b) 128 da ((F.move σa F.lines da).Effect (countsTask F.tot F.seg F.L F.P) ((F.P + 4096 - 1) / 4096)) :=
    fun {o m slot priv out J₀ I} P _ hrdi hA hJ ↦ by
  have hG := M.ctx h
  have hj := M.job hc h
  have hF := h.stack.frame
  have hL8 : 8 * F.L < 2 ^ 64 := by have := hc.outNw; omega
  have hinv1 : CountsInv (F.cntL b) m.dmem := by
    refine FinishCounts.countsInv_of_mapped hinv (fun q hq ↦ ?_) fun q hq ↦ P.near.kept q (hj.wide.job_off hG hq).1
    rcases Cnt.cntReads hL8 hq with ⟨o, h1, h2, hin⟩ | hq
    · have e : q = F.R + BitVec.ofNat 64 (o + (q - (F.R + BitVec.ofNat 64 o)).toNat) := by
        rw [← ProverAsm.Runtime.add_ofNat_add_ofNat, BarFix.at_off]
      have hlt : (q - (F.R + BitVec.ofNat 64 o)).toNat < 8 := hin
      rw [e]
      exact P.fr _ (by omega) (by omega)
    · exact P.near.still (M.buf_still h hq).1
  have hcell : ∀ i < 8, ¬ (F.cntL b).Reads (F.cell + BitVec.ofNat 64 i) := fun i hi hr ↦
    hj.wide.job_free hG hT (.inl hr) (.inl (.inr (.inr (.inr (.inl (inRange_ofLt hi))))))
  refine Eventually.mono (FinishCounts.counts_dispatch hpC hd h56 (C := F.cntL b) (vt := addrOf Cnt.cntVt) hA hinv1 hc.apart hnw hcell hJ)
    fun _ h1 ↦ h1.imp_right fun ⟨hpc, hI, hw, ⟨σ', l', hE⟩, hk⟩ ↦
      ⟨hpc, hI, hw, ⟨σ', l', P.effect hrdi (fun d _ hq ↦ Cnt.countsRun_off hc.apart d hq) hE⟩, hk⟩

/-- `IN_TASK`'s address read into RAX, by a walk of one load. -/
theorem load_it (hp : NativeRustcX64.Placed code k) (h : F.PassCtx rt) {a z : Nat} {S0 : SState}
    (heq : run code Cnt.cjt [z] a Fix.frS = some [⟨[], S0, .at z⟩])
    (hS : S0.reg .rsp = some (.ptr 0 8) ∧ S0.reg .rax = some (.load 0 72 8) ∧ S0.mem = []) {st : MachineState} (hpc : st.pc = Host.addrOf (k + a))
    (hrsp : reg st.data .rsp = F.R) (hfm : Mapped st.data.dmem (F.R - 8#64) 2456)
    (hit : WordAt st.data.dmem (F.R + BitVec.ofNat 64 64) 8 F.it.toNat) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + z) ∧ reg st'.data .rsp = F.R ∧ reg st'.data .rax = F.it ∧
      st'.data.df = st.data.df ∧ st'.data.dmem = st.data.dmem) st := by
  let env : Env := renv F.R st.data [] []
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨hfm, h.stack.frame.noWrap⟩, trivial⟩ ?_
    intro r r' b b' n n' hr hne h1 h2
    have hr1 : r < 1 := (List.getElem?_eq_some_iff.mp h1).1
    have hr1' : r' < 1 := (List.getElem?_eq_some_iff.mp h2).1
    omega
  have hm0 : Match env Fix.frS st.data := match_ofMachine_ro ⟨rfl, trivial⟩ ⟨renv_rsp hrsp, trivial⟩ trivial trivial trivial
  refine walk_then hp heq hwf ⟨trivial, trivial⟩ hpc hm0 ⟨?_, trivial⟩
  rintro ⟨d', pc⟩ ⟨hm', -, hpc'⟩
  exact .done _ ⟨hpc', (hm'.regs .rsp _ hS.1).trans (rsp8 F.R), ((hm'.regs .rax _ hS.2.1).trans (renv_word hit)).trans (by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]), hm'.df, hm'.dmem_eq_ro hwf hS.2.2⟩

/-- **The count pass of `finish`.** From `L608` (directive `3847`) in the pinned `segments::run`, RSP the frame's address, the direction flag clear, the
code reaches a stop entry (`AtStop`; nothing is said of why), or `L731` (`4567`) with `CntOut` for some state of the runtime, lines of the workers'
scratches and buffer, RSP the frame's address, RAX `IN_TASK`'s, the direction flag clear. `F.d` is `L608`'s memory here: for the state after the first
pass, take the context `F.move` (`FixOut.ctx`, `CntPre.at`).

Premises:
- `hp`, `hpC`: the linked image holds the pinned `segments::run` and the count pass's trampoline; assumed of the host;
- `hdk`: a call keeps the direction flag (`DfKept`);
- `halloc`: `__rust_alloc`'s contract, at the stack `F.Sa`;
- `hd`: the pool's one contract on the machine, at this thread's `WORKER_ID` and the stack `F.Sd`;
- `h56`, `hbud`: that stack holds the trampoline's 56 bytes, and a call of the runtime;
- `h`, `hc`: `L608`'s memory. -/
theorem count_pass (hp : NativeRustcX64.Placed code k) (hpC : NativeRustcX64.Placed Execute.FinishClosure2Closure0.code kc) (hdk : DfKept)
    (halloc : RustAllocSpec rt F.Sa) (hd : ClaimDrains rt F.Sd F.cell F.off) (h56 : 56 ≤ F.Sd) (hbud : rt.budget ≤ F.Sd) (h : F.PassCtx rt)
    (hc : F.CntIn rs) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 3847)) (hrsp : reg st.data .rsp = F.R) (hdf : st.data.df = false)
    (hmem : st.data.dmem = F.d) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨ (st'.pc = Host.addrOf (k + 4567) ∧ reg st'.data .rsp = F.R ∧ reg st'.data .rax = F.it ∧
      st'.data.df = false ∧ ∃ σ2 l2 b, F.CntOut rt F.σ F.lines F.d σ2 l2 st'.data.dmem b)) st := by
  have hS := hc.site h
  have hF := h.stack.frame
  refine (load_it hp h Cnt.cS_eq Cnt.cS_S hpc hrsp (fun i hi ↦ by rw [hmem]; exact (h.stk_off (hF.frame_stk hi)).1) (by rw [hmem]; exact hc.wIt)).bind
    fun st1 ⟨hpc1, hrsp1, hrax1, hdf1, hm1⟩ ↦ ?_
  refine (Cnt.cnt_head hp hdk halloc hS hpc1 (hm1.trans hmem) hrsp1 hrax1 (hdf1.trans hdf)).bind fun st2 h2 ↦ ?_
  rcases h2 with h2 | hH
  · exact .done _ (.inl h2)
  refine (Cnt.cnt_chain hp hS hH).bind fun st3 ⟨hbr, hdf3, hO⟩ ↦ ?_
  obtain ⟨σa, M⟩ := hc.mid h hH hO
  rcases hbr with ⟨hpc3, -⟩ | ⟨hpc3, -, hT⟩
  · -- In place.
    refine (Cnt.cnt_inline hp hS hH hpc3 hO).mono fun st4 ⟨hpc4, hm4, hrsp4, hrax4, hdf4⟩ ↦
      .inr ⟨hpc4, hrsp4, hrax4, hdf4.trans hdf3, σa, F.lines, reg st2.data .rax, ?_⟩
    rw [hm4]
    exact M.out_local hc h
  · -- The pool.
    have hG := M.ctx h
    obtain ⟨hfix, hyp⟩ := Cnt.cnt_scanOk hS hH hO
    refine (SiteG.pool_pass (F := (F.move σa F.lines st3.data.dmem).toSiteG) (j := F.cntJob (reg st2.data .rax)) Cnt.cntCode rfl rfl hp hbud hG (M.job hc h).wide hT hpc3 hO.rsp
      hdf3 (.inr ⟨80, rfl, hO.nT⟩) ⟨fun _ hq ↦ hq, fun _ _ ↦ rfl⟩ (fun _ _ ↦ rfl)
      (M.runs hpC hd h56 hc h hT hyp.inv hfix.nw)).bind fun st4 h4 ↦ ?_
    rcases h4 with h4 | ⟨hpc4, ho⟩
    · exact .done _ (.inl h4)
    obtain ⟨hrsp4, hdf4, -, hfr4, -⟩ := id ho
    obtain ⟨σ2, l2, dm, hr4, hrt4, htl4, hN4, hb4⟩ := ho.effect hG hT
    have hC := M.out hc h hr4 hrt4 htl4 hN4 hb4 hfr4
    refine (load_it hp h Cnt.cT_eq Cnt.cT_S hpc4 hrsp4 (fun i hi ↦ ?_) (M.wIt.of_agree fun i hi ↦ ?_)).mono
      fun st5 ⟨hpc5, hrsp5, hrax5, hdf5, hm5⟩ ↦ .inr ⟨hpc5, hrsp5, hrax5, hdf5.trans hdf4, σ2, l2, reg st2.data .rax, by rw [hm5]; exact hC⟩
    · have hs := h.stk_off (hF.frame_stk hi)
      exact hC.reach.kept _ (offRt_not_rtMem hs.2 hs.1) hs.1
    · rw [ProverAsm.Runtime.add_ofNat_add_ofNat]
      exact hfr4 _ (by omega) (by
        show 64 + i < 128 ∨ 128 + 8 ≤ 64 + i
        omega)

#guard_axioms count_pass

end

end FinG

end ProverX64V3Clmul.Pool.FinishCall
