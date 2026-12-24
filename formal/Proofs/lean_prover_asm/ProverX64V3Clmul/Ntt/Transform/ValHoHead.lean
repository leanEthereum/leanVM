module

public import ProverX64V3Clmul.Ntt.Transform.ValHoSink
public import ProverX64V3Clmul.Ntt.Transform.ValHoGuard

/-!
# The hand-over's head facts (`Call.HoHead`)

`Call.ho_head`: `Call.HoHead` at the hand-over's head (`c1231`), from the fact there and the heap's place at the head
(`Call.HoHeapHd`, named). No sink call is made before the head, so the head's memory is the entry's up to the sink's
`Same` (some `e`) but for what the dispatches and `transform` wrote (`Call.DoneAt` with no block). The sink's bytes
and the heap's blocks are off those writes (`Call.ho_agreeE`), so the head agrees with `e` on them (`AgreeJH`). The
sink's invariant, the window's rows not done, the blocks' fit and `Pre` hold at the entry (`TransformPre`), `Same`
keeps them and they read only the sink's bytes and the heap's blocks (`SinkJob.Composes`): so they hold at the head,
and at the hand-over's call, whose memory agrees with the head's off the kit's stack and the dispatch's shared bytes.

Named:
- `Call.HoHeapHd`: the heap's blocks at the head off `transform`'s stack, `IN_TASK`, the bytes a dispatch reads,
  the cuts' argument regions and the job's regions. `TransformPre` places the heap's blocks at the entry off the stack,
  the window and the pool's memory only, and `Same` may rename the heap, so the head's heap is not the entry's;
- `hsW`: the sink's `call` slot apart from `transform`'s writes (the held draft R1'(a) rev 4: the slot among
  `TransformPre`'s regions, which are apart);
- `hx` (`HoLinOk`, rev 6) for `Same`'s frame on the slot, and `hslot`, `hs4`, `hFrs` as `Call.ho_hin`'s.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.TransformJobs LeanVM.Parameters ProverX64V3Clmul.DispKit

@[expose] public section

section
variable [Host] {c : Call}

/-- **The heap's place at the hand-over's head** (named): the blocks of the job's heap at `d` hold no byte of
`transform`'s stack, `IN_TASK`, the bytes a dispatch reads, the cuts' argument regions (`Call.ArgR`) or the job's
regions (`HeapOff`). -/
structure Call.HoHeapHd (c : Call) (d : MachineData) : Prop where
  off : ∀ q, ProverAsm.Statement.Commit.X64.HeapAt c.H d.dmem q →
    ¬ scratchRet c.m0 c.S q ∧ q ≠ c.itA ∧ ¬ DispatchReads c.pool c.wp c.T c.cell c.m0.dmem q
  arg : ∀ q, ProverAsm.Statement.Commit.X64.HeapAt c.H d.dmem q → ¬ c.ArgR q
  rs : c.hoArgs.HeapOff d.dmem

/-- **The head agrees with `e` on the sink's bytes and the heap's blocks**: `e` the entry's memory up to `Same` of
`Call.DoneAt`, which the head is but for what the dispatches and `transform` wrote. The sink's bytes are off those
writes by `TransformPre` (`Call.J_offZ`), the heap's blocks by their place (`Call.HoHeapHd`, `Call.heapHead_offZ`). -/
theorem Call.ho_agreeE (h : Pre c) {σc : RtState} {lines : Nat → BitVec 64 × Nat} {d : MachineData} {e : DataMem}
    (hSO : SameOutside e d.dmem (fun p ↦ (DispatchMem c.S c.σ c.pool c.wp c.T c.sc c.m0 p ∧
      ¬ NewLive c.σ σc c.T c.sc.lines lines p) ∨ c.Wr p ∨ p = c.sc.tbs 0 + addrOf inTaskDtpoffLabel))
    (hJH : JobHeap σc c.T c.sc.tbs c.sc.off lines c.H d.dmem) (hh : c.HoHeapHd d) :
    ∀ q, c.J q ∨ ProverAsm.Statement.Commit.X64.HeapAt c.H d.dmem q → d.dmem.get? q = e.get? q := by
  obtain ⟨-, -, -, -, -, -, hW, -⟩ := h.pre
  rintro q (hJ | hq)
  · exact hSO q fun h1 ↦ h1.elim (fun h2 ↦ (c.J_offZ h hJ).1 h2.1) fun h2 ↦ h2.elim (c.J_offZ h hJ).2 fun he ↦
      hW q ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),
        by rw [he]; exact ProverX64V3Clmul.DispKit.inRange_self _⟩ hJ
  · obtain ⟨n1, n2, n3⟩ := hh.off q hq
    refine hSO q fun h1 ↦ ?_
    rcases h1 with ⟨h2, h3⟩ | h2 | h2
    · rcases c.heapHead_offZ h hJH hq n1 n3 with h4 | h4
      · exact h4 h2
      · exact h3 h4
    · rcases h2 with h2 | h2 | h2
      · exact hh.arg q hq (.inr (.inr (.inr (.inr h2))))
      · exact hh.rs q hq ⟨_, Call.win_rs, h2⟩
      · exact hh.arg q hq (.inr (.inr (.inr (.inl (by rw [h.r8]; exact h2)))))
    · exact n2 h2

omit [Host] in
/-- **A word of the window where its bytes hold the codeword's.** -/
theorem Call.winCode_of (hnf : c.plan.fusesRows = false) {d : DataMem} (hw : c.WinAt c.final d) : c.WinCode d :=
  fun r hr l hl ↦ by
    have hb := hw r hr l hl
    simp only [Call.final, hnf, Bool.false_eq_true, ↓reduceIte] at hb
    unfold winBuf winAddr
    rw [Nat.add_sub_cancel_left]
    exact ofLane_wordOf hb

omit [Host] in
/-- **A block's first row in the window**: block `i` of `2^k` rows of `rows` rows starts in it. -/
theorem blk_lt {rows k i : Nat} (hi : i < rows / 2 ^ k) : i * 2 ^ k < rows := by
  have h1 : (i + 1) * 2 ^ k ≤ rows := (Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).mp hi
  rw [Nat.succ_mul] at h1
  have := Nat.two_pow_pos k
  omega

/-- **The hand-over's head facts** (`Call.HoHead`) at `c1231`, from the fact there, the heap's place at the head
(`Call.HoHeapHd`), the slot apart from `transform`'s writes (`hsW`) and `HoLinOk`'s `Same` (`hx`). -/
theorem Call.ho_head (h : Pre c) (hS : fsz + 8 ≤ c.S) (hcomp : c.j.Composes c.J c.H) {x : HoLinW}
    (hx : c.HoLinOk x) (hslot : ∀ p, InRange c.slotA 8 p → ¬ c.J p) (hs4 : c.SlotR4)
    (hsW : ∀ p, InRange c.slotA 8 p → ¬ c.Wr p) (hFrs : ∀ p, InRegions c.hoArgs.rs p → ¬ c.j.Fresh p)
    {Sd k : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 fsz c.Out (c.heap 1231) c1231 (fact c c.pm 1231) g st) (hh : c.HoHeapHd st.data) :
    c.HoHead Sd st.data := by
  obtain ⟨⟨-, hb⟩, -, h17, -, hmem⟩ := hA.p
  have hho : c.HoAt g := hb.seg.2.2.2.1 rfl
  have hnf : c.plan.fusesRows = false := hho.2.2.2.2.2.2.2.1
  rw [c.memAt_eq (i := 1231) (by decide)] at hmem
  obtain ⟨pool, f, z, hthr, σ', l', hdn', hJH', hit, hwf, hro⟩ := hmem.2 hnf
  obtain ⟨hdn, hJH⟩ := Call.hoRt_spec ⟨σ', l', hdn', hJH'⟩
  set σc := (c.hoRt st.data).1 with hσc
  set lines := (c.hoRt st.data).2 with hlines
  obtain ⟨e, hD, hSame, hSO, hK0⟩ := id hdn
  obtain ⟨-, -, -, -, hRdy, -, -, hFit, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, hvt, -⟩ := h.pre
  -- the head agrees with `e` on the sink's bytes and the heap's blocks
  have hag := c.ho_agreeE h hSO hJH.1 hh
  have hHe : c.H st.data.dmem = c.H e := h.heapReads _ _ hag
  have agE : AgreeJH c.J c.H e st.data.dmem := fun p hp ↦
    (hag p (hp.imp_right fun ⟨b, hb, hin⟩ ↦ ⟨b, by rw [hHe]; exact hb, hin⟩)).symm
  have hs0 : c.j.Same c.m0.dmem e := hcomp.symm _ _ hSame
  -- the sink's facts at the head
  have hInv : c.j.Inv st.data.dmem := hcomp.inv _ _ agE (hcomp.invSame _ _ hs0 hRdy.1)
  have hND : ∀ f, c.a.firstRow ≤ f → f < c.a.firstRow + c.a.windowRows → ¬ c.j.Done st.data.dmem f :=
    fun f h1 h2 ↦ hcomp.notDone _ _ agE f (hcomp.notDoneSame _ _ hs0 f (hRdy.2.1 f h1 h2))
  have hFt : ∀ i < c.a.windowRows / 2 ^ c.kL,
      c.j.Fits c.kL (c.a.firstRow + i * 2 ^ c.kL) (2 ^ c.kL * c.a.numNtts) st.data.dmem :=
    fun i hi ↦ hcomp.fits _ _ agE _ _ _ (hcomp.fitsSame _ _ hs0 _ _ _ (hFit i hi))
  have hPr : ∀ i < c.a.windowRows / 2 ^ c.kL, c.j.Pre (c.a.firstRow + i * 2 ^ c.kL)
      (blockRows c.a.N c.a.start c.a.numNtts c.kL c.a.lane (c.a.firstRow + i * 2 ^ c.kL)) st.data.dmem :=
    fun i hi ↦ hcomp.pre _ _ agE _ _ (hcomp.preSame _ _ hs0 _ _ (hRdy.2.2 i hi))
  have hwc : c.WinCode st.data.dmem := Call.winCode_of hnf (c.ho_fin h hnf pool f z hthr _ hwf)
  have hkl : c.hoArgs.lr = c.kL := c.lr_kL hnf
  have hND' : ∀ d', AgreeJH c.J c.H st.data.dmem d' → ∀ i < c.a.windowRows / 2 ^ c.kL,
      ¬ c.j.Done d' (c.a.firstRow + i * 2 ^ c.kL) := fun d' ag i hi ↦
    hcomp.notDone _ _ ag _ (hND _ (Nat.le_add_right _ _) (by have := blk_lt hi; omega))
  -- the sink's `call` slot as at the entry
  have hslotE : ∀ q, InRange c.slotA 8 q → st.data.dmem.get? q = c.m0.dmem.get? q := by
    intro q hq
    have hsa := hs4.argSafe h hq
    have hrs : InRegions c.hoArgs.rs q := ⟨(c.slotA, 8), by
      simp only [HandOver.HoArgs.rs, List.mem_cons, List.not_mem_nil, or_false]
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))), hq⟩
    have hcl : ¬ c.cellsF q := fun ⟨i, hi, hc⟩ ↦
      hsa.scr ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hc⟩
    have h1 : st.data.dmem.get? q = e.get? q := hSO q fun h1 ↦ by
      rcases h1 with ⟨h2, -⟩ | h2 | h2
      · rcases h2 with h2 | h2 | h2 | h2 | (⟨j, hj, h2 | h2⟩ | h2 | h2)
        · exact hsa.stk (scratch_ret h2)
        · exact hsa.own h2
        · exact not_isNone_of_isSome hsa.mapped h2
        · exact hsa.reads (.inl h2)
        · exact hsa.scr ⟨_, List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, List.mem_cons_self⟩, h2⟩
        · exact hsa.scr ⟨_, List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj,
            List.mem_cons_of_mem _ List.mem_cons_self⟩, h2⟩
        · exact hsa.own h2
        · exact not_isNone_of_isSome hsa.mapped h2
      · exact hsW q hq h2
      · exact hsa.it h2
    rw [h1]
    exact hx.hu.agree _ _ hSame q (fun hb ↦ hFrs q hrs (hx.hB _ q hb)) (fun hb ↦ hFrs q hrs (hx.hB _ q hb))
      fun hP ↦ (hx.hP q hP).elim (hslot q hq) fun h' ↦ h'.elim (hFrs q hrs) hcl
  have hvtD : VtableSlotAt st.data.dmem c.a.sink.vtable vtableCall c.a.sink.entry :=
    ⟨WordAt.of_agree hvt.1 fun i hi ↦ hslotE _ (ProverAsm.Commit.X64.inRange_add _ hi), hvt.2⟩
  -- the job's regions' words at the head
  have hEnv : c.hoArgs.Env st.data.dmem := by
    obtain ⟨hE, hW, hU, hB⟩ := c.ho_env hA h17 hho (fun _ _ ↦ rfl)
    exact ⟨hE, hW, hU, hB, fun i hi ↦ hK0 _ (h.entry_win_mapped (ProverAsm.Commit.X64.inRange_add _ hi)), hvtD⟩
  have hD' := hdn.choose_spec.1
  obtain ⟨w1, hw1, hlt⟩ := hD'.2.2.1.2.2.1
  have hI1 : HeadInv hoK (c.kctx w1) σc lines st.data := h.headInv hS rfl hoK_vt hdn hit hro hw1 hlt
  refine ⟨⟨hvtD, hInv, HandOver.HoArgs.heapOff_iff.mp hh.rs⟩, ?_, hh.off, hh.arg, ?_⟩
  · -- the tasks ready at the head
    intro i _ hi
    have hi' : i < c.a.windowRows / 2 ^ c.kL := by rw [← hkl]; exact hi
    refine ⟨?_, ?_, ?_⟩
    · show ¬ c.j.Done st.data.dmem (c.a.firstRow + i * 2 ^ c.hoArgs.lr)
      rw [hkl]
      exact hND' _ (fun _ _ ↦ rfl) i hi'
    · show c.j.Fits c.hoArgs.lr (c.a.firstRow + i * 2 ^ c.hoArgs.lr) (2 ^ c.hoArgs.lr * c.a.numNtts) st.data.dmem
      rw [hkl]
      exact hFt i hi'
    · show c.j.Pre (c.a.firstRow + i * 2 ^ c.hoArgs.lr)
        (handRows c.a.numNtts c.a.firstRow c.hoArgs.lr i (winBuf st.data.dmem c.a.w c.a.numNtts c.a.firstRow))
        st.data.dmem
      rw [c.handRows_code hnf hwc hi, hkl]
      exact hPr i hi'
  · -- at the hand-over's call: the memory agrees with the head's on the sink's bytes, the heap and the regions
    intro w0 d' hag' hk'
    have hbf := c.hoBf_kit h hS hdn hJH hh.off w0
    have agD : AgreeJH c.J c.H st.data.dmem d' := fun p hp ↦
      (hag' p (.inl (hbf p (hp.elim .inl fun h1 ↦ .inr (.inl h1))))).symm
    have hHd : c.H st.data.dmem = c.H d' := h.heapReads _ _ agD
    have hrsK : ∀ p, InRegions c.hoArgs.rs p → d'.get? p = st.data.dmem.get? p := by
      have frm : ∀ {o n : Nat}, 88 ≤ o → o + n ≤ 360 → (o < 104 → o + n ≤ 104) → (104 ≤ o → 128 ≤ o) →
          ∀ {q}, InRange (c.tpB + BitVec.ofNat 64 o) n q → d'.get? q = st.data.dmem.get? q := by
        intro o n h1 h2 h3 h4 q hq
        obtain ⟨o', h5, h6, rfl⟩ := h.frameByte (by omega) hq
        rw [← kbase_off (fun _ ↦ c.tpB) o']
        refine hag' _ (.inr ⟨inRange_of_lt _ (show o' + 8 < 640 by omega), ?_⟩)
        exact (HandOver.frame_rsOff hI1 (by omega) (by omega) (by omega)).1
      have safe : ∀ {q}, c.ArgSafe q → d'.get? q = st.data.dmem.get? q := fun hs ↦
        hag' _ (.inl ⟨hs.notStk hS rfl w0, hs.notShared hdn w0⟩)
      rintro q ⟨r, hr, hin⟩
      simp only [HandOver.HoArgs.rs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact frm (o := 176) (n := 8) (by decide) (by decide) (by decide) (by decide) hin
      · exact frm (o := 88) (n := 16) (by decide) (by decide) (by decide) (by decide) hin
      · exact frm (o := 296) (n := 8) (by decide) (by decide) (by decide) (by decide) hin
      · exact frm (o := 216) (n := 24) (by decide) (by decide) (by decide) (by decide) hin
      · exact frm (o := 328) (n := 32) (by decide) (by decide) (by decide) (by decide) hin
      · exact frm (o := 128) (n := 8) (by decide) (by decide) (by decide) (by decide) hin
      · exact frm (o := 152) (n := 1) (by decide) (by decide) (by decide) (by decide) hin
      · exact safe (hs4.argSafe h hin)
      · exact safe (h.argSafe (.inl hin))
    obtain ⟨hEnv', hwc'⟩ := Call.envWin_of_agree ⟨hEnv, hwc⟩ hrsK
    have hOff' : c.hoArgs.HeapOff d' := fun p ⟨b, hb, hin⟩ ↦ hh.rs p ⟨b, show b ∈ c.H st.data.dmem by rw [hHd]; exact hb, hin⟩
    have hInv' : c.j.Inv d' := hcomp.inv _ _ agD hInv
    have hFt' : ∀ i < c.a.windowRows / 2 ^ c.kL,
        c.j.Fits c.kL (c.a.firstRow + i * 2 ^ c.kL) (2 ^ c.kL * c.a.numNtts) d' :=
      fun i hi ↦ hcomp.fits _ _ agD _ _ _ (hFt i hi)
    have hPr' : ∀ i < c.a.windowRows / 2 ^ c.kL, c.j.Pre (c.a.firstRow + i * 2 ^ c.kL)
        (blockRows c.a.N c.a.start c.a.numNtts c.kL c.a.lane (c.a.firstRow + i * 2 ^ c.kL)) d' :=
      fun i hi ↦ hcomp.pre _ _ agD _ _ (hPr i hi)
    refine ⟨⟨⟨hInv', fun f h1 h2 ↦ hcomp.notDone _ _ agD f (hND f h1 h2), hPr'⟩, ⟨hEnv', hwc'⟩, hOff'⟩, hInv',
      fun cl hcl _ ↦ ⟨fun i _ h2 ↦ ?_, hEnv', hwc', hOff'⟩, fun b hb ↦ hJH.1 b (by rw [hHd]; exact hb),
      fun b hb p hin ↦ (hbf p (.inr (.inl ⟨b, by rw [hHd]; exact hb, hin⟩))).1⟩
    have hst : cl.stop ≤ c.hoN := hcl.2.1
    have hi : i < c.a.windowRows / 2 ^ c.kL := by
      have : c.hoN = c.a.windowRows / 2 ^ c.kL := by show c.a.windowRows / 2 ^ c.hoArgs.lr = _; rw [hkl]
      omega
    exact ⟨hcomp.notDone _ _ agD _ (hND' _ (fun _ _ ↦ rfl) i hi), hFt' i hi, hPr' i hi⟩

/-- **The hand-over's segment with its head facts discharged** (`Call.seg_hoD` with `hHead` from `Call.ho_head`).
Remaining: `Call.seg_hoD`'s other named hypotheses, the heap's place at the head (`hHh`, `Call.HoHeapHd`) and the
slot apart from `transform`'s writes (`hsW`, rev 4). -/
theorem Call.seg_hoH {k Sd Sw : Nat} (hk : Placed AdditiveNttF64Transform.code k) (h : Pre c) {rt : Runtime}
    {S Ss : Nat} {cell tb : BitVec 64} {o : Nat} (hc : c.Of rt S Ss cell tb o)
    (hdl : DrainSpecLinearizable c.rt Sd c.cell c.sc.off)
    (hho : HandOverSpec c.rt Sd c.Ss c.cell c.sc.tbs c.sc.off) (hw : FutexWakeSpec Sw)
    (hSd : Sd + drainFrame + 8 + fsz ≤ c.S) (hSw : Sw + 8 + fsz ≤ c.S) (hSs : c.Ss + 32 ≤ Sd)
    (hslot : ∀ p, InRange c.slotA 8 p → ¬ c.J p) (hs4 : c.SlotR4) (hsW : ∀ p, InRange c.slotA 8 p → ¬ c.Wr p)
    {x : HoLinW} (hx : c.HoLinOk x) (hg : c.HoGuard)
    (hFrs : ∀ p, InRegions c.hoArgs.rs p → ¬ c.j.Fresh p) (hF : c.FreshOff)
    (hJA : ∀ q, c.J q → ¬ InRange (off (rspOf c.m0) 8) 8 q ∧ ¬ InRange (reg c.m0 .rdx) 33 q ∧
      ¬ InRange (reg c.m0 .rsi) 48 q)
    (hFA : ∀ q, c.ArgR q → (c.m0.dmem.get? q).isSome → ¬ c.j.Fresh q)
    (hHh : ∀ g st, At2 k c.m0 fsz c.Out (c.heap 1231) c1231 (fact c c.pm 1231) g st → c.HoHeapHd st.data)
    (hSR : ∀ g st w0 st', At2 k c.m0 fsz c.Out (c.heap 1231) c1231 (fact c c.pm 1231) g st →
      AtDrain hoK k (c.kctx w0) c.hoN Sd st.data st' →
      StepsRealized c.rt Sd c.T c.sc.tbs c.sc.off c.hoJob c.cell x.L x.O x.steps x.l0 c.j.Same c.j.Inv
        c.hoArgs.Jc c.hoReady c.cellsF (c.hoRt st.data).1 (c.hoRt st.data).2 c.H st'.data)
    (hOld : ∀ σc lines σ' lines' (m m' : MachineData), JobValLin c.T c.hoN c.hoEff c.j.Same
      (fun _ q ↦ hoK.Stk (c.kctx 0) q ∨ InRange (c.pool + BitVec.ofNat 64 poolCounter) 8 q) c.cellsF c.sc.tbs
      c.sc.off c.H σc lines σ' lines' m m' → HeapOld c.H σc c.T lines lines' m m') :
    SegSpec k c.m0 c.Out c.heap (fact c c.pm) AtStop c1231 c1417 := by
  have hS : fsz + 8 ≤ c.S := by unfold drainFrame at hSd; omega
  exact c.seg_hoD hk h hc hdl hho hw hSd hSw hSs hslot hs4 hx hg hFrs hF hJA hFA
    (fun g st hA ↦ c.ho_head h hS hc.composes.1 hx hslot hs4 hsW hFrs hA (hHh g st hA)) hSR hOld

end

end

end ProverX64V3Clmul.Ntt.Transform
