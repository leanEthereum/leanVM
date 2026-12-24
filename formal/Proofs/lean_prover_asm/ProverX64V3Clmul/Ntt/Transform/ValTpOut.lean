module

public import ProverX64V3Clmul.Ntt.Transform.ValTpWin

/-!
# Across the transpose's dispatch: the phase after it

`Call.tp_out`: from the transpose's dispatch's head, between two dispatches with the window holding `f` and the
message in memory (`Call.Mid`, `Call.MsgAt`), to its end (`AtDoneK` with the job's `JobVal`), the closure's
captures `transform`'s (`Call.TpCap`): between two dispatches again, the window holding the model's transpose
(`Call.s1`), the message kept.

The window's and the message's bytes are none the dispatch's publication, call or join may change but its output
(`Call.ArgSafe`, from `TransformPre`'s regions).
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Ntt.Transpose ProverAsm.Model.Ntt
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 LeanVM.Parameters
open ProverAsm.Statement ProverX64V3Clmul.DispKit
open ProverAsm.Contract.Commit.TransformJobs (ScratchCellByte CellSame)

@[expose] public section

section
variable [Kraken.Labels] {c : Call}

/-- A byte of the window's words or the message's is safe. -/
theorem Pre.argSafe (h : Pre c) {q : BitVec 64}
    (hq : InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q ∨ InRange c.a.msgPtr (8 * c.a.msg.length) q) :
    c.ArgSafe q := by
  obtain ⟨-, -, hRt, -, -, -, -, -, -, -, ev, tb, -, -, hwin, -, -, -, -, -, -, -, -, -, -, -, -, hks, -, -, -, -,
    -, -, -, -, -, hR, hSP, -, -, -, -, -, -, hSA, -⟩ := h.pre
  let rs := (off (rspOf c.m0) 8, 8) :: (c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb ++
    tableRegions transformTables ++ trInl c.sc)
  have mA : ∀ r ∈ c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb, r ∈ rs := fun r hr ↦
    List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hr))
  have mI : (c.itA, 1) ∈ rs :=
    List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
  obtain ⟨r, hrA, hin, hmap⟩ : ∃ r ∈ c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb,
      InRange r.1 r.2 q ∧ (c.m0.dmem.get? q).isSome := by
    rcases hq with hq | hq
    · obtain ⟨i, hi, rfl⟩ := inRange_off hq
      exact ⟨_, List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), hq,
        hwin.2.2.2.2.2.2.2 i hi⟩
    · obtain ⟨i, hi, rfl⟩ := inRange_off hq
      refine ⟨_, List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self)))), hq, ?_⟩
      have := hks.2 i (by rw [ProverAsm.Commit.X64.Twiddle.length_flatMap_toBytes]; exact hi)
      rw [off, this]
      rfl
  have hr := mA r hrA
  have hrs : InRegions rs q := ⟨r, hr, hin⟩
  have hreg := hR.1 r hr
  obtain ⟨i, hi, rfl⟩ := inRange_off hin
  refine ⟨hreg.2.1 i hi, hmap, fun hs ↦ hSP _ hs hrs, fun hd ↦ (hSA.2.2.2 _ hd).2.2.2 ⟨_, List.mem_append_right _ hr, hin⟩,
    fun hs ↦ not_both_of_apart hreg.1.2 hreg.1.1 ?_ hin hs, fun he ↦ ?_⟩
  · have := hRt.1.2.1
    have := hRt.1.1
    have := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf c.m0) (n := c.S) hRt.1.1
    unfold NoWrap
    omega
  · -- `IN_TASK`'s region is apart from the arguments'
    have hI := (hR.1 _ mI).1
    have hap := (List.pairwise_append.mp (List.pairwise_cons.mp hR.2).2).2.2 _
      (List.mem_append_left _ hrA) _ List.mem_cons_self
    refine not_both_of_apart hap hreg.1.1 hI.1 hin ?_
    rw [he]
    unfold InRange
    simp

/-- A read-only byte the dispatches read is safe, and none of the window's words. -/
theorem Pre.argSafe_ro (h : Pre c) {q : BitVec 64} (hq : InRegions roRs q) :
    c.ArgSafe q ∧ ¬ InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q := by
  obtain ⟨r, hr, hin⟩ := hq
  obtain ⟨-, -, hRt, -, -, -, -, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, hR, hSP, -, hRS, hIDP, -, -, -, hSA, -⟩ := h.pre
  let rs := (off (rspOf c.m0) 8, 8) :: (c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb ++
    tableRegions transformTables ++ trInl c.sc)
  have mI : r ∈ trInl c.sc := mem_ro hr
  have hrs : r ∈ rs := List.mem_cons_of_mem _ (List.mem_append_right _ mI)
  have hreg := hR.1 r hrs
  have hIDr : (c.itA, 1) ∈ trInl c.sc :=
    List.mem_append_left _ List.mem_cons_self
  have hIt := (hR.1 _ (List.mem_cons_of_mem _ (List.mem_append_right _ hIDr))).1
  have hnw : NoWrap (rspOf c.m0 - BitVec.ofNat 64 c.S) (c.S + 8) := by
    have := hRt.1.2.1
    have := hRt.1.1
    have := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf c.m0) (n := c.S) hRt.1.1
    unfold NoWrap
    omega
  have mW : (c.a.w, 8 * (c.a.windowRows * c.a.numNtts)) ∈ c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb ++
      tableRegions transformTables :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      List.mem_cons_self)))
  have hW := (hR.1 _ (List.mem_cons_of_mem _ (List.mem_append_left _ mW))).1
  have hapW := (List.pairwise_append.mp (List.pairwise_cons.mp hR.2).2).2.2 _ mW _ mI
  have hpI : (trInl c.sc).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 :=
    (List.pairwise_append.mp (List.pairwise_cons.mp hR.2).2).2.1
  have hapI : Apart c.itA 1 r.1 r.2 := (List.pairwise_cons.mp hpI).1 r hr
  have hmap : (c.m0.dmem.get? q).isSome := by
    have hmr : Mapped c.m0.dmem r.1 r.2 := by
      rcases List.mem_append.mp hr with hr | hr
      · exact (hIDP.1 r hr).1
      · exact (hRS r (List.mem_append_right _ hr)).1
    obtain ⟨i, hi, rfl⟩ := inRange_off hin
    exact hmr i hi
  obtain ⟨i, hi, rfl⟩ := inRange_off hin
  refine ⟨⟨hreg.2.1 i hi, hmap, fun hs ↦ hSP _ hs ⟨r, hrs, hin⟩,
    fun hd ↦ (hSA.2.2.2 _ hd).2.2.2 ⟨_, List.mem_append_right _ hrs, hin⟩,
    fun hs ↦ not_both_of_apart hreg.1.2 hreg.1.1 hnw hin hs, fun he ↦ ?_⟩,
    fun hw ↦ not_both_of_apart hapW hW.1 hreg.1.1 hw hin⟩
  refine not_both_of_apart hapI hIt.1 hreg.1.1 ?_ hin
  rw [← he]
  unfold InRange
  simp

/-- **What the runtime could change since the entry**: a byte the runtime could change at `d0`, after the
dispatches so far, it could at the entry. -/
theorem Call.DoneAt.rtMem {bs : List Nat} {σc : RtState} {lines : Nat → BitVec 64 × Nat} {d0 : MachineData}
    (hd : c.DoneAt bs σc lines d0) {q : BitVec 64} (hq : RtMem σc c.T lines d0.dmem q) :
    RtMem c.σ c.T c.sc.lines c.m0.dmem q := by
  obtain ⟨-, hD, -, -, hK⟩ := hd
  rcases hq with h1 | h1 | ⟨i, hi, h1⟩
  · rcases hD.2.2.2.2.2.2 q h1 with h2 | h2 | ⟨r, hr, hin⟩
    · exact .inl h2
    · exact .inr (.inl h2)
    · have hr' : r ∈ c.sc.blocks c.T := by simpa using hr
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr'
      exact .inr (.inr ⟨i, List.mem_range.mp hi, hin⟩)
  · exact .inr (.inl (isNone_of_kept hK h1))
  · rcases hD.2.2.2.2.1 i hi q h1 with h2 | ⟨_, hr, _⟩
    · exact h2
    · exact absurd hr List.not_mem_nil

/-- A safe byte is none the runtime could change after the dispatches so far. -/
theorem Call.ArgSafe.not_rtMem {q : BitVec 64} (hs : c.ArgSafe q) {bs : List Nat} {σc : RtState}
    {lines : Nat → BitVec 64 × Nat} {d0 : MachineData} (hd : c.DoneAt bs σc lines d0) :
    ¬ RtMem σc c.T lines d0.dmem q := fun hq ↦ by
  rcases hd.rtMem hq with h1 | h1 | ⟨i, hi, h1⟩
  · exact hs.own h1
  · exact not_isNone_of_isSome hs.mapped h1
  · exact hs.scr ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
      List.mem_cons_of_mem _ List.mem_cons_self⟩, h1⟩

omit [Kraken.Labels] in
/-- A byte `0`: a one-byte word `0`. -/
theorem wordAt_one_of_get {d : DataMem} {a : BitVec 64} (h : d.get? a = some 0) : WordAt d a 1 0 := by
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · obtain rfl : i = 0 := by omega
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, h]
    rfl
  · simp only [wordOf, List.range_one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, h]
    rfl

omit [Kraken.Labels] in
/-- The window's rows in memory that agrees on the window's words. -/
theorem Call.WinAt.congr {f : Nat → Nat → K} {d d' : DataMem} (hw : c.WinAt f d)
    (hag : ∀ q, InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q → d'.get? q = d.get? q) : c.WinAt f d' :=
  fun r hr l hl i hi ↦ by
    have hi8 : i < 8 := by simpa [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes] using hi
    rw [hag _ (win_byte (c := c) hr hl hi8)]
    exact hw r hr l hl i hi

/-- The message and the read-only regions in memory that agrees on the message's words and on the safe bytes off
the window's words and the source. -/
theorem Call.MsgAt.congr {d d' : DataMem} (hm : c.MsgAt d)
    (hag : ∀ q, InRange c.a.msgPtr (8 * c.a.msg.length) q → d'.get? q = d.get? q)
    (hagT : ∀ q, c.ArgSafe q → ¬ InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q → ¬ InRange c.a.src 32 q →
      d'.get? q = d.get? q) : c.MsgAt d' :=
  ⟨⟨hm.1.1, fun i hi ↦ by
    rw [hag _ (ProverAsm.Commit.X64.inRange_add _
      (by rwa [ProverAsm.Commit.X64.Twiddle.length_flatMap_toBytes] at hi))]
    exact hm.1.2 i hi⟩, hm.2.congr hagT⟩

end

section
variable [Host] {c : Call} {K : DispSite} {k : Nat} {kc : DispCtx} {σc σ' : RtState}
  {lines lines' : Nat → BitVec 64 × Nat} {Bf : BitVec 64 → Prop}
  {Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) → MachineData → MachineData → Prop}
  {d0 m m' : MachineData} {st : MachineData}

/-- **A safe byte across a dispatch the kit runs**: none of the publication's or the join's bytes (`PubSet`), and
none the call may change but the output's. -/
theorem Call.ArgSafe.kit {q : BitVec 64} (hs : c.ArgSafe q) {bs : List Nat}
    (hkc : c.KitCtx kc) (hd : c.DoneAt bs σc lines d0) (hI : HeadInv K kc σc lines d0)
    (hStk : c.KitStk K kc d0) (hk1 : Kept d0.dmem m.dmem) :
    ¬ PubSet K kc d0 q ∧ ¬ (InRange kc.base 16 q ∨ InRange kc.lo (kc.S - 8) q ∨
      (2 ≤ kc.X.T ∧ InRange kc.X.p poolBytes q) ∨ RtMem σc kc.X.T lines m.dmem q) := by
  obtain ⟨-, hT, hp, hwp, hit, hcell, -, -⟩ := hkc
  have hf := hI.fr
  have hD := hd.choose_spec.1
  have nstk : ¬ K.Stk kc q := fun h' ↦ hs.stk (hStk.ret h')
  have npm : ¬ PoolMem kc.X.p kc.X.wp kc.X.T d0.dmem q := fun hpm ↦ by
    rw [hp, hwp, hT] at hpm
    exact hs.reads (.inl (hD.2.2.2.1 q hpm))
  have nrt : ¬ RtMem σc c.T lines d0.dmem q := hs.not_rtMem hd
  refine ⟨?_, ?_⟩
  · rintro (h1 | h1 | ⟨-, h1⟩ | h1)
    · exact hs.it (by rw [h1, hit])
    · exact nstk (hf.frame_stk h1)
    · exact npm h1
    · exact nstk (hf.out_stack h1).1
  · rintro (h1 | h1 | ⟨-, h1⟩ | h1)
    · exact nstk (hf.frame_stk (by have := hf.f16; unfold InRange at h1 ⊢; omega))
    · exact nstk (hf.out_stack h1).1
    · exact npm (.inl h1)
    · rw [hT] at h1
      rcases h1 with h1 | h1 | h1
      · exact nrt (.inl h1)
      · exact nrt (.inr (.inl (isNone_of_kept hk1 h1)))
      · exact nrt (.inr (.inr h1))

/-- **Across the transpose's dispatch**: from the head, between two dispatches with the window holding `f` and
the message in memory, to the end of a dispatch of the job whose claims are the closure's on `transform`'s
captures (`JobVal` of `tlmEff`, its output the window's words and worker `0`'s `SCRATCH` cell): between two
dispatches, the window holding the model's transpose, the message kept. -/
theorem Call.tp_out (h : Pre c) (hrl : c.plan.readsLanes = false) {tc : TCapture} (hc : c.TpCap tc)
    {f : Buf} {H : DataMem → List (BitVec 64 × Nat)} {Keep : Prop} {stt : MachineState}
    (hkc : c.KitCtx kc) (hd : c.DoneAt [] σc lines d0) (hJH : c.HeapAt σc lines d0)
    (hw : c.WinAt f d0.dmem) (hm : c.MsgAt d0.dmem) (hro : c.RoAt d0.dmem) (hI : HeadInv K kc σc lines d0)
    (hA : AtDoneK K k kc σc lines (tlmBf tc (c.sc.tbs 0) c.sc.off)
      (JobVal c.T tc.tiles (tlmEff tc) (CellSame (c.sc.tbs 0) c.sc.off) (tlmBf tc (c.sc.tbs 0) c.sc.off)
        (fun _ ↦ False) c.sc.tbs c.sc.off H Keep) d0 σ' lines' stt)
    (hKeep : Keep) (hStk : c.KitStk K kc d0) (hT : 0 < c.T) :
    c.Mid (c.s1 f).2 stt.data ∧ c.MsgAt stt.data.dmem := by
  have hle := h.msgRows_le
  have hrows : c.a.numNtts * c.msgRows ≤ c.a.windowRows * c.a.numNtts := by
    rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ hle
  -- the output is in the window
  have outWin : ∀ q, InRange tc.out (8 * tc.outLen) q → InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q := by
    intro q hq
    rw [hc.out, hc.outLen] at hq
    unfold InRange at hq ⊢
    omega
  obtain ⟨hD', hH'⟩ := Call.DoneAt.tp h hkc hd hJH hI hA hKeep hStk
    (fun q hq ↦ .inr (.inl (outWin q hq))) rfl hT
  obtain ⟨m, m', hv, -, hE⟩ := hA.eff
  obtain ⟨⟨cs, e, ht, hsame, hval⟩, -, -⟩ := hv
  have hTk : kc.X.T = c.T := hkc.2.1
  -- a safe byte: none of the publication's or the join's, none the call changes but the output's
  have kept : ∀ q, c.ArgSafe q → stt.data.dmem.get? q = m'.dmem.get? q ∧ m.dmem.get? q = d0.dmem.get? q :=
    fun q hs ↦ ⟨hE.s3 q (hs.kit hkc hd hI hStk hE.k1).1, hE.s1 q (hs.kit hkc hd hI hStk hE.k1).1⟩
  have notCell : ∀ q, c.ArgSafe q → ¬ ScratchCellByte (c.sc.tbs 0) c.sc.off q := fun q hs hcl ↦
    hs.scr ⟨_, List.mem_flatMap.mpr ⟨0, List.mem_range.mpr hT, List.mem_cons_self⟩, hcl⟩
  have offBf : ∀ q, c.ArgSafe q → ¬ tlmBf tc (c.sc.tbs 0) c.sc.off q → m'.dmem.get? q = m.dmem.get? q := by
    intro q hs hb
    refine hE.s2 q fun h1 ↦ ?_
    rcases h1 with h1 | h1 | h1 | h1 | h1
    · exact (hs.kit hkc hd hI hStk hE.k1).2 (.inl h1)
    · exact (hs.kit hkc hd hI hStk hE.k1).2 (.inr (.inl h1))
    · exact (hs.kit hkc hd hI hStk hE.k1).2 (.inr (.inr (.inl h1)))
    · exact hb h1
    · exact (hs.kit hkc hd hI hStk hE.k1).2 (.inr (.inr (.inr h1)))
  have winSafe : ∀ q, InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q → c.ArgSafe q :=
    fun q hq ↦ h.argSafe (.inl hq)
  have msgSafe : ∀ q, InRange c.a.msgPtr (8 * c.a.msg.length) q → c.ArgSafe q :=
    fun q hq ↦ h.argSafe (.inr hq)
  -- the window and the message at the call's entry
  have hwm : c.WinAt f m.dmem := hw.congr fun q hq ↦ (kept q (winSafe q hq)).2
  have hmm : c.MsgAt m.dmem := hm.congr (fun q hq ↦ (kept q (msgSafe q hq)).2) fun q hs _ _ ↦ (kept q hs).2
  -- the output's bytes: the claims'
  have hout : ∀ q, InRange tc.out (8 * tc.outLen) q →
      stt.data.dmem.get? q = (runClaims (tlmEff tc) cs m.dmem).get? q := by
    intro q hq
    have hs := winSafe q (outWin q hq)
    rw [(kept q hs).1, hval q (.inl hq) id (fun hr ↦ (hs.kit hkc hd hI hStk hE.k1).2 (.inr (.inr (.inr
      (hTk ▸ hr))))), hsame q (notCell q hs)]
  -- the window's other bytes: kept
  have hrest : ∀ q, InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q → ¬ InRange tc.out (8 * tc.outLen) q →
      stt.data.dmem.get? q = m.dmem.get? q := by
    intro q hq ho
    have hs := winSafe q hq
    rw [(kept q hs).1, offBf q hs fun hb ↦ hb.elim ho (notCell q hs)]
  refine ⟨⟨σ', lines', hD', hH', ?_, Call.winAt_transpose h hrl hc hwm hmm ht hout hrest, fun q hq ↦ ?_⟩, ?_⟩
  · refine wordAt_one_of_get ?_
    show stt.data.dmem.get? (c.sc.tbs 0 + addrOf inTaskDtpoffLabel) = some 0
    rw [← hkc.2.2.2.2.1]
    exact hE.it
  · obtain ⟨hs, hnw⟩ := h.argSafe_ro hq
    rw [(kept q hs).1, offBf q hs fun hb ↦ hb.elim (fun ho ↦ hnw (outWin q ho)) (notCell q hs), (kept q hs).2]
    exact hro q hq
  · refine hm.congr (fun q hq ↦ ?_) fun q hs hw _ ↦ ?_
    · have hs := msgSafe q hq
      rw [(kept q hs).1, offBf q hs fun hb ↦ hb.elim (fun ho ↦ h.msg_win hq (outWin q ho)) (notCell q hs),
        (kept q hs).2]
    · rw [(kept q hs).1, offBf q hs fun hb ↦ hb.elim (fun ho ↦ hw (outWin q ho)) (notCell q hs), (kept q hs).2]

end

end

end ProverX64V3Clmul.Ntt.Transform
