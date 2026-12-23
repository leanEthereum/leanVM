module

public import NativeRustcVmX64.Whir.NextLevel.Head
public import Bridge.NativeRustcVmX64.Code.Vm.SampleQueries.Names
public import NativeRustcVm.Whir.Buf

namespace NativeRustcVmX64.Whir.Levels.NL

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Whir
open NativeRustcVmX64.Transcript NativeRustcVmX64.Whir NativeRustcVmX64.Whir.Levels
open NativeRustcVmX64.Vm.NextLevel LeanVM.Parameters
open NativeRustcVm (EWAt BufEWAt BufWordsAt)

section
variable [Host] {a : NativeRustcVm.Region} {s : TState} {level : Whir.Level} {w : WhirStateW}
  {m : MachineData} {alphas : Array EW} {k : Nat}

omit [Host] in
private theorem keep_point {d d' : MachineData} {ood : Array EW}
    {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hp : BufEWAt d.dmem (pointRegion m w) stackCap ood.toList)
    (hr : ∀ q, InRange (pendingAddr m w) gluedBytes q → InRange (pointRegion m w) 728 q → ¬ R q) :
    BufEWAt d'.dmem (pointRegion m w) stackCap ood.toList := by
  apply NativeRustcVm.Layout.BufEWAt.of_same hp (n := 728) ?_ (by native_decide)
  intro j hj
  apply hs _
  apply hr
  · change InRange (pendingAddr m w) gluedBytes (off (pointRegion m w) j)
    rw [off_off]
    exact inRange_off_self (by unfold gluedBytes; omega) (by native_decide)
  · exact inRange_off_self hj (by native_decide)

private theorem point_frame (c : PrefixInput a s level w m) {q : BitVec 64} {L : Nat} (hL : L ≤ 256)
    (hp : InRange (pendingAddr m w) gluedBytes q) : ¬ InRange (prefixFrame m) L q := by
  intro hf
  have ctx := c.context
  exact ctx.ofr _ (.inl hp) (Transcript.inRange_mono hf (by omega))

private theorem point_stack (c : PrefixInput a s level w m) {q : BitVec 64}
    (hp : InRange (pendingAddr m w) gluedBytes q) : ¬ InRange (stackBelow m nextLevelStack) nextLevelStack q :=
  fun hs ↦ not_inRange_of_apart c.workOut.2.2.2.2.1 c.workOut.2.1 (noWrap_stackBelow c.stack)
    (c.pending_range hp) (Transcript.inRange_mono hs (by omega))

private theorem point_t (c : PrefixInput a s level w m) {q : BitVec 64}
    (hp : InRange (pendingAddr m w) gluedBytes q) : ¬ InRange (reg m .rdi) tstateBytes q :=
  not_inRange_of_apart c.workOut.2.2.1 c.workOut.2.1 c.ts.footprint.1.2 (c.pending_range hp)

private theorem nlCallBlock (c : PrefixInput a s level w m) (hp : Placed code k)
    {b : List Directive} {j : Nat} (hb : b.IsInfixAt code j) (hne : b ≠ []) {S : SState} {l : Label}
    (hx : exec b body = some (S, .call l)) (hmid : MidOk 256 0 slots S = true)
    {L : Nat} (hL : L ≤ 256) (hmem : ∀ x ∈ S.mem, x.r = 0 ∧ x.off + x.n ≤ L) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + j)) (hf : PrefixBody m w st.data)
    {t : TState} (ht : TStateAt st.data.dmem (reg m .rdi) a t) {R : MachineState → Prop}
    (cont : ∀ st', Match (envNL m st.data [] (Host.addrOf (k + j + b.length)).toBitVec) S st'.data →
      (st'.pc = Labels.label l ∧ retOf st'.data = Host.addrOf (k + j + b.length)) →
      PrefixCall m w a t st'.data → SameOutside st.data.dmem st'.data.dmem (InRange (prefixFrame m) L) →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hwf := c.wf (ret := (Host.addrOf (k + j + b.length)).toBitVec) hf.fr.kept
  refine exec_at (infix_of hb hne hp) hx hwf (fun _ _ ↦ rfl) hpc (nlMatch hf) fun d hm hpc' ↦ ?_
  have ctx := c.context
  have hs : SameOutside st.data.dmem d.data.dmem (InRange (prefixFrame m) L) :=
    sameOutside_low hwf hm (r := 0) rfl (by omega) hmem
  have hc : PrefixCall m w a t d.data := ⟨Frame.of_blockA hf.fr hwf hm hmid nlSlots,
    fun p hp ↦ by rw [hs p fun h ↦ hp (.inr (ctx.frame_stack (Transcript.inRange_mono h hL)))]; exact hf.same p hp,
    ctx.ts_frame (hm.kept hwf) (by omega) hs ht⟩
  exact cont d hm hpc' hc hs

private theorem nlTag {d : MachineData} {x : UInt64} (hx : x = 0 ∨ x = 1)
    (h : NativeRustcVm.WordAt d.dmem (atF m 16) x) :
    (SBool.cmp .eq .W32 (.load 0 16 4) (.lit 1)).not.eval (envNL m d) = (x != 1) := by
  have hl := load4_of_tag (env := envNL m d) (r := 0) (o := 16) hx h
  simp only [SBool.eval, Sym.eval, hl]
  rcases hx with rfl | rfl <;> native_decide

omit [Host] in
private theorem localEW_keep {d d' : MachineData} {v : EW}
    {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R) (hv : EWAt d.dmem (atF m 88) v)
    (h : ∀ q, InRange (prefixFrame m) 256 q → InRange (atF m 88) 24 q → ¬ R q) :
    EWAt d'.dmem (atF m 88) v := by
  apply NativeRustcVm.Layout.EWAt.of_same hv (n := 24) ?_ le_rfl
  intro i hi
  apply hs _
  apply h
  · change InRange (prefixFrame m) 256 (off (atF m 88) i)
    rw [off_off]
    exact inRange_off_self (by omega) (by native_decide)
  · exact inRange_off_self hi (by native_decide)

private theorem localEW_store {d d' : MachineData} {v : EW} {ret : BitVec 64}
    (hm : Match (envNL m d [] ret) (after b7 body) d') (hv : EWAt d.dmem (atF m 24) v) :
    EWAt d'.dmem (atF m 88) v := by
  have hl := GlueLevel.loads (env := envNL m d [] ret) (r := 0) (o := 24) hv
  have hw {o i} (hb : o + 8 ≤ 288)
      (hwrite : ∀ j < 8, findWrite 0 (o + j) (after b7 body).mem = some (.load 0 i 8, j)) :=
    wordAt_write hm (r := 0) (o := o) (v := .load 0 i 8) rfl hb hwrite
  have hw0 := hw (o := 88) (i := 24) (by native_decide) (by native_decide)
  have hw1 := hw (o := 96) (i := 32) (by native_decide) (by native_decide)
  have hw2 := hw (o := 104) (i := 40) (by native_decide) (by native_decide)
  simp only [Sym.eval, hl.1, hl.2.1, hl.2.2, UInt64.ofBitVec_toBitVec] at hw0 hw1 hw2
  refine NativeRustcVm.ewAt_iff.mpr ⟨hw0, ?_, ?_⟩
  · change NativeRustcVm.WordAt d'.dmem (off (atF m 88) 8) v.c1
    rw [off_off]; exact hw1
  · change NativeRustcVm.WordAt d'.dmem (off (atF m 88) 16) v.c2
    rw [off_off]; exact hw2

private theorem value_no_return_write (c : PrefixInput a s level w m) {q : BitVec 64}
    (hv : InRange (atF m 88) 24 q) : ¬ InRange (prefixFrame m) 8 q := by
  have hN : (prefixFrame m).toNat + 264 ≤ 2 ^ 64 := c.context.fnw
  have hs : (atF m 88).toNat = (prefixFrame m).toNat + 88 := toNat_off (by omega)
  have ha : NativeRustcVm.Apart (atF m 88) 24 (prefixFrame m) 8 := by
    right
    rw [hs]; omega
  exact not_inRange_of_apart ha (NativeRustcVm.NoWrap.sub c.context.fnw (by decide : 88 + 24 ≤ 264))
    (NativeRustcVm.NoWrap.mono c.context.fnw (by decide : 8 ≤ 264)) hv

/-- Read the optional OOD value, copy all three limbs, then check the single query grind. -/
private theorem scalarGrind (hp : Placed code k) (c : PrefixInput a s level w m)
    (hrs : ∀ a s, Spec (Labels.label NativeRustcVmX64.Vm.TStateReadScalar.entryLabel)
      (ReadScalarPre a s) (ReadScalarPost a s))
    (hgr : ∀ a s, Spec (Labels.label NativeRustcVmX64.Vm.TStateGrind.entryLabel)
      (GrindPre a s) (GrindPost a s))
    {st : MachineState} {ood : Array EW} {t : TState} (hpc : st.pc = Host.addrOf (k + b5Offset))
    (hb : PrefixBody m w st.data) (hr : PrefixRegs m st.data) (hpend : reg st.data .r14 = pendingAddr m w)
    (hpoint : BufEWAt st.data.dmem (pointRegion m w) stackCap ood.toList)
    (ht : TStateAt st.data.dmem (reg m .rdi) a t) (ho : OpenOk a t)
    (hmodel : prefixRun m s level w alphas = (readScalar.run t).bind fun (v, s₃) ↦
      (nlGrind.run s₃).bind fun (_, s₄) ↦ beforeQueries m level w alphas ood v s₄)
    {R : MachineState → Prop} (reject : ∀ st, PrefixGoal a s level w alphas m st → R st)
    (cont : ∀ st v u, st.pc = Host.addrOf (k + b9Offset) → PrefixBody m w st.data →
      PrefixRegs m st.data → reg st.data .r14 = pendingAddr m w →
      BufEWAt st.data.dmem (pointRegion m w) stackCap ood.toList → EWAt st.data.dmem (atF m 88) v →
      TStateAt st.data.dmem (reg m .rdi) a u → OpenOk a u →
      prefixRun m s level w alphas = beforeQueries m level w alphas ood v u →
      Eventually (step1 Host.exe) R st) : Eventually (step1 Host.exe) R st := by
  refine nlCallBlock c hp b5_in_code (by native_decide) run_b5 (by native_decide)
    (L := 8) (by native_decide) (by native_decide) hpc hb ht fun p hm hpc₁ hf hs ↦ ?_
  have hm' : Match _ (after b5 body) p.data := after_eq run_b5 ▸ hm
  have hrsi : reg p.data .rsi = reg m .rdi := (hm'.regs _ (.reg .r15) (by native_decide)).trans hr.transcript
  have hrdi : reg p.data .rdi = atF m 16 := hm'.regs _ (.ptr 0 16) (by native_decide)
  have hpr : ∀ r, calleeSaved r = true → reg p.data r = reg st.data r := by
    intro r hk
    exact hm.regs _ (.reg r) (by cases r <;> first | contradiction | rfl)
  have hp₁ := keep_point hs hpoint (fun q hp _ ↦ point_frame c (by native_decide) hp)
  have ctx := c.context
  refine AtCall.readScalar ctx (hrs a) hf nlSlots (by native_decide) (ob := 16) (by native_decide) (by native_decide) (by native_decide)
    hrdi hrsi hpc₁ fun q hpc₂ hq hopt hnext hqr hsame ↦ ?_
  have hp₂ := keep_point hsame hp₁ fun r hp _ hh ↦ by
    rcases hh with ⟨hS, _⟩ | hF | hT
    · exact point_stack c hp hS
    · exact point_frame c le_rfl hp (Transcript.inRange_of_off (NativeRustcVm.NoWrap.mono ctx.fnw (by omega)) (by native_decide) hF)
    · exact point_t c hp hT
  have hpc6 : q.pc = Host.addrOf (k + b6Offset) := by rwa [Nat.add_assoc, b5_next] at hpc₂
  refine nlQuiet c hp b6_in_code (by native_decide) run_b6 (by intro l hh; cases hh)
    (by native_decide) (by native_decide) hpc6 hq fun r hmr pc6 hb6 hd6 ↦ ?_
  have hrr : ∀ r', calleeSaved r' = true → reg r.data r' = reg q.data r' := by
    intro r' hk
    exact hmr.regs _ (.reg r') (by cases r' <;> first | contradiction | rfl)
  change r.pc = (if (SBool.cmp .eq .W32 (.load 0 16 4) (.lit 1)).not.eval (envNL m q.data)
    then Labels.label label_12 else Host.addrOf (k + b6Offset + b6.length)) at pc6
  rcases hres : readScalar.run t with _ | ⟨v, t₃⟩
  · have htag : NativeRustcVm.WordAt q.data.dmem (atF m 16) 0 := by rwa [hres] at hopt
    rw [nlTag (.inl rfl) htag] at pc6
    exact Eventually.mono (prefixReject hp c pc6 hb6 (by rw [hmodel, hres]; rfl)) reject
  · have htag : NativeRustcVm.WordAt q.data.dmem (atF m 16) 1 ∧ EWAt q.data.dmem (atF m 24) v := by
      simpa only [hres, Option.map_some, OptEWAt, off_off] using hopt
    rw [nlTag (.inr rfl) htag.1] at pc6
    have hpc7 : r.pc = Host.addrOf (k + b7Offset) := by
      simpa only [show ((1 : UInt64) != 1) = false by native_decide, Bool.false_eq_true, ↓reduceIte,
        Nat.add_assoc, b6_next] using pc6
    have hr6 := ((hr.keep hpr).keep hqr).keep hrr
    have hp6 : reg r.data .r14 = pendingAddr m w := (hrr _ rfl).trans ((hqr _ rfl).trans ((hpr _ rfl).trans hpend))
    refine nlCallBlock c hp b7_in_code (by native_decide) run_b7 (by native_decide)
      (L := 112) (by native_decide) (by native_decide) hpc7 hb6 (hd6 ▸ hnext v t₃ hres) fun g hg pc7 hf7 hs7 ↦ ?_
    have hg' : Match _ (after b7 body) g.data := after_eq run_b7 ▸ hg
    have hv := localEW_store hg' (hd6 ▸ htag.2)
    have hp7 := keep_point hs7 (hd6 ▸ hp₂) (fun q hp _ ↦ point_frame c (by native_decide) hp)
    have hi : reg g.data .rdi = reg m .rdi := (hg'.regs _ (.reg .r15) (by native_decide)).trans hr6.transcript
    have hrg : ∀ r', calleeSaved r' = true → reg g.data r' = reg r.data r' := by
      intro r' hk
      exact hg.regs _ (.reg r') (by cases r' <;> first | contradiction | rfl)
    refine AtCall.grind ctx (hgr a) hf7 nlSlots (by native_decide) hi pc7 fun e pce he hal hnext' hre hsame' ↦ ?_
    have hp8 := keep_point hsame' hp7 fun q hp _ hh ↦
      hh.elim (fun h ↦ point_stack c hp h.1) (point_t c hp)
    have hv8 := localEW_keep hsame' hv fun q hf _ hh ↦ hh.elim
      (fun hh ↦ hh.2 (Transcript.inRange_mono hf (by native_decide)))
      (fun hh ↦ ctx.ofr q (.inr hh) (Transcript.inRange_mono hf (by native_decide)))
    have hpc8 : e.pc = Host.addrOf (k + b8Offset) := by rwa [Nat.add_assoc, b7_next] at pce
    refine nlQuiet c hp b8_in_code (by native_decide) run_b8 (by intro l hh; cases hh)
      (by native_decide) (by native_decide) hpc8 he fun f hf pc8 hb8 hd8 ↦ ?_
    change f.pc = (if zeroAL.eval (envNL m e.data) then Labels.label label_12
      else Host.addrOf (k + b8Offset + b8.length)) at pc8
    rw [zeroAL_eval hal] at pc8
    rcases hsuc : nlGrind.run t₃ with _ | ⟨⟨⟩, t₄⟩
    · simp [hsuc] at pc8
      exact Eventually.mono (prefixReject hp c pc8 hb8 (by rw [hmodel, hres]; simp [hsuc])) reject
    · simp [hsuc, Nat.add_assoc, b8_next] at pc8
      have hrf : ∀ r', calleeSaved r' = true → reg f.data r' = reg e.data r' := by
        intro r' hk
        exact hf.regs _ (.reg r') (by cases r' <;> first | contradiction | rfl)
      exact cont f v t₄ pc8 hb8 (((hr6.keep hrg).keep hre).keep hrf)
        ((hrf _ rfl).trans ((hre _ rfl).trans ((hrg _ rfl).trans hp6))) (hd8 ▸ hp8) (hd8 ▸ hv8)
        (hd8 ▸ hnext' () t₄ hsuc)
        (prefixOpenKeep (NativeVm.Math.KeepsRoots.grind _) hsuc (prefixOpenKeep NativeVm.Math.KeepsRoots.readScalar hres ho))
        (by rw [hmodel, hres]; simp [hsuc])

end
end NativeRustcVmX64.Whir.Levels.NL

namespace NativeRustcVmX64.Whir.Levels.NL

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Whir
open NativeRustcVmX64.Transcript NativeRustcVmX64.Whir NativeRustcVmX64.Whir.Levels
open NativeRustcVmX64.Vm.NextLevel LeanVM.Parameters
open NativeRustcVm (EWAt BufEWAt BufWordsAt)

section
variable [Host] {a : NativeRustcVm.Region} {s : TState} {level : Whir.Level} {w : WhirStateW}
  {m : MachineData} {alphas : Array EW} {k : Nat}

private theorem query_range (c : PrefixInput a s level w m) {q : BitVec 64}
    (h : InRange (queryRegion m w) queryBufBytes q) : InRange (pendingAddr m w) gluedBytes q :=
  Transcript.inRange_of_off (NativeRustcVm.NoWrap.sub c.workOut.2.1 c.pending_bound) (by native_decide) h

private theorem point_query_apart (c : PrefixInput a s level w m) :
    NativeRustcVm.Apart (pointRegion m w) 728 (queryRegion m w) queryBufBytes := by
  have hno : (pendingAddr m w).toNat + gluedBytes ≤ 2 ^ 64 :=
    NativeRustcVm.NoWrap.sub c.workOut.2.1 c.pending_bound
  left
  change (off (pendingAddr m w) 32).toNat + 728 ≤ (off (pendingAddr m w) 760).toNat
  rw [show (off (pendingAddr m w) 32).toNat = (pendingAddr m w).toNat + 32 from
      toNat_off (by unfold gluedBytes at hno; omega),
    show (off (pendingAddr m w) 760).toNat = (pendingAddr m w).toNat + 760 from
      toNat_off (by unfold gluedBytes at hno; omega)]

private theorem keep_query (c : PrefixInput a s level w m) {d d' : MachineData} {qs : Array UInt64}
    {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hq : BufWordsAt d.dmem (queryRegion m w) queryCap qs.toList)
    (hr : ∀ q, InRange (pendingAddr m w) gluedBytes q → ¬ R q) :
    BufWordsAt d'.dmem (queryRegion m w) queryCap qs.toList :=
  NativeRustcVm.BufWordsAt.of_sameOutside hq hs (fun q hp hq ↦ hr _ (query_range c hq) hp)
    (NativeRustcVm.NoWrap.sub (NativeRustcVm.NoWrap.sub c.workOut.2.1 c.pending_bound) (by native_decide))

private theorem queryPre (c : PrefixInput a s level w m) {t : TState} {d : MachineData}
    (hc : PrefixCall m w a t d) (ht : reg d .rdi = reg m .rdi) (hq : reg d .rcx = queryRegion m w)
    (hn : (reg d .rdx).toNat = level.queries) : SampleQueriesPre a t d := by
  let o := gluedOff + 8 + gluedBytes * w.glued.size + 760
  have ho : o + queryBufBytes ≤ whirBytes := by
    have h := c.pending_bound
    have he : 760 + queryBufBytes ≤ gluedBytes := by native_decide
    unfold o
    omega
  have hqOff : queryRegion m w = off (stackArg m 2) o := off_off _ _ _
  have ctx := c.context
  have hle : 256 + sampleQueriesStack ≤ nextLevelStack := by native_decide
  have hr := c.whir.2.2.1
  have rout := c.output.2
  have hOut : OutOk d (reg m .rdi) a (queryRegion m w) queryBufBytes sampleQueriesStack := by
    rw [hqOff]
    exact c.outputSub hc.fr hle (by
      have hb := c.pending_bound; unfold o gluedBytes at *; omega) ho
  unfold SampleQueriesPre
  rw [ht, hq, hn]
  refine ⟨⟨ctx.stackOk hc.fr.kept hc.sp hle, ctx.rcAt hc.same hc.sp hle, ?_,
    ctx.tstateOk hc.sp hle, c.whir.2.2.2.2⟩, hc.ts, c.count, ⟨hOut, ?_⟩, ?_⟩
  · intro item
    refine ⟨NativeRustcVm.BytesAt.of_sameOutside (hr.bytesAt item) hc.same (fun i hi hp ↦ ?_),
      hr.noWrap item, Transcript.apart_callee (hr.apart item) hc.sp c.stack.1 hle⟩
    have hn' := hr.noWrap item
    have hR : InRange (rodataAddr item) item.bytes.length (rodataAddr item + BitVec.ofNat 64 i) :=
      inRange_off_self hi (by unfold NativeRustcVm.NoWrap at hn'; omega)
    rcases hp with (hw | hT) | hf
    · exact not_inRange_of_apart (rout item) c.workOut.2.1 (hr.noWrap item) (c.pending_range hw) hR
    · exact not_inRange_of_apart (c.whir.2.2.2.2 item) ctx.fp.1.2 (hr.noWrap item) hT hR
    · exact not_inRange_of_apart (hr.apart item) (hr.noWrap item) (noWrap_stackBelow c.stack) hR
        (Transcript.inRange_mono hf (by omega))
  · intro item
    have hno : (stackArg m 2).toNat + whirBytes ≤ 2 ^ 64 := c.workOut.2.1
    have hoa : (off (stackArg m 2) o).toNat = (stackArg m 2).toNat + o := toNat_off (by
      have h := c.pending_bound; unfold o gluedBytes at *; omega)
    rw [hqOff]
    exact (NativeRustcVm.Apart.mono_right (rout item).symm (by omega) (by omega)).symm
  · apply c.gotSub hc.sp hle hc.same
    intro ar har
    rcases List.mem_append.mp har with ha | ha
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · exact ⟨_, by simp, le_rfl, le_rfl⟩
      · exact ⟨_, by simp, le_rfl, le_rfl⟩
      · have hno : (stackArg m 2).toNat + whirBytes ≤ 2 ^ 64 := c.workOut.2.1
        have hoa : (off (stackArg m 2) o).toNat = (stackArg m 2).toNat + o := toNat_off (by
          have h := c.pending_bound; unfold o gluedBytes at *; omega)
        refine ⟨(stackArg m 2, whirBytes), by simp, ?_, ?_⟩
        · change (stackArg m 2).toNat ≤ (off (pendingAddr m w) 760).toNat
          rw [off_off, hoa]; exact Nat.le_add_right _ _
        · change (off (pendingAddr m w) 760).toNat + queryBufBytes ≤ (stackArg m 2).toNat + whirBytes
          rw [off_off, hoa, Nat.add_assoc]
          exact Nat.add_le_add_left ho _
    · exact ⟨ar, List.mem_append_right _ ha, le_rfl, le_rfl⟩

private theorem squeezePrefix (hp : Placed code k) (c : PrefixInput a s level w m)
    (hsq : ∀ sp, Spec (Labels.label NativeRustcVmX64.Vm.SpongeWSqueeze.entryLabel)
      (SqueezePre sp) (SqueezePost sp))
    {st : MachineState} {ood : Array EW} {v : EW} {qs : Array UInt64} {t : TState}
    (hpc : st.pc = Host.addrOf (k + b11Offset)) (hb : PrefixBody m w st.data)
    (hi : reg st.data .rbx = reg m .rsi) (htreg : reg st.data .r15 = reg m .rdi)
    (hpend : reg st.data .r14 = pendingAddr m w)
    (hpoint : BufEWAt st.data.dmem (pointRegion m w) stackCap ood.toList)
    (hquery : BufWordsAt st.data.dmem (queryRegion m w) queryCap qs.toList)
    (hv : EWAt st.data.dmem (atF m 88) v) (ht : TStateAt st.data.dmem (reg m .rdi) a t)
    (ho : OpenOk a t)
    (hmodel : prefixRun m s level w alphas =
      afterSqueezeRun (reg m .rsi).toNat w alphas ood v qs (sq t).1 (sq t).2)
    {R : MachineState → Prop}
    (cont : ∀ d, d.pc = Host.addrOf (k + b12Offset) →
      AfterSqueeze a s level w alphas m ood v qs (sq t).1 (sq t).2 d.data →
      Eventually (step1 Host.exe) R d) : Eventually (step1 Host.exe) R st := by
  refine nlCallBlock c hp b11_in_code (by native_decide) run_b11 (by native_decide)
    (L := 8) (by native_decide) (by native_decide) hpc hb ht fun p hm pc hc hs ↦ ?_
  have hm' : Match _ (after b11 body) p.data := after_eq run_b11 ▸ hm
  have hsi : reg p.data .rsi = reg m .rdi := (hm'.regs _ (.reg .r15) (by native_decide)).trans htreg
  have hdi : reg p.data .rdi = atF m 184 := hm'.regs _ (.ptr 0 184) (by native_decide)
  have hpoint' := keep_point hs hpoint (fun q hp _ ↦ point_frame c (by native_decide) hp)
  have hquery' := keep_query c hs hquery (fun q hp ↦ point_frame c (by native_decide) hp)
  have ctx := c.context
  have hv' := localEW_keep hs hv fun _ _ h ↦ value_no_return_write c h
  refine AtCall.squeeze ctx hsq hc nlSlots (by native_decide) (ob := 184) (by native_decide) (by native_decide)
    (by native_decide) hdi hsi pc fun d hpc' hd hts hlam hkeep hsame ↦ ?_
  have hframe {q} (hq : InRange (atF m 184) 24 q) : InRange (prefixFrame m) 256 q :=
    Transcript.inRange_of_off (ctx.fnw.mono (by decide : 256 ≤ 264)) (by native_decide) hq
  have avoid {q} (hp : InRange (pendingAddr m w) gluedBytes q) :
      ¬ ((InRange (stackBelow m nextLevelStack) nextLevelStack q ∧ ¬ InRange (prefixFrame m) 264 q) ∨
        InRange (atF m 184) 24 q ∨ InRange (reg m .rdi) tstateBytes q) := by
    rintro (⟨hf, _⟩ | hf | ht)
    · exact point_stack c hp hf
    · exact point_frame c le_rfl hp (hframe hf)
    · exact point_t c hp ht
  have hv'' := localEW_keep hsame hv' fun q hf hvq hh ↦ by
    rcases hh with ⟨_, hFrame⟩ | hF | hT
    · exact hFrame (Transcript.inRange_mono hf (by native_decide))
    · have hN : (prefixFrame m).toNat + 264 ≤ 2 ^ 64 := ctx.fnw
      have hdj : NativeRustcVm.Apart (atF m 88) 24 (atF m 184) 24 := by
        left
        rw [toNat_off (by omega), toNat_off (by omega)]
        omega
      exact not_inRange_of_apart hdj (ctx.fnw.sub (by decide : 88 + 24 ≤ 264))
        (ctx.fnw.sub (by decide : 184 + 24 ≤ 264)) hvq hF
    · exact ctx.ofr _ (.inr hT) (Transcript.inRange_mono hf (by native_decide))
  rw [Nat.add_assoc, b11_next] at hpc'
  exact cont d hpc' ⟨hd.fr, c.changes hd.same, c.work_kept hd.same,
    keep_point hsame hpoint' (fun _ hp _ ↦ avoid hp), keep_query c hsame hquery' (fun _ hp ↦ avoid hp),
    hv'', hlam, hts, ho, (hkeep _ rfl).trans ((hm'.regs _ (.reg .rbx) (by native_decide)).trans hi),
    (hkeep _ rfl).trans ((hm'.regs _ (.reg .r15) (by native_decide)).trans htreg),
    (hkeep _ rfl).trans ((hm'.regs _ (.reg .r14) (by native_decide)).trans hpend), hmodel⟩

private theorem querySqueeze (hp : Placed code k) (c : PrefixInput a s level w m)
    (hqueries : ∀ a s, Spec (Labels.label NativeRustcVmX64.Vm.SampleQueries.entryLabel)
      (SampleQueriesPre a s) (SampleQueriesPost a s))
    (hsq : ∀ sp, Spec (Labels.label NativeRustcVmX64.Vm.SpongeWSqueeze.entryLabel)
      (SqueezePre sp) (SqueezePost sp))
    {st : MachineState} {ood : Array EW} {v : EW} {t : TState}
    (hpc : st.pc = Host.addrOf (k + b9Offset)) (hb : PrefixBody m w st.data)
    (hr : PrefixRegs m st.data) (hpend : reg st.data .r14 = pendingAddr m w)
    (hpoint : BufEWAt st.data.dmem (pointRegion m w) stackCap ood.toList)
    (hv : EWAt st.data.dmem (atF m 88) v) (ht : TStateAt st.data.dmem (reg m .rdi) a t)
    (ho : OpenOk a t) (hmodel : prefixRun m s level w alphas = beforeQueries m level w alphas ood v t)
    {R : MachineState → Prop}
    (cont : ∀ d, d.pc = Host.addrOf (k + b12Offset) → (∃ ood v qs lam t,
      AfterSqueeze a s level w alphas m ood v qs lam t d.data) → Eventually (step1 Host.exe) R d) :
    Eventually (step1 Host.exe) R st := by
  refine nlCallBlock c hp b9_in_code (by native_decide) run_b9 (by native_decide)
    (L := 8) (by native_decide) (by native_decide) hpc hb ht fun p hm pc hc hs ↦ ?_
  have hm' : Match _ (after b9 body) p.data := after_eq run_b9 ▸ hm
  have htreg : reg p.data .rdi = reg m .rdi := (hm'.regs _ (.reg .r15) (by native_decide)).trans hr.transcript
  have hq : reg p.data .rcx = queryRegion m w := by
    have he := hm'.regs .rcx (.bin .add .W64 (.reg .r14) (.lit 760)) (by native_decide)
    change reg p.data .rcx = reg st.data .r14 + 760#64 at he
    rwa [hpend] at he
  have hn : (reg p.data .rdx).toNat = level.queries :=
    (congrArg BitVec.toNat ((hm'.regs .rdx (.reg .r12) (by native_decide)).trans hr.count)).trans c.countReg
  have hdepth : (reg p.data .rsi).toNat = nlMu m + level.logInvRate := by
    have he := hm'.regs .rsi (.bin .add .W64 (.reg .r13) (.reg .rbp)) (by native_decide)
    change reg p.data .rsi = reg st.data .r13 + reg st.data .rbp at he
    rw [he, hr.rate, hr.mu, BitVec.toNat_add, c.rateReg]
    have := c.rate
    have hm := c.mu
    change (level.logInvRate + nlMu m) % (2 ^ 64) = _
    unfold stackCap at hm
    omega
  have hpoint' := keep_point hs hpoint (fun q hp _ ↦ point_frame c (by native_decide) hp)
  have ctx := c.context
  have hv' := localEW_keep hs hv fun _ _ h ↦ value_no_return_write c h
  have hle : 256 + sampleQueriesStack ≤ nextLevelStack := by native_decide
  refine call0 ctx hc.fr hc.same nlSlots hle (hqueries a t) (Lf := fun _ ↦ False)
    (fun d hpost ↦ ⟨hpost.2.2.2, SameOutside.mono hpost.2.2.1 fun q hh ↦ ?_⟩)
    (fun _ h ↦ h.elim) (fun _ _ _ _ h ↦ h) pc (queryPre c hc htreg hq hn) fun e hpc' he hpost _ ↦ ?_
  · rcases hh with hh | hh
    · rcases hh with ⟨p', hp', hpw⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl
      · exact .inr (.inr (.inl (query_range c (hq ▸ hpw))))
      · exact .inr (.inr (.inr (htreg ▸ hpw)))
    · exact .inl hh
  · obtain ⟨hal, ⟨qs, u, hrun, hqs, hts⟩, hchanges, hsv⟩ := hpost
    rw [hdepth, hn] at hrun
    rw [hq] at hqs
    rw [htreg] at hts
    have hsame : SameOutside p.data.dmem e.data.dmem (fun q ↦
        InRange (queryRegion m w) queryBufBytes q ∨ InRange (reg m .rdi) tstateBytes q ∨
        InRange (stackBelow p.data sampleQueriesStack) sampleQueriesStack q) := by
      intro z hz
      apply hchanges z
      rintro (⟨r, hr, hR⟩ | hS)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact hz (.inl (hq ▸ hR))
        · exact hz (.inr (.inl (htreg ▸ hR)))
      · exact hz (.inr (.inr hS))
    have hpoint₂ := keep_point hsame hpoint' fun z hp hP hh ↦ by
      rcases hh with hQ | hT | hS
      · have hn := NativeRustcVm.NoWrap.sub c.workOut.2.1 c.pending_bound
        exact not_inRange_of_apart (point_query_apart c) (hn.sub (by decide : 32 + 728 ≤ gluedBytes))
          (hn.sub (by decide : 760 + queryBufBytes ≤ gluedBytes)) hP hQ
      · exact point_t c hp hT
      · exact point_stack c hp (Whir.inRange_callee c.stack hc.sp hle hS)
    have hv₂ := localEW_keep hsame hv' fun z hf _ hh ↦ by
      rcases hh with hQ | hT | hS
      · exact ctx.ofr _ (.inl (query_range c hQ)) (Transcript.inRange_mono hf (by native_decide))
      · exact ctx.ofr _ (.inr hT) (Transcript.inRange_mono hf (by native_decide))
      · obtain ⟨_, hF⟩ := Transcript.inRange_callee hc.sp ctx.h8 ctx.hN hle hS
        exact hF (Transcript.inRange_mono hf (by native_decide))
    have hpc10 : e.pc = Host.addrOf (k + b10Offset) := by rwa [Nat.add_assoc, b9_next] at hpc'
    refine nlQuiet c hp b10_in_code (by native_decide) run_b10 (by intro l hh; cases hh)
      (by native_decide) (by native_decide) hpc10 he fun f hf pc10 hb10 hd10 ↦ ?_
    change f.pc = (if zeroAL.eval (envNL m e.data) then Labels.label label_12
      else Host.addrOf (k + b10Offset + b10.length)) at pc10
    rw [zeroAL_eval hal] at pc10
    have hpc11 : f.pc = Host.addrOf (k + b11Offset) := by
      simpa only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b10_next] using pc10
    have hKeep {r} (hc : calleeSaved r = true) (h₁ : (after b9 body).reg r = some (.reg r))
        (h₂ : (after b10 body).reg r = some (.reg r)) : reg f.data r = reg st.data r :=
      (hf.regs r (.reg r) (by rwa [← after_eq run_b10])).trans
        ((hsv.1 r hc).trans (hm'.regs r (.reg r) h₁))
    exact squeezePrefix hp c hsq hpc11 hb10
      ((hKeep (r := .rbx) rfl (by native_decide) (by native_decide)).trans hr.index)
      ((hKeep (r := .r15) rfl (by native_decide) (by native_decide)).trans hr.transcript)
      ((hKeep (r := .r14) rfl (by native_decide) (by native_decide)).trans hpend)
      (hd10 ▸ hpoint₂) (hd10 ▸ hqs) (hd10 ▸ hv₂) (hd10 ▸ hts)
      (prefixOpenKeep (NativeVm.Math.Whir.sampleQueries_keepsRoots _ _) hrun ho)
      (by rw [hmodel]; simp [beforeQueries, hrun])
      (fun d hp' hafter ↦ cont d hp' ⟨_, _, _, _, _, hafter⟩)

public theorem prefixNext (hp : Placed code k)
    (hrc : ∀ a s, Spec (Labels.label NativeRustcVmX64.Vm.TStateReadCommitment.entryLabel)
      (ReadCommitmentPre a s) (ReadCommitmentPost a s))
    (hsc : ∀ a s, Spec (Labels.label NativeRustcVmX64.Vm.TStateSampleChallenges.entryLabel)
      (SampleChallengesPre a s) (SampleChallengesPost a s))
    (hrs : ∀ a s, Spec (Labels.label NativeRustcVmX64.Vm.TStateReadScalar.entryLabel)
      (ReadScalarPre a s) (ReadScalarPost a s))
    (hgr : ∀ a s, Spec (Labels.label NativeRustcVmX64.Vm.TStateGrind.entryLabel)
      (GrindPre a s) (GrindPost a s))
    (hsq : ∀ a s, Spec (Labels.label NativeRustcVmX64.Vm.SampleQueries.entryLabel)
      (SampleQueriesPre a s) (SampleQueriesPost a s))
    (hsqz : ∀ sp, Spec (Labels.label NativeRustcVmX64.Vm.SpongeWSqueeze.entryLabel)
      (SqueezePre sp) (SqueezePost sp))
    (hpre : NextLevelPre a s level w alphas m) :
    Eventually (step1 Host.exe) (fun st ↦ PrefixGoal a s level w alphas m st ∨
      (st.pc = Host.addrOf (k + b12Offset) ∧ ∃ ood v qs lam t,
        AfterSqueeze a s level w alphas m ood v qs lam t st.data)) ⟨m, Labels.label entryLabel⟩ := by
  let c := PrefixInput.of_pre hpre
  refine prefixCommit hp c hrc (fun _ h ↦ .inl h) fun st s₁ hpc hb hr _ ht ho hCommit ↦ ?_
  refine prefixPoint hp c hsc hpc hb hr ht ho fun d ood t hpc hb hr hp' hPoint ht ho hSample ↦ ?_
  refine scalarGrind hp c hrs hgr hpc hb hr hp' hPoint ht ho ?_ (fun _ h ↦ .inl h)
    fun st v u hpc hb hr hpend hpoint hv ht ho hm ↦ ?_
  · rw [prefixRun_eq, hCommit]
    simp only [Option.bind_some, hSample]
  · exact querySqueeze hp c hsq hsqz hpc hb hr hpend hpoint hv ht ho hm
      (fun d hp' ha ↦ .done d (.inr ⟨hp', ha⟩))

end
end NativeRustcVmX64.Whir.Levels.NL
