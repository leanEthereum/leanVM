module

public import NativeRustcVmX64.Whir.NextLevel.Steps
public import Bridge.NativeRustcVmX64.Code.Vm.TStateQueryOpenings.Names

set_option linter.concreteInstances false

namespace NativeRustcVmX64.Whir.Levels.NL

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Whir
open NativeRustcVmX64.Transcript NativeRustcVmX64.Whir NativeRustcVmX64.Vm.NextLevel LeanVM.Parameters
open NativeRustcVm (Region WordAt)
open NativeRustcVm.Layout (Same)

public section

variable [Host] {k : Nat} {a : Region} {s : TState} {level : Whir.Level} {w : WhirStateW}
  {m : MachineData} {alphas ood : Array EW} {v lam : EW} {qs : Array UInt64}

private abbrev qOff (w : WhirStateW) := gluedOff + 8 + gluedBytes * w.glued.size + 760
private abbrev qwOff (w : WhirStateW) := qOff w + 8

private abbrev queryRun (m : MachineData) (qs : Array UInt64) (t : TState) :=
  (queryOpenings (reg m .rsi).toNat qs).run t

private theorem queryTag (hp : Placed code k) (c : PrefixInput a s level w m)
    {t : TState} {st st2 : MachineState} {called : MachineData}
    (pc2 : st2.pc = Host.addrOf (k + b13Offset)) (hb2 : TailBody m st2.data)
    (h : AfterSqueeze a s level w alphas m ood v qs lam t st.data)
    (hs1 : SameOutside st.data.dmem called.dmem (InRange (prefixFrame m) 8))
    (hsp1 : rspOf called = prefixFrame m)
    (hrows : OptRowsAt st2.data.dmem (atF m 16) a (merklePtr m) ((queryRun m qs t).map (·.1)))
    (hnext : NextAt st2.data.dmem (trPtr m) a (queryRun m qs t))
    (hmem : SameOutside called.dmem st2.data.dmem (fun p ↦
      InRange (atF m 16) rowsBytes p ∨ InRange (trPtr m) tstateBytes p ∨
        InRange (merklePtr m) merkleBytes p ∨ InRange (stackBelow called queryOpeningsStack) queryOpeningsStack p))
    (hindex : reg st2.data .rbx = reg m .rsi) (hwork : reg st2.data .r14 = workPtr m)
    (hqptr : reg st2.data .rbp = queriesPtr m w) (hqcount : reg st2.data .r13 = BitVec.ofNat 64 qs.size)
    (henv : reg st2.data .r12 = atF m 16)
    (cont : ∀ st' rows t', st'.pc = Host.addrOf (k + b14Offset) →
      Opened a m w ood v qs lam t' rows st'.data →
      prefixRun m s level w alphas = (qs.mapM rows.leaf).map (fun words ↦
        (glueLevel w lam ood v qs (batchedOf (reg m .rsi).toNat alphas words lam), t')) →
      Eventually (step1 Host.exe) (PrefixGoal a s level w alphas m) st') :
    Eventually (step1 Host.exe) (PrefixGoal a s level w alphas m) st2 := by
  have ctx := c.tailCtx
  have hle : 256 + queryOpeningsStack ≤ nextLevelStack := by native_decide
  have hsame : SameOutside st.data.dmem st2.data.dmem (fun p ↦
      InRange (prefixFrame m) 8 p ∨ InRange (atF m 16) rowsBytes p ∨
        InRange (trPtr m) tstateBytes p ∨ InRange (merklePtr m) merkleBytes p ∨
          InRange (stackBelow called queryOpeningsStack) queryOpeningsStack p) :=
    NativeRustcVm.Transcript.SameOutside.trans hs1 hmem
  have hmW : merkleOff ≤ whirBytes := by native_decide
  have hworkSame : Same st.data.dmem st2.data.dmem (workPtr m) merkleOff := by
    refine Same.of_sameOutside hsame fun j hj hp ↦ ?_
    have hw : InRange (workPtr m) whirBytes (off (workPtr m) j) := by
      have hn := c.workOut.2.1
      change (workPtr m).toNat + whirBytes ≤ 2 ^ 64 at hn
      exact inRange_off_self (lt_of_lt_of_le hj hmW) (by omega)
    rcases hp with hf | hr | hT | hM | hD
    · exact ctx.ofr _ (.inl hw) (inRange_mono hf (by native_decide))
    · exact ctx.ofr _ (.inl hw) (Transcript.inRange_of_off ctx.fnw (by native_decide) hr)
    · exact not_inRange_of_apart c.workOut.2.2.1 c.workOut.2.1 c.ts.footprint.1.2 hw hT
    · have hJ := c.workOff (lt_of_lt_of_le hj hmW)
      have hn : NativeRustcVm.NoWrap (merklePtr m) merkleBytes :=
        NativeRustcVm.NoWrap.sub c.workOut.2.1 (by native_decide)
      rw [Sym.inRange_iff hn, c.workOff (o := merkleOff) (by native_decide), hJ] at hM
      omega
    · have hh := Transcript.inRange_callee hsp1 ctx.h8 ctx.hN hle hD
      exact not_inRange_of_apart c.workOut.2.2.2.2.1 c.workOut.2.1 (noWrap_stackBelow c.stack) hw
        (inRange_mono hh.1 (by omega))
  have hlocalSame {o : Nat} (ho : 64 ≤ o) (ho' : o + 24 ≤ 256) :
      Same st.data.dmem st2.data.dmem (atF m o) 24 := by
    refine Same.of_sameOutside hsame fun j hj hp ↦ ?_
    have he : atF m o + BitVec.ofNat 64 j = atF m (o + j) := off_off ..
    rw [he] at hp
    have hf : InRange (prefixFrame m) 264 (atF m (o + j)) := inRange_off_self (by omega) (by omega)
    rcases hp with hF | hR | hT | hM | hD
    · have hn : NativeRustcVm.NoWrap (prefixFrame m) 8 := ctx.fnw.mono (by native_decide)
      rw [Sym.inRange_iff hn, c.frameOff (by omega)] at hF
      omega
    · have hn : NativeRustcVm.NoWrap (atF m 16) rowsBytes := ctx.fnw.sub (by native_decide)
      rw [Sym.inRange_iff hn, c.frameOff (o := 16) (by native_decide), c.frameOff (by omega)] at hR
      have hrow : rowsBytes = 48 := rfl
      omega
    · exact ctx.ofr _ (.inr hT) hf
    · exact ctx.ofr _ (.inl (Transcript.inRange_of_off c.workOut.2.1 (by native_decide) hM)) hf
    · exact (Transcript.inRange_callee hsp1 ctx.h8 ctx.hN hle hD).2 hf
  have staged : Staged m w ood qs v lam st2.data :=
    (Staged.mk h.work h.point h.queries h.oodValue h.challenge).keep c hworkSame
      (hlocalSame (o := 88) (by native_decide) (by native_decide)) (hlocalSame (o := 184) (by native_decide) (by native_decide))
  have hwf2 := c.wf (ret := 0) hb2.fr.kept
  refine exec_at (infix_of b13_in_code (by native_decide) hp) run_b13 hwf2 nofun pc2 (tailMatch hb2) fun st3 hm3 pc3 ↦ ?_
  have hd3 := hm3.dmem_eq hwf2 (by native_decide)
  have hf3 := Frame.of_blockA hb2.fr hwf2 hm3 (o' := 8) (by native_decide) nlSlots
  have hb3 : TailBody m st3.data := ⟨hf3, fun p hp ↦ by rw [hd3]; exact hb2.same p hp⟩
  let env2 := envNL m st2.data
  have e3 (r : Reg64) (hr : (after b13 body).reg r = some (.reg r)) : reg st3.data r = reg st2.data r :=
    hm3.regs _ _ (after_eq run_b13 ▸ hr)
  have ck (p : BitVec 64) (hw : WordAt st2.data.dmem (atF m 16) (UInt64.ofBitVec p)) :
      st3.pc = (if p == 0 then Labels.label label_12 else Host.addrOf (k + b14Offset)) := by
    have hload : env2.load 0 16 8 = p := load_of_wordAt (env := env2) (r := 0) (o := 16) hw
    simp only [PcOk, Nat.add_assoc, b13_next] at pc3
    rw [show (SBool.cmp .eq .W64 (.load 0 16 8) (.lit 0)).eval env2 = (p == 0) from by
      simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, hload]; rfl] at pc3
    exact pc3
  rcases hr : queryRun m qs t with _ | ⟨rows, t'⟩
  · rw [hr] at hrows
    refine tailReject hp c (by simpa using ck 0 hrows) hb3 ?_
    rw [h.model, afterSqueezeRun]
    change (queryRun m qs t).bind _ = none
    rw [hr]; rfl
  · rw [hr] at hrows
    have hrw : RowsAt st2.data.dmem (atF m 16) a (merklePtr m) rows := hrows
    obtain ⟨ptr, hn, hw, -⟩ := hrw.bytes
    have hp3 : st3.pc = Host.addrOf (k + b14Offset) := by
      have htest : (ptr == (0 : BitVec 64)) = false := beq_eq_false_iff_ne.mpr hn
      simpa only [htest, Bool.false_eq_true, ite_false] using ck ptr hw
    have hrun : prefixRun m s level w alphas = (qs.mapM rows.leaf).map (fun words ↦
        (glueLevel w lam ood v qs (batchedOf (reg m .rsi).toNat alphas words lam), t')) := by
      rw [h.model, afterSqueezeRun]
      change (queryRun m qs t).bind _ = _
      rw [hr]; rfl
    refine cont st3 rows t' hp3 ?_ hrun
    have he : st3.data.dmem = st2.data.dmem := hd3
    refine ⟨hb3, ?_, (by rw [he]; exact hnext rows t' hr), (by rw [he]; exact hrw), ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨he.symm ▸ staged.work, he.symm ▸ staged.point, he.symm ▸ staged.queries,
        he.symm ▸ staged.oodValue, he.symm ▸ staged.challenge⟩
    · exact (e3 .rbx rfl).trans hindex
    · exact (e3 .r14 rfl).trans hwork
    · exact (e3 .rbp rfl).trans hqptr
    · exact (e3 .r13 rfl).trans hqcount
    · exact (e3 .r12 rfl).trans henv

/-- The suffix authenticates the queries and tests the returned rows tag. -/
theorem openings (hp : Placed code k) (c : PrefixInput a s level w m)
    (hqo : ∀ a s Q, Spec (Labels.label NativeRustcVmX64.Vm.TStateQueryOpenings.entryLabel)
      (QueryOpeningsPre a s Q) (QueryOpeningsPost a s Q))
    {t : TState} {st : MachineState} (pc : st.pc = Host.addrOf (k + b12Offset))
    (h : AfterSqueeze a s level w alphas m ood v qs lam t st.data)
    (cont : ∀ st' rows t', st'.pc = Host.addrOf (k + b14Offset) →
      Opened a m w ood v qs lam t' rows st'.data →
      prefixRun m s level w alphas = (qs.mapM rows.leaf).map (fun words ↦
        (glueLevel w lam ood v qs (batchedOf (reg m .rsi).toNat alphas words lam), t')) →
      Eventually (step1 Host.exe) (PrefixGoal a s level w alphas m) st') :
    Eventually (step1 Host.exe) (PrefixGoal a s level w alphas m) st := by
  have hb := afterSqueezeBody h
  have ctx := c.tailCtx
  have hend := c.pendingEnd
  have qsize : qs.size ≤ queryCap := by simpa only [Array.length_toList] using h.queries.1
  have hqsz : (BitVec.ofNat 64 qs.size).toNat = qs.size := by
    change qs.size ≤ 226 at qsize
    rw [BitVec.toNat_ofNat]; omega
  have hquery : queryRegion m w = off (workPtr m) (qOff w) := off_off ..
  have hqptr : queriesPtr m w = off (workPtr m) (qwOff w) := by rw [queriesPtr, hquery, off_off]
  have hqend : qOff w + queryBufBytes ≤ merkleOff := hend
  have hqueryEnd : qwOff w + 8 * qs.size ≤ merkleOff := by
    change qs.size ≤ 226 at qsize
    change qOff w + 1816 ≤ merkleOff at hqend
    change (qOff w + 8) + 8 * qs.size ≤ merkleOff
    omega
  have hmEnd : merkleOff + merkleBytes = whirBytes := rfl
  let env := envNL m st.data [(queryRegion m w, queryBufBytes)] (Host.addrOf (k + b13Offset)).toBitVec
  have hwf : env.WF := by
    rw [show env = envNL m st.data [(off (workPtr m) (qOff w), queryBufBytes)]
      (Host.addrOf (k + b13Offset)).toBitVec from by rw [← hquery]]
    exact c.wfWork (o := qOff w) hb.fr.kept (hqend.trans (by native_decide)) (by native_decide)
  have hm : Match env t12 st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩
      ⟨Frame.rsp_evalA hb.fr, by
        change reg st.data .r14 = queryRegion m w + BitVec.ofInt 64 (-760)
        rw [h.pending]
        unfold queryRegion off
        bv_omega, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of b12_in_code (by native_decide) hp) run_b12 hwf (fun _ _ ↦ rfl) pc hm fun st1 hm1 pc1 ↦ ?_
  have hmid : MidOk 256 0 slots (after b12 t12) = true := by native_decide
  have hL : ∀ wr ∈ (after b12 t12).mem, wr.r = 0 ∧ wr.off + wr.n ≤ 8 := by native_decide
  rw [after_eq run_b12] at hmid hL
  have hf1 := Frame.of_blockA hb.fr hwf hm1 hmid nlSlots
  have hsp1 : rspOf st1.data = prefixFrame m := by rw [hf1.sp, off_zero]
  have hs1 : SameOutside st.data.dmem st1.data.dmem (InRange (prefixFrame m) 8) :=
    sameOutside_low hwf hm1 (r := 0) rfl (by native_decide) hL
  have hc1 : tailSame m st1.data := by
    intro p hp
    rw [hs1 p fun hq ↦ hp (.inr (ctx.frame_stack (inRange_mono hq (by native_decide))))]
    exact hb.same p hp
  have harg := c.tailArg (i := 2) (by native_decide) hb.same
  have lq : env.load 1 0 8 = BitVec.ofNat 64 qs.size := by
    change env.load 1 0 8 = qs.size.toUInt64.toBitVec
    rw [← Array.length_toList]
    apply load_of_wordAt
    change WordAt st.data.dmem (queryRegion m w + 0#64) qs.toList.length.toUInt64
    rw [BitVec.add_zero]
    exact h.queries.2.1
  have hg (x y : Sym) : (Sym.ite (.cmp .ult .W64 (.load 1 0 8) (.lit 227)) x y).eval env = x.eval env := by
    simp only [Sym.eval, SBool.eval, CmpOp.apply, low_W64, lq]
    rw [bv_ult_toNat, hqsz]
    change qs.size ≤ 226 at qsize
    simp [show qs.size < 227 by omega]
  have rdi : reg st1.data .rdi = atF m 16 := hm1.regs _ (.ptr 0 16) rfl
  have rsi : reg st1.data .rsi = trPtr m := (hm1.regs _ (.reg .r15) rfl).trans h.transcript
  have rdx : reg st1.data .rdx = reg m .rsi := (hm1.regs _ (.reg .rbx) rfl).trans h.index
  let qCond := SBool.cmp .ult .W64 (.load 1 0 8) (.lit 227)
  let qp := Sym.ite qCond (.ptr 1 8) (.lit 8)
  let qn := Sym.ite qCond (.load 1 0 8) (.lit 0)
  have eqp : qp.eval env = queriesPtr m w := (hg _ _).trans rfl
  have eqn : qn.eval env = BitVec.ofNat 64 qs.size := (hg _ _).trans lq
  have rcx : reg st1.data .rcx = queriesPtr m w := (hm1.regs _ qp rfl).trans eqp
  have r8 : reg st1.data .r8 = BitVec.ofNat 64 qs.size := (hm1.regs _ qn rfl).trans eqn
  have r8len : (reg st1.data .r8).toNat = qs.size := by rw [r8]; exact hqsz
  have larg : env.load 0 280 8 = workPtr m := by
    rw [load_of_wordAt (env := env) (r := 0) (o := 280) harg]
  have r14 : reg st1.data .r14 = workPtr m :=
    (hm1.regs _ (.load 0 280 8) rfl).trans larg
  have rd9 : reg st1.data .r9 = merklePtr m := by
    change st1.data.regs.get64 .r9 = _
    rw [hm1.regs .r9 (.bin .add .W64 (.load 0 280 8) (.lit 15456)) rfl]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, larg]
    rfl
  have hle : 256 + queryOpeningsStack ≤ nextLevelStack := by native_decide
  have hQarea := hqueryEnd.trans (show merkleOff ≤ whirBytes by native_decide)
  have hQoff : qwOff w < whirBytes :=
    lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) hqueryEnd) (by native_decide)
  have hiQ := c.workIn hf1.kept hsp1 hle (o := qwOff w) (n := 8 * qs.size) hQarea
  have hiM := c.workOutAt hf1.kept hsp1 hle (o := merkleOff) (n := merkleBytes) (by native_decide)
  have hoR := ctx.localOk hf1.kept hsp1 hle (ob := 16) (l := rowsBytes) (by native_decide) (by native_decide)
  have hiMA := Transcript.apart_frame c.workOut.2.2.2.2.1 c.stack.1 ctx.hF
  have hqa : Apart (queriesPtr m w) (8 * qs.size) (merklePtr m) merkleBytes := by
    unfold Apart
    rw [hqptr, c.workOff hQoff, c.workOff (o := merkleOff) (by native_decide)]
    omega
  have hro : Apart (atF m 16) rowsBytes (merklePtr m) merkleBytes := by
    unfold Apart at hiMA ⊢
    rw [c.frameOff (by native_decide), c.workOff (o := merkleOff) (by native_decide)]
    change (workPtr m).toNat + whirBytes ≤ (prefixFrame m).toNat ∨
      (prefixFrame m).toNat + 264 ≤ (workPtr m).toNat at hiMA
    have : rowsBytes = 48 := rfl
    omega
  have hqs1 : NativeRustcVm.WordsAt st1.data.dmem (queriesPtr m w) qs.toList :=
    h.queries.2.2.of_sameOutside hs1 fun i hi hq ↦ by
      have hI : i < 8 * qs.size := by rwa [NativeRustcVm.length_wordsBytes, Array.length_toList] at hi
      have hn := hiQ.1.2
      change (off (workPtr m) (qwOff w)).toNat + 8 * qs.size ≤ 2 ^ 64 at hn
      have hP : InRange (off (workPtr m) (qwOff w)) (8 * qs.size)
          (off (workPtr m) (qwOff w) + BitVec.ofNat 64 i) := inRange_off_self hI (by omega)
      have hW : InRange (workPtr m) whirBytes (queriesPtr m w + BitVec.ofNat 64 i) := by
        rw [hqptr]
        exact Transcript.inRange_of_off c.workOut.2.1 hQarea hP
      exact ctx.ofr _ (.inl hW) (inRange_mono hq (by native_decide))
  have hpre : QueryOpeningsPre a t qs st1.data := by
    simp only [QueryOpeningsPre, rdi, rsi, rdx, rcx, r8len, rd9]
    refine ⟨ctx.stackOk hf1.kept hsp1 hle, ctx.rcAt hc1 hsp1 hle,
      ctx.ts_frame (hm1.kept hwf) (by native_decide) hs1 h.ts, ctx.tstateOk hsp1 hle,
      fun root hr ↦ h.openOk.1 root (Array.mem_of_getElem? hr), trivial, qsize, hqs1,
      (by rw [hqptr]; exact hiQ.1.2), (by rw [hqptr]; exact hiQ.2), hqa, hoR, hiM, hro, ?_⟩
    apply c.tailGot hc1 hsp1 hle
    intro ar hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, by simp, le_rfl, le_rfl⟩
    · exact ⟨_, by simp, le_rfl, le_rfl⟩
    · exact c.gotLocal (o := 16) (n := rowsBytes) (by native_decide) (by native_decide)
    · exact c.gotWork (by simp) (o := merkleOff) (n := merkleBytes) (by native_decide) (by native_decide)
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_append_right _ rc_mem_rodata), le_rfl, le_rfl⟩
  simp only [PcOk, Nat.add_assoc, b12_next] at pc1
  have hb256 : NativeRustcVm.NoWrap (prefixFrame m) 256 := ctx.fnw.mono (by native_decide)
  have hslots_low : ∀ p ∈ slots, 208 ≤ p.1 := by native_decide
  have hLs : ∀ p ∈ slots, ∀ i < 8, ¬ InRange (atF m 16) rowsBytes (atF m (p.1 + i)) := by
    intro p hp i hi
    have hLo := hslots_low p hp
    have hHi := nlSlots p hp
    have hrow : rowsBytes = 48 := rfl
    exact off_not_in (by exact ctx.fnw) (by omega) (by native_decide) (Or.inr (by omega))
  refine Whir.call0 ctx hf1 hc1 nlSlots hle (hqo a t qs) (Lf := InRange (atF m 16) rowsBytes)
    (fun d hd ↦ ⟨hd.2.2.2, ?_⟩) (fun q hq ↦ Transcript.inRange_of_off hb256 (by native_decide) hq)
    hLs pc1 hpre
    fun st2 pc2 hb2 hpost _ ↦ ?_
  · intro p hp
    apply hd.2.2.1 p
    rw [rdi, rsi, rd9]
    rintro (hr | ht | hm | hstk)
    · exact hp (.inr (.inl hr))
    · exact hp (.inr (.inr (.inr ht)))
    · exact hp (.inr (.inr (.inl (Transcript.inRange_of_off c.workOut.2.1 (by native_decide) hm))))
    · exact hp (.inl hstk)
  obtain ⟨hrows, hnext, hmem, hsv⟩ := hpost
  rw [rdi, rd9, rdx] at hrows
  rw [rsi, rdx] at hnext
  rw [rdi, rsi, rd9] at hmem
  exact queryTag hp c pc2 hb2 h hs1 hsp1 hrows hnext hmem
    ((hsv.1 .rbx rfl).trans ((hm1.regs .rbx (.reg .rbx) rfl).trans h.index))
    ((hsv.1 .r14 rfl).trans r14)
    ((hsv.1 .rbp rfl).trans ((hm1.regs .rbp qp rfl).trans eqp))
    ((hsv.1 .r13 rfl).trans ((hm1.regs .r13 qn rfl).trans eqn))
    ((hsv.1 .r12 rfl).trans (hm1.regs .r12 (.ptr 0 16) rfl)) cont

end
end NativeRustcVmX64.Whir.Levels.NL
