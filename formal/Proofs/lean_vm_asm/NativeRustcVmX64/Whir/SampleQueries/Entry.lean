module

public import NativeRustcVmX64.Whir.SampleQueries.Exit

/-! Clear the output count, select the per-depth chunk size, and enter the outer loop. A zero
count instead returns successfully without squeezing, including at out-of-table depths. -/

namespace NativeRustcVmX64.Whir.SampleQueries

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Whir
open NativeRustcVmX64.Whir NativeRustcVmX64.Vm.SampleQueries
open NativeRustcVmX64.Transcript (Frame frameEnv MidOk)
open NativeRustcVm (BufWordsAt WordAt)

section
variable [Host] {k : Nat} {a : NativeRustcVm.Region} {s0 : TState} {m : MachineData}

private abbrev entryEnv (m : MachineData) := frameEnv m m 144 [(output m, 8)]
private abbrev tableAddr [Labels] := rodataAddr .perChallenge
private abbrev tableEnv [Labels] (m d : MachineData) := frameEnv m d 144 [(tableAddr, 193)]

private structure Initial (m : MachineData) (a : NativeRustcVm.Region) (s : TState)
    (d : MachineData) : Prop where
  body : Body m d
  out : reg d .rbx = output m
  dep : reg d .r15 = reg m .rsi
  fuel : reg d .r12 = reg m .rdx
  t : reg d .r13 = transcript m
  ts : TStateAt d.dmem (transcript m) a s
  buf : BufWordsAt d.dmem (output m) queryCap []

private theorem entry_wf (h : SampleQueriesPre a s0 m) : (entryEnv m).WF := by
  have ho : (output m).toNat + queryBufBytes ≤ 2 ^ 64 := (outOk h).2.1
  have h8 : 8 ≤ queryBufBytes := by native_decide
  have hd := Transcript.apart_frame (outOk h).2.2.2.2.1 (stack h).1 hF
  refine Transcript.frame_wf ⟨Transcript.frame_mapped (stack h) hF, (context h).fnw⟩ ?_
    (List.pairwise_pair.mpr ?_)
  · intro x hx
    rw [List.mem_singleton] at hx
    subst x
    exact ⟨fun i hi ↦ (outOk h).1 i (by omega), by show (output m).toNat + 8 ≤ 2 ^ 64; omega⟩
  · exact (NativeRustcVm.Apart.mono hd le_rfl (by omega) le_rfl le_rfl).symm

private theorem prologue (h : SampleQueriesPre a s0 m) {d : MachineData}
    (hm : Match (entryEnv m) entryEnd d) : Initial m a s0 d := by
  obtain ⟨hpro, hw0, hbx, h12, h13, h15, hw⟩ := entry_ok
  have hwf := entry_wf h
  have hfr := Frame.of_prologue Frame.entry hwf hm hpro slots_le (by native_decide)
  have hf : NativeRustcVm.NoWrap (samplerFrame m) 152 := (context h).fnw
  have ho : (output m).toNat + queryBufBytes ≤ 2 ^ 64 := (outOk h).2.1
  have h8 : 8 ≤ queryBufBytes := by native_decide
  have hs : SameOutside m.dmem d.dmem
      (fun p ↦ InRange (samplerFrame m) 144 p ∨ InRange (output m) 8 p) := by
    intro p hp
    refine hm.get?_mem0 hwf fun hW ↦ hp ?_
    obtain ⟨w, hwm, b, sz, hb, i, hi, hwi, rfl⟩ := Transcript.written_off hwf hW
    rw [List.all_eq_true] at hw
    have bound := hw w hwm
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at bound
    rcases bound with ⟨hr, hle⟩ | ⟨hr, hle⟩ <;> rw [hr] at hb <;> cases hb
    · have hfn : (samplerFrame m).toNat + 152 ≤ 2 ^ 64 := hf
      exact .inl (inRange_off_self (by omega) (by omega))
    · exact .inr (inRange_off_self (by omega) (by omega))
  have hb : Body m d := ⟨hfr, SameOutside.mono hs fun p hp ↦ hp.elim
    (fun hf ↦ .inr ((context h).frame_stack hf))
    (fun hq ↦ .inl (.inl (Transcript.inRange_mono hq h8)))⟩
  have hts : TStateAt d.dmem (transcript m) a s0 := by
    refine h.2.1.frame (hm.kept hwf) (fun p hp ↦ ?_) hs
    have c := context h
    have hfT := Transcript.apart_frame c.tok.1 c.hN c.hF
    have hfA := Transcript.apart_frame c.tok.2.1 c.hN c.hF
    rcases hp with hp | hp
    · exact ⟨fun ht ↦ not_inRange_of_apart hfT c.fp.1.2 hf ht (Transcript.inRange_mono hp (by omega)),
        fun ha ↦ not_inRange_of_apart hfA c.fp.2.1.2 hf ha (Transcript.inRange_mono hp (by omega))⟩
    · have hp' := Transcript.inRange_mono hp h8
      exact ⟨fun ht ↦ not_inRange_of_apart (outOk h).2.2.1 (outOk h).2.1 c.fp.1.2 hp' ht,
        c.oa p (.inl hp')⟩
  have hcount := Transcript.wordAt_write hm (r := 1) (o := 0) rfl (by native_decide) (wrote_spec hw0)
  have hz : WordAt d.dmem (output m) 0 := by rwa [off_zero] at hcount
  exact ⟨hb, (hm.regs _ _ hbx).trans (Transcript.eval_ptr rfl), hm.regs _ _ h15, hm.regs _ _ h12,
    hm.regs _ _ h13, hts, ⟨by simp, hz, by intro i hi; simp at hi⟩⟩

private theorem table_wf (h : SampleQueriesPre a s0 m) {d : MachineData} (hb : Body m d) :
    (tableEnv m d).WF := by
  have hr := h.1.2.2.1
  have hlen := perChallenge_length
  have hap : NativeRustcVm.Apart tableAddr 193 (samplerFrame m) 152 :=
    hlen ▸ Transcript.apart_frame (hr.apart .perChallenge) (stack h).1 hF
  refine Transcript.frame_wf ⟨Mapped.keeps (Transcript.frame_mapped (stack h) hF) hb.fr.kept,
    (context h).fnw⟩ ?_ (List.pairwise_pair.mpr hap.symm)
  intro x hx
  rw [List.mem_singleton] at hx
  subst x
  exact ⟨Mapped.keeps (hlen ▸ (hr.bytesAt .perChallenge).mapped) hb.fr.kept,
    hlen ▸ hr.noWrap .perChallenge⟩

private theorem tableAt (h : SampleQueriesPre a s0 m) {d : MachineData} (hb : Body m d) :
    NativeRustcVm.BytesAt d.dmem tableAddr NativeRustcVm.Data.Item.perChallenge.bytes := by
  have hro := h.1.2.2.1
  have hn := hro.noWrap .perChallenge
  have hfp := (context h).fp
  apply NativeRustcVm.BytesAt.of_sameOutside (hro.bytesAt .perChallenge) hb.same
  intro i hi hq
  have hr : InRange tableAddr NativeRustcVm.Data.Item.perChallenge.bytes.length
      (tableAddr + BitVec.ofNat 64 i) := inRange_off_self hi (by unfold NativeRustcVm.NoWrap at hn; omega)
  rcases hq with (ho | ht) | hf
  · exact not_inRange_of_apart (h.2.2.2.1.2 .perChallenge) (outOk h).2.1 hn ho hr
  · exact not_inRange_of_apart (h.1.2.2.2.2 .perChallenge) hfp.1.2 hn ht hr
  · exact not_inRange_of_apart (hro.apart .perChallenge) hn (noWrap_stackBelow (stack h)) hr
      (Transcript.inRange_mono hf (by omega))

private theorem tableValue (h : SampleQueriesPre a s0 m) {d : MachineData} (hi : Initial m a s0 d)
    (hle : depth m ≤ 192) : perByte.eval (tableEnv m d) = u (per m) := by
  have hbyte := perChallenge_byte (tableAt h hi.body) (d := depth m) (by omega)
  have hload : (tableEnv m d).load 1 (depth m) 1 = BitVec.ofInt 64 (Int.ofBytes [UInt8.ofNat (per m)]) :=
    Env.load_of_bytesAt (r := 1) rfl hbyte
  change UnOp.apply (.zext .W8) .W32 ((tableEnv m d).load 1 (0 + (reg d .r15).toNat) 1) = _
  rw [hi.dep, Nat.zero_add, hload]
  apply BitVec.eq_of_toNat_eq
  have hp : per m ≤ 192 := Nat.div_le_self _ _
  simp only [ofBytes_natCast, BitVec.ofInt_natCast, Nat.ofBytes_cons,
    show Nat.ofBytes [] = 0 from rfl, UnOp.apply, toNat_ext, BitVec.toNat_setWidth, toNat_low,
    Width.bits, BitVec.toNat_ofNat, UInt8.toNat_ofNat', Nat.zero_mul, Nat.zero_add]
  omega

omit [Host] in
private theorem Initial.keep {d d' : MachineData} (hi : Initial m a s0 d) (hb : Body m d')
    (hd : d'.dmem = d.dmem)
    (hk : ∀ r ∈ [Reg64.rbx, .r15, .r12, .r13], reg d' r = reg d r) : Initial m a s0 d' :=
  ⟨hb, (hk _ (by simp)).trans hi.out, (hk _ (by simp)).trans hi.dep, (hk _ (by simp)).trans hi.fuel,
    (hk _ (by simp)).trans hi.t, hd ▸ hi.ts, hd ▸ hi.buf⟩

omit [Host] in
private theorem quiet [Labels] {d d' : MachineData} {rest : List (BitVec 64 × Nat)} {S : SState}
    (h : SampleQueriesPre a s0 m) (hi : Initial m a s0 d)
    (hwf : (frameEnv m d 144 rest).WF) (hm : Match (frameEnv m d 144 rest) S d')
    (hmid : MidOk 144 8 slots S = true) (hmem : S.mem = [])
    (hk : kept S [.rbx, .r15, .r12, .r13] = true) : Initial m a s0 d' :=
  hi.keep (hi.body.block (context h) hwf hm hmid slots_le (fun q hw ↦ by
    obtain ⟨w, hw, _⟩ := hw; rw [hmem] at hw; cases hw)) (hm.dmem_eq hwf hmem)
    (fun r hr ↦ hm.regs _ _ (kept_spec hk hr))

private def Entered (a : NativeRustcVm.Region) (s0 : TState) (m : MachineData) (d : MachineState) :=
  Post a s0 m d ∨ (d.pc = Labels.label label_4 ∧ Outer m a s0 0 (count m) s0 [] d.data ∧ 0 < count m)

private theorem head (hp : Placed code k) (h : SampleQueriesPre a s0 m) {st : MachineState}
    (hpc : st.pc = Labels.label label_3) (hi : Initial m a s0 st.data) (hb : reg st.data .rbp = u (per m))
    (hn : 0 < count m) :
    Eventually (step1 Host.exe) (Entered a s0 m) st := by
  have hwf := (context h).wf0 (vars := fun _ ↦ 0) (ret := 0) hi.body.fr.kept
  refine exec_at (Transcript.infix_of b4_in_code (by native_decide) hp) run_b4 hwf
    (fun _ hl ↦ nomatch hl) (hpc.trans (hp.label label_3_at)) hi.body.mid fun d hm hnext ↦ .done _ ?_
  obtain ⟨hmid, hmem, h48, h40, h32, hax, hcx, h14, hk⟩ := head_ok
  have hm' : Match (frameEnv m st.data 144 []) headEnd d.data := by
    unfold headEnd
    rwa [after_eq run_b4]
  have hwr : ∀ w ∈ headEnd.mem, w.r = 0 ∧ w.off + w.n ≤ 56 := wr0_spec hmem
  have hs : SameOutside st.data.dmem d.data.dmem (InRange (samplerFrame m) 56) :=
    Transcript.sameOutside_low hwf hm' (r := 0) rfl (by native_decide) hwr
  have hf : Body m d.data := hi.body.block (context h) hwf hm' hmid slots_le fun p hp ↦
    .inl (Transcript.inRange_mono (written0 hwf (L := 56) (by native_decide) hwr hp) (by native_decide))
  have hkeep : ∀ r ∈ [Reg64.rbx, .r12, .r13, .r15, .rbp], reg d.data r = reg st.data r :=
    fun r hr ↦ hm'.regs _ _ (kept_spec hk hr)
  have hR : reg m .rdx = u (count m) := by simp [u, count]
  have ht : TStateAt d.data.dmem (transcript m) a s0 :=
    (context h).ts_frame (hm'.kept hwf) (by native_decide) hs hi.ts
  have hbuf : BufWordsAt d.data.dmem (output m) queryCap [] :=
    buf_frame h (by native_decide) hs hi.buf
  have hloc : ∀ {o r}, o + 8 ≤ 152 → wrote headEnd 0 o (.reg r) = true →
      WordAt d.data.dmem (loc m o) (UInt64.ofBitVec (reg st.data r)) := by
    intro o r hlo hw
    have hbytes : ∀ i < 8, findWrite 0 (o + i) headEnd.mem = some (.reg r, i) :=
      wrote_spec (S := headEnd) (r := 0) (o := o) (v := .reg r) hw
    exact Transcript.wordAt_write hm' (r := 0) (o := o) (v := .reg r)
      (b := samplerFrame m) (sz := 152) rfl hlo hbytes
  have hPer : WordAt d.data.dmem (loc m 32) (per m).toUInt64 := by
    have hc := hloc (o := 32) (r := .rbp) (by native_decide) h32
    rwa [hb] at hc
  have hT : WordAt d.data.dmem (loc m 40) (UInt64.ofBitVec (transcript m)) := by
    have hc := hloc (o := 40) (r := .r13) (by native_decide) h40
    rwa [hi.t] at hc
  have hFuel : WordAt d.data.dmem (loc m 48) (count m).toUInt64 := by
    have hc := hloc (o := 48) (r := .r12) (by native_decide) h48
    rwa [hi.fuel, hR] at hc
  have hStatic : Static m d.data :=
    ⟨(hkeep .rbx (by simp)).trans hi.out, (hkeep .r15 (by simp)).trans hi.dep,
      (hkeep .rbp (by simp)).trans hb, (hkeep .r12 (by simp)).trans (hi.fuel.trans hR),
      (hkeep .r13 (by simp)).trans hi.t, hPer, hT, hFuel⟩
  have hOuter : Outer m a s0 0 (count m) s0 [] d.data :=
    ⟨hf, hStatic, hm'.regs _ _ hax, (hm'.regs _ _ hcx).trans (hi.fuel.trans hR),
      hm'.regs _ _ h14, Nat.zero_le _, Nat.zero_add _, ht, hbuf, by simp [ModelAt]⟩
  have hLabel : d.pc = Labels.label label_4 := by
    simp only [PcOk] at hnext
    rw [hnext, Nat.add_assoc, b4_next]
    exact (hp.label label_4_at).symm
  exact .inr ⟨hLabel, hOuter, hn⟩

private theorem empty (hp : Placed code k) (h : SampleQueriesPre a s0 m) {st : MachineState}
    (hpc : st.pc = Labels.label label_13) (hi : Initial m a s0 st.data)
    (hal : (reg st.data .rax).toNat % 256 = 1) (hz : count m = 0) :
    Eventually (step1 Host.exe) (Entered a s0 m) st := by
  have hmodel : auxP (depth m) (count m) (count m) s0 = (([] : List UInt64).toArray, s0) := by
    rw [hz, auxP_zero_left]
  exact Eventually.mono (returnSuccess hp h hpc hi.body hal hi.buf hi.ts hmodel) fun _ hh ↦ .inl hh

private abbrev countZero : SBool :=
  .cmp .eq .W64 (.bin .and .W64 (.reg .r12) (.reg .r12)) (.lit 0)

private theorem zero_test {d : MachineData} {rest : List (BitVec 64 × Nat)}
    (hi : Initial m a s0 d) :
    countZero.eval (frameEnv m d 144 rest) = decide (count m = 0) := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self]
  change (reg d .r12 == 0#64) = decide (count m = 0)
  rw [hi.fuel, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  exact BitVec.toNat_inj.symm

private theorem smallDepth (hp : Placed code k) (h : SampleQueriesPre a s0 m) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b1Offset)) (hi : Initial m a s0 st.data) (hle : depth m ≤ 192) :
    Eventually (step1 Host.exe) (Entered a s0 m) st := by
  have hwf := table_wf h hi.body
  have hm : Match (tableEnv m st.data) perS st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hi.body.fr.rsp_eval, trivial⟩ ⟨rfl, trivial⟩
      ⟨show (reg st.data .r15).toNat < 193 by rw [hi.dep]; exact Nat.lt_succ_of_le hle, trivial⟩ trivial
  refine exec_at (Transcript.infix_of b1_in_code (by native_decide) hp) run_b1 hwf
    (fun _ hl ↦ nomatch hl) hpc hm fun d hm' hnext ↦ ?_
  have hm'' : Match (tableEnv m st.data) (after b1 perS) d.data := after_eq run_b1 ▸ hm'
  have hi' := quiet h hi hwf hm'' (by native_decide) per_ok.2 (by native_decide)
  have hbp : reg d.data .rbp = u (per m) := (hm''.regs _ _ per_ok.1).trans (tableValue h hi hle)
  change d.pc = (if !countZero.eval (tableEnv m st.data) then Labels.label label_3
    else Host.addrOf (k + b1Offset + b1.length)) at hnext
  rw [zero_test hi] at hnext
  by_cases hz : count m = 0
  · simp only [hz, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hnext
    have hwf' := (context h).wf0 (vars := fun _ ↦ 0) (ret := 0) hi'.body.fr.kept
    have hpc' : d.pc = Host.addrOf (k + b2Offset) := by rwa [Nat.add_assoc, b1_next] at hnext
    refine exec_at (Transcript.infix_of b2_in_code (by native_decide) hp) run_b2 hwf'
      (fun _ hl ↦ nomatch hl) hpc' hi'.body.mid fun e he hret ↦ ?_
    have he' : Match (frameEnv m d.data 144 []) (after b2 midS) e.data := after_eq run_b2 ▸ he
    have hax : (after b1 perS).reg .rax = some (.bin .merge .W8 (.label perL) (.lit 1)) := by native_decide
    have ha : reg e.data .rax = reg d.data .rax := he'.regs _ (.reg .rax) (by native_decide)
    have ha' : reg d.data .rax = BinOp.apply .merge .W8 tableAddr 1#64 := hm''.regs _ _ hax
    exact empty hp h hret (quiet h hi' hwf' he' (by native_decide) (by native_decide) (by native_decide))
      (by rw [ha, ha']; exact mergeAlOne _) hz
  · simp only [hz, decide_false, Bool.not_false, ↓reduceIte] at hnext
    exact head hp h hnext hi' hbp (Nat.pos_of_ne_zero hz)

private theorem largeDepth (hp : Placed code k) (h : SampleQueriesPre a s0 m) {st : MachineState}
    (hpc : st.pc = Labels.label label_2) (hi : Initial m a s0 st.data) (hlt : 192 < depth m) :
    Eventually (step1 Host.exe) (Entered a s0 m) st := by
  have hwf := (context h).wf0 (vars := fun _ ↦ 0) (ret := 0) hi.body.fr.kept
  refine exec_at (Transcript.infix_of b3_in_code (by native_decide) hp) run_b3 hwf
    (fun _ hl ↦ nomatch hl) (hpc.trans (hp.label label_2_at)) hi.body.mid fun d hm hnext ↦ ?_
  have hm' : Match (frameEnv m st.data 144 []) (after b3 midS) d.data := after_eq run_b3 ▸ hm
  have hi' := quiet h hi hwf hm' (by native_decide) (by native_decide) (by native_decide)
  simp only [PcOk, zero_test hi] at hnext
  by_cases hz : count m = 0
  · simp only [hz, decide_true, ↓reduceIte] at hnext
    have ha : reg d.data .rax = BinOp.apply .merge .W8 (reg st.data .rax) 1#64 :=
      hm'.regs _ (.bin .merge .W8 (.reg .rax) (.lit 1)) (by native_decide)
    exact empty hp h hnext hi' (by rw [ha]; exact mergeAlOne _) hz
  · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte] at hnext
    have hpc' : d.pc = Labels.label label_3 := by
      rw [hnext, Nat.add_assoc, b3_next]
      exact (hp.label label_3_at).symm
    have hzero : per m = 0 := Nat.div_eq_of_lt hlt
    exact head hp h hpc' hi' (by rw [hzero]; exact hm'.regs _ (.lit 0) (by native_decide))
      (Nat.pos_of_ne_zero hz)

/-- Execute the prologue and depth selection. An empty request returns immediately; every other
request reaches the outer loop with its precise initial buffer, transcript and fuel. -/
public theorem enter (hp : Placed code k) (h : SampleQueriesPre a s0 m) {st : MachineState}
    (hpc : st.pc = Labels.label entryLabel) (hdata : st.data = m := by rfl) :
    Eventually (step1 Host.exe) (fun d ↦ Post a s0 m d ∨
      (d.pc = Labels.label label_4 ∧ Outer m a s0 0 (count m) s0 [] d.data ∧ 0 < count m)) st := by
  cases st with
  | mk d p =>
    change d = m at hdata
    subst d
    have hm : Match (entryEnv m) entryS m := match_ofMachine ⟨rfl, rfl, trivial⟩
      ⟨Transcript.match_rsp, Transcript.known_ptr rfl rfl, trivial⟩ trivial trivial trivial
    refine exec_at (Transcript.infix_of b0_in_code (by native_decide) hp) run_b0 (entry_wf h)
      (fun _ hl ↦ nomatch hl) (hpc.trans (hp.label entry_at)) hm fun d hm' hnext ↦ ?_
    have hi := prologue h (after_eq run_b0 ▸ hm')
    have hc : ((SBool.cmp .ult .W64 (.reg .rsi) (.lit 192)).not.and
        (SBool.cmp .eq .W64 (.reg .rsi) (.lit 192)).not).eval (entryEnv m) = decide (192 < depth m) := by
      simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, BitVec.ult]
      change (!decide (depth m < 192) && !(reg m .rsi == 192#64)) = decide (192 < depth m)
      have he : (reg m .rsi == 192#64) = decide (depth m = 192) := by
        rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]; exact BitVec.toNat_inj.symm
      rw [he]
      by_cases hl : depth m < 192 <;> by_cases he : depth m = 192 <;>
        simp [hl, he, show 192 < depth m ↔ ¬ depth m < 192 ∧ depth m ≠ 192 by omega]
    simp only [PcOk, hc] at hnext
    by_cases hd : 192 < depth m
    · simp only [hd, decide_true, ↓reduceIte] at hnext
      exact largeDepth hp h hnext hi hd
    · simp only [hd, decide_false, Bool.false_eq_true, ↓reduceIte] at hnext
      have hpc' : d.pc = Host.addrOf (k + b1Offset) := by rwa [Nat.add_assoc, b0_next] at hnext
      exact smallDepth hp h hpc' hi (by omega)

end

end NativeRustcVmX64.Whir.SampleQueries
