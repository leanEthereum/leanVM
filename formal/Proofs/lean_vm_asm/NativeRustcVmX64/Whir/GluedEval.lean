module

public import NativeRustcVmX64.Whir.GluedEval.Scale
public import Bridge.NativeRustcVmX64.Code.Vm.EqEval.Names
public import Bridge.NativeRustcVmX64.Code.Vm.InducedWeight.Names

/-! `glued_eval` calls the equality and induced leaves, then scales and adds their cubic results. -/

namespace NativeRustcVmX64.Whir.GluedEval

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.GluedEval NativeVm.Model NativeRustcVm.Whir
open NativeRustcVm (WordAt EWAt ewOf_of_ewAt)
open NativeRustcVm.Transcript (OptEWAt off off_off)
open NativeRustcVmX64.Field (frameS frameEnv frame_wf match_frame)
open NativeRustcVmX64.Arrays (stackOk_mono wf_two apart_symm wordAt_of_write wordAt_congr)
open NativeRustcVmX64.Whir.Leaf (apart_frame' toNat_toUInt64 get?_of_frame)

public section

abbrev EqSpec [Host] := Spec (Labels.label NativeRustcVmX64.Vm.EqEval.entryLabel) EqEvalPre EqEvalPost
abbrev InducedSpec [Host] := Spec (Labels.label NativeRustcVmX64.Vm.InducedWeight.entryLabel)
  (fun d ↦ InducedWeightPre d ∧ (reg d .rsi).toNat ≤ stackCap) InducedWeightPost

private theorem eq_le : F + eqEvalStack ≤ N := by native_decide
private theorem ind_le : F + inducedWeightStack ≤ N := by native_decide

private abbrev point (m : MachineData) := slice m (reg m .rdx) (reg m .rcx)
private abbrev args (m : MachineData) (n : Nat) :=
  [(off (reg m .rsi) 768, 8 * n), (reg m .rsi, 24), (loc m 32, 32), (loc m 8, 8)] ++
    if 0 < (reg m .rcx).toNat then [(reg m .rdx, 24 * (reg m .rcx).toNat)] else []

private theorem cWord {n : Nat} (h : n ≤ 226) : n.toUInt64.toBitVec.toNat = n := by
  rw [UInt64.toNat_toBitVec, toNat_toUInt64 (by omega)]

variable [Host] {k : Nat} {m : MachineData} {g : GluedClaimW}

private theorem got_ind {d : MachineData} {n : Nat} (h : GluedEvalPre g m)
    (hc : 768 + 8 * n ≤ gluedBytes)
    (hsp : rspOf d = fb m) (hs : ChangesIn m d N []) :
    GotAt d inducedWeightStack (args m n) ["memcpy", "memset"] := by
  obtain ⟨hS, _, hg, hx, _, hgot⟩ := h
  have hre := (frame_ok hS frame_le).2.2
  have hsize := hS.1
  have hi : F + inducedWeightStack ≤ gluedEvalStack := ind_le
  have hb : (stackBelow d inducedWeightStack).toNat = (rspOf m).toNat - F - inducedWeightStack := by
    rw [NativeRustcVmX64.Arrays.stackBelow_toNat (m := d) (by rw [hsp, hre]; omega), hsp, hre]
  have he := (hgot.areas (areas' := []) (by simp)).unchanged hS (by simp)
    (fun p hp ↦ hs p (fun h ↦ h.elim (fun ⟨_, hh, _⟩ ↦ by cases hh) (fun h ↦ hp (.inl h))))
  have localCovered {o l : Nat} (ho : o < F + 8) (hl : o + l ≤ F + 8) :
      (stackBelow m N).toNat ≤ (loc m o).toNat ∧
      (loc m o).toNat + l ≤ (stackBelow m N).toNat + (N + 8) := by
    have hn : N ≤ (rspOf m).toNat := hS.1
    have hF : F ≤ N := frame_le
    have hb' : (stackBelow m N).toNat = (rspOf m).toNat - N :=
      NativeRustcVmX64.Arrays.stackBelow_toNat hn
    rw [hb', frame_addr_nat hS ho, hre]
    omega
  apply GotAt.callee hgot he
  · rw [NativeRustcVmX64.Arrays.stackBelow_toNat hsize, hb]; omega
  · rw [NativeRustcVmX64.Arrays.stackBelow_toNat hsize, hb]; omega
  · intro a ha
    simp only [args, List.cons_append, List.nil_append, List.mem_cons] at ha
    rcases ha with rfl | rfl | rfl | rfl | ha
    · have hnowrap := hg.1.2
      change (reg m .rsi).toNat + 2576 ≤ 2 ^ 64 at hnowrap
      have haddr := NativeRustcVm.Transcript.toNat_off (b := reg m .rsi) (j := 768) (by omega)
      refine ⟨(reg m .rsi, gluedBytes), by simp, ?_, ?_⟩
      · change (reg m .rsi).toNat ≤ (off (reg m .rsi) 768).toNat
        rw [haddr]; omega
      · change (off (reg m .rsi) 768).toNat + 8 * n ≤ (reg m .rsi).toNat + gluedBytes
        rw [haddr]; omega
    · exact ⟨(reg m .rsi, gluedBytes), by simp, le_rfl, Nat.add_le_add_left (by decide : 24 ≤ gluedBytes) _⟩
    · exact ⟨(stackBelow m N, N + 8), List.mem_cons_self, localCovered (o := 32) (l := 32) (by native_decide) (by native_decide)⟩
    · exact ⟨(stackBelow m N, N + 8), List.mem_cons_self, localCovered (o := 8) (l := 8) (by native_decide) (by native_decide)⟩
    · exact ⟨a, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha)), le_rfl, le_rfl⟩

/-- The guarded point length in the glued record is the induced routine's dimension. -/
private theorem induced (hp : Placed code k) (hind : InducedSpec) (hmul : MulSpec) (hsq : SqSpec)
    (hpre : GluedEvalPre g m) {s : MachineState} (hpc : s.pc = Host.addrOf (k + b1Offset))
    (hf : Fr m s.data) (ho : WordAt s.data.dmem (loc m 24) (.ofBitVec (reg m .rdi)))
    (hx : EWAt s.data.dmem (loc m 136) (eqEval g.p (point m)))
    (hr12 : reg s.data .r12 = reg m .rcx) (hr13 : reg s.data .r13 = g.p.size.toUInt64.toBitVec)
    (hr14 : reg s.data .r14 = reg m .rsi) (hr15 : reg s.data .r15 = reg m .rdx) :
    Eventually (step1 Host.exe) (Goal m (g.eval (point m))) s := by
  have hpre0 := hpre
  obtain ⟨hS, ⟨hl, _, _, hpbuf, hqbuf⟩, hin, hsx, hout, _⟩ := hpre
  obtain ⟨hq, hqw, hqs⟩ := hqbuf
  rw [Array.length_toList] at hq hqw
  have hpN : g.p.size ≤ stackCap := by simpa only [Array.length_toList] using hpbuf.1
  have hp64 : g.p.size.toUInt64.toBitVec.toNat = g.p.size := cWord (by unfold stackCap at hpN; omega)
  have hq64 : g.queries.size.toUInt64.toBitVec.toNat = g.queries.size := cWord hq
  have hqsz : 768 + 8 * g.queries.size ≤ gluedBytes := by
    change 768 + 8 * g.queries.size ≤ 2576
    change g.queries.size ≤ 226 at hq
    omega
  let rs := [(fb m, F + 8), (reg m .rsi, gluedBytes)]
  let env := Env.ofMachine s.data rs (fun _ ↦ 0) (Host.addrOf (k + b2Offset)).toBitVec
  have hwf : env.WF := wf_two (stackOk_mono hS frame_le) hf.kept (hf.readable hin.1)
    (apart_symm (apart_frame' hS frame_le hin.2))
  have hm : Match env argS s.data := by
    change Match _ (init [216, 2576] [(.rsp, .ptr 0 8), (.r14, .ptr 1 0)]) _
    exact match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hf.rsp,
      by change reg s.data .r14 = reg m .rsi + 0#64; rwa [BitVec.add_zero], trivial⟩ trivial trivial trivial
  have hq' := wordAt_congr (d' := s.data.dmem) hqw fun i hi ↦ by
    rw [off, addr_add]
    exact hf.get?_arg hS hin (by simp) _ (by change 760 + i < 2576; omega)
  have hload : env.load 1 760 8 = g.queries.size.toUInt64.toBitVec :=
    loadWord (show env.regions[1]? = some (reg m .rsi, gluedBytes) from rfl) hq'
  have hlt : g.queries.size.toUInt64.toBitVec.ult 227#64 = true := by
    rw [ult_ofNat (by decide : 227 < 2 ^ 64), hq64, decide_eq_true_eq]
    change g.queries.size ≤ 226 at hq; omega
  refine exec_at (b1_in_code.trans hp.1 (by simp [b1])) run_b1 hwf
    (by intro _ _; rw [Env.ofMachine_ret, Nat.add_assoc, b1_next]) hpc hm fun s1 hm1 hp1 ↦ ?_
  rw [Nat.add_assoc, b1_next] at hp1
  have hfoot := after_eq run_b1 ▸ b1_foot
  have hsp := rsp_call hm1 hfoot.2.1
  have hk := fun p h ↦ hm1.kept hwf p (hf.kept p h)
  have hget {a n} (ha : WhirIn m a n N) : ∀ i < n,
      s1.data.dmem.get? (a + BitVec.ofNat 64 i) = m.dmem.get? (a + BitVec.ofNat 64 i) :=
    fun i hi ↦ (get?_of_frame hm1 hwf rfl
      (fun w h ↦ ⟨(hfoot.2.2 w h).1, le_trans (hfoot.2.2 w h).2 (by native_decide)⟩) hS frame_le ha.2 ha.1.2 i hi).trans
      (hf.get?_arg hS ha (by simp) i hi)
  have hsame : ChangesIn m s1.data N [] := fun p hp ↦
    (hm1.get?_mem0 hwf fun hw ↦ hp (.inr (inRange_frame hS frame_le (by decide : 160 ≤ F)
      (NativeRustcVmX64.Arrays.written_region0 rfl hwf (by native_decide) hfoot.2.2 hw)))).trans (hf.same p hp)
  have h0 : reg s1.data .rdi = loc m 32 := hm1.regs .rdi _ rfl
  have h1 : reg s1.data .rsi = g.p.size.toUInt64.toBitVec := (hm1.regs .rsi _ rfl).trans hr13
  have h2 : reg s1.data .rdx = off (reg m .rsi) 768 := by
    refine (hm1.regs .rdx _ rfl).trans ?_
    simp only [Sym.eval, SBool.eval, CmpOp.apply, low_W64, hload, hlt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rfl
  have h3 : reg s1.data .rcx = g.queries.size.toUInt64.toBitVec := by
    refine (hm1.regs .rcx _ rfl).trans ?_
    simp only [Sym.eval, SBool.eval, CmpOp.apply, low_W64, hload, hlt, ↓reduceIte]
  have h4 : reg s1.data .r8 = reg m .rsi := by
    exact (hm1.regs .r8 _ rfl).trans (BitVec.add_zero _)
  have h5 : reg s1.data .r9 = reg m .rdx := (hm1.regs .r9 _ rfl).trans hr15
  have harg : stackArg s1.data 0 = reg m .rcx := by
    have hw := wordAt_of_write hm1 (r := 0) (o := 8) rfl (by native_decide) (v := .reg .r12) (by native_decide)
    unfold stackArg
    rw [hsp]
    exact (congrArg UInt64.toBitVec (NativeRustcVm.wordOf_of_wordAt hw)).trans hr12
  have hqIn : WhirIn m (off (reg m .rsi) 768) (8 * g.queries.size) N := WhirIn.sub hin hqsz
  have hlIn : WhirIn m (reg m .rsi) 24 N := by
    simpa only [NativeRustcVm.addr_add_zero] using WhirIn.sub hin (o := 0) (n := 24) (by native_decide)
  have hpre1 : InducedWeightPre s1.data := by
    rw [InducedWeightPre, h0, h2, h3, h4, h5, harg, hq64]
    refine ⟨stackOk_callee hS hk hsp ind_le, ?_, whirIn_callee hqIn hS hk hsp ind_le,
      whirIn_callee hlIn hS hk hsp ind_le, sliceOk_callee hsx hS hk hsp ind_le,
      localIn hS hk hsp (by native_decide) (by native_decide) (by native_decide) ind_le, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · rw [hsp]; exact (localReadable hS hk (o := 8) (n := 8) (by native_decide)).1
      · have hb := (frame_ok hS frame_le).2.1
        have hfa : F = 208 := rfl
        have hrs := (frame_ok hS frame_le).2.2
        rw [hsp, hrs, hfa]
        unfold NoWrap at hb
        rw [hrs, hfa] at hb
        omega
    · rw [hsp]; exact frame_apart hS (by decide : 32 < F + 8) (by decide : 8 < F + 8) (by native_decide)
    · rw [hsp]; exact got_ind hpre0 hqsz hsp hsame
  refine callLocal hind hf hS ind_le (o := 32) (n := 32) (by native_decide) (by native_decide) hwf hm hm1 hp1
    hfoot ⟨hpre1, by rwa [h1, hp64]⟩ (fun _ ⟨_, hs, hv⟩ ↦ ⟨hv, fun p hp ↦ hs p fun h ↦ hp
      (h.elim (fun ⟨r, hr, h⟩ ↦ by rw [List.mem_singleton] at hr; subst r; exact .inl (h0 ▸ h)) .inr)⟩)
    fun s2 hp2 hf2 ⟨hv, hs, hsv⟩ ↦ ?_
  have hqs' : wordSlice s1.data (off (reg m .rsi) 768) g.queries.size = g.queries := by
    rw [wordSlice, NativeRustcVm.wordsOf_congr (d := m.dmem) (hget hqIn)]
    rw [show off (reg m .rsi) 760 + 8#64 = off (reg m .rsi) 768 from addr_add _ 760 8] at hqs
    have hwords := NativeRustcVm.wordsOf_of_wordsAt hqs
    rw [Array.length_toList] at hwords
    rw [hwords, Array.toArray_toList]
  have hpt : slice s1.data (reg m .rdx) (reg m .rcx) = point m := by
    unfold point slice
    rw [NativeRustcVm.ewsOf_congr (d := m.dmem) (hget hsx)]
  have hlam := ewOf_of_ewAt (ewKeep hl (hget hlIn))
  rw [h0, h1, hp64, ite_eq_left hpN, h2, h3, hq64, h4, hlam, h5, harg, hqs', hpt] at hv
  have hs' : SameOutside s1.data.dmem s2.data.dmem
      (fun p ↦ InRange (loc m 32) 32 p ∨ InRange (stackBelow s1.data inducedWeightStack) inducedWeightStack p) :=
    fun p hp ↦ hs p fun h ↦ hp (h.elim (fun ⟨r, hr, h⟩ ↦ by rw [List.mem_singleton] at hr; subst r; exact .inl (h0 ▸ h)) .inr)
  have ho1 := wordAt_congr ho (blockKeep hm1 hwf (o := 24) (n := 8) (by native_decide) (by native_decide))
  have hx1 := ewKeep hx (blockKeep hm1 hwf (o := 136) (n := 24) (by native_decide) (by native_decide))
  exact scale hp hmul hsq hS hin hout hp2 hf2
    (wordAt_congr ho1 (localKeep hS hsp ind_le hs' (o := 24) (len := 8) (by native_decide) (by native_decide) (by native_decide) (by native_decide)))
    ((hsv.1 .r14 rfl).trans ((hm1.regs .r14 _ rfl).trans (BitVec.add_zero _))) hl
    (ewKeep hx1 (localKeep hS hsp ind_le hs' (o := 136) (len := 24) (by native_decide) (by native_decide) (by native_decide) (by native_decide))) hv

/-- **`glued_eval`'s contract.** -/
theorem gluedEval_spec (hp : Placed code k) (heq : EqSpec) (hind : InducedSpec) (hmul : MulSpec) (hsq : SqSpec)
    (g : GluedClaimW) : Spec (Labels.label entryLabel) (GluedEvalPre g) (GluedEvalPost g) := by
  intro m hpre
  have hpre0 := hpre
  obtain ⟨hS, ⟨_, _, _, ⟨hpn, hpw, hps⟩, _⟩, hin, hsx, hout, _⟩ := hpre
  rw [Array.length_toList] at hpn hpw
  have hp64 : g.p.size.toUInt64.toBitVec.toNat = g.p.size := cWord (by unfold stackCap at hpn; omega)
  have hpSz : 40 + 24 * g.p.size ≤ gluedBytes := by
    change 40 + 24 * g.p.size ≤ 2576
    change g.p.size ≤ 30 at hpn
    omega
  have hlt : g.p.size.toUInt64.toBitVec.ult 31#64 = true := by
    rw [ult_ofNat (by decide : 31 < 2 ^ 64), hp64, decide_eq_true_eq]
    exact Nat.lt_succ_of_le hpn
  rw [hp.label entry_at]
  have hsplit : b0a.IsInfixAt Host.prog (k + b0Offset) ∧
      b0b.IsInfixAt Host.prog (k + b0Offset + b0a.length) := by
    have h := b0_in_code.trans hp.1 (by simp [b0])
    rw [← List.take_append_drop 8 b0] at h
    exact h.append
  have hwf := frame_wf (vars := fun _ ↦ 0) (ret := 0) (stackOk_mono hS frame_le) (fun _ h ↦ h)
  refine exec_then hsplit.1 run_b0a hwf (by intro l h; cases h) match_frame fun s hm hp0 ↦ ?_
  obtain ⟨hslots, hmem, hsp, hregs⟩ := after_eq run_b0a ▸ entry_facts
  have hf : Fr m s.data := Frame.of_entry hS frame_le hm hsp hslots (by rw [freeRegs_nil]; simp) hmem
  have hr (r : Reg64) (hr : r ∈ [Reg64.rdi, .rsi, .rdx, .rcx]) : reg s.data r = reg m r :=
    hm.regs r _ (hregs r hr)
  let rs := [(fb m, F + 8), (reg m .rsi, gluedBytes)]
  let env := Env.ofMachine s.data rs (fun _ ↦ 0) (Host.addrOf (k + b1Offset)).toBitVec
  have hwf1 : env.WF := wf_two (stackOk_mono hS frame_le) hf.kept (hf.readable hin.1)
    (apart_symm (apart_frame' hS frame_le hin.2))
  have hm0 : Match env eqS s.data := by
    change Match _ (init [216, 2576] [(.rsp, .ptr 0 8), (.rsi, .ptr 1 0)]) _
    exact match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hf.rsp,
      by change reg s.data .rsi = reg m .rsi + 0#64; rw [BitVec.add_zero, hr .rsi (by simp)], trivial⟩
      trivial trivial trivial
  have hpw' := wordAt_congr (d' := s.data.dmem) hpw fun i hi ↦ by
    rw [off, addr_add]
    exact hf.get?_arg hS hin (by simp) _ (by change 32 + i < 2576; omega)
  have hload : env.load 1 32 8 = g.p.size.toUInt64.toBitVec :=
    loadWord (show env.regions[1]? = some (reg m .rsi, gluedBytes) from rfl) hpw'
  have hnext : b0Offset + (b0a.length + b0b.length) = b1Offset := by native_decide
  refine exec_at hsplit.2 run_b0b hwf1
    (by intro _ _; rw [Env.ofMachine_ret, Nat.add_assoc (k + b0Offset), Nat.add_assoc k b0Offset, hnext])
    hp0 hm0 fun s1 hm1 hp1 ↦ ?_
  rw [Nat.add_assoc (k + b0Offset), Nat.add_assoc k b0Offset, hnext] at hp1
  have hfoot := after_eq run_b0b ▸ b0b_foot
  have hsp1 := rsp_call hm1 hfoot.2.1
  have hk := fun p h ↦ hm1.kept hwf1 p (hf.kept p h)
  have hget {a n} (ha : WhirIn m a n N) : ∀ i < n,
      s1.data.dmem.get? (a + BitVec.ofNat 64 i) = m.dmem.get? (a + BitVec.ofNat 64 i) :=
    fun i hi ↦ (get?_of_frame hm1 hwf1 rfl
      (fun w h ↦ ⟨(hfoot.2.2 w h).1, le_trans (hfoot.2.2 w h).2 (by native_decide)⟩) hS frame_le ha.2 ha.1.2 i hi).trans
      (hf.get?_arg hS ha (by simp) i hi)
  have h0 : reg s1.data .rdi = loc m 136 := hm1.regs .rdi _ rfl
  have h1 : reg s1.data .rsi = off (reg m .rsi) 40 := by
    refine (hm1.regs .rsi _ rfl).trans ?_
    simp only [Sym.eval, SBool.eval, CmpOp.apply, low_W64, hload, hlt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rfl
  have h2 : reg s1.data .rdx = g.p.size.toUInt64.toBitVec := by
    refine (hm1.regs .rdx _ rfl).trans ?_
    simp only [Sym.eval, SBool.eval, CmpOp.apply, low_W64, hload, hlt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have h3 : reg s1.data .rcx = reg m .rdx := (hm1.regs .rcx _ rfl).trans (hr .rdx (by simp))
  have h4 : reg s1.data .r8 = reg m .rcx := (hm1.regs .r8 _ rfl).trans (hr .rcx (by simp))
  have hpIn : WhirIn m (off (reg m .rsi) 40) (24 * g.p.size) N := WhirIn.sub hin hpSz
  have ht1 : EqEvalPre s1.data := by
    rw [EqEvalPre, h1, h2, h3, h4]
    refine ⟨stackOk_callee hS hk hsp1 eq_le, ?_, sliceOk_callee hsx hS hk hsp1 eq_le, ?_, ?_, ?_⟩
    · rw [SliceOk, hp64]; exact whirIn_callee hpIn hS hk hsp1 eq_le
    · rw [EWResultOk, h0]; exact localIn hS hk hsp1 (by native_decide) (by native_decide) (by native_decide) eq_le
    · rw [EWResultApart, h0, hp64]; exact apart_loc_arg hS hpIn.2 (by native_decide) (by native_decide)
    · rw [EWResultApart, h0]; exact apart_loc_arg hS hsx.2 (by native_decide) (by native_decide)
  refine callLocal heq hf hS eq_le (o := 136) (n := 24) (by native_decide) (by native_decide) hwf1 hm0 hm1 hp1
    hfoot ht1 (fun _ ⟨_, hs, hv⟩ ↦ ⟨hv, h0 ▸ hs⟩) fun s2 hp2 hf2 ⟨hv, hs, hsv⟩ ↦ ?_
  have hp' : slice s1.data (off (reg m .rsi) 40) g.p.size.toUInt64.toBitVec = g.p := by
    unfold slice
    rw [hp64, NativeRustcVm.ewsOf_congr (d := m.dmem) (hget hpIn)]
    rw [show off (reg m .rsi) 32 + 8#64 = off (reg m .rsi) 40 from addr_add _ 32 8] at hps
    have hews := NativeRustcVm.ewsOf_of_ewsAt hps
    rw [Array.length_toList] at hews
    rw [hews, Array.toArray_toList]
  have hx' : slice s1.data (reg m .rdx) (reg m .rcx) = point m := by
    simp only [point, slice, NativeRustcVm.ewsOf_congr (d := m.dmem) (hget hsx)]
  rw [h0, h1, h2, h3, h4, hp', hx'] at hv
  rw [h0] at hs
  have ho := wordAt_of_write hm1 (r := 0) (o := 24) rfl (by native_decide) (v := .reg .rdi) (by native_decide)
  have ho1 : WordAt s1.data.dmem (loc m 24) (.ofBitVec (reg m .rdi)) := by
    change WordAt _ _ (.ofBitVec (reg s.data .rdi)) at ho
    rwa [hr .rdi (by simp)] at ho
  have hr13 : reg s1.data .r13 = g.p.size.toUInt64.toBitVec := by
    refine (hm1.regs .r13 _ rfl).trans ?_
    simp only [Sym.eval, SBool.eval, CmpOp.apply, low_W64, hload, hlt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  exact induced hp hind hmul hsq hpre0 hp2 hf2
    (wordAt_congr ho1 (localKeep hS hsp1 eq_le hs (o := 24) (len := 8) (by native_decide) (by native_decide) (by native_decide) (by native_decide))) hv
    ((hsv.1 .r12 rfl).trans ((hm1.regs .r12 _ rfl).trans (hr .rcx (by simp))))
    ((hsv.1 .r13 rfl).trans hr13) ((hsv.1 .r14 rfl).trans ((hm1.regs .r14 _ rfl).trans (BitVec.add_zero _)))
    ((hsv.1 .r15 rfl).trans ((hm1.regs .r15 _ rfl).trans (hr .rdx (by simp))))

end
end NativeRustcVmX64.Whir.GluedEval

/-- info: 'NativeRustcVmX64.Whir.GluedEval.gluedEval_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NativeRustcVmX64.Whir.GluedEval.gluedEval_spec
