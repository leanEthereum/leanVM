module

public import Bridge.NativeRustcVmArm.Code.Vm.TStateSampleChallenges.Names
public import NativeRustcVmArm.Whir.NextLevel.Entry
public import NativeRustcVmArm.Bus.GkrModel

/-! Read the workspace argument and sample the point directly into the next glued slot. -/

namespace NativeRustcVmArm.Whir.NextLevel

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmArm.Ring NativeRustcVm.Whir LeanVM.Parameters NativeRustcVmArm.Vm.NextLevel
open NativeRustcVm (WordAt EWAt BufEWAt EWsAt)
open NativeRustcVmArm.Arrays (wf_one add_ofNat_zero pc_cond)

public section

variable [Host] {a : NativeRustcVm.Region} {s : TState} {level : Whir.Level} {w : WhirStateW}
  {m0 : MachineData} {k : Nat}

private theorem splitBlock {b : List Directive} {i n : Nat}
    (h : b.IsInfixAt Host.prog i) (hn : (b.take n).length = n) :
    (b.take n).IsInfixAt Host.prog i ∧ (b.drop n).IsInfixAt Host.prog (i + n) := by
  rw [← List.take_append_drop n b] at h
  simpa only [hn] using h.append

omit [Host] in
private theorem not_hi {x y : BitVec 64} (h : x.toNat ≤ y.toNat) :
    ¬(!x.ult y && !(x == y)) = true := by
  by_cases e : x = y
  · simp [e]
  · have he : x.toNat ≠ y.toNat := fun h' ↦ e (BitVec.eq_of_toNat_eq h')
    have hl : x.ult y = true := by simpa [BitVec.ult] using Nat.lt_of_le_of_ne h he
    simp [hl]

/-- The state after sampling the out-of-domain coordinates. -/
structure AtPoint (a : NativeRustcVm.Region) (w : WhirStateW) (m0 st : MachineData)
    (pnt : Array EW) (ts0 : TState) : Prop where
  frame : NFr m0 st
  regs : Regs m0 st
  workspace : st.regs.X20.toBitVec = pA m0
  slot : st.regs.X26.toBitVec = gA m0 w
  state : WhirStateAt st.dmem (pA m0) w
  point : BufEWAt st.dmem (off (gA m0 w) 32) stackCap pnt.toList
  ts : TStateAt st.dmem (tA m0) a ts0
  openings : OpenOk a ts0

/-- The checked slot and point length suffice for all writes of the point sample. -/
theorem head (hp : Placed code k) (h : NextLevelPre a s level w m0)
    (hsc : ∀ a s, Spec (Labels.label NativeRustcVmArm.Vm.TStateSampleChallenges.entryLabel)
      (SampleChallengesPre a s) (SampleChallengesPost a s))
    {st : MachineState} {s1 : TState} (hpc : st.pc = Host.addrOf (k + b2Offset))
    (hf : NFr m0 st.data) (hr : Regs m0 st.data)
    (harg : WordAt st.data.dmem m0.regs.SP.toBitVec (whirStackArg m0 0))
    (hw : WhirStateAt st.data.dmem (pA m0) w) (hts : TStateAt st.data.dmem (tA m0) a s1)
    (hoo : OpenOk a s1)
    (cont : ∀ st point s2, st.pc = Host.addrOf (k + b5Offset) → AtPoint a w m0 st.data point s2 →
      (sampleChallenges (mu m0)).run s1 = some (point, s2) →
      Eventually (step1 Host.exe) (Goal a s level w m0) st) :
    Eventually (step1 Host.exe) (Goal a s level w m0) st := by
  have d := input h
  have c := ctx h
  let es := [(m0.regs.SP.toBitVec, 8)]
  have wfs : (Env.ofMachine st.data es).WF := wf_one (fun i hi ↦ hf.kept _ (d.arg.1 i hi)) d.arg.2
  have ms : Match (Env.ofMachine st.data es) argS st.data :=
    match_ofMachine ⟨rfl, fun _ ↦ d.transcript.1.1, trivial⟩
      (by
        change st.data.regs.SP.toBitVec = m0.regs.SP.toBitVec + BitVec.ofInt 64 (-272)
        rw [hf.sp]
        simp only [base]
        bv_omega) trivial trivial trivial trivial
  obtain ⟨hb2a, hb2b⟩ := splitBlock (n := 1) (inf hp b2_in_code (by simp [b2])) (by native_decide)
  refine exec_at hb2a run_b2a wfs hpc ms fun st2 hm2 hpc2 ↦ ?_
  have hf2 := hf.ofBlock ms hm2 wfs rfl rfl rfl (by native_decide)
  have hd2 : st2.data.dmem = st.data.dmem := hm2.dmem_eq wfs rfl
  have hr2 : Regs m0 st2.data := ⟨(Match.reg_eq (r := .X19) ms hm2 rfl rfl).trans hr.x19,
    (Match.reg_eq (r := .X21) ms hm2 rfl rfl).trans hr.x21, (Match.reg_eq (r := .X22) ms hm2 rfl rfl).trans hr.x22,
    (Match.reg_eq (r := .X23) ms hm2 rfl rfl).trans hr.x23, (Match.reg_eq (r := .X24) ms hm2 rfl rfl).trans hr.x24,
    (Match.reg_eq (r := .X25) ms hm2 rfl rfl).trans hr.x25⟩
  have h20 : st2.data.regs.X20.toBitVec = pA m0 :=
    (hm2.regs .X20 _ rfl).trans (load_word (by
      change WordAt st.data.dmem (m0.regs.SP.toBitVec + BitVec.ofNat 64 0) _
      rwa [add_ofNat_zero]))
  let ew := [(pA m0, whirBytes)]
  have wfw : (Env.ofMachine st2.data ew).WF := wf_one (fun i hi ↦ hf2.kept _ (d.output.1.1 i hi)) d.output.1.2.1
  have mw : Match (Env.ofMachine st2.data ew) stateS st2.data :=
    match_ofMachine ⟨rfl, nofun, trivial⟩ rfl
      ⟨h20.trans (BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial
  refine exec_at hb2b run_b2b wfw hpc2 mw fun st3 hm3 hpc3 ↦ ?_
  have hf3 := hf2.ofBlock mw hm3 wfw rfl rfl rfl (by native_decide)
  have hd3 := (hm3.dmem_eq wfw rfl).trans hd2
  have r3 := hr2.of_cs (fun r hr ↦ by cases r <;>
    first | contradiction | exact Match.reg_eq mw hm3 rfl rfl)
  have h203 : st3.data.regs.X20.toBitVec = pA m0 :=
    (congrArg UInt64.toBitVec (Match.reg_eq (r := .X20) mw hm3 rfl rfl)).trans h20
  have loadG : (Env.ofMachine st2.data ew).load 0 752 8 = w.glued.size.toUInt64.toBitVec :=
    load_word (by change WordAt st2.data.dmem (off (pA m0) 752) _; rw [hd2]; exact hw.glued_len)
  have h83 : st3.data.regs.X8.toBitVec = w.glued.size.toUInt64.toBitVec :=
    (hm3.regs .X8 _ rfl).trans loadG
  have hgl : w.glued.size < 5 := d.glued
  have hnG : w.glued.size.toUInt64.toBitVec.toNat = w.glued.size := toNat_toUInt64' (by omega)
  simp only [PcOk, List.length_drop, b2_length, b2Length] at hpc3
  sym_simp at hpc3
  have hpc3 := (pc_cond hpc3).2 (by
    rw [loadG]
    exact not_hi (by rw [hnG]; change w.glued.size ≤ 4; omega))
  refine blk hp h b3_in_code (by simp [b3]) run_b3 (wfF h hf3) (mF h hf3)
    (by native_decide) rfl (by native_decide) hf3 hpc3 fun st4 hm4 hpc4 hf4 _ ↦ ?_
  have hd4 := (hm4.dmem_eq (wfF h hf3) rfl).trans hd3
  have e4 (r : XReg) : st4.data.regs.getXReg r = st3.data.regs.getXReg r := by
    cases r <;> exact Match.reg_eq (mF h hf3) hm4 rfl rfl
  have r4 := r3.of_cs fun r _ ↦ e4 r
  simp only [PcOk, b3_length, b3Length] at hpc4
  sym_simp at hpc4
  have hpc4 := (pc_cond hpc4).2 (by
    simp only [Env.ofMachine_regs, show st3.data.regs.getXReg .X24 = _ from r3.x24]
    exact not_hi d.residual)
  obtain ⟨hb4a, hb4b⟩ := splitBlock (n := 6) (inf hp b4_in_code (by simp [b4])) (by native_decide)
  refine exec_at hb4a run_b4a (wfF h hf4) hpc4 (mF h hf4) fun st5 hm5 hpc5 ↦ ?_
  have hf5 := hf4.ofBlock (mF h hf4) hm5 (wfF h hf4) rfl rfl rfl (by native_decide)
  have hd5 := (hm5.dmem_eq (wfF h hf4) rfl).trans hd4
  have r5 : Regs m0 st5.data := ⟨(Match.reg_eq (r := .X19) (mF h hf4) hm5 rfl rfl).trans r4.x19,
    (Match.reg_eq (r := .X21) (mF h hf4) hm5 rfl rfl).trans r4.x21,
    (Match.reg_eq (r := .X22) (mF h hf4) hm5 rfl rfl).trans r4.x22,
    (Match.reg_eq (r := .X23) (mF h hf4) hm5 rfl rfl).trans r4.x23,
    (Match.reg_eq (r := .X24) (mF h hf4) hm5 rfl rfl).trans r4.x24,
    (Match.reg_eq (r := .X25) (mF h hf4) hm5 rfl rfl).trans r4.x25⟩
  have h205 : st5.data.regs.X20.toBitVec = pA m0 :=
    (congrArg UInt64.toBitVec ((Match.reg_eq (r := .X20) (mF h hf4) hm5 rfl rfl).trans (e4 .X20))).trans h203
  have h265 : st5.data.regs.X26.toBitVec = gA m0 w := by
    have he := hm5.regs .X26 gSym rfl
    simp only [gSym] at he
    sym_simp at he
    simp only [Env.ofMachine_regs] at he
    change (st5.data.regs.getXReg .X26).toBitVec = _
    rw [he, e4 .X8, e4 .X20, show (st3.data.regs.getXReg .X8).toBitVec = _ from h83,
      show (st3.data.regs.getXReg .X20).toBitVec = _ from h203]
    apply BitVec.eq_of_toNat_eq
    rw [g_nat h]
    have hpw : (pA m0).toNat + whirBytes ≤ 2 ^ 64 := d.output.1.2.1
    have hb := slot_bound h
    simp only [BitVec.toNat_add, BitVec.toNat_mul, hnG, BitVec.toNat_ofNat]
    simp only [Nat.mod_eq_of_lt (by decide : 2576 < 2 ^ 64), Nat.mod_eq_of_lt (by decide : 760 < 2 ^ 64)]
    rw [Nat.mod_eq_of_lt (by omega : w.glued.size * 2576 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : w.glued.size * 2576 + (pA m0).toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : w.glued.size * 2576 + (pA m0).toNat + 760 < 2 ^ 64)]
    omega
  have hx05 : st5.data.regs.X0.toBitVec = tA m0 := (hm5.regs .X0 _ rfl).trans (congrArg UInt64.toBitVec r4.x22)
  have hx25 : st5.data.regs.X2.toNat = mu m0 := by
    exact congrArg BitVec.toNat ((hm5.regs .X2 _ rfl).trans (congrArg UInt64.toBitVec r4.x24))
  have hx15 : st5.data.regs.X1.toBitVec = off (gA m0 w) 40 := by
    have e1 := hm5.regs .X1 _ rfl
    have e26 := hm5.regs .X26 _ rfl
    sym_simp at e1 e26
    change (st5.data.regs.getXReg .X1).toBitVec = _
    rw [e1, ← show (760#64 + 40#64) = 800#64 by native_decide, ← BitVec.add_assoc, ← e26]
    exact congrArg (· + 40#64) h265
  let eg := [(base m0 272, 272), (gA m0 w, 2576)]
  have wfg : (Env.ofMachine st5.data eg).WF :=
    Env.wf_of ⟨⟨frMapped h hf5, frNoWrap h⟩,
      ⟨fun i hi ↦ hf5.kept _ ((g_out h).1.1 i hi), (g_out h).1.2.1⟩, trivial⟩
      (List.pairwise_pair.mpr (NativeRustcVm.Apart.symm
        (NativeRustcVmArm.Ring.apart_frame c.hN (by native_decide) (g_out h).1.2.2.2.2.1)))
  have mg : Match (Env.ofMachine st5.data eg) pointS st5.data :=
    match_ofMachine ⟨rfl, fun _ ↦ frAligned h, rfl, nofun, trivial⟩
      (by change st5.data.regs.SP.toBitVec = base m0 272 + BitVec.ofInt 64 0; rw [hf5.sp]; exact (BitVec.add_zero _).symm)
      ⟨h265.trans (BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial
  refine exec_at hb4b run_b4b wfg hpc5 mg fun st6 hm6 hpc6 ↦ ?_
  have hw6 : frameWrites (after (b4.drop 6) pointS) 272 slots [1] = true := by rw [after_eq run_b4b]; native_decide
  rw [after_eq run_b4b] at hw6
  have wg (i : Nat) (hi : i < 2576) : outs m0 (gA m0 w + BitVec.ofNat 64 i) :=
    Or.inr (g_in h (NativeRustcVm.inRange_add hi (by native_decide)))
  have hf6 : NFr m0 st6.data := Fr.ofBlockW hf5 mg hm6 wfg rfl rfl (by native_decide) rfl (by native_decide) c.hN slots_le'
    (writeOk_of hm6 hw6 (fun r hr b sz hb i hi ↦ by
      have er : r = 1 := by simpa using hr
      subst r
      change eg[1]? = some (b, sz) at hb
      have ee : (gA m0 w, 2576) = (b, sz) := Option.some.inj hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj ee
      exact wg i hi))
  have hs6 : SameOutside st5.data.dmem st6.data.dmem (InRange (gA m0 w) 2576) := by
    intro q hq
    refine hm6.get?_mem0 wfg fun ⟨wr, hwr, b, sz, hb, hlo, hhi⟩ ↦ hq ?_
    have ew : wr.r = 1 ∧ wr.off + wr.n ≤ 2576 := (show ∀ wr ∈ (after (b4.drop 6) pointS).mem,
      wr.r = 1 ∧ wr.off + wr.n ≤ 2576 by rw [after_eq run_b4b]; native_decide) wr (after_eq run_b4b ▸ hwr)
    rw [ew.1] at hb
    have ee : (gA m0 w, 2576) = (b, sz) := Option.some.inj hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ee
    apply (Sym.inRange_iff (g_out h).1.2.1).2
    omega
  have hws6 := state_keep h hs6 (hd5.symm ▸ hw) (fun _ hg _ ↦ hg)
  have ht6 : TStateAt st6.data.dmem (tA m0) a s1 := by
    refine (hd5.symm ▸ hts).frame (hm6.kept wfg) (fun q hq ↦ ⟨workspace_not_t h (g_in h hq), ?_⟩) hs6
    exact NativeRustcVm.Apart.not_inRange d.output.1.2.2.2.1 d.output.1.2.1 d.ts.footprint.2.1.2 (g_in h hq)
  have e6 (r : XReg) (hr : calleeSaved r = true) (hr26 : r ≠ .X26) :
      st6.data.regs.getXReg r = st5.data.regs.getXReg r := by
    cases r <;> first | contradiction | exact Match.reg_eq mg hm6 rfl rfl
  have r6 := r5.of_cs (fun r hr ↦ by cases r <;>
    first | contradiction | exact Match.reg_eq mg hm6 rfl rfl)
  have hx06 : st6.data.regs.X0.toBitVec = tA m0 := (hm6.regs .X0 _ rfl).trans hx05
  have hx16 : st6.data.regs.X1.toBitVec = off (gA m0 w) 40 := (hm6.regs .X1 _ rfl).trans hx15
  have hx26 : st6.data.regs.X2.toNat = mu m0 := (congrArg BitVec.toNat (hm6.regs .X2 _ rfl)).trans hx25
  have h266 : st6.data.regs.X26.toBitVec = gA m0 w := (hm6.regs .X26 _ rfl).trans (BitVec.add_zero _)
  have hlen : WordAt st6.data.dmem (off (gA m0 w) 32) (mu m0).toUInt64 := by
    have he := NativeRustcVmArm.Layout.Match.wordAt_write hm6 (r := 1) (o := 32) rfl (by native_decide)
      (v := .reg .X24) (by native_decide)
    have he' : (mu m0).toUInt64 = m0.regs.X7 := UInt64.ofNat_toNat
    rw [he']
    simpa only [Sym.eval, Env.ofMachine_regs, show st5.data.regs.getXReg .X24 = _ from r5.x24,
      UInt64.ofBitVec_toBitVec] using he
  have hle : 272 + sampleChallengesStack ≤ nextLevelStack := by native_decide
  have hout : WhirOut st6.data (tA m0) a (off (gA m0 w) 40) (24 * mu m0) sampleChallengesStack :=
    whirOut' h hf6 hle (whirOut_sub (g_out h) (by have hm : mu m0 ≤ 30 := d.residual; omega))
  have oldPoint : ∀ q, InRange (off (gA m0 w) 40) (24 * mu m0) q → InRange (gA m0 w) 2576 q :=
    fun _ hq ↦ NativeRustcVm.InRange.of_sub hq (g_out h).1.2.1 (by have hm : mu m0 ≤ 30 := d.residual; omega)
  simp only [List.length_drop, b4_length, b4Length, Nat.add_assoc] at hpc6
  refine ncall c hf6 hle (o := 0) (n := 0) (by native_decide) (hsc a s1) hpc6 ?_
    (fun m' hq ↦ ⟨NativeRustcVm.SameOutside.mono hq.2.1 fun q hq' ↦ ?_, hq.2.2⟩)
    fun m7 hf7 hq _ hcs ↦ ?_
  · exact ⟨c.stackOk hf6 hle, c.rcAt hf6 hle, hx06.symm ▸ ht6, hx06.symm ▸ c.tstateOk hf6 hle,
      by rw [hx06, hx16, hx26]; exact hout.1⟩
  · rcases hq' with hg | ht | hs
    · exact .inr (.inr (.inr (g_in h (oldPoint _ (by rwa [hx16, hx26] at hg)))))
    · exact .inr (.inr (.inl (hx06 ▸ ht)))
    · exact .inl hs
  · obtain ⟨⟨xs, ts, hmodel, hxs, ht⟩, hs7, -⟩ := hq
    rw [hx26] at hmodel
    rw [hx16] at hxs
    rw [hx06] at ht
    have hlen' : WordAt m7.dmem (off (gA m0 w) 32) (mu m0).toUInt64 := by
      refine NativeRustcVm.BytesAt.of_sameOutside hlen hs7 fun j hj hq ↦ ?_
      rw [NativeRustcVm.length_wordBytes] at hj
      have hg : (gA m0 w).toNat + 2576 ≤ 2 ^ 64 := (g_out h).1.2.1
      have hzg : (off (gA m0 w) 32).toNat + 8 ≤ 2 ^ 64 := NativeRustcVm.NoWrap.sub hg (by native_decide)
      have hgi := NativeRustcVm.InRange.of_sub (NativeRustcVm.inRange_add hj (by native_decide)) hg (by decide : 32 + 8 ≤ 2576)
      rcases hq with hq | hq | hq
      · rw [hx16, hx26] at hq
        exact NativeRustcVm.Apart.not_inRange (by
          left
          have he32 := NativeRustcVm.toNat_add_ofNat (a := gA m0 w) (i := 32) (by omega)
          have he40 := NativeRustcVm.toNat_add_ofNat (a := gA m0 w) (i := 40) (by omega)
          change (off (gA m0 w) 32).toNat + 8 ≤ (off (gA m0 w) 40).toNat
          rw [he32, he40]) hzg hout.1.2.1 (NativeRustcVm.inRange_add hj (by native_decide)) hq
      · exact workspace_not_t h (g_in h hgi) (hx06 ▸ hq)
      · exact workspace_not_callee h hf6 hle (g_in h hgi) hq
    have hw7 := state_keep h hs7 hws6 fun q hq hprefix ↦ by
      have hb := slot_bound h
      have hpW : (pA m0).toNat + whirBytes ≤ 2 ^ 64 := d.output.1.2.1
      have hpP : (pA m0).toNat + (760 + 2576 * w.glued.size) ≤ 2 ^ 64 := by omega
      have hwq := NativeRustcVm.InRange.mono hprefix hpP hpW (by rfl) (by omega)
      rcases hq with hq | hq | hq
      · exact oldPoint q (by rwa [hx16, hx26] at hq)
      · exact (workspace_not_t h hwq (hx06 ▸ hq)).elim
      · exact (workspace_not_callee h hf6 hle hwq hq).elim
    have hsize := NativeRustcVmArm.Bus.Gkr.sampleChallenges_size hmodel
    have hbuf : BufEWAt m7.dmem (off (gA m0 w) 32) stackCap xs.toList := by
      refine ⟨by simpa [hsize] using d.residual, ?_, ?_⟩
      · simpa only [Array.length_toList, hsize] using hlen'
      · simpa only [off_off] using hxs
    exact cont ⟨m7, _⟩ xs ts rfl ⟨hf7, r6.of_cs hcs,
      (congrArg UInt64.toBitVec ((hcs .X20 rfl).trans (e6 .X20 rfl (by native_decide)))).trans h205,
      (congrArg UInt64.toBitVec (hcs .X26 rfl)).trans h266, hw7, hbuf, ht,
      OpenOk.keep (NativeVm.Math.KeepsRoots.sampleChallenges _) hmodel hoo⟩ hmodel

end

end NativeRustcVmArm.Whir.NextLevel
