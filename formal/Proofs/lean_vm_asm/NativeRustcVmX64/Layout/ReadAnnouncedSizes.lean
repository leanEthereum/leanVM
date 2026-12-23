module

public import NativeRustcVmX64.Layout.ReadAnnouncedSizes.Rows
public import Bridge.NativeRustcVmX64.Code.Vm.BuildLayout.Names
public import Bridge.NativeRustcVmX64.Code.Vm.Memset.Names
public import Bridge.NativeRustcVmX64.Code.Vm.ReadAnnouncedSizes.Names
public import Bridge.NativeRustcVmX64.Code.Vm.TStateReadScalars.Names

/-! Native announced sizes: zero the scalar buffer, read eight cubic elements, check both high
limbs of every scalar, and pass their low limbs to `build_layout`. -/

namespace NativeRustcVmX64.Layout.ReadAnnouncedSizes

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.ReadAnnouncedSizes NativeVm.Model
open NativeRustcVm.Layout NativeRustcVm.Transcript NativeRustcVmX64.Transcript
open NativeRustcVmX64.Tables.Body NativeRustcVmX64.Sumcheck
open NativeVm.Math.Layout (readAnnouncedSizes_run)

public section

variable [Host] {k : Nat}

/-- The placed x86-64 `read_announced_sizes`, including its initial GOT call. -/
theorem readAnnouncedSizes_spec (hp : Placed code k)
    (hms : Spec (Labels.label NativeRustcVmX64.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    (hrs : ∀ a s, Spec (Labels.label NativeRustcVmX64.Vm.TStateReadScalars.entryLabel) (ReadScalarsPre a s) (ReadScalarsPost a s))
    (hbl : ∀ bc, Spec (Labels.label NativeRustcVmX64.Vm.BuildLayout.entryLabel) (BuildLayoutPre bc) (BuildLayoutPost bc))
    (bc : Nat) (a : NativeRustcVm.Region) (s : TState) :
    Spec (Labels.label NativeRustcVmX64.Vm.ReadAnnouncedSizes.entryLabel) (ReadAnnouncedSizesPre bc a s)
      (ReadAnnouncedSizesPost bc a s) := by
  intro m0 h
  show Eventually (step1 Host.exe) (Goal bc a s m0) _
  obtain ⟨-, -, -, hts0, -⟩ := pre_parts h
  have c := ctx h
  rw [lbl_entry hp]
  let zs := off (fb m0) 56
  let rz := (Host.addrOf (k + b0Offset + b0.length)).toBitVec
  let ez := frameEnv m0 m0 288 [(gotAddr "memset", 8)] (fun _ ↦ 0) rz
  have hg := pre_got h
  have hslot := hg.1 "memset" (by simp)
  have hwfz : ez.WF := frame_wf ⟨frame_mapped c.stack F_le, c.noWrap_frame⟩
    (by intro x hx; obtain rfl := List.mem_singleton.mp hx
        exact ⟨hg.mapped (by simp), hslot.2.1⟩)
    (List.pairwise_pair.mpr (apart_frame hslot.2.2.1 c.spN F_le).symm)
  have hmz : Match ez entryS m0 := by
    apply Match.withKnownBytes
    · exact match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨match_rsp, trivial⟩ trivial trivial
        ⟨by simp [Sym.eval, Env.base, gotAddr], trivial⟩
    · intro i hi
      rw [Nat.zero_add]
      change m0.dmem.get? (gotAddr "memset" + BitVec.ofNat 64 i) = _
      exact hg.byte (by simp : "memset" ∈ ["memcpy", "memset"]) hi
  refine exec_then (infix_of b0_in_code (by simp [b0]) hp) exit_b0 hwfz (fun _ _ ↦ rfl) hmz
    fun st0 hm0 hpc0 ↦ ?_
  obtain ⟨hpro, hw, xdi, xdx, x12, x13, xbx, x15, x14⟩ := ok_b0
  have hfr0 : Frame m0 288 slots 0 st0.data :=
    Frame.of_prologue Frame.entry hwfz hm0 hpro slots_le slots_cs
  have hs0 := same_block hwfz hm0 (writesIn_of_pro hpro) (belowRet_of_pro hpro)
    (by decide : WrOk (after b0 entryS) [] = true) (X := fun _ ↦ False) nofun
  have hb0 : Bod m0 0 st0.data :=
    ⟨hfr0, hs0.mono (fun q hq ↦ .inr (hq.elim c.inRange_frame False.elim))⟩
  have hz0 : reg st0.data .rdi = zs := (hm0.regs .rdi _ xdi).trans (eval_ptr0 56)
  have hn0 : (reg st0.data .rdx).toNat = 192 := by
    show (st0.data.regs.get64 .rdx).toNat = _; rw [hm0.regs .rdx _ xdx]; rfl
  have hmsPre : MemsetPre st0.data := by
    have hat := at0 h hb0
    have ho := c.outOk_frame hat (show 288 + 0 ≤ NS from F_le) (o := 56) (n := 192) (by native_decide) (by native_decide)
    unfold MemsetPre
    rw [hz0, hn0]
    refine ⟨c.stackOk hat (show 288 + 0 ≤ NS from F_le), ho.1, ho.2.1, ?_⟩
    have hsp : stackBelow st0.data 0 = rspOf st0.data := by unfold stackBelow; simp
    simpa only [hsp, Nat.zero_add] using ho.2.2.2.2.1
  refine call_then hpc0 hms hmsPre fun stZ hpcZ hrspZ hpost ↦ ?_
  obtain ⟨-, -, hsoZ, hsvZ⟩ := hpost
  rw [hz0, hn0] at hsoZ
  have hAnnFrame : ∀ q, NativeRustcVm.InRange zs 192 q → NativeRustcVm.InRange (fb m0) 288 q :=
    fun q hq ↦ inRange_of_off (c.noWrap_frame.mono (by native_decide)) (by native_decide) hq
  have hAnnMiss : ∀ j, 248 ≤ j → j < 296 → ¬ NativeRustcVm.InRange zs 192 (off (fb m0) j) := by
    intro j h1 h2 hq
    have hq' : NativeRustcVm.InRange (off (fb m0) 56) 192 (off (fb m0) j) := hq
    rw [inRange_off_iff (by omega) (by native_decide)] at hq'; omega
  have hbZ : Bod m0 8 stZ.data := hb0.call_at hsvZ hrspZ hsoZ
    (fun q hq ↦ .inr (c.inRange_frame (hAnnFrame q hq)))
    (fun p hp i hi ↦ hAnnMiss _ (by have := slots_ge p hp; omega) (by have := slots_ge p hp; omega))
    (fun j hj ↦ hAnnMiss _ (by omega) (by omega))
  let ra := (Host.addrOf (k + b1Offset + b1.length)).toBitVec
  have hwfZ := wf0 h hbZ.fr.kept ra
  refine exec_at (infix_of b1_in_code (by simp [b1]) hp) exit_b1 hwfZ (fun _ _ ↦ rfl)
    (hpcZ.trans (addr_eq (by rw [Nat.add_assoc, b0_next]))) (match_mid hbZ ra) fun st1 hm1 hpc1 ↦ ?_
  obtain ⟨hmid, hW, -, ydi, ysi, ydx, hkeep⟩ := ok_b1
  have hb1 : Bod m0 0 st1.data := hbZ.step c.stack F_le hwfZ hm1 hmid slots_le hW nofun
  have hx0 : reg st1.data .rdi = tA m0 := (hm1.regs .rdi _ ydi).trans ((hsvZ.1 .r12 rfl).trans (hm0.regs .r12 _ x12))
  have hx1 : reg st1.data .rsi = zs := (hm1.regs .rsi _ ysi).trans ((hsvZ.1 .r13 rfl).trans
    ((hm0.regs .r13 _ x13).trans (eval_ptr0 56)))
  have hx2 : (reg st1.data .rdx).toNat = 8 := by
    rw [show reg st1.data .rdx = _ from hm1.regs .rdx _ ydx]; rfl
  have hbx : reg st1.data .rbx = lA m0 := (keeps_reg hm1 hkeep (by simp)).trans
    ((hsvZ.1 .rbx rfl).trans (hm0.regs .rbx _ xbx))
  have h15 : reg st1.data .r15 = reg m0 .rsi := (keeps_reg hm1 hkeep (by simp)).trans
    ((hsvZ.1 .r15 rfl).trans (hm0.regs .r15 _ x15))
  have h14 : reg st1.data .r14 = 0 := (keeps_reg hm1 hkeep (by simp)).trans
    ((hsvZ.1 .r14 rfl).trans (hm0.regs .r14 _ x14))
  have hat := at0 h hb1
  have hts1 : TStateAt st1.data.dmem (tA m0) a s := by
    have hp0 := same_block hwfz hm0 (writesIn_of_pro hpro) (belowRet_of_pro hpro)
      (by decide : WrOk (after b0 entryS) [] = true) (X := fun _ ↦ False) nofun
    have ht0 := ts_keep h hts0 (hm0.kept hwfz) hp0 fun q hq ↦ .inl (hq.elim c.inRange_frame False.elim)
    have htZ := ts_keep h ht0 hsvZ.2 hsoZ fun q hq ↦ .inl (c.inRange_frame (hAnnFrame q hq))
    have hp1 := same_block hwfZ hm1 (writesIn_of_mid hmid) (belowRet_of_mid hmid) hW (X := fun _ ↦ False) nofun
    exact ts_keep h htZ (hm1.kept hwfZ) hp1 fun q hq ↦ .inl (hq.elim c.inRange_frame False.elim)
  have hpre : ReadScalarsPre a s st1.data := by
    simp only [ReadScalarsPre]
    rw [hx0, hx1, hx2]
    refine ⟨c.stackOk hat le_rs, c.rcAt hat le_rs, hts1, c.tstateOk hat le_rs,
      c.outOk_frame hat le_rs (o := 56) (n := 24 * 8) (by native_decide) (by native_decide), ?_⟩
    apply got_callee (hg.symbols (by decide : ["memcpy"].Sublist ["memcpy", "memset"]))
      (fun l hl ↦ got_bytes h hb1 l (by simp_all)) hat.sp c.spN le_rs
    intro l hl a' ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact (hg.1 l (by simp_all)).2.2.2 _ (by simp)
    · exact (hg.1 l (by simp_all)).2.2.2 _ (by simp)
    · exact got_apart_frame hg c.stack (by simp_all) F_le (by dsimp only; native_decide)
    · exact (hg.1 l (by simp_all)).2.2.2 _ (by simp)
  refine call_then hpc1 (hrs a s) hpre fun st2 hpc2 hrsp2 hq2 ↦ ?_
  simp only [ReadScalarsPost] at hq2
  rw [hx0, hx1, hx2] at hq2
  obtain ⟨hok2, hxs2, hnext2, hso2, hsv2⟩ := hq2
  have hso2' : NativeRustcVm.SameOutside st1.data.dmem st2.data.dmem (fun q ↦
      NativeRustcVm.InRange zs 192 q ∨ NativeRustcVm.InRange (tA m0) tstateBytes q ∨
        NativeRustcVm.InRange (stackBelow st1.data readScalarsStack) readScalarsStack q) := hso2
  have hMiss : ∀ j, 248 ≤ j → j < 296 → ¬ (NativeRustcVm.InRange zs 192 (off (fb m0) j) ∨
      NativeRustcVm.InRange (tA m0) tstateBytes (off (fb m0) j) ∨
      NativeRustcVm.InRange (stackBelow st1.data readScalarsStack) readScalarsStack (off (fb m0) j)) := by
    intro j h1 h2 hz
    exact hz.elim (hAnnMiss j h1 h2) (fun hq ↦ hq.elim (fun hq' ↦ outs_frame h h2 (.inr hq'))
      (not_callee h hb1 le_rs h2))
  have hb2 : Bod m0 8 st2.data := by
    refine hb1.call_at hsv2 hrsp2 hso2' (fun q hq ↦ ?_)
      (fun p hp i hi ↦ hMiss _ (by have := slots_ge p hp; omega) (by have := slots_ge p hp; omega))
      (fun j hj ↦ hMiss _ (by omega) (by omega))
    rcases hq with hq | hq | hq
    · exact .inr (c.inRange_frame (hAnnFrame q hq))
    · exact .inl (.inr hq)
    · exact .inr (callee_stack h hb1 le_rs hq)
  have hwf2 := wf0 h hb2.fr.kept 0
  refine exec_at (infix_of b2_in_code (by simp [b2]) hp) exit_b2 hwf2 nofun
    (hpc2.trans (addr_eq (by rw [Nat.add_assoc, b1_next]))) (match_mid hb2 0) fun st3 hm3 hpc3 ↦ ?_
  obtain ⟨hmid3, hmem3, hk3⟩ := ok_b2
  obtain ⟨hb3, hd3⟩ := step0 h hb2 hwf2 hm3 hmid3 hmem3
  have hc : cAl.eval (frameEnv m0 st2.data 288 [] (fun _ ↦ 0) 0) = !((readScalars 8).run s).isSome := by
    rw [cAl_eval]
    show decide ((reg st2.data .rax).toNat % 256 = 0) = _
    rw [show (reg st2.data .rax).toNat % 256 = _ from hok2, okWord_test]
  simp only [PcOk] at hpc3
  cases hr : (readScalars 8).run s with
  | none =>
    refine fail_read hp h hb3 ((pc_true hpc3 (by rw [hc, hr]; rfl)).trans (lbl_14 hp))
      ((keeps_reg hm3 hk3 (by simp)).trans ((hsv2.1 .r14 rfl).trans h14)) ?_
    rw [readAnnouncedSizes_run, nTables_eq_six, show 2 + 6 = 8 from rfl, hr]; rfl
  | some p =>
  obtain ⟨xs, s1⟩ := p
  have hpc3' : st3.pc = Host.addrOf (k + b3Offset) :=
    (pc_false hpc3 (by rw [hc, hr]; rfl)).trans (addr_eq (by rw [Nat.add_assoc, b2_next]))
  have hM : Mid a m0 xs s1 st3.data :=
    ⟨hb3, (keeps_reg hm3 hk3 (by simp)).trans ((hsv2.1 .rbx rfl).trans hbx),
      (keeps_reg hm3 hk3 (by simp)).trans ((hsv2.1 .r15 rfl).trans h15),
      by rw [hd3]; exact hxs2 xs s1 hr, NativeRustcVm.Sumcheck.readScalars_size hr,
      by rw [hd3]; exact hnext2 xs s1 hr⟩
  have hsz := hM.size
  obtain ⟨o3, o4, o5, o6, o7, o8, o9, o10⟩ := ok_b3_b10
  refine check h (infix_of b3_in_code (by simp [b3]) hp) exit_b3 o3 hpc3' hM
    (hM.word (i := 0) (by native_decide)).2.1 (hM.word (i := 0) (by native_decide)).2.2
    (fun st' hpc' hM' hv ↦ fail_high hp h hM'.bd (hpc'.trans (lbl_13 hp))
      (run_none_high hr (by omega) hv)) fun st hpc hM h0 ↦ ?_
  replace hpc : st.pc = Host.addrOf (k + b4Offset) :=
    hpc.trans (addr_eq (by rw [Nat.add_assoc, b3_next]))
  refine check h (infix_of b4_in_code (by simp [b4]) hp) exit_b4 o4 hpc hM
    (hM.word (i := 1) (by native_decide)).2.1 (hM.word (i := 1) (by native_decide)).2.2
    (fun st' hpc' hM' hv ↦ fail_high hp h hM'.bd (hpc'.trans (lbl_13 hp))
      (run_none_high hr (by omega) hv)) fun st hpc hM h1 ↦ ?_
  replace hpc : st.pc = Host.addrOf (k + b5Offset) :=
    hpc.trans (addr_eq (by rw [Nat.add_assoc, b4_next]))
  refine check h (infix_of b5_in_code (by simp [b5]) hp) exit_b5 o5 hpc hM
    (hM.word (i := 2) (by native_decide)).2.1 (hM.word (i := 2) (by native_decide)).2.2
    (fun st' hpc' hM' hv ↦ fail_high hp h hM'.bd (hpc'.trans (lbl_13 hp))
      (run_none_high hr (by omega) hv)) fun st hpc hM h2 ↦ ?_
  replace hpc : st.pc = Host.addrOf (k + b6Offset) :=
    hpc.trans (addr_eq (by rw [Nat.add_assoc, b5_next]))
  refine check h (infix_of b6_in_code (by simp [b6]) hp) exit_b6 o6 hpc hM
    (hM.word (i := 3) (by native_decide)).2.1 (hM.word (i := 3) (by native_decide)).2.2
    (fun st' hpc' hM' hv ↦ fail_high hp h hM'.bd (hpc'.trans (lbl_13 hp))
      (run_none_high hr (by omega) hv)) fun st hpc hM h3 ↦ ?_
  replace hpc : st.pc = Host.addrOf (k + b7Offset) :=
    hpc.trans (addr_eq (by rw [Nat.add_assoc, b6_next]))
  refine check h (infix_of b7_in_code (by simp [b7]) hp) exit_b7 o7 hpc hM
    (hM.word (i := 4) (by native_decide)).2.1 (hM.word (i := 4) (by native_decide)).2.2
    (fun st' hpc' hM' hv ↦ fail_high hp h hM'.bd (hpc'.trans (lbl_13 hp))
      (run_none_high hr (by omega) hv)) fun st hpc hM h4 ↦ ?_
  replace hpc : st.pc = Host.addrOf (k + b8Offset) :=
    hpc.trans (addr_eq (by rw [Nat.add_assoc, b7_next]))
  refine check h (infix_of b8_in_code (by simp [b8]) hp) exit_b8 o8 hpc hM
    (hM.word (i := 5) (by native_decide)).2.1 (hM.word (i := 5) (by native_decide)).2.2
    (fun st' hpc' hM' hv ↦ fail_high hp h hM'.bd (hpc'.trans (lbl_13 hp))
      (run_none_high hr (by omega) hv)) fun st hpc hM h5 ↦ ?_
  replace hpc : st.pc = Host.addrOf (k + b9Offset) :=
    hpc.trans (addr_eq (by rw [Nat.add_assoc, b8_next]))
  refine check h (infix_of b9_in_code (by simp [b9]) hp) exit_b9 o9 hpc hM
    (hM.word (i := 6) (by native_decide)).2.1 (hM.word (i := 6) (by native_decide)).2.2
    (fun st' hpc' hM' hv ↦ fail_high hp h hM'.bd (hpc'.trans (lbl_13 hp))
      (run_none_high hr (by omega) hv)) fun st hpc hM h6 ↦ ?_
  replace hpc : st.pc = Host.addrOf (k + b10Offset) :=
    hpc.trans (addr_eq (by rw [Nat.add_assoc, b9_next]))
  refine check h (infix_of b10_in_code (by simp [b10]) hp) exit_b10 o10 hpc hM
    (hM.word (i := 7) (by native_decide)).2.1 (hM.word (i := 7) (by native_decide)).2.2
    (fun st' hpc' hM' hv ↦ fail_high hp h hM'.bd (hpc'.trans (lbl_13 hp))
      (run_none_high hr (by omega) hv)) fun st hpc hM h7 ↦ ?_
  replace hpc : st.pc = Host.addrOf (k + b11Offset) :=
    hpc.trans (addr_eq (by rw [Nat.add_assoc, b10_next]))
  refine from11 hp hbl h hr (all_high_zero ?_) hpc hM
  intro i hi
  have hi8 : i < 8 := by omega
  interval_cases i <;> assumption

end
end NativeRustcVmX64.Layout.ReadAnnouncedSizes
