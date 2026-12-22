module

public import Bridge.NativeRustcVmArm.Code.Vm.SpongeWDuplex.Names
public import NativeRustcVmArm.Spec.Transcript
public import NativeRustcVmArm.Transcript.Squeeze.Exec
public meta import NativeRustcVmArm.Transcript.Squeeze.Exec

namespace NativeRustcVmArm.Transcript.Squeeze

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.SpongeWSqueeze
open NativeRustcVm.Transcript NativeVm.Model NativeRustcArm

public section

theorem squeeze_some {sp : SpongeW} {c : EW} (h : sp.ground = some c) :
    sp.squeeze = (c, { sp with ground := none }) := by
  simp only [SpongeW.squeeze, h]

theorem squeeze_none {sp : SpongeW} (h : sp.ground = none) :
    sp.squeeze = (SpongeW.challengeOf sp.duplex.state, sp.duplex) := by
  simp only [SpongeW.squeeze, h]

private theorem slots_le : ∀ p ∈ slots, p.1 + 8 ≤ 32 := by native_decide

variable [Host] {k : Nat}

private theorem finish {m d : MachineData} {S : SState} {st : MachineState}
    {p o : BitVec 64} {x y z : Sym} {sp : SpongeW} {c : EW} {next : Int64}
    (hf : Frame m 32 slots d) (hwf : (frameEnv m d 32 [(p, 368), (o, 24)]).WF)
    (hm : Match (frameEnv m d 32 [(p, 368), (o, 24)]) S st.data)
    (hpc : PcOk (frameEnv m d 32 [(p, 368), (o, 24)]) .ret next st) (hw : WriteResult S x y z)
    (hx : x.eval (frameEnv m d 32 [(p, 368), (o, 24)]) = c.c0.toBitVec)
    (hy : y.eval (frameEnv m d 32 [(p, 368), (o, 24)]) = c.c1.toBitVec)
    (hz : z.eval (frameEnv m d 32 [(p, 368), (o, 24)]) = c.c2.toBitVec)
    (hp : SpongeAt d.dmem p sp) (hpn : NoWrap p 368) (hon : NoWrap o 24) (hop : Apart o 24 p 368) :
    st.pc = retOf m ∧ NativeRustcVm.EWAt st.data.dmem o c ∧ SpongeAt st.data.dmem p sp ∧
      SameOutside d.dmem st.data.dmem (NativeRustcVm.InRange o 24) ∧ Saved m st.data := by
  obtain ⟨hepi, hw0, hw1, hw2, hws⟩ := hw
  obtain ⟨hsv, hsl⟩ := Frame.epilogue hf hwf hm hepi
  have hx30 : st.data.regs.X30 = m.regs.X30 := hsl (0, .X30) (List.mem_cons_self ..)
  have hs : SameOutside d.dmem st.data.dmem (NativeRustcVm.InRange o 24) :=
    sameOutside_region hwf hm rfl hws
  refine ⟨by simp only [PcOk] at hpc; rw [hpc]; simp only [retOf, hx30], ?_,
    hp.frame hpn (fun q hq h ↦ not_inRange_of_apart hop hon hpn hq h) hs, hs, hsv⟩
  refine ewAt_iff.mpr ⟨?_, ?_, ?_⟩
  · have h := wordAt_write hm (r := 2) (o := 0) rfl (by native_decide)
      (by simpa only [Nat.zero_add] using hw0)
    rwa [off_zero, hx] at h
  · have h := wordAt_write hm (r := 2) (o := 8) rfl (by native_decide) hw1
    rwa [hy] at h
  · have h := wordAt_write hm (r := 2) (o := 16) rfl (by native_decide) hw2
    rwa [hz] at h

/-- `SpongeW::squeeze` consumes a ground challenge or permutes, then stores all three limbs. -/
theorem squeeze_spec (hp : Placed code k)
    (hdup : ∀ sp, Spec (Labels.label NativeRustcVmArm.Vm.SpongeWDuplex.entryLabel)
      (DuplexPre sp) (DuplexPost sp)) (sp : SpongeW) :
    Spec (Labels.label NativeRustcVmArm.Vm.SpongeWSqueeze.entryLabel) (SqueezePre sp) (SqueezePost sp) := by
  rintro m0 ⟨hst, hrc, ⟨hmap, hnw, hapS, hapR⟩, hsp, hom, hon, hop, hos, hor⟩
  let p := m0.regs.X1.toBitVec
  let o := m0.regs.X0.toBitVec
  let fb := frameBase m0 32
  have hn := hst.2.1
  have hfnw : NoWrap fb 32 := frame_noWrap (m := m0) (F := 32) (by exact Nat.le_trans (by native_decide) hn)
  have hapF : Apart p 368 fb 32 := apart_frame hapS hn (by native_decide)
  have haoF : Apart o 24 fb 32 := apart_frame hos hn (by native_decide)
  have hpF : ∀ q, NativeRustcVm.InRange p 368 q → ¬ NativeRustcVm.InRange fb 32 q :=
    fun q hq ↦ not_inRange_of_apart hapF hnw hfnw hq
  have hwf0 : (frameEnv m0 m0 32 [(p, 368)]).WF :=
    Env.wf_of ⟨⟨frame_mapped (F := 32) hst (by native_decide), hfnw⟩, ⟨hmap, hnw⟩, trivial⟩
      (List.pairwise_pair.mpr (Apart.symm' hapF))
  have hm0 : Match (frameEnv m0 m0 32 [(p, 368)]) entryS m0 :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hst (by native_decide) (by native_decide), rfl, nofun, trivial⟩
      frameBase_add.symm ⟨known_ptr rfl rfl, trivial⟩ trivial trivial trivial
  unfold NativeRustcVmArm.Vm.SpongeWSqueeze.entryLabel
  rw [hp.label NativeRustcVmArm.Vm.SpongeWSqueeze.entry_at]
  refine exec_then (infix_of b0_in_code (by simp [b0]) hp) run_b0 hwf0 hm0 fun st1 hm1 hpc1 => ?_
  obtain ⟨hpro, hx1, hx19, hwt, hws⟩ := after_eq run_b0 ▸ ok_b0
  have hf1 : Frame m0 32 slots st1.data := Frame.of_prologue hwf0 hm1 hpro slots_le
  have hs1 : SameOutside m0.dmem st1.data.dmem (fun q ↦
      Touch p 368 (fun j ↦ 336 ≤ j ∧ j < 344) q ∨ NativeRustcVm.InRange fb 32 q) :=
    fun q hq ↦ hm1.get?_mem0 hwf0 fun hw ↦ hq (touch_of_written2 hwf0 rfl rfl (by native_decide) hws hw)
  have hA1' : Agree m0.dmem st1.data.dmem p spongeBytes (fun j ↦ 336 ≤ j ∧ j < 344) :=
    agree_of_sameOutside hnw (fun q hq h ↦ hpF q h hq) hs1
  have hA1 := hA1'.mono (fun j h ↦ h.1 : ∀ j, (336 ≤ j ∧ j < 344) → 336 ≤ j)
  have ht := wordAt_write hm1 (r := 1) (o := 336) rfl (by native_decide) hwt
  have hg1 : OptEWAt st1.data.dmem (off p 336) none := ht
  have hsp1 := hsp.with_ground hA1 hg1
  have hX1 : st1.data.regs.X1.toBitVec = p := (hm1.regs .X1 _ hx1).trans (eval_ptr rfl)
  have hX19 : st1.data.regs.X19.toBitVec = o := hm1.regs .X19 _ hx19
  have hframe : ∀ q, (Touch p 368 (fun j ↦ 336 ≤ j ∧ j < 344) q ∨ NativeRustcVm.InRange fb 32 q) →
      NativeRustcVm.InRange p 368 q ∨ NativeRustcVm.InRange (stackBelow m0 squeezeStack) squeezeStack q := by
    intro q hq
    rcases hq with hq | hq
    · exact Or.inl (inRange_of_touch hnw hq)
    · exact Or.inr (inRange_frame_stack hn (by native_decide) hq)
  have sourceWF {d : MachineData} (hk : Kept m0.dmem d.dmem) :
      (frameEnv m0 d 32 [(p, 368), (o, 24)]).WF := by
    refine Env.wf_of ⟨⟨Mapped.keeps (frame_mapped (F := 32) hst (by native_decide)) hk, hfnw⟩,
      ⟨Mapped.keeps hmap hk, hnw⟩, ⟨Mapped.keeps hom hk, hon⟩, trivial⟩ ?_
    refine List.Pairwise.cons (fun e he ↦ ?_) (List.pairwise_pair.mpr (Apart.symm' hop))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact Apart.symm' hapF
    · exact Apart.symm' haoF
  have hgr := hsp.ground
  simp only [PcOk] at hpc1
  sym_simp at hpc1
  cases hg : sp.ground with
  | some c =>
    rw [hg] at hgr
    obtain ⟨htag, hc⟩ := hgr
    have hl : (frameEnv m0 m0 32 [(p, 368)]).load 1 336 8 = (1 : UInt64).toBitVec :=
      load_ofMachine (o := 336) rfl htag
    rw [hl] at hpc1
    simp (config := { decide := true }) only [↓reduceIte] at hpc1
    have hwf1 := sourceWF hf1.kept
    have hm1' : Match (frameEnv m0 st1.data 32 [(p, 368), (o, 24)]) groundS st1.data :=
      match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hst (by native_decide) (by native_decide), rfl, nofun, rfl, nofun, trivial⟩
        (by rw [hf1.sp]; exact (eval_ptr rfl).symm)
        ⟨known_ptr rfl hX1, known_ptr rfl hX19, trivial⟩ trivial trivial trivial
    refine exec_at (infix_of b1_in_code (by simp [b1]) hp) run_b1 hwf1
      (hpc1.trans (by change Host.addrOf (k + (b0Offset + b0.length)) = _; rw [b0_next]))
      hm1' fun st2 hm2 hpc2 => ?_
    have hC : NativeRustcVm.EWAt st1.data.dmem (off p 344) c := by
      exact ewAt_agree hA1' (by native_decide) (fun i hi h ↦ by omega) (by rwa [off_off] at hc)
    obtain ⟨h0, h1, h2⟩ := ewAt_iff.mp hC
    rw [off_off] at h1 h2
    obtain ⟨hret, hword, hsponge, hs, hsv⟩ := finish hf1 hwf1 hm2 hpc2
      (x := .load 1 344 8) (y := .load 1 352 8) (z := .load 1 360 8) (c := c)
      (after_eq run_b1 ▸ ok_b1) (load_ofMachine (o := 344) rfl h0)
      (load_ofMachine (o := 352) rfl h1) (load_ofMachine (o := 360) rfl h2) hsp1 hnw hon hop
    refine .done _ ⟨hret, ?_⟩
    unfold SqueezePost
    rw [squeeze_some hg]
    exact ⟨hword, hsponge, fun q hq ↦ by
      rw [hs q (fun h ↦ hq (Or.inl h)), hs1 q (fun h ↦ hq (Or.inr (hframe q h)))], hsv⟩
  | none =>
    rw [hg] at hgr
    have hl : (frameEnv m0 m0 32 [(p, 368)]).load 1 336 8 = (0 : UInt64).toBitVec :=
      load_ofMachine (o := 336) rfl hgr
    rw [hl] at hpc1
    simp (config := { decide := true }) only [↓reduceIte] at hpc1
    have hnone : { sp with ground := none } = sp := by cases sp; simp_all
    rw [hnone] at hsp1
    have hwf1 : (frameEnv m0 st1.data 32 []).WF :=
      Env.wf_of ⟨⟨Mapped.keeps (frame_mapped (F := 32) hst (by native_decide)) hf1.kept, hfnw⟩, trivial⟩
        (List.pairwise_singleton _ _)
    have hm1' : Match (frameEnv m0 st1.data 32 []) callS st1.data :=
      match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hst (by native_decide) (by native_decide), trivial⟩
        (by rw [hf1.sp]; exact (eval_ptr rfl).symm) trivial trivial trivial trivial
    refine exec_at (infix_of b2_in_code (by simp [b2]) hp) run_b2 hwf1
      (hpc1.trans (hp.label (j := b2Offset) label_2_at)) hm1' fun st2 hm2 hpc2 => ?_
    obtain ⟨hm2ok, hm2mem, hx0', hx20', hx19'⟩ := after_eq run_b2 ▸ ok_b2
    have hf2 := Frame.of_block hf1 hwf1 hm2 hm2ok slots_le
    have hd2 : st2.data.dmem = st1.data.dmem := hm2.dmem_eq hwf1 hm2mem
    have hX0' : st2.data.regs.X0.toBitVec = p := (hm2.regs .X0 _ hx0').trans hX1
    have hX20' : st2.data.regs.X20.toBitVec = p := (hm2.regs .X20 _ hx20').trans hX1
    have hX19' : st2.data.regs.X19.toBitVec = o := (hm2.regs .X19 _ hx19').trans hX19
    have h2sp : st2.data.regs.SP.toNat = m0.regs.SP.toNat - 32 := by
      rw [← UInt64.toNat_toBitVec, hf2.sp, frameBase_toNat hn (by native_decide)]
    have hrc0 : ∀ i < 192, st2.data.dmem.get? (rcAddr + BitVec.ofNat 64 i) =
        m0.dmem.get? (rcAddr + BitVec.ofNat 64 i) := by
      intro i hi
      have hq : NativeRustcVm.InRange rcAddr 192 (rcAddr + BitVec.ofNat 64 i) :=
        inRange_off_self hi (by native_decide)
      rw [hd2, hs1 _ fun h ↦ ?_]
      rcases h with h | h
      · exact not_inRange_of_apart (Apart.symm' hapR) hrc.2.1 hnw hq (inRange_of_touch hnw h)
      · exact not_inRange_of_apart (apart_frame hrc.2.2 hn (by native_decide)) hrc.2.1 hfnw hq h
    have hpre2 : DuplexPre sp st2.data := by
      unfold DuplexPre
      rw [hX0']
      exact ⟨stackOk_callee hst hf2.kept hf2.sp (by native_decide) (by native_decide) (by native_decide),
        RcAt.callee hrc hrc0 hn (by native_decide) h2sp (by native_decide),
        ⟨Mapped.keeps hmap hf2.kept, hnw, apart_callee hapS hf2.sp hn (by native_decide) (by native_decide), hapR⟩,
        hd2 ▸ hsp1⟩
    refine call_then hpc2 (hdup sp) hpre2 fun st3 hpc3 ⟨hsp3, hs3, hsv3⟩ => ?_
    rw [hX0'] at hsp3 hs3
    have hcal : ∀ q, NativeRustcVm.InRange (stackBelow st2.data duplexStack) duplexStack q →
        NativeRustcVm.InRange (stackBelow m0 squeezeStack) squeezeStack q ∧ ¬ NativeRustcVm.InRange fb 32 q :=
      fun q h ↦ inRange_callee hf2.sp hn (by native_decide) (by native_decide) h
    have hf3 : Frame m0 32 slots st3.data :=
      Frame.call hf2 hsv3 hs3 (fun q hq ↦ hq.elim (hpF q) (fun h ↦ (hcal q h).2)) hfnw slots_le
    have hX20'' : st3.data.regs.X20.toBitVec = p := by
      show (st3.data.regs.getXReg .X20).toBitVec = _
      rw [hsv3.1 .X20 rfl]; exact hX20'
    have hX19'' : st3.data.regs.X19.toBitVec = o := by
      show (st3.data.regs.getXReg .X19).toBitVec = _
      rw [hsv3.1 .X19 rfl]; exact hX19'
    have hwf3 := sourceWF hf3.kept
    have hm3 : Match (frameEnv m0 st3.data 32 [(p, 368), (o, 24)]) freshS st3.data :=
      match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hst (by native_decide) (by native_decide), rfl, nofun, rfl, nofun, trivial⟩
        (by rw [hf3.sp]; exact (eval_ptr rfl).symm)
        ⟨known_ptr rfl hX20'', known_ptr rfl hX19'', trivial⟩ trivial trivial trivial
    refine exec_at (infix_of b3_in_code (by simp [b3]) hp) run_b3 hwf3
      (hpc3.trans (by rw [Nat.add_assoc, b2_next])) hm3 fun st4 hm4 hpc4 => ?_
    have hw := wordsAt_iff.mp hsp3.state
    let env := frameEnv m0 st3.data 32 [(p, 368), (o, 24)]
    let A := sp.duplex.state.toList
    have hword (j : Nat) (hj : j < 25) : env.load 1 (8 * j) 8 = (A[j]'(by simpa [A] using hj)).toBitVec :=
      load_ofMachine (o := 8 * j) rfl (hw j (by simpa using hj))
    have hx : (Sym.bin .eor .W64 (.load 1 24 8) (.load 1 0 8)).eval env =
        (SpongeW.challengeOf sp.duplex.state).c0.toBitVec := by
      simp only [Sym.eval, hword 3 (by native_decide), hword 0 (by native_decide), BinOp.apply, low_W64, ext_W64,
        A, Vector.getElem_toList, SpongeW.challengeOf, UInt64.toBitVec_xor, BitVec.xor_comm]
    have hy : (Sym.bin .eor .W64 (.load 1 8 8) (.load 1 24 8)).eval env =
        (SpongeW.challengeOf sp.duplex.state).c1.toBitVec := by
      simp only [Sym.eval, hword 1 (by native_decide), hword 3 (by native_decide), BinOp.apply, low_W64, ext_W64,
        A, Vector.getElem_toList, SpongeW.challengeOf, UInt64.toBitVec_xor]
    have hz : (Sym.load 1 16 8).eval env = (SpongeW.challengeOf sp.duplex.state).c2.toBitVec := by
      simpa only [Sym.eval, A, Vector.getElem_toList, SpongeW.challengeOf] using hword 2 (by native_decide)
    obtain ⟨hret, hc, hsp4, hs4, hsv4⟩ := finish hf3 hwf3 hm4 hpc4
      (after_eq run_b3 ▸ ok_b3) hx hy hz hsp3 hnw hon hop
    refine .done _ ⟨hret, ?_⟩
    unfold SqueezePost
    rw [squeeze_none hg]
    refine ⟨hc, hsp4, fun q hq ↦ ?_, hsv4⟩
    rw [hs4 q (fun h ↦ hq (Or.inl h)), hs3 q (fun h ↦ ?_), hd2,
      hs1 q (fun h ↦ hq (Or.inr (hframe q h)))]
    rcases h with h | h
    · exact hq (Or.inr (Or.inl h))
    · exact hq (Or.inr (Or.inr (hcal q h).1))

end
end NativeRustcVmArm.Transcript.Squeeze
