module

public import ProverAsm.Runtime.LibcWitness.Dispatch
public import ProverAsm.Runtime.LibcWitness.OnceBlocks
public import Bridge.ProverAsm.Statement.Runtime.Once
public import ProverAsm.Runtime.Hole

/-!
# `Once::call` meets its contract

`onceCall_spec`: the witness's `Once::call` returns at once on the word `0`; on the word `3` it
stores `0`, loads the closure's `call_mut` word and jumps to it (`jmp_rax`) with RDI the data, the
stack as it found it (`OnceCallback` with no frame); the closure's contract returns to
`Once::call`'s caller, and the word stays `0` (`OnceReturn`). The hole is left alone: the store
writes the mapped word, and the closure's contract keeps the hole.
-/

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverAsm.Runtime

public section

/-- A 4-byte load of a word `v`. -/
theorem load4_of_wordAt [Kraken.Labels] {env : Env} {r off v : Nat}
    (h : WordAt env.mem0 (env.base r + BitVec.ofNat 64 off) 4 v) :
    env.load r off 4 = BitVec.ofNat 64 v := by
  rw [Env.load, ofBytes_natCast, BitVec.ofInt_natCast, ← h.2, wordOf_eq_ofBytes]
  congr 3
  funext i
  rw [addr_add]

/-- The runtime's precondition at a smaller stack, after writes to bytes `W` it does not own,
none on the stack or a GOT slot, RSP unchanged. -/
theorem RtPre.down_same [Kraken.Labels] {rt : Runtime} {S S' : Nat} {σ : RtState}
    {m m' : MachineData} {W : BitVec 64 → Prop} (h : RtPre rt S' σ m) (hle : S ≤ S')
    (hr : rspOf m' = rspOf m) (hk : Kept m.dmem m'.dmem) (hw : SameOutside m.dmem m'.dmem W)
    (hown : ∀ p, W p → ¬ σ.own p)
    (hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ W (gotAddr l + BitVec.ofNat 64 i)) : RtPre rt S σ m' := by
  obtain ⟨hs, hinv, hla, hsc, hg, hgo⟩ := h
  have hsr : ∀ p, scratchRet m' S p → scratchRet m S' p := fun p hp =>
    scratch_mono hs hle (by unfold scratchRet at hp ⊢; rwa [hr] at hp)
  obtain ⟨a1, a2, a3⟩ := StackOk.down hs hle
  exact ⟨⟨by rw [hr]; exact a1, by rw [hr]; exact a2, fun i hi => by rw [hr]; exact hk _ (a3 i hi)⟩,
    rt.inv_frame σ _ _ hinv fun p hp => hw p fun hW => hown p hW hp, LiveApart.kept hla hk,
    fun p hp => hsc p (hsr p hp), GotSlots.frame hg fun l hl i hi => hw _ (hgot l hl i hi),
    fun l hl i hi hs' => hgo l hl i hi (hsr _ hs')⟩

section
variable [Host] {k : Nat}

/-- **`Once::call` meets its contract**, for every runtime. -/
theorem onceCall_spec (hp : Placed libc k) (hdf : DfKept) {rt : Runtime} {S : Nat} :
    OnceCallSpec rt S := by
  intro σ f P Q hcl m hpm
  obtain ⟨hP, hpre, hdf0, ha16, hw, hnw, hown, hga, hf, hnwf⟩ := hpm
  have hstk0 := stackOk_zero hpre.1
  have hwm : Mapped m.dmem (reg m .rdi) 4 := by
    rcases hw with hw | hw <;> exact hw.1
  rw [show Kraken.label! onceCallLabel = Host.addrOf (k + off 57) from lbl hp rfl]
  -- `oc0`: the test of the word.
  let env0 := Env.ofMachine m [(reg m .rdi, 4)]
  have hwf0 : env0.WF := Env.wf_of ⟨⟨hwm, hnw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hb0 : env0.base 0 + BitVec.ofNat 64 0 = reg m .rdi := by
    rw [Env.base_ofMachine _ _ _ _ rfl]; exact BitVec.add_zero _
  have hm0 : Match env0 sOc0 m := match_ofMachine ⟨rfl, trivial⟩ ⟨(BitVec.add_zero _).symm, trivial⟩
    trivial trivial trivial
  have hlw : env0.load 0 0 4 = BitVec.ofNat 64 (wordOf m.dmem (reg m .rdi) 4) :=
    load4_of_wordAt (by rw [Env.ofMachine_mem0, hb0]; exact ⟨hwm, rfl⟩)
  -- What the run reaches before its tail: the return (word `0`), or the closure's entry.
  suffices h : Eventually (step1 Host.exe) (fun st =>
      (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ st.data.dmem = m.dmem ∧
        Saved m st.data ∧ WordAt m.dmem (reg m .rdi) 4 0) ∨
      (st.pc = f ∧ rspOf st.data = rspOf m ∧ reg st.data .rdi = reg m .rsi ∧ Saved m st.data ∧
        Kept m.dmem st.data.dmem ∧ SameOutside m.dmem st.data.dmem (InRange (reg m .rdi) 4) ∧
        WordAt st.data.dmem (reg m .rdi) 4 0 ∧ WordAt m.dmem (reg m .rdi) 4 3))
      ⟨m, Host.addrOf (k + off 57)⟩ by
    refine Eventually.bind (h.dfKept hdf) fun st ⟨h, hd⟩ => ?_
    have hd' : st.data.df = false := hd.trans hdf0
    rcases h with ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    · refine .done _ (.inl ⟨h1, h2, h4, hd', fun h3' => absurd (h3'.2.symm.trans h5.2) (by decide),
        fun _ => ⟨fun p hp => by rw [h3]; exact hp, fun p _ => by rw [h3]⟩, fun _ _ hn => by rwa [h3]⟩)
    -- The closure, from `st`.
    have hcb : OnceCallback rt S σ m st.data := by
      refine ⟨⟨0, Nat.zero_le _, by rw [h2]; exact (BitVec.sub_zero _).symm⟩, by rw [h2]; exact ha16,
        h3, hd', h5, fun p hp => h6 p fun h => hp (.inr h), ?_⟩
      exact RtPre.down_same hpre (Nat.le_add_right _ _) h2 h5 h6 (fun p hp => (hown p hp).1)
        fun l hl i hi hr => hga l hl i hi hr
    have hret : retOf st.data = retOf m :=
      retOf_eq h2 fun i hi => h6 _ fun hr => (hown _ hr).2 (slot_scratchRet hpre.1 hi)
    refine Eventually.mono (SpecOrStop.apply (hcl m hP) h1 hcb) fun st' h' => h'.imp_left
      fun ⟨g1, g2, ⟨hs, hdf2, hun, hhk⟩, hq⟩ => ⟨by rw [g1, hret], by rw [g2, h2], h4.trans hs, hdf2,
        fun _ => ⟨st.data, st'.data, hcb, ⟨hs, hdf2, hun, hhk⟩, hq, fun _ h => h,
          h7.of_agree fun i hi => by rw [hun _ (.inr (by unfold InRange; rw [show reg m .rdi + BitVec.ofNat 64 i - reg m .rdi = BitVec.ofNat 64 i by bv_omega, BitVec.toNat_ofNat]; omega))], fun _ _ => rfl⟩,
        fun h0 => absurd (h8.2.symm.trans h0.2) (by decide),
        (HoleKept.of_sameOutside h6 fun _ hp => hwm.isSome_of_inRange hp).trans hhk⟩
  refine exec_then (blk hp rfl (by simp [oc0])) e_oc0 hwf0 (fun _ h => nomatch h) hm0
    fun st1 hm1 hpc1 => ?_
  have hd1 : st1.data.dmem = m.dmem := hm1.dmem_eq hwf0 rfl
  have hs1 : Saved m st1.data := Match.saved hm0 hm1 hwf0 rfl (by decide)
  have hsp1 : reg st1.data .rsp = rspOf m := Match.reg_eq hm0 hm1 rfl rfl
  have hpc1 := pc_cond (P := wordOf m.dmem (reg m .rdi) 4 = 0) hpc1 (by
    have hlt : wordOf m.dmem (reg m .rdi) 4 < 2 ^ 32 := by
      rcases hw with hw | hw <;> rw [hw.2] <;> decide
    simp only [SBool.eval, Sym.eval, CmpOp.apply, hlw, low]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_setWidth,
      BitVec.toNat_ofNat]
    simp only [Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega)
  by_cases h0 : wordOf m.dmem (reg m .rdi) 4 = 0
  · rw [ite_eq_left h0, lbl hp (i := 61) rfl] at hpc1
    exact Eventually.mono (ret0 hp rfl (by simp [oc4]) e_oc4 rfl rfl rfl (by decide) hpc1 hstk0 hsp1 hd1)
      fun st' ⟨g1, g2, g3, _, g5⟩ => .inl ⟨g1, g2, g3, hs1.trans g5, ⟨hwm, h0⟩⟩
  have hw3 : WordAt m.dmem (reg m .rdi) 4 3 := by
    rcases hw with hw | hw
    · exact hw
    · exact absurd hw.2 h0
  rw [ite_eq_right h0, nxt (i := 57) rfl] at hpc1
  -- `oc1`: the closure's `call_mut` word.
  let env1 := Env.ofMachine st1.data [(reg m .rdx + 32#64, 8)]
  have hwf1 : env1.WF := Env.wf_of ⟨⟨by rw [Env.ofMachine_mem0, hd1]; exact hf.1, hnwf⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hdx1 : reg st1.data .rdx = reg m .rdx := Match.reg_eq hm0 hm1 rfl rfl
  have hm1' : Match env1 sOc1 st1.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨by
      simp [Sym.eval, Env.base_ofMachine_eq]
      rw [show st1.data.regs.get64 .rdx = reg m .rdx from hdx1]
      bv_omega, trivial⟩ trivial trivial trivial
  refine exec_at (blk hp rfl (by simp [oc1])) e_oc1 hwf1 (fun _ h => nomatch h) hpc1 hm1'
    fun st2 hm2 hpc2 => ?_
  simp only [PcOk] at hpc2
  rw [nxt (i := 58) rfl] at hpc2
  have hd2 : st2.data.dmem = m.dmem := (hm2.dmem_eq hwf1 rfl).trans hd1
  have hs2 : Saved m st2.data := hs1.trans (Match.saved hm1' hm2 hwf1 rfl (by decide))
  have hsp2 : reg st2.data .rsp = rspOf m := (Match.reg_eq hm1' hm2 rfl rfl).trans hsp1
  have hdi2 : reg st2.data .rdi = reg m .rdi :=
    (Match.reg_eq hm1' hm2 rfl rfl).trans (Match.reg_eq hm0 hm1 rfl rfl)
  have hsi2 : reg st2.data .rsi = reg m .rsi :=
    (Match.reg_eq hm1' hm2 rfl rfl).trans (Match.reg_eq hm0 hm1 rfl rfl)
  have hax2 : reg st2.data .rax = f.toBitVec := by
    show st2.data.regs.get64 .rax = _
    rw [hm2.regs .rax _ rfl]
    show env1.load 0 0 8 = _
    rw [load_of_wordAt (by
      rw [Env.base_ofMachine _ _ _ _ rfl, Env.ofMachine_mem0, BitVec.add_zero, hd1]
      exact hf), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  -- `oc2`: the store of `0`, the data to RDI.
  let env2 := Env.ofMachine st2.data [(reg m .rdi, 4)]
  have hwf2 : env2.WF := Env.wf_of ⟨⟨by rw [Env.ofMachine_mem0, hd2]; exact hwm, hnw⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm2' : Match env2 sOc0 st2.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨by
      show st2.data.regs.get64 .rdi = _
      rw [show st2.data.regs.get64 .rdi = reg m .rdi from hdi2]
      exact (BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial
  refine exec_at (blk hp rfl (by simp [oc2])) e_oc2 hwf2 (fun _ h => nomatch h) hpc2 hm2'
    fun st3 hm3 hpc3 => ?_
  simp only [PcOk] at hpc3
  rw [nxt (i := 59) rfl] at hpc3
  have hk3 : Kept m.dmem st3.data.dmem := hd2 ▸ hm3.kept hwf2
  have w3 : WordAt st3.data.dmem (reg m .rdi) 4 0 := by
    have := wordAt_of_write hm3 (r := 0) (o := 0) (n := 4) (v := .lit 0) rfl (by decide)
      (by find_write) (x := 0) (by simp [Sym.eval])
    simpa using this
  have hout : SameOutside m.dmem st3.data.dmem (InRange (reg m .rdi) 4) := by
    intro p hp'
    rw [hm3.get?_mem0 hwf2, Env.ofMachine_mem0, hd2]
    rintro ⟨w, hw', b, sz, hb, hb1, hb2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    subst hw'
    cases hb
    exact hp' ((inRange_iff hnw).mpr ⟨by simpa using hb1, by simpa using hb2⟩)
  obtain ⟨d3, pc3⟩ := st3
  simp only at hpc3
  subst hpc3
  refine jmp_rax (blk hp (i := 60) rfl (by simp [dr3])) d3 (.inr ⟨?_,
    (Match.reg_eq hm2' hm3 rfl rfl).trans hsp2, ?_, hs2.trans (Match.saved hm2' hm3 hwf2 rfl (by decide)),
    hk3, hout, w3, hw3⟩)
  · show Int64.ofBitVec (reg d3 .rax) = _
    rw [show reg d3 .rax = reg st2.data .rax from Match.reg_eq hm2' hm3 rfl rfl, hax2,
      Int64.ofBitVec_toBitVec]
  · show d3.regs.get64 .rdi = _
    rw [hm3.regs .rdi _ rfl]
    exact hsi2

end

end

end ProverAsm.Runtime.LibcWitness
