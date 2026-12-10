module

public import NativeRustcVmArm.Code.Vm.EachRowOfFinalLevel.Names
public import NativeRustcVmArm.Code.Vm.TStateQueryOpenings.Names
public import NativeRustcVmArm.Whir.FinalLevel.Check

/-!
# `final_level`: the openings and the rows' check

`rows`: from `b10`, the openings (`b10`, `query_openings` into the frame's byte `2080`, the
positions into the `MerkleW`; `b11`, `None` to `.LFinalLevel_2`), then `check` (the rows copied,
checked against the folded scalars) to `b15`.
-/

namespace NativeRustcVmArm.Whir.FinalLevel

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmArm.Ring NativeRustcVm.Whir LeanVM.Parameters NativeRustcVmArm.Vm.FinalLevel
open NativeRustcVmArm.Transcript (known_ptr load_ofMachine eval_ptr wordAt_write load_of_wordAt)

public section

theorem ite_ult_pos [Labels] {env : Env} {x y z : Sym} {n : Nat} (hx : (x.eval env).toNat < n)
    (hn : n < 2 ^ 64) : (Sym.ite (.cmp .ult .W64 x (.lit n)) y z).eval env = y.eval env := by
  sym_simp
  have hc : (x.eval env).ult (BitVec.ofNat 64 n) = true := by
    rw [bv_ult_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
    exact decide_eq_true hx
  simp only [hc, ↓reduceIte]

variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {level : Whir.Level} {ba : BasisAddrs} {b : BasisW}
  {w : WhirStateW} {rounds : Array FoldRoundW} {m0 : MachineData} {k : Nat}

/-- **The openings and the rows' check.** -/
theorem rows (hp : Placed code k) (c : Ctx a s0 level ba b w rounds m0)
    (hqo : ∀ a s Q, Spec (Labels.label NativeRustcVmArm.Vm.TStateQueryOpenings.entryLabel) (QueryOpeningsPre a s Q)
      (QueryOpeningsPost a s Q))
    (hmemcpy : Spec (Labels.label NativeRustcVmArm.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hrow : ∀ a q rows, Spec (Labels.label NativeRustcVmArm.Vm.EachRowOfFinalLevel.entryLabel)
      (EachRowFinalPre a q rows) (EachRowFinalPost rows))
    {st : MachineState} {folded : Array EW} {qs : Array UInt64} {s3 : TState}
    (hpc : st.pc = Host.addrOf (k + NativeRustcVmArm.Vm.FinalLevel.b10Offset)) (hl : Live level m0 st.data folded)
    (hx26 : (st.data.regs.getXReg .X26).toBitVec = qA m0)
    (hx29 : (st.data.regs.getXReg .X29).toBitVec = pA m0 + BitVec.ofNat 64 57344)
    (hq : NativeRustcVm.BufWordsAt st.data.dmem (qA m0) queryCap qs.toList)
    (hts : TStateAt st.data.dmem (tA m0) a s3) (hro : s3.roots = s0.roots)
    (hrun : runF s0 level b w rounds m0 =
      (C3 m0.regs.X1.toNat (mu m0) m0.regs.X4.toNat b w rounds folded qs).run s3)
    (cont : ∀ (st' : MachineState) (s4 : TState), st'.pc = Host.addrOf (k + NativeRustcVmArm.Vm.FinalLevel.b15Offset) →
      Live level m0 st'.data folded → TStateAt st'.data.dmem (tA m0) a s4 →
      runF s0 level b w rounds m0 = (C5 (mu m0) m0.regs.X4.toNat b w folded).run s4 →
      Eventually (step1 Host.exe) (Goal a s0 level b w rounds m0) st') :
    Eventually (step1 Host.exe) (Goal a s0 level b w rounds m0) st := by
  have hfo := c.two_mu_le
  have hf := hl.fr
  have hqn : qs.size ≤ queryCap := by have := hq.1; rwa [Array.length_toList] at this
  -- `b10`: `query_openings(&rows, t, index, queries, n, &merkle)`.
  have hqin : WhirIn m0 (qA m0) 8 finalLevelStack :=
    WhirLevels.whirIn_sub c.pIn (o := queriesOff) (k := 8) (by decide)
  have hwf10 := c.wf1 hf hqin
  have hm := c.match1 (n := 8) hf hx26
  refine exec_at (inf hp b10_in_code (by simp [b10])) run_b10 hwf10 hpc hm
    fun st10 hm10 hpc10 ↦ ?_
  rw [show k + NativeRustcVmArm.Vm.FinalLevel.b10Offset + b10.length = k + NativeRustcVmArm.Vm.FinalLevel.b11Offset from by rw [Nat.add_assoc, NativeRustcVmArm.Vm.FinalLevel.b10_next]] at hpc10
  have hf10 : FFr m0 st10.data :=
    Fr.ofBlock hf hm hm10 hwf10 rfl rfl rfl (fun _ h ↦ by cases h)
  have hd10 : st10.data.dmem = st.data.dmem := hm10.dmem_eq hwf10 rfl
  have hl10 : Live level m0 st10.data folded :=
    hl.saved hf10 (fun r hr ↦ reg_of hm10 (kept_of (by decide) r hr) rfl)
      (fun j _ ↦ by rw [hd10]) hfo
  have l0 : (fenv m0 st.data [(qA m0, 8)]).load 1 0 8 = qs.size.toUInt64.toBitVec :=
    load_ofMachine (r := 1) (o := 0) rfl (by rw [off_zero, ← Array.length_toList]; exact hq.2.1)
  have hlt : ((Sym.load 1 0 8).eval (fenv m0 st.data [(qA m0, 8)])).toNat < 231 := by
    show ((fenv m0 st.data [(qA m0, 8)]).load 1 0 8).toNat < 231
    rw [l0]
    simp only [UInt64.toNat_toBitVec, Nat.toUInt64, UInt64.toNat_ofNat']
    unfold queryCap at hqn
    omega
  have x0 : st10.data.regs.X0.toBitVec = loc m0 2080 :=
    reg_val hm10 (r := .X0) (v := .ptr 0 2080) rfl
  have x1 : st10.data.regs.X1.toBitVec = tA m0 := by
    rw [show st10.data.regs.X1.toBitVec = _ from reg_val hm10 (r := .X1) (v := .reg .X22) rfl]
    exact congrArg UInt64.toBitVec hl.x22
  have x2 : st10.data.regs.X2 = m0.regs.X1 :=
    (reg_of hm10 (r := .X2) (v := .reg .X24) rfl rfl).trans hl.x24
  have vq : ((Sym.ite (.cmp .ult .W64 (.load 1 0 8) (.lit 231))
      (.bin .add .W64 (.reg .X27) (.lit 61360)) (.lit 8)).eval
        (fenv m0 st.data [(qA m0, 8)])) = pA m0 + BitVec.ofNat 64 61360 := by
    rw [ite_ult_pos hlt (by decide), ev_add]
    rw [show st.data.regs.getXReg .X27 = m0.regs.X6 from hl.base.x27]
  have vn : ((Sym.ite (.cmp .ult .W64 (.load 1 0 8) (.lit 231)) (.load 1 0 8) (.lit 0)).eval
      (fenv m0 st.data [(qA m0, 8)])).toNat = qs.size := by
    rw [ite_ult_pos hlt (by decide)]
    show ((fenv m0 st.data [(qA m0, 8)]).load 1 0 8).toNat = _
    rw [l0]
    simp only [UInt64.toNat_toBitVec, Nat.toUInt64, UInt64.toNat_ofNat']
    unfold queryCap at hqn
    omega
  have x3 : st10.data.regs.X3.toBitVec = pA m0 + BitVec.ofNat 64 61360 :=
    (reg_val hm10 (r := .X3) rfl).trans vq
  have x26 : st10.data.regs.X26.toBitVec = pA m0 + BitVec.ofNat 64 61360 :=
    (reg_val hm10 (r := .X26) rfl).trans vq
  have x4 : st10.data.regs.X4.toNat = qs.size := by
    rw [← UInt64.toNat_toBitVec]; show (st10.data.regs.getXReg .X4).toBitVec.toNat = _
    rw [reg_val hm10 (r := .X4) rfl]; exact vn
  have x25 : st10.data.regs.X25.toNat = qs.size := by
    rw [← UInt64.toNat_toBitVec]; show (st10.data.regs.getXReg .X25).toBitVec.toNat = _
    rw [reg_val hm10 (r := .X25) rfl]; exact vn
  have x5 : st10.data.regs.X5.toBitVec = off (pA m0) merkleOff := by
    show (st10.data.regs.getXReg .X5).toBitVec = _
    rw [reg_val hm10 (r := .X5) rfl, ev_add]
    rw [show st.data.regs.getXReg .X27 = m0.regs.X6 from hl.base.x27]
    rfl
  have e8 : qA m0 + 8#64 = pA m0 + BitVec.ofNat 64 61360 := by
    show (pA m0 + BitVec.ofNat 64 61352) + 8#64 = _
    rw [BitVec.add_assoc]
    rfl
  have hqb : 61360 + 8 * qs.size ≤ whirBytes := by unfold whirBytes; unfold queryCap at hqn; omega
  have hqs10 : NativeRustcVm.WordsAt st10.data.dmem (pA m0 + BitVec.ofNat 64 61360) qs.toList := by
    rw [hd10, ← e8]; exact hq.2.2
  have hpos := WhirLevels.whirIn_sub c.pIn (o := 61360) (k := 8 * qs.size) hqb
  have hmwIn : WhirIn m0 (off (pA m0) merkleOff) merkleBytes finalLevelStack :=
    WhirLevels.whirIn_sub c.pIn (o := merkleOff) (k := merkleBytes) (by decide)
  have hpm : Apart (pA m0 + BitVec.ofNat 64 61360) (8 * qs.size) (off (pA m0) merkleOff)
      merkleBytes := by
    have h1 : (pA m0 + BitVec.ofNat 64 61360).toNat = (pA m0).toNat + 61360 := NativeRustcVm.toNat_add_ofNat
      (by have := c.pnw; unfold NoWrap whirBytes at this; omega)
    have h2 : (pA m0 + BitVec.ofNat 64 merkleOff).toNat = (pA m0).toNat + merkleOff := NativeRustcVm.toNat_add_ofNat
      (by have := c.pnw; unfold NoWrap whirBytes at this; unfold merkleOff; omega)
    unfold Apart
    left
    show (pA m0 + BitVec.ofNat 64 61360).toNat + 8 * qs.size ≤
      (pA m0 + BitVec.ofNat 64 merkleOff).toNat
    rw [h1, h2]
    unfold merkleOff; unfold queryCap at hqn; omega
  have hle : 2688 + queryOpeningsStack ≤ finalLevelStack := by decide
  have hso : ∀ m' : MachineData, QueryOpeningsPost a s3 qs st10.data m' →
      SameOutside st10.data.dmem m'.dmem fun q ↦
        InRange (stackBelow st10.data queryOpeningsStack) queryOpeningsStack q ∨
          InRange (loc m0 2080) rowsBytes q ∨ InRange (tA m0) tstateBytes q ∨
          InRange (off (pA m0) merkleOff) merkleBytes q := fun m' hq ↦
    NativeRustcVm.SameOutside.mono hq.2.2.1 fun q h ↦ by
      rcases h with h | h | h | h
      · rw [x0] at h; exact .inr (.inl h)
      · rw [x1] at h; exact .inr (.inr (.inl h))
      · rw [x5] at h; exact .inr (.inr (.inr h))
      · exact .inl h
  have hout : ∀ {d' : Mem 64}, SameOutside st10.data.dmem d' (fun q ↦
        InRange (stackBelow st10.data queryOpeningsStack) queryOpeningsStack q ∨
          InRange (loc m0 2080) rowsBytes q ∨ InRange (tA m0) tstateBytes q ∨
          InRange (off (pA m0) merkleOff) merkleBytes q) →
      SameOutside st10.data.dmem d' fun q ↦
        InRange (stackBelow st10.data queryOpeningsStack) queryOpeningsStack q ∨
          InRange (loc m0 2080) rowsBytes q ∨ outs m0 q := fun h ↦
    NativeRustcVm.SameOutside.mono h fun q h ↦ by
      rcases h with h | h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inr h))
      · exact .inr (.inr (.inl (c.merkle_out h)))
  refine c.call hf10 (lo := 2080) (n := rowsBytes) hle (by decide) (hqo a s3 qs) hpc10 ?_
    (fun m' hq ↦ ⟨hout (hso m' hq), hq.2.2.2⟩) fun m2 hf2 hq hcs2 ↦ ?_
  · have hpin := c.whirIn' hf10 hle hpos
    refine ⟨c.stackOk' hf10 hle, c.rcAt' hf10 hle, ?_, ?_, ?_, x4.symm, hqn, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_⟩
    · show TStateAt st10.data.dmem st10.data.regs.X1.toBitVec a s3
      rw [x1, hd10]; exact hts
    · show TStateOk st10.data st10.data.regs.X1.toBitVec a queryOpeningsStack
      rw [x1]; exact c.tstateOk' hf10 hle
    · intro root hr
      exact c.open0.1 root (hro ▸ Array.mem_of_getElem? hr)
    · show NativeRustcVm.WordsAt st10.data.dmem st10.data.regs.X3.toBitVec qs.toList
      rw [x3]; exact hqs10
    · show NoWrap st10.data.regs.X3.toBitVec (8 * st10.data.regs.X4.toNat)
      rw [x3, x4]; exact hpos.1.2
    · show Apart st10.data.regs.X3.toBitVec (8 * st10.data.regs.X4.toNat)
        (stackBelow st10.data queryOpeningsStack) queryOpeningsStack
      rw [x3, x4]; exact hpin.2
    · show Apart st10.data.regs.X3.toBitVec (8 * st10.data.regs.X4.toNat)
        st10.data.regs.X5.toBitVec merkleBytes
      rw [x3, x4, x5]; exact hpm
    · show OutOk st10.data st10.data.regs.X1.toBitVec a st10.data.regs.X0.toBitVec rowsBytes
        queryOpeningsStack
      rw [x0, x1]; exact c.localOk' hf10 hle (by decide)
    · show OutOk st10.data st10.data.regs.X1.toBitVec a st10.data.regs.X5.toBitVec merkleBytes
        queryOpeningsStack
      rw [x1, x5]
      exact c.tctx.outOk hf10 hle
        (WhirLevels.whirOut_sub c.pout (o := merkleOff) (k := merkleBytes) (by decide)).1
    · show Apart st10.data.regs.X0.toBitVec rowsBytes st10.data.regs.X5.toBitVec merkleBytes
      rw [x0, x5]; exact NativeRustcVm.Apart.symm (c.apart_loc hmwIn (by decide))
  -- `b11`: the openings' verdict.
  have hs2 := hso m2 hq
  obtain ⟨hrows, hnext, -, -⟩ := hq
  rw [x0, x2, x5] at hrows
  rw [x1, x2] at hnext
  have hl2 : Live level m0 m2 folded :=
    hl10.saved hf2 (live_cs hcs2) (c.same_call hf10 hle (lo := 2080) (n := rowsBytes) (hout hs2)
      (by decide) (by omega) (by decide)) hfo
  have hsp : NativeRustcVm.Layout.Same st10.data.dmem m2.dmem (pA m0 + BitVec.ofNat 64 61360)
      (8 * qs.size) := by
    refine NativeRustcVm.Layout.Same.of_sameOutside hs2 fun j hj hq ↦ ?_
    rcases hq with hq | hq | hq | hq
    · exact NativeRustcVm.Apart.not_inRange_add hpos.2 hpos.1.2 (base_noWrap c.hN) hj
        (c.in_stack hf10 hle (lo := 2080) (n := rowsBytes) (by decide) (.inl hq))
    · exact NativeRustcVm.Apart.not_inRange_add hpos.2 hpos.1.2 (base_noWrap c.hN) hj
        (c.in_stack hf10 hle (lo := 2080) (n := rowsBytes) (by decide) (.inr hq))
    · exact NativeRustcVm.Apart.not_inRange_add (WhirLevels.apart_sub c.pout.1.2.2.1 c.pnw hqb)
        hpos.1.2 c.tnw hj hq
    · exact NativeRustcVm.Apart.not_inRange_add hpm hpos.1.2 hmwIn.1.2 hj hq
  have hqs2 : NativeRustcVm.WordsAt m2.dmem (pA m0 + BitVec.ofNat 64 61360) qs.toList :=
    NativeRustcVm.Layout.BytesAt.of_same hqs10 hsp
      (by rw [NativeRustcVm.length_wordsBytes, Array.length_toList])
  refine c.fblock hp b11_in_code (by simp [b11]) run_b11 rfl rfl rfl hf2
    fun st11 hm11 hpc11 hf11 hd11 hk11 ↦ ?_
  simp only [PcOk] at hpc11
  cases hr : (queryOpenings m0.regs.X1.toNat qs).run s3 with
  | none =>
    rw [hr] at hrows
    have h0 : (fenv m0 m2 []).load 0 2080 8 = (0 : UInt64).toBitVec :=
      load_of_wordAt (hrows : NativeRustcVm.WordAt _ _ 0)
    rw [cbz_load h0] at hpc11
    simp only [beq_self_eq_true, ↓reduceIte, hp.label (j := NativeRustcVmArm.Vm.FinalLevel.b2Offset) NativeRustcVmArm.Vm.FinalLevel.label_2_at] at hpc11
    exact exit2 hp c hpc11 hf11 (by rw [hrun, C3]; exact run_bind_none hr)
  | some p =>
  obtain ⟨rws, s4⟩ := p
  rw [hr] at hrows
  have hrw : RowsAt m2.dmem (loc m0 2080) a (off (pA m0) merkleOff) rws := hrows
  obtain ⟨q0, hq0, hw0, -⟩ := hrw.bytes
  have hne : (UInt64.ofBitVec q0 == 0) = false := by
    rw [beq_eq_false_iff_ne]
    intro h
    exact hq0 (congrArg UInt64.toBitVec h)
  rw [cbz_load (load_of_wordAt hw0), hne] at hpc11
  simp only [Bool.false_eq_true, ↓reduceIte, show k + NativeRustcVmArm.Vm.FinalLevel.b11Offset + b11.length = k + NativeRustcVmArm.Vm.FinalLevel.b12Offset from by rw [Nat.add_assoc, NativeRustcVmArm.Vm.FinalLevel.b11_next]]
    at hpc11
  exact check hp c hmemcpy hrow hpc11
    (hl2.saved hf11 (fun r hr ↦ hk11 r (kept_of (by decide) r hr)) (fun j _ ↦ by rw [hd11]) hfo)
    ((congrArg UInt64.toBitVec ((hk11 .X26 rfl).trans (hcs2 .X26 rfl))).trans x26)
    ((congrArg UInt64.toNat ((hk11 .X25 rfl).trans (hcs2 .X25 rfl))).trans x25)
    ((congrArg UInt64.toBitVec ((hk11 .X29 rfl).trans ((hcs2 .X29 rfl).trans
      (reg_of hm10 (r := .X29) (v := .reg .X29) rfl rfl)))).trans hx29)
    hqn (by rw [hd11]; exact hqs2) (by rw [hd11]; exact hrw)
    (by rw [hd11]; exact hnext rws s4 hr) (by rw [hrun, C3]; exact run_bind_some hr)
    fun st' h1 h2 h3 h4 ↦ cont st' s4 h1 h2 h3 h4

end

end NativeRustcVmArm.Whir.FinalLevel
