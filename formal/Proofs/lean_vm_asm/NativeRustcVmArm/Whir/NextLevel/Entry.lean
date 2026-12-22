module

public import Bridge.NativeRustcVmArm.Code.Vm.TStateReadCommitment.Names
public import NativeRustcVmArm.Whir.NextLevel.Keep
public import NativeRustcVmArm.Whir.NextLevel.Regions
public import NativeRustcVmArm.Whir.OpenOk
public import NativeRustcVmArm.Arrays.Common

/-! Prologue and commitment, before the next-slot bounds checks. -/

namespace NativeRustcVmArm.Whir.NextLevel

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmArm.Arrays (toNat_sub_ofNat add_ofNat_zero wf_one pc_cond)
open NativeRustcVmArm.Ring NativeRustcVm.Whir LeanVM.Parameters NativeRustcVmArm.Vm.NextLevel

@[expose] public section

abbrev height (m0 : MachineData) : Nat := mu m0 - m0.regs.X4.toNat + m0.regs.X5.toNat
abbrev width (m0 : MachineData) : Nat := 3 * 2 ^ m0.regs.X4.toNat
abbrev commitment (m0 : MachineData) : VM Unit := readCommitment (height m0) (width m0) (width m0)

/-- The prologue's live values for the transcript prefix. -/
structure Regs (m0 st : MachineData) : Prop where
  x19 : st.regs.X19 = m0.regs.X1
  x21 : st.regs.X21 = m0.regs.X6
  x22 : st.regs.X22 = m0.regs.X0
  x23 : st.regs.X23 = m0.regs.X3
  x24 : st.regs.X24 = m0.regs.X7
  x25 : st.regs.X25 = m0.regs.X2

end

public section

theorem Regs.of_cs {m0 st st' : MachineData} (h : Regs m0 st)
    (hcs : ∀ r, calleeSaved r = true → st'.regs.getXReg r = st.regs.getXReg r) :
    Regs m0 st' :=
  ⟨(hcs .X19 rfl).trans h.x19, (hcs .X21 rfl).trans h.x21, (hcs .X22 rfl).trans h.x22,
    (hcs .X23 rfl).trans h.x23, (hcs .X24 rfl).trans h.x24, (hcs .X25 rfl).trans h.x25⟩

private theorem height_toNat (x4 x5 x7 : BitVec 64) (h7 : x7.toNat ≤ 30) (h5 : x5.toNat < 64) :
    ((if x7.ult x4 = true then BitVec.ofNat 64 0 else x7 - x4) + x5).toNat =
      x7.toNat - x4.toNat + x5.toNat := by
  by_cases hc : x7.toNat < x4.toNat
  · have hc' : x7.ult x4 = true := by simpa [BitVec.ult] using hc
    simp only [hc', ↓reduceIte]
    rw [BitVec.zero_add, Nat.sub_eq_zero_of_le (Nat.le_of_lt hc), Nat.zero_add]
  · have hc' : x7.ult x4 = false := by simpa [BitVec.ult] using hc
    simp only [hc', Bool.false_eq_true, ↓reduceIte]
    have he := toNat_sub_ofNat (a := x7) (j := x4.toNat) (by omega)
    have ex : BitVec.ofNat 64 x4.toNat = x4 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x4.isLt]
    rw [ex] at he
    rw [BitVec.toNat_add, he, Nat.mod_eq_of_lt (by omega)]

private theorem width_toNat (x : BitVec 64) (hw : 3 * 2 ^ x.toNat ≤ maxLeafWords) :
    (3#64 <<< (x.toNat % 64)).toNat = 3 * 2 ^ x.toNat := by
  have hw' : 3 * 2 ^ x.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt hw (by native_decide)
  have hx : x.toNat < 64 := by
    by_contra hn
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 64 ≤ x.toNat by omega)
    omega
  rw [BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt hx, Nat.shiftLeft_eq]
  exact Nat.mod_eq_of_lt hw'

variable [Host] {a : NativeRustcVm.Region} {s : TState} {level : Whir.Level} {w : WhirStateW}
  {m0 : MachineData} {k : Nat}

/-- The prologue sets the commitment's exact dimensions and saves the caller's frame. -/
theorem entry (hp : Placed code k) (h : NextLevelPre a s level w m0)
    (hrc : ∀ a s, Spec (Labels.label NativeRustcVmArm.Vm.TStateReadCommitment.entryLabel)
      (ReadCommitmentPre a s) (ReadCommitmentPost a s))
    (cont : ∀ st s1, st.pc = Host.addrOf (k + b2Offset) → NFr m0 st.data → Regs m0 st.data →
      NativeRustcVm.WordAt st.data.dmem m0.regs.SP.toBitVec (whirStackArg m0 0) →
      WhirStateAt st.data.dmem (pA m0) w → TStateAt st.data.dmem (tA m0) a s1 → OpenOk a s1 →
      (commitment m0).run s = some ((), s1) → Eventually (step1 Host.exe) (Goal a s level w m0) st) :
    Eventually (step1 Host.exe) (Goal a s level w m0) ⟨m0, Host.addrOf (k + b0Offset)⟩ := by
  have d := input h
  have c := ctx h
  have hwf : (envF m0 m0).WF := wf_one (frame_mapped c.stack (by native_decide)) (frNoWrap h)
  have hm : Match (envF m0 m0) entryS m0 :=
    match_ofMachine ⟨rfl, fun _ ↦ frAligned h, trivial⟩
      (by change m0.regs.SP.toBitVec = base m0 272 + BitVec.ofNat 64 272; rw [base_add_eq])
      trivial trivial trivial trivial
  refine exec_then (inf hp b0_in_code (by simp [b0])) run_b0 hwf hm fun st1 hm1 hpc1 ↦ ?_
  have hmem : ∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ w.off + w.n ≤ 272 := by rw [after_eq run_b0]; native_decide
  have hok : slotsOk (after b0 entryS) slots = true := by rw [after_eq run_b0]; native_decide
  have hkeep : ∀ r ∈ keptRegs, (after b0 entryS).reg r = some (.reg r) := by rw [after_eq run_b0]; native_decide
  rw [after_eq run_b0] at hmem hok hkeep
  have hf1 : NFr m0 st1.data := Fr.ofPrologue c.hN (by native_decide) hm1 hwf rfl hok slots_le' hmem hkeep
  have hs1 : SameOutside m0.dmem st1.data.dmem (InRange (base m0 272) 272) :=
    NativeRustcVm.SameOutside.mono (hm1.sameOutside hwf) fun q hq ↦ written_r0 hwf rfl hmem hq
  have hts1 := tsB h (hm1.kept hwf) hs1 d.ts
  have hR : Regs m0 st1.data := ⟨reg_of hm1 (r := .X19) (v := .reg .X1) rfl rfl,
    reg_of hm1 (r := .X21) (v := .reg .X6) rfl rfl, reg_of hm1 (r := .X22) (v := .reg .X0) rfl rfl,
    reg_of hm1 (r := .X23) (v := .reg .X3) rfl rfl, reg_of hm1 (r := .X24) (v := .reg .X7) rfl rfl,
    reg_of hm1 (r := .X25) (v := .reg .X2) rfl rfl⟩
  have hx0 : st1.data.regs.X0.toBitVec = tA m0 := hm1.regs .X0 _ rfl
  have hX1 : st1.data.regs.X1.toNat = height m0 := by
    have e := reg_val hm1 (r := .X1) rfl
    simp only [Sym.eval, SBool.eval, BinOp.apply, CmpOp.apply, low_W64, ext_W64, Env.ofMachine_regs] at e
    change (st1.data.regs.getXReg .X1).toBitVec.toNat = _
    rw [e]
    exact height_toNat _ _ _ d.residual d.nextRate64
  have hw2 : st1.data.regs.X2.toNat = width m0 := by
    have e := reg_val hm1 (r := .X2) rfl
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs] at e
    change (st1.data.regs.getXReg .X2).toBitVec.toNat = _
    rw [e]
    exact width_toNat _ d.width
  have hw3 : st1.data.regs.X3.toNat = width m0 := by
    have e := reg_val hm1 (r := .X3) rfl
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs] at e
    change (st1.data.regs.getXReg .X3).toBitVec.toNat = _
    rw [e]
    exact width_toNat _ d.width
  have hle : 272 + readCommitmentStack ≤ nextLevelStack := by native_decide
  refine ncall c hf1 hle (o := 0) (n := 0) (by native_decide) (hrc a s) hpc1 ?_
    (fun m' hq ↦ ⟨NativeRustcVm.SameOutside.mono hq.2.2.1 fun q hq' ↦ ?_, hq.2.2.2⟩)
    fun m2 hf2 hq _ hcs ↦ ?_
  · exact ⟨c.stackOk hf1 hle, c.rcAt hf1 hle, hx0.symm ▸ hts1, hx0.symm ▸ c.tstateOk hf1 hle, d.roots⟩
  · rcases hq' with ht | hs
    · exact .inr (.inr (.inl (hx0 ▸ ht)))
    · exact .inl hs
  · obtain ⟨h0, hn, hsame, -⟩ := hq
    rw [hX1, hw2, hw3] at h0 hn
    have hn' : NextAt m2.dmem (tA m0) a ((commitment m0).run s) := hx0 ▸ hn
    have hs2 : WhirStateAt m2.dmem (pA m0) w := by
      refine d.state.agree fun j hj _ ↦ ?_
      have hpj : InRange (pA m0) whirBytes (off (pA m0) j) :=
        NativeRustcVm.inRange_add (Nat.lt_of_lt_of_le hj (by decide : stateBytes ≤ whirBytes)) (by native_decide)
      rw [hsame _ ?_, hs1 _ ((ctx h).frame_outs _ (Or.inr hpj))]
      intro ht
      rcases ht with ht | hs
      · exact workspace_not_t h hpj (hx0 ▸ ht)
      · exact workspace_not_callee h hf1 hle hpj hs
    have harg : NativeRustcVm.WordAt m2.dmem m0.regs.SP.toBitVec (whirStackArg m0 0) := by
      have ha : NativeRustcVm.WordAt m0.dmem m0.regs.SP.toBitVec (whirStackArg m0 0) := by
        unfold whirStackArg
        rw [Nat.mul_zero, add_ofNat_zero]
        exact NativeRustcVm.wordAt_of_mapped d.arg.1
      refine NativeRustcVm.BytesAt.of_sameOutside
        (NativeRustcVm.BytesAt.of_sameOutside ha hs1 ?_) hsame ?_
      · intro j hj hf
        rw [NativeRustcVm.length_wordBytes] at hj
        have hnat := (frame_nat h hf).2
        have hwrap : m0.regs.SP.toBitVec.toNat + 8 ≤ 2 ^ 64 := d.arg.2
        rw [NativeRustcVm.toNat_add_ofNat (by omega), UInt64.toNat_toBitVec] at hnat
        omega
      · intro j hj hq
        rw [NativeRustcVm.length_wordBytes] at hj
        rcases hq with ht | hst
        · exact NativeRustcVm.Apart.not_inRange d.argApart d.arg.2 d.ts.footprint.1.2
            (NativeRustcVm.inRange_add hj (by native_decide)) (hx0 ▸ ht)
        · have hnat := (stack_nat h hf1 hle hst).2
          have hwrap : m0.regs.SP.toBitVec.toNat + 8 ≤ 2 ^ 64 := d.arg.2
          rw [NativeRustcVm.toNat_add_ofNat (by omega), UInt64.toNat_toBitVec] at hnat
          omega
    simp only [b0_length, b0Length] at *
    refine blk hp h b1_in_code (by simp [b1]) run_b1 (wfF h hf2) (mF h hf2)
      (by native_decide) rfl (by native_decide) hf2 rfl fun st3 hm3 hpc3 hf3 _ ↦ ?_
    have hdm3 := hm3.dmem_eq (wfF h hf2) rfl
    have hr3 := (hR.of_cs hcs).of_cs (fun r hr ↦ by cases r <;>
      first | contradiction | exact Match.reg_eq (mF h hf2) hm3 rfl rfl)
    have h0' : st3.data.regs.X0 = m2.regs.X0 := Match.reg_eq (r := .X0) (mF h hf2) hm3 rfl rfl
    simp only [PcOk, b1_length, b1Length] at hpc3
    sym_simp at hpc3
    cases he : (commitment m0).run s with
    | none =>
      have hz : m2.regs.X0 = 0 := by simpa [he, okWord, commitment] using h0
      have hp3 := (pc_cond hpc3).1 (by simp [Env.ofMachine_regs, show m2.regs.getXReg .X0 = 0 from hz])
      refine finish hp h hf3 (hp3.trans (lbl_11 hp)) (r := none) ?_ (h0'.trans hz)
        (fun _ _ h' ↦ nomatch h') (fun _ _ h' ↦ nomatch h')
      change ((commitment m0 >>= _) : VM WhirStateW).run s = none
      simp only [StateT.run_bind, Option.bind_eq_bind, he, Option.bind_none]
    | some res =>
      obtain ⟨⟨⟩, s1⟩ := res
      have hn1 := hn' () s1 he
      have hz : m2.regs.X0 = 1 := by simpa [he, okWord, commitment] using h0
      have hp3 := (pc_cond hpc3).2 (by simp [Env.ofMachine_regs, show m2.regs.getXReg .X0 = 1 from hz])
      exact cont st3 s1 hp3 hf3 hr3 (hdm3.symm ▸ harg) (hdm3.symm ▸ hs2) (hdm3.symm ▸ hn1)
        (readCommitment_open d.width he d.openings) he

end

end NativeRustcVmArm.Whir.NextLevel
