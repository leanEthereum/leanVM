module

public import NativeRustcVmArm.Bus.AccumulateSide.StartKnown

/-! The three unrolled framework selector additions. -/

namespace NativeRustcVmArm.Bus.AccumulateSide

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.AccumulateSide
open NativeRustcVmArm.Ring NativeRustcVm.Bus NativeRustcVm.Layout NativeVm.Model
open NativeRustcVm (EWAt)

@[expose] public section

abbrev onesCarry : List (Sym × Nat) :=
  [(.load 0 16 8, 24), (.load 0 32 8, 25), (.load 0 24 8, 26),
    (.reg .X23, 18), (.reg .X20, 7), (.reg .X21, 6), (.reg .X24, 2), (.reg .X25, 3),
    (.reg .X27, 13), (.reg .X28, 14), (.reg .X19, 12),
    (.load 0 96 8, 12), (.load 0 104 8, 2), (.load 0 112 8, 13),
    (.load 0 136 8, 1), (.load 0 144 8, 5), (.load 0 40 8, 0), (.load 0 152 8, 4)]

abbrev onesSum : List (Sym × Nat) := [(.load 0 168 8, 27), (.reg .X29, 28), (.reg .X22, 29)]
abbrev onesCount : List (Sym × Nat) := [(.reg .X26, 17)]

def onesValues (SL : BusLayoutW) (m0 : MachineData) (j : Nat) : Nat → UInt64
  | 27 => (onF SL m0 j).c0 | 28 => (onF SL m0 j).c1 | 29 => (onF SL m0 j).c2
  | i => frameworkValues SL m0 i

end

public section

variable [Host] {m0 : MachineData} {L : LayoutW} {rows : Array Nat}
  {bl : List NativeRustcVm.Data.Block} {Fm : Array (Array FormW)} {SL : BusLayoutW} {k : Nat}

private theorem transportOnes {m : MachineData} {D : List (Sym × Nat)} {j j' : Nat}
    (hf : St m0 (onesValues SL m0 j) D m)
    (hd : ∀ p ∈ D, p.2 < 27 ∨ 29 < p.2) : St m0 (onesValues SL m0 j') D m :=
  ⟨hf.fr, Holds.congrV hf.hd fun p hp ↦ by
    have := hd p hp
    cases p with
    | mk l i =>
      unfold onesValues
      split <;> first | rfl | omega⟩

private theorem finalOnes {m : MachineData} {D : List (Sym × Nat)} {j : Nat}
    (hj : SL.framework.size = j) (hf : St m0 (onesValues SL m0 j) D m) :
    St m0 (frameworkValues SL m0) D m := by
  subst j
  refine ⟨hf.fr, Holds.congrV hf.hd fun p _ ↦ ?_⟩
  rcases p with ⟨_, i⟩
  change onesValues SL m0 SL.framework.size i = frameworkValues SL m0 i
  unfold onesValues
  split <;> rfl

private theorem wordAt224 {m : MachineData} {x : EW}
    (hx : EWAt m.dmem (frameWord m0 224) x) :
    tval (rs0 m0) m (.load 0 224 8) = x.c0 ∧
      tval (rs0 m0) m (.load 0 232 8) = x.c1 ∧
      tval (rs0 m0) m (.load 0 240 8) = x.c2 := by
  obtain ⟨h0, h1, h2⟩ := NativeRustcVm.ewAt_iff.mp hx
  change NativeRustcVm.WordAt m.dmem (base m0 F + BitVec.ofNat 64 224 + BitVec.ofNat 64 8) x.c1 at h1
  change NativeRustcVm.WordAt m.dmem (base m0 F + BitVec.ofNat 64 224 + BitVec.ofNat 64 16) x.c2 at h2
  rw [NativeRustcVm.addr_add_add] at h1 h2
  exact ⟨tval_load rfl h0, tval_load rfl h1, tval_load rfl h2⟩

private theorem eqCount (h : Pre L rows bl Fm SL m0) {m : MachineData} {V : Nat → UInt64}
    {D : List (Sym × Nat)} (hd : Holds (rs0 m0) V D m)
    (hr : (.reg .X26, 17) ∈ D) (hv : V 17 = sv m0 17) {n : Nat} (hn : n < 2 ^ 64) :
    SBool.eval (Env.ofMachine m (rs0 m0)) (.cmp .eq .W64 (.reg .X26) (.lit n)) =
      decide (SL.framework.size = n) := by
  have he := slotBits hd hr
  simp only [SBool.eval, CmpOp.apply, low_W64, he, hv]
  change ((sv m0 17).toBitVec == BitVec.ofNat 64 n) = _
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, decide_eq_true_eq, ← sv17 h]
  constructor
  · intro ht
    have := congrArg BitVec.toNat ht
    simpa only [UInt64.toNat_toBitVec, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] using this
  · intro ht
    apply BitVec.eq_of_toNat_eq
    simpa only [UInt64.toNat_toBitVec, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] using ht

private theorem completeOnes (hp : Placed code k) (h : Pre L rows bl Fm SL m0)
    {m : MachineData} (hf : St m0 (frameworkValues SL m0) (onesCarry ++ onesSum) m)
    (hG : FormsAt m.dmem m0.regs.X1.toBitVec Fm) {R : MachineState → Prop}
    (cont : ∀ st, FrameworkReady SL m0 st → FormsAt st.dmem m0.regs.X1.toBitVec Fm →
      Eventually (step1 Host.exe) R ⟨st, Host.addrOf (k + b21Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b20Offset)⟩ := by
  have hwf := Bus.wf_frame h.stack (show F ≤ N by native_decide) hf.fr.kept
  have hm := Bus.match_frame h.stack (show F ≤ N by native_decide) (by native_decide) hf.fr.sp
  refine St.run h.stack (A := 0) (rs := []) (sz := [368]) rfl
    (b20_in_code.trans hp.1 (by simp [b20])) run_b20 hf.fr hf.hd hwf hm rfl (by native_decide)
    (D' := frameworkSlots) (E := []) (by native_decide) (by native_decide) (fun _ _ _ hp ↦ nomatch hp)
    fun st hm' hpc hs ↦ ?_
  have hs' : FrameworkReady SL m0 st.data := by simpa only [List.append_nil] using hs
  have hc : st.pc = Host.addrOf (k + b21Offset) := by
    change st.pc = Host.addrOf (k + b20Offset + b20.length) at hpc
    simpa only [Nat.add_assoc, b20_next] using hpc
  exact Gkr.at_pc hc (cont st.data hs' (keep_forms h (frameworkWrites h.stack hm' hwf (by native_decide)) hG))

/-- The compiler skips every framework selector at size zero. -/
theorem ones_empty (hp : Placed code k) (h : Pre L rows bl Fm SL m0)
    {m : MachineData} (hz : SL.framework.size = 0) (hf : OnesReady SL m0 m)
    (hG : FormsAt m.dmem m0.regs.X1.toBitVec Fm) {R : MachineState → Prop}
    (cont : ∀ st, FrameworkReady SL m0 st → FormsAt st.dmem m0.regs.X1.toBitVec Fm →
      Eventually (step1 Host.exe) R ⟨st, Host.addrOf (k + b21Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b9Offset)⟩ := by
  let D := frameworkSlots.filter (fun p ↦ p.2 < 27 || 29 < p.2)
  have hwf := Bus.wf_frame h.stack (show F ≤ N by native_decide) hf.fr.kept
  have hm := Bus.match_frame h.stack (show F ≤ N by native_decide) (by native_decide) hf.fr.sp
  refine St.run h.stack (A := 0) (rs := []) (sz := [368]) rfl
    (b9_in_code.trans hp.1 (by simp [b9])) run_b9 hf.fr hf.hd hwf hm rfl (by native_decide)
    (D' := D) (E := onesSum) (by native_decide) (by native_decide) ?_ fun st hm' hpc hst ↦ ?_
  · intro st hm' p hp'
    simp only [onesSum, List.mem_cons, List.mem_nil_iff, or_false] at hp'
    rcases hp' with rfl | rfl | rfl
    · rw [tval_write hm' rfl rfl (by native_decide) (v := .lit 1)
        (by intro i hi; interval_cases i <;> rfl)]
      change _ = (onF SL m0 SL.framework.size).c0
      rw [hz]; rfl
    · rw [tval_reg_of hm' (r := .X29) (s := .lit 0) rfl]
      change _ = (onF SL m0 SL.framework.size).c1
      rw [hz]; rfl
    · rw [tval_reg_of hm' (r := .X22) (s := .lit 0) rfl]
      change _ = (onF SL m0 SL.framework.size).c2
      rw [hz]; rfl
  · have hs : FrameworkReady SL m0 st.data := ⟨hst.fr, narrowDesc hst.hd (by native_decide)⟩
    have hc : st.pc = Host.addrOf (k + b21Offset) := hpc.trans (hp.label (j := b21Offset) label_12_at)
    exact Gkr.at_pc hc (cont st.data hs (keep_forms h (frameworkWrites h.stack hm' hwf (by native_decide)) hG))

/-- Evaluate framework placement zero and add its three limbs to the initial one. -/
theorem ones_first (hp : Placed code k) (h : Pre L rows bl Fm SL m0)
    (he : Spec (Labels.label NativeRustcVmArm.Vm.EqEvalFnOfProgramEvaluate.entryLabel)
      EqEvalFnOfProgramEvaluatePre EqEvalFnOfProgramEvaluatePost)
    {m : MachineData} (hn : 0 < SL.framework.size) (hf : OnesReady SL m0 m)
    (hG : FormsAt m.dmem m0.regs.X1.toBitVec Fm) {R : MachineState → Prop}
    (rest : ∀ st, St m0 (onesValues SL m0 1) ((onesCarry ++ onesCount) ++ onesSum) st →
      FormsAt st.dmem m0.regs.X1.toBitVec Fm → 1 < SL.framework.size →
      Eventually (step1 Host.exe) R ⟨st, Host.addrOf (k + b16Offset)⟩)
    (finish : ∀ st, FrameworkReady SL m0 st → FormsAt st.dmem m0.regs.X1.toBitVec Fm →
      Eventually (step1 Host.exe) R ⟨st, Host.addrOf (k + b21Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b14Offset)⟩ := by
  have hf' : St m0 (onesValues SL m0 1) onesSlots m := by
    refine ⟨hf.fr, Holds.congrV hf.hd fun p hp ↦ ?_⟩
    have hlt : ∀ p' ∈ onesSlots, p'.2 < 27 := by native_decide
    have := hlt p hp
    unfold onesValues
    split <;> first | rfl | omega
  have h23 : m.regs.X23 = sv m0 18 :=
    Holds.reg hf.hd (r := .X23) (i := 18) (by native_decide)
  have h28 : m.regs.X28 = stackArg m0 48 :=
    Holds.reg hf.hd (r := .X28) (i := 14) (by native_decide)
  have h27 : m.regs.X27 = stackArg m0 40 :=
    Holds.reg hf.hd (r := .X27) (i := 13) (by native_decide)
  refine callFwSelector h he hn (b14_in_code.trans hp.1 (by simp [b14])) run_b14
    rfl (by native_decide) rfl rfl rfl rfl rfl hf' (E := onesCarry ++ onesCount)
    (by native_decide) (by native_decide) rfl (by native_decide) (by native_decide) h23 h28 h27 hG fun st hf1 hx hG1 ↦ ?_
  have hwf := Bus.wf_frame h.stack (show F ≤ N by native_decide) hf1.fr.kept
  have hm := Bus.match_frame h.stack (show F ≤ N by native_decide) (by native_decide) hf1.fr.sp
  have hnext : k + b14Offset + b14.length = k + b15Offset := by rw [Nat.add_assoc, b14_next]
  rw [hnext]
  have ⟨hc0, hc1, hc2⟩ := wordAt224 hx
  have hyn : onF SL m0 1 = 1 + sel SL m0 0 := onesF_succ SL (ptA m0) 0
  refine St.run h.stack (A := 0) (rs := []) (sz := [368]) rfl
    (b15_in_code.trans hp.1 (by simp [b15])) run_b15 hf1.fr hf1.hd hwf hm rfl (by native_decide)
    (D' := onesCarry ++ onesCount) (E := onesSum) (by native_decide) (by native_decide)
    ?_ fun st' hm' hc hf2 ↦ ?_
  · intro st' hm' p hp'
    simp only [onesSum, List.mem_cons, List.mem_nil_iff, or_false] at hp'
    rcases hp' with rfl | rfl | rfl
    · rw [tval_write hm' rfl rfl (by native_decide)
        (v := .bin .eor .W64 (.load 0 224 8) (.lit 1))
        (by intro i hi; interval_cases i <;> rfl), ofBitVec_eor]
      change tval (rs0 m0) st (.load 0 224 8) ^^^ 1 = (onF SL m0 1).c0
      rw [hc0, hyn, add_c0, c0_one, UInt64.xor_comm]
    · rw [tval_reg_of hm' (r := .X29) (s := .load 0 232 8) rfl]
      change tval (rs0 m0) st (.load 0 232 8) = (onF SL m0 1).c1
      rw [hc1, hyn, add_c1, c1_one, UInt64.zero_xor]
    · rw [tval_reg_of hm' (r := .X22) (s := .load 0 240 8) rfl]
      change tval (rs0 m0) st (.load 0 240 8) = (onF SL m0 1).c2
      rw [hc2, hyn, add_c2, c2_one, UInt64.zero_xor]
  · have hG2 := keep_forms h (frameworkWrites h.stack hm' hwf (by native_decide)) hG1
    have hz := eqCount h hf1.hd (by native_decide) rfl (by decide : 1 < 2 ^ 64)
    change st'.pc = (if _ then _ else _) at hc
    rw [hz, hp.label (j := b20Offset) label_11_at] at hc
    by_cases hq : SL.framework.size = 1
    · have hp' : st'.pc = Host.addrOf (k + b20Offset) := by simpa [hq] using hc
      have hh : St m0 (onesValues SL m0 1) (onesCarry ++ onesSum) st'.data :=
        ⟨hf2.fr, narrowDesc hf2.hd (by native_decide)⟩
      exact Gkr.at_pc hp' (completeOnes hp h (finalOnes hq hh) hG2 finish)
    · have hfall : k + b15Offset + b15.length = k + b16Offset := by rw [Nat.add_assoc, b15_next]
      have hp' : st'.pc = Host.addrOf (k + b16Offset) := by simpa [hq, hfall] using hc
      exact Gkr.at_pc hp' (rest st'.data hf2 hG2 (by omega))

private def sumShift (i : Nat) : Nat := if 27 ≤ i ∧ i ≤ 29 then i + 7 else i
private def sumsAt (SL : BusLayoutW) (m0 : MachineData) (j : Nat) : Nat → UInt64
  | 34 => (onF SL m0 (j + 1)).c0 | 35 => (onF SL m0 (j + 1)).c1 | 36 => (onF SL m0 (j + 1)).c2
  | i => onesValues SL m0 j i

omit [Host] in
private theorem oldSum {i : Nat} (hi : i < 34) (j : Nat) :
    sumsAt SL m0 j i = onesValues SL m0 j i := by
  unfold sumsAt
  split <;> first | rfl | omega

omit [Host] in
private theorem nextSum (i j : Nat) (hi : i < 34) :
    sumsAt SL m0 j (sumShift i) = onesValues SL m0 (j + 1) i := by
  by_cases h : 27 ≤ i ∧ i ≤ 29
  · have : i = 27 ∨ i = 28 ∨ i = 29 := by omega
    rcases this with rfl | rfl | rfl <;> rfl
  · rw [sumShift, ite_eq_right h, oldSum hi]
    unfold onesValues
    split <;> first | rfl | omega

private theorem shiftSum {m : MachineData} {D E : List (Sym × Nat)} {j : Nat}
    (hf : St m0 (sumsAt SL m0 j) E m)
    (hi : ∀ p ∈ D, p.2 < 34)
    (he : (D.map fun p ↦ (p.1, sumShift p.2)).all (E.contains ·) = true) :
    St m0 (onesValues SL m0 (j + 1)) D m := by
  refine ⟨hf.fr, fun p hp ↦ ?_⟩
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp he _
    (List.mem_map_of_mem hp))
  exact (hf.hd _ hm).trans (nextSum p.2 j (hi _ hp))

private abbrev newSum : List (Sym × Nat) :=
  [(.load 0 168 8, 34), (.reg .X29, 35), (.reg .X22, 36)]

private def sumLimb (o : Nat) (s : Sym) : Sym := .bin .eor .W64 (.load 0 o 8) s

private theorem runAddOnes (h : Pre L rows bl Fm SL m0) {m : MachineData} {i j : Nat}
    {ds : List Directive} {S : SState} {x : Exit}
    {D E : List (Sym × Nat)} (hf : St m0 (onesValues SL m0 j) D m)
    (hD : ∀ p ∈ D, p.2 < 34) (hG : FormsAt m.dmem m0.regs.X1.toBitVec Fm)
    (hv : EWAt m.dmem (frameWord m0 224) (sel SL m0 j))
    (hp : ds.IsInfixAt Host.prog i) (hr : exec ds sF = some (S, x))
    (hs : S.sp = .ptr 0 0) (hw : wrOk S = true)
    (ht : trackOk [368] S D E = true)
    {sc : Sym} (hsc : (sc, 27) ∈ D) (h1 : (.reg .X29, 28) ∈ D) (h2 : (.reg .X22, 29) ∈ D)
    (hw0 : ∀ q < 8, findWrite 0 (168 + q) S.mem = some (sumLimb 224 sc, q))
    (hw1 : S.reg .X29 = some (sumLimb 232 (.reg .X29)))
    (hw2 : S.reg .X22 = some (sumLimb 240 (.reg .X22)))
    (more : List (Sym × Nat))
    (hnloc : ((E ++ newSum) ++ more).all (fun p ↦ loc0 p.1) = true)
    (hextra : ∀ st, Match (Env.ofMachine m (rs0 m0)) S st →
      Holds (rs0 m0) (sumsAt SL m0 j) newSum st → Holds (rs0 m0) (sumsAt SL m0 j) more st)
    {R : MachineState → Prop}
    (cont : ∀ st, St m0 (sumsAt SL m0 j) (E ++ (newSum ++ more)) st.data →
      FormsAt st.data.dmem m0.regs.X1.toBitVec Fm →
      PcOk (Env.ofMachine m (rs0 m0)) x (Host.addrOf (i + ds.length)) st →
      Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf i⟩ := by
  have hd := Holds.congrV hf.hd fun p hp ↦ (oldSum (hD p hp) j).symm
  have hwf := Bus.wf_frame h.stack (show F ≤ N by native_decide) hf.fr.kept
  have hm := Bus.match_frame h.stack (show F ≤ N by native_decide) (by native_decide) hf.fr.sp
  have ⟨he0, he1, he2⟩ := wordAt224 hv
  have hy : onF SL m0 (j + 1) = onF SL m0 j + sel SL m0 j := onesF_succ SL (ptA m0) j
  have hnew : ∀ st, Match (Env.ofMachine m (rs0 m0)) S st →
      Holds (rs0 m0) (sumsAt SL m0 j) newSum st := by
    intro st hm' p hp
    simp only [newSum, List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · rw [tval_write hm' rfl rfl (by native_decide) hw0, sumLimb, ofBitVec_eor]
      change tval (rs0 m0) m (.load 0 224 8) ^^^ tval (rs0 m0) m sc = (onF SL m0 (j + 1)).c0
      rw [he0, hf.hd _ hsc, hy, add_c0, UInt64.xor_comm]
      rfl
    · rw [tval_reg_of hm' hw1, sumLimb, ofBitVec_eor]
      change tval (rs0 m0) m (.load 0 232 8) ^^^ tval (rs0 m0) m (.reg .X29) = (onF SL m0 (j + 1)).c1
      rw [he1, hf.hd _ h1, hy, add_c1, UInt64.xor_comm]
      rfl
    · rw [tval_reg_of hm' hw2, sumLimb, ofBitVec_eor]
      change tval (rs0 m0) m (.load 0 240 8) ^^^ tval (rs0 m0) m (.reg .X22) = (onF SL m0 (j + 1)).c2
      rw [he2, hf.hd _ h2, hy, add_c2, UInt64.xor_comm]
      rfl
  refine St.run h.stack (A := 0) (rs := []) (sz := [368]) rfl hp hr hf.fr hd hwf hm hs hw
    (D' := E) (E := newSum ++ more) (by simpa only [List.append_assoc] using hnloc) ht
    (fun st hm' ↦ Holds.append (hnew st hm') (hextra st hm' (hnew st hm')))
    (fun st hm' hpc hf' ↦ cont st hf' (keep_forms h (frameworkWrites h.stack hm' hwf hw) hG) hpc)

private abbrev secondTotal := (onesCarry ++ onesSum) ++ [(.reg .X8, 27)]
private abbrev thirdCall := onesCarry ++ [(.reg .X26, 27), (.reg .X29, 28), (.reg .X22, 29)]

private theorem ones_third (hp : Placed code k) (h : Pre L rows bl Fm SL m0)
    (he : Spec (Labels.label NativeRustcVmArm.Vm.EqEvalFnOfProgramEvaluate.entryLabel)
      EqEvalFnOfProgramEvaluatePre EqEvalFnOfProgramEvaluatePost)
    {m : MachineData} (hn : 2 < SL.framework.size) (hf : St m0 (onesValues SL m0 2) secondTotal m)
    (hG : FormsAt m.dmem m0.regs.X1.toBitVec Fm) {R : MachineState → Prop}
    (finish : ∀ st, FrameworkReady SL m0 st → FormsAt st.dmem m0.regs.X1.toBitVec Fm →
      Eventually (step1 Host.exe) R ⟨st, Host.addrOf (k + b21Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b18Offset)⟩ := by
  refine callFwSelector h he hn (b18_in_code.trans hp.1 (by simp [b18])) run_b18
    rfl (by native_decide) rfl rfl rfl rfl rfl hf (E := thirdCall)
    (by native_decide) (by native_decide) rfl (by native_decide) (by native_decide)
    (Holds.reg hf.hd (r := .X23) (i := 18) (by native_decide))
    (Holds.reg hf.hd (r := .X28) (i := 14) (by native_decide))
    (Holds.reg hf.hd (r := .X27) (i := 13) (by native_decide)) hG fun st hf1 hx hG1 ↦ ?_
  rw [Nat.add_assoc, b18_next]
  refine runAddOnes h hf1 (by native_decide) hG1 hx
    (b19_in_code.trans hp.1 (by simp [b19])) run_b19 rfl (by native_decide)
    (E := onesCarry) (by native_decide) (sc := .reg .X26) (by native_decide) (by native_decide) (by native_decide)
    (by intro i hi; interval_cases i <;> rfl) rfl rfl [] (by native_decide)
    (fun _ _ _ _ hp ↦ nomatch hp) fun st' hh hG2 hpc ↦ ?_
  have hp' : st'.pc = Host.addrOf (k + b20Offset) := by
    change st'.pc = Host.addrOf (k + b19Offset + b19.length) at hpc
    simpa only [Nat.add_assoc, b19_next] using hpc
  have hsize : SL.framework.size = 3 := by have := fw_le h; omega
  have hfin : St m0 (onesValues SL m0 3) (onesCarry ++ onesSum) st'.data :=
    shiftSum hh (by native_decide) (by native_decide)
  exact Gkr.at_pc hp' (completeOnes hp h (finalOnes hsize hfin) hG2 finish)

/-- Evaluate framework placement one, and placement two when present. -/
theorem ones_rest (hp : Placed code k) (h : Pre L rows bl Fm SL m0)
    (he : Spec (Labels.label NativeRustcVmArm.Vm.EqEvalFnOfProgramEvaluate.entryLabel)
      EqEvalFnOfProgramEvaluatePre EqEvalFnOfProgramEvaluatePost)
    {m : MachineData} (hn : 1 < SL.framework.size)
    (hf : St m0 (onesValues SL m0 1) ((onesCarry ++ onesCount) ++ onesSum) m)
    (hG : FormsAt m.dmem m0.regs.X1.toBitVec Fm) {R : MachineState → Prop}
    (finish : ∀ st, FrameworkReady SL m0 st → FormsAt st.dmem m0.regs.X1.toBitVec Fm →
      Eventually (step1 Host.exe) R ⟨st, Host.addrOf (k + b21Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b16Offset)⟩ := by
  refine callFwSelector h he hn (b16_in_code.trans hp.1 (by simp [b16])) run_b16
    rfl (by native_decide) rfl rfl rfl rfl rfl hf (E := (onesCarry ++ onesCount) ++ onesSum)
    (by native_decide) (by native_decide) rfl (by native_decide) (by native_decide)
    (Holds.reg hf.hd (r := .X23) (i := 18) (by native_decide))
    (Holds.reg hf.hd (r := .X28) (i := 14) (by native_decide))
    (Holds.reg hf.hd (r := .X27) (i := 13) (by native_decide)) hG fun st hf1 hx hG1 ↦ ?_
  rw [Nat.add_assoc, b16_next]
  refine runAddOnes h hf1 (by native_decide) hG1 hx
    (b17_in_code.trans hp.1 (by simp [b17])) run_b17 rfl (by native_decide)
    (E := onesCarry) (by native_decide) (sc := .load 0 168 8) (by native_decide) (by native_decide) (by native_decide)
    (by intro i hi; interval_cases i <;> rfl) rfl rfl [(.reg .X8, 34)] (by native_decide) ?_
    fun st' hh hG2 hpc ↦ ?_
  · intro st' hm' hs p hp
    have hp' := List.mem_singleton.mp hp
    subst p
    have he := tval_reg_of hm' (rs' := rs0 m0) (r := .X8) (s := sumLimb 224 (.load 0 168 8)) rfl
    have hw := tval_write hm' (rs' := rs0 m0) (o := 168) rfl rfl (by native_decide)
      (v := sumLimb 224 (.load 0 168 8)) (by intro i hi; interval_cases i <;> rfl)
    exact he.trans (hw.symm.trans (hs (.load 0 168 8, 34) (by native_decide)))
  · have hz := eqCount h hf1.hd (by native_decide) rfl (by decide : 2 < 2 ^ 64)
    change st'.pc = (if _ then _ else _) at hpc
    rw [hz, hp.label (j := b20Offset) label_11_at] at hpc
    have hfin : St m0 (onesValues SL m0 2) secondTotal st'.data :=
      shiftSum hh (by native_decide) (by native_decide)
    by_cases hq : SL.framework.size = 2
    · have hp' : st'.pc = Host.addrOf (k + b20Offset) := by simpa [hq] using hpc
      have hh' : St m0 (onesValues SL m0 2) (onesCarry ++ onesSum) st'.data :=
        ⟨hfin.fr, narrowDesc hfin.hd (by native_decide)⟩
      exact Gkr.at_pc hp' (completeOnes hp h (finalOnes hq hh') hG2 finish)
    · have hfall : k + b17Offset + b17.length = k + b18Offset := by rw [Nat.add_assoc, b17_next]
      have hp' : st'.pc = Host.addrOf (k + b18Offset) := by simpa [hq, hfall] using hpc
      exact Gkr.at_pc hp' (ones_third hp h he (by omega) hfin hG2 finish)

/-- All selector paths reconverge at `b21`. -/
theorem ones_spec (hp : Placed code k) (h : Pre L rows bl Fm SL m0)
    (he : Spec (Labels.label NativeRustcVmArm.Vm.EqEvalFnOfProgramEvaluate.entryLabel)
      EqEvalFnOfProgramEvaluatePre EqEvalFnOfProgramEvaluatePost)
    {m : MachineData} (hf : OnesReady SL m0 m)
    (hG : FormsAt m.dmem m0.regs.X1.toBitVec Fm) {R : MachineState → Prop}
    (finish : ∀ st, FrameworkReady SL m0 st → FormsAt st.dmem m0.regs.X1.toBitVec Fm →
      Eventually (step1 Host.exe) R ⟨st, Host.addrOf (k + b21Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m, onesEntry SL k⟩ := by
  by_cases hz : SL.framework.size = 0
  · simpa only [onesEntry, hz, ↓reduceIte] using ones_empty hp h hz hf hG finish
  · have hn : 0 < SL.framework.size := by omega
    have hw := ones_first hp h he hn hf hG (fun _ hf hG hn ↦ ones_rest hp h he hn hf hG finish) finish
    simpa only [onesEntry, hz, ↓reduceIte] using hw

end
end NativeRustcVmArm.Bus.AccumulateSide
