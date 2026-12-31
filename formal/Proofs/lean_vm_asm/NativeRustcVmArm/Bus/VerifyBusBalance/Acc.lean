module

public import NativeRustcVmArm.Bus.VerifyBusBalance.FrameCalls
public import Bridge.NativeRustcVmArm.Code.Vm.AccumulateSide.Names
public import NativeVm.Math.Tables.Rows

/-! Call the accumulator with a separate scratch form, output, and input slices. -/

namespace NativeRustcVmArm.Bus.VerifyBusBalance

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.VerifyBusBalance
open NativeVm.Model NativeRustcVmArm.Ring NativeRustcVm.Transcript NativeRustcVm.Bus
open NativeRustcVm.Layout NativeRustcVmArm.Bus.Gkr

@[expose] public section

abbrev scratch (m0 : MachineData) : BitVec 64 := off m0.regs.X3.toBitVec busScratchOff
abbrev Body (m0 m : MachineData) := Fr m0 7248 verifyBusBalanceStack slots keep (outs m0) m

def accWrites (m0 : MachineData) (o : Nat) : List (BitVec 64 × Nat) :=
  [(loc m0 o, 32), (m0.regs.X3.toBitVec, formsBytes), (scratch m0, formBufBytes)]

def AccInput (m0 m : MachineData) (o : Nat) (p : BitVec 64) (n : Nat) : Prop :=
  InOk m p n accumulateSideStack ∧ ∀ y ∈ accWrites m0 o, Apart p n y.1 y.2

structure AccReady [Labels] (m0 m : MachineData) (side o ol : Nat) (it : NativeRustcVm.Data.Item) : Prop where
  x0 : m.regs.X0.toBitVec = loc m0 o
  x1 : m.regs.X1 = m0.regs.X3
  x2 : m.regs.X2.toBitVec = scratch m0
  x3 : m.regs.X3.toNat = side
  x4 : m.regs.X4.toBitVec = rodataAddr it
  x5 : m.regs.X5.toNat = (sideBlocks side).length
  x6 : m.regs.X6 = m0.regs.X1
  x7 : m.regs.X7.toBitVec = loc m0 ol

abbrev AccWritten (m0 : MachineData) (o : Nat) (q : BitVec 64) : Prop :=
  InRange (loc m0 o) 32 q ∨ InRange m0.regs.X3.toBitVec formsBytes q ∨
    InRange (scratch m0) formBufBytes q

end

public section

variable [Labels] {a : NativeRustcVm.Region} {s0 : TState} {L : LayoutW} {pub : Vector UInt64 4} {m0 : MachineData}

omit [Labels] in
theorem forms_le_bus : formsBytes ≤ busBytes := by
  change busPointOff ≤ busBytes
  rw [busPointOff_eq, busBytes_eq]
  decide

/-- An argument apart from the entire bus is apart from its live subranges. -/
theorem apart_bus_slice (h : VerifyBusBalancePre a s0 L pub m0) {p : BitVec 64} {n o k : Nat}
    (ha : Apart p n m0.regs.X3.toBitVec busBytes) (ho : o < busBytes)
    (hk : o + k ≤ busBytes) : Apart p n (off m0.regs.X3.toBitVec o) k := by
  have hn : m0.regs.X3.toBitVec.toNat + busBytes ≤ 2 ^ 64 := (pre_bus h).2.1
  unfold Apart at ha ⊢
  rw [show (off m0.regs.X3.toBitVec o).toNat = m0.regs.X3.toBitVec.toNat + o from
    NativeRustcVm.toNat_add_ofNat (by omega)]
  omega

theorem apart_scratch (h : VerifyBusBalancePre a s0 L pub m0) {p : BitVec 64} {n : Nat}
    (ha : Apart p n m0.regs.X3.toBitVec busBytes) : Apart p n (scratch m0) formBufBytes :=
  apart_bus_slice h ha (by rw [busScratchOff_eq, busBytes_eq]; decide) (by rfl)

/-- The caller's bus is disjoint from any local in this frame. -/
theorem bus_apart (h : VerifyBusBalancePre a s0 L pub m0) {n o n' : Nat} (hn : n ≤ busBytes)
    (hon : o + n' ≤ 7248) : Apart m0.regs.X3.toBitVec n (loc m0 o) n' := by
  have hS := pre_stack h
  have hap := (pre_bus h).2.2.2.2.1
  have e := Sumcheck.toNat_stackBelow hS.2.1
  have hN := N_ge
  unfold Apart at hap ⊢
  rw [e] at hap
  rw [loc_toNat hS (by omega)]
  omega

/-- Proof of the input footprint, given separation from the returned value and the bus. -/
theorem acc_input (h : VerifyBusBalancePre a s0 L pub m0) {m : MachineData} {o n : Nat} {p : BitVec 64}
    (hio : InOk m p n accumulateSideStack) (hout : Apart p n (loc m0 o) 32)
    (hbus : Apart p n m0.regs.X3.toBitVec busBytes) : AccInput m0 m o p n := by
  refine ⟨hio, ?_⟩
  intro y hy
  simp only [accWrites, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl
  · exact hout
  · exact NativeRustcVm.Apart.mono_right hbus le_rfl (Nat.add_le_add_left forms_le_bus _)
  · exact apart_scratch h hbus

theorem acc_local (h : VerifyBusBalancePre a s0 L pub m0) {m : MachineData} (hf : Body m0 m)
    {o p n : Nat} (ho : o + 32 ≤ 7248) (hn : p + n ≤ 7248) (hd : p + n ≤ o ∨ o + 32 ≤ p) :
    AccInput m0 m o (loc m0 p) n :=
  acc_input h (loc_inOk h hf le_acc hn) (loc_apart' (pre_stack h) hn ho hd)
    (bus_apart h le_rfl hn).symm

theorem acc_ro (h : VerifyBusBalancePre a s0 L pub m0) {m : MachineData} (hf : Body m0 m)
    {o : Nat} (ho : o + 32 ≤ 7248) (it : NativeRustcVm.Data.Item) :
    AccInput m0 m o (rodataAddr it) it.bytes.length :=
  acc_input h (ro_ok h hf le_acc it).2.1 (loc_rodataApart h ho it).symm (ro_ok h hf le_acc it).2.2.symm

/-- Byte ranges of the bus are valid for any of the side callees. -/
theorem bus_local (h : VerifyBusBalancePre a s0 L pub m0) {m : MachineData} (hf : Body m0 m)
    {N o n : Nat} (hle : 7248 + N ≤ verifyBusBalanceStack) (hn : o + n ≤ busBytes) :
    InOk m (off m0.regs.X3.toBitVec o) n N := by
  have hb := pre_bus h
  have hnw : NativeRustcVm.NoWrap m0.regs.X3.toBitVec busBytes := hb.2.1
  have hm := NativeRustcVm.Mapped.sub hb.1 hn
  refine ⟨⟨fun i hi ↦ hf.kept _ (hm i hi), NativeRustcVm.NoWrap.sub hnw hn⟩, ?_⟩
  have hap := hf.apart (pre_stack h).2.1 hb.2.2.2.2.1 hle
  have he := NativeRustcVm.toNat_add_ofNat_le (a := m0.regs.X3.toBitVec) (i := o) (by
    unfold NativeRustcVm.NoWrap at hnw; omega)
  unfold OffStack Apart at hap ⊢
  change (m0.regs.X3.toBitVec + BitVec.ofNat 64 o).toNat + n ≤ _ ∨ _
  rcases he with he | ⟨he, ht⟩
  · rw [he]; omega
  · rw [he]; have : n = 0 := by unfold NativeRustcVm.NoWrap at hnw; omega
    simp [this]

end

public section
variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {L : LayoutW} {pub : Vector UInt64 4} {m0 : MachineData}

/-- Apply the exact accumulator spec, deriving its fit from the untouched slots of that side. -/
theorem acc_call (h : VerifyBusBalancePre a s0 L pub m0)
    (hacc : ∀ L rows bl F SL, Spec (Labels.label NativeRustcVmArm.Vm.AccumulateSide.entryLabel)
      (AccumulateSidePre L rows bl F SL) (AccumulateSidePost L rows bl F SL))
    {st : MachineState} {next : Int64} {R : MachineState → Prop} (hf : Body m0 st.data)
    (hpc : st.pc = Labels.label NativeRustcVmArm.Vm.AccumulateSide.entryLabel ∧ retOf st.data = next)
    {side o ol : Nat} {it : NativeRustcVm.Data.Item} (A : AccReady m0 st.data side o ol it)
    (hside : side < 3) (hit : it.bytes = (sideBlocks side).flatMap NativeRustcVm.Data.Block.bytes)
    (ho : o + 32 ≤ 7152) (hol : ol + busLayoutBytes ≤ o) (hlo : 64 ≤ o)
    {SL : BusLayoutW} (hSL : BusLayoutWAt st.data.dmem (loc m0 ol) SL)
    (hSLs : SL.tables.size = (sideBlocks side).length)
    {F : Array (Array FormW)} (hF : FormsAt st.data.dmem m0.regs.X3.toBitVec F)
    (hfit : FitsUpTo F side) (hp : (stackArg st.data 48).toNat < 64)
    (hfp : (stackArg st.data 8).toNat ≠ 0 →
      AccInput m0 st.data o (stackArg st.data 0).toBitVec (24 * (stackArg st.data 8).toNat))
    (hw : AccInput m0 st.data o (stackArg st.data 16).toBitVec (24 * (stackArg st.data 24).toNat))
    (hbeta : AccInput m0 st.data o (stackArg st.data 32).toBitVec 24)
    (hpt : AccInput m0 st.data o (stackArg st.data 40).toBitVec (24 * (stackArg st.data 48).toNat))
    (htree : AccInput m0 st.data o (stackArg st.data 56).toBitVec 24)
    {fps w pt : Array EW} {beta tree : EW} (ha : accArgs st.data = (fps,w,beta,pt,tree))
    (cont : ∀ m', Body m0 m' →
      OptEWAt m'.dmem (loc m0 o) (some (accumulateSide F side (sideOf L side) SL fps w beta pt tree).2) →
      FormsAt m'.dmem m0.regs.X3.toBitVec (accumulateSide F side (sideOf L side) SL fps w beta pt tree).1 →
      FitsUpTo (accumulateSide F side (sideOf L side) SL fps w beta pt tree).1 (side + 1) →
      Saved st.data m' →
      SameOutside st.data.dmem m'.dmem
        (fun q ↦ InRange (stackBelow st.data accumulateSideStack) accumulateSideStack q ∨ AccWritten m0 o q) →
      Eventually (step1 Host.exe) R ⟨m', next⟩) :
    Eventually (step1 Host.exe) R st := by
  have hS := pre_stack h
  have hb := pre_bus h
  have hfb := forms_le_bus
  have hsft : busScratchOff + formBufBytes = busBytes := rfl
  have hsfs : formsBytes ≤ busScratchOff := by change busPointOff ≤ busScratchOff; rw [busPointOff_eq,busScratchOff_eq]; decide
  obtain ⟨rows, hrows, -, hrw, hbb⟩ := (pre_lay h).rows
  have hl := lay_same h hf
  have hlay := NativeRustcVm.Tables.LayoutWAt.of_same (pre_lay h) hl
  have hrw' : NativeRustcVm.WordsAt st.data.dmem (off m0.regs.X1.toBitVec 80)
      (rows.toList.map Nat.toUInt64) :=
    NativeRustcVm.Tables.WordsAt.of_same hrw (hl.sub (o := 80) (k := 48) (by decide))
      (by simp [hrows, nTables, NativeVm.Math.Tables.tablesW_size])
  have hrout := ro_ok h hf le_acc it
  have hr := Fr.rodataAt hf (pre_ro h) hS.2.1 le_acc fun t i hi hq ↦ by
    rcases hq with hq | hq | hq
    · exact rodataApart_out (pre_tR h) (pre_ro h) (pre_ts h).footprint.1.2 t i hi hq
    · exact rodataApart_out (pre_busR h) (pre_ro h) hb.2.1 t i hi hq
    · exact rodataApart_out (pre_clR h) (pre_ro h) (pre_cl h).2.1 t i hi hq
  have hbl : 1 ≤ (sideBlocks side).length ∧ ∀ x ∈ sideBlocks side,
      x.owner < nTables ∧ x.tuple < NativeRustcVm.Data.tuples.length := by
    obtain rfl | rfl | rfl : side = 0 ∨ side = 1 ∨ side = 2 := by omega
    all_goals exact ⟨by decide +kernel, by decide +kernel⟩
  have hab := fits_accumulateSide hside hfit L.tableLogHeights rows SL hSLs.ge fps w beta pt tree
  have he := sideOf_eq hbb side
  have hsp : st.data.regs.SP.toBitVec = loc m0 0 := hf.sp.trans (Bus.add_zero' _).symm
  have hp0 : AccInput m0 st.data o st.data.regs.SP.toBitVec 64 := by
    rw [hsp]
    exact acc_local h hf (by omega) (by decide) (.inl (by omega))
  have hiL : AccInput m0 st.data o m0.regs.X1.toBitVec layoutBytes :=
    acc_input h ⟨⟨fun i hi ↦ hf.kept _ ((pre_layOk h).1.1 i hi), (pre_layOk h).1.2⟩,
        hf.apart hS.2.1 (pre_layOk h).2 le_acc⟩
      (by
        have ha : Apart m0.regs.X1.toBitVec layoutBytes (stackBelow m0 verifyBusBalanceStack)
            verifyBusBalanceStack := (pre_layOk h).2
        have hn := Sumcheck.toNat_stackBelow hS.2.1
        have hN := N_ge
        unfold Apart at ha ⊢
        rw [hn] at ha
        rw [loc_toNat hS (by omega)]
        omega) (pre_busL h).symm
  have hnwo : m0.regs.X3.toBitVec.toNat + busBytes ≤ 2 ^ 64 := hb.2.1
  have hsnum : (scratch m0).toNat = m0.regs.X3.toBitVec.toNat + busScratchOff :=
    NativeRustcVm.toNat_add_ofNat (by rw [busScratchOff_eq, busBytes_eq] at *; omega)
  have hpair : (accWrites m0 o).Pairwise fun x y ↦ Apart x.1 x.2 y.1 y.2 := by
    refine .cons ?_ (List.pairwise_pair.mpr ?_)
    · intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact (bus_apart h hfb (by omega)).symm
      · exact apart_scratch h (bus_apart h le_rfl (by omega)).symm
    · exact .inl (by change m0.regs.X3.toBitVec.toNat + formsBytes ≤ (scratch m0).toNat; omega)
  have hW : ∀ x ∈ accWrites m0 o, InOk st.data x.1 x.2 accumulateSideStack ∧ RodataApart x.1 x.2 := by
    intro x hx
    simp only [accWrites, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨loc_inOk h hf le_acc (by omega), loc_rodataApart h (by omega)⟩
    · have hio := bus_local h hf (o := 0) le_acc (by simpa only [Nat.zero_add] using hfb)
      rw [show off m0.regs.X3.toBitVec 0 = m0.regs.X3.toBitVec from Bus.add_zero' _] at hio
      exact ⟨hio, fun t ↦ NativeRustcVm.Apart.mono (pre_busR h t) le_rfl
        (Nat.add_le_add_left hfb _) le_rfl le_rfl⟩
    · exact ⟨bus_local h hf le_acc (by rw [hsft]), fun t ↦
        (apart_scratch h (pre_busR h t).symm).symm⟩
  refine Fr.callLocal (o := o) (n := 32) (X := AccWritten m0 o)
    hf hS.2.1 le_acc keep_callee (slots_lo ho) (by omega) (outs_not_frame h) ?_
    (hacc L rows (sideBlocks side) F SL) hpc ?_ ?_ ?_
  · intro q hq
    rcases hq with hq | hq | hq
    · exact .inr hq
    · exact .inl (.inr (.inl (forms_sub hb.2.1 hq)))
    · exact .inl (.inr (.inl (bus_sub hb.2.1 hsft.le hq)))
  · unfold AccumulateSidePre
    simp only [A.x0, A.x1, A.x2, A.x3, A.x4, A.x5, A.x6, A.x7, ha]
    refine ⟨hf.stackOk hS rfl le_acc, hr, hside, hF, hbl.1, trivial, hbl.2,
      hit ▸ hrout.1, hlay, hrows, hrw', hSL, hSLs, hp, hab.1, hpair, hW, ?_⟩
    intro x hx
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hx
    · have hr' := acc_ro h hf (o := o) (by omega) it
      rwa [hit, length_blocks] at hr'
    · exact hiL
    · exact acc_local h hf (by omega) (by omega) (.inl hol)
    · exact hp0
    · exact hw
    · exact hbeta
    · exact hpt
    · exact htree
    · split at hx
      · simp at hx
      · rename_i hne
        have he : x = ((stackArg st.data 0).toBitVec, 24 * (stackArg st.data 8).toNat) :=
          List.mem_singleton.mp hx
        subst x
        exact hfp hne
  · intro m' hq
    unfold AccumulateSidePost at hq
    simp only [A.x0, A.x1, A.x2, A.x3, ha] at hq
    exact ⟨NativeRustcVm.SameOutside.mono hq.2.2.1 fun _ hq' ↦ by
      rcases hq' with hq' | hq' | hq' | hq'
      · exact .inr (.inl hq')
      · exact .inr (.inr (.inl hq'))
      · exact .inr (.inr (.inr hq'))
      · exact .inl hq', hq.2.2.2⟩
  · intro m' hf' hq _ hs
    unfold AccumulateSidePost at hq
    simp only [A.x0, A.x1, A.x2, A.x3, ha, he] at hq
    rw [he] at hab
    exact cont m' hf' hq.1 hq.2.1 hab.2 hq.2.2.2 hs

end

end NativeRustcVmArm.Bus.VerifyBusBalance
