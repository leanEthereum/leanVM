module

public import Bridge.NativeRustcVmArm.Code.Vm.EWSquare.Names
public import NativeRustcVmArm.Ring.Weight.Step
public meta import NativeRustcVmArm.Ring.Weight.Basic

/-! Both nonempty coefficient loops square the powers in place, using the same scratch slot. -/

namespace NativeRustcVmArm.Ring.Weight

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Vm.RingWeight
open NativeRustcVmArm.Arrays (after calleeRegs mem_calleeRegs)
open NativeRustcVm (EWAt)

set_option linter.concreteInstances false

@[expose] public section

abbrev SquareSpec [Host] := Spec (Labels.label NativeRustcVmArm.Vm.EWSquare.entryLabel) EWSquarePre EWSquarePost

/-- The non-loop registers, including the total and the coefficient index, are preserved. -/
def Stable (p t : XReg) (m ref : MachineData) : Prop :=
  ∀ r ∈ calleeRegs, r ≠ p → r ≠ t → r ≠ .X25 → m.regs.getXReg r = ref.regs.getXReg r

structure SqI (m0 : MachineData) (p t : XReg) (P : Array EW) (ref : MachineData)
    (i : Nat) (m : MachineData) : Prop where
  fr : WFr m0 m
  args : Meta m0 m
  stable : Stable p t m ref
  ptr : (m.regs.getXReg p).toBitVec = slotA m0 i
  count : m.regs.X25.toBitVec = BitVec.ofNat 64 (24*(nR m0-i))
  powers : PowAt m0 m.dmem (fun j ↦ if j < i then (P.getD j 0).square else P.getD j 0)

/-- What the two symbolic blocks differ in: their power register, temporary, and loop label. -/
structure SqCode [Host] (p t : XReg) (a b : Nat) (l : Label) where
  prep : List Directive
  store : List Directive
  prepAt : prep.IsInfixAt Host.prog a
  storeAt : store.IsInfixAt Host.prog b
  next : Host.addrOf (a+prep.length) = Host.addrOf b
  loop : Labels.label l = Host.addrOf a
  hprep : exec prep frameS = some (after prep frameS, .call NativeRustcVmArm.Vm.EWSquare.entryLabel)
  hstore : exec store (sqRetS p) = some (after store (sqRetS p),
    .cond (.not (.cmp .eq .W64 (.reg .X25) (.lit 24))) l)
  ptr0 : (after prep frameS).reg .X0 = some (.ptr 0 928)
  ptr1 : (after prep frameS).reg .X1 = some (.reg p)
  temp : (after prep frameS).reg t = some (.bin .add .W64 (.reg p) (.lit 24))
  keepP : (after prep frameS).reg p = some (.reg p)
  keepN : (after prep frameS).reg .X25 = some (.reg .X25)
  prepMem : (after prep frameS).mem = []
  prepSP : (after prep frameS).sp = .ptr 0 0
  storeSP : (after store (sqRetS p)).sp = .ptr 0 (-912)
  ptrNext : (after store (sqRetS p)).reg p = some (.reg t)
  countNext : (after store (sqRetS p)).reg .X25 = some (.bin .sub .W64 (.reg .X25) (.lit 24))
  writes : ∀ w ∈ (after store (sqRetS p)).mem, w.r = 1 ∧ w.off+w.n ≤ 24
  w0 : ∀ i < 8, findWrite 1 (0+i) (after store (sqRetS p)).mem = some (.load 0 16 8,i)
  w1 : ∀ i < 8, findWrite 1 (8+i) (after store (sqRetS p)).mem = some (.load 0 24 8,i)
  w2 : ∀ i < 8, findWrite 1 (16+i) (after store (sqRetS p)).mem = some (.load 0 32 8,i)
  keep : ∀ r ∈ calleeRegs, r ≠ p → r ≠ t → r ≠ .X25 →
    (after prep frameS).reg r = some (.reg r) ∧ (after store (sqRetS p)).reg r = some (.reg r)

end

public section

variable {m0 : MachineData}

/-- The symbolic scratch-region SP is 912 bytes below that region's base. -/
theorem scratchSP {m : MachineData} (hf : WFr m0 m) :
    m.regs.SP.toBitVec = atF m0 912 + BitVec.ofInt 64 (-912) := by
  rw [hf.sp]
  change fb m0 = fb m0 + 912#64 + BitVec.ofInt 64 (-912)
  rw [BitVec.add_assoc]
  exact (BitVec.add_zero _).symm
theorem scratchAlign (h : RingWeightPre m0) : (atF m0 912).toNat % 16 = 0 := by
  rw [frame_toNat h (by native_decide)]
  have := h.1.1
  have hn := hN h
  rw [stack_eq] at hn
  omega
theorem scratchApart (h : RingWeightPre m0) {i : Nat} (hi : i < nR m0) :
    Apart (atF m0 912) 80 (slotA m0 i) 24 := by
  have hn := n36 h
  unfold Apart
  rw [frame_toNat h (o := 912) (by native_decide), frame_toNat h (o := 40+24*i) (by omega)]
  omega

variable [Host]

private theorem keepSq (h : RingWeightPre m0) (hsq : SquareSpec)
    {p t : XReg} (hp : calleeSaved p = true) (ht : calleeSaved t = true)
    (h20p : (.X20 : XReg) ≠ p) (h20t : (.X20 : XReg) ≠ t)
    {a b : Nat} {l : Label} (code : SqCode p t a b l)
    {P : Array EW} {ref : MachineData} {R : MachineState → Prop}
    (cont : ∀ m, WFr m0 m → Meta m0 m → Stable p t m ref →
      PowAt m0 m.dmem (fun j ↦ (P.getD j 0).square) →
      Eventually (step1 Host.exe) R ⟨m, Host.addrOf (b+code.store.length)⟩)
    (i : Nat) (m : MachineData) (hi : i < nR m0) (hI : SqI m0 p t P ref i m) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf a⟩ := by
  have hn := n36 h
  have hm := match_frame h hI.fr
  have hwf := wf_frame h hI.fr
  refine exec_then code.prepAt code.hprep hwf hm fun st hm' hpc ↦ ?_
  have hf := hI.fr.ofBlock hm hm' hwf rfl code.prepMem code.prepSP (fun _ hr ↦ False.elim (List.not_mem_nil hr))
  have hd : st.data.dmem = m.dmem := hm'.dmem_eq hwf code.prepMem
  have e0 : st.data.regs.X0.toBitVec = atF m0 928 := by
    change (st.data.regs.getXReg .X0).toBitVec = _
    rw [hm'.regs .X0 (.ptr 0 928) code.ptr0]
    rfl
  have e1 : st.data.regs.X1.toBitVec = slotA m0 i := by
    change (st.data.regs.getXReg .X1).toBitVec = _
    rw [hm'.regs .X1 (.reg p) code.ptr1]
    exact hI.ptr
  have hpre : EWSquarePre st.data := by
    unfold EWSquarePre; rw [e0,e1]
    refine ⟨hf.stackOk h.1 (by native_decide) (by native_decide), frame_win h hf (by native_decide) (by native_decide),
      apartCall h hf (by native_decide) (by native_decide), frame_win h hf (by omega) (by native_decide),
      apartCall h hf (by omega) (by native_decide)⟩
  refine Fr.leafIn hf (hN h) (N' := ewSquareStack) (lo := 928) (n := 24) (by native_decide) (by native_decide)
    keep_nil (by native_decide) (fun _ h ↦ h.elim) hsq hpc hpre ?_ fun m2 hf2 hq hs ↦ ?_
  · intro _ hq
    refine ⟨NativeRustcVm.SameOutside.mono hq.2.1 fun _ hq ↦ hq.elim ?_ Or.inl, hq.2.2⟩
    intro hq
    right; left
    change InRange (atF m0 928) 24 _
    rwa [← e0]
  rw [code.next]
  have hs2 : FrameSame m0 st.data.dmem m2.dmem 928 952 := callSame h hf (by native_decide) (by native_decide) (e0 ▸ hq.2.1)
  have hsqv : EWAt m2.dmem (atF m0 928) (P.getD i 0).square := by
    rw [← e0]
    apply hq.1
    rw [e1,hd]
    simpa only [ite_eq_right (Nat.lt_irrefl i)] using hI.powers i hi
  have hp2 : (m2.regs.getXReg p).toBitVec = slotA m0 i := by
    rw [hs p hp, hm'.regs p _ code.keepP]; exact hI.ptr
  have ht2 : (m2.regs.getXReg t).toBitVec = slotA m0 (i+1) := by
    rw [hs t ht, hm'.regs t _ code.temp]
    simp only [Sym.eval,eval_add,Env.ofMachine_regs,hI.ptr]
    exact slot_next i
  have hn2 : m2.regs.X25.toBitVec = BitVec.ofNat 64 (24*(nR m0-i)) := by
    change (m2.regs.getXReg .X25).toBitVec = _
    rw [hs .X25 rfl, hm'.regs .X25 _ code.keepN]; exact hI.count
  let rs := [(atF m0 912,80),(slotA m0 i,24)]
  have hwf2 : (Env.ofMachine m2 rs).WF := win_wf2
    (frame_win h hf2 (by native_decide) (by native_decide)) (frame_win h hf2 (by omega) (by native_decide)) (scratchApart h hi)
  have hm2 : Match (Env.ofMachine m2 rs) (sqRetS p) m2 :=
    match_ofMachine ⟨rfl,fun _ ↦ scratchAlign h,rfl,nofun,trivial⟩ (scratchSP hf2)
      ⟨by change _ = slotA m0 i + 0#64; rw [BitVec.add_zero]; exact hp2,trivial⟩ trivial trivial trivial
  refine exec_then code.storeAt code.hstore hwf2 hm2 fun st3 hm3 hpc3 ↦ ?_
  have hfr3 : WFr m0 st3.data := blockFr h hf2 hm2 hm3 hwf2 code.storeSP (r := 1) (lo := 40+24*i)
    rfl (by omega) (fun p hp ↦ by
      have := (by decide : ∀ p ∈ slots, p.1 + 8 ≤ 40 ∨ 992 ≤ p.1) p hp
      omega) code.writes
  have hsm := blockSame h hm3 hwf2 (r := 1) (lo := 40+24*i) rfl (by omega) code.writes
  have hargs : Meta m0 st3.data := by
    have e20 := code.keep .X20 (mem_calleeRegs rfl) h20p h20t (by native_decide)
    have h20s : st.data.regs.X20 = m.regs.X20 := reg_of hm' e20.1 rfl
    have h20t' : st3.data.regs.X20 = m2.regs.X20 := reg_of hm3 e20.2 rfl
    have h20c : m2.regs.X20 = st.data.regs.X20 := hs .X20 rfl
    have hm' : Meta m0 st.data := ⟨h20s.trans hI.args.x20, hd.symm ▸ hI.args.bytes, hd.symm ▸ hI.args.count⟩
    exact ((hm'.frame h20c hs2 (by native_decide)).frame h20t' hsm (by omega))
  have hst : Stable p t st3.data ref := by
    intro r hr hrp hrt hrN
    obtain ⟨ha,hb⟩ := code.keep r hr hrp hrt hrN
    have hcs : calleeSaved r = true := by
      simp only [calleeRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [reg_of hm3 hb (w := m2.regs.getXReg r) rfl, hs r hcs, reg_of hm' ha (w := m.regs.getXReg r) rfl]
    exact hI.stable r hr hrp hrt hrN
  have hnew : EWAt st3.data.dmem (slotA m0 i) (P.getD i 0).square := by
    have hx : NativeRustcVm.ewOf m2.dmem (atF m0 912 + BitVec.ofNat 64 16) = (P.getD i 0).square := by
      rw [atF_add]; exact NativeRustcVm.ewOf_of_ewAt hsqv
    have := ew_copy hm3 (r := 1) (o := 0) (s := 0) (p := 16) rfl rfl (by native_decide) code.w0 code.w1 code.w2 hx
    simpa only [NativeRustcVm.addr_add_zero] using this
  have hpow : PowAt m0 st3.data.dmem (fun j ↦ if j < i+1 then (P.getD j 0).square else P.getD j 0) := by
    intro j hj
    by_cases hji : j = i
    · subst j; simpa using hnew
    · have hJ := hI.powers j hj
      have he : j < i+1 ↔ j < i := by omega
      simp only [he]
      have hx : EWAt st.data.dmem (slotA m0 j) (if j<i then (P.getD j 0).square else P.getD j 0) := hd.symm ▸ hJ
      exact hsm.ew (hs2.ew hx (by omega) (.inl (by omega))) (by omega) (by omega)
  have hc : (SBool.not (.cmp .eq .W64 (.reg .X25) (.lit 24))).eval (Env.ofMachine m2 rs) =
      decide (i+1 ≠ nR m0) := by
    simp only [SBool.eval,CmpOp.apply,low_W64,Sym.eval,Env.ofMachine_regs]
    change Bool.not (m2.regs.X25.toBitVec == BitVec.ofNat 64 24) = _
    rw [hn2, beq_nat (by omega) (by native_decide)]
    by_cases he : i+1 = nR m0 <;> simp [he, show 24*(nR m0-i) = 24 ↔ i+1 = nR m0 by omega]
  simp only [PcOk,hc,decide_eq_true_eq] at hpc3
  by_cases hd' : i+1 = nR m0
  · rw [ite_eq_right (not_not_intro hd')] at hpc3
    exact at_pc hpc3 (cont _ hfr3 hargs hst (fun j hj ↦ by simpa [hd',hj] using hpow j hj))
  · rw [ite_eq_left hd',code.loop] at hpc3
    refine at_pc hpc3 (keepSq h hsq hp ht h20p h20t code cont (i+1) st3.data (by omega)
      ⟨hfr3,hargs,hst,(hm3.regs _ _ code.ptrNext).trans ht2,?_ ,hpow⟩)
    change (st3.data.regs.getXReg .X25).toBitVec = _
    rw [hm3.regs _ _ code.countNext]
    simp only [Sym.eval,eval_sub,Env.ofMachine_regs]
    change m2.regs.X25.toBitVec - BitVec.ofNat 64 24 = _
    rw [hn2,subNat (by omega) (by omega),show 24*(nR m0-i)-24 = 24*(nR m0-(i+1)) by omega]
termination_by nR m0-i

/-- Square the entire power array, preserving the outer loop's registers. -/
theorem squareLoop (h : RingWeightPre m0) (hsq : SquareSpec) {p t : XReg}
    (hp : calleeSaved p = true) (ht : calleeSaved t = true)
    (h20p : (.X20 : XReg) ≠ p) (h20t : (.X20 : XReg) ≠ t)
    {a b : Nat} {l : Label} (code : SqCode p t a b l)
    {P : Array EW} {R : MachineState → Prop} {m : MachineData} (hf : WFr m0 m) (hm : Meta m0 m)
    (hr : 0 < nR m0) (hptr : (m.regs.getXReg p).toBitVec = slotA m0 0)
    (hcount : m.regs.X25.toBitVec = BitVec.ofNat 64 (24*nR m0)) (hpow : PowAt m0 m.dmem (P.getD · 0))
    (cont : ∀ m', WFr m0 m' → Meta m0 m' → Stable p t m' m → PowAt m0 m'.dmem (fun j ↦ (P.getD j 0).square) →
      Eventually (step1 Host.exe) R ⟨m', Host.addrOf (b+code.store.length)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf a⟩ :=
  keepSq h hsq hp ht h20p h20t code cont 0 m hr
    ⟨hf,hm,fun _ _ _ _ _ ↦ rfl,hptr,hcount,fun j hj ↦ by simpa using hpow j hj⟩

end

end NativeRustcVmArm.Ring.Weight
