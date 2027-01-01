module

public import NativeRustcVmArm.Whir.VerifyStackedOpening.First

namespace NativeRustcVmArm.Whir.VerifyStackedOpening

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmArm.Ring NativeRustcVm.Whir NativeRustcVmArm.Vm.VerifyStackedOpening
open NativeRustcVm.Layout (columnCountW layoutBytes layoutBytes_eq)

public section

abbrev loopRegs : List XReg := [.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29]

section
variable [Labels] {a : NativeRustcVm.Region} {s : TState} {layout : LayoutW} {target : EW}
  {cs : Array ColumnClaimW} {value : EW} {m0 : MachineData}

/-- Read-only instructions preserving the accumulation registers. -/
theorem Acc.same {i : Nat} {st st' : MachineData} (ht : Acc a s layout target cs value m0 i st)
    (hf : VFr m0 st') (hd : st'.dmem = st.dmem)
    (hk : ∀ r ∈ loopRegs, st'.regs.getXReg r = st.regs.getXReg r) :
    Acc a s layout target cs value m0 i st' :=
  ⟨ht.com.same hf hd (fun r hr ↦ hk r (by
    simp only [commonRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> simp [loopRegs])),
    (hk .X27 (by simp [loopRegs])) ▸ ht.x27, (hk .X21 (by simp [loopRegs])) ▸ ht.x21,
    by unfold accReg; rw [hk .X29 (by simp [loopRegs]), hk .X24 (by simp [loopRegs]), hk .X19 (by simp [loopRegs])]; exact ht.acc,
    hd ▸ ht.accAt⟩

private theorem Tgt.same {i : Nat} {st st' : MachineData} (ht : Tgt a s layout target cs value m0 i st)
    (hf : VFr m0 st') (hd : st'.dmem = st.dmem)
    (hk : ∀ r ∈ loopRegs, st'.regs.getXReg r = st.regs.getXReg r) :
    Tgt a s layout target cs value m0 i st' :=
  ⟨ht.toAcc.same hf hd hk, ht.hi, (hk .X28 (by simp [loopRegs])) ▸ ht.x28,
    (hk .X25 (by simp [loopRegs])).trans ht.x25, (hk .X22 (by simp [loopRegs])) ▸ ht.x22⟩

omit [Labels] in
/-- The immediate successor of a scale address. -/
theorem scale_next (m0 : MachineData) (i : Nat) : scaleAddr m0 i + 24#64 = scaleAddr m0 (i + 1) := by
  change (scA m0 + BitVec.ofNat 64 (8 + 24 * i)) + BitVec.ofNat 64 24 =
    scA m0 + BitVec.ofNat 64 (8 + 24 * (i + 1))
  rw [NativeRustcVm.addr_add_add, show 8 + 24 * i + 24 = 8 + 24 * (i + 1) by omega]

omit [Labels] in
/-- The remaining scale cannot be at the one-past-end pointer, even at the address space limit. -/
theorem scale_ne_end (m0 : MachineData) {i j : Nat} (hi : i < j) (hj : j ≤ 162) :
    (scaleAddr m0 i == scaleAddr m0 j) = false := by
  apply beq_eq_false_iff_ne.mpr
  intro he
  have hx := (bv_add_left_cancel (scA m0) (BitVec.ofNat 64 (8 + 24 * i))
    (BitVec.ofNat 64 (8 + 24 * j))).mp he
  have hn := congrArg BitVec.toNat hx
  clear he hx
  have hli : 8 + 24 * i < (2 : Nat) ^ 64 := by omega
  have hlj : 8 + 24 * j < (2 : Nat) ^ 64 := by omega
  change (8 + 24 * i) % (2 ^ 64) = (8 + 24 * j) % (2 ^ 64) at hn
  rw [Nat.mod_eq_of_lt hli, Nat.mod_eq_of_lt hlj] at hn
  omega

end

variable [Host] {k : Nat} {a : NativeRustcVm.Region} {s : TState} {layout : LayoutW} {target : EW}
  {coefficients point slices : Array EW} {cs : Array ColumnClaimW} {z : Array EW} {value : EW}
  {m0 : MachineData}

/-- Move to the next claim record or to the OOD claim after the last column. -/
theorem tgt_tail (hp : Placed code k)
    (h : Parts a s layout target coefficients point slices cs z value m0) {i : Nat}
    (hi : i < cs.size) {R : MachineState → Prop}
    (cont : ∀ st, Tgt a s layout target cs value m0 (i + 1) st →
      Eventually (step1 Host.exe) R ⟨st, Host.addrOf (k + b22Offset)⟩)
    (fin : ∀ st, AtB27 a s layout target cs value m0 st →
      Eventually (step1 Host.exe) R ⟨st, Host.addrOf (k + b27Offset)⟩)
    {st : MachineData} (ht : Acc a s layout target cs value m0 (i + 1) st)
    (x28 : (st.regs.getXReg .X28).toBitVec = m0.regs.X5.toBitVec + BitVec.ofNat 64 (8 + 904 * i))
    (x25 : st.regs.getXReg .X25 = (904 * (cs.size - i)).toUInt64)
    (x22 : (st.regs.getXReg .X22).toBitVec = m0.regs.X1.toBitVec + 128#64) :
    Eventually (step1 Host.exe) R ⟨st, Host.addrOf (k + b21Offset)⟩ := by
  have hcs160 : cs.size ≤ 160 := h.cl.len_le
  have hk21 := b21_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine ht.com.fr.regsBlock (st := ⟨st, _⟩) hk21 run_b21 rfl rfl rfl rfl
    fun st1 hf1 hd1 hm1 hc1 ↦ ?_
  have k1 : ∀ r, r ≠ .X25 → r ≠ .X28 → st1.data.regs.getXReg r = st.regs.getXReg r := by
    intro r h25 h28
    exact (rv hm1 (v := .reg r) (by cases r <;> first | rfl | exact absurd rfl h25 | exact absurd rfl h28)).trans rfl
  have ht1 : Acc a s layout target cs value m0 (i + 1) st1.data := by
    refine ⟨ht.com.same hf1 hd1 (fun r hr ↦ k1 r ?_ ?_), ?_, ?_, ?_, hd1 ▸ ht.accAt⟩
    · simp [commonRegs] at hr; rcases hr with h | h | h <;> subst r <;> decide
    · simp [commonRegs] at hr; rcases hr with h | h | h <;> subst r <;> decide
    · exact (k1 .X27 (by decide) (by decide)) ▸ ht.x27
    · exact (k1 .X21 (by decide) (by decide)) ▸ ht.x21
    · unfold accReg; rw [k1 .X29 (by decide) (by decide), k1 .X24 (by decide) (by decide),
        k1 .X19 (by decide) (by decide)]; exact ht.acc
  have hx25 : (Env.ofMachine st []).regs .X25 = (904 * (cs.size - i)).toUInt64.toBitVec :=
    congrArg UInt64.toBitVec x25
  simp only [PcOk] at hc1
  sym_simp at hc1
  rw [hx25] at hc1
  by_cases hl : i + 1 = cs.size
  · have hc : ((904 * (cs.size - i)).toUInt64.toBitVec == 904#64) = true := by
      rw [show cs.size - i = 1 by omega]; rfl
    simp only [hc, ↓reduceIte] at hc1
    rw [hp.label (j := b27Offset) label_21_at] at hc1
    obtain ⟨d1, pc1⟩ := st1
    simp only at hc1
    subst hc1
    exact fin d1 (by unfold AtB27; rw [← hl]; exact ht1)
  · have hc : ((904 * (cs.size - i)).toUInt64.toBitVec == 904#64) = false := by
      apply beq_eq_false_iff_ne.mpr
      intro he
      have hn := congrArg BitVec.toNat he
      rw [UInt64.toNat_toBitVec, natCast_toUInt64_toNat (by omega)] at hn
      change 904 * (cs.size - i) = 904 at hn
      omega
    simp only [hc, Bool.false_eq_true, ↓reduceIte] at hc1
    obtain ⟨d1, pc1⟩ := st1
    simp only at hc1
    subst hc1
    refine cont d1 ⟨ht1, by omega, ?_, ?_, (k1 .X22 (by intro he; cases he) (by intro he; cases he)) ▸ x22⟩
    · refine (hm1.regs .X28 _ rfl).trans ?_
      sym_simp
      change (st.regs.getXReg .X28).toBitVec + 904#64 = _
      rw [x28, BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + 904 * i + 904 = 8 + 904 * (i + 1) by omega]
    · refine (rv hm1 (r := .X25) rfl).trans ?_
      sym_simp
      rw [hx25]
      apply UInt64.toBitVec_inj.mp
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, UInt64.toNat_toBitVec, BitVec.toNat_ofNat,
        natCast_toUInt64_toNat (show 904 * (cs.size - i) < 2 ^ 64 by omega),
        natCast_toUInt64_toNat (show 904 * (cs.size - (i + 1)) < 2 ^ 64 by omega)]
      omega

omit [Host] in
/-- A placed column contributes the product of its scale and its value. -/
private theorem acc_place {i : Nat} (hi : i < cs.size) (hp : (cs[i].onStack layout).isSome = true) :
    accOf s layout target cs value (i + 1) =
      accOf s layout target cs value i + scaleAt s layout cs (1 + placedOf layout cs i) * cs[i].value := by
  have hnext : placedOf layout cs (i + 1) = placedOf layout cs i + 1 := by rw [placedOf_succ hi, hp]; rfl
  have hPi := placedOf_le (layout := layout) (cs := cs) i
  have hS : 1 + placedOf layout cs i < (scalesOf s layout cs).size := by rw [size_scalesOf]; unfold cntOf; omega
  have hval : 1 + placedOf layout cs i < (valsOf layout target cs value).length := by
    rw [length_valsOf]; omega
  have hv := vals_placed hi hp target value
  rw [Nat.add_comm (placedOf layout cs i), List.getElem?_eq_getElem hval, Option.some.injEq] at hv
  unfold accOf
  rw [hnext, ← Nat.add_assoc, dotL_take_succ (by simpa only [Array.length_toList] using hS) hval, hv]
  simp only [scaleAt, Array.getD, hS, ↓reduceDIte, Array.getElem_toList]
  rfl

/-- Prove the executed scale load, field call, and three XOR writes for one placed claim. -/
private theorem tgt_product (hp : Placed code k)
    (h : Parts a s layout target coefficients point slices cs z value m0)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {i : Nat} {st : MachineData} (ht : Tgt a s layout target cs value m0 i st)
    (hpl : ((cs[i]'ht.hi).onStack layout).isSome = true) {R : MachineState → Prop}
    (cont : ∀ st, Tgt a s layout target cs value m0 (i + 1) st →
      Eventually (step1 Host.exe) R ⟨st, Host.addrOf (k + b22Offset)⟩)
    (fin : ∀ st, AtB27 a s layout target cs value m0 st →
      Eventually (step1 Host.exe) R ⟨st, Host.addrOf (k + b27Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨st, Host.addrOf (k + b24Offset)⟩ := by
  have hi := ht.hi
  have hcs160 : cs.size ≤ 160 := h.cl.len_le
  have hC := (cnt_bounds (layout := layout) hcs160).2
  have hle : 608 + ewMulStack ≤ verifyStackedOpeningStack := by rw [stack_eq]; decide
  let j := 1 + placedOf layout cs i
  have hj : j < cntOf layout cs := by have := placedOf_le (layout := layout) (cs := cs) i; unfold j cntOf; omega
  have hnext : 1 + placedOf layout cs (i + 1) = j + 1 := by rw [placedOf_succ hi, hpl]; rfl
  have hk24 := b24_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine ht.com.fr.regsBlock (st := ⟨st, _⟩) hk24 run_b24 rfl rfl rfl rfl
    fun st1 hf1 hd1 hm1 hc1 ↦ ?_
  have ht1 := ht.same hf1 hd1 fun r _ ↦ (rv hm1 (v := .reg r) (by cases r <;> rfl)).trans rfl
  simp only [PcOk] at hc1
  sym_simp at hc1
  rw [show (Env.ofMachine st []).regs .X27 = _ from ht.x27,
    show (Env.ofMachine st []).regs .X21 = _ from ht.x21, scale_ne_end m0 hj hC] at hc1
  simp only [Bool.false_eq_true, ↓reduceIte] at hc1
  obtain ⟨hwf1, hms1⟩ := h.scale_env hf1 (i := j) (by omega) .X27 ht1.x27
  have hk25 := b25_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_at hk25 run_b25 hwf1 hc1 hms1 fun st2 hm2 hc2 ↦ ?_
  have hf2 : VFr m0 st2.data := Fr.ofBlockW hf1 hms1 hm2 hwf1 rfl rfl (by simp) rfl
    (by rw [stack_eq]; decide) h.hN slots_le
    (writeOk_of (F := 608) (slots := slots) (wr := []) hm2 (by decide) (fun _ h ↦ by cases h))
  have hs2 : SameOutside st1.data.dmem st2.data.dmem (InRange (base m0 608) 608) :=
    NativeRustcVm.SameOutside.mono (hm2.sameOutside hwf1) fun _ hh ↦ written_r0 hwf1 rfl (by decide) hh
  have k2 : ∀ r, r ≠ .X27 → r ∈ loopRegs → st2.data.regs.getXReg r = st1.data.regs.getXReg r := by
    intro r h27 hr
    simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact (rv hm2 rfl).trans rfl | contradiction
  have hcom2 : Common a s layout cs m0 st2.data := ht1.com.keep
    (ht1.com.toBatch.keep h hf2 (N' := 0) (by rw [stack_eq]; decide)
      (NativeRustcVm.SameOutside.mono hs2 fun _ hh ↦ .inr hh) (hm2.kept hwf1))
    (fw_block' hm2 hwf1 rfl [8, 16, 24, 32, 40, 48] rfl (by decide) ht1.com.fw)
    (fun r hr ↦ by simp [commonRegs] at hr; rcases hr with h | h | h <;> subst r <;> exact k2 _ (by intro he; cases he) (by simp [loopRegs]))
  let env25 := Env.ofMachine st1.data [(base m0 608, 608), (scaleAddr m0 j, 24)]
  obtain ⟨he0, he8, he16⟩ := scale_load (env := env25) rfl (ht1.com.toBatch.scale hj)
  have hs304 : NativeRustcVm.EWAt st2.data.dmem (loc m0 328) (scaleAt s layout cs j) := by
    have hh := fw_ew_write (m0 := m0) hm2 rfl (o := 328) (by decide)
      (x := .load 1 0 8) (y := .load 1 8 8) (z := .load 1 16 8) (by decide) (by decide) (by decide)
    change NativeRustcVm.EWAt st2.data.dmem (loc m0 328)
      ⟨UInt64.ofBitVec (env25.load 1 0 8), UInt64.ofBitVec (env25.load 1 8 8),
        UInt64.ofBitVec (env25.load 1 16 8)⟩ at hh
    rw [he0, he8, he16] at hh
    exact hh
  have hx27' : (st2.data.regs.getXReg .X27).toBitVec = scaleAddr m0 (1 + placedOf layout cs (i + 1)) :=
    (hm2.regs .X27 _ rfl).trans (by rw [hnext]; exact scale_next m0 j)
  simp only [PcOk] at hc2
  rw [hp.label (j := b19Offset) label_14_at] at hc2
  obtain ⟨hwf2, hms2⟩ := h.frame_env hf2
  have hk19 := b19_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_at hk19 run_b19 hwf2 hc2 hms2 fun st3 hm3 hc3 ↦ ?_
  have hf3 : VFr m0 st3.data := Fr.ofBlock hf2 hms2 hm3 hwf2 rfl rfl rfl (by simp)
  have hd3 := hm3.dmem_eq hwf2 rfl
  have k3 : ∀ r, r ∈ loopRegs → st3.data.regs.getXReg r = st2.data.regs.getXReg r := by
    intro r hr
    simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (rv hm3 rfl).trans rfl
  have hcom3 := hcom2.same hf3 hd3 fun r hr ↦ k3 _ (by
    simp [commonRegs] at hr; rcases hr with h | h | h <;> subst r <;> simp [loopRegs])
  have h0 : st3.data.regs.X0.toBitVec = loc m0 160 := (hm3.regs .X0 _ rfl).trans rfl
  have h1 : st3.data.regs.X1.toBitVec = loc m0 328 := (hm3.regs .X1 _ rfl).trans rfl
  let o := 8 + 904 * i + 880
  have ho : o + 24 ≤ NativeRustcVm.Layout.claimsBytes := by change o + 24 ≤ 144648; unfold o; omega
  have h2 : st3.data.regs.X2.toBitVec = off m0.regs.X5.toBitVec o := by
    refine (hm3.regs .X2 _ rfl).trans ?_
    sym_simp
    change (st2.data.regs.getXReg .X28).toBitVec + 880#64 = _
    rw [k2 .X28 (by intro he; cases he) (by simp [loopRegs]), ht1.x28, NativeRustcVm.addr_add_add]
  have hv : NativeRustcVm.EWAt st3.data.dmem (off m0.regs.X5.toBitVec o) cs[i].value := by
    have hw := (h.cl.claims i hi).value
    change NativeRustcVm.EWAt m0.dmem (off (off m0.regs.X5.toBitVec (8 + 904 * i)) 880) cs[i].value at hw
    rw [off, NativeRustcVm.addr_add_add] at hw
    exact NativeRustcVm.Layout.EWAt.of_same (a := off m0.regs.X5.toBitVec o) hw ((h.same_in hf3 mem_cl).sub ho) le_rfl
  have hs304' : NativeRustcVm.EWAt st3.data.dmem (loc m0 328) (scaleAt s layout cs j) := by
    rw [hd3]; exact hs304
  refine mul_call h hmul hf3 hc3 (o := 160) (by decide) (by decide) h0
    (h1 ▸ h.local_read hf3 hle (by decide)) (h2 ▸ h.input_read hf3 hle mem_cl ho)
    (h1 ▸ hs304') (h2 ▸ hv) fun m4 hf4 hmprod hcs4 hs4 hk4 ↦ ?_
  have hcom4 := hcom3.call h hf4 (o := 160) (by decide) (by decide) hs4 hk4 hcs4
  have k4 : ∀ r, r ≠ .X27 → r ∈ loopRegs → m4.regs.getXReg r = st1.data.regs.getXReg r := fun r hr hrr ↦
    (hcs4 r (by
      simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false] at hrr
      rcases hrr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)).trans
      ((k3 r hrr).trans (k2 r hr hrr))
  have ha4 : accReg m4 = accOf s layout target cs value i := by
    unfold accReg
    rw [k4 .X29 (by intro he; cases he) (by simp [loopRegs]), k4 .X24 (by intro he; cases he) (by simp [loopRegs]), k4 .X19 (by intro he; cases he) (by simp [loopRegs])]
    exact ht1.acc
  let env4 := Env.ofMachine m4 [(base m0 608, 608)]
  obtain ⟨hl0, hl8, hl16⟩ := fw_ew_load (env := env4) (o := 160) rfl hmprod
  obtain ⟨hwf4, hms4⟩ := h.frame_env hf4
  have hk20 := b20_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_then hk20 run_b20 hwf4 hms4 fun st5 hm5 hc5 ↦ ?_
  have hf5 : VFr m0 st5.data := Fr.ofBlockW hf4 hms4 hm5 hwf4 rfl rfl (by simp) rfl
    (by rw [stack_eq]; decide) h.hN slots_le
    (writeOk_of (F := 608) (slots := slots) (wr := []) hm5 (by decide) (fun _ h ↦ by cases h))
  have hs5 : SameOutside m4.dmem st5.data.dmem (InRange (base m0 608) 608) :=
    NativeRustcVm.SameOutside.mono (hm5.sameOutside hwf4) fun _ hh ↦ written_r0 hwf4 rfl (by decide) hh
  have k5 : ∀ r, (after b20 frameS).reg r = some (.reg r) →
      st5.data.regs.getXReg r = m4.regs.getXReg r := fun r hr ↦
    (rv hm5 (v := .reg r) (by rwa [← after_eq run_b20])).trans rfl
  have hcom5 : Common a s layout cs m0 st5.data := hcom4.keep
    (hcom4.toBatch.keep h hf5 (N' := 0) (by rw [stack_eq]; decide)
      (NativeRustcVm.SameOutside.mono hs5 fun _ hh ↦ .inr hh) (hm5.kept hwf4))
    (fw_block' hm5 hwf4 rfl [8, 16, 24, 32, 40, 48] rfl (by decide) hcom4.fw)
    (fun r hr ↦ k5 _ (by simp [commonRegs] at hr; rcases hr with h | h | h <;> subst r <;> rfl))
  have hsum : accReg st5.data = accOf s layout target cs value (i + 1) := by
    rw [acc_place hi hpl, ← ha4, ew_add_comm']
    change EW.mk _ _ _ = EW.mk _ _ _
    congr 1
    · refine (rv hm5 (r := .X29) rfl).trans ?_
      sym_simp
      change UInt64.ofBitVec (env4.load 0 160 8 ^^^ (m4.regs.getXReg .X29).toBitVec) = _
      rw [hl0]; rfl
    · refine (rv hm5 (r := .X24) rfl).trans ?_
      sym_simp
      change UInt64.ofBitVec (env4.load 0 168 8 ^^^ (m4.regs.getXReg .X24).toBitVec) = _
      rw [hl8]; rfl
    · refine (rv hm5 (r := .X19) rfl).trans ?_
      sym_simp
      change UInt64.ofBitVec (env4.load 0 176 8 ^^^ (m4.regs.getXReg .X19).toBitVec) = _
      rw [hl16]; rfl
  have hsumAt : NativeRustcVm.EWAt st5.data.dmem (loc m0 80) (accOf s layout target cs value (i + 1)) := by
    rw [← hsum]
    unfold accReg
    rw [rv hm5 (r := .X29) rfl, rv hm5 (r := .X24) rfl, rv hm5 (r := .X19) rfl]
    exact fw_ew_write hm5 rfl (o := 80) (by decide) (by decide) (by decide) (by decide)
  have hacc5 : Acc a s layout target cs value m0 (i + 1) st5.data :=
    ⟨hcom5, congrArg UInt64.toBitVec ((k5 .X27 rfl).trans ((hcs4 .X27 rfl).trans (k3 .X27 (by simp [loopRegs])))) |>.trans hx27',
      congrArg UInt64.toBitVec ((k5 .X21 rfl).trans (k4 .X21 (by intro he; cases he) (by simp [loopRegs]))) |>.trans ht1.x21,
      hsum, hsumAt⟩
  simp only [PcOk] at hc5
  obtain ⟨d5, pc5⟩ := st5
  simp only at hc5
  subst hc5
  exact tgt_tail hp h hi cont fin hacc5
    (congrArg UInt64.toBitVec ((k5 .X28 rfl).trans (k4 .X28 (by intro he; cases he) (by simp [loopRegs]))) |>.trans ht1.x28)
    ((k5 .X25 rfl).trans ((k4 .X25 (by intro he; cases he) (by simp [loopRegs])).trans ht1.x25))
    (congrArg UInt64.toBitVec ((k5 .X22 rfl).trans (k4 .X22 (by intro he; cases he) (by simp [loopRegs]))) |>.trans ht1.x22)

/-- Inspect a column's placement, then execute or skip its contribution. -/
theorem tgt_step (hp : Placed code k)
    (h : Parts a s layout target coefficients point slices cs z value m0)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {i : Nat} {st : MachineData} (ht : Tgt a s layout target cs value m0 i st) {R : MachineState → Prop}
    (cont : ∀ st, Tgt a s layout target cs value m0 (i + 1) st →
      Eventually (step1 Host.exe) R ⟨st, Host.addrOf (k + b22Offset)⟩)
    (fin : ∀ st, AtB27 a s layout target cs value m0 st →
      Eventually (step1 Host.exe) R ⟨st, Host.addrOf (k + b27Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨st, Host.addrOf (k + b22Offset)⟩ := by
  have hi := ht.hi
  have hcs160 : cs.size ≤ 160 := h.cl.len_le
  have hcl := h.in_ok ht.com.fr mem_cl
  simp only at hcl
  have hcb : NativeRustcVm.Layout.claimsBytes = 144648 := rfl
  rw [hcb] at hcl
  let ca := m0.regs.X5.toBitVec + BitVec.ofNat 64 (8 + 904 * i)
  have hoff : 8 + 904 * i + 904 ≤ 144648 := by omega
  let env := Env.ofMachine st [(ca, 904)]
  have hwf : env.WF := Env.wf_of ⟨⟨NativeRustcVm.Mapped.sub hcl.1 hoff,
      NativeRustcVm.NoWrap.sub hcl.2.1 hoff⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match env claim2S st :=
    match_ofMachine ⟨rfl, fun h ↦ absurd h (by decide), trivial⟩ rfl
      ⟨by show (st.regs.getXReg .X28).toBitVec = _; rw [ht.x28]; simp [Sym.eval, ca], trivial⟩
      trivial trivial trivial
  have hcol : env.load 0 0 8 = cs[i].column.toUInt64.toBitVec := by
    refine load_word ?_
    change NativeRustcVm.WordAt st.dmem (ca + BitVec.ofNat 64 0) _
    rw [NativeRustcVm.addr_add_zero]
    exact h.column_word ht.com.fr hi
  have hcolN : cs[i].column.toUInt64.toNat = cs[i].column := natCast_toUInt64_toNat (h.cl.claims i hi).column_lt
  have hk22 := b22_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_then hk22 run_b22 hwf hm fun st1 hm1 hc1 ↦ ?_
  have ht1 := ht.same (Fr.ofBlock ht.com.fr hm hm1 hwf rfl rfl rfl (by simp)) (hm1.dmem_eq hwf rfl)
    fun r hr ↦ by
      simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact Match.reg_eq hm hm1 rfl rfl
  have e1x8 : st1.data.regs.getXReg .X8 = cs[i].column.toUInt64 :=
    (rv hm1 (r := .X8) rfl).trans (by change UInt64.ofBitVec (env.load 0 0 8) = _; rw [hcol])
  simp only [PcOk] at hc1
  sym_simp at hc1
  rw [hcol, toBitVec_ult_ofNat (by decide), hcolN] at hc1
  have absent {d : MachineData} (hd : Tgt a s layout target cs value m0 i d)
      (hn : (cs[i].onStack layout).isSome = false) :
      Eventually (step1 Host.exe) R ⟨d, Host.addrOf (k + b21Offset)⟩ := by
    have he : placedOf layout cs (i + 1) = placedOf layout cs i := by rw [placedOf_succ hi, hn]; rfl
    exact tgt_tail hp h hi cont fin ⟨hd.com, he ▸ hd.x27, hd.x21,
      by simpa only [accOf, he] using hd.acc, by simpa only [accOf, he] using hd.accAt⟩
      hd.x28 hd.x25 hd.x22
  by_cases hle : cs[i].column ≤ lit% (columnCountW - 1)
  swap
  · have hc : (!decide (cs[i].column < lit% (columnCountW - 1)) && !(cs[i].column.toUInt64.toBitVec ==
      (BitVec.ofNat 64 lit% (columnCountW - 1)))) = true := by
      have h1 : ¬cs[i].column < lit% (columnCountW - 1) := by omega
      have h2 : cs[i].column.toUInt64.toBitVec ≠ (BitVec.ofNat 64 lit% (columnCountW - 1)) := fun he ↦ by
        have hn := congrArg BitVec.toNat he
        rw [UInt64.toNat_toBitVec, hcolN] at hn
        change cs[i].column = lit% (columnCountW - 1) at hn
        omega
      simp [h1, h2]
    simp only [hc, ↓reduceIte] at hc1
    rw [hp.label (j := b21Offset) label_15_at] at hc1
    obtain ⟨d1, pc1⟩ := st1
    simp only at hc1
    subst hc1
    exact absent ht1 (by rw [onStack_isSome h.lay cs[i]]; simp [show ¬cs[i].column < lit% columnCountW by omega])
  have hc : (!decide (cs[i].column < lit% (columnCountW - 1)) && !(cs[i].column.toUInt64.toBitVec ==
    (BitVec.ofNat 64 lit% (columnCountW - 1)))) = false := by
    by_cases hlt : cs[i].column < lit% (columnCountW - 1)
    · simp [hlt]
    · rw [show cs[i].column = lit% (columnCountW - 1) by omega]; rfl
  simp only [hc, Bool.false_eq_true, ↓reduceIte] at hc1
  have hlin := h.in_ok ht1.com.fr mem_lay
  simp only at hlin
  have hlb := layoutBytes_eq
  rw [hlb] at hlin
  let env2 := Env.ofMachine st1.data [(m0.regs.X1.toBitVec, lit% layoutBytes)]
  have hwf2 : env2.WF := Env.wf_of ⟨⟨hlin.1, hlin.2.1⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hx8 : env2.regs .X8 = BitVec.ofNat 64 cs[i].column := congrArg UInt64.toBitVec e1x8
  have hm2 : Match env2 place2S st1.data :=
    match_ofMachine ⟨rfl, fun h ↦ absurd h (by decide), trivial⟩ rfl
      ⟨ht1.x22, trivial⟩ trivial
      ⟨by show ((t3 .X8).eval env2).toNat < lit% (3 * columnCountW - 2); rw [t3_eval hx8 (by omega)]; omega,
        trivial⟩ trivial
  have hk23 := b23_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_at hk23 run_b23 hwf2 hc1 hm2 fun st2 hm2' hc2 ↦ ?_
  have ht2 := ht1.same (Fr.ofBlock ht1.com.fr hm2 hm2' hwf2 rfl rfl rfl (by simp)) (hm2'.dmem_eq hwf2 rfl)
    fun r hr ↦ by
      simp only [loopRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact Match.reg_eq hm2 hm2' rfl rfl
  have hidx : ((Sym.un (.memExtend ⟨.UXTX, .E3⟩) .W64 (t3 .X8)).eval env2).toNat =
      24 * cs[i].column := by
    rw [idx_eval' (by rw [t3_eval hx8 (by omega)]; omega), t3_eval hx8 (by omega)]
    omega
  have hidx2 : (BitVec.ofInt 64 (BitVec.apply_mem_extend (env2.regs .X8 + env2.regs .X8 <<< 1)
      ⟨.UXTX, .E3⟩)).toNat = 24 * cs[i].column := by
    simp only [Sym.eval, UnOp.apply, t3, BinOp.apply, Sym.low_W64, Sym.ext_W64, shiftW] at hidx
    exact hidx
  let p := NativeRustcVm.wordOf m0.dmem (off m0.regs.X1.toBitVec (128 + 24 * cs[i].column))
  have hw : env2.load 0 (128 + 24 * cs[i].column) 8 = p.toBitVec := by
    rw [load_eq_wordOf]
    exact congrArg UInt64.toBitVec (h.place_word ht1.com.fr (by omega))
  have hsome := onStack_isSome h.lay cs[i]
  simp only [show decide (cs[i].column < lit% columnCountW) = true from decide_eq_true (by omega),
    Bool.true_and] at hsome
  simp only [PcOk] at hc2
  sym_simp at hc2
  rw [hidx2, hw] at hc2
  by_cases hz : p = 0
  · have hc : (p.toBitVec == 0#64) = true := by rw [hz]; rfl
    simp only [hc, ↓reduceIte] at hc2
    rw [hp.label (j := b21Offset) label_15_at] at hc2
    obtain ⟨d2, pc2⟩ := st2
    simp only at hc2
    subst hc2
    exact absent ht2 (by rw [hsome, show NativeRustcVm.wordOf m0.dmem _ = 0 from hz]; rfl)
  · have hc : (p.toBitVec == 0#64) = false := beq_eq_false_iff_ne.mpr fun he ↦ hz (UInt64.toBitVec_inj.mp he)
    simp only [hc, Bool.false_eq_true, ↓reduceIte] at hc2
    obtain ⟨d2, pc2⟩ := st2
    simp only at hc2
    subst hc2
    exact tgt_product hp h hmul ht2 (by rw [hsome]; exact bne_iff_ne.mpr hz) cont fin

/-- Accumulate exactly the placed columns in input order. -/
theorem tgt_run (hp : Placed code k)
    (h : Parts a s layout target coefficients point slices cs z value m0)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {R : MachineState → Prop}
    (fin : ∀ st, AtB27 a s layout target cs value m0 st →
      Eventually (step1 Host.exe) R ⟨st, Host.addrOf (k + b27Offset)⟩) :
    ∀ n i st, cs.size - i = n → Tgt a s layout target cs value m0 i st →
      Eventually (step1 Host.exe) R ⟨st, Host.addrOf (k + b22Offset)⟩ := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro i st hn ht
    exact tgt_step hp h hmul ht (fun st' ht' ↦
      ih (cs.size - (i + 1)) (by have := ht.hi; omega) (i + 1) st' rfl ht') fin


end

end NativeRustcVmArm.Whir.VerifyStackedOpening
