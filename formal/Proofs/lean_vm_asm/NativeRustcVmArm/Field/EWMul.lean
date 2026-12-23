module

public import Bridge.NativeRustcVmArm.Code.Vm.EWMul.Names
public import NativeRustcVmArm.Field.EWMul.Reduce
public meta import NativeRustcVmArm.Field.Call
public meta import NativeRustcVmArm.Spec.Field

/-! # `EW::mul` on AArch64: three diagonal and three mixed carry-less products -/

namespace NativeRustcVmArm.Field.EWMul

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Field NativeRustcVmArm.Vm.EWMul
open NativeRustcVm (EWAt WordAt ewOf)
open NativeVm.Model (EW)

private def savedSlots : List (XReg × Nat) :=
  [(.X29, 32), (.X30, 40), (.X28, 48), (.X27, 56), (.X26, 64), (.X25, 72),
    (.X24, 80), (.X23, 88), (.X22, 96), (.X21, 104), (.X20, 112), (.X19, 120)]

private def used : List XReg :=
  [.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29]

private abbrev Geometry (m : MachineData) := Geo m 128 ewMulStack
private abbrev Frame (m m₁ d : MachineData) := Fr m m₁ 128 ewMulStack used d
private abbrev SlotsOk (m d : MachineData) := Slots m d 128 savedSlots

private theorem operand {m0 m m1 : MachineData} {ptr : BitVec 64}
    (g : Geometry m0) (hF : Frame m0 m1 m) {a : EW}
    (hr : Readable m0 ptr 24) (ho : OffStack m0 ptr 24 ewMulStack) (ha : EWAt m0.dmem ptr a) :
    EWAt m.dmem ptr a := ewAt_keep ha hF.same (fun _ hp => data_offStack g.ok hr.2 ho hp)

private theorem word_keep {m0 m m1 : MachineData} {o : Nat} {w : BitVec 64}
    (hF : Frame m0 m1 m) (h : Spill m0 m1 o w) (ho : o + 8 ≤ 128) : Spill m0 m o w := by
  intro i hi
  have hlen := NativeRustcVm.length_wordBytes (UInt64.ofBitVec w)
  change i < (NativeRustcVm.wordBytes (UInt64.ofBitVec w)).length at hi
  rw [hlen] at hi
  rw [NativeRustcVm.addr_add_add, hF.frame (o + i) (by omega), ← NativeRustcVm.addr_add_add]
  exact h i (by rwa [hlen])

private theorem word_keep_write {m0 m m' : MachineData} {o o' : Nat} {w : BitVec 64}
    (g : Geometry m0) (hh : o + 8 ≤ o') (hle : o' + 8 ≤ 128)
    (hs : SameOutside m.dmem m'.dmem (InRange (stackBelow m0 128 + BitVec.ofNat 64 o) 8))
    (h : Spill m0 m o' w) : Spill m0 m' o' w := by
  have hn := (g.frame_wf (fun _ h => h)).noWrap 0 (stackBelow m0 128) 128 rfl
  refine NativeRustcVm.BytesAt.of_sameOutside h hs (fun j hj => ?_)
  rw [NativeRustcVm.length_wordBytes] at hj
  rw [NativeRustcVm.addr_add_add]
  rw [NativeRustcVmArm.inRange_iff, NativeRustcVm.inRange_iff (NativeRustcVm.NoWrap.sub hn (by omega))]
  rw [add_ofNat_toNat (by omega), add_ofNat_toNat (by omega)]
  omega

private theorem wb [Labels] {m0 m m' : MachineData} {p : BitVec 64} {s : SState} {o : Nat}
    (hm : Match (dataEnv m0 m 128 p 24) s m') (ho : o + 8 ≤ 128)
    (hw : ∀ i < 8, findWrite 0 (o + i) s.mem = some (.reg .X0, i)) :
    Spill m0 m' o (lane m .X0) := by
  have h := wordAt_write hm (r := 0) (o := o) (a := stackBelow m0 128) (n := 128) (v := .reg .X0) rfl ho hw
  change WordAt m'.dmem (stackBelow m0 128 + BitVec.ofNat 64 o) (UInt64.ofBitVec (lane m .X0)) at h
  exact h

private theorem loaded [Labels] {m0 m m' : MachineData} {p : BitVec 64} {s : SState}
    {o : Nat} {r : XReg} {w : UInt64} (hm : Match (dataEnv m0 m 128 p 24) s m')
    (hs : s.reg r = some (.load 1 o 8)) (hp : WordAt m.dmem (p + BitVec.ofNat 64 o) w) :
    lane m' r = w.toBitVec := (hm.regs r _ hs).trans (load_word hp)

private theorem copied [Labels] {s : SState} {m m' : MachineData}
    {regions : List (BitVec 64 × Nat)} {r r' : XReg}
    (hm : Match (Env.ofMachine m regions) s m') (hr : s.reg r = some (.reg r')) :
    lane m' r = lane m r' := hm.regs r _ hr

private theorem pointer [Labels] {m0 m m' : MachineData} {p : BitVec 64} {s : SState} {r : XReg}
    (hm : Match (dataEnv m0 m 128 p 24) s m') (h : s.reg r = some (.ptr 1 0)) : lane m' r = p := by
  have hr := hm.regs r _ h
  change lane m' r = p + 0#64 at hr
  rwa [BitVec.add_zero] at hr

private theorem mixed [Labels] {m0 m m' : MachineData} {p : BitVec 64} {s : SState} {r r₁ r₂ : XReg}
    (hm : Match (dataEnv m0 m 128 p 24) s m')
    (h : s.reg r = some (.bin .eor .W64 (.reg r₁) (.reg r₂))) :
    lane m' r = lane m r₁ ^^^ lane m r₂ := (hm.regs r _ h).trans (eor_apply _ _)

section
variable [Host] {k : Nat}

private theorem hb (hp : Placed code k) {b : List Directive} {i : Nat}
    (h : b.IsInfixAt code i) (hne : b ≠ []) : b.IsInfixAt Host.prog (k + i) := h.trans hp.1 hne

private theorem splitBlock {b : List Directive} {i n : Nat}
    (h : b.IsInfixAt Host.prog i) (hn : (b.take n).length = n) :
    (b.take n).IsInfixAt Host.prog i ∧ (b.drop n).IsInfixAt Host.prog (i + n) := by
  rw [← List.take_append_drop n b] at h
  simpa only [hn] using h.append

private abbrev ClmulSpec := Spec (Labels.label NativeRustcVmArm.Vm.Clmul.entryLabel) ClmulPre ClmulPost

private theorem mul_call {m0 m1 : MachineData} {env : Env} {next : Int64} {st : MachineState}
    (g : Geometry m0) (hF : Frame m0 m1 st.data)
    (hpc : PcOk env (.call NativeRustcVmArm.Vm.Clmul.entryLabel) next st) (hc : ClmulSpec)
    {a b : BitVec 64} (ha : lane st.data .X0 = a) (hb : lane st.data .X1 = b)
    {Q : MachineState → Prop} (cont : ∀ st', st'.pc = next → Frame m0 m1 st'.data →
      lane st'.data .X0 = (NativeRustcVm.Field.clmul a b).1 →
      lane st'.data .X1 = (NativeRustcVm.Field.clmul a b).2 →
      (∀ r, calleeSaved r = true → lane st'.data r = lane st.data r) →
      Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  refine call g hF hpc (S := clmulStack) (by native_decide) hc id (fun _ _ h => h.2.2)
    fun st' hpc' hq hF' => cont st' hpc' hF' ?_ ?_ (fun r hr => congrArg UInt64.toBitVec (hq.2.2.2.1 r hr))
  · refine hq.1.trans ?_
    change (NativeRustcVm.Field.clmul (lane st.data .X0) (lane st.data .X1)).1 = _
    rw [ha, hb]
  · refine hq.2.1.trans ?_
    change (NativeRustcVm.Field.clmul (lane st.data .X0) (lane st.data .X1)).2 = _
    rw [ha, hb]

private abbrev Post (m : MachineData) (st : MachineState) := st.pc = retOf m ∧ EWMulPost m st.data

private theorem mixed_products (hp : Placed code k) (hc : ClmulSpec)
    {m0 m1 m : MachineData} {a b : EW} (g : Geometry m0) (hF : Frame m0 m1 m) (hsl : SlotsOk m0 m1)
    (ha : a = ewOf m0.dmem m0.regs.X1.toBitVec) (hb' : b = ewOf m0.dmem m0.regs.X2.toBitVec)
    (hr : Readable m0 m0.regs.X0.toBitVec 24) (ho : OffStack m0 m0.regs.X0.toBitVec 24 ewMulStack)
    (hout : lane m .X19 = m0.regs.X0.toBitVec)
    (a0 : lane m .X25 = a.c0.toBitVec) (a1 : lane m .X27 = a.c1.toBitVec) (a2 : lane m .X24 = a.c2.toBitVec)
    (b0' : lane m .X26 = b.c0.toBitVec) (b1' : lane m .X28 = b.c1.toBitVec) (b2' : lane m .X23 = b.c2.toBitVec)
    (p0l : Spill m0 m1 24 (P0 a b).1) (p1l : Spill m0 m1 16 (P1 a b).1)
    (p0h : lane m .X22 = (P0 a b).2) (p1h : lane m .X29 = (P1 a b).2)
    (p2l : lane m .X0 = (P2 a b).1) (p2h : lane m .X1 = (P2 a b).2) :
    Eventually (step1 Host.exe) (Post m0) ⟨m, Host.addrOf (k + b3Offset)⟩ := by
  have haOut := frameApart g ho
  refine scratch_data (r := .X19) (o := 8) (size := 8) g hF hsl (Readable.keep hr hF.kept) haOut hout
    (hb hp b3_in_code (by native_decide)) run_b3 rfl (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) fun st3 hm3 hpc3 hf3 hs3 hw3 => ?_
  have w0 := word_keep_write g (by decide : 8 + 8 ≤ 24) (by native_decide) hw3 (word_keep hF p0l (by native_decide))
  have w1 := word_keep_write g (by decide : 8 + 8 ≤ 16) (by native_decide) hw3 (word_keep hF p1l (by native_decide))
  have w2 := wb hm3 (o := 8) (by native_decide) (by native_decide)
  rw [p2l] at w2
  have hx0 : lane st3.data .X0 = a.c0.toBitVec ^^^ a.c1.toBitVec := by
    rw [mixed hm3 (r₁ := .X27) (r₂ := .X25) rfl, a1, a0, BitVec.xor_comm]
  have hx1 : lane st3.data .X1 = b.c0.toBitVec ^^^ b.c1.toBitVec := by
    rw [mixed hm3 (r₁ := .X28) (r₂ := .X26) rfl, b1', b0', BitVec.xor_comm]
  refine mul_call g hf3 hpc3 hc hx0 hx1 fun st4 hpc4 hf4 e1l e1h keep4 => ?_
  have hout4 := (keep4 .X19 rfl).trans (pointer hm3 (r := .X19) rfl)
  have a04 := (keep4 .X25 rfl).trans (copied hm3 (r := .X25) (r' := .X25) rfl |>.trans a0)
  have a14 := (keep4 .X27 rfl).trans (copied hm3 (r := .X27) (r' := .X27) rfl |>.trans a1)
  have a24 := (keep4 .X24 rfl).trans (copied hm3 (r := .X24) (r' := .X24) rfl |>.trans a2)
  have b04 := (keep4 .X26 rfl).trans (copied hm3 (r := .X26) (r' := .X26) rfl |>.trans b0')
  have b14 := (keep4 .X28 rfl).trans (copied hm3 (r := .X28) (r' := .X28) rfl |>.trans b1')
  have b24 := (keep4 .X23 rfl).trans (copied hm3 (r := .X23) (r' := .X23) rfl |>.trans b2')
  have p0h4 := (keep4 .X22 rfl).trans (copied hm3 (r := .X22) (r' := .X22) rfl |>.trans p0h)
  have p1h4 := (keep4 .X29 rfl).trans (copied hm3 (r := .X29) (r' := .X29) rfl |>.trans p1h)
  have p2h4 := (keep4 .X21 rfl).trans (copied hm3 (r := .X21) (r' := .X1) rfl |>.trans p2h)
  obtain ⟨m4, pc4⟩ := st4
  simp only [Nat.add_assoc, b3_next] at hpc4
  subst pc4
  refine scratch_data (r := .X19) (o := 0) (size := 8) g hf4 hs3 (Readable.keep hr hf4.kept) haOut hout4
    (hb hp b4_in_code (by native_decide)) run_b4 rfl (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) fun st5 hm5 hpc5 hf5 hs5 hw5 => ?_
  have w05 := word_keep_write g (by decide : 0 + 8 ≤ 24) (by native_decide) hw5 (word_keep hf4 w0 (by native_decide))
  have w15 := word_keep_write g (by decide : 0 + 8 ≤ 16) (by native_decide) hw5 (word_keep hf4 w1 (by native_decide))
  have w25 := word_keep_write g (by decide : 0 + 8 ≤ 8) (by native_decide) hw5 (word_keep hf4 w2 (by native_decide))
  have w35 := wb hm5 (o := 0) (by native_decide) (by native_decide)
  change lane m4 .X0 = (E1 a b).1 at e1l
  rw [e1l] at w35
  have hx0 : lane st5.data .X0 = a.c0.toBitVec ^^^ a.c2.toBitVec := by
    rw [mixed hm5 (r₁ := .X24) (r₂ := .X25) rfl, a24, a04, BitVec.xor_comm]
  have hx1 : lane st5.data .X1 = b.c0.toBitVec ^^^ b.c2.toBitVec := by
    rw [mixed hm5 (r₁ := .X23) (r₂ := .X26) rfl, b24, b04, BitVec.xor_comm]
  refine mul_call g hf5 hpc5 hc hx0 hx1 fun st6 hpc6 hf6 e2l e2h keep6 => ?_
  have hout6 := (keep6 .X19 rfl).trans (pointer hm5 (r := .X19) rfl)
  have a16 := (keep6 .X27 rfl).trans (copied hm5 (r := .X27) (r' := .X27) rfl |>.trans a14)
  have a26 := (keep6 .X24 rfl).trans (copied hm5 (r := .X24) (r' := .X24) rfl |>.trans a24)
  have b16 := (keep6 .X28 rfl).trans (copied hm5 (r := .X28) (r' := .X28) rfl |>.trans b14)
  have b26 := (keep6 .X23 rfl).trans (copied hm5 (r := .X23) (r' := .X23) rfl |>.trans b24)
  have p0h6 := (keep6 .X22 rfl).trans (copied hm5 (r := .X22) (r' := .X22) rfl |>.trans p0h4)
  have p1h6 := (keep6 .X29 rfl).trans (copied hm5 (r := .X29) (r' := .X29) rfl |>.trans p1h4)
  have p2h6 := (keep6 .X21 rfl).trans (copied hm5 (r := .X21) (r' := .X21) rfl |>.trans p2h4)
  have e1h6 := (keep6 .X20 rfl).trans (copied hm5 (r := .X20) (r' := .X1) rfl |>.trans e1h)
  obtain ⟨m6, pc6⟩ := st6
  simp only [Nat.add_assoc, b4_next] at hpc6
  subst pc6
  refine block_data (r := .X19) g hf6 (Readable.keep hr hf6.kept) haOut hout6
    (hb hp b5_in_code (by native_decide)) run_b5 rfl (by native_decide) rfl fun st7 hm7 hpc7 hf7 => ?_
  have hx0 : lane st7.data .X0 = a.c1.toBitVec ^^^ a.c2.toBitVec := by
    rw [mixed hm7 (r₁ := .X24) (r₂ := .X27) rfl, a26, a16, BitVec.xor_comm]
  have hx1 : lane st7.data .X1 = b.c1.toBitVec ^^^ b.c2.toBitVec := by
    rw [mixed hm7 (r₁ := .X23) (r₂ := .X28) rfl, b26, b16, BitVec.xor_comm]
  refine mul_call g hf7 hpc7 hc hx0 hx1 fun st8 hpc8 hf8 e3l e3h keep8 => ?_
  have hout8 := (keep8 .X19 rfl).trans (pointer hm7 (r := .X19) rfl)
  have p0h8 := (keep8 .X22 rfl).trans (copied hm7 (r := .X22) (r' := .X22) rfl |>.trans p0h6)
  have p1h8 := (keep8 .X29 rfl).trans (copied hm7 (r := .X29) (r' := .X29) rfl |>.trans p1h6)
  have p2h8 := (keep8 .X21 rfl).trans (copied hm7 (r := .X21) (r' := .X21) rfl |>.trans p2h6)
  have e1h8 := (keep8 .X20 rfl).trans (copied hm7 (r := .X20) (r' := .X20) rfl |>.trans e1h6)
  have e2l8 := (keep8 .X25 rfl).trans (copied hm7 (r := .X25) (r' := .X0) rfl |>.trans e2l)
  have e2h8 := (keep8 .X26 rfl).trans (copied hm7 (r := .X26) (r' := .X1) rfl |>.trans e2h)
  obtain ⟨m8, pc8⟩ := st8
  simp only [Nat.add_assoc, b5_next] at hpc8
  subst pc8
  refine Eventually.mono (epilogue_data (r := .X19) g hf8 hs5 (Readable.keep hr hf8.kept) haOut hout8
    (hb hp b6_in_code (by native_decide)) run_b6 rfl (by native_decide) (by native_decide))
    fun st ⟨hret, hso, hsv, hm⟩ => ⟨hret, ?_, hso, hsv⟩
  intro x y hx hy
  rw [← NativeRustcVm.ewOf_of_ewAt hx, ← NativeRustcVm.ewOf_of_ewAt hy, ← ha, ← hb']
  exact reduced run_b6 hm (word_keep hf8 w05 (by native_decide)) (word_keep hf8 w15 (by native_decide))
    (word_keep hf8 w25 (by native_decide)) (word_keep hf8 w35 (by native_decide)) p0h8 p1h8 p2h8 e1h8 e2l8 e2h8 e3l e3h

/-- `EW::mul` reads both cubic operands and returns their model product through X0. -/
public theorem ewMul_spec (hp : Placed code k)
    (hc : Spec (Labels.label NativeRustcVmArm.Vm.Clmul.entryLabel) ClmulPre ClmulPost) :
    Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost := by
  intro m0 hpre
  obtain ⟨hok, hrOut, hoOut, hrA, hoA, hrB, hoB⟩ := hpre
  have g : Geometry m0 := ⟨hok, rfl, by decide⟩
  let a := ewOf m0.dmem m0.regs.X1.toBitVec
  let b := ewOf m0.dmem m0.regs.X2.toBitVec
  have ha : EWAt m0.dmem m0.regs.X1.toBitVec a := ewAt_readable hrA
  have hb' : EWAt m0.dmem m0.regs.X2.toBitVec b := ewAt_readable hrB
  have hApartA := frameApart g hoA
  have hApartB := frameApart g hoB
  have hB0 := splitBlock (hb hp b0_in_code (by native_decide)) (n := 9) (by native_decide)
  have hB1 := splitBlock (hb hp b1_in_code (by native_decide)) (n := 1) (by native_decide)
  have hB2 := splitBlock (hb hp b2_in_code (by native_decide)) (n := 1) (by native_decide)
  rw [show Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel =
    Host.addrOf (k + b0Offset) from hp.label entry_at]
  refine prologue_data (used := used) (slots := savedSlots) (r := .X1) g hrA hApartA rfl hB0.1
    run_b0a rfl (by native_decide) (by native_decide) (by native_decide) fun st0 hm0 pc0 f0 sl0 => ?_
  have ha0 := loaded hm0 (r := .X25) rfl (by simpa using ha.limb0)
  have hleft0 := pointer hm0 (r := .X1) rfl
  have hright0 := copied hm0 (r := .X2) (r' := .X2) rfl
  have hout0 := copied hm0 (r := .X0) (r' := .X0) rfl
  obtain ⟨m, pc⟩ := st0
  change pc = Host.addrOf (k + b0Offset + 9) at pc0
  subst pc
  refine block_data (r := .X2) g f0 (Readable.keep hrB f0.kept) hApartB hright0 hB0.2
    run_b0b rfl (by native_decide) rfl fun st1 hm1 pc1 f1 => ?_
  have hb0w := loaded hm1 (r := .X1) rfl (by simpa using (operand g f0 hrB hoB hb').limb0)
  have ar0 := (copied hm1 (r := .X0) (r' := .X25) rfl).trans ha0
  refine mul_call g f1 pc1 hc ar0 hb0w fun st2 pc2 f2 p0l p0h keep2 => ?_
  have ha02 := (keep2 .X25 rfl).trans (copied hm1 (r := .X25) (r' := .X25) rfl |>.trans ha0)
  have hb02 := (keep2 .X26 rfl).trans (loaded hm1 (r := .X26) rfl (by simpa using (operand g f0 hrB hoB hb').limb0))
  have hleft2 := (keep2 .X24 rfl).trans (copied hm1 (r := .X24) (r' := .X1) rfl |>.trans hleft0)
  have hright2 := (keep2 .X23 rfl).trans (pointer hm1 (r := .X23) rfl)
  have hout2 := (keep2 .X19 rfl).trans (copied hm1 (r := .X19) (r' := .X0) rfl |>.trans hout0)
  obtain ⟨m2, pct2⟩ := st2
  change pct2 = Host.addrOf (k + b1Offset) at pc2
  subst pct2
  refine block_data (r := .X24) g f2 (Readable.keep hrA f2.kept) hApartA hleft2 hB1.1
    run_b1a rfl (by native_decide) rfl fun st2a hm2a pc2a f2a => ?_
  have ha12a := loaded hm2a (r := .X27) rfl (operand g f2 hrA hoA ha).limb1
  have hright2a := (copied hm2a (r := .X23) (r' := .X23) rfl).trans hright2
  obtain ⟨m2a, pct2a⟩ := st2a
  change pct2a = Host.addrOf (k + b1Offset + 1) at pc2a
  subst pct2a
  refine scratch_data (r := .X23) (o := 24) (size := 8) g f2a sl0 (Readable.keep hrB f2a.kept) hApartB
    hright2a hB1.2 run_b1b rfl (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    fun st3 hm3 pc3 f3 sl3 _ => ?_
  have w0 := wb hm3 (o := 24) (by native_decide) (by native_decide)
  rw [(copied hm2a (r := .X0) (r' := .X0) rfl).trans p0l] at w0
  have p0h3 := (copied hm3 (r := .X22) (r' := .X1) rfl).trans ((copied hm2a (r := .X1) (r' := .X1) rfl).trans p0h)
  have ha13 := (copied hm3 (r := .X0) (r' := .X27) rfl).trans ha12a
  have hb13 := loaded hm3 (r := .X1) rfl (operand g f2a hrB hoB hb').limb1
  refine mul_call g f3 pc3 hc ha13 hb13 fun st4 pc4 f4 p1l p1h keep4 => ?_
  have ha04 := (keep4 .X25 rfl).trans ((copied hm3 (r := .X25) (r' := .X25) rfl).trans ((copied hm2a (r := .X25) (r' := .X25) rfl).trans ha02))
  have hb04 := (keep4 .X26 rfl).trans ((copied hm3 (r := .X26) (r' := .X26) rfl).trans ((copied hm2a (r := .X26) (r' := .X26) rfl).trans hb02))
  have ha14 := (keep4 .X27 rfl).trans (copied hm3 (r := .X27) (r' := .X27) rfl |>.trans ha12a)
  have hb14 := (keep4 .X28 rfl).trans (loaded hm3 (r := .X28) rfl (operand g f2a hrB hoB hb').limb1)
  have hleft4 := (keep4 .X24 rfl).trans ((copied hm3 (r := .X24) (r' := .X24) rfl).trans ((pointer hm2a (r := .X24) rfl).trans rfl))
  have hright4 := (keep4 .X23 rfl).trans (pointer hm3 (r := .X23) rfl)
  have hout4 := (keep4 .X19 rfl).trans ((copied hm3 (r := .X19) (r' := .X19) rfl).trans ((copied hm2a (r := .X19) (r' := .X19) rfl).trans hout2))
  have p0h4 := (keep4 .X22 rfl).trans p0h3
  obtain ⟨m4, pct4⟩ := st4
  change pct4 = Host.addrOf (k + b2Offset) at pc4
  subst pct4
  refine block_data (r := .X24) g f4 (Readable.keep hrA f4.kept) hApartA hleft4 hB2.1
    run_b2a rfl (by native_decide) rfl fun st4a hm4a pc4a f4a => ?_
  have ha24a := loaded hm4a (r := .X24) rfl (operand g f4 hrA hoA ha).limb2
  have hright4a := (copied hm4a (r := .X23) (r' := .X23) rfl).trans hright4
  obtain ⟨m4a, pct4a⟩ := st4a
  change pct4a = Host.addrOf (k + b2Offset + 1) at pc4a
  subst pct4a
  refine scratch_data (r := .X23) (o := 16) (size := 8) g f4a sl3 (Readable.keep hrB f4a.kept) hApartB
    hright4a hB2.2 run_b2b rfl (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    fun st5 hm5 pc5 f5 sl5 hw5 => ?_
  have w05 := word_keep_write g (by decide : 16 + 8 ≤ 24) (by native_decide) hw5 (word_keep f4a w0 (by native_decide))
  have w1 := wb hm5 (o := 16) (by native_decide) (by native_decide)
  rw [(copied hm4a (r := .X0) (r' := .X0) rfl).trans p1l] at w1
  have p1h5 := (copied hm5 (r := .X29) (r' := .X1) rfl).trans ((copied hm4a (r := .X1) (r' := .X1) rfl).trans p1h)
  have ha25 := (copied hm5 (r := .X0) (r' := .X24) rfl).trans ha24a
  have hb25 := loaded hm5 (r := .X1) rfl (operand g f4a hrB hoB hb').limb2
  refine mul_call g f5 pc5 hc ha25 hb25 fun st6 pc6 f6 p2l p2h keep6 => ?_
  have keepBoth (r : XReg) (hr : calleeSaved r = true)
      (h₁ : lane m4a r = lane m4 r) (h₂ : lane st5.data r = lane m4a r) :
      lane st6.data r = lane m4 r := (keep6 r hr).trans (h₂.trans h₁)
  have ha26 := (keep6 .X24 rfl).trans (copied hm5 (r := .X24) (r' := .X24) rfl |>.trans ha24a)
  have hb26 := (keep6 .X23 rfl).trans (loaded hm5 (r := .X23) rfl (operand g f4a hrB hoB hb').limb2)
  obtain ⟨m6, pct6⟩ := st6
  change pct6 = Host.addrOf (k + b3Offset) at pc6
  subst pct6
  exact mixed_products hp hc g f6 sl5 rfl rfl hrOut hoOut
    ((keepBoth .X19 rfl (copied hm4a rfl) (copied hm5 rfl)).trans hout4)
    ((keepBoth .X25 rfl (copied hm4a rfl) (copied hm5 rfl)).trans ha04)
    ((keepBoth .X27 rfl (copied hm4a rfl) (copied hm5 rfl)).trans ha14) ha26
    ((keepBoth .X26 rfl (copied hm4a rfl) (copied hm5 rfl)).trans hb04)
    ((keepBoth .X28 rfl (copied hm4a rfl) (copied hm5 rfl)).trans hb14) hb26 w05 w1
    ((keepBoth .X22 rfl (copied hm4a rfl) (copied hm5 rfl)).trans p0h4) ((keep6 .X29 rfl).trans p1h5) p2l p2h

end
end NativeRustcVmArm.Field.EWMul
