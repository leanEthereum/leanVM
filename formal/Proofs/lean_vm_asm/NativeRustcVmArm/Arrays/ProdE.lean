module

public import Bridge.NativeRustcVmArm.Code.Vm.EWMul.Names
public import NativeRustcVmArm.Arrays.ProdE.Exec
public import NativeRustcVm.Arrays.Folds

/-! `prod_e` specializes to lengths two through four. It copies the product from `[sp, #8]`
to `[sp, #32]` before each subsequent multiplication; the epilogue copies it to the caller. -/
namespace NativeRustcVmArm.Arrays.ProdE

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.ProdE NativeVm.Model
open NativeRustcVm (ewsOf EWAt)

public section

set_option linter.concreteInstances false

abbrev vals (m : MachineData) : List EW := ewsOf m.dmem m.regs.X1.toBitVec m.regs.X2.toNat
abbrev len (m : MachineData) : Nat := m.regs.X2.toNat

def acc (m : MachineData) (i : Nat) : EW := ((vals m).take i).foldl (· * ·) 1

theorem prodE_eq_acc (m : MachineData) : prodE (slice m m.regs.X1 m.regs.X2) = acc m (len m) := by
  unfold slice acc
  rw [NativeRustcVm.prodE_eq, List.take_of_length_le (by simp)]

theorem acc_succ (m : MachineData) {i : Nat} (h : i < len m) :
    acc m (i + 1) = acc m i * (vals m)[i]'(by simpa using h) :=
  NativeRustcVm.foldl_take_succ _ _ _ _

abbrev B (m : MachineData) := Body m 96 prodEStack slots 0 0
abbrev localAddr (m : MachineData) (o : Nat) := stackBelow m 96 + BitVec.ofNat 64 o

structure Args (m s : MachineData) : Prop where
  out : s.regs.X19 = m.regs.X0
  arr : s.regs.X20 = m.regs.X1
  count : s.regs.X21 = m.regs.X2

structure Inv (m : MachineData) (i : Nat) (s : MachineData) : Prop where
  body : B m s
  args : Args m s
  product : EWAt s.dmem (localAddr m 8) (acc m i)

variable [Host] {k : Nat}

private theorem place (hp : Placed code k) {b : List Directive} {j : Nat}
    (h : b.IsInfixAt code j) (hn : b ≠ [] := by native_decide) :
    b.IsInfixAt Host.prog (k + j) := h.trans hp.1 (by simpa using hn)

abbrev Post (m : MachineData) (s : MachineState) := s.pc = retOf m ∧ ProdEPost m s.data

private theorem finish (hp : Placed code k) {m : MachineData} (hpre : ProdEPre m)
    {s : MachineState} (hpc : s.pc = Host.addrOf (k + b6Offset))
    (h : Inv m (len m) s.data) : Eventually (step1 Host.exe) (Post m) s := by
  have g : Field.Geo m 96 prodEStack := ⟨hpre.1, by native_decide, by decide⟩
  obtain ⟨hr, hn⟩ := hpre.2.2.2.2
  obtain ⟨s, pc⟩ := s
  dsimp only at hpc h
  subst pc
  obtain ⟨hf, hs⟩ := h.body.for_return (fun p hp ↦ (scratch_before_slots p hp).2)
  obtain ⟨hrest, hw, h0, h1, h2⟩ := exit_facts
  have hr' : Readable s m.regs.X0.toBitVec 24 := Field.Readable.keep hr h.body.kept
  have ha : Apart (stackBelow m 96) 96 m.regs.X0.toBitVec 24 := Field.frameApart g hn
  have hsret := Field.epilogue_data (r := .X19) g hf hs hr' ha (congrArg UInt64.toBitVec h.args.out)
    (place hp b6_in_code) run_b6 rfl (after_eq run_b6 ▸ hrest) (after_eq run_b6 ▸ hw)
  refine Eventually.mono hsret fun s' ⟨hp', hchg, hsv, hm⟩ ↦ ⟨hp', ?_, hchg, hsv⟩
  let env := Field.dataEnv m s 96 m.regs.X0.toBitVec 24
  have lw := loadEW (env := env) (r := 0) (o := 8) h.product
  have res := writeEW (r := 1) (o := 0) (n := 24) hm
    (show env.regions[1]? = some (m.regs.X0.toBitVec, 24) from rfl) (by native_decide)
    (after_eq run_b6 ▸ h0) (after_eq run_b6 ▸ h1) (after_eq run_b6 ▸ h2)
  show EWAt s'.data.dmem m.regs.X0.toBitVec _
  rw [prodE_eq_acc]
  simp only [add_ofNat_zero, Sym.eval] at res
  change EWAt s'.data.dmem m.regs.X0.toBitVec
    ⟨UInt64.ofBitVec (env.load 0 8 8), UInt64.ofBitVec (env.load 0 16 8),
      UInt64.ofBitVec (env.load 0 24 8)⟩ at res
  rw [lw.1, show env.load 0 16 8 = _ from lw.2.1, show env.load 0 24 8 = _ from lw.2.2] at res
  simpa only [UInt64.ofBitVec_toBitVec] using res

private theorem doMul
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {m : MachineData} (g : Field.Geo m 96 prodEStack) (hc : SliceOk m m.regs.X1 m.regs.X2 prodEStack)
    {i : Nat} (hi : i < len m) {s : MachineState} (hb : B m s.data) (ha : Args m s.data)
    (hx : s.data.regs.X0.toBitVec = s.data.regs.SP.toBitVec + 8#64)
    (hy : s.data.regs.X1.toBitVec = s.data.regs.SP.toBitVec + 32#64)
    (hz : s.data.regs.X2.toBitVec = m.regs.X1.toBitVec + BitVec.ofNat 64 (24 * i))
    (hw : EWAt s.data.dmem (localAddr m 32) (acc m i)) {env : Env} {next : Int64}
    (hpc : PcOk env (.call NativeRustcVmArm.Vm.EWMul.entryLabel) next s)
    {Q : MachineState → Prop} (cont : ∀ s', s'.pc = next → Inv m (i + 1) s'.data →
      Eventually (step1 Host.exe) Q s') : Eventually (step1 Host.exe) Q s := by
  obtain ⟨hr, hoff, hv⟩ := hb.inputEW g hc hi
  have r0 := hb.localEW g (o := 8) (C := ewMulStack) (by native_decide) (by native_decide)
  have r1 := hb.localEW g (o := 32) (C := ewMulStack) (by native_decide) (by native_decide)
  have hcall : EWMulPre s.data := by
    refine ⟨hb.stackOk g.ok rfl (by native_decide), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hx]; exact r0.1
    · rw [hx]; exact r0.2
    · rw [hy]; exact r1.1
    · rw [hy]; exact r1.2
    · rwa [hz]
    · rw [hz]; exact hb.offCallee g (by native_decide) hoff
  refine call_then hpc hmul hcall fun s' hp' hpost ↦ cont s' hp' ⟨?_, ?_, ?_⟩
  · exact hb.mulLocal g (by native_decide) (by native_decide)
      (fun p hp ↦ ⟨by have := (scratch_before_slots p hp).1; omega, (scratch_before_slots p hp).2⟩) hx hpost
  · exact ⟨(hpost.2.2.1 .X19 rfl).trans ha.out, (hpost.2.2.1 .X20 rfl).trans ha.arr,
      (hpost.2.2.1 .X21 rfl).trans ha.count⟩
  · have hy' : s.data.regs.X1.toBitVec = localAddr m 32 := hy.trans (by rw [hb.sp]; rfl)
    have he := hpost.1 _ _ (hy'.symm ▸ hw) (hz.symm ▸ hv)
    rw [hx, hb.sp] at he
    rw [acc_succ m hi]
    exact he

private theorem mulStep
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {m : MachineData} (g : Field.Geo m 96 prodEStack) (hc : SliceOk m m.regs.X1 m.regs.X2 prodEStack)
    {i : Nat} (hi : i < len m) {s : MachineState} (h : Inv m i s.data)
    {ds : List Directive} {j : Nat} {S : SState} (hk : ds.IsInfixAt Host.prog j)
    (hpc : s.pc = Host.addrOf j)
    (run : exec ds frameS = some (S, .call NativeRustcVmArm.Vm.EWMul.entryLabel))
    (facts : Prep S (24 * i)) {Q : MachineState → Prop}
    (cont : ∀ s', s'.pc = Host.addrOf (j + ds.length) → Inv m (i + 1) s'.data →
      Eventually (step1 Host.exe) Q s') : Eventually (step1 Host.exe) Q s := by
  obtain ⟨wf, hm⟩ := h.body.exit_match g.ok (by native_decide) rfl
  obtain ⟨hsp, hregs, h0, h1, h2, hw, hlow, hmid, hhigh⟩ := facts
  refine exec_at hk run wf hpc hm fun s1 hm1 hp1 ↦ ?_
  have hb := (h.body.of_scratch g (o := 32) (n := 32) hm1 hsp
    (fun r hr _ ↦ hregs r (mem_calleeRegs hr)) hw (by native_decide) scratch_before_slots).1
  have args : Args m s1.data := by
    refine ⟨?_, ?_, ?_⟩
    · exact (Match.reg_eq hm hm1 rfl (hregs .X19 (mem_calleeRegs rfl))).trans h.args.out
    · exact (Match.reg_eq hm hm1 rfl (hregs .X20 (mem_calleeRegs rfl))).trans h.args.arr
    · exact (Match.reg_eq hm hm1 rfl (hregs .X21 (mem_calleeRegs rfl))).trans h.args.count
  have x0 := hm1.regs .X0 _ h0
  have x1 := hm1.regs .X1 _ h1
  have x2 := hm1.regs .X2 _ h2
  have lw := loadEW (env := frameEnv m s.data 96) (r := 0) (o := 8) h.product
  have res := writeEW (r := 0) (o := 32) (n := 96) hm1
    (show (frameEnv m s.data 96).regions[0]? = some (stackBelow m 96, 96) from rfl)
    (by native_decide) hlow hmid hhigh
  have hc' : EWAt s1.data.dmem (localAddr m 32) (acc m i) := by
    simpa only [Sym.eval, lw.1, show (frameEnv m s.data 96).load 0 16 8 = _ from lw.2.1,
      show (frameEnv m s.data 96).load 0 24 8 = _ from lw.2.2, UInt64.ofBitVec_toBitVec] using res
  refine doMul hmul g hc hi hb args ?_ ?_ ?_ hc' hp1 cont
  · exact x0.trans (by rw [hb.sp]; rfl)
  · exact x1.trans (by rw [hb.sp]; rfl)
  · sym_simp at x2
    change (s1.data.regs.getXReg .X2).toBitVec = _
    rw [x2, Env.ofMachine_regs, show s.data.regs.getXReg .X20 = s.data.regs.X20 from rfl, h.args.arr]

private theorem checkLength {m : MachineData} (g : Field.Geo m 96 prodEStack)
    {i j : Nat} {s : MachineState} (h : Inv m i s.data) {ds : List Directive} {S : SState} {l : Label}
    (hf : ds.IsInfixAt Host.prog j) (hp : s.pc = Host.addrOf j)
    (run : exec ds frameS = some (S, .cond (.cmp .eq .W64 (.reg .X21) (.lit i)) l))
    (hkeep : ∀ r ∈ calleeRegs, S.reg r = some (.reg r)) (hs : S.sp = .ptr 0 0) (hw : S.mem = [])
    {Q : MachineState → Prop}
    (yes : ∀ s', s'.pc = Labels.label l → len m = i → Inv m i s'.data → Eventually (step1 Host.exe) Q s')
    (no : ∀ s', s'.pc = Host.addrOf (j + ds.length) → len m ≠ i → Inv m i s'.data →
      Eventually (step1 Host.exe) Q s') (hi : i < 2 ^ 64) : Eventually (step1 Host.exe) Q s := by
  obtain ⟨wf, hm⟩ := h.body.exit_match g.ok (by native_decide) rfl
  refine exec_at hf run wf hp hm fun s' hm' hp' ↦ ?_
  have hb := h.body.of_block hm hm' wf rfl (by
    simp only [keepsAll, List.all_eq_true, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, hw,
      hs, and_true]
    refine ⟨?_, rfl⟩
    intro r hr
    have he : frameS.reg r = some (.reg r) := by cases r <;> rfl
    rw [he, hkeep r (List.mem_filter.mp hr).1]; simp)
  have reg (r : XReg) (hr : r ∈ calleeRegs) : s'.data.regs.getXReg r = s.data.regs.getXReg r :=
    Match.reg_eq hm hm' (by cases r <;> rfl) (hkeep r hr)
  have hI : Inv m i s'.data := ⟨hb, ⟨(reg .X19 (mem_calleeRegs rfl)).trans h.args.out,
    (reg .X20 (mem_calleeRegs rfl)).trans h.args.arr, (reg .X21 (mem_calleeRegs rfl)).trans h.args.count⟩,
    by rw [hm'.dmem_eq wf hw]; exact h.product⟩
  simp only [PcOk] at hp'
  sym_simp at hp'
  have branch := pc_cond hp'
  have test : ((s.data.regs.getXReg .X21).toBitVec == BitVec.ofNat 64 i) = true ↔ len m = i := by
    rw [beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi]
    exact Iff.of_eq (congrArg (fun x : UInt64 ↦ x.toNat = i) h.args.count)
  by_cases e : len m = i
  · exact yes s' (branch.1 (test.mpr e)) e hI
  · exact no s' (branch.2 (fun p ↦ e (test.mp p))) e hI

/-- `prod_e` meets its exact indirect-result contract. -/
theorem prodE_spec (hp : Placed code k)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost) :
    Spec (Labels.label NativeRustcVmArm.Vm.ProdE.entryLabel) ProdEPre ProdEPost := by
  intro m hpre
  rw [hp.label entry_at]
  have g : Field.Geo m 96 prodEStack := ⟨hpre.1, by native_decide, by decide⟩
  have hn : 2 ≤ len m := hpre.2.1
  have hN : len m ≤ 4 := hpre.2.2.1
  have hc := hpre.2.2.2.1
  obtain ⟨wf, hm⟩ := entry_match g.ok g.le g.f16
  refine exec_then (place hp b0_in_code) run_b0 wf hm fun s0 hm0 pc0 ↦ ?_
  obtain ⟨hslots, hmem, hregs, hw0, hw1, hw2⟩ := entry_frame
  have hb : B m s0.data := Body.of_entry g.ok g.le hm0 rfl (after_eq run_b0 ▸ hslots)
    (after_eq run_b0 ▸ hregs) (after_eq run_b0 ▸ hmem)
  have args : Args m s0.data := ⟨(Field.reg_word hm0 (r := .X19) rfl).trans (UInt64.ofBitVec_toBitVec _),
    (Field.reg_word hm0 (r := .X20) rfl).trans (UInt64.ofBitVec_toBitVec _),
    (Field.reg_word hm0 (r := .X21) rfl).trans (UInt64.ofBitVec_toBitVec _)⟩
  have res := writeEW (r := 0) (o := 32) (n := 96) hm0
    (show (frameEnv m m 96).regions[0]? = some (stackBelow m 96, 96) from rfl) (by native_decide)
    (after_eq run_b0 ▸ hw0) (after_eq run_b0 ▸ hw1) (after_eq run_b0 ▸ hw2)
  have one : EWAt s0.data.dmem (localAddr m 32) (acc m 0) := res
  refine doMul hmul g hc (i := 0) (by omega) hb args ?_ ?_ ?_ one pc0 fun s1 pc1 inv1 ↦ ?_
  · exact (hm0.regs .X0 _ rfl).trans (by rw [hb.sp]; rfl)
  · exact (hm0.regs .X1 _ rfl).trans (by rw [hb.sp]; rfl)
  · rw [Nat.mul_zero, add_ofNat_zero]; exact hm0.regs .X2 _ rfl
  refine mulStep hmul g hc (i := 1) (by omega) inv1 (place hp b1_in_code) pc1 run_b1
    (after_eq run_b1 ▸ prep1) fun s2 pc2 inv2 ↦ ?_
  refine checkLength g inv2 (place hp b2_in_code) pc2 run_b2 (by native_decide) rfl rfl ?_ ?_ (by native_decide)
  · intro s' hs' hn' hi'
    exact finish hp hpre (hs'.trans (hp.label label_3_at)) (hn'.symm ▸ hi')
  · intro s3 pc3 ne2 inv3
    refine mulStep hmul g hc (i := 2) (by omega) inv3 (place hp b3_in_code) pc3 run_b3
      (after_eq run_b3 ▸ prep3) fun s4 pc4 inv4 ↦ ?_
    refine checkLength g inv4 (place hp b4_in_code) pc4 run_b4 (by native_decide) rfl rfl ?_ ?_ (by native_decide)
    · intro s' hs' hn' hi'
      exact finish hp hpre (hs'.trans (hp.label label_3_at)) (hn'.symm ▸ hi')
    · intro s5 pc5 ne3 inv5
      refine mulStep hmul g hc (i := 3) (by omega) inv5 (place hp b5_in_code) pc5 run_b5
        (after_eq run_b5 ▸ prep5) fun s6 pc6 inv6 ↦ ?_
      have hn4 : len m = 4 := by omega
      exact finish hp hpre pc6 (hn4.symm ▸ inv6)

end
end NativeRustcVmArm.Arrays.ProdE
