module

public import Bridge.NativeRustcVmArm.Code.Vm.SumE.Names
public import NativeRustcVmArm.Arrays.SumE.Exec
public import NativeRustcVm.Arrays.Folds
public meta import NativeRustcVmArm.Arrays.SumE.Exec

/-! `sum_e` saves four registers on the nonempty path, combines four partial sums per limb,
adds the remaining cubic values one at a time, and stores the result through X0. -/
namespace NativeRustcVmArm.Arrays.SumE

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.SumE NativeVm.Model
open NativeRustcVm (ewsOf ewOf wordOf EWAt)

public section

set_option linter.concreteInstances false

/-- The values' address. -/
abbrev addr (m : MachineData) : BitVec 64 := m.regs.X1.toBitVec
/-- Their number. -/
abbrev len (m : MachineData) : Nat := m.regs.X2.toNat
/-- The values at the entry. -/
abbrev xs (m : MachineData) : List EW := ewsOf m.dmem (addr m) (len m)

/-- The sum of the first `i` values. -/
def acc (m : MachineData) (i : Nat) : EW := ((xs m).take i).foldl (· + ·) 0

theorem sumE_eq_acc (m : MachineData) : sumE (slice m m.regs.X1 m.regs.X2) = acc m (len m) := by
  unfold slice acc
  rw [NativeRustcVm.sumE_eq, List.take_of_length_le (by simp)]

theorem lt_len {m : MachineData} {i : Nat} (h : i < len m) : i < (xs m).length := by
  simp only [xs, len, NativeRustcVm.length_ewsOf] at h ⊢; exact h

theorem acc_succ (m : MachineData) {i : Nat} (h : i < len m) :
    acc m (i + 1) = acc m i + (xs m)[i]'(lt_len h) :=
  NativeRustcVm.foldl_take_succ _ _ _ _

/-- The low lane of a sum. -/
theorem c0_add (a b : EW) : (a + b).c0.toBitVec = a.c0.toBitVec ^^^ b.c0.toBitVec := rfl
/-- The high lane of a sum. -/
theorem c1_add (a b : EW) : (a + b).c1.toBitVec = a.c1.toBitVec ^^^ b.c1.toBitVec := rfl

theorem elem_c0 (m : MachineData) {k : Nat} (h : k < len m) :
    ((xs m)[k]'(lt_len h)).c0.toBitVec =
      (wordOf m.dmem (addr m + BitVec.ofNat 64 (24 * k))).toBitVec := by
  rw [NativeRustcVm.getElem_ewsOf]; rfl

theorem elem_c1 (m : MachineData) {k : Nat} (h : k < len m) :
    ((xs m)[k]'(lt_len h)).c1.toBitVec =
      (wordOf m.dmem (addr m + BitVec.ofNat 64 (24 * k + 8))).toBitVec := by
  rw [NativeRustcVm.getElem_ewsOf, ← NativeRustcVm.addr_add]; rfl


theorem elem_c2 (m : MachineData) {k : Nat} (h : k < len m) :
    ((xs m)[k]'(lt_len h)).c2.toBitVec =
      (wordOf m.dmem (addr m + BitVec.ofNat 64 (24 * k + 16))).toBitVec := by
  rw [NativeRustcVm.getElem_ewsOf, ← NativeRustcVm.addr_add]; rfl

theorem c2_add (a b : EW) : (a + b).c2.toBitVec = a.c2.toBitVec ^^^ b.c2.toBitVec := rfl

/-- The nonempty path preserves the three arguments and link register. -/
abbrev B (m : MachineData) := Body m 32 sumEStack slots 0 0
abbrev aReg (s : MachineData) : EW := ⟨s.regs.X11, s.regs.X10, s.regs.X9⟩

structure Base (m s : MachineData) : Prop where
  body : B m s
  x0 : s.regs.X0 = m.regs.X0
  x1 : s.regs.X1 = m.regs.X1
  x2 : s.regs.X2 = m.regs.X2
  x30 : s.regs.X30 = m.regs.X30

theorem Base.step [Labels] {m s s' : MachineData} {env : Env} {A S : SState}
    (h : Base m s) (hm : Match env A s) (hm' : Match env S s') (wf : env.WF)
    (hd : s.dmem = env.mem0) (hk : keepsAll A S keptRegs = true) : Base m s' := by
  have hsub : keepsAll A S (calleeRegs.filter fun r ↦ !inSlots slots r) = true := by
    simp only [keepsAll, keptRegs, List.all_append, Bool.and_eq_true] at hk ⊢
    exact ⟨⟨hk.1.1.1, hk.1.2⟩, hk.2⟩
  simp only [keepsAll, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hk
  have e : ∀ r ∈ keptRegs, s'.regs.getXReg r = s.regs.getXReg r := by
    intro r hr
    obtain ⟨he, he'⟩ := hk.1.1 r hr
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp he
    exact Match.reg_eq hm hm' hv (he'.trans hv)
  exact ⟨h.body.of_block hm hm' wf hd hsub, (e .X0 (by simp [keptRegs])).trans h.x0,
    (e .X1 (by simp [keptRegs])).trans h.x1, (e .X2 (by simp [keptRegs])).trans h.x2,
    (e .X30 (by simp [keptRegs])).trans h.x30⟩

theorem Base.regs [Labels] {m s s' : MachineData} {S : SState} (h : Base m s)
    (hm : Match (Env.ofMachine s []) S s') (hk : keepsAll regsS S keptRegs = true) : Base m s' :=
  h.step (match_nil _) hm (Env.wf_nil _) rfl hk

variable [Host] {k : Nat}

private theorem hb (hp : Placed code k) {b : List Directive} {j : Nat} (h : b.IsInfixAt code j)
    (hn : b ≠ []) : b.IsInfixAt Host.prog (k + j) := h.trans hp.1 hn

abbrev Post (m : MachineData) (s : MachineState) := s.pc = retOf m ∧ SumEPost m s.data

private theorem returnSum {m s : MachineData} (hpre : SumEPre m)
    (hs : Saved m s) (hlink : s.regs.X30 = m.regs.X30) (ho : s.regs.X0 = m.regs.X0)
    (hc : Changes m s sumEStack 0 0) {b : List Directive} {j : Nat} {S : SState}
    (hk : b.IsInfixAt Host.prog j) (run : exec b outS = some (S, .ret))
    (hkeep : keepsAll outS { S with mem := [] } (calleeRegs ++ [.X30]) = true)
    (hmem : ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ 24)
    {v0 v1 v2 : Sym}
    (h0 : ∀ i < 8, findWrite 0 (0 + i) S.mem = some (v0, i))
    (h1 : ∀ i < 8, findWrite 0 (8 + i) S.mem = some (v1, i))
    (h2 : ∀ i < 8, findWrite 0 (16 + i) S.mem = some (v2, i))
    (hv : (⟨UInt64.ofBitVec (v0.eval (Env.ofMachine s [(m.regs.X0.toBitVec, 24)])),
       UInt64.ofBitVec (v1.eval (Env.ofMachine s [(m.regs.X0.toBitVec, 24)])),
       UInt64.ofBitVec (v2.eval (Env.ofMachine s [(m.regs.X0.toBitVec, 24)]))⟩ : EW) = acc m (len m)) :
    Eventually (step1 Host.exe) (Post m) ⟨s, Host.addrOf j⟩ := by
  have hr := Field.Readable.keep hpre.2.2.2.1 hs.2.2
  have wf := wf_one hr.1 hr.2
  have hm : Match (Env.ofMachine s [(m.regs.X0.toBitVec, 24)]) outS s :=
    match_ofMachine ⟨rfl, nofun, trivial⟩ rfl
      ⟨by change s.regs.X0.toBitVec = m.regs.X0.toBitVec + 0#64; rw [ho, BitVec.add_zero], trivial⟩
      trivial trivial trivial
  refine exec_then hk run wf hm fun t ht hpc ↦ .done _ ?_
  simp only [keepsAll, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, List.isEmpty_iff] at hkeep
  have reg (r : XReg) (h : r ∈ calleeRegs ++ [.X30]) : t.data.regs.getXReg r = s.regs.getXReg r := by
    obtain ⟨he, he'⟩ := hkeep.1.1 r h
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp he
    exact Match.reg_eq hm ht hv (he'.trans hv)
  refine ⟨?_, ?_, ?_, hs.trans ⟨fun r hr ↦ reg r (List.mem_append_left _ (mem_calleeRegs hr)),
    Match.sp_eq hm ht hkeep.1.2, ht.kept wf⟩⟩
  · simp only [PcOk, retOf] at hpc ⊢
    rw [hpc]
    rw [show t.data.regs.X30 = m.regs.X30 from (reg .X30 (by simp)).trans hlink]
  · show EWAt t.data.dmem m.regs.X0.toBitVec _
    rw [sumE_eq_acc, ← hv]
    have res := writeEW (r := 0) (o := 0) (n := 24) ht
      (show (Env.ofMachine s [(m.regs.X0.toBitVec, 24)]).regions[0]? = some (m.regs.X0.toBitVec, 24) from rfl)
      (by native_decide) h0 h1 h2
    rw [add_ofNat_zero] at res
    exact res
  · intro p hp
    rw [same_of_region0 ht wf hmem p (fun h ↦ hp (Or.inl h))]
    exact hc p (by simpa [InRange] using fun h ↦ hp (Or.inr h))

private theorem finish (hp : Placed code k) {m : MachineData} (hpre : SumEPre m)
    {s : MachineState} (hpc : s.pc = Host.addrOf (k + b11Offset)) (h : Base m s.data)
    (ha : aReg s.data = acc m (len m)) : Eventually (step1 Host.exe) (Post m) s := by
  obtain ⟨wf, hm⟩ := h.body.exit_match hpre.1 (by native_decide) rfl
  have blocks := hb hp b11_in_code (by simp [b11])
  rw [← List.take_append_drop 3 b11] at blocks
  have blocks : b11a.IsInfixAt Host.prog (k + b11Offset) ∧
      b11b.IsInfixAt Host.prog (k + b11Offset + 3) := blocks.append
  refine exec_at blocks.1 run_b11a wf hpc hm fun s' hm' pc' ↦ ?_
  have hd := hm'.dmem_eq wf rfl
  have hs : Saved m s'.data := by
    refine ⟨fun r hr ↦ ?_, ?_, fun p hp' ↦ by rw [hd]; exact h.body.kept p hp'⟩
    · by_cases hmem : r ∈ slots.map (·.2)
      · obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hmem
        apply UInt64.toBitVec_inj.mp
        rw [hm'.regs _ _ (after_eq run_b11a ▸ b11a_slots p hp')]
        exact slot_load (r := 0) h.body.frame hp'
      · apply UInt64.toBitVec_inj.mp
        rw [hm'.regs _ _ (after_eq run_b11a ▸ b11a_other r (mem_calleeRegs hr) (inSlots_false hmem))]
        exact congrArg UInt64.toBitVec (h.body.regs r hr hmem)
    · apply UInt64.toBitVec_inj.mp
      rw [hm'.sp]
      change m.regs.SP.toBitVec - 32#64 + 32#64 = _
      exact BitVec.sub_add_cancel _ _
  have hrest := Match.reg_eq (r := .X30) hm hm' rfl rfl
  have hout := Match.reg_eq (r := .X0) hm hm' rfl rfl
  have hacc : aReg s'.data = acc m (len m) := by
    rw [← ha]
    change (⟨s'.data.regs.getXReg .X11, s'.data.regs.getXReg .X10, s'.data.regs.getXReg .X9⟩ : EW) = _
    rw [Match.reg_eq hm hm' rfl rfl, Match.reg_eq hm hm' rfl rfl, Match.reg_eq hm hm' rfl rfl]
    rfl
  obtain ⟨s', pc⟩ := s'
  simp only [PcOk] at pc'
  subst pc
  exact returnSum hpre hs (hrest.trans h.x30) (hout.trans h.x0)
    (fun p hp' ↦ by rw [hd]; exact h.body.same p hp') blocks.2 run_b11b
    (by native_decide) (by native_decide) (v0 := .reg .X11) (v1 := .reg .X10) (v2 := .reg .X9)
    (by native_decide) (by native_decide) (by native_decide) hacc

/-- **The tail loop's head** `.LSumE_10`, `i` values added. -/
structure TInv (m0 : MachineData) (i : Nat) (s : MachineData) : Prop where
  base : Base m0 s
  lt : i < len m0
  x8 : s.regs.X8.toNat = len m0 - i
  x12 : s.regs.X12.toBitVec = addr m0 + BitVec.ofNat 64 (24 * i + 16)
  acc : aReg s = acc m0 i

/-- **The tail loop** `b10`, then the return `b11`. -/
theorem tail (hp : Placed code k) {m0 : MachineData} (hpre : SumEPre m0) {i : Nat}
    {s : MachineState} (hpc : s.pc = Host.addrOf (k + NativeRustcVmArm.Vm.SumE.b10Offset)) (hI : TInv m0 i s.data) :
    Eventually (step1 Host.exe) (Post m0) s := by
  refine Sym.loop (fun n s ↦ s.pc = Host.addrOf (k + NativeRustcVmArm.Vm.SumE.b10Offset) ∧ ∃ i, len m0 - i = n ∧ TInv m0 i s.data)
    (fun n s ⟨hpc, i, hn, hI⟩ ↦ ?_) ⟨hpc, i, rfl, hI⟩
  have hlt := hI.lt
  obtain ⟨⟨hmA, hnA⟩, _, hval⟩ := hI.base.body.inputEW ⟨hpre.1, by native_decide, by decide⟩ hpre.2.2.1 hlt
  have hwf := wf_one hmA hnA (m := s.data)
  have hm : Match (Env.ofMachine s.data [(addr m0 + BitVec.ofNat 64 (24 * i), 24)]) tailS s.data :=
    match_ofMachine ⟨rfl, nofun, trivial⟩ rfl
      ⟨by
        show s.data.regs.X12.toBitVec = _ + BitVec.ofInt 64 16
        rw [hI.x12, base0, show BitVec.ofInt 64 16 = BitVec.ofNat 64 16 from rfl,
          NativeRustcVm.addr_add],
       trivial⟩ trivial trivial trivial
  refine exec_at (hb hp b10_in_code (by simp [b10])) run_b10 hwf hpc hm fun s' hm' hpc' ↦ ?_
  have hB := hI.base.step hm hm' hwf rfl (after_eq run_b10 ▸ b10_keeps)
  have lv := loadEW (env := Env.ofMachine s.data [(addr m0 + BitVec.ofNat 64 (24 * i), 24)])
    (r := 0) (o := 0) (by rw [base0, add_ofNat_zero]; exact hval)
  have hacc : aReg s'.data = acc m0 (i + 1) := by
    rw [acc_succ m0 hlt, ← hI.acc]
    have e0 := hm'.regs .X11 _ rfl
    have e1 := hm'.regs .X10 _ rfl
    have e2 := hm'.regs .X9 _ rfl
    sym_simp at e0 e1 e2
    rw [lv.1] at e0
    rw [show (Env.ofMachine s.data [(addr m0 + BitVec.ofNat 64 (24 * i), 24)]).load 0 8 8 = _ from lv.2.1] at e1
    rw [show (Env.ofMachine s.data [(addr m0 + BitVec.ofNat 64 (24 * i), 24)]).load 0 16 8 = _ from lv.2.2] at e2
    change (⟨s'.data.regs.getXReg .X11, s'.data.regs.getXReg .X10, s'.data.regs.getXReg .X9⟩ : EW) = _
    rw [toBitVec_eq e0, toBitVec_eq e1, toBitVec_eq e2]
    show (⟨_, _, _⟩ : EW) = ⟨_ ^^^ _, _ ^^^ _, _ ^^^ _⟩
    congr 1 <;> apply UInt64.toBitVec_inj.mp <;> simp only [UInt64.toBitVec_xor] <;> exact BitVec.xor_comm _ _
  simp only [PcOk] at hpc'
  sym_simp at hpc'
  have hpc'' := pc_cond hpc'
  have hx8 : (s.data.regs.getXReg .X8).toNat = len m0 - i := hI.x8
  by_cases hM : i + 1 < len m0
  · refine .done _ (Or.inr ⟨len m0 - (i + 1), by omega, ?_, i + 1, rfl, hB, hM, ?_, ?_, hacc⟩)
    · refine (hpc''.1 ?_).trans (hp.label (j := NativeRustcVmArm.Vm.SumE.b10Offset) NativeRustcVmArm.Vm.SumE.label_10_at)
      show (!((s.data.regs.getXReg .X8).toBitVec == 1#64)) = true
      rw [Bool.not_eq_true', beq_eq_false_iff_ne]
      intro h
      have := congrArg BitVec.toNat h
      rw [UInt64.toNat_toBitVec, hx8] at this
      simp at this
      omega
    · show (s'.data.regs.getXReg .X8).toNat = _
      have h := hm'.regs .X8 _ rfl
      sym_simp at h
      simp only [Env.ofMachine_regs] at h
      rw [← UInt64.toNat_toBitVec, h, BitVec.toNat_sub_of_le]
      · change (s.data.regs.getXReg .X8).toNat - 1 = _
        rw [hx8]; omega
      · rw [BitVec.le_def]
        change 1 ≤ (s.data.regs.getXReg .X8).toNat
        rw [hx8]; omega
    · show (s'.data.regs.getXReg .X12).toBitVec = _
      rw [hm'.regs .X12 _ rfl]
      show addr m0 + BitVec.ofNat 64 (24 * i) + BitVec.ofInt 64 40 = _
      rw [show BitVec.ofInt 64 40 = BitVec.ofNat 64 40 from rfl, NativeRustcVm.addr_add,
        show 24 * i + 40 = 24 * (i + 1) + 16 by omega]
  · have hpc2 := hpc''.2 ?_
    · refine Eventually.mono (finish hp hpre hpc2 hB ?_) fun s h ↦ Or.inl h
      rw [show len m0 = i + 1 by omega, ← hacc]
    · show ¬(!((s.data.regs.getXReg .X8).toBitVec == 1#64)) = true
      rw [Bool.not_eq_true', Bool.not_eq_false, beq_iff_eq]
      apply BitVec.eq_of_toNat_eq
      rw [UInt64.toNat_toBitVec, hx8]
      simp
      omega

/-- The state after an unrolled block: four partial sums for each of the three limbs. -/
structure UInv (m : MachineData) (t : Nat) (s : MachineData) : Prop where
  base : Base m s
  count : s.regs.X8.toNat = 4 * (len m / 4)
  le : 4 * t ≤ len m
  lo : (s.regs.getXReg .X9).toBitVec ^^^
      (s.regs.getXReg .X12).toBitVec ^^^
      (s.regs.getXReg .X10).toBitVec ^^^
      (s.regs.getXReg .X14).toBitVec = (acc m (4 * t)).c0.toBitVec
  mid : (s.regs.getXReg .X11).toBitVec ^^^
      (s.regs.getXReg .X15).toBitVec ^^^
      (s.regs.getXReg .X13).toBitVec ^^^
      (s.regs.getXReg .X17).toBitVec = (acc m (4 * t)).c1.toBitVec
  hi : (s.regs.getXReg .X16).toBitVec ^^^
      (s.regs.getXReg .X18).toBitVec ^^^
      (s.regs.getXReg .X3).toBitVec ^^^
      (s.regs.getXReg .X4).toBitVec = (acc m (4 * t)).c2.toBitVec

private theorem fromL9 (hp : Placed code k) {m : MachineData} (hpre : SumEPre m) {i : Nat}
    {s : MachineState} (hpc : s.pc = Host.addrOf (k + b9Offset)) (h : Base m s.data)
    (hi : i < len m) (hr : s.data.regs.X8.toNat = i) (ha : aReg s.data = acc m i) :
    Eventually (step1 Host.exe) (Post m) s := by
  refine exec_at (hb hp b9_in_code (by simp [b9])) run_b9 (Env.wf_nil _) hpc (match_nil _)
    fun s' hm' hpc' ↦ ?_
  have i16 : i ≤ 16 := by have : len m ≤ 16 := hpre.2.1; omega
  refine tail hp hpre hpc' ⟨h.regs hm' (after_eq run_b9 ▸ b9_keeps), hi, ?_, ?_, ?_⟩
  · have e := hm'.regs .X8 _ rfl
    sym_simp at e
    change (s'.data.regs.getXReg .X8).toBitVec.toNat = _
    rw [e, Env.ofMachine_regs, Env.ofMachine_regs, show s.data.regs.getXReg .X2 = s.data.regs.X2 from rfl, h.x2]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change s.data.regs.X8.toNat ≤ len m; omega)]
    change len m - s.data.regs.X8.toNat = _
    rw [hr]
  · have e := hm'.regs .X12 _ rfl
    sym_simp at e
    change (s'.data.regs.getXReg .X12).toBitVec = _
    rw [e, Env.ofMachine_regs, Env.ofMachine_regs, show s.data.regs.getXReg .X1 = s.data.regs.X1 from rfl, h.x1]
    have nx : (s.data.regs.getXReg .X8).toBitVec.toNat = i := hr
    -- The unrolled count fits in the W8 operand of UMADDL.
    have x8word : BitVec.setWidth 64 (BitVec.setWidth 32 (s.data.regs.getXReg .X8).toBitVec) =
        BitVec.ofNat 64 i := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, nx, Nat.mod_eq_of_lt (by omega : i < 2 ^ 32)]
      rfl
    rw [x8word, ← show BitVec.ofNat 64 24 = 24#64 from rfl, ← BitVec.ofNat_mul,
      Nat.mul_comm i 24, BitVec.add_comm (BitVec.ofNat 64 (24 * i)), NativeRustcVm.addr_add]
  · rw [← ha]
    change (⟨s'.data.regs.getXReg .X11, s'.data.regs.getXReg .X10, s'.data.regs.getXReg .X9⟩ : EW) = _
    rw [Match.reg_eq (match_nil _) hm' rfl rfl, Match.reg_eq (match_nil _) hm' rfl rfl,
      Match.reg_eq (match_nil _) hm' rfl rfl]
    rfl

private theorem fromL8 (hp : Placed code k) {m : MachineData} (hpre : SumEPre m) {t : Nat}
    {s : MachineState} (hpc : s.pc = Host.addrOf (k + b8Offset)) (h : UInv m t s.data)
    (hx : s.data.regs.X8.toNat = 4 * t) : Eventually (step1 Host.exe) (Post m) s := by
  refine exec_at (hb hp b8_in_code (by simp [b8])) run_b8 (Env.wf_nil _) hpc (match_nil _)
    fun s' hm' hpc' ↦ ?_
  have hb' := h.base.regs hm' (after_eq run_b8 ▸ b8_keeps)
  have ha : aReg s'.data = acc m (4 * t) := by
    have e0 := hm'.regs .X11 _ rfl
    have e1 := hm'.regs .X10 _ rfl
    have e2 := hm'.regs .X9 _ rfl
    sym_simp at e0 e1 e2
    simp only [Env.ofMachine_regs] at e0 e1 e2
    show (⟨s'.data.regs.getXReg .X11, s'.data.regs.getXReg .X10, s'.data.regs.getXReg .X9⟩ : EW) = _
    rw [toBitVec_eq e0, toBitVec_eq e1, toBitVec_eq e2]
    show (⟨_, _, _⟩ : EW) = ⟨(acc m (4 * t)).c0, (acc m (4 * t)).c1, (acc m (4 * t)).c2⟩
    congr 1
    · apply UInt64.toBitVec_inj.mp
      rw [UInt64.toBitVec_ofBitVec, ← h.lo]
      ac_rfl
    · apply UInt64.toBitVec_inj.mp
      rw [UInt64.toBitVec_ofBitVec, ← h.mid]
      ac_rfl
    · apply UInt64.toBitVec_inj.mp
      rw [UInt64.toBitVec_ofBitVec, ← h.hi]
      ac_rfl
  simp only [PcOk] at hpc'
  sym_simp at hpc'
  have br := pc_cond hpc'
  have he : (((s.data.regs.getXReg .X2).toBitVec == (s.data.regs.getXReg .X8).toBitVec) = true) ↔
      len m = 4 * t := by
    rw [beq_iff_eq, ← BitVec.toNat_inj]
    change s.data.regs.X2.toNat = s.data.regs.X8.toNat ↔ _
    rw [h.base.x2, hx]
  by_cases e : len m = 4 * t
  · apply finish hp hpre ((br.1 (he.mpr e)).trans (hp.label label_11_at)) hb'
    rwa [e]
  · refine fromL9 hp hpre (br.2 (fun p ↦ e (he.mp p))) hb' (by have := h.le; omega) ?_ ha
    show (s'.data.regs.getXReg .X8).toNat = _
    rw [Match.reg_eq (match_nil _) hm' rfl rfl]; exact hx

omit [Host] in
theorem ofInt_neg (a : BitVec 64) (c : Nat) (hc : c < 2 ^ 63) :
    a = a + BitVec.ofNat 64 c + BitVec.ofInt 64 (-(c : Int)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  have := a.isLt
  have e : ((-(c : Int)) % ((2 ^ 64 : Nat) : Int)).toNat = (2 ^ 64 - c) % 2 ^ 64 := by
    rcases Nat.eq_zero_or_pos c with rfl | hc0
    · simp
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
  rw [e]
  omega

omit [Host] in
theorem acc4 (m0 : MachineData) (t : Nat) (h : 4 * t + 4 ≤ len m0) :
    acc m0 (4 * (t + 1)) = acc m0 (4 * t) + (xs m0)[4 * t]'(lt_len (by omega)) +
      (xs m0)[4 * t + 1]'(lt_len (by omega)) + (xs m0)[4 * t + 1 + 1]'(lt_len (by omega)) +
      (xs m0)[4 * t + 1 + 1 + 1]'(lt_len (by omega)) := by
  rw [show 4 * (t + 1) = 4 * t + 1 + 1 + 1 + 1 by omega, acc_succ m0 (by omega),
    acc_succ m0 (by omega), acc_succ m0 (by omega), acc_succ m0 (by omega)]


omit [Host] in
private theorem laneLoad {m s : MachineData} (hpre : SumEPre m) (h : Base m s)
    {o off i c : Nat} (hi : i < len m) (hc : c < 3) (hoff : o + off = 24 * i + 8 * c) :
    (Env.ofMachine s [(addr m + BitVec.ofNat 64 o, 96)]).load 0 off 8 =
      (wordOf m.dmem (addr m + BitVec.ofNat 64 (24 * i + 8 * c))).toBitVec := by
  rw [load8_eq]
  simp only [Env.ofMachine_mem0, base0, NativeRustcVm.addr_add, hoff]
  apply congrArg UInt64.toBitVec
  refine NativeRustcVm.wordOf_congr fun j hj ↦ ?_
  rw [NativeRustcVm.addr_add]
  exact same_of_apart h.body.same hpre.1 hpre.2.2.1.1.2 hpre.2.2.1.2 (apart_zero _ _) noWrap_zero _
    (by change 24 * i + 8 * c + j < 24 * len m; omega)

omit [Host] in
private theorem load_c0 {m s : MachineData} (hpre : SumEPre m) (h : Base m s)
    {o off i : Nat} (hoff : o + off = 24 * i + 0) (hi : i < len m) :
    (Env.ofMachine s [(addr m + BitVec.ofNat 64 o, 96)]).load 0 off 8 =
      ((xs m)[i]'(lt_len hi)).c0.toBitVec := by
  rw [elem_c0 m hi]
  exact laneLoad hpre h hi (c := 0) (by native_decide) hoff

omit [Host] in
private theorem load_c1 {m s : MachineData} (hpre : SumEPre m) (h : Base m s)
    {o off i : Nat} (hoff : o + off = 24 * i + 8) (hi : i < len m) :
    (Env.ofMachine s [(addr m + BitVec.ofNat 64 o, 96)]).load 0 off 8 =
      ((xs m)[i]'(lt_len hi)).c1.toBitVec := by
  rw [elem_c1 m hi]
  exact laneLoad hpre h hi (c := 1) (by native_decide) hoff

omit [Host] in
private theorem load_c2 {m s : MachineData} (hpre : SumEPre m) (h : Base m s)
    {o off i : Nat} (hoff : o + off = 24 * i + 16) (hi : i < len m) :
    (Env.ofMachine s [(addr m + BitVec.ofNat 64 o, 96)]).load 0 off 8 =
      ((xs m)[i]'(lt_len hi)).c2.toBitVec := by
  rw [elem_c2 m hi]
  exact laneLoad hpre h hi (c := 2) (by native_decide) hoff

omit [Host] in
private theorem blockMatch [Labels] {m s : MachineData} (hpre : SumEPre m) (h : Base m s)
    {o t : Nat} (ho : o = 96 * t) (ht : 4 * t + 4 ≤ len m) :
    let env := Env.ofMachine s [(addr m + BitVec.ofNat 64 o, 96)]
    env.WF ∧ Match env (blkS (-(o : Int))) s := by
  have hrV := hpre.2.2.1.1
  have h16 : len m ≤ 16 := hpre.2.1
  have hn : (addr m).toNat + 24 * len m ≤ 2 ^ 64 := hrV.2
  have hm : Mapped s.dmem (addr m + BitVec.ofNat 64 o) 96 := fun j hj ↦ by
    rw [NativeRustcVm.addr_add]
    exact h.body.kept _ (hrV.1 _ (by change o + j < 24 * len m; omega))
  have nw : NoWrap (addr m + BitVec.ofNat 64 o) 96 := by
    unfold NoWrap; rw [toNat_add_ofNat' (by omega)]; omega
  refine ⟨wf_one hm nw, match_ofMachine ⟨rfl, nofun, trivial⟩ rfl ⟨?_, trivial⟩ trivial trivial trivial⟩
  show s.regs.X1.toBitVec = (addr m + BitVec.ofNat 64 o) + BitVec.ofInt 64 (-(o : Int))
  rw [h.x1]
  exact ofInt_neg _ o (by omega)

private theorem ublock {m : MachineData} (hpre : SumEPre m) {ds : List Directive}
    {j o t : Nat} {S : SState} {x : Exit} (hk : ds.IsInfixAt Host.prog j)
    (run : exec ds (blkS (-(o : Int))) = some (S, x)) (hadd : Adds S)
    (hc : S.reg .X8 = some (.reg .X8)) (hkeep : keepsAll (blkS (-(o : Int))) S keptRegs = true)
    (ho : o = 96 * t) (ht : 4 * t + 4 ≤ len m) {s : MachineState} (hpc : s.pc = Host.addrOf j)
    (h : UInv m t s.data) {Q : MachineState → Prop}
    (cont : ∀ s', PcOk (Env.ofMachine s.data [(addr m + BitVec.ofNat 64 o, 96)]) x
      (Host.addrOf (j + ds.length)) s' → UInv m (t + 1) s'.data → Eventually (step1 Host.exe) Q s') :
    Eventually (step1 Host.exe) Q s := by
  obtain ⟨wf, hm⟩ := blockMatch hpre h.base ho ht
  refine exec_at hk run wf hpc hm fun s' hm' pc' ↦ cont s' pc' ?_
  have hB := h.base.step hm hm' wf rfl hkeep
  have get (r : XReg) (off : Nat) (hr : (r, off) ∈ lanes) : (s'.data.regs.getXReg r).toBitVec =
      (Env.ofMachine s.data [(addr m + BitVec.ofNat 64 o, 96)]).load 0 off 8 ^^^
        (s.data.regs.getXReg r).toBitVec := by
    rw [hm'.regs r _ (hadd (r, off) hr)]
    sym_simp
    rfl
  refine ⟨hB, (congrArg UInt64.toNat (Match.reg_eq hm hm' rfl hc)).trans h.count, by omega, ?_, ?_, ?_⟩
  · rw [get .X9 0 (by simp [lanes]), get .X12 24 (by simp [lanes]), get .X10 48 (by simp [lanes]), get .X14 72 (by simp [lanes]),
      acc4 m t ht, c0_add, c0_add, c0_add, c0_add, ← h.lo,
      load_c0 hpre h.base (i := 4 * t) (by omega) (by omega),
      load_c0 hpre h.base (i := 4 * t + 1) (by omega) (by omega),
      load_c0 hpre h.base (i := 4 * t + 1 + 1) (by omega) (by omega),
      load_c0 hpre h.base (i := 4 * t + 1 + 1 + 1) (by omega) (by omega)]
    ac_rfl
  · rw [get .X11 8 (by simp [lanes]), get .X15 32 (by simp [lanes]), get .X13 56 (by simp [lanes]), get .X17 80 (by simp [lanes]),
      acc4 m t ht, c1_add, c1_add, c1_add, c1_add, ← h.mid,
      load_c1 hpre h.base (i := 4 * t) (by omega) (by omega),
      load_c1 hpre h.base (i := 4 * t + 1) (by omega) (by omega),
      load_c1 hpre h.base (i := 4 * t + 1 + 1) (by omega) (by omega),
      load_c1 hpre h.base (i := 4 * t + 1 + 1 + 1) (by omega) (by omega)]
    ac_rfl
  · rw [get .X16 16 (by simp [lanes]), get .X18 40 (by simp [lanes]), get .X3 64 (by simp [lanes]), get .X4 88 (by simp [lanes]),
      acc4 m t ht, c2_add, c2_add, c2_add, c2_add, ← h.hi,
      load_c2 hpre h.base (i := 4 * t) (by omega) (by omega),
      load_c2 hpre h.base (i := 4 * t + 1) (by omega) (by omega),
      load_c2 hpre h.base (i := 4 * t + 1 + 1) (by omega) (by omega),
      load_c2 hpre h.base (i := 4 * t + 1 + 1 + 1) (by omega) (by omega)]
    ac_rfl

omit [Host] in
theorem ult_false {x : BitVec 64} {c : Nat} (h : c ≤ x.toNat) (hc : c < 2 ^ 64) :
    x.ult (BitVec.ofNat 64 c) = false := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, decide_eq_false_iff_not]
  omega

omit [Host] in
theorem ult_true {x : BitVec 64} {c : Nat} (h : x.toNat < c) (hc : c < 2 ^ 64) :
    x.ult (BitVec.ofNat 64 c) = true := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, decide_eq_true_eq]
  omega

omit [Host] in
theorem and28 : ∀ n, n ≤ 16 → n &&& 28 = 4 * (n / 4) := by native_decide


private theorem first (hp : Placed code k) {m : MachineData} (hpre : SumEPre m) (ht : 4 ≤ len m)
    {s : MachineState} (hpc : s.pc = Host.addrOf (k + b4Offset)) (h : Base m s.data)
    {Q : MachineState → Prop}
    (cont : ∀ s', PcOk (Env.ofMachine s.data [(addr m + BitVec.ofNat 64 0, 96)])
      (.cond (.cmp .eq .W64 (.bin .and .W64 (.reg .X2) (.lit 28)) (.lit 4)) label_8)
      (Host.addrOf (k + b4Offset + b4Length)) s' → UInv m 1 s'.data → Eventually (step1 Host.exe) Q s') :
    Eventually (step1 Host.exe) Q s := by
  obtain ⟨wf, hm⟩ := blockMatch hpre h (o := 0) (t := 0) rfl (by omega)
  refine exec_at (hb hp b4_in_code (by simp [b4])) run_b4 wf hpc hm fun s' hm' pc' ↦ cont s' pc' ?_
  have hB := h.step hm hm' wf rfl (after_eq run_b4 ▸ b4_keeps)
  have get (r : XReg) (off : Nat) (hr : (after b4 (blkS 0)).reg r = some (.load 0 off 8)) :
      (s'.data.regs.getXReg r).toBitVec = (Env.ofMachine s.data [(addr m + BitVec.ofNat 64 0, 96)]).load 0 off 8 :=
    (hm'.regs r _ (after_eq run_b4 ▸ hr)).trans rfl
  refine ⟨hB, ?_, by omega, ?_, ?_, ?_⟩
  · change (s'.data.regs.getXReg .X8).toBitVec.toNat = _
    rw [hm'.regs .X8 _ rfl]
    sym_simp
    rw [BitVec.toNat_and, BitVec.toNat_ofNat]
    change (s.data.regs.X2.toNat &&& 28) = _
    rw [h.x2]
    exact and28 _ hpre.2.1
  · have z : (acc m (4 * 0)).c0.toBitVec = 0#64 := rfl
    rw [get .X9 0 rfl, get .X12 24 rfl, get .X10 48 rfl, get .X14 72 rfl,
      acc4 m 0 (by omega), c0_add, c0_add, c0_add, c0_add, z, BitVec.zero_xor,
      load_c0 hpre h (i := 4 * 0) (by omega) (by omega),
      load_c0 hpre h (i := 4 * 0 + 1) (by omega) (by omega),
      load_c0 hpre h (i := 4 * 0 + 1 + 1) (by omega) (by omega),
      load_c0 hpre h (i := 4 * 0 + 1 + 1 + 1) (by omega) (by omega)]
  · have z : (acc m (4 * 0)).c1.toBitVec = 0#64 := rfl
    rw [get .X11 8 rfl, get .X15 32 rfl, get .X13 56 rfl, get .X17 80 rfl,
      acc4 m 0 (by omega), c1_add, c1_add, c1_add, c1_add, z, BitVec.zero_xor,
      load_c1 hpre h (i := 4 * 0) (by omega) (by omega),
      load_c1 hpre h (i := 4 * 0 + 1) (by omega) (by omega),
      load_c1 hpre h (i := 4 * 0 + 1 + 1) (by omega) (by omega),
      load_c1 hpre h (i := 4 * 0 + 1 + 1 + 1) (by omega) (by omega)]
  · have z : (acc m (4 * 0)).c2.toBitVec = 0#64 := rfl
    rw [get .X16 16 rfl, get .X18 40 rfl, get .X3 64 rfl, get .X4 88 rfl,
      acc4 m 0 (by omega), c2_add, c2_add, c2_add, c2_add, z, BitVec.zero_xor,
      load_c2 hpre h (i := 4 * 0) (by omega) (by omega),
      load_c2 hpre h (i := 4 * 0 + 1) (by omega) (by omega),
      load_c2 hpre h (i := 4 * 0 + 1 + 1) (by omega) (by omega),
      load_c2 hpre h (i := 4 * 0 + 1 + 1 + 1) (by omega) (by omega)]

omit [Host] in
/-- `cmp x10, #c; b.eq`: by the count of the unrolled values. -/
theorem count_eq {m0 s : MachineData} (h : s.regs.X8.toNat = 4 * (len m0 / 4)) (c : Nat)
    (hc : c < 2 ^ 64) :
    ((s.regs.getXReg .X8).toBitVec == BitVec.ofNat 64 c) = true ↔ 4 * (len m0 / 4) = c := by
  rw [beq_iff_eq]
  constructor
  · intro e
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc] at this
    exact h ▸ this
  · intro e
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]
    exact h.trans e

/-- `sum_e` meets its exact indirect-result contract. -/
theorem sumE_spec (hp : Placed code k) :
    Spec (Labels.label NativeRustcVmArm.Vm.SumE.entryLabel) SumEPre SumEPost := by
  intro m0 hpre
  rw [hp.label entry_at]
  have h16 : len m0 ≤ 16 := hpre.2.1
  obtain ⟨wf, hm⟩ := entry_match hpre.1 (show 32 ≤ sumEStack by native_decide) rfl
  refine exec_then (hb hp b0_in_code (by simp [b0])) run_entry wf hm fun s1 hm1 hpc1 ↦ ?_
  simp only [PcOk] at hpc1
  sym_simp at hpc1
  have br := pc_cond hpc1
  have test : ((m0.regs.getXReg .X2).toBitVec == 0#64) = true ↔ len m0 = 0 := by
    rw [beq_iff_eq, ← BitVec.toNat_inj]; rfl
  by_cases hz : len m0 = 0
  · have pc3 := (br.1 (test.mpr hz)).trans (hp.label label_3_at)
    have hs := Match.saved hm hm1 wf rfl (by native_decide)
    have hlink : s1.data.regs.X30 = m0.regs.X30 := Match.reg_eq (r := .X30) hm hm1 rfl rfl
    have hout : s1.data.regs.X0 = m0.regs.X0 := Match.reg_eq (r := .X0) hm hm1 rfl rfl
    have hd := hm1.dmem_eq wf rfl
    obtain ⟨s1, pc⟩ := s1
    dsimp only at pc3 hs hlink hout hd
    subst pc
    exact returnSum hpre hs hlink hout (fun p _ ↦ by rw [hd]; rfl)
      (hb hp b3_in_code (by simp [b3])) run_b3 (by native_decide) (by native_decide)
      (v0 := .lit 0) (v1 := .lit 0) (v2 := .lit 0)
      (by native_decide) (by native_decide) (by native_decide) (by rw [hz]; rfl)
  have hpc2 := br.2 (fun p ↦ hz (test.mp p))
  refine exec_at (hb hp b1_in_code (by simp [b1])) run_b1 wf hpc2 hm1 fun s2 hm2 hpc3 ↦ ?_
  obtain ⟨hslots, hmem, hregs⟩ := entry_frame
  have hB2 : Base m0 s2.data :=
    ⟨Body.of_entry hpre.1 (by native_decide) hm2 rfl (after_eq run_b1 ▸ hslots)
        (after_eq run_b1 ▸ hregs) (after_eq run_b1 ▸ hmem),
      Match.reg_eq (r := .X0) hm hm2 rfl rfl, Match.reg_eq (r := .X1) hm hm2 rfl rfl,
      Match.reg_eq (r := .X2) hm hm2 rfl rfl, Match.reg_eq (r := .X30) hm hm2 rfl rfl⟩
  have hs1 : (m0.regs.getXReg .X2).toBitVec.toNat = len m0 := rfl
  simp only [PcOk] at hpc3
  sym_simp at hpc3
  have hpc3' := pc_cond hpc3
  by_cases h4 : 4 ≤ len m0
  · have hpc := (hpc3'.1 (by
      show (!(m0.regs.getXReg .X2).toBitVec.ult (BitVec.ofNat 64 4)) = true
      rw [Bool.not_eq_true', ult_false (by rw [hs1]; exact h4) (by native_decide)])).trans
      (hp.label (j := NativeRustcVmArm.Vm.SumE.b4Offset) NativeRustcVmArm.Vm.SumE.label_4_at)
    refine first hp hpre h4 hpc hB2 fun s3 hpc4 hI1 ↦ ?_
    simp only [PcOk] at hpc4
    sym_simp at hpc4
    have hpc4' := pc_cond hpc4
    have hs2 : (s2.data.regs.getXReg .X2).toBitVec.toNat = len m0 := by
      show s2.data.regs.X2.toBitVec.toNat = _; rw [hB2.x2]; rfl
    have hand : ((s2.data.regs.getXReg .X2).toBitVec &&& 28#64 == 4#64) = true ↔
        4 * (len m0 / 4) = 4 := by
      rw [beq_iff_eq]
      constructor
      · intro e
        have := congrArg BitVec.toNat e
        rw [BitVec.toNat_and, hs2] at this
        rw [← and28 _ (by omega)]
        exact this
      · intro e
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_and, hs2]
        exact (and28 _ (by omega)).trans e
    by_cases e4 : 4 * (len m0 / 4) = 4
    · exact fromL8 hp hpre ((hpc4'.1 (hand.mpr e4)).trans (hp.label (j := NativeRustcVmArm.Vm.SumE.b8Offset) NativeRustcVmArm.Vm.SumE.label_8_at)) hI1
        (hI1.count.trans e4)
    have hpc5 := hpc4'.2 (fun h ↦ e4 (hand.mp h))
    refine ublock hpre (hb hp b5_in_code (by simp [b5])) (o := 96) (t := 1) run_b5
      (after_eq run_b5 ▸ b5_adds) rfl (after_eq run_b5 ▸ b5_keeps) rfl (by omega) hpc5 hI1
      fun s4 hpc6 hI2 ↦ ?_
    simp only [PcOk] at hpc6
    sym_simp at hpc6
    have hpc6' := pc_cond hpc6
    by_cases e8 : 4 * (len m0 / 4) = 8
    · exact fromL8 hp hpre ((hpc6'.1 ((count_eq hI1.count 8 (by native_decide)).mpr e8)).trans
        (hp.label (j := NativeRustcVmArm.Vm.SumE.b8Offset) NativeRustcVmArm.Vm.SumE.label_8_at)) hI2 (hI2.count.trans e8)
    have hpc7 := hpc6'.2 (fun h ↦ e8 ((count_eq hI1.count 8 (by native_decide)).mp h))
    refine ublock hpre (hb hp b6_in_code (by simp [b6])) (o := 192) (t := 2) run_b6
      (after_eq run_b6 ▸ b6_adds) rfl (after_eq run_b6 ▸ b6_keeps) rfl (by omega) hpc7 hI2
      fun s5 hpc8 hI3 ↦ ?_
    simp only [PcOk] at hpc8
    sym_simp at hpc8
    have hpc8' := pc_cond hpc8
    by_cases e12 : 4 * (len m0 / 4) = 12
    · exact fromL8 hp hpre ((hpc8'.1 ((count_eq hI2.count 12 (by native_decide)).mpr e12)).trans
        (hp.label (j := NativeRustcVmArm.Vm.SumE.b8Offset) NativeRustcVmArm.Vm.SumE.label_8_at)) hI3 (hI3.count.trans e12)
    have hpc9 := hpc8'.2 (fun h ↦ e12 ((count_eq hI2.count 12 (by native_decide)).mp h))
    refine ublock hpre (hb hp b7_in_code (by simp [b7])) (o := 288) (t := 3) run_b7
      (after_eq run_b7 ▸ b7_adds) rfl (after_eq run_b7 ▸ b7_keeps) rfl (by omega) hpc9 hI3
      fun s6 hpc10 hI4 ↦ ?_
    simp only [PcOk] at hpc10
    exact fromL8 hp hpre hpc10 hI4 (by rw [hI4.count]; omega)
  · have hpc := hpc3'.2 (by
      show ¬(!(m0.regs.getXReg .X2).toBitVec.ult (BitVec.ofNat 64 4)) = true
      rw [Bool.not_eq_true', ult_true (by rw [hs1]; omega) (by native_decide)]
      exact Bool.true_eq_false.mp.mt id)
    refine exec_at (hb hp b2_in_code (by simp [b2])) run_b2 (Env.wf_nil _) hpc (match_nil _)
      fun s3 hm3 hpc4 ↦ ?_
    have hB3 := hB2.regs hm3 (after_eq run_b2 ▸ b2_keeps)
    simp only [PcOk] at hpc4
    refine fromL9 (i := 0) hp hpre (hpc4.trans (hp.label (j := NativeRustcVmArm.Vm.SumE.b9Offset) NativeRustcVmArm.Vm.SumE.label_9_at)) hB3 (by omega) ?_ ?_
    · show (s3.data.regs.getXReg .X8).toNat = 0
      rw [← UInt64.toNat_toBitVec, hm3.regs .X8 _ rfl]; rfl
    · show (⟨s3.data.regs.getXReg .X11, s3.data.regs.getXReg .X10, s3.data.regs.getXReg .X9⟩ : EW) = _
      rw [toBitVec_eq (hm3.regs .X11 _ rfl), toBitVec_eq (hm3.regs .X10 _ rfl),
        toBitVec_eq (hm3.regs .X9 _ rfl)]
      rfl

end
end NativeRustcVmArm.Arrays.SumE
