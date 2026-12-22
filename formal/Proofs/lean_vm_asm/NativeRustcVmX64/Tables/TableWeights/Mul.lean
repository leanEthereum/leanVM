module

public import NativeRustcVmX64.Tables.TableWeights.Defs
public import Bridge.NativeRustcVmX64.Code.Vm.EWMul.Names

namespace NativeRustcVmX64.Tables.TableWeights

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVmX64.Arrays
open NativeRustcVmX64.Vm.TableWeights NativeRustcVmX64.Field
open NativeRustcVm (ewOf)

public section

variable [Labels] in
def eval3 (env : Env) (x : Sym × Sym × Sym) : EW :=
  ewArg (x.1.eval env) (x.2.1.eval env) (x.2.2.eval env)

abbrev localEnv (m st : MachineData) := frameEnv m st F (fun _ ↦ 0) 0

/-- The stores lag the multiplications by one call: the last product is in scratch. -/
structure Round (m : MachineData) (c j : Nat) (st : MachineData) : Prop where
  body : Bd m st
  lt : c < n m
  fixed : Fixed m st
  weights : ∀ i < 6, wE m st (woff i) = (W m (if i + 1 < j then c + 1 else c)).getD i 0
  prod : 0 < j → wE m st 16 = (W m (c + 1)).getD (j - 1) 0
  point : j = 0 → reg st .r8 = reg m .r8
  count : j = 0 → reg st .r10 = BitVec.ofNat 64 c
  offset : j = 0 → reg st .rcx = BitVec.ofNat 64 (24 * c)
  spill : 0 < j → fw m st 64 = BitVec.ofNat 64 c ∧
    fw m st 80 = BitVec.ofNat 64 (24 * c) ∧ fw m st 200 = reg m .r8 + BitVec.ofNat 64 (24 * c)
  ptr : 2 ≤ j → reg st .rbx = fb m + BitVec.ofNat 64 (woff (j - 1))

variable [Labels] in
structure Parts (m : MachineData) (c j : Nat) (st : MachineData) : Prop where
  tall : eval3 (localEnv m st) (tallSrc j) = fac m c
  short : eval3 (localEnv m st) (shortSrc j) = ch m c
  spill2 : j = 1 → fw m st 184 = (fac m c).c2.toBitVec
  spill1 : j = 2 → fw m st 176 = (fac m c).c1.toBitVec
  spillHi : j = 2 → fw m st 72 = (ch m c).c2.toBitVec
  spillLo : j = 4 → fw m st 192 = (ch m c).c0.toBitVec

variable [Host] {k : Nat} {m : MachineData}

private theorem mul_placed (hp : Placed code k) {j : Nat} (hj : j < 6) :
    (mulBlock j).IsInfixAt Host.prog (k + mulOffset j) := by
  match j, hj with
  | 0, _ => exact b3_in_code.trans hp.1 (by simp [b3])
  | 1, _ => exact b4_in_code.trans hp.1 (by simp [b4])
  | 2, _ => exact b5_in_code.trans hp.1 (by simp [b5])
  | 3, _ => exact b6_in_code.trans hp.1 (by simp [b6])
  | 4, _ => exact b7_in_code.trans hp.1 (by simp [b7])
  | 5, _ => exact b8_in_code.trans hp.1 (by simp [b8])

private theorem chosen_eval (env : Env) (j : Nat) (a b : Sym) :
    (chosen j a b).eval env = (selected j (countSrc j) a b).eval env := by
  unfold chosen
  split
  · let c := (SBool.cmp .ult .W64 (countSrc j) (L (hoff j))).eval env
    change (if !c then b.eval env else a.eval env) = (if c then a.eval env else b.eval env)
    cases c <;> rfl
  · rfl

/-- Execute one checked call and retain the useful provenance of its surviving locals/registers. -/
private theorem mul_step (hp : Placed code k)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hS : StackOk m tableWeightsStack) {c j : Nat} (hj : j < 6)
    {s : MachineState} (hpc : s.pc = Host.addrOf (k + mulOffset j)) (hI : Round m c j s.data)
    {rs : List (BitVec 64 × Nat)}
    (hwf : (Env.ofMachine s.data ((fb m, F + 8) :: rs) (fun _ ↦ 0)
      (Host.addrOf (k + advanceOffset j)).toBitVec).WF)
    (hm : Match (Env.ofMachine s.data ((fb m, F + 8) :: rs) (fun _ ↦ 0)
      (Host.addrOf (k + advanceOffset j)).toBitVec) (mulStart j) s.data)
    (hparts : let env := Env.ofMachine s.data ((fb m, F + 8) :: rs) (fun _ ↦ 0)
                  (Host.addrOf (k + advanceOffset j)).toBitVec
              eval3 env (tallSrc j) = fac m c ∧ eval3 env (shortSrc j) = ch m c)
    {R : MachineState → Prop}
    (cont : ∀ s', s'.pc = Host.addrOf (k + advanceOffset j) → Round m c (j + 1) s'.data →
      (∀ dst src, Rebind (after (mulBlock j) (mulStart j)) dst src →
        dst.eval (localEnv m s'.data) = src.eval (Env.ofMachine s.data
          ((fb m, F + 8) :: rs) (fun _ ↦ 0) (Host.addrOf (k + advanceOffset j)).toBitVec)) →
      Eventually (step1 Host.exe) R s') : Eventually (step1 Host.exe) R s := by
  let env := Env.ofMachine s.data ((fb m, F + 8) :: rs) (fun _ ↦ 0)
    (Host.addrOf (k + advanceOffset j)).toBitVec
  have hnext : k + mulOffset j + (mulBlock j).length = k + advanceOffset j := by
    rw [Nat.add_assoc, mul_advance hj]
  refine exec_at (mul_placed hp hj) (mul_run hj) hwf (fun _ _ ↦ by rw [hnext]; rfl) hpc hm
    fun s₁ hm₁ hpc₁ ↦ ?_
  obtain ⟨ha, hf, hfac, hk, hs, _, hptr⟩ := mul_ok hj
  have arg : ∀ {r : Reg64} {v : Sym}, (r,v) ∈ [(.rsp, .ptr 0 0), (.rdi, .ptr 0 16),
      (.rsi, .ptr 0 (woff j)), (.rdx, .ptr 0 40)] → reg s₁.data r = v.eval env :=
    fun h ↦ hm₁.regs _ _ (ha _ h)
  have hd : reg s₁.data .rdi = fb m + 16#64 := arg (v := .ptr 0 16) (by simp)
  have hx : reg s₁.data .rsi = fb m + BitVec.ofNat 64 (woff j) := by
    have h := arg (r := .rsi) (v := .ptr 0 (woff j)) (by simp)
    change reg s₁.data .rsi = fb m + BitVec.ofInt 64 (woff j) at h
    exact h.trans (congrArg (fb m + ·) (BitVec.ofInt_natCast 64 _))
  have hy : reg s₁.data .rdx = fb m + 40#64 := arg (v := .ptr 0 40) (by simp)
  have hr : rspOf s₁.data = fb m := (arg (r := .rsp) (v := .ptr 0 0) (by simp)).trans (BitVec.add_zero _)
  have hF0 : (fb m).toNat + 408 ≤ 2 ^ 64 := frame_noWrap (stackOk_mono hS hF)
  have hkeep : ∀ o ∈ kfo ++ weightsExcept (if j = 0 then 6 else j - 1), o + 8 ≤ F + 8 →
      fw m s₁.data o = fw m s.data o := fun o ho hb ↦ fw_keep hm₁ rfl rfl hb (hk o ho)
  have hkW : ∀ i < 6, i ≠ (if j = 0 then 6 else j - 1) →
      wE m s₁.data (woff i) = wE m s.data (woff i) := by
    intro i hi hne
    obtain ⟨h0, h1, h2⟩ := weights_mem hi hne
    exact wE_keep hm₁ rfl rfl (Nat.le_trans (woff_bound hi) (by native_decide)) fun o ho ↦
      hk o (List.mem_append_right _ (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl | rfl <;> assumption))
  have hX : wE m s₁.data (woff j) = (W m c).getD j 0 := by
    rw [hkW j hj (by split <;> omega), hI.weights j hj, ite_eq_right (by omega)]
  have hcount : (countSrc j).eval env = BitVec.ofNat 64 c := by
    by_cases hj0 : j = 0
    · rw [countSrc, ite_eq_left hj0]
      exact hI.count hj0
    · rw [countSrc, ite_eq_right hj0]
      exact (load_fw rfl rfl 64).trans (hI.spill (by omega)).1
  have hheight : (L (hoff j)).eval env = hword m j := (load_fw rfl rfl _).trans (hI.fixed.height hj)
  have hc : c < 2 ^ 64 := Nat.lt_trans hI.lt (reg m .r9).isLt
  have hY : wE m s₁.data 40 = factor m c j := by
    rw [wE_write hm₁ rfl (by native_decide) hfac, chosen_eval, chosen_eval, chosen_eval]
    exact select_factor hc hj hcount hheight hparts.1 hparts.2
  refine hI.body.callEW hmul hS hMul (by native_decide) (L := 352) (by native_decide) slots_ok hwf hm hm₁
    hpc₁ (by rw [freeRegs_slots]; rfl) (ha (.rsp, .ptr 0 0) (by simp)) hf ?_ ?_ (by simp [InRange])
    fun s' hpc' hb' hv hsv hsame ↦ ?_
  · intro hrs hke hstk
    refine ⟨hstk, ?_, ?_, ?_⟩
    · rw [hd]; exact ewArgOk_local hS hMul (o := 16) (by native_decide) (by native_decide) hrs hke
    · rw [hx]; exact ewArgOk_local hS hMul (by unfold woff; omega)
        (Nat.le_trans (woff_bound hj) (by native_decide)) hrs hke
    · rw [hy]; exact ewArgOk_local hS hMul (o := 40) (by native_decide) (by native_decide) hrs hke
  · intro p h
    rw [hd] at h
    exact Or.inl (inRange_sub (c := 16) (show NoWrap (fb m) 352 by unfold NoWrap; omega) (by native_decide) h)
  rw [hd] at hv hsame
  have hnew : wE m s'.data 16 = (W m (c + 1)).getD j 0 := by
    rw [wE_eq, NativeRustcVm.ewOf_of_ewAt hv, hx, hy, ← wE_eq, ← wE_eq, hX, hY, W_succ' hI.lt hj]
    rfl
  have ka : ∀ {o}, 40 ≤ o → o + 8 ≤ F + 8 → fw m s'.data o = fw m s₁.data o :=
    fun ho hb ↦ fw_after_mul ho hb hS hr hsame
  refine cont s' (hnext ▸ hpc') ⟨hb', hI.lt, ?_, ?_, ?_, by omega, by omega, by omega, ?_, ?_⟩ ?_
  · apply hI.fixed.congr
    intro o ho
    obtain ⟨hl, hh⟩ := kfo_bound o ho
    rw [ka hl hh, hkeep o (List.mem_append_left _ ho) hh]
  · intro i hi
    rw [wE_after_mul (by unfold woff; omega) (Nat.le_trans (woff_bound hi) (by native_decide)) hS hr hsame]
    by_cases hp : j ≠ 0 ∧ i = j - 1
    · obtain ⟨hj0, rfl⟩ := hp
      rw [ite_eq_right hj0] at hs
      have hwr := wE_write hm₁ rfl (Nat.le_trans (woff_bound (j := j - 1) (by omega)) (by native_decide)) hs.1
      have hv := hwr.trans (eval_scratch (m0 := m) (st := s.data) (env := env) rfl rfl)
      rw [hv, ite_eq_left (show j - 1 + 1 < j + 1 by omega)]
      exact hI.prod (by omega)
    · rw [hkW i hi (by split <;> omega), hI.weights i hi]
      simp only [show (i + 1 < j + 1) ↔ (i + 1 < j) by omega]
  · intro _
    simpa only [Nat.add_sub_cancel] using hnew
  · intro _
    rw [ka (by native_decide) (by native_decide), ka (by native_decide) (by native_decide), ka (by native_decide) (by native_decide)]
    by_cases hj0 : j = 0
    · rw [ite_eq_left hj0] at hs
      refine ⟨(fw_write hm₁ rfl (by native_decide) hs.1).trans (hI.count hj0),
        (fw_write hm₁ rfl (by native_decide) hs.2.1).trans (hI.offset hj0), ?_⟩
      rw [fw_write hm₁ rfl (by native_decide) hs.2.2]
      change reg s.data .r8 + reg s.data .rcx = _
      rw [hI.point hj0, hI.offset hj0]
    · rw [ite_eq_right hj0] at hs
      rw [fw_keep hm₁ rfl rfl (by native_decide) (hs.2 _ (by simp)),
        fw_keep hm₁ rfl rfl (by native_decide) (hs.2 _ (by simp)),
        fw_keep hm₁ rfl rfl (by native_decide) (hs.2 _ (by simp))]
      exact hI.spill (by omega)
  · intro hj1
    rw [ite_eq_right (by omega)] at hptr
    change s'.data.regs.get64 .rbx = _
    rw [hsv.1 .rbx rfl, hm₁.regs _ _ hptr, Nat.add_sub_cancel]
    exact congrArg (fb m + ·) (BitVec.ofInt_natCast 64 _)
  · intro dst src h
    cases dst with
    | reg r =>
      obtain ⟨hc, hreg⟩ := h
      exact (hsv.1 r hc).trans (hm₁.regs _ _ hreg)
    | load r o n =>
      match r, n with
      | 0, 8 =>
        obtain ⟨hl, hh, hw | ⟨rfl, hk⟩⟩ := h
        · change (localEnv m s'.data).load 0 o 8 = _
          rw [load_fw rfl rfl, ka hl hh, fw_write hm₁ rfl hh hw]
        · change (localEnv m s'.data).load 0 o 8 = env.load 0 o 8
          rw [load_fw rfl rfl, load_fw rfl rfl, ka hl hh, fw_keep hm₁ rfl rfl hh hk]
      | _ + 1, _ => exact False.elim h
      | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5 | 0, 6 | 0, 7 | 0, _ + 9 => exact False.elim h
    | lit | ptr | var | label | gotSlot | retAddr | bin | un | ite | loadx | tern => exact False.elim h

/-- The symbolic start of each later call uses just the frame and, when needed, RBX's pointer. -/
private theorem mid_match {s : MachineData} {c j : Nat} (hj : 0 < j) (hI : Round m c j s)
    {ret : BitVec 64} : Match (frameEnv m s F (fun _ ↦ 0) ret) (mulStart j) s := by
  cases j with
  | zero => omega
  | succ j =>
    cases j with
    | zero => exact hI.body.mid_match
    | succ j =>
      refine match_ofMachine ⟨rfl, trivial⟩ ⟨hI.body.rsp, ?_, trivial⟩ trivial trivial trivial
      change reg s .rbx = fb m + BitVec.ofInt 64 (woff (j + 1))
      rw [hI.ptr (by omega), BitVec.ofInt_natCast]
      rfl

private theorem eval3_rebind {E E' : Env} {S : SState} {d a : Sym × Sym × Sym}
    (h : Rebind3 S d a) (he : ∀ dst src, Rebind S dst src → dst.eval E' = src.eval E) :
    eval3 E' d = eval3 E a := by
  unfold eval3
  rw [he _ _ h.1, he _ _ h.2.1, he _ _ h.2.2]

omit [Host] in
private theorem arg_c0 {a b d : BitVec 64} {x : EW} (h : ewArg a b d = x) :
    a = x.c0.toBitVec := congrArg (fun z : EW ↦ z.c0.toBitVec) h
omit [Host] in
private theorem arg_c1 {a b d : BitVec 64} {x : EW} (h : ewArg a b d = x) :
    b = x.c1.toBitVec := congrArg (fun z : EW ↦ z.c1.toBitVec) h
omit [Host] in
private theorem arg_c2 {a b d : BitVec 64} {x : EW} (h : ewArg a b d = x) :
    d = x.c2.toBitVec := congrArg (fun z : EW ↦ z.c2.toBitVec) h

private theorem transport_parts {s : MachineData} {t : MachineData} {c j : Nat}
    (hj : 0 < j) (hj' : j < 5) {ret : BitVec 64} (hP : Parts m c j s)
    (he : ∀ dst src, Rebind (after (mulBlock j) (mulStart j)) dst src →
      dst.eval (localEnv m t) = src.eval (frameEnv m s F (fun _ ↦ 0) ret)) :
    Parts m c (j + 1) t := by
  let e := frameEnv m s F (fun _ ↦ 0) ret
  obtain ⟨_, _, _, _, _, hmap, _⟩ := mul_ok (show j < 6 by omega)
  rw [ite_eq_left hj'] at hmap
  have ha := eval3_rebind hmap.1 he
  have hb := eval3_rebind hmap.2 he
  have hpa : eval3 e (tallSrc j) = fac m c := by
    interval_cases j <;> exact hP.tall
  have hpb : eval3 e (shortSrc j) = ch m c := by
    interval_cases j <;> exact hP.short
  refine ⟨ha.trans ?_, hb.trans ?_, by omega, ?_, ?_, ?_⟩
  · interval_cases j
    · have h := hP.spill2 rfl
      simp only [tallSrc, eval3, e, eval_L, eval_reg, Env.ofMachine_regs] at hpa ⊢
      have hp : ewArg (reg s .rbp) (reg s .r14) (reg s .rbx) = fac m c := hpa
      have h' := arg_c2 hp
      exact (congrArg (ewArg (reg s .rbp) (reg s .r14)) (h.trans h'.symm)).trans hpa
    · have h := hP.spill1 rfl
      simp only [tallSrc, eval3, e, eval_L, eval_reg, Env.ofMachine_regs] at hpa ⊢
      have hp : ewArg (reg s .rbp) (reg s .r14) (fw m s 184) = fac m c := hpa
      have h' := arg_c1 hp
      exact (congrArg (fun x ↦ ewArg (reg s .rbp) x (fw m s 184)) (h.trans h'.symm)).trans hpa
    · exact hpa
    · exact hpa
  · interval_cases j
    · exact hpb
    · simp only [shortSrc, eval3, e, eval_L, eval_reg, Env.ofMachine_regs] at hpb ⊢
      have hp : ewArg (reg s .r15) (reg s .r13) (reg s .r12) = ch m c := hpb
      have h' := arg_c2 hp
      exact (congrArg (ewArg (reg s .r15) (reg s .r13)) ((hP.spillHi rfl).trans h'.symm)).trans hpb
    · exact hpb
    · simp only [shortSrc, eval3, e, eval_L, eval_reg, Env.ofMachine_regs] at hpb ⊢
      have hp : ewArg (reg s .r14) (reg s .r15) (fw m s 72) = ch m c := hpb
      have h' := arg_c0 hp
      exact (congrArg (fun x ↦ ewArg x (reg s .r15) (fw m s 72)) ((hP.spillLo rfl).trans h'.symm)).trans hpb
  · intro h
    have hj1 : j = 1 := by omega
    subst j
    have hp : ewArg (reg s .rbp) (reg s .r14) (reg s .rbx) = fac m c := hpa
    exact eval_L.symm.trans ((he _ _ spill_mid.1).trans (arg_c1 hp))
  · intro h
    have hj1 : j = 1 := by omega
    subst j
    have hp : ewArg (reg s .r15) (reg s .r13) (reg s .r12) = ch m c := hpb
    exact eval_L.symm.trans ((he _ _ spill_mid.2).trans (arg_c2 hp))
  · intro h
    have hj3 : j = 3 := by omega
    subst j
    have hp : ewArg (reg s .r15) (reg s .r13) (fw m s 72) = ch m c := by
      simpa only [shortSrc, eval3, e, eval_L, eval_reg, Env.ofMachine_regs] using hpb
    exact eval_L.symm.trans ((he _ _ spill_low).trans (arg_c0 hp))

theorem next_mul (hp : Placed code k)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hS : StackOk m tableWeightsStack) {c j : Nat} (hj : 0 < j) (hj' : j < 6)
    {s : MachineState} (hpc : s.pc = Host.addrOf (k + mulOffset j))
    (hI : Round m c j s.data) (hP : Parts m c j s.data) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + advanceOffset j) ∧
      Round m c (j + 1) s'.data ∧ (j < 5 → Parts m c (j + 1) s'.data)) s := by
  refine mul_step hp hmul hS hj' hpc hI (rs := []) (hI.body.wf hS hF) (mid_match hj hI) ?_
    fun s' hc hI' he ↦ .done _ ⟨hc, hI', fun h ↦ transport_parts hj h hP he⟩
  interval_cases j <;> exact ⟨hP.tall, hP.short⟩

/-- First multiplication, with coordinate limbs split between the element region and registers. -/
theorem first_mul (hp : Placed code k)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hS : StackOk m tableWeightsStack) (hPt : SliceOk m (reg m .r8) (reg m .r9) tableWeightsStack)
    {c : Nat} {s : MachineState} (hpc : s.pc = Host.addrOf (k + b3Offset))
    (hI : It m c s.data)
    (h1 : reg s.data .r13 = (ch m c).c1.toBitVec)
    (h2 : reg s.data .r9 = (ch m c).c2.toBitVec)
    (hT : ∀ x : BitVec 64, x = (ch m c).c0.toBitVec →
      ewArg (reg s.data .rbp ^^^ x) (reg s.data .r14) (reg s.data .rsi) = fac m c) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + b4Offset) ∧
      Round m c 1 s'.data ∧ Parts m c 1 s'.data) s := by
  let e := elemEnv m s.data F (reg m .r8) c (Host.addrOf (k + advanceOffset 0)).toBitVec
  have hlt : c < (reg m .r9).toNat := hI.lt
  obtain ⟨hwf, hm, hv⟩ := hI.body.elem hS hF (SliceIn.of_ok hPt) hlt
    (ret := (Host.addrOf (k + advanceOffset 0)).toBitVec)
    (x := addS (.reg .r8) (.reg .rcx)) (o := 0) (by
      change reg s.data .r8 + reg s.data .rcx = _
      rw [hI.point, hI.offset, add_ofNat_zero])
  have hlow := arg_c0 (hv.trans (ch_eq hI.lt).symm)
  have ha : eval3 e (tallSrc 0) = fac m c := hT _ hlow
  have hb : eval3 e (shortSrc 0) = ch m c := by
    change ewArg (e.load 1 0 8) (reg s.data .r13) (reg s.data .r9) = _
    rw [hlow, h1, h2]
    rfl
  have hr : Round m c 0 s.data :=
    ⟨hI.body, hI.lt, hI.fixed, fun i hi ↦ by simpa using hI.weights i hi, by omega,
      fun _ ↦ hI.point, fun _ ↦ hI.coord, fun _ ↦ hI.offset, by omega, by omega⟩
  refine mul_step hp hmul hS (j := 0) (by native_decide) hpc hr hwf hm ⟨ha, hb⟩
    fun s' hc hr' he ↦ ?_
  obtain ⟨_, _, _, _, _, hmap, _⟩ := mul_ok (j := 0) (by native_decide)
  have h2' : reg s.data .rsi = (fac m c).c2.toBitVec :=
    arg_c2 (show ewArg (reg s.data .rbp ^^^ e.load 1 0 8) (reg s.data .r14) (reg s.data .rsi) = fac m c from ha)
  exact .done _ ⟨hc, hr', (eval3_rebind hmap.1 he).trans ha,
    (eval3_rebind hmap.2 he).trans hb, fun _ ↦ eval_L.symm.trans ((he _ _ spill_init).trans h2'),
    by omega, by omega, by omega⟩

end

end NativeRustcVmX64.Tables.TableWeights
