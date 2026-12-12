module

public import NativeRustcVmX64.Program.Evaluate.Head
public import NativeRustcVmX64.Spec.Scaled

/-!
# `evaluate`: the checks, the low weights, into the loop (x86-64)

`start5`: from the entry, `Goal` (a check failed) or the loop's invariant before block `0`.
-/

namespace NativeRustcVmX64.Program.Evaluate

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Ring NativeVm.Model
open NativeRustcVm.Program.Evaluate
open NativeRustcVmX64.Vm.ProgramEvaluate
open NativeRustcVmX64.Transcript (after)
open NativeRustcVm (wordOf wordsOf ewOf ewsOf WordAt EWAt EWsAt)

public section

variable {m0 : MachineData}

theorem ofNat_ult (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = decide (a < b) := by
  rw [BitVec.ult, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

/-- `min n 14` by `cmp`, `cmovb`. -/
theorem eval_min14 [Labels] {env : Env} {n : Nat} (hn : n < 2 ^ 64)
    (h : env.vars 11 = BitVec.ofNat 64 n) :
    (Sym.ite (.cmp .ult .W64 (.var 11) (.lit 14)) (.var 11) (.lit 14)).eval env =
      BitVec.ofNat 64 (min n 14) := by
  simp only [Sym.eval, SBool.eval, CmpOp.apply, low_W64, h]
  rw [show (14 : Nat) = 14 from rfl, ofNat_ult _ _ hn (by decide)]
  by_cases h14 : n < 14
  · simp [h14, Nat.min_eq_left h14.le]
  · simp only [h14, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [Nat.min_eq_right (by omega)]

theorem r8_eq : reg m0 .r8 = BitVec.ofNat 64 (pN m0) := by simp [pN]

theorem pN_lt : pN m0 < 2 ^ 64 := (reg m0 .r8).isLt

theorem readable_shrink {m : MachineData} {a : BitVec 64} {n n' : Nat} (h : Readable m a n)
    (hn : n' ≤ n) : Readable m a n' :=
  ⟨fun j hj ↦ h.1 j (by omega), by have := h.2; unfold NoWrap at *; omega⟩

/-- A template whose writes are all in the frame: a callee's outputs `W` apart from the frame
miss them. -/
theorem wt_frame [Labels] {T : SState}
    (hT : T.mem.all (fun w ↦ w.r == 0 && decide (w.off + w.n ≤ 152)) = true)
    {W : BitVec 64 → Prop} (hW : ∀ j < 152, ¬W (stackBelow m0 144 + BitVec.ofNat 64 j))
    {vals : Nat → BitVec 64} :
    ∀ (mc : MachineData) ret r b sz j v t,
      (envS m0 mc 144 (rsE m0) vals ret).regions[r]? = some (b, sz) → j < sz →
      findWrite r j T.mem = some (v, t) → ¬W (b + BitVec.ofNat 64 j) := by
  intro mc ret r b sz j v t hb hj hf
  obtain ⟨w, hw, hr, h1, h2, -⟩ := findWrite_spec hf
  have := List.all_eq_true.mp hT w hw
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  rw [← hr, this.1] at hb
  simp only [Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq,
    Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  exact hW j (by omega)

/-- `low`'s and the `Scaled`'s bytes miss the frame. -/
theorem ls_frame (h : P m0) : ∀ j < 152, ¬(InRange (lA m0) nL (stackBelow m0 144 + BitVec.ofNat 64 j) ∨
    InRange (sA m0) nS (stackBelow m0 144 + BitVec.ofNat 64 j)) := fun j hj hq ↦
  hq.elim (frame_not_out h hj (e := (lA m0, nL)) (by simp [rsE]))
    (frame_not_out h hj (e := (sA m0, nS)) (by simp [rsE]))

/-- The state before `eq_kernel_scaled`. -/
def Rk (m0 mc : MachineData) : Prop :=
  reg mc .rdx = lA m0 ∧ reg mc .rcx = BitVec.ofNat 64 16384 ∧ reg mc .r8 = sA m0 ∧
    reg mc .rdi = pA m0 ∧ reg mc .rsi = BitVec.ofNat 64 (lowN m0) ∧
    ewsOf mc.dmem (pA m0) (lowN m0) = ewsOf m0.dmem (pA m0) (lowN m0)

/-- `eq_kernel_scaled`'s variables at `b3`. -/
def s3 (m0 : MachineData) : Ev :=
  { r6 := 1#64, r7 := BitVec.ofNat 64 (2 ^ lowN m0), lowN := BitVec.ofNat 64 (lowN m0) }

/-- At `b4`. -/
def s4 (m0 : MachineData) : Ev :=
  { r6 := 1#64, r7 := BitVec.ofNat 64 (2 ^ lowN m0), lowN := BitVec.ofNat 64 (lowN m0),
    size := BitVec.ofNat 64 (2 ^ lowN m0) }

theorem pow_lowN : 2 ^ lowN m0 ≤ 16384 :=
  Nat.pow_le_pow_right (by decide) lowN_le

theorem lowW_length : (lowW m0).toList.length = 2 ^ lowN m0 := by
  rw [Array.length_toList, eqKernelScaled_size]
  simp [ewsOf]

theorem shl32_4 : ∀ x ≤ 14, BinOp.apply .shl .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 x))
    (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * x) := by
  intro x hx
  interval_cases x <;> rfl

theorem sub_nat {a b : Nat} (h : b ≤ a) (ha : a < 2 ^ 64) :
    BinOp.apply .sub .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a - b) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    show Width.W64.bits = 64 from rfl, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : a - b < 2 ^ 64)]
  omega

variable [Host] {k : Nat}

/-- **From the entry to the loop**: `Goal`, or the invariant before block `0`. -/
theorem start5 (hp : Placed code k) (h : P m0)
    (hks : Spec (Labels.label NativeRustcVmX64.Vm.FieldEqKernelScaled.entryLabel)
      EqKernelScaledPre EqKernelScaledPost) :
    Eventually (step1 Host.exe) (fun st ↦ Goal m0 st ∨ (pN m0 < 64 ∧
      At m0 144 NE k b5Offset (rsE m0) wr t5 (vv m0 (s5 m0 0 (0, programHeader)))
        (I5 m0 0 (0, programHeader)) st)) ⟨m0, Host.addrOf (k + b0Offset)⟩ := by
  have hL := lay h
  -- the entry, then its aliases
  have hA0 : At m0 144 NE k b0Offset (rsE m0) wr tE0 (vv m0 {}) (fun m ↦ m = m0)
      ⟨m0, Host.addrOf (k + b0Offset)⟩ :=
    ⟨rfl, start rfl fun ret ↦ ⟨((Field.frame_rsp 144 0).trans (BitVec.add_zero _)).symm,
      rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩, rfl⟩
  have hA := hA0.relay sw_tE0_tE rfl (fun _ _ ↦ al_ok) (fun _ h ↦ h)
  -- `b0`: `|point| < 64`
  refine (jcond hp hL b0_in_code (by simp [b0]) b0_next
    (by exact hp.label NativeRustcVmX64.Vm.ProgramEvaluate.label_1_at) f_b0
    (vals' := vv m0 {}) (I' := fun _ ↦ True) (b := decide ¬(pN m0 < 64))
    (fun _ _ _ ↦ ?_) (fun _ _ hI _ ↦ by subst hI; wl) rfl rfl rfl (fun _ _ ↦ al_ok) rfl
    (fun _ _ _ _ _ ↦ trivial) hA).bind fun st1 h1 ↦ ?_
  · simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, envS_vars, vv]
    rw [r8_eq, ofNat_ult _ _ pN_lt (by decide)]
    rw [Bool.eq_iff_iff]
    simp
  by_cases h64 : pN m0 < 64
  swap
  · simp only [show (decide ¬pN m0 < 64) = true by simpa using h64, ↓reduceIte] at h1
    have h1' := h1.relay sw_t1_t12 rfl (fun _ _ ↦ al_ok) (fun _ h ↦ h)
    exact (fail12 hp h ⟨h1'.1, h1'.2.1, resE_none (fun h' ↦ h64 h'.1)⟩).mono fun _ g ↦ .inl g
  simp only [show (decide ¬pN m0 < 64) = false by simpa using h64, Bool.false_eq_true,
    ↓reduceIte] at h1
  -- `b1`: the words' count
  set w4 := wordOf m0.dmem (wA m0 + BitVec.ofNat 64 32) with hw4
  refine (jcond hp hL b1_in_code (by simp [b1]) b1_next
    (by exact hp.label NativeRustcVmX64.Vm.ProgramEvaluate.label_1_at) f_b1
    (vals' := vv m0 {}) (I' := fun _ ↦ True) (b := decide ¬(w4.toNat = 2 ^ pN m0))
    (fun _ hB _ ↦ ?_) (fun _ _ _ _ ↦ by wl) rfl rfl rfl (fun _ _ ↦ al_ok) rfl
    (fun _ _ _ _ _ ↦ trivial) h1).bind fun st2 h2 ↦ ?_
  · simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, envS_vars, vv, r8_eq,
      load2 h hB, one_shl _ h64]
    have : 2 ^ pN m0 < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) h64
    have key : (w4.toBitVec == BitVec.ofNat 64 (2 ^ pN m0)) = decide (w4.toNat = 2 ^ pN m0) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj,
        UInt64.toNat_toBitVec, BitVec.toNat_ofNat, Nat.mod_eq_of_lt this]
    rw [← hw4, key]
    simp
  by_cases hlen : w4.toNat = 2 ^ pN m0
  swap
  · simp only [show (decide ¬w4.toNat = 2 ^ pN m0) = true by simpa using hlen, ↓reduceIte] at h2
    have h2' := h2.relay sw_t2_t12 rfl (fun _ _ ↦ al_ok) (fun _ h ↦ h)
    refine (fail12 hp h ⟨h2'.1, h2'.2.1, resE_none fun h' ↦ hlen ?_⟩).mono fun _ g ↦ .inl g
    rw [← h'.2, len_eq h]
  simp only [show (decide ¬w4.toNat = 2 ^ pN m0) = false by simpa using hlen,
    Bool.false_eq_true, ↓reduceIte] at h2
  have hlen' : (prg m0).len.toNat = 2 ^ pN m0 := by rw [len_eq h]; exact hlen
  have hlow := lowN_le (m0 := m0)
  have hlp : lowN m0 ≤ pN m0 := Nat.min_le_left _ _
  have hpw := pow_lowN (m0 := m0)
  -- `b2`: `eq_kernel_scaled` into `low`
  obtain ⟨-, hwr2, hsp2, -, -⟩ := COk.spec f_b2
  obtain ⟨a_di, a_si, a_dx, a_cx, a_r8, a_ax, a_dx3⟩ := a_b2
  have hS2 : 144 + eqKernelScaledStack ≤ NE := by decide
  refine (cstepW hp (Spec.pre hks (Rk m0)) hS2 hL b2_in_code (by simp [b2]) b2_next f_b2
    (vals' := vv m0 (s3 m0)) (I' := fun m ↦ LowAt m0 m (lowW m0).toList)
    (W := fun q ↦ InRange (lA m0) nL q ∨ InRange (sA m0) nS q)
    (fun m hB _ mc hm hk hst ↦ ?_) (fun mc m' hq ↦ ?_)
    (fun q hq ↦ hq.elim (fun h' ↦ .inr ⟨3, _, rfl, rfl, h'⟩) fun h' ↦ .inr ⟨4, _, rfl, rfl, h'⟩)
    (fun _ _ _ _ ↦ by wl; exact eval_min14 pN_lt r8_eq)
    (fun _ _ _ i hi mc m' hm hq ↦ ?_) (fun _ _ _ i hi mc m' hm hq ↦ ?_)
    (wt_frame (T := t3) (W := fun q ↦ InRange (lA m0) nL q ∨ InRange (sA m0) nS q) (by decide)
      (ls_frame h)) rfl rfl rfl (fun _ _ ↦ al_ok) rfl
    (fun m mc m' hB _ _ _ hq ↦ ?_) h2).bind fun st3 h3 ↦ ?_
  · -- `eq_kernel_scaled`'s precondition
    have hsp : rspOf mc = stackBelow m0 144 := by
      show mc.regs.get64 .rsp = _
      rw [hm.regs .rsp _ hsp2]
      show stackBelow m0 144 + BitVec.ofInt 64 0 = _
      simp
    have rdi : reg mc .rdi = pA m0 := hm.regs .rdi _ a_di
    have rsi : reg mc .rsi = BitVec.ofNat 64 (lowN m0) :=
      (hm.regs .rsi _ a_si).trans (eval_min14 pN_lt r8_eq)
    have rdx : reg mc .rdx = lA m0 := hm.regs .rdx _ a_dx
    have rcx : reg mc .rcx = BitVec.ofNat 64 16384 := hm.regs .rcx _ a_cx
    have r8 : reg mc .r8 = sA m0 := (hm.regs .r8 _ a_r8).trans (load3 h hB _)
    have hs := same_block h hB hm hwr2
    have hpt : ewsOf mc.dmem (pA m0) (lowN m0) = ewsOf m0.dmem (pA m0) (lowN m0) := by
      have := point_same h hs (j := 0) (c := lowN m0) (by omega)
      simpa using this
    have hsi : (reg mc .rsi).toNat = lowN m0 := by
      rw [rsi, BitVec.toNat_ofNat]; omega
    have hcx : (reg mc .rcx).toNat = 16384 := by rw [rcx]; rfl
    have hpr : Readable m0 (pA m0) (16 * pN m0) := h.p.1
    have hpo : OffStack m0 (pA m0) (16 * pN m0) NE := h.p.2
    refine ⟨⟨hst, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rdx, rcx, r8, rdi, rsi, hpt⟩
    · rw [rdi]; unfold SliceOk; rw [hsi]
      exact slice_callee h hk hsp hS2 (readable_shrink hpr (by omega)) (offStack_shrink hpo (by omega))
    · rw [rdx]; unfold SliceOk; rw [hcx]
      exact slice_callee h hk hsp hS2 h.l.1 h.l.2
    · rw [rdi, hsi, rdx, hcx]
      exact apart_shrink (apart_shrink' (NativeRustcVm.Apart.symm h.lp) (by decide)) (by omega)
    · rw [r8]
      exact (slice_callee h hk hsp hS2 h.s.1 h.s.2).1
    · rw [r8]
      exact (slice_callee h hk hsp hS2 h.s.1 h.s.2).2
    · rw [r8, rdi, hsi]
      exact apart_shrink' h.sp (by omega)
    · rw [r8, rdx, hcx]
      exact NativeRustcVm.Apart.symm h.ls
  · -- its changes
    obtain ⟨⟨rdx, rcx, r8, -⟩, -, hso, hsv⟩ := hq
    refine ⟨fun q hq' ↦ hso q fun h' ↦ hq' ?_, hsv⟩
    rcases h' with h' | h' | h'
    · rw [rdx, rcx] at h'
      exact .inr (.inl h')
    · rw [r8] at h'
      exact .inr (.inr h')
    · exact .inl h'
  · rw [a_ax] at hi
    cases hi
    obtain ⟨⟨-, rcx, -, -, rsi, -⟩, hres, -⟩ := hq
    have hc : 2 ^ (reg mc .rsi).toNat ≤ (reg mc .rcx).toNat := by
      rw [rsi, rcx, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact hpw
    simp only [hc, ↓reduceIte] at hres
    exact hres.1
  · rw [a_dx3] at hi
    cases hi
    obtain ⟨⟨-, rcx, -, -, rsi, -⟩, hres, -⟩ := hq
    have hsi : (reg mc .rsi).toNat = lowN m0 := by rw [rsi, BitVec.toNat_ofNat]; omega
    have hc : 2 ^ (reg mc .rsi).toNat ≤ (reg mc .rcx).toNat := by
      rw [hsi, rcx, BitVec.toNat_ofNat]
      omega
    simp only [hc, ↓reduceIte] at hres
    apply BitVec.eq_of_toNat_eq
    rw [hres.2.1, hsi]
    show _ = (BitVec.ofNat 64 (2 ^ lowN m0)).toNat
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · -- `low` holds the weights
    obtain ⟨⟨rdx, rcx, -, rdi, rsi, hpt⟩, hres, -⟩ := hq
    have hsi : (reg mc .rsi).toNat = lowN m0 := by rw [rsi, BitVec.toNat_ofNat]; omega
    have hc : 2 ^ (reg mc .rsi).toNat ≤ (reg mc .rcx).toNat := by
      rw [hsi, rcx, BitVec.toNat_ofNat]
      omega
    simp only [hc, ↓reduceIte] at hres
    have := hres.2.2
    rw [rdx] at this
    unfold slice at this
    rw [rdi, hsi, hpt] at this
    exact this
  -- `b3`: its success
  have hlw : 16 * (lowW m0).toList.length ≤ nL := by
    rw [lowW_length]; show _ ≤ 16 * 16384; omega
  refine (jcond hp hL b3_in_code (by simp [b3]) b3_next
    (by exact hp.label NativeRustcVmX64.Vm.ProgramEvaluate.label_5_at) f_b3
    (vals' := vv m0 (s4 m0)) (I' := fun m ↦ LowAt m0 m (lowW m0).toList) (b := false)
    (fun _ _ _ ↦ by simp only [SBool.eval, Sym.eval, envS_vars, vv, s3]; decide)
    (fun _ _ _ _ ↦ by wl) rfl rfl rfl (fun _ _ ↦ al_ok) rfl
    (fun _ _ _ hI hm ↦ low_keep hm rfl m_b3 hlw hI) h3).bind fun st4 h4 ↦ ?_
  simp only [Bool.false_eq_true, ↓reduceIte] at h4
  -- `b4`: into the loop
  have hno : (after b4 t4).mem.all (fun w ↦ w.r != 4) = true :=
    List.all_eq_true.mpr fun w hw ↦ by
      have := List.all_eq_true.mp m_b4.1 w hw
      simp only [beq_iff_eq] at this
      simp [this]
  refine (jfall hp hL b4_in_code (by simp [b4]) b4_next f_b4
    (vals' := vv m0 (s5 m0 0 (0, programHeader))) (I' := I5 m0 0 (0, programHeader))
    (fun _ _ _ _ ↦ ?_) rfl rfl rfl (fun _ _ ↦ al_ok) rfl
    (fun _ m' _ hI hm ↦ ?_) h4).mono fun _ g ↦ .inr ⟨h64, g⟩
  · wl
    · simp only [Sym.eval, envS_vars, vv, s4, s5]
      rw [shl32_4 _ hlow]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact BitVec.add_comm _ _
    · simp only [Sym.eval, envS_vars, vv, s4, s5]
      rw [r8_eq, sub_nat hlp pN_lt]
    · simp only [Sym.eval, envS_vars, vv, s4, s5]
      rw [shl32_4 _ hlow]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact BitVec.add_comm _ _
  · refine ⟨?_, ?_, h.hdr, Nat.two_pow_pos _, resE_eq h64 hlen'⟩
    · have := region_keep hm (r := 4) rfl hno (o := 0)
        (bs := (lowW m0).toList.flatMap NativeRustcVm.ewBytes)
        (by
          have := hlw
          rw [Array.length_toList] at this
          simp [NativeRustcVm.length_ewBytes]; omega)
        (by rw [NativeRustcVm.addr_add_zero]; exact hI)
      rwa [NativeRustcVm.addr_add_zero] at this
    · have := NativeRustcVmX64.Transcript.wordAt_write hm (r := 0) (o := 40) rfl (by decide)
        (v := .lit 5) m_b4.2
      exact this

end

end NativeRustcVmX64.Program.Evaluate
