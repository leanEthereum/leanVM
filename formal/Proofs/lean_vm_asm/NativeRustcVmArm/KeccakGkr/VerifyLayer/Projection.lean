module

public import NativeRustcVmArm.KeccakGkr.VerifyLayer.Entry
public import NativeRustcVmArm.KeccakGkr.VerifyLayer.FrontSums

/-! Read the projection masks in pairs without widening any memory access. -/
namespace NativeRustcVmArm.KeccakGkr.VerifyLayer

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeVm.Model
open NativeRustcVmArm.Vm.VerifyLayer
open NativeRustcVm (EWAt WordAt)

public section

private theorem and_pow_eq_zero (n c : Nat) : n &&& 2 ^ c = 0 ↔ n.testBit c = false := by
  constructor
  · intro h
    have := congrArg (fun x ↦ x.testBit c) h
    simpa [Nat.testBit_and, Nat.testBit_two_pow] using this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hi : c = i
    · subst hi; simp [h]
    · simp [hi]

private theorem eq_apply (x y : BitVec 64) : CmpOp.apply .eq .W64 x y = decide (x.toNat = y.toNat) := by
  simp only [CmpOp.apply, Sym.low_W64]
  by_cases h : x = y
  · subst h; simp
  · have : x.toNat ≠ y.toNat := fun e ↦ h (BitVec.eq_of_toNat_eq e)
    simp [h, this]

private theorem select_limb (b : Bool) (x : EW) (limb : EW → UInt64) (h : limb 0 = 0) :
    (if (!b) = true then BitVec.ofNat 64 0 else (limb x).toBitVec) = (limb (sel b x)).toBitVec := by
  cases b
  · simp only [↓reduceIte, sel, Bool.false_eq_true, h]; rfl
  · rfl

/-- The mask's selected bit is the negation of the machine's Z flag. -/
theorem mask_test (w : UInt64) {j : Nat} (hj : j < 64) {x : BitVec 64} (hx : x.toNat = 2 ^ j) :
    CmpOp.apply .eq .W64 (BinOp.apply .and .W64 w.toBitVec x) (BitVec.ofNat 64 0) =
      !testBitW w j := by
  rw [eq_apply, NativeVm.Equiv.testBitW_eq w hj]
  simp only [BinOp.apply, Sym.low_W64, Sym.ext_W64, BitVec.toNat_and, hx, BitVec.toNat_ofNat,
    Nat.zero_mod, UInt64.toNat_toBitVec]
  cases hb : w.toNat.testBit j
  · simp [(and_pow_eq_zero _ _).mpr hb]
  · have : ¬(w.toNat &&& 2 ^ j = 0) := fun h ↦ by rw [(and_pow_eq_zero _ _).mp h] at hb; cases hb
    simp [this]

/-- The six native accumulators: even and odd lanes are XORed separately. -/
structure MaskAcc (m : MachineData) (u v : EW) : Prop where
  even0 : m.regs.getXReg .X10 = u.c0
  even1 : m.regs.getXReg .X11 = u.c1
  even2 : m.regs.getXReg .X13 = u.c2
  odd0 : m.regs.getXReg .X15 = v.c0
  odd1 : m.regs.getXReg .X12 = v.c1
  odd2 : m.regs.getXReg .X14 = v.c2

section
variable [Host] {k : Nat}

/-- The projection's two-element mask step. Only the six accumulator limbs and the
loop cursors change; the symbolic execution is over the exact 16 and 48 byte windows. -/
theorem mask_pair (hp : Placed code k) {st : MachineState} (hpc : st.pc = Host.addrOf (k + b11Offset))
    {mb wb : BitVec 64} (hwf : (Env.ofMachine st.data [(mb, 16), (wb, 48)]).WF)
    (hm : Match (Env.ofMachine st.data [(mb, 16), (wb, 48)]) pairsS st.data)
    {m₁ m₂ : UInt64} (hm₁ : WordAt st.data.dmem mb m₁) (hm₂ : WordAt st.data.dmem (mb + 8) m₂)
    {x y u v : EW} (hx : EWAt st.data.dmem wb x) (hy : EWAt st.data.dmem (wb + 24) y)
    (ha : MaskAcc st.data u v) {j : Nat} (hj : j < 64)
    (hmj : (st.data.regs.getXReg .X9).toNat = 2 ^ j) {left : Nat}
    (hleft : (st.data.regs.getXReg .X18).toNat = left) (hlo : 2 ≤ left)
    {R : MachineState → Prop}
    (cont : ∀ st', st'.data.dmem = st.data.dmem → st'.data.regs.SP = st.data.regs.SP →
      MaskAcc st'.data (u + sel (testBitW m₁ j) x) (v + sel (testBitW m₂ j) y) →
      (st'.data.regs.getXReg .X17).toBitVec = mb + 24 →
      (st'.data.regs.getXReg .X16).toBitVec = wb + 72 →
      (st'.data.regs.getXReg .X18).toNat = left - 2 →
      (∀ r ∈ ([.X8, .X9, .X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29] : List XReg),
        st'.data.regs.getXReg r = st.data.regs.getXReg r) →
      st'.pc = Host.addrOf (k + if left = 2 then b12Offset else b11Offset) →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  refine exec_at (blk hp b11_in_code (by simp [b11])) e11 hwf hpc hm fun st' hh hc ↦ ?_
  let env := Env.ofMachine st.data [(mb, 16), (wb, 48)]
  have spEq : st'.data.regs.SP = st.data.regs.SP := UInt64.toBitVec_inj.mp hh.sp
  rw [NativeRustcVm.ewAt_iff] at hx hy
  have t₁ : env.load 0 0 8 = m₁.toBitVec := load_word (env := env) (r := 0) (off := 0)
    (by show WordAt st.data.dmem (mb + BitVec.ofNat 64 0) m₁; rw [NativeRustcVm.addr_add_zero]; exact hm₁)
  have t₂ : env.load 0 8 8 = m₂.toBitVec := load_word hm₂
  have x0 : env.load 1 0 8 = x.c0.toBitVec := load_word (env := env) (r := 1) (off := 0)
    (by show WordAt st.data.dmem (wb + BitVec.ofNat 64 0) x.c0; rw [NativeRustcVm.addr_add_zero]; exact hx.1)
  have x1 : env.load 1 8 8 = x.c1.toBitVec := load_word hx.2.1
  have x2 : env.load 1 16 8 = x.c2.toBitVec := load_word hx.2.2
  have y0 : env.load 1 24 8 = y.c0.toBitVec := load_word hy.1
  have y1 : env.load 1 32 8 = y.c1.toBitVec := load_word (env := env) (r := 1) (off := 32)
    (by show WordAt st.data.dmem (wb + BitVec.ofNat 64 32) y.c1
        exact (NativeRustcVm.addr_add_add wb 24 8) ▸ hy.2.1)
  have y2 : env.load 1 40 8 = y.c2.toBitVec := load_word (env := env) (r := 1) (off := 40)
    (by show WordAt st.data.dmem (wb + BitVec.ofNat 64 40) y.c2
        exact (NativeRustcVm.addr_add_add wb 24 16) ▸ hy.2.2)
  have maskNat : (env.regs .X9).toNat = 2 ^ j := hmj
  have t1 := mask_test m₁ hj maskNat
  have t2 := mask_test m₂ hj maskNat
  have hacc : MaskAcc st'.data (u + sel (testBitW m₁ j) x) (v + sel (testBitW m₂ j) y) := by
    have q0 := hh.regs .X10 _ rfl
    have q1 := hh.regs .X11 _ rfl
    have q2 := hh.regs .X13 _ rfl
    have r0 := hh.regs .X15 _ rfl
    have r1 := hh.regs .X12 _ rfl
    have r2 := hh.regs .X14 _ rfl
    dsimp only [env] at t₁ t₂ x0 x1 x2 y0 y1 y2
    simp only [Sym.eval, SBool.eval, t₁, t₂, x0, x1, x2, y0, y1, y2] at q0 q1 q2 r0 r1 r2
    have eor (x y : BitVec 64) : BinOp.eor.apply .W64 x y = x ^^^ y := by
      simp only [BinOp.apply, Sym.low_W64]; rfl
    have hreg (r : XReg) : (Env.ofMachine st.data [(mb, 16), (wb, 48)]).regs r =
        (st.data.regs.getXReg r).toBitVec := rfl
    simp only [eor, hreg, ha.even0, ha.even1, ha.even2, ha.odd0, ha.odd1, ha.odd2] at q0 q1 q2 r0 r1 r2
    rw [show env.regs .X9 = (st.data.regs.getXReg .X9).toBitVec from rfl] at t1 t2
    rw [t1, select_limb (testBitW m₁ j) x EW.c0 rfl] at q0
    rw [t1, select_limb (testBitW m₁ j) x EW.c1 rfl] at q1
    rw [t1, select_limb (testBitW m₁ j) x EW.c2 rfl] at q2
    rw [t2, select_limb (testBitW m₂ j) y EW.c0 rfl] at r0
    rw [t2, select_limb (testBitW m₂ j) y EW.c1 rfl] at r1
    rw [t2, select_limb (testBitW m₂ j) y EW.c2 rfl] at r2
    exact ⟨UInt64.toBitVec_inj.mp q0, UInt64.toBitVec_inj.mp q1, UInt64.toBitVec_inj.mp q2,
      UInt64.toBitVec_inj.mp r0, UInt64.toBitVec_inj.mp r1, UInt64.toBitVec_inj.mp r2⟩
  have kn : (st'.data.regs.getXReg .X18).toNat = left - 2 := by
    have hh18 := hh.regs .X18 (.bin .sub .W64 (.reg .X18) (.lit 2)) rfl
    have h : ((st.data.regs.getXReg .X18).toBitVec).toNat = left := hleft
    simp only [Sym.eval, Env.ofMachine, BinOp.apply, Sym.ext_W64, Sym.low_W64] at hh18
    exact (congrArg BitVec.toNat hh18).trans (NativeRustcVm.toNat_sub_ofNat (by omega)) |>.trans (by rw [h])
  refine cont st' (hh.dmem_eq hwf rfl) spEq hacc (hh.regs .X17 (.ptr 0 24) rfl)
    (hh.regs .X16 (.ptr 1 72) rfl) kn ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact Bus.Gkr.reg_of hh rfl
  · have he : Labels.label label_8 = Host.addrOf (k + b11Offset) := hp.label (j := b11Offset) label_8_at
    have htest : CmpOp.apply .eq .W64 (st.data.regs.getXReg .X18).toBitVec (BitVec.ofNat 64 2) =
        decide (left = 2) := by
      rw [eq_apply]
      simp only [UInt64.toNat_toBitVec, hleft]
      rfl
    simp only [PcOk, SBool.eval, Sym.eval, Env.ofMachine, htest, he, Nat.add_assoc, b11_next] at hc
    by_cases hleft' : left = 2 <;> simpa [hleft'] using hc

/-- Every consecutive pair of project masks and weights is a read-only, non-overlapping input. -/
structure PairInput (m : MachineData) (rm mu : BitVec 64) (ws : Array EW) (n : Nat) : Prop where
  wf : ∀ i, i + 2 ≤ n →
    (Env.ofMachine m [(rm + BitVec.ofNat 64 (8 * i), 16), (mu + BitVec.ofNat 64 (24 * i), 48)]).WF
  mask : ∀ i < n, WordAt m.dmem (rm + BitVec.ofNat 64 (8 * i)) (rmfeProjectW.getD i 0)
  weight : ∀ i < n, EWAt m.dmem (mu + BitVec.ofNat 64 (24 * i)) (ws.getD i 0)

/-- The symbolic cursor points at the second mask and second cubic scalar in each pair. -/
private theorem pair_match {m : MachineData} {rm mu : BitVec 64}
    (hr : (m.regs.getXReg .X17).toBitVec = rm + BitVec.ofNat 64 8)
    (hv : (m.regs.getXReg .X16).toBitVec = mu + BitVec.ofNat 64 24) :
    Match (Env.ofMachine m [(rm, 16), (mu, 48)]) pairsS m := by
  refine match_init (fun _ _ ↦ rfl) ?_ rfl rfl ?_ (fun _ _ h ↦ by cases h)
    (fun _ _ h ↦ by cases h) (fun _ _ _ h ↦ by cases h) rfl
  · intro r v h
    simp only [List.lookup_cons] at h
    split at h
    · rename_i hreg
      have he := XReg.eq_of_beq hreg
      subst r
      cases h
      exact hr
    · split at h
      · rename_i hreg
        have he := XReg.eq_of_beq hreg
        subst r
        cases h
        exact hv
      · cases h
  · intro r n al h
    cases r with
    | zero => cases h; exact ⟨rm, rfl, fun h ↦ by cases h⟩
    | succ r =>
      cases r with
      | zero => cases h; exact ⟨mu, rfl, fun h ↦ by cases h⟩
      | succ r => simp at h

/-- Iterating the pinned pair block consumes all even-prefix masks, keeping the data and the
outer projection loop's registers. -/
theorem mask_pairs (hp : Placed code k) {rm mu : BitVec 64} {ws : Array EW} {n j : Nat}
    (hj : j < 47) (leftPairs : Nat) :
    ∀ {i : Nat} {st : MachineState} {u v : EW} {R : MachineState → Prop},
      i + 2 * (leftPairs + 1) = n →
      st.pc = Host.addrOf (k + b11Offset) → PairInput st.data rm mu ws n →
      (st.data.regs.getXReg .X17).toBitVec = rm + BitVec.ofNat 64 (8 * i + 8) →
      (st.data.regs.getXReg .X16).toBitVec = mu + BitVec.ofNat 64 (24 * i + 24) →
      (st.data.regs.getXReg .X18).toNat = 2 * (leftPairs + 1) →
      (st.data.regs.getXReg .X9).toNat = 2 ^ j → MaskAcc st.data u v →
      u + v = xs (muSel ws j) i →
      (∀ st' u' v', st'.pc = Host.addrOf (k + b12Offset) → st'.data.dmem = st.data.dmem →
        st'.data.regs.SP = st.data.regs.SP → MaskAcc st'.data u' v' → u' + v' = xs (muSel ws j) n →
        (∀ r ∈ ([.X8, .X9, .X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29] : List XReg),
          st'.data.regs.getXReg r = st.data.regs.getXReg r) →
        Eventually (step1 Host.exe) R st') → Eventually (step1 Host.exe) R st := by
  induction leftPairs with
  | zero =>
    intro i st u v R hn hpc hi hr hv hl hm ha ht cont
    have hw := hi.wf i (by omega)
    have hmatch := pair_match ((NativeRustcVm.addr_add_add rm (8 * i) 8).symm ▸ hr)
      ((NativeRustcVm.addr_add_add mu (24 * i) 24).symm ▸ hv)
    have hm₂ := hi.mask (i + 1) (by omega)
    have hx₂ := hi.weight (i + 1) (by omega)
    rw [show 8 * (i + 1) = 8 * i + 8 by omega, ← NativeRustcVm.addr_add_add] at hm₂
    rw [show 24 * (i + 1) = 24 * i + 24 by omega, ← NativeRustcVm.addr_add_add] at hx₂
    refine mask_pair hp hpc hw hmatch (hi.mask i (by omega)) hm₂ (hi.weight i (by omega)) hx₂ ha
      (show j < 64 by omega) hm hl (by native_decide) fun st' hd hsp ha' _ _ _ hrg hpc' ↦ ?_
    refine cont st' _ _ hpc' hd hsp ha' ?_ hrg
    rw [pair_acc, ht, ← hn, show i + 2 * (0 + 1) = i + 1 + 1 by omega,
      xs_succ (muSel ws j) (i + 1), xs_succ (muSel ws j) i]
    rfl
  | succ leftPairs ih =>
    intro i st u v R hn hpc hi hr hv hl hm ha ht cont
    have hw := hi.wf i (by omega)
    have hmatch := pair_match ((NativeRustcVm.addr_add_add rm (8 * i) 8).symm ▸ hr)
      ((NativeRustcVm.addr_add_add mu (24 * i) 24).symm ▸ hv)
    have hm₂ := hi.mask (i + 1) (by omega)
    have hx₂ := hi.weight (i + 1) (by omega)
    rw [show 8 * (i + 1) = 8 * i + 8 by omega, ← NativeRustcVm.addr_add_add] at hm₂
    rw [show 24 * (i + 1) = 24 * i + 24 by omega, ← NativeRustcVm.addr_add_add] at hx₂
    refine mask_pair hp hpc hw hmatch (hi.mask i (by omega)) hm₂ (hi.weight i (by omega)) hx₂ ha
      (show j < 64 by omega) hm hl (by omega) fun st' hd hsp ha' hr' hv' hl' hrg hpc' ↦ ?_
    have hnew : PairInput st'.data rm mu ws n := by
      refine ⟨fun j hj ↦ ?_, fun j hj ↦ hd.symm ▸ hi.mask j hj, fun j hj ↦ hd.symm ▸ hi.weight j hj⟩
      have hw := hi.wf j hj
      exact ⟨hw.noWrap, by simpa only [Env.ofMachine, hd] using hw.mapped, hw.disjoint⟩
    have hpc'' : st'.pc = Host.addrOf (k + b11Offset) := by
      rw [ite_eq_right (show 2 * (leftPairs + 1 + 1) ≠ 2 by omega)] at hpc'
      exact hpc'
    have hn' : 2 * (leftPairs + 1 + 1) - 2 = 2 * (leftPairs + 1) := by omega
    have hr' : (st'.data.regs.getXReg .X17).toBitVec =
        rm + BitVec.ofNat 64 (8 * (i + 2) + 8) := by
      rw [hr', show (24 : BitVec 64) = BitVec.ofNat 64 24 from rfl, NativeRustcVm.addr_add_add,
        show 8 * i + 24 = 8 * (i + 2) + 8 by omega]
    have hv' : (st'.data.regs.getXReg .X16).toBitVec =
        mu + BitVec.ofNat 64 (24 * (i + 2) + 24) := by
      rw [hv', show (72 : BitVec 64) = BitVec.ofNat 64 72 from rfl, NativeRustcVm.addr_add_add,
        show 24 * i + 72 = 24 * (i + 2) + 24 by omega]
    refine ih (i := i + 2) (by omega) hpc'' hnew hr' hv' (hl'.trans hn')
      ((congrArg UInt64.toNat (hrg .X9 (by simp))).trans hm) ha' ?_
      (fun st'' u' v' hp' hd' hsp' ha'' ht' hrg' ↦
        cont st'' u' v' hp' (hd'.trans hd) (hsp'.trans hsp) ha'' ht' (fun r hr ↦ (hrg' r hr).trans (hrg r hr)))
    rw [pair_acc, ht, show i + 2 = i + 1 + 1 by omega, xs_succ (muSel ws j) (i + 1),
      xs_succ (muSel ws j) i]
    rfl

/-- The odd prefix's last item updates the already combined accumulator. -/
theorem mask_odd (hp : Placed code k) {st : MachineState} (hpc : st.pc = Host.addrOf (k + b14Offset))
    {mb wb : BitVec 64} (hwf : (Env.ofMachine st.data [(mb, 8), (wb, 24)]).WF)
    (hm : Match (Env.ofMachine st.data [(mb, 8), (wb, 24)]) oddS st.data)
    {mask : UInt64} (hmask : WordAt st.data.dmem mb mask) {u x : EW}
    (hx : EWAt st.data.dmem wb x)
    (ha0 : st.data.regs.getXReg .X10 = u.c0)
    (ha1 : st.data.regs.getXReg .X11 = u.c1)
    (ha2 : st.data.regs.getXReg .X12 = u.c2)
    {j : Nat} (hj : j < 47) (hmj : (st.data.regs.getXReg .X9).toNat = 2 ^ j)
    (hl : st.data.regs.getXReg .X15 = 1) {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + b15Offset) →
      st'.data.dmem = st.data.dmem → st'.data.regs.SP = st.data.regs.SP →
      st'.data.regs.getXReg .X10 = (u + sel (testBitW mask j) x).c0 →
      st'.data.regs.getXReg .X11 = (u + sel (testBitW mask j) x).c1 →
      st'.data.regs.getXReg .X12 = (u + sel (testBitW mask j) x).c2 →
      (∀ r ∈ ([.X8, .X9, .X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29] : List XReg),
        st'.data.regs.getXReg r = st.data.regs.getXReg r) →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  refine exec_at (blk hp b14_in_code (by simp [b14])) e14 hwf hpc hm fun st' hh hc ↦ ?_
  let env := Env.ofMachine st.data [(mb, 8), (wb, 24)]
  have hop : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 mask.toBitVec
      (st.data.regs.getXReg .X9).toBitVec) (BitVec.ofNat 64 0) = !testBitW mask j :=
    mask_test mask (show j < 64 by omega) hmj
  rw [NativeRustcVm.ewAt_iff] at hx
  have t : env.load 0 0 8 = mask.toBitVec := load_word (env := env) (r := 0) (off := 0)
    (by show WordAt st.data.dmem (mb + BitVec.ofNat 64 0) mask; rw [NativeRustcVm.addr_add_zero]; exact hmask)
  have x0 : env.load 1 0 8 = x.c0.toBitVec := load_word (env := env) (r := 1) (off := 0)
    (by show WordAt st.data.dmem (wb + BitVec.ofNat 64 0) x.c0; rw [NativeRustcVm.addr_add_zero]; exact hx.1)
  have x1 : env.load 1 8 8 = x.c1.toBitVec := load_word hx.2.1
  have x2 : env.load 1 16 8 = x.c2.toBitVec := load_word hx.2.2
  have q0 := hh.regs .X10 _ rfl
  have q1 := hh.regs .X11 _ rfl
  have q2 := hh.regs .X12 _ rfl
  dsimp only [env] at t x0 x1 x2
  simp only [Sym.eval, SBool.eval, t, x0, x1, x2] at q0 q1 q2
  have eor (x y : BitVec 64) : BinOp.eor.apply .W64 x y = x ^^^ y := by
    simp only [BinOp.apply, Sym.low_W64]; rfl
  have hreg (r : XReg) : (Env.ofMachine st.data [(mb, 8), (wb, 24)]).regs r =
      (st.data.regs.getXReg r).toBitVec := rfl
  simp only [eor, hreg, ha0, ha1, ha2, hop] at q0 q1 q2
  rw [select_limb (testBitW mask j) x EW.c0 rfl] at q0
  rw [select_limb (testBitW mask j) x EW.c1 rfl] at q1
  rw [select_limb (testBitW mask j) x EW.c2 rfl] at q2
  refine cont st' ?_ (hh.dmem_eq hwf rfl) (UInt64.toBitVec_inj.mp hh.sp)
    (UInt64.toBitVec_inj.mp q0) (UInt64.toBitVec_inj.mp q1) (UInt64.toBitVec_inj.mp q2) ?_
  · have hc' := (branch_at hc).2 (by simp only [Sym.eval, SBool.eval, Env.ofMachine, hl]; native_decide)
    simpa only [Nat.add_assoc, b14_next] using hc'
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact Bus.Gkr.reg_of hh rfl

end
end
end NativeRustcVmArm.KeccakGkr.VerifyLayer
