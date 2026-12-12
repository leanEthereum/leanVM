module

public import NativeRustcVmArm.Field.EqKernelScaled.Steps
public import NativeRustcVmArm.Field.LinSound

/-!
# `eq_kernel_scaled` on AArch64: the levels past the ninth

rustc unrolled the levels `9`..`13` (`ℓ = 8 + t`, `t = 1..5`) one after another, each a block
calling `Scaled::fill` with coordinate `ℓ`, two checks of `|out|` against the pair count `2^ℓ`
(never failing: `2^|point| ≤ |out|`), the set-up, the pairs and the test `ℓ + 1 = |point|`. `Lv t`:
the state at level `t`'s first block; `level_t`: from it, the last level done at `label_5`
(`Fin`), or level `t + 1`'s first block.
-/

namespace NativeRustcVmArm.Field.EqKernelScaled

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Arrays
  NativeRustcVmArm.Vm.FieldEqKernelScaled
open NativeRustcVm (ewsOf ewOf EWsAt EWAt WordAt)

@[expose] public section

/-- **At level `t`'s first block** (`t ≥ 1`). -/
structure Lv (m0 : MachineData) (t : Nat) (s : MachineData) : Prop where
  body : BK m0 s
  lt : 8 + t < np m0
  x19 : s.regs.X19.toBitVec = BitVec.ofNat 64 (2 ^ np m0)
  x20 : s.regs.X20.toBitVec = sc m0
  x21 : s.regs.X21.toBitVec = out m0
  x22 : s.regs.X22 = m0.regs.X3
  x23 : s.regs.X23.toBitVec = BitVec.ofNat 64 (16 * np m0)
  x24 : s.regs.X24.toBitVec = BitVec.ofNat 64 256
  x25 : s.regs.X25.toBitVec = pt m0 + BitVec.ofNat 64 128
  x26 : s.regs.X26.toBitVec = BitVec.ofNat 64 128
  w8 : WordAt s.dmem (fb m0 + BitVec.ofNat 64 8) 4096
  w0 : 2 ≤ t → WordAt s.dmem (fb m0 + BitVec.ofNat 64 0) 8192
  ker : EWsAt s.dmem (out m0) (KS m0 (8 + t)).toList

/-- **The last level done.** -/
structure Fin (m0 : MachineData) (s : MachineData) : Prop where
  body : BK m0 s
  x19 : s.regs.X19.toBitVec = BitVec.ofNat 64 (2 ^ np m0)
  ker : EWsAt s.dmem (out m0) (KS m0 (np m0)).toList

end

public section

/-! ## Values -/

theorem ubfm_shl (x : BitVec 64) {immr imms : Nat} (h : imms + 1 = immr) (h64 : immr < 64) :
    UnOp.apply (.ubfm immr imms) .W64 x = x <<< (64 - immr) :=
  NativeRustcVmArm.Field.Lin.ubfm_lsl x h h64

theorem shl256 (k : Nat) (hk : k ≤ 9) :
    BitVec.ofNat 64 256 <<< k = BitVec.ofNat 64 (256 * 2 ^ k) := by
  interval_cases k <;> decide

theorem load_frame [Labels] {m0 st : MachineData} {o : Nat} {w : UInt64}
    (h : WordAt st.dmem (fb m0 + BitVec.ofNat 64 o) w) :
    (Sym.load 0 o 8).eval (fE m0 st) = w.toBitVec := by
  show (fE m0 st).load 0 o 8 = _
  rw [load8_eq]
  exact congrArg UInt64.toBitVec (NativeRustcVm.wordOf_of_wordAt h)

theorem ult_false {x : BitVec 64} {n : Nat} (hn : n < 2 ^ 64) (h : n ≤ x.toNat) :
    CmpOp.apply .ult .W64 x (BitVec.ofNat 64 n) = false := by
  simp only [CmpOp.apply, low_W64]
  rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  omega

/-- `min(len - N, N)` as rustc computes it, when `2N ≤ len`. -/
theorem count_eval {x : BitVec 64} {n : Nat} (hn : 2 * n < 2 ^ 64) (h : 2 * n ≤ x.toNat) :
    (if CmpOp.apply .ult .W64 (x - BitVec.ofNat 64 n) (BitVec.ofNat 64 n) = true then
      x - BitVec.ofNat 64 n else BitVec.ofNat 64 n) = BitVec.ofNat 64 n := by
  have e : (x - BitVec.ofNat 64 n).toNat = x.toNat - n := toNat_sub_ofNat (by omega)
  have : CmpOp.apply .ult .W64 (x - BitVec.ofNat 64 n) (BitVec.ofNat 64 n) = false :=
    ult_false (by omega) (by rw [e]; omega)
  rw [this]
  rfl

theorem eq_false_of_ne {x y : BitVec 64} (h : x ≠ y) : CmpOp.apply .eq .W64 x y = false := by
  simp only [CmpOp.apply, low_W64, beq_eq_false_iff_ne, ne_eq]
  exact h

theorem ofNat_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun e ↦ h (by
  have := congrArg BitVec.toNat e
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this)

theorem eq_apply (x y : BitVec 64) : CmpOp.apply .eq .W64 x y = (x == y) := by
  simp only [CmpOp.apply, low_W64]

theorem sub_apply (x y : BitVec 64) : BinOp.apply .sub .W64 x y = x - y := by
  simp only [BinOp.apply, low_W64, ext_W64]

theorem add_apply (x y : BitVec 64) : BinOp.apply .add .W64 x y = x + y := by
  simp only [BinOp.apply, low_W64, ext_W64]

theorem ite_apply [Labels] (c : SBool) (a b : Sym) (E : Env) :
    (Sym.ite c a b).eval E = if c.eval E = true then a.eval E else b.eval E := rfl

theorem en_cond {n t : Nat} (hn : n ≤ 14) (ht : 8 + t < n) :
    (BitVec.ofNat 64 128 + BitVec.ofNat 64 (16 * (t + 1)) == BitVec.ofNat 64 (16 * n)) =
      decide (9 + t = n) := by
  rw [← BitVec.ofNat_add, ofNat_beq (by omega) (by omega)]
  simp only [decide_eq_decide]
  omega


theorem keep_reg [Labels] {st m : MachineData} {rs : List (BitVec 64 × Nat)} {S : SState} {r : XReg}
    (hm : Match (Env.ofMachine st rs) S m) (h : S.reg r = some (.reg r)) :
    m.regs.getXReg r = st.regs.getXReg r :=
  UInt64.toBitVec_inj.mp (hm.regs r _ h)

theorem ofInt_neg16 (a : BitVec 64) (x : Nat) (hx : 16 ≤ x) :
    a + BitVec.ofNat 64 x + BitVec.ofInt 64 (-16) = a + BitVec.ofNat 64 (x - 16) := by
  rw [show BitVec.ofInt 64 (-16) = BitVec.ofNat 64 (2 ^ 64 - 16) from rfl, NativeRustcVm.addr_add]
  refine congrArg (a + ·) ?_
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  rw [show x + (2 ^ 64 - 16) = (x - 16) + 2 ^ 64 by omega, Nat.add_mod_right]

theorem ofInt_negc (a : BitVec 64) (x c : Nat) (i : Int)
    (h : BitVec.ofInt 64 i = BitVec.ofNat 64 (2 ^ 64 - c)) (hc : c ≤ x) (hc64 : c ≤ 2 ^ 64) :
    a + BitVec.ofNat 64 x + BitVec.ofInt 64 i = a + BitVec.ofNat 64 (x - c) := by
  rw [h, NativeRustcVm.addr_add]
  refine congrArg (a + ·) ?_
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  rw [show x + (2 ^ 64 - c) = (x - c) + 2 ^ 64 by omega, Nat.add_mod_right]

/-- Words of the frame kept outside `[lo, hi)`. -/
theorem word_keep [Labels] {m0 st m : MachineData} (hn : Nums m0) {S : SState}
    (hm : Match (fE m0 st) S m) (hwf : (fE m0 st).WF) {lo hi : Nat}
    (hw : ∀ w ∈ S.mem, w.r = 0 ∧ lo ≤ w.off ∧ w.off + w.n ≤ hi) {o : Nat} (ho : o + 8 ≤ lo ∨ hi ≤ o)
    (ho' : o + 8 ≤ 112) {w : UInt64} (h : WordAt st.dmem (fb m0 + BitVec.ofNat 64 o) w) :
    WordAt m.dmem (fb m0 + BitVec.ofNat 64 o) w := fun i hi' ↦ by
  rw [NativeRustcVm.length_wordBytes] at hi'
  rw [frame_keep hm hwf hw (by rw [NativeRustcVm.addr_add, fb_toNat_add hn (by omega)]; omega)]
  exact h i (by rw [NativeRustcVm.length_wordBytes]; exact hi')

/-- A word the frame's write leaves. -/
theorem word_write [Labels] {m0 st m : MachineData} {S : SState} (hm : Match (fE m0 st) S m)
    {o : Nat} (ho : o + 8 ≤ 112) {v : Sym} (hw : ∀ i < 8, findWrite 0 (o + i) S.mem = some (v, i)) :
    WordAt m.dmem (fb m0 + BitVec.ofNat 64 o) (UInt64.ofBitVec (v.eval (fE m0 st))) := by
  have := hm.bytesAt_write (r := 0) rfl ho hw
  rw [show v.eval (fE m0 st) = (UInt64.ofBitVec (v.eval (fE m0 st))).toBitVec from rfl,
    byteOf_wordBytes] at this
  exact this

/-- The kernel and the `Scaled`, kept where memory changed only in the frame's first 16 bytes. -/
theorem out_keep {m0 st st' : MachineData} (hn : Nums m0) {xs : List EW} (hx : 16 * xs.length ≤ 16 * len m0)
    (h : ∀ p, ¬((fb m0).toNat ≤ p.toNat ∧ p.toNat < (fb m0).toNat + 16) →
      st'.dmem.get? p = st.dmem.get? p)
    (he : EWsAt st.dmem (out m0) xs) : EWsAt st'.dmem (out m0) xs :=
  ewsAt_congr' he fun j hj ↦ h _ (by
    have := m0.regs.SP.toNat_lt
    have := hn.ow; have := hn.os; have := hn.fbv; have := hn.sp
    rw [toNat_add_ofNat _ _ (by omega)]; omega)

theorem scl_keep {m0 st st' : MachineData} (hn : Nums m0) {s : Scaled}
    (h : ∀ p, ¬((fb m0).toNat ≤ p.toNat ∧ p.toNat < (fb m0).toNat + 16) →
      st'.dmem.get? p = st.dmem.get? p)
    (he : NativeRustcVm.Field.ScaledAt st.dmem (sc m0) s) :
    NativeRustcVm.Field.ScaledAt st'.dmem (sc m0) s :=
  scaledAt_congr he fun j hj ↦ h _ (by
    have := m0.regs.SP.toNat_lt
    have := hn.cw; have := hn.cs; have := hn.fbv; have := hn.sp
    rw [toNat_add_ofNat _ _ (by omega)]; omega)

theorem ker_fill {m0 st st' : MachineData} (hn : Nums m0) {xs : List EW}
    (hx : 16 * xs.length ≤ 16 * len m0)
    (h : ∀ p, ¬InRange (sc m0) 22528 p →
      ¬(m0.regs.SP.toNat - 816 ≤ p.toNat ∧ p.toNat < (fb m0).toNat) → st'.dmem.get? p = st.dmem.get? p)
    (he : EWsAt st.dmem (out m0) xs) : EWsAt st'.dmem (out m0) xs :=
  ewsAt_congr' he fun j hj ↦ by
    have := m0.regs.SP.toNat_lt
    have := hn.ow; have := hn.os; have := hn.fbv; have := hn.sp; have := hn.co; have := hn.cw
    have e := toNat_add_ofNat (out m0) j (by omega)
    refine h _ ?_ (by rw [e]; omega)
    rw [Sym.inRange_iff (by omega), e]; omega

theorem word_fill {m0 st st' : MachineData} (hn : Nums m0) {o : Nat} (ho : o + 8 ≤ 112) {w : UInt64}
    (h : ∀ p, ¬InRange (sc m0) 22528 p →
      ¬(m0.regs.SP.toNat - 816 ≤ p.toNat ∧ p.toNat < (fb m0).toNat) → st'.dmem.get? p = st.dmem.get? p)
    (he : WordAt st.dmem (fb m0 + BitVec.ofNat 64 o) w) : WordAt st'.dmem (fb m0 + BitVec.ofNat 64 o) w :=
  fun j hj ↦ by
    rw [NativeRustcVm.length_wordBytes] at hj
    have := (frame_not hn (show o + j < 112 by omega)).2
    rw [NativeRustcVm.Field.scaledBytes_val] at this
    rw [NativeRustcVm.addr_add, h _ this (by rw [fb_toNat_add hn (by omega)]; omega),
      ← NativeRustcVm.addr_add]
    exact he j (by rw [NativeRustcVm.length_wordBytes]; exact hj)

theorem word_out {m0 st st' : MachineData} (hn : Nums m0) {o : Nat} (ho : o + 8 ≤ 112) {w : UInt64}
    (h : ∀ p, ¬InRange (out m0) (16 * len m0) p → st'.dmem.get? p = st.dmem.get? p)
    (he : WordAt st.dmem (fb m0 + BitVec.ofNat 64 o) w) : WordAt st'.dmem (fb m0 + BitVec.ofNat 64 o) w :=
  fun j hj ↦ by
    rw [NativeRustcVm.length_wordBytes] at hj
    rw [NativeRustcVm.addr_add, h _ (frame_not hn (show o + j < 112 by omega)).1,
      ← NativeRustcVm.addr_add]
    exact he j (by rw [NativeRustcVm.length_wordBytes]; exact hj)

/-! ## Level 1 (`ℓ = 9`) -/

theorem l1_exits :
    exec b15 (fS 1) = some (after b15 (fS 1), .call NativeRustcVmArm.Vm.ScaledFill.entryLabel) ∧
    exec b16 midS = some (after b16 midS, .cond (.cmp .ult .W64 (.reg .X22) (.reg .X27)) label_7) ∧
    exec b17 midS = some (after b17 midS, .cond (.cmp .eq .W64 (.ite (.cmp .ult .W64 (.reg .X8)
      (.reg .X27)) (.reg .X8) (.reg .X27)) (.lit 0)) label_16) ∧
    exec b18 midS = some (after b18 midS, .fall) ∧
    exec b19 (hdS .X28) = some (after b19 (hdS .X28), .call NativeRustcVmArm.Vm.ScaledMul.entryLabel) ∧
    exec b20 (tlS .X28 .X27) = some (after b20 (tlS .X28 .X27),
      .cond (.not (.cmp .eq .W64 (.reg .X29) (.lit 1))) label_15) ∧
    exec b21 midS = some (after b21 midS, .cond (.cmp .eq .W64 (.bin .add .W64 (.reg .X26) (.lit 32))
      (.reg .X23)) label_5) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [after_eq run_b15, run_b15]
  · rw [after_eq run_b16, run_b16]
  · rw [after_eq run_b17, run_b17]
  · rw [after_eq run_b18, run_b18]
  · rw [after_eq run_b19, run_b19]
  · rw [after_eq run_b20, run_b20]
  · rw [after_eq run_b21, run_b21]

theorem l1_facts :
    (after b15 (fS 1)).reg .X0 = some (.reg .X20) ∧ (after b15 (fS 1)).reg .X1 = some (.load 1 0 8) ∧
    (after b15 (fS 1)).reg .X2 = some (.load 1 8 8) ∧ (after b15 (fS 1)).mem = [] ∧
    (after b15 (fS 1)).sp = .ptr 0 0 ∧
    (after b15 (fS 1)).reg .X27 = some (.un (.ubfm 63 62) .W64 (.reg .X24)) ∧
    (after b15 (fS 1)).reg .X25 = some (.ptr 1 (-16)) ∧
    (∀ r ∈ calleeRegs, r ≠ .X25 → r ≠ .X27 → (after b15 (fS 1)).reg r = some (.reg r)) ∧
    (after b16 midS).mem = [] ∧ (after b16 midS).sp = .ptr 0 0 ∧
    (after b16 midS).reg .X8 = some (.bin .sub .W64 (.reg .X22) (.reg .X27)) ∧
    (∀ r ∈ calleeRegs, (after b16 midS).reg r = some (.reg r)) ∧
    (∀ w ∈ (after b17 midS).mem, w.r = 0 ∧ 0 ≤ w.off ∧ w.off + w.n ≤ 8) ∧
    (∀ i < 8, findWrite 0 (0 + i) (after b17 midS).mem =
      some (.un (.ubfm 59 58) .W64 (.reg .X24), i)) ∧
    (after b17 midS).sp = .ptr 0 0 ∧
    (after b17 midS).reg .X29 = some (.ite (.cmp .ult .W64 (.reg .X8) (.reg .X27)) (.reg .X8)
      (.reg .X27)) ∧
    (∀ r ∈ calleeRegs, r ≠ .X29 → (after b17 midS).reg r = some (.reg r)) ∧
    (after b18 midS).mem = [] ∧ (after b18 midS).sp = .ptr 0 0 ∧
    (after b18 midS).reg .X28 = some (.bin .add .W64 (.reg .X21) (.lit 8)) ∧
    (after b18 midS).reg .X27 = some (.bin .add .W64 (.bin .add .W64 (.reg .X21) (.lit 8))
      (.load 0 0 8)) ∧
    (∀ r ∈ calleeRegs, r ≠ .X28 → r ≠ .X27 → (after b18 midS).reg r = some (.reg r)) ∧
    (after b21 midS).mem = [] ∧ (after b21 midS).sp = .ptr 0 0 ∧
    (∀ r ∈ calleeRegs, (after b21 midS).reg r = some (.reg r)) := by
  decide +kernel

end

/-! ## Level 2 (`ℓ = 10`) -/

theorem l2_exits :
    exec b22 (fS 2) = some (after b22 (fS 2), .call NativeRustcVmArm.Vm.ScaledFill.entryLabel) ∧
    exec b23 midS = some (after b23 midS, .cond (.cmp .ult .W64 (.reg .X22) (.reg .X27)) label_7) ∧
    exec b24 midS = some (after b24 midS, .cond (.cmp .eq .W64 (.ite (.cmp .ult .W64 (.reg .X8)
      (.reg .X27)) (.reg .X8) (.reg .X27)) (.lit 0)) label_21) ∧
    exec b25 midS = some (after b25 midS, .fall) ∧
    exec b26 (hdS .X28) = some (after b26 (hdS .X28), .call NativeRustcVmArm.Vm.ScaledMul.entryLabel) ∧
    exec b27 (tlS .X28 .X27) = some (after b27 (tlS .X28 .X27),
      .cond (.not (.cmp .eq .W64 (.reg .X29) (.lit 1))) label_20) ∧
    exec b28 midS = some (after b28 midS, .cond (.cmp .eq .W64 (.bin .add .W64 (.reg .X26) (.lit 48))
      (.reg .X23)) label_5) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [after_eq run_b22, run_b22]
  · rw [after_eq run_b23, run_b23]
  · rw [after_eq run_b24, run_b24]
  · rw [after_eq run_b25, run_b25]
  · rw [after_eq run_b26, run_b26]
  · rw [after_eq run_b27, run_b27]
  · rw [after_eq run_b28, run_b28]

theorem l2_facts :
    (after b22 (fS 2)).reg .X0 = some (.reg .X20) ∧ (after b22 (fS 2)).reg .X1 = some (.load 1 0 8) ∧
    (after b22 (fS 2)).reg .X2 = some (.load 1 8 8) ∧ (after b22 (fS 2)).mem = [] ∧
    (after b22 (fS 2)).sp = .ptr 0 0 ∧
    (after b22 (fS 2)).reg .X27 = some (.un (.ubfm 62 61) .W64 (.reg .X24)) ∧
    (after b22 (fS 2)).reg .X25 = some (.ptr 1 (-32)) ∧
    (∀ r ∈ calleeRegs, r ≠ .X25 → r ≠ .X27 → (after b22 (fS 2)).reg r = some (.reg r)) ∧
    (after b23 midS).mem = [] ∧ (after b23 midS).sp = .ptr 0 0 ∧
    (after b23 midS).reg .X8 = some (.bin .sub .W64 (.reg .X22) (.reg .X27)) ∧
    (∀ r ∈ calleeRegs, (after b23 midS).reg r = some (.reg r)) ∧
    (after b24 midS).mem = [] ∧ (after b24 midS).sp = .ptr 0 0 ∧
    (after b24 midS).reg .X29 = some (.ite (.cmp .ult .W64 (.reg .X8) (.reg .X27)) (.reg .X8)
      (.reg .X27)) ∧
    (∀ r ∈ calleeRegs, r ≠ .X29 → (after b24 midS).reg r = some (.reg r)) ∧
    (after b25 midS).mem = [] ∧ (after b25 midS).sp = .ptr 0 0 ∧
    (after b25 midS).reg .X28 = some (.bin .add .W64 (.reg .X21) (.lit 8)) ∧
    (after b25 midS).reg .X27 = some (.bin .add .W64 (.bin .add .W64 (.reg .X21) (.lit 8))
      (.un (.ubfm 58 57) .W64 (.reg .X24))) ∧
    (∀ r ∈ calleeRegs, r ≠ .X28 → r ≠ .X27 → (after b25 midS).reg r = some (.reg r)) ∧
    (after b28 midS).mem = [] ∧ (after b28 midS).sp = .ptr 0 0 ∧
    (∀ r ∈ calleeRegs, (after b28 midS).reg r = some (.reg r)) := by
  decide +kernel

/-! ## Level 3 (`ℓ = 11`) -/

theorem l3_exits :
    exec b29 (fS 3) = some (after b29 (fS 3), .call NativeRustcVmArm.Vm.ScaledFill.entryLabel) ∧
    exec b30 midS = some (after b30 midS, .cond (.cmp .ult .W64 (.reg .X22) (.reg .X27)) label_7) ∧
    exec b31 midS = some (after b31 midS, .cond (.cmp .eq .W64 (.ite (.cmp .ult .W64 (.reg .X8)
      (.reg .X27)) (.reg .X8) (.reg .X27)) (.lit 0)) label_26) ∧
    exec b32 midS = some (after b32 midS, .fall) ∧
    exec b33 (hdS .X28) = some (after b33 (hdS .X28), .call NativeRustcVmArm.Vm.ScaledMul.entryLabel) ∧
    exec b34 (tlS .X28 .X27) = some (after b34 (tlS .X28 .X27),
      .cond (.not (.cmp .eq .W64 (.reg .X29) (.lit 1))) label_25) ∧
    exec b35 midS = some (after b35 midS, .cond (.cmp .eq .W64 (.bin .add .W64 (.reg .X26) (.lit 64))
      (.reg .X23)) label_5) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [after_eq run_b29, run_b29]
  · rw [after_eq run_b30, run_b30]
  · rw [after_eq run_b31, run_b31]
  · rw [after_eq run_b32, run_b32]
  · rw [after_eq run_b33, run_b33]
  · rw [after_eq run_b34, run_b34]
  · rw [after_eq run_b35, run_b35]

theorem l3_facts :
    (after b29 (fS 3)).reg .X0 = some (.reg .X20) ∧ (after b29 (fS 3)).reg .X1 = some (.load 1 0 8) ∧
    (after b29 (fS 3)).reg .X2 = some (.load 1 8 8) ∧ (after b29 (fS 3)).mem = [] ∧
    (after b29 (fS 3)).sp = .ptr 0 0 ∧
    (after b29 (fS 3)).reg .X27 = some (.un (.ubfm 61 60) .W64 (.reg .X24)) ∧
    (after b29 (fS 3)).reg .X25 = some (.ptr 1 (-48)) ∧
    (∀ r ∈ calleeRegs, r ≠ .X25 → r ≠ .X27 → (after b29 (fS 3)).reg r = some (.reg r)) ∧
    (after b30 midS).mem = [] ∧ (after b30 midS).sp = .ptr 0 0 ∧
    (after b30 midS).reg .X8 = some (.bin .sub .W64 (.reg .X22) (.reg .X27)) ∧
    (∀ r ∈ calleeRegs, (after b30 midS).reg r = some (.reg r)) ∧
    (after b31 midS).mem = [] ∧ (after b31 midS).sp = .ptr 0 0 ∧
    (after b31 midS).reg .X29 = some (.ite (.cmp .ult .W64 (.reg .X8) (.reg .X27)) (.reg .X8)
      (.reg .X27)) ∧
    (∀ r ∈ calleeRegs, r ≠ .X29 → (after b31 midS).reg r = some (.reg r)) ∧
    (after b32 midS).mem = [] ∧ (after b32 midS).sp = .ptr 0 0 ∧
    (after b32 midS).reg .X28 = some (.bin .add .W64 (.reg .X21) (.lit 8)) ∧
    (after b32 midS).reg .X27 = some (.bin .add .W64 (.bin .add .W64 (.reg .X21) (.lit 8))
      (.un (.ubfm 57 56) .W64 (.reg .X24))) ∧
    (∀ r ∈ calleeRegs, r ≠ .X28 → r ≠ .X27 → (after b32 midS).reg r = some (.reg r)) ∧
    (after b35 midS).mem = [] ∧ (after b35 midS).sp = .ptr 0 0 ∧
    (∀ r ∈ calleeRegs, (after b35 midS).reg r = some (.reg r)) := by
  decide +kernel

/-! ## Level 4 (`ℓ = 12`) -/

theorem l4_exits :
    exec b36 (fS 4) = some (after b36 (fS 4), .call NativeRustcVmArm.Vm.ScaledFill.entryLabel) ∧
    exec b37 midS = some (after b37 midS, .cond (.cmp .ult .W64 (.reg .X22) (.load 0 8 8)) label_7) ∧
    exec b38 midS = some (after b38 midS, .cond (.cmp .eq .W64 (.ite (.cmp .ult .W64 (.reg .X8)
      (.reg .X9)) (.reg .X8) (.reg .X9)) (.lit 0)) label_31) ∧
    exec b39 midS = some (after b39 midS, .fall) ∧
    exec b40 (hdS .X28) = some (after b40 (hdS .X28), .call NativeRustcVmArm.Vm.ScaledMul.entryLabel) ∧
    exec b41 (tlS .X28 .X29) = some (after b41 (tlS .X28 .X29),
      .cond (.not (.cmp .eq .W64 (.reg .X27) (.lit 1))) label_30) ∧
    exec b42 midS = some (after b42 midS, .cond (.cmp .eq .W64 (.bin .add .W64 (.reg .X26) (.lit 80)) (.reg .X23)) label_5) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [after_eq run_b36, run_b36]
  · rw [after_eq run_b37, run_b37]
  · rw [after_eq run_b38, run_b38]
  · rw [after_eq run_b39, run_b39]
  · rw [after_eq run_b40, run_b40]
  · rw [after_eq run_b41, run_b41]
  · rw [after_eq run_b42, run_b42]

theorem l4_facts :
    (after b36 (fS 4)).reg .X0 = some (.reg .X20) ∧ (after b36 (fS 4)).reg .X1 = some (.load 1 0 8) ∧
    (after b36 (fS 4)).reg .X2 = some (.load 1 8 8) ∧ (after b36 (fS 4)).mem = [] ∧
    (after b36 (fS 4)).sp = .ptr 0 0 ∧
    (after b36 (fS 4)).reg .X25 = some (.ptr 1 (-64)) ∧
    (∀ r ∈ calleeRegs, r ≠ .X25 → (after b36 (fS 4)).reg r = some (.reg r)) ∧
    (after b37 midS).mem = [] ∧ (after b37 midS).sp = .ptr 0 0 ∧
    (after b37 midS).reg .X8 = some (.bin .sub .W64 (.reg .X22) (.load 0 8 8)) ∧
    (after b37 midS).reg .X9 = some (.load 0 8 8) ∧
    (∀ r ∈ calleeRegs, (after b37 midS).reg r = some (.reg r)) ∧
    (after b38 midS).mem = [] ∧ (after b38 midS).sp = .ptr 0 0 ∧
    (after b38 midS).reg .X27 = some (.ite (.cmp .ult .W64 (.reg .X8) (.reg .X9)) (.reg .X8)
      (.reg .X9)) ∧
    (∀ r ∈ calleeRegs, r ≠ .X27 → (after b38 midS).reg r = some (.reg r)) ∧
    (after b39 midS).mem = [] ∧ (after b39 midS).sp = .ptr 0 0 ∧
    (after b39 midS).reg .X28 = some (.bin .add .W64 (.reg .X21) (.lit 8)) ∧
    (after b39 midS).reg .X29 = some (.bin .add .W64 (.bin .add .W64 (.reg .X21) (.lit 8))
      (.un (.ubfm 56 55) .W64 (.reg .X24))) ∧
    (∀ r ∈ calleeRegs, r ≠ .X28 → r ≠ .X29 → (after b39 midS).reg r = some (.reg r)) ∧
    (after b42 midS).mem = [] ∧ (after b42 midS).sp = .ptr 0 0 ∧
    (∀ r ∈ calleeRegs, (after b42 midS).reg r = some (.reg r)) := by
  decide +kernel

/-! ## Level 5 (`ℓ = 13`) -/

theorem l5_exits :
    exec b43 (fS 5) = some (after b43 (fS 5), .call NativeRustcVmArm.Vm.ScaledFill.entryLabel) ∧
    exec b44 midS = some (after b44 midS, .cond (.cmp .ult .W64 (.reg .X22) (.load 0 0 8)) label_7) ∧
    exec b45 midS = some (after b45 midS, .cond (.cmp .eq .W64 (.ite (.cmp .ult .W64 (.reg .X8)
      (.reg .X9)) (.reg .X8) (.reg .X9)) (.lit 0)) label_5) ∧
    exec b46 midS = some (after b46 midS, .fall) ∧
    exec b47 (hdS .X21) = some (after b47 (hdS .X21), .call NativeRustcVmArm.Vm.ScaledMul.entryLabel) ∧
    exec b48 (tlS .X21 .X23) = some (after b48 (tlS .X21 .X23),
      .cond (.not (.cmp .eq .W64 (.reg .X22) (.lit 1))) label_35) ∧
    exec b49 midS = some (after b49 midS, .jump label_5) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [after_eq run_b43, run_b43]
  · rw [after_eq run_b44, run_b44]
  · rw [after_eq run_b45, run_b45]
  · rw [after_eq run_b46, run_b46]
  · rw [after_eq run_b47, run_b47]
  · rw [after_eq run_b48, run_b48]
  · rw [after_eq run_b49, run_b49]

theorem l5_facts :
    (after b43 (fS 5)).reg .X0 = some (.reg .X20) ∧ (after b43 (fS 5)).reg .X1 = some (.load 1 0 8) ∧
    (after b43 (fS 5)).reg .X2 = some (.load 1 8 8) ∧ (after b43 (fS 5)).mem = [] ∧
    (after b43 (fS 5)).sp = .ptr 0 0 ∧
    (after b43 (fS 5)).reg .X25 = some (.ptr 1 (-80)) ∧
    (∀ r ∈ calleeRegs, r ≠ .X25 → (after b43 (fS 5)).reg r = some (.reg r)) ∧
    (after b44 midS).mem = [] ∧ (after b44 midS).sp = .ptr 0 0 ∧
    (after b44 midS).reg .X8 = some (.bin .sub .W64 (.reg .X22) (.load 0 0 8)) ∧
    (after b44 midS).reg .X9 = some (.load 0 0 8) ∧
    (∀ r ∈ calleeRegs, (after b44 midS).reg r = some (.reg r)) ∧
    (after b45 midS).mem = [] ∧ (after b45 midS).sp = .ptr 0 0 ∧
    (after b45 midS).reg .X22 = some (.ite (.cmp .ult .W64 (.reg .X8) (.reg .X9)) (.reg .X8)
      (.reg .X9)) ∧
    (∀ r ∈ calleeRegs, r ≠ .X22 → (after b45 midS).reg r = some (.reg r)) ∧
    (after b46 midS).mem = [] ∧ (after b46 midS).sp = .ptr 0 0 ∧
    (after b46 midS).reg .X21 = some (.bin .add .W64 (.reg .X21) (.lit 8)) ∧
    (after b46 midS).reg .X23 = some (.bin .add .W64 (.bin .add .W64 (.reg .X21) (.lit 8))
      (.un (.ubfm 55 54) .W64 (.reg .X24))) ∧
    (∀ r ∈ calleeRegs, r ≠ .X21 → r ≠ .X23 → (after b46 midS).reg r = some (.reg r)) ∧
    (after b49 midS).mem = [] ∧ (after b49 midS).sp = .ptr 0 0 ∧
    (∀ r ∈ calleeRegs, (after b49 midS).reg r = some (.reg r)) := by
  decide +kernel

public section
variable [Host] {k : Nat}

theorem hbi (hp : Placed code k) {b : List Directive} {o : Nat} (hin : b.IsInfixAt code o)
    (hne : b ≠ []) : b.IsInfixAt Host.prog (k + o) := hin.trans hp.1 hne

/-- **Level 1** (`ℓ = 9`). -/
theorem level1 (hp : Placed code k)
    (hfill : Spec (Labels.label NativeRustcVmArm.Vm.ScaledFill.entryLabel) ScaledFillPre
      ScaledFillPost)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.ScaledMul.entryLabel) ScaledMulPre ScaledMulPost)
    {m0 : MachineData} (hpre : EqKernelScaledPre m0) (hle : 2 ^ np m0 ≤ len m0) {s : MachineState}
    (hpc : s.pc = Host.addrOf (k + b15Offset)) (hI : Lv m0 1 s.data) :
    Eventually (step1 Host.exe) (fun s' ↦ (s'.pc = Host.addrOf (k + b6Offset) ∧ Fin m0 s'.data) ∨
      (s'.pc = Host.addrOf (k + b22Offset) ∧ Lv m0 2 s'.data)) s := by
  have hn := nums hpre
  have hS : StackOk m0 816 := hpre.1
  have hlt := hI.lt
  have h14 := hn.np14
  have h2 := pow_le_len hle (show 9 < np m0 by omega)
  have hlen64 : len m0 < 2 ^ 64 := m0.regs.X3.toNat_lt
  obtain ⟨x15, x16, x17, x18, x19, x20, x21⟩ := l1_exits
  obtain ⟨f0, f1, f2, fmem, fsp, f27, f25, fk, c1m, c1sp, c1x8, c1k, c2w, c2w0, c2sp, c2c, c2k,
    sm, ssp, sP, sQ, sk, em, esp, ek⟩ := l1_facts
  obtain ⟨-, -, hd19, ht20, -, -, -, -, -, -, -, -⟩ := loops_ok
  refine fill_step hpre hn hfill (hbi hp b15_in_code (by rw [b15]; exact List.cons_ne_nil _ _)) x15
    rfl f0 f1 f2 fmem fsp (l := 9) (by omega) hpc hI.body hI.x20 ⟨?_, trivial⟩
    fun s2 hpc2 hb2 hscl2 hreg2 hkeep2 ↦ ?_
  · show s.data.regs.X25.toBitVec = pt m0 + BitVec.ofNat 64 (16 * 9) + BitVec.ofInt 64 (-16)
    rw [hI.x25, ofInt_neg16 _ _ (by decide)]
  have r2 : ∀ r ∈ calleeRegs, r ≠ .X25 → r ≠ .X27 → s2.data.regs.getXReg r = s.data.regs.getXReg r :=
    fun r hr h1 h2 ↦ UInt64.toBitVec_inj.mp (hreg2 r _ (callee_of_mem hr) (fk r hr h1 h2))
  have r2_27 : s2.data.regs.X27.toBitVec = BitVec.ofNat 64 512 := by
    rw [show s2.data.regs.X27 = s2.data.regs.getXReg .X27 from rfl, hreg2 .X27 _ rfl f27]
    show UnOp.apply (.ubfm 63 62) .W64 (s.data.regs.getXReg .X24).toBitVec = _
    rw [ubfm_shl _ (by decide) (by decide), show s.data.regs.getXReg .X24 = s.data.regs.X24 from rfl,
      hI.x24, shl256 1 (by decide)]
    rfl
  have r2_25 : s2.data.regs.X25.toBitVec = pt m0 + BitVec.ofNat 64 128 := by
    rw [show s2.data.regs.X25 = s2.data.regs.getXReg .X25 from rfl, hreg2 .X25 _ rfl f25]
    show pt m0 + BitVec.ofNat 64 (16 * 9) + BitVec.ofInt 64 (-16) = _
    rw [ofInt_neg16 _ _ (by decide)]
  have hpc2' : s2.pc = Host.addrOf (k + b16Offset) := by rw [hpc2, Nat.add_assoc, b15_next]
  -- `b16`: `|out| < 2^9`?
  refine mid_step hn hS (hbi hp b16_in_code (by rw [b16]; exact List.cons_ne_nil _ _)) x16 c1sp
    (fun w hw ↦ by rw [c1m] at hw; cases hw) hpc2' hb2 fun s3 hm3 hpc3 hb3 hk3 ↦ ?_
  have r3 : ∀ r ∈ calleeRegs, s3.data.regs.getXReg r = s2.data.regs.getXReg r :=
    fun r hr ↦ keep_reg hm3 (c1k r hr)
  have e22 : (s2.data.regs.getXReg .X22).toBitVec = BitVec.ofNat 64 (len m0) := by
    rw [r2 .X22 (by simp [calleeRegs]) (by simp) (by simp), show s.data.regs.getXReg .X22 = s.data.regs.X22
      from rfl, hI.x22]
    apply BitVec.eq_of_toNat_eq; simp
  have hc3 : (SBool.cmp .ult .W64 (.reg .X22) (.reg .X27)).eval (fE m0 s2.data) = false := by
    show CmpOp.apply .ult .W64 (s2.data.regs.getXReg .X22).toBitVec s2.data.regs.X27.toBitVec = false
    rw [r2_27, e22]
    exact ult_false (by decide) (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen64]; omega)
  simp only [PcOk] at hpc3
  rw [hc3] at hpc3
  simp only [Bool.false_eq_true, ↓reduceIte] at hpc3
  have x8v : (s3.data.regs.getXReg .X8).toBitVec = BitVec.ofNat 64 (len m0) - BitVec.ofNat 64 512 := by
    rw [hm3.regs .X8 _ c1x8]
    show BinOp.apply .sub .W64 (s2.data.regs.getXReg .X22).toBitVec s2.data.regs.X27.toBitVec = _
    rw [sub_apply, e22, r2_27]
  -- `b17`: the count, `[sp] = 2^9 · 16`
  refine mid_step hn hS (hbi hp b17_in_code (by rw [b17]; exact List.cons_ne_nil _ _)) x17 c2sp
    (fun w hw ↦ by have := c2w w hw; omega) (by rw [hpc3, Nat.add_assoc, b16_next]) hb3
    fun s4 hm4 hpc4 hb4 hk4 ↦ ?_
  have r4 : ∀ r ∈ calleeRegs, r ≠ .X29 → s4.data.regs.getXReg r = s3.data.regs.getXReg r :=
    fun r hr h ↦ keep_reg hm4 (c2k r hr h)
  have e27_3 : s3.data.regs.X27.toBitVec = BitVec.ofNat 64 512 := by
    rw [show s3.data.regs.X27 = s3.data.regs.getXReg .X27 from rfl, r3 .X27 (by simp [calleeRegs])]; exact r2_27
  have hite : (Sym.ite (.cmp .ult .W64 (.reg .X8) (.reg .X27)) (.reg .X8) (.reg .X27)).eval
      (fE m0 s3.data) = BitVec.ofNat 64 512 := by
    rw [ite_apply]
    show (if CmpOp.apply .ult .W64 (s3.data.regs.getXReg .X8).toBitVec s3.data.regs.X27.toBitVec = true
      then (s3.data.regs.getXReg .X8).toBitVec else s3.data.regs.X27.toBitVec) = _
    rw [x8v, e27_3]
    exact count_eval (by decide) (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen64]; omega)
  have hc4 : (SBool.cmp .eq .W64 (.ite (.cmp .ult .W64 (.reg .X8) (.reg .X27)) (.reg .X8) (.reg .X27))
      (.lit 0)).eval (fE m0 s3.data) = false := by
    show CmpOp.apply .eq .W64 ((Sym.ite (.cmp .ult .W64 (.reg .X8) (.reg .X27)) (.reg .X8)
      (.reg .X27)).eval (fE m0 s3.data)) (BitVec.ofNat 64 0) = false
    rw [hite]
    exact eq_false_of_ne (ofNat_ne (by decide) (by decide) (by decide))
  simp only [PcOk] at hpc4
  rw [hc4] at hpc4
  simp only [Bool.false_eq_true, ↓reduceIte] at hpc4
  have x29v : (s4.data.regs.getXReg .X29).toBitVec = BitVec.ofNat 64 (2 ^ 9) := by
    rw [hm4.regs .X29 _ c2c, hite]
    rfl
  have w0v : WordAt s4.data.dmem (fb m0 + BitVec.ofNat 64 0) 8192 := by
    have a := word_write hm4 (by decide) c2w0
    have e : (Sym.un (.ubfm 59 58) .W64 (.reg .X24)).eval (fE m0 s3.data) = BitVec.ofNat 64 8192 := by
      show UnOp.apply (.ubfm 59 58) .W64 (s3.data.regs.getXReg .X24).toBitVec = _
      rw [ubfm_shl _ (by decide) (by decide), r3 .X24 (by simp [calleeRegs]), r2 .X24 (by simp [calleeRegs]) (by decide)
        (by decide), show s.data.regs.getXReg .X24 = s.data.regs.X24 from rfl, hI.x24,
        shl256 5 (by decide)]
      rfl
    rw [e] at a
    exact a
  have hwf3 := fE_wf hS hb3.kept
  have w8v : WordAt s4.data.dmem (fb m0 + BitVec.ofNat 64 8) 4096 :=
    word_keep hn hm4 hwf3 (lo := 0) (hi := 8) (fun w hw ↦ c2w w hw) (Or.inr le_rfl) (by decide)
      (fun j hj ↦ by
        rw [NativeRustcVm.length_wordBytes] at hj
        rw [hm3.dmem_eq (fE_wf hS hb2.kept) c1m]
        exact word_fill hn (by decide) hkeep2 hI.w8 j (by rw [NativeRustcVm.length_wordBytes]; exact hj))
  have hk4' : ∀ p, ¬((fb m0).toNat ≤ p.toNat ∧ p.toNat < (fb m0).toNat + 16) →
      s4.data.dmem.get? p = s2.data.dmem.get? p := fun p h ↦ (hk4 p h).trans (hk3 p h)
  have hker4 : EWsAt s4.data.dmem (out m0) (KS m0 9).toList :=
    out_keep hn (by rw [length_KS m0 (by decide) (by omega)]; omega) hk4'
      (ker_fill hn (by rw [length_KS m0 (by decide) (by omega)]; omega) hkeep2 hI.ker)
  have hscl4 := scl_keep hn hk4' hscl2
  have e20 : s4.data.regs.X20.toBitVec = sc m0 := by
    rw [show s4.data.regs.X20 = s4.data.regs.getXReg .X20 from rfl, r4 .X20 (by simp [calleeRegs]) (by decide),
      r3 .X20 (by simp [calleeRegs]), r2 .X20 (by simp [calleeRegs]) (by decide) (by decide)]
    exact hI.x20
  have e21 : s4.data.regs.X21.toBitVec = out m0 := by
    rw [show s4.data.regs.X21 = s4.data.regs.getXReg .X21 from rfl, r4 .X21 (by simp [calleeRegs]) (by decide),
      r3 .X21 (by simp [calleeRegs]), r2 .X21 (by simp [calleeRegs]) (by decide) (by decide)]
    exact hI.x21
  -- `b18`, the pairs
  have hpc4' : s4.pc = Host.addrOf (k + b18Offset) := by rw [hpc4, Nat.add_assoc, b17_next]
  have e18 : k + b18Offset + b18.length = k + b19Offset := by rw [Nat.add_assoc, b18_next]
  have e19 : k + b19Offset + b19.length = k + b20Offset := by rw [Nat.add_assoc, b19_next]
  have e20' : k + b20Offset + b20.length = k + b21Offset := by rw [Nat.add_assoc, b20_next]
  refine Eventually.bind (su_loop hpre hn hle hmul (P := .X28) (Q := .X27) (C := .X29)
    (by simp [calleeRegs]) (by simp [calleeRegs]) (by simp [calleeRegs]) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp) (hbi hp b18_in_code (by rw [b18]; exact List.cons_ne_nil _ _))
    (by rw [e18]; exact hbi hp b19_in_code (by rw [b19]; exact List.cons_ne_nil _ _))
    (by rw [e18, e19]; exact hbi hp b20_in_code (by rw [b20]; exact List.cons_ne_nil _ _))
    (by rw [e18]; exact hp.label label_15_at)
    x18 sm ssp sP sQ sk x19 hd19 x20 ht20 (l := 9) (by decide) (by omega) hpc4' hb4 hker4 e20 e21
    x29v (load_frame w0v) hscl4) fun s5 ⟨hpc5, hb5, hker5, hreg5, hmem5⟩ ↦ ?_
  have hpc5' : s5.pc = Host.addrOf (k + b21Offset) := by
    rw [hpc5, e18, e19, e20']
  -- `b21`: the last level?
  refine mid_step hn hS (hbi hp b21_in_code (by rw [b21]; exact List.cons_ne_nil _ _)) x21 esp
    (fun w hw ↦ by rw [em] at hw; cases hw) hpc5' hb5 fun s6 hm6 hpc6 hb6 hk6 ↦ ?_
  have r6 : ∀ r ∈ calleeRegs, r ≠ .X25 → r ≠ .X27 → r ≠ .X28 → r ≠ .X29 →
      s6.data.regs.getXReg r = s.data.regs.getXReg r := fun r hr h25 h27 h28 h29 ↦ by
    rw [keep_reg hm6 (ek r hr), hreg5 r (callee_of_mem hr) h28 h27 h29, r4 r hr h29, r3 r hr,
      r2 r hr h25 h27]
  have g : ∀ r ∈ calleeRegs, r ≠ .X25 → r ≠ .X27 → r ≠ .X28 → r ≠ .X29 →
      (s6.data.regs.getXReg r).toBitVec = (s.data.regs.getXReg r).toBitVec := fun r hr a b c d ↦ by
    rw [r6 r hr a b c d]
  have e23 : (s5.data.regs.getXReg .X23).toBitVec = BitVec.ofNat 64 (16 * np m0) := by
    rw [hreg5 .X23 rfl (by decide) (by decide) (by decide), r4 .X23 (by simp [calleeRegs]) (by decide),
      r3 .X23 (by simp [calleeRegs]), r2 .X23 (by simp [calleeRegs]) (by decide) (by decide)]
    exact hI.x23
  have e26 : (s5.data.regs.getXReg .X26).toBitVec = BitVec.ofNat 64 128 := by
    rw [hreg5 .X26 rfl (by decide) (by decide) (by decide), r4 .X26 (by simp [calleeRegs]) (by decide),
      r3 .X26 (by simp [calleeRegs]), r2 .X26 (by simp [calleeRegs]) (by decide) (by decide)]
    exact hI.x26
  have hc6 : (SBool.cmp .eq .W64 (.bin .add .W64 (.reg .X26) (.lit 32)) (.reg .X23)).eval
      (fE m0 s5.data) = decide (9 + 1 = np m0) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (s5.data.regs.getXReg .X26).toBitVec
      (BitVec.ofNat 64 32)) (s5.data.regs.getXReg .X23).toBitVec = _
    rw [add_apply, e26, e23, eq_apply]
    exact en_cond (t := 1) h14 (by omega)
  simp only [PcOk] at hpc6
  rw [hc6] at hpc6
  have hw6 : WordAt s6.data.dmem (fb m0 + BitVec.ofNat 64 8) 4096 :=
    fun j hj ↦ by
      rw [NativeRustcVm.length_wordBytes] at hj
      rw [hm6.dmem_eq (fE_wf hS hb5.kept) em]
      exact word_out hn (by decide) hmem5 w8v j (by rw [NativeRustcVm.length_wordBytes]; exact hj)
  have hw0 : WordAt s6.data.dmem (fb m0 + BitVec.ofNat 64 0) 8192 :=
    fun j hj ↦ by
      rw [NativeRustcVm.length_wordBytes] at hj
      rw [hm6.dmem_eq (fE_wf hS hb5.kept) em]
      exact word_out hn (by decide) hmem5 w0v j (by rw [NativeRustcVm.length_wordBytes]; exact hj)
  have hker6 : EWsAt s6.data.dmem (out m0) (KS m0 10).toList :=
    out_keep hn (by
      rw [length_KS m0 (by decide) (by omega)]
      have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 10 ≤ np m0 by omega)
      omega) hk6 hker5
  have e25 : s6.data.regs.X25.toBitVec = pt m0 + BitVec.ofNat 64 128 := by
    rw [show s6.data.regs.X25 = s6.data.regs.getXReg .X25 from rfl, keep_reg hm6 (ek .X25
      (by simp [calleeRegs])), hreg5 .X25 rfl (by simp) (by simp) (by simp),
      r4 .X25 (by simp [calleeRegs]) (by simp), r3 .X25 (by simp [calleeRegs])]
    exact r2_25
  have gv : ∀ r ∈ calleeRegs, r ≠ .X25 → r ≠ .X27 → r ≠ .X28 → r ≠ .X29 →
      (s6.data.regs.getXReg r).toBitVec = (s.data.regs.getXReg r).toBitVec := g
  by_cases hlast : 9 + 1 = np m0
  · rw [decide_eq_true hlast] at hpc6
    simp only [↓reduceIte] at hpc6
    refine .done _ (Or.inl ⟨hpc6.trans (hp.label label_5_at), hb6, ?_, by rw [← hlast]; exact hker6⟩)
    rw [show s6.data.regs.X19 = s6.data.regs.getXReg .X19 from rfl,
      gv .X19 (by simp [calleeRegs]) (by simp) (by simp) (by simp) (by simp)]
    exact hI.x19
  · rw [decide_eq_false hlast] at hpc6
    simp only [Bool.false_eq_true, ↓reduceIte] at hpc6
    refine .done _ (Or.inr ⟨by rw [hpc6, Nat.add_assoc, b21_next], hb6, by omega, ?_, ?_, ?_, ?_, ?_,
      ?_, e25, ?_, hw6, fun _ ↦ hw0, hker6⟩)
    · rw [show s6.data.regs.X19 = s6.data.regs.getXReg .X19 from rfl,
        gv .X19 (by simp [calleeRegs]) (by simp) (by simp) (by simp) (by simp)]
      exact hI.x19
    · rw [show s6.data.regs.X20 = s6.data.regs.getXReg .X20 from rfl,
        gv .X20 (by simp [calleeRegs]) (by simp) (by simp) (by simp) (by simp)]
      exact hI.x20
    · rw [show s6.data.regs.X21 = s6.data.regs.getXReg .X21 from rfl,
        gv .X21 (by simp [calleeRegs]) (by simp) (by simp) (by simp) (by simp)]
      exact hI.x21
    · rw [show s6.data.regs.X22 = s6.data.regs.getXReg .X22 from rfl,
        r6 .X22 (by simp [calleeRegs]) (by simp) (by simp) (by simp) (by simp)]
      exact hI.x22
    · rw [show s6.data.regs.X23 = s6.data.regs.getXReg .X23 from rfl,
        gv .X23 (by simp [calleeRegs]) (by simp) (by simp) (by simp) (by simp)]
      exact hI.x23
    · rw [show s6.data.regs.X24 = s6.data.regs.getXReg .X24 from rfl,
        gv .X24 (by simp [calleeRegs]) (by simp) (by simp) (by simp) (by simp)]
      exact hI.x24
    · rw [show s6.data.regs.X26 = s6.data.regs.getXReg .X26 from rfl,
        gv .X26 (by simp [calleeRegs]) (by simp) (by simp) (by simp) (by simp)]
      exact hI.x26

/-- **Level 2** (`ℓ = 10`). -/
theorem level2 (hp : Placed code k)
    (hfill : Spec (Labels.label NativeRustcVmArm.Vm.ScaledFill.entryLabel) ScaledFillPre
      ScaledFillPost)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.ScaledMul.entryLabel) ScaledMulPre ScaledMulPost)
    {m0 : MachineData} (hpre : EqKernelScaledPre m0) (hle : 2 ^ np m0 ≤ len m0) {s : MachineState}
    (hpc : s.pc = Host.addrOf (k + b22Offset)) (hI : Lv m0 2 s.data) :
    Eventually (step1 Host.exe) (fun s' ↦ (s'.pc = Host.addrOf (k + b6Offset) ∧ Fin m0 s'.data) ∨
      (s'.pc = Host.addrOf (k + b29Offset) ∧ Lv m0 3 s'.data)) s := by
  have hn := nums hpre
  have hS : StackOk m0 816 := hpre.1
  have hlt := hI.lt
  have h14 := hn.np14
  have h2 := pow_le_len hle (show 10 < np m0 by omega)
  have hlen64 : len m0 < 2 ^ 64 := m0.regs.X3.toNat_lt
  obtain ⟨x15, x16, x17, x18, x19, x20, x21⟩ := l2_exits
  obtain ⟨f0, f1, f2, fmem, fsp, f27, f25, fk, c1m, c1sp, c1x8, c1k, c2m, c2sp, c2c, c2k,
    sm, ssp, sP, sQ, sk, em, esp, ek⟩ := l2_facts
  obtain ⟨-, -, -, -, hd19, ht20, -, -, -, -, -, -⟩ := loops_ok
  refine fill_step hpre hn hfill (hbi hp b22_in_code (by rw [b22]; exact List.cons_ne_nil _ _)) x15
    rfl f0 f1 f2 fmem fsp (l := 10) (by omega) hpc hI.body hI.x20 ⟨?_, trivial⟩
    fun s2 hpc2 hb2 hscl2 hreg2 hkeep2 ↦ ?_
  · show s.data.regs.X25.toBitVec = pt m0 + BitVec.ofNat 64 (16 * 10) + BitVec.ofInt 64 (-32)
    rw [hI.x25, ofInt_negc _ _ 32 (-32) rfl (by decide) (by omega)]
  have r2 : ∀ r ∈ calleeRegs, r ≠ .X25 → r ≠ .X27 → s2.data.regs.getXReg r = s.data.regs.getXReg r :=
    fun r hr h1 h2 ↦ UInt64.toBitVec_inj.mp (hreg2 r _ (callee_of_mem hr) (fk r hr h1 h2))
  have r2_27 : s2.data.regs.X27.toBitVec = BitVec.ofNat 64 1024 := by
    rw [show s2.data.regs.X27 = s2.data.regs.getXReg .X27 from rfl, hreg2 .X27 _ rfl f27]
    show UnOp.apply (.ubfm 62 61) .W64 (s.data.regs.getXReg .X24).toBitVec = _
    rw [ubfm_shl _ (by decide) (by decide), show s.data.regs.getXReg .X24 = s.data.regs.X24 from rfl,
      hI.x24, shl256 2 (by decide)]
    rfl
  have r2_25 : s2.data.regs.X25.toBitVec = pt m0 + BitVec.ofNat 64 128 := by
    rw [show s2.data.regs.X25 = s2.data.regs.getXReg .X25 from rfl, hreg2 .X25 _ rfl f25]
    show pt m0 + BitVec.ofNat 64 (16 * 10) + BitVec.ofInt 64 (-32) = _
    rw [ofInt_negc _ _ 32 (-32) rfl (by decide) (by omega)]
  have hpc2' : s2.pc = Host.addrOf (k + b23Offset) := by rw [hpc2, Nat.add_assoc, b22_next]
  refine mid_step hn hS (hbi hp b23_in_code (by rw [b23]; exact List.cons_ne_nil _ _)) x16 c1sp
    (fun w hw ↦ by rw [c1m] at hw; cases hw) hpc2' hb2 fun s3 hm3 hpc3 hb3 hk3 ↦ ?_
  have r3 : ∀ r ∈ calleeRegs, s3.data.regs.getXReg r = s2.data.regs.getXReg r :=
    fun r hr ↦ keep_reg hm3 (c1k r hr)
  have e22 : (s2.data.regs.getXReg .X22).toBitVec = BitVec.ofNat 64 (len m0) := by
    rw [r2 .X22 (by simp [calleeRegs]) (by simp) (by simp), show s.data.regs.getXReg .X22 = s.data.regs.X22
      from rfl, hI.x22]
    apply BitVec.eq_of_toNat_eq; simp
  have hc3 : (SBool.cmp .ult .W64 (.reg .X22) (.reg .X27)).eval (fE m0 s2.data) = false := by
    show CmpOp.apply .ult .W64 (s2.data.regs.getXReg .X22).toBitVec s2.data.regs.X27.toBitVec = false
    rw [r2_27, e22]
    exact ult_false (by decide) (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen64]; omega)
  simp only [PcOk] at hpc3
  rw [hc3] at hpc3
  simp only [Bool.false_eq_true, ↓reduceIte] at hpc3
  have x8v : (s3.data.regs.getXReg .X8).toBitVec = BitVec.ofNat 64 (len m0) - BitVec.ofNat 64 1024 := by
    rw [hm3.regs .X8 _ c1x8]
    show BinOp.apply .sub .W64 (s2.data.regs.getXReg .X22).toBitVec s2.data.regs.X27.toBitVec = _
    rw [sub_apply, e22, r2_27]
  refine mid_step hn hS (hbi hp b24_in_code (by rw [b24]; exact List.cons_ne_nil _ _)) x17 c2sp
    (fun w hw ↦ by rw [c2m] at hw; cases hw) (by rw [hpc3, Nat.add_assoc, b23_next]) hb3
    fun s4 hm4 hpc4 hb4 hk4 ↦ ?_
  have r4 : ∀ r ∈ calleeRegs, r ≠ .X29 → s4.data.regs.getXReg r = s3.data.regs.getXReg r :=
    fun r hr h ↦ keep_reg hm4 (c2k r hr h)
  have e27_3 : s3.data.regs.X27.toBitVec = BitVec.ofNat 64 1024 := by
    rw [show s3.data.regs.X27 = s3.data.regs.getXReg .X27 from rfl, r3 .X27 (by simp [calleeRegs])]; exact r2_27
  have hite : (Sym.ite (.cmp .ult .W64 (.reg .X8) (.reg .X27)) (.reg .X8) (.reg .X27)).eval
      (fE m0 s3.data) = BitVec.ofNat 64 1024 := by
    rw [ite_apply]
    show (if CmpOp.apply .ult .W64 (s3.data.regs.getXReg .X8).toBitVec s3.data.regs.X27.toBitVec = true
      then (s3.data.regs.getXReg .X8).toBitVec else s3.data.regs.X27.toBitVec) = _
    rw [x8v, e27_3]
    exact count_eval (by decide) (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen64]; omega)
  have hc4 : (SBool.cmp .eq .W64 (.ite (.cmp .ult .W64 (.reg .X8) (.reg .X27)) (.reg .X8) (.reg .X27))
      (.lit 0)).eval (fE m0 s3.data) = false := by
    show CmpOp.apply .eq .W64 ((Sym.ite (.cmp .ult .W64 (.reg .X8) (.reg .X27)) (.reg .X8)
      (.reg .X27)).eval (fE m0 s3.data)) (BitVec.ofNat 64 0) = false
    rw [hite]
    exact eq_false_of_ne (ofNat_ne (by decide) (by decide) (by decide))
  simp only [PcOk] at hpc4
  rw [hc4] at hpc4
  simp only [Bool.false_eq_true, ↓reduceIte] at hpc4
  have x29v : (s4.data.regs.getXReg .X29).toBitVec = BitVec.ofNat 64 (2 ^ 10) := by
    rw [hm4.regs .X29 _ c2c, hite]
    rfl
  have hd34 : s4.data.dmem = s2.data.dmem := by
    exact (hm4.dmem_eq (fE_wf hS hb3.kept) c2m).trans (hm3.dmem_eq (fE_wf hS hb2.kept) c1m)
  have w8v : WordAt s4.data.dmem (fb m0 + BitVec.ofNat 64 8) 4096 := by
    rw [hd34]; exact word_fill hn (by decide) hkeep2 hI.w8
  have w0v : WordAt s4.data.dmem (fb m0 + BitVec.ofNat 64 0) 8192 := by
    rw [hd34]; exact word_fill hn (by decide) hkeep2 (hI.w0 (by decide))
  have hk4' : ∀ p, ¬((fb m0).toNat ≤ p.toNat ∧ p.toNat < (fb m0).toNat + 16) →
      s4.data.dmem.get? p = s2.data.dmem.get? p := fun p _ ↦ by rw [hd34]
  have hker4 : EWsAt s4.data.dmem (out m0) (KS m0 10).toList :=
    out_keep hn (by rw [length_KS m0 (by decide) (by omega)]; omega) hk4'
      (ker_fill hn (by rw [length_KS m0 (by decide) (by omega)]; omega) hkeep2 hI.ker)
  have hscl4 := scl_keep hn hk4' hscl2
  have e20 : s4.data.regs.X20.toBitVec = sc m0 := by
    rw [show s4.data.regs.X20 = s4.data.regs.getXReg .X20 from rfl, r4 .X20 (by simp [calleeRegs]) (by decide),
      r3 .X20 (by simp [calleeRegs]), r2 .X20 (by simp [calleeRegs]) (by decide) (by decide)]
    exact hI.x20
  have e21 : s4.data.regs.X21.toBitVec = out m0 := by
    rw [show s4.data.regs.X21 = s4.data.regs.getXReg .X21 from rfl, r4 .X21 (by simp [calleeRegs]) (by decide),
      r3 .X21 (by simp [calleeRegs]), r2 .X21 (by simp [calleeRegs]) (by decide) (by decide)]
    exact hI.x21
  have hoS : (Sym.un (.ubfm 58 57) .W64 (.reg .X24)).eval (fE m0 s4.data) =
      BitVec.ofNat 64 (16 * 2 ^ 10) := by
    show UnOp.apply (.ubfm 58 57) .W64 (s4.data.regs.getXReg .X24).toBitVec = _
    rw [ubfm_shl _ (by decide) (by decide), r4 .X24 (by simp [calleeRegs]) (by decide),
      r3 .X24 (by simp [calleeRegs]), r2 .X24 (by simp [calleeRegs]) (by decide) (by decide),
      show s.data.regs.getXReg .X24 = s.data.regs.X24 from rfl, hI.x24, shl256 6 (by decide)]
    rfl
  have hpc4' : s4.pc = Host.addrOf (k + b25Offset) := by rw [hpc4, Nat.add_assoc, b24_next]
  have e18 : k + b25Offset + b25.length = k + b26Offset := by rw [Nat.add_assoc, b25_next]
  have e19 : k + b26Offset + b26.length = k + b27Offset := by rw [Nat.add_assoc, b26_next]
  have e20' : k + b27Offset + b27.length = k + b28Offset := by rw [Nat.add_assoc, b27_next]
  refine Eventually.bind (su_loop hpre hn hle hmul (P := .X28) (Q := .X27) (C := .X29)
    (by simp [calleeRegs]) (by simp [calleeRegs]) (by simp [calleeRegs]) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp) (hbi hp b25_in_code (by rw [b25]; exact List.cons_ne_nil _ _))
    (by rw [e18]; exact hbi hp b26_in_code (by rw [b26]; exact List.cons_ne_nil _ _))
    (by rw [e18, e19]; exact hbi hp b27_in_code (by rw [b27]; exact List.cons_ne_nil _ _))
    (by rw [e18]; exact hp.label label_20_at)
    x18 sm ssp sP sQ sk x19 hd19 x20 ht20 (l := 10) (by decide) (by omega) hpc4' hb4 hker4 e20 e21
    x29v hoS hscl4) fun s5 ⟨hpc5, hb5, hker5, hreg5, hmem5⟩ ↦ ?_
  have hpc5' : s5.pc = Host.addrOf (k + b28Offset) := by
    rw [hpc5, e18, e19, e20']
  refine mid_step hn hS (hbi hp b28_in_code (by rw [b28]; exact List.cons_ne_nil _ _)) x21 esp
    (fun w hw ↦ by rw [em] at hw; cases hw) hpc5' hb5 fun s6 hm6 hpc6 hb6 hk6 ↦ ?_
  have r6 : ∀ r ∈ calleeRegs, r ≠ .X25 → r ≠ .X27 → r ≠ .X28 → r ≠ .X29 →
      s6.data.regs.getXReg r = s.data.regs.getXReg r := fun r hr h25 h27 h28 h29 ↦ by
    rw [keep_reg hm6 (ek r hr), hreg5 r (callee_of_mem hr) h28 h27 h29, r4 r hr h29, r3 r hr,
      r2 r hr h25 h27]
  have gv : ∀ r ∈ calleeRegs, r ≠ .X25 → r ≠ .X27 → r ≠ .X28 → r ≠ .X29 →
      (s6.data.regs.getXReg r).toBitVec = (s.data.regs.getXReg r).toBitVec := fun r hr a b c d ↦ by
    rw [r6 r hr a b c d]
  have e23 : (s5.data.regs.getXReg .X23).toBitVec = BitVec.ofNat 64 (16 * np m0) := by
    rw [hreg5 .X23 rfl (by decide) (by decide) (by decide), r4 .X23 (by simp [calleeRegs]) (by decide),
      r3 .X23 (by simp [calleeRegs]), r2 .X23 (by simp [calleeRegs]) (by decide) (by decide)]
    exact hI.x23
  have e26 : (s5.data.regs.getXReg .X26).toBitVec = BitVec.ofNat 64 128 := by
    rw [hreg5 .X26 rfl (by decide) (by decide) (by decide), r4 .X26 (by simp [calleeRegs]) (by decide),
      r3 .X26 (by simp [calleeRegs]), r2 .X26 (by simp [calleeRegs]) (by decide) (by decide)]
    exact hI.x26
  have hc6 : (SBool.cmp .eq .W64 (.bin .add .W64 (.reg .X26) (.lit 48)) (.reg .X23)).eval
      (fE m0 s5.data) = decide (9 + 2 = np m0) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (s5.data.regs.getXReg .X26).toBitVec
      (BitVec.ofNat 64 48)) (s5.data.regs.getXReg .X23).toBitVec = _
    rw [add_apply, e26, e23, eq_apply]
    exact en_cond (t := 2) h14 (by omega)
  simp only [PcOk] at hpc6
  rw [hc6] at hpc6
  have hd6 : s6.data.dmem = s5.data.dmem := hm6.dmem_eq (fE_wf hS hb5.kept) em
  have hw6 : WordAt s6.data.dmem (fb m0 + BitVec.ofNat 64 8) 4096 := by
    rw [hd6]; exact word_out hn (by decide) hmem5 w8v
  have hw0 : WordAt s6.data.dmem (fb m0 + BitVec.ofNat 64 0) 8192 := by
    rw [hd6]; exact word_out hn (by decide) hmem5 w0v
  have hker6 : EWsAt s6.data.dmem (out m0) (KS m0 11).toList := by
    rw [hd6]; exact hker5
  have e25 : s6.data.regs.X25.toBitVec = pt m0 + BitVec.ofNat 64 128 := by
    rw [show s6.data.regs.X25 = s6.data.regs.getXReg .X25 from rfl, keep_reg hm6 (ek .X25
      (by simp [calleeRegs])), hreg5 .X25 rfl (by simp) (by simp) (by simp),
      r4 .X25 (by simp [calleeRegs]) (by simp), r3 .X25 (by simp [calleeRegs])]
    exact r2_25
  by_cases hlast : 9 + 2 = np m0
  · rw [decide_eq_true hlast] at hpc6
    simp only [↓reduceIte] at hpc6
    refine .done _ (Or.inl ⟨hpc6.trans (hp.label label_5_at), hb6, ?_, by rw [← hlast]; exact hker6⟩)
    rw [show s6.data.regs.X19 = s6.data.regs.getXReg .X19 from rfl,
      gv .X19 (by simp [calleeRegs]) (by simp) (by simp) (by simp) (by simp)]
    exact hI.x19
  · rw [decide_eq_false hlast] at hpc6
    simp only [Bool.false_eq_true, ↓reduceIte] at hpc6
    refine .done _ (Or.inr ⟨by rw [hpc6, Nat.add_assoc, b28_next], hb6, by omega, ?_, ?_, ?_, ?_, ?_,
      ?_, e25, ?_, hw6, fun _ ↦ hw0, hker6⟩)
    · rw [show s6.data.regs.X19 = s6.data.regs.getXReg .X19 from rfl,
        gv .X19 (by simp [calleeRegs]) (by simp) (by simp) (by simp) (by simp)]
      exact hI.x19
    · rw [show s6.data.regs.X20 = s6.data.regs.getXReg .X20 from rfl,
        gv .X20 (by simp [calleeRegs]) (by simp) (by simp) (by simp) (by simp)]
      exact hI.x20
    · rw [show s6.data.regs.X21 = s6.data.regs.getXReg .X21 from rfl,
        gv .X21 (by simp [calleeRegs]) (by simp) (by simp) (by simp) (by simp)]
      exact hI.x21
    · rw [show s6.data.regs.X22 = s6.data.regs.getXReg .X22 from rfl,
        r6 .X22 (by simp [calleeRegs]) (by simp) (by simp) (by simp) (by simp)]
      exact hI.x22
    · rw [show s6.data.regs.X23 = s6.data.regs.getXReg .X23 from rfl,
        gv .X23 (by simp [calleeRegs]) (by simp) (by simp) (by simp) (by simp)]
      exact hI.x23
    · rw [show s6.data.regs.X24 = s6.data.regs.getXReg .X24 from rfl,
        gv .X24 (by simp [calleeRegs]) (by simp) (by simp) (by simp) (by simp)]
      exact hI.x24
    · rw [show s6.data.regs.X26 = s6.data.regs.getXReg .X26 from rfl,
        gv .X26 (by simp [calleeRegs]) (by simp) (by simp) (by simp) (by simp)]
      exact hI.x26

/-- **Level 3** (`ℓ = 11`). -/
theorem level3 (hp : Placed code k)
    (hfill : Spec (Labels.label NativeRustcVmArm.Vm.ScaledFill.entryLabel) ScaledFillPre
      ScaledFillPost)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.ScaledMul.entryLabel) ScaledMulPre ScaledMulPost)
    {m0 : MachineData} (hpre : EqKernelScaledPre m0) (hle : 2 ^ np m0 ≤ len m0) {s : MachineState}
    (hpc : s.pc = Host.addrOf (k + b29Offset)) (hI : Lv m0 3 s.data) :
    Eventually (step1 Host.exe) (fun s' ↦ (s'.pc = Host.addrOf (k + b6Offset) ∧ Fin m0 s'.data) ∨
      (s'.pc = Host.addrOf (k + b36Offset) ∧ Lv m0 4 s'.data)) s := by
  have hn := nums hpre
  have hS : StackOk m0 816 := hpre.1
  have hlt := hI.lt
  have h14 := hn.np14
  have h2 := pow_le_len hle (show 11 < np m0 by omega)
  have hlen64 : len m0 < 2 ^ 64 := m0.regs.X3.toNat_lt
  obtain ⟨x15, x16, x17, x18, x19, x20, x21⟩ := l3_exits
  obtain ⟨f0, f1, f2, fmem, fsp, f27, f25, fk, c1m, c1sp, c1x8, c1k, c2m, c2sp, c2c, c2k,
    sm, ssp, sP, sQ, sk, em, esp, ek⟩ := l3_facts
  obtain ⟨-, -, -, -, -, -, hd19, ht20, -, -, -, -⟩ := loops_ok
  refine fill_step hpre hn hfill (hbi hp b29_in_code (by rw [b29]; exact List.cons_ne_nil _ _)) x15
    rfl f0 f1 f2 fmem fsp (l := 11) (by omega) hpc hI.body hI.x20 ⟨?_, trivial⟩
    fun s2 hpc2 hb2 hscl2 hreg2 hkeep2 ↦ ?_
  · show s.data.regs.X25.toBitVec = pt m0 + BitVec.ofNat 64 (16 * 11) + BitVec.ofInt 64 (-48)
    rw [hI.x25, ofInt_negc _ _ 48 (-48) rfl (by decide) (by omega)]
  have r2 : ∀ r ∈ calleeRegs, r ≠ .X25 → r ≠ .X27 → s2.data.regs.getXReg r = s.data.regs.getXReg r :=
    fun r hr h1 h2 ↦ UInt64.toBitVec_inj.mp (hreg2 r _ (callee_of_mem hr) (fk r hr h1 h2))
  have r2_27 : s2.data.regs.X27.toBitVec = BitVec.ofNat 64 2048 := by
    rw [show s2.data.regs.X27 = s2.data.regs.getXReg .X27 from rfl, hreg2 .X27 _ rfl f27]
    show UnOp.apply (.ubfm 61 60) .W64 (s.data.regs.getXReg .X24).toBitVec = _
    rw [ubfm_shl _ (by decide) (by decide), show s.data.regs.getXReg .X24 = s.data.regs.X24 from rfl,
      hI.x24, shl256 3 (by decide)]
    rfl
  have r2_25 : s2.data.regs.X25.toBitVec = pt m0 + BitVec.ofNat 64 128 := by
    rw [show s2.data.regs.X25 = s2.data.regs.getXReg .X25 from rfl, hreg2 .X25 _ rfl f25]
    show pt m0 + BitVec.ofNat 64 (16 * 11) + BitVec.ofInt 64 (-48) = _
    rw [ofInt_negc _ _ 48 (-48) rfl (by decide) (by omega)]
  have hpc2' : s2.pc = Host.addrOf (k + b30Offset) := by rw [hpc2, Nat.add_assoc, b29_next]
  refine mid_step hn hS (hbi hp b30_in_code (by rw [b30]; exact List.cons_ne_nil _ _)) x16 c1sp
    (fun w hw ↦ by rw [c1m] at hw; cases hw) hpc2' hb2 fun s3 hm3 hpc3 hb3 hk3 ↦ ?_
  have r3 : ∀ r ∈ calleeRegs, s3.data.regs.getXReg r = s2.data.regs.getXReg r :=
    fun r hr ↦ keep_reg hm3 (c1k r hr)
  have e22 : (s2.data.regs.getXReg .X22).toBitVec = BitVec.ofNat 64 (len m0) := by
    rw [r2 .X22 (by simp [calleeRegs]) (by simp) (by simp), show s.data.regs.getXReg .X22 = s.data.regs.X22
      from rfl, hI.x22]
    apply BitVec.eq_of_toNat_eq; simp
  have hc3 : (SBool.cmp .ult .W64 (.reg .X22) (.reg .X27)).eval (fE m0 s2.data) = false := by
    show CmpOp.apply .ult .W64 (s2.data.regs.getXReg .X22).toBitVec s2.data.regs.X27.toBitVec = false
    rw [r2_27, e22]
    exact ult_false (by decide) (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen64]; omega)
  simp only [PcOk] at hpc3
  rw [hc3] at hpc3
  simp only [Bool.false_eq_true, ↓reduceIte] at hpc3
  have x8v : (s3.data.regs.getXReg .X8).toBitVec = BitVec.ofNat 64 (len m0) - BitVec.ofNat 64 2048 := by
    rw [hm3.regs .X8 _ c1x8]
    show BinOp.apply .sub .W64 (s2.data.regs.getXReg .X22).toBitVec s2.data.regs.X27.toBitVec = _
    rw [sub_apply, e22, r2_27]
  refine mid_step hn hS (hbi hp b31_in_code (by rw [b31]; exact List.cons_ne_nil _ _)) x17 c2sp
    (fun w hw ↦ by rw [c2m] at hw; cases hw) (by rw [hpc3, Nat.add_assoc, b30_next]) hb3
    fun s4 hm4 hpc4 hb4 hk4 ↦ ?_
  have r4 : ∀ r ∈ calleeRegs, r ≠ .X29 → s4.data.regs.getXReg r = s3.data.regs.getXReg r :=
    fun r hr h ↦ keep_reg hm4 (c2k r hr h)
  have e27_3 : s3.data.regs.X27.toBitVec = BitVec.ofNat 64 2048 := by
    rw [show s3.data.regs.X27 = s3.data.regs.getXReg .X27 from rfl, r3 .X27 (by simp [calleeRegs])]; exact r2_27
  have hite : (Sym.ite (.cmp .ult .W64 (.reg .X8) (.reg .X27)) (.reg .X8) (.reg .X27)).eval
      (fE m0 s3.data) = BitVec.ofNat 64 2048 := by
    rw [ite_apply]
    show (if CmpOp.apply .ult .W64 (s3.data.regs.getXReg .X8).toBitVec s3.data.regs.X27.toBitVec = true
      then (s3.data.regs.getXReg .X8).toBitVec else s3.data.regs.X27.toBitVec) = _
    rw [x8v, e27_3]
    exact count_eval (by decide) (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen64]; omega)
  have hc4 : (SBool.cmp .eq .W64 (.ite (.cmp .ult .W64 (.reg .X8) (.reg .X27)) (.reg .X8) (.reg .X27))
      (.lit 0)).eval (fE m0 s3.data) = false := by
    show CmpOp.apply .eq .W64 ((Sym.ite (.cmp .ult .W64 (.reg .X8) (.reg .X27)) (.reg .X8)
      (.reg .X27)).eval (fE m0 s3.data)) (BitVec.ofNat 64 0) = false
    rw [hite]
    exact eq_false_of_ne (ofNat_ne (by decide) (by decide) (by decide))
  simp only [PcOk] at hpc4
  rw [hc4] at hpc4
  simp only [Bool.false_eq_true, ↓reduceIte] at hpc4
  have x29v : (s4.data.regs.getXReg .X29).toBitVec = BitVec.ofNat 64 (2 ^ 11) := by
    rw [hm4.regs .X29 _ c2c, hite]
    rfl
  have hd34 : s4.data.dmem = s2.data.dmem := by
    exact (hm4.dmem_eq (fE_wf hS hb3.kept) c2m).trans (hm3.dmem_eq (fE_wf hS hb2.kept) c1m)
  have w8v : WordAt s4.data.dmem (fb m0 + BitVec.ofNat 64 8) 4096 := by
    rw [hd34]; exact word_fill hn (by decide) hkeep2 hI.w8
  have w0v : WordAt s4.data.dmem (fb m0 + BitVec.ofNat 64 0) 8192 := by
    rw [hd34]; exact word_fill hn (by decide) hkeep2 (hI.w0 (by decide))
  have hk4' : ∀ p, ¬((fb m0).toNat ≤ p.toNat ∧ p.toNat < (fb m0).toNat + 16) →
      s4.data.dmem.get? p = s2.data.dmem.get? p := fun p _ ↦ by rw [hd34]
  have hker4 : EWsAt s4.data.dmem (out m0) (KS m0 11).toList :=
    out_keep hn (by rw [length_KS m0 (by decide) (by omega)]; omega) hk4'
      (ker_fill hn (by rw [length_KS m0 (by decide) (by omega)]; omega) hkeep2 hI.ker)
  have hscl4 := scl_keep hn hk4' hscl2
  have e20 : s4.data.regs.X20.toBitVec = sc m0 := by
    rw [show s4.data.regs.X20 = s4.data.regs.getXReg .X20 from rfl, r4 .X20 (by simp [calleeRegs]) (by decide),
      r3 .X20 (by simp [calleeRegs]), r2 .X20 (by simp [calleeRegs]) (by decide) (by decide)]
    exact hI.x20
  have e21 : s4.data.regs.X21.toBitVec = out m0 := by
    rw [show s4.data.regs.X21 = s4.data.regs.getXReg .X21 from rfl, r4 .X21 (by simp [calleeRegs]) (by decide),
      r3 .X21 (by simp [calleeRegs]), r2 .X21 (by simp [calleeRegs]) (by decide) (by decide)]
    exact hI.x21
  have hoS : (Sym.un (.ubfm 57 56) .W64 (.reg .X24)).eval (fE m0 s4.data) =
      BitVec.ofNat 64 (16 * 2 ^ 11) := by
    show UnOp.apply (.ubfm 57 56) .W64 (s4.data.regs.getXReg .X24).toBitVec = _
    rw [ubfm_shl _ (by decide) (by decide), r4 .X24 (by simp [calleeRegs]) (by decide),
      r3 .X24 (by simp [calleeRegs]), r2 .X24 (by simp [calleeRegs]) (by decide) (by decide),
      show s.data.regs.getXReg .X24 = s.data.regs.X24 from rfl, hI.x24, shl256 7 (by decide)]
    rfl
  have hpc4' : s4.pc = Host.addrOf (k + b32Offset) := by rw [hpc4, Nat.add_assoc, b31_next]
  have e18 : k + b32Offset + b32.length = k + b33Offset := by rw [Nat.add_assoc, b32_next]
  have e19 : k + b33Offset + b33.length = k + b34Offset := by rw [Nat.add_assoc, b33_next]
  have e20' : k + b34Offset + b34.length = k + b35Offset := by rw [Nat.add_assoc, b34_next]
  refine Eventually.bind (su_loop hpre hn hle hmul (P := .X28) (Q := .X27) (C := .X29)
    (by simp [calleeRegs]) (by simp [calleeRegs]) (by simp [calleeRegs]) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp) (hbi hp b32_in_code (by rw [b32]; exact List.cons_ne_nil _ _))
    (by rw [e18]; exact hbi hp b33_in_code (by rw [b33]; exact List.cons_ne_nil _ _))
    (by rw [e18, e19]; exact hbi hp b34_in_code (by rw [b34]; exact List.cons_ne_nil _ _))
    (by rw [e18]; exact hp.label label_25_at)
    x18 sm ssp sP sQ sk x19 hd19 x20 ht20 (l := 11) (by decide) (by omega) hpc4' hb4 hker4 e20 e21
    x29v hoS hscl4) fun s5 ⟨hpc5, hb5, hker5, hreg5, hmem5⟩ ↦ ?_
  have hpc5' : s5.pc = Host.addrOf (k + b35Offset) := by
    rw [hpc5, e18, e19, e20']
  refine mid_step hn hS (hbi hp b35_in_code (by rw [b35]; exact List.cons_ne_nil _ _)) x21 esp
    (fun w hw ↦ by rw [em] at hw; cases hw) hpc5' hb5 fun s6 hm6 hpc6 hb6 hk6 ↦ ?_
  have r6 : ∀ r ∈ calleeRegs, r ≠ .X25 → r ≠ .X27 → r ≠ .X28 → r ≠ .X29 →
      s6.data.regs.getXReg r = s.data.regs.getXReg r := fun r hr h25 h27 h28 h29 ↦ by
    rw [keep_reg hm6 (ek r hr), hreg5 r (callee_of_mem hr) h28 h27 h29, r4 r hr h29, r3 r hr,
      r2 r hr h25 h27]
  have gv : ∀ r ∈ calleeRegs, r ≠ .X25 → r ≠ .X27 → r ≠ .X28 → r ≠ .X29 →
      (s6.data.regs.getXReg r).toBitVec = (s.data.regs.getXReg r).toBitVec := fun r hr a b c d ↦ by
    rw [r6 r hr a b c d]
  have e23 : (s5.data.regs.getXReg .X23).toBitVec = BitVec.ofNat 64 (16 * np m0) := by
    rw [hreg5 .X23 rfl (by decide) (by decide) (by decide), r4 .X23 (by simp [calleeRegs]) (by decide),
      r3 .X23 (by simp [calleeRegs]), r2 .X23 (by simp [calleeRegs]) (by decide) (by decide)]
    exact hI.x23
  have e26 : (s5.data.regs.getXReg .X26).toBitVec = BitVec.ofNat 64 128 := by
    rw [hreg5 .X26 rfl (by decide) (by decide) (by decide), r4 .X26 (by simp [calleeRegs]) (by decide),
      r3 .X26 (by simp [calleeRegs]), r2 .X26 (by simp [calleeRegs]) (by decide) (by decide)]
    exact hI.x26
  have hc6 : (SBool.cmp .eq .W64 (.bin .add .W64 (.reg .X26) (.lit 64)) (.reg .X23)).eval
      (fE m0 s5.data) = decide (9 + 3 = np m0) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (s5.data.regs.getXReg .X26).toBitVec
      (BitVec.ofNat 64 64)) (s5.data.regs.getXReg .X23).toBitVec = _
    rw [add_apply, e26, e23, eq_apply]
    exact en_cond (t := 3) h14 (by omega)
  simp only [PcOk] at hpc6
  rw [hc6] at hpc6
  have hd6 : s6.data.dmem = s5.data.dmem := hm6.dmem_eq (fE_wf hS hb5.kept) em
  have hw6 : WordAt s6.data.dmem (fb m0 + BitVec.ofNat 64 8) 4096 := by
    rw [hd6]; exact word_out hn (by decide) hmem5 w8v
  have hw0 : WordAt s6.data.dmem (fb m0 + BitVec.ofNat 64 0) 8192 := by
    rw [hd6]; exact word_out hn (by decide) hmem5 w0v
  have hker6 : EWsAt s6.data.dmem (out m0) (KS m0 12).toList := by
    rw [hd6]; exact hker5
  have e25 : s6.data.regs.X25.toBitVec = pt m0 + BitVec.ofNat 64 128 := by
    rw [show s6.data.regs.X25 = s6.data.regs.getXReg .X25 from rfl, keep_reg hm6 (ek .X25
      (by simp [calleeRegs])), hreg5 .X25 rfl (by simp) (by simp) (by simp),
      r4 .X25 (by simp [calleeRegs]) (by simp), r3 .X25 (by simp [calleeRegs])]
    exact r2_25
  by_cases hlast : 9 + 3 = np m0
  · rw [decide_eq_true hlast] at hpc6
    simp only [↓reduceIte] at hpc6
    refine .done _ (Or.inl ⟨hpc6.trans (hp.label label_5_at), hb6, ?_, by rw [← hlast]; exact hker6⟩)
    rw [show s6.data.regs.X19 = s6.data.regs.getXReg .X19 from rfl,
      gv .X19 (by simp [calleeRegs]) (by simp) (by simp) (by simp) (by simp)]
    exact hI.x19
  · rw [decide_eq_false hlast] at hpc6
    simp only [Bool.false_eq_true, ↓reduceIte] at hpc6
    refine .done _ (Or.inr ⟨by rw [hpc6, Nat.add_assoc, b35_next], hb6, by omega, ?_, ?_, ?_, ?_, ?_,
      ?_, e25, ?_, hw6, fun _ ↦ hw0, hker6⟩)
    · rw [show s6.data.regs.X19 = s6.data.regs.getXReg .X19 from rfl,
        gv .X19 (by simp [calleeRegs]) (by simp) (by simp) (by simp) (by simp)]
      exact hI.x19
    · rw [show s6.data.regs.X20 = s6.data.regs.getXReg .X20 from rfl,
        gv .X20 (by simp [calleeRegs]) (by simp) (by simp) (by simp) (by simp)]
      exact hI.x20
    · rw [show s6.data.regs.X21 = s6.data.regs.getXReg .X21 from rfl,
        gv .X21 (by simp [calleeRegs]) (by simp) (by simp) (by simp) (by simp)]
      exact hI.x21
    · rw [show s6.data.regs.X22 = s6.data.regs.getXReg .X22 from rfl,
        r6 .X22 (by simp [calleeRegs]) (by simp) (by simp) (by simp) (by simp)]
      exact hI.x22
    · rw [show s6.data.regs.X23 = s6.data.regs.getXReg .X23 from rfl,
        gv .X23 (by simp [calleeRegs]) (by simp) (by simp) (by simp) (by simp)]
      exact hI.x23
    · rw [show s6.data.regs.X24 = s6.data.regs.getXReg .X24 from rfl,
        gv .X24 (by simp [calleeRegs]) (by simp) (by simp) (by simp) (by simp)]
      exact hI.x24
    · rw [show s6.data.regs.X26 = s6.data.regs.getXReg .X26 from rfl,
        gv .X26 (by simp [calleeRegs]) (by simp) (by simp) (by simp) (by simp)]
      exact hI.x26

/-- **Level 4** (`ℓ = 12`). -/
theorem level4 (hp : Placed code k)
    (hfill : Spec (Labels.label NativeRustcVmArm.Vm.ScaledFill.entryLabel) ScaledFillPre
      ScaledFillPost)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.ScaledMul.entryLabel) ScaledMulPre ScaledMulPost)
    {m0 : MachineData} (hpre : EqKernelScaledPre m0) (hle : 2 ^ np m0 ≤ len m0) {s : MachineState}
    (hpc : s.pc = Host.addrOf (k + b36Offset)) (hI : Lv m0 4 s.data) :
    Eventually (step1 Host.exe) (fun s' ↦ (s'.pc = Host.addrOf (k + b6Offset) ∧ Fin m0 s'.data) ∨
      (s'.pc = Host.addrOf (k + b43Offset) ∧ Lv m0 5 s'.data)) s := by
  have hn := nums hpre
  have hS : StackOk m0 816 := hpre.1
  have hlt := hI.lt
  have h14 := hn.np14
  have h2 := pow_le_len hle (show 12 < np m0 by omega)
  have hlen64 : len m0 < 2 ^ 64 := m0.regs.X3.toNat_lt
  obtain ⟨x15, x16, x17, x18, x19, x20, x21⟩ := l4_exits
  obtain ⟨f0, f1, f2, fmem, fsp, f25, fk, c1m, c1sp, c1x8, c1x9, c1k, c2m, c2sp, c2c, c2k,
    sm, ssp, sP, sQ, sk, em, esp, ek⟩ := l4_facts
  obtain ⟨-, -, -, -, -, -, -, -, hd19, ht20, -, -⟩ := loops_ok
  refine fill_step hpre hn hfill (hbi hp b36_in_code (by rw [b36]; exact List.cons_ne_nil _ _)) x15
    rfl f0 f1 f2 fmem fsp (l := 12) (by omega) hpc hI.body hI.x20 ⟨?_, trivial⟩
    fun s2 hpc2 hb2 hscl2 hreg2 hkeep2 ↦ ?_
  · show s.data.regs.X25.toBitVec = pt m0 + BitVec.ofNat 64 (16 * 12) + BitVec.ofInt 64 (-64)
    rw [hI.x25, ofInt_negc _ _ 64 (-64) rfl (by decide) (by omega)]
  have r2 : ∀ r ∈ calleeRegs, r ≠ .X25 → s2.data.regs.getXReg r = s.data.regs.getXReg r :=
    fun r hr h1 ↦ UInt64.toBitVec_inj.mp (hreg2 r _ (callee_of_mem hr) (fk r hr h1))
  have r2_25 : s2.data.regs.X25.toBitVec = pt m0 + BitVec.ofNat 64 128 := by
    rw [show s2.data.regs.X25 = s2.data.regs.getXReg .X25 from rfl, hreg2 .X25 _ rfl f25]
    show pt m0 + BitVec.ofNat 64 (16 * 12) + BitVec.ofInt 64 (-64) = _
    rw [ofInt_negc _ _ 64 (-64) rfl (by decide) (by omega)]
  have hpc2' : s2.pc = Host.addrOf (k + b37Offset) := by rw [hpc2, Nat.add_assoc, b36_next]
  have wN2 : WordAt s2.data.dmem (fb m0 + BitVec.ofNat 64 8) 4096 :=
    word_fill hn (by decide) hkeep2 hI.w8
  have ldN : (Sym.load 0 8 8).eval (fE m0 s2.data) = BitVec.ofNat 64 4096 := load_frame wN2
  refine mid_step hn hS (hbi hp b37_in_code (by rw [b37]; exact List.cons_ne_nil _ _)) x16 c1sp
    (fun w hw ↦ by rw [c1m] at hw; cases hw) hpc2' hb2 fun s3 hm3 hpc3 hb3 hk3 ↦ ?_
  have r3 : ∀ r ∈ calleeRegs, s3.data.regs.getXReg r = s2.data.regs.getXReg r :=
    fun r hr ↦ keep_reg hm3 (c1k r hr)
  have e22 : (s2.data.regs.getXReg .X22).toBitVec = BitVec.ofNat 64 (len m0) := by
    rw [r2 .X22 (by simp [calleeRegs]) (by simp), show s.data.regs.getXReg .X22 = s.data.regs.X22
      from rfl, hI.x22]
    apply BitVec.eq_of_toNat_eq; simp
  have hc3 : (SBool.cmp .ult .W64 (.reg .X22) (.load 0 8 8)).eval (fE m0 s2.data) = false := by
    show CmpOp.apply .ult .W64 (s2.data.regs.getXReg .X22).toBitVec
      ((Sym.load 0 8 8).eval (fE m0 s2.data)) = false
    rw [ldN, e22]
    exact ult_false (by decide) (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen64]; omega)
  simp only [PcOk] at hpc3
  rw [hc3] at hpc3
  simp only [Bool.false_eq_true, ↓reduceIte] at hpc3
  have x8v : (s3.data.regs.getXReg .X8).toBitVec = BitVec.ofNat 64 (len m0) - BitVec.ofNat 64 4096 := by
    rw [hm3.regs .X8 _ c1x8]
    show BinOp.apply .sub .W64 (s2.data.regs.getXReg .X22).toBitVec
      ((Sym.load 0 8 8).eval (fE m0 s2.data)) = _
    rw [sub_apply, e22, ldN]
  have x9v : (s3.data.regs.getXReg .X9).toBitVec = BitVec.ofNat 64 4096 := by
    rw [hm3.regs .X9 _ c1x9, ldN]
  refine mid_step hn hS (hbi hp b38_in_code (by rw [b38]; exact List.cons_ne_nil _ _)) x17 c2sp
    (fun w hw ↦ by rw [c2m] at hw; cases hw) (by rw [hpc3, Nat.add_assoc, b37_next]) hb3
    fun s4 hm4 hpc4 hb4 hk4 ↦ ?_
  have r4 : ∀ r ∈ calleeRegs, r ≠ .X27 → s4.data.regs.getXReg r = s3.data.regs.getXReg r :=
    fun r hr h ↦ keep_reg hm4 (c2k r hr h)
  have hite : (Sym.ite (.cmp .ult .W64 (.reg .X8) (.reg .X9)) (.reg .X8) (.reg .X9)).eval
      (fE m0 s3.data) = BitVec.ofNat 64 4096 := by
    rw [ite_apply]
    show (if CmpOp.apply .ult .W64 (s3.data.regs.getXReg .X8).toBitVec
      (s3.data.regs.getXReg .X9).toBitVec = true
      then (s3.data.regs.getXReg .X8).toBitVec else (s3.data.regs.getXReg .X9).toBitVec) = _
    rw [x8v, x9v]
    exact count_eval (by decide) (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen64]; omega)
  have hc4 : (SBool.cmp .eq .W64 (.ite (.cmp .ult .W64 (.reg .X8) (.reg .X9)) (.reg .X8) (.reg .X9))
      (.lit 0)).eval (fE m0 s3.data) = false := by
    show CmpOp.apply .eq .W64 ((Sym.ite (.cmp .ult .W64 (.reg .X8) (.reg .X9)) (.reg .X8)
      (.reg .X9)).eval (fE m0 s3.data)) (BitVec.ofNat 64 0) = false
    rw [hite]
    exact eq_false_of_ne (ofNat_ne (by decide) (by decide) (by decide))
  simp only [PcOk] at hpc4
  rw [hc4] at hpc4
  simp only [Bool.false_eq_true, ↓reduceIte] at hpc4
  have xCv : (s4.data.regs.getXReg .X27).toBitVec = BitVec.ofNat 64 (2 ^ 12) := by
    rw [hm4.regs .X27 _ c2c, hite]
    rfl
  have hd34 : s4.data.dmem = s2.data.dmem := by
    exact (hm4.dmem_eq (fE_wf hS hb3.kept) c2m).trans (hm3.dmem_eq (fE_wf hS hb2.kept) c1m)
  have w8v : WordAt s4.data.dmem (fb m0 + BitVec.ofNat 64 8) 4096 := by
    rw [hd34]; exact word_fill hn (by decide) hkeep2 hI.w8
  have w0v : WordAt s4.data.dmem (fb m0 + BitVec.ofNat 64 0) 8192 := by
    rw [hd34]; exact word_fill hn (by decide) hkeep2 (hI.w0 (by decide))
  have hk4' : ∀ p, ¬((fb m0).toNat ≤ p.toNat ∧ p.toNat < (fb m0).toNat + 16) →
      s4.data.dmem.get? p = s2.data.dmem.get? p := fun p _ ↦ by rw [hd34]
  have hker4 : EWsAt s4.data.dmem (out m0) (KS m0 12).toList :=
    out_keep hn (by rw [length_KS m0 (by decide) (by omega)]; omega) hk4'
      (ker_fill hn (by rw [length_KS m0 (by decide) (by omega)]; omega) hkeep2 hI.ker)
  have hscl4 := scl_keep hn hk4' hscl2
  have e20 : s4.data.regs.X20.toBitVec = sc m0 := by
    rw [show s4.data.regs.X20 = s4.data.regs.getXReg .X20 from rfl, r4 .X20 (by simp [calleeRegs]) (by decide),
      r3 .X20 (by simp [calleeRegs]), r2 .X20 (by simp [calleeRegs]) (by decide)]
    exact hI.x20
  have e21 : s4.data.regs.X21.toBitVec = out m0 := by
    rw [show s4.data.regs.X21 = s4.data.regs.getXReg .X21 from rfl, r4 .X21 (by simp [calleeRegs]) (by decide),
      r3 .X21 (by simp [calleeRegs]), r2 .X21 (by simp [calleeRegs]) (by decide)]
    exact hI.x21
  have hoS : (Sym.un (.ubfm 56 55) .W64 (.reg .X24)).eval (fE m0 s4.data) =
      BitVec.ofNat 64 (16 * 2 ^ 12) := by
    show UnOp.apply (.ubfm 56 55) .W64 (s4.data.regs.getXReg .X24).toBitVec = _
    rw [ubfm_shl _ (by decide) (by decide), r4 .X24 (by simp [calleeRegs]) (by decide),
      r3 .X24 (by simp [calleeRegs]), r2 .X24 (by simp [calleeRegs]) (by decide),
      show s.data.regs.getXReg .X24 = s.data.regs.X24 from rfl, hI.x24, shl256 8 (by decide)]
    rfl
  have hpc4' : s4.pc = Host.addrOf (k + b39Offset) := by rw [hpc4, Nat.add_assoc, b38_next]
  have e18 : k + b39Offset + b39.length = k + b40Offset := by rw [Nat.add_assoc, b39_next]
  have e19 : k + b40Offset + b40.length = k + b41Offset := by rw [Nat.add_assoc, b40_next]
  have e20' : k + b41Offset + b41.length = k + b42Offset := by rw [Nat.add_assoc, b41_next]
  refine Eventually.bind (su_loop hpre hn hle hmul (P := .X28) (Q := .X29) (C := .X27)
    (by simp [calleeRegs]) (by simp [calleeRegs]) (by simp [calleeRegs]) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp) (hbi hp b39_in_code (by rw [b39]; exact List.cons_ne_nil _ _))
    (by rw [e18]; exact hbi hp b40_in_code (by rw [b40]; exact List.cons_ne_nil _ _))
    (by rw [e18, e19]; exact hbi hp b41_in_code (by rw [b41]; exact List.cons_ne_nil _ _))
    (by rw [e18]; exact hp.label label_30_at)
    x18 sm ssp sP sQ sk x19 hd19 x20 ht20 (l := 12) (by decide) (by omega) hpc4' hb4 hker4 e20 e21
    xCv hoS hscl4) fun s5 ⟨hpc5, hb5, hker5, hreg5, hmem5⟩ ↦ ?_
  have hpc5' : s5.pc = Host.addrOf (k + b42Offset) := by
    rw [hpc5, e18, e19, e20']
  refine mid_step hn hS (hbi hp b42_in_code (by rw [b42]; exact List.cons_ne_nil _ _)) x21 esp
    (fun w hw ↦ by rw [em] at hw; cases hw) hpc5' hb5 fun s6 hm6 hpc6 hb6 hk6 ↦ ?_
  have r6 : ∀ r ∈ calleeRegs, r ≠ .X25 → r ≠ .X28 → r ≠ .X29 → r ≠ .X27 →
      s6.data.regs.getXReg r = s.data.regs.getXReg r := fun r hr h25 hP hQ hC ↦ by
    rw [keep_reg hm6 (ek r hr), hreg5 r (callee_of_mem hr) hP hQ hC, r4 r hr hC, r3 r hr,
      r2 r hr h25]
  have gv : ∀ r ∈ calleeRegs, r ≠ .X25 → r ≠ .X28 → r ≠ .X29 → r ≠ .X27 →
      (s6.data.regs.getXReg r).toBitVec = (s.data.regs.getXReg r).toBitVec := fun r hr a b c d ↦ by
    rw [r6 r hr a b c d]
  have hd6 : s6.data.dmem = s5.data.dmem := hm6.dmem_eq (fE_wf hS hb5.kept) em
  have hker6 : EWsAt s6.data.dmem (out m0) (KS m0 13).toList := by
    rw [hd6]; exact hker5
  have e23 : (s5.data.regs.getXReg .X23).toBitVec = BitVec.ofNat 64 (16 * np m0) := by
    rw [hreg5 .X23 rfl (by decide) (by decide) (by decide), r4 .X23 (by simp [calleeRegs]) (by decide),
      r3 .X23 (by simp [calleeRegs]), r2 .X23 (by simp [calleeRegs]) (by decide)]
    exact hI.x23
  have e26 : (s5.data.regs.getXReg .X26).toBitVec = BitVec.ofNat 64 128 := by
    rw [hreg5 .X26 rfl (by decide) (by decide) (by decide), r4 .X26 (by simp [calleeRegs]) (by decide),
      r3 .X26 (by simp [calleeRegs]), r2 .X26 (by simp [calleeRegs]) (by decide)]
    exact hI.x26
  have hc6 : (SBool.cmp .eq .W64 (.bin .add .W64 (.reg .X26) (.lit 80)) (.reg .X23)).eval
      (fE m0 s5.data) = decide (9 + 4 = np m0) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (s5.data.regs.getXReg .X26).toBitVec
      (BitVec.ofNat 64 80)) (s5.data.regs.getXReg .X23).toBitVec = _
    rw [add_apply, e26, e23, eq_apply]
    exact en_cond (t := 4) h14 (by omega)
  simp only [PcOk] at hpc6
  rw [hc6] at hpc6
  have hw6 : WordAt s6.data.dmem (fb m0 + BitVec.ofNat 64 8) 4096 := by
    rw [hd6]; exact word_out hn (by decide) hmem5 w8v
  have hw0 : WordAt s6.data.dmem (fb m0 + BitVec.ofNat 64 0) 8192 := by
    rw [hd6]; exact word_out hn (by decide) hmem5 w0v
  have e25 : s6.data.regs.X25.toBitVec = pt m0 + BitVec.ofNat 64 128 := by
    rw [show s6.data.regs.X25 = s6.data.regs.getXReg .X25 from rfl, keep_reg hm6 (ek .X25
      (by simp [calleeRegs])), hreg5 .X25 rfl (by simp) (by simp) (by simp),
      r4 .X25 (by simp [calleeRegs]) (by simp), r3 .X25 (by simp [calleeRegs])]
    exact r2_25
  by_cases hlast : 9 + 4 = np m0
  · rw [decide_eq_true hlast] at hpc6
    simp only [↓reduceIte] at hpc6
    refine .done _ (Or.inl ⟨hpc6.trans (hp.label label_5_at), hb6, ?_, by rw [← hlast]; exact hker6⟩)
    rw [show s6.data.regs.X19 = s6.data.regs.getXReg .X19 from rfl,
      gv .X19 (by simp [calleeRegs]) (by simp) (by simp) (by simp) (by simp)]
    exact hI.x19
  · rw [decide_eq_false hlast] at hpc6
    simp only [Bool.false_eq_true, ↓reduceIte] at hpc6
    refine .done _ (Or.inr ⟨by rw [hpc6, Nat.add_assoc, b42_next], hb6, by omega, ?_, ?_, ?_, ?_, ?_,
      ?_, e25, ?_, hw6, fun _ ↦ hw0, hker6⟩)
    · rw [show s6.data.regs.X19 = s6.data.regs.getXReg .X19 from rfl,
        gv .X19 (by simp [calleeRegs]) (by simp) (by simp) (by simp) (by simp)]
      exact hI.x19
    · rw [show s6.data.regs.X20 = s6.data.regs.getXReg .X20 from rfl,
        gv .X20 (by simp [calleeRegs]) (by simp) (by simp) (by simp) (by simp)]
      exact hI.x20
    · rw [show s6.data.regs.X21 = s6.data.regs.getXReg .X21 from rfl,
        gv .X21 (by simp [calleeRegs]) (by simp) (by simp) (by simp) (by simp)]
      exact hI.x21
    · rw [show s6.data.regs.X22 = s6.data.regs.getXReg .X22 from rfl,
        r6 .X22 (by simp [calleeRegs]) (by simp) (by simp) (by simp) (by simp)]
      exact hI.x22
    · rw [show s6.data.regs.X23 = s6.data.regs.getXReg .X23 from rfl,
        gv .X23 (by simp [calleeRegs]) (by simp) (by simp) (by simp) (by simp)]
      exact hI.x23
    · rw [show s6.data.regs.X24 = s6.data.regs.getXReg .X24 from rfl,
        gv .X24 (by simp [calleeRegs]) (by simp) (by simp) (by simp) (by simp)]
      exact hI.x24
    · rw [show s6.data.regs.X26 = s6.data.regs.getXReg .X26 from rfl,
        gv .X26 (by simp [calleeRegs]) (by simp) (by simp) (by simp) (by simp)]
      exact hI.x26

/-- **Level 5** (`ℓ = 13`). -/
theorem level5 (hp : Placed code k)
    (hfill : Spec (Labels.label NativeRustcVmArm.Vm.ScaledFill.entryLabel) ScaledFillPre
      ScaledFillPost)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.ScaledMul.entryLabel) ScaledMulPre ScaledMulPost)
    {m0 : MachineData} (hpre : EqKernelScaledPre m0) (hle : 2 ^ np m0 ≤ len m0) {s : MachineState}
    (hpc : s.pc = Host.addrOf (k + b43Offset)) (hI : Lv m0 5 s.data) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + b6Offset) ∧ Fin m0 s'.data) s := by
  have hn := nums hpre
  have hS : StackOk m0 816 := hpre.1
  have hlt := hI.lt
  have h14 := hn.np14
  have h2 := pow_le_len hle (show 13 < np m0 by omega)
  have hlen64 : len m0 < 2 ^ 64 := m0.regs.X3.toNat_lt
  obtain ⟨x15, x16, x17, x18, x19, x20, x21⟩ := l5_exits
  obtain ⟨f0, f1, f2, fmem, fsp, f25, fk, c1m, c1sp, c1x8, c1x9, c1k, c2m, c2sp, c2c, c2k,
    sm, ssp, sP, sQ, sk, em, esp, ek⟩ := l5_facts
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hd19, ht20⟩ := loops_ok
  refine fill_step hpre hn hfill (hbi hp b43_in_code (by rw [b43]; exact List.cons_ne_nil _ _)) x15
    rfl f0 f1 f2 fmem fsp (l := 13) (by omega) hpc hI.body hI.x20 ⟨?_, trivial⟩
    fun s2 hpc2 hb2 hscl2 hreg2 hkeep2 ↦ ?_
  · show s.data.regs.X25.toBitVec = pt m0 + BitVec.ofNat 64 (16 * 13) + BitVec.ofInt 64 (-80)
    rw [hI.x25, ofInt_negc _ _ 80 (-80) rfl (by decide) (by omega)]
  have r2 : ∀ r ∈ calleeRegs, r ≠ .X25 → s2.data.regs.getXReg r = s.data.regs.getXReg r :=
    fun r hr h1 ↦ UInt64.toBitVec_inj.mp (hreg2 r _ (callee_of_mem hr) (fk r hr h1))
  have r2_25 : s2.data.regs.X25.toBitVec = pt m0 + BitVec.ofNat 64 128 := by
    rw [show s2.data.regs.X25 = s2.data.regs.getXReg .X25 from rfl, hreg2 .X25 _ rfl f25]
    show pt m0 + BitVec.ofNat 64 (16 * 13) + BitVec.ofInt 64 (-80) = _
    rw [ofInt_negc _ _ 80 (-80) rfl (by decide) (by omega)]
  have hpc2' : s2.pc = Host.addrOf (k + b44Offset) := by rw [hpc2, Nat.add_assoc, b43_next]
  have wN2 : WordAt s2.data.dmem (fb m0 + BitVec.ofNat 64 0) 8192 :=
    word_fill hn (by decide) hkeep2 (hI.w0 (by decide))
  have ldN : (Sym.load 0 0 8).eval (fE m0 s2.data) = BitVec.ofNat 64 8192 := load_frame wN2
  refine mid_step hn hS (hbi hp b44_in_code (by rw [b44]; exact List.cons_ne_nil _ _)) x16 c1sp
    (fun w hw ↦ by rw [c1m] at hw; cases hw) hpc2' hb2 fun s3 hm3 hpc3 hb3 hk3 ↦ ?_
  have r3 : ∀ r ∈ calleeRegs, s3.data.regs.getXReg r = s2.data.regs.getXReg r :=
    fun r hr ↦ keep_reg hm3 (c1k r hr)
  have e22 : (s2.data.regs.getXReg .X22).toBitVec = BitVec.ofNat 64 (len m0) := by
    rw [r2 .X22 (by simp [calleeRegs]) (by simp), show s.data.regs.getXReg .X22 = s.data.regs.X22
      from rfl, hI.x22]
    apply BitVec.eq_of_toNat_eq; simp
  have hc3 : (SBool.cmp .ult .W64 (.reg .X22) (.load 0 0 8)).eval (fE m0 s2.data) = false := by
    show CmpOp.apply .ult .W64 (s2.data.regs.getXReg .X22).toBitVec
      ((Sym.load 0 0 8).eval (fE m0 s2.data)) = false
    rw [ldN, e22]
    exact ult_false (by decide) (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen64]; omega)
  simp only [PcOk] at hpc3
  rw [hc3] at hpc3
  simp only [Bool.false_eq_true, ↓reduceIte] at hpc3
  have x8v : (s3.data.regs.getXReg .X8).toBitVec = BitVec.ofNat 64 (len m0) - BitVec.ofNat 64 8192 := by
    rw [hm3.regs .X8 _ c1x8]
    show BinOp.apply .sub .W64 (s2.data.regs.getXReg .X22).toBitVec
      ((Sym.load 0 0 8).eval (fE m0 s2.data)) = _
    rw [sub_apply, e22, ldN]
  have x9v : (s3.data.regs.getXReg .X9).toBitVec = BitVec.ofNat 64 8192 := by
    rw [hm3.regs .X9 _ c1x9, ldN]
  refine mid_step hn hS (hbi hp b45_in_code (by rw [b45]; exact List.cons_ne_nil _ _)) x17 c2sp
    (fun w hw ↦ by rw [c2m] at hw; cases hw) (by rw [hpc3, Nat.add_assoc, b44_next]) hb3
    fun s4 hm4 hpc4 hb4 hk4 ↦ ?_
  have r4 : ∀ r ∈ calleeRegs, r ≠ .X22 → s4.data.regs.getXReg r = s3.data.regs.getXReg r :=
    fun r hr h ↦ keep_reg hm4 (c2k r hr h)
  have hite : (Sym.ite (.cmp .ult .W64 (.reg .X8) (.reg .X9)) (.reg .X8) (.reg .X9)).eval
      (fE m0 s3.data) = BitVec.ofNat 64 8192 := by
    rw [ite_apply]
    show (if CmpOp.apply .ult .W64 (s3.data.regs.getXReg .X8).toBitVec
      (s3.data.regs.getXReg .X9).toBitVec = true
      then (s3.data.regs.getXReg .X8).toBitVec else (s3.data.regs.getXReg .X9).toBitVec) = _
    rw [x8v, x9v]
    exact count_eval (by decide) (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen64]; omega)
  have hc4 : (SBool.cmp .eq .W64 (.ite (.cmp .ult .W64 (.reg .X8) (.reg .X9)) (.reg .X8) (.reg .X9))
      (.lit 0)).eval (fE m0 s3.data) = false := by
    show CmpOp.apply .eq .W64 ((Sym.ite (.cmp .ult .W64 (.reg .X8) (.reg .X9)) (.reg .X8)
      (.reg .X9)).eval (fE m0 s3.data)) (BitVec.ofNat 64 0) = false
    rw [hite]
    exact eq_false_of_ne (ofNat_ne (by decide) (by decide) (by decide))
  simp only [PcOk] at hpc4
  rw [hc4] at hpc4
  simp only [Bool.false_eq_true, ↓reduceIte] at hpc4
  have xCv : (s4.data.regs.getXReg .X22).toBitVec = BitVec.ofNat 64 (2 ^ 13) := by
    rw [hm4.regs .X22 _ c2c, hite]
    rfl
  have hd34 : s4.data.dmem = s2.data.dmem := by
    exact (hm4.dmem_eq (fE_wf hS hb3.kept) c2m).trans (hm3.dmem_eq (fE_wf hS hb2.kept) c1m)
  have w8v : WordAt s4.data.dmem (fb m0 + BitVec.ofNat 64 8) 4096 := by
    rw [hd34]; exact word_fill hn (by decide) hkeep2 hI.w8
  have w0v : WordAt s4.data.dmem (fb m0 + BitVec.ofNat 64 0) 8192 := by
    rw [hd34]; exact word_fill hn (by decide) hkeep2 (hI.w0 (by decide))
  have hk4' : ∀ p, ¬((fb m0).toNat ≤ p.toNat ∧ p.toNat < (fb m0).toNat + 16) →
      s4.data.dmem.get? p = s2.data.dmem.get? p := fun p _ ↦ by rw [hd34]
  have hker4 : EWsAt s4.data.dmem (out m0) (KS m0 13).toList :=
    out_keep hn (by rw [length_KS m0 (by decide) (by omega)]; omega) hk4'
      (ker_fill hn (by rw [length_KS m0 (by decide) (by omega)]; omega) hkeep2 hI.ker)
  have hscl4 := scl_keep hn hk4' hscl2
  have e20 : s4.data.regs.X20.toBitVec = sc m0 := by
    rw [show s4.data.regs.X20 = s4.data.regs.getXReg .X20 from rfl, r4 .X20 (by simp [calleeRegs]) (by decide),
      r3 .X20 (by simp [calleeRegs]), r2 .X20 (by simp [calleeRegs]) (by decide)]
    exact hI.x20
  have e21 : s4.data.regs.X21.toBitVec = out m0 := by
    rw [show s4.data.regs.X21 = s4.data.regs.getXReg .X21 from rfl, r4 .X21 (by simp [calleeRegs]) (by decide),
      r3 .X21 (by simp [calleeRegs]), r2 .X21 (by simp [calleeRegs]) (by decide)]
    exact hI.x21
  have hoS : (Sym.un (.ubfm 55 54) .W64 (.reg .X24)).eval (fE m0 s4.data) =
      BitVec.ofNat 64 (16 * 2 ^ 13) := by
    show UnOp.apply (.ubfm 55 54) .W64 (s4.data.regs.getXReg .X24).toBitVec = _
    rw [ubfm_shl _ (by decide) (by decide), r4 .X24 (by simp [calleeRegs]) (by decide),
      r3 .X24 (by simp [calleeRegs]), r2 .X24 (by simp [calleeRegs]) (by decide),
      show s.data.regs.getXReg .X24 = s.data.regs.X24 from rfl, hI.x24, shl256 9 (by decide)]
    rfl
  have hpc4' : s4.pc = Host.addrOf (k + b46Offset) := by rw [hpc4, Nat.add_assoc, b45_next]
  have e18 : k + b46Offset + b46.length = k + b47Offset := by rw [Nat.add_assoc, b46_next]
  have e19 : k + b47Offset + b47.length = k + b48Offset := by rw [Nat.add_assoc, b47_next]
  have e20' : k + b48Offset + b48.length = k + b49Offset := by rw [Nat.add_assoc, b48_next]
  refine Eventually.bind (su_loop hpre hn hle hmul (P := .X21) (Q := .X23) (C := .X22)
    (by simp [calleeRegs]) (by simp [calleeRegs]) (by simp [calleeRegs]) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp) (hbi hp b46_in_code (by rw [b46]; exact List.cons_ne_nil _ _))
    (by rw [e18]; exact hbi hp b47_in_code (by rw [b47]; exact List.cons_ne_nil _ _))
    (by rw [e18, e19]; exact hbi hp b48_in_code (by rw [b48]; exact List.cons_ne_nil _ _))
    (by rw [e18]; exact hp.label label_35_at)
    x18 sm ssp sP sQ sk x19 hd19 x20 ht20 (l := 13) (by decide) (by omega) hpc4' hb4 hker4 e20 e21
    xCv hoS hscl4) fun s5 ⟨hpc5, hb5, hker5, hreg5, hmem5⟩ ↦ ?_
  have hpc5' : s5.pc = Host.addrOf (k + b49Offset) := by
    rw [hpc5, e18, e19, e20']
  refine mid_step hn hS (hbi hp b49_in_code (by rw [b49]; exact List.cons_ne_nil _ _)) x21 esp
    (fun w hw ↦ by rw [em] at hw; cases hw) hpc5' hb5 fun s6 hm6 hpc6 hb6 hk6 ↦ ?_
  have r6 : ∀ r ∈ calleeRegs, r ≠ .X25 → r ≠ .X21 → r ≠ .X23 → r ≠ .X22 →
      s6.data.regs.getXReg r = s.data.regs.getXReg r := fun r hr h25 hP hQ hC ↦ by
    rw [keep_reg hm6 (ek r hr), hreg5 r (callee_of_mem hr) hP hQ hC, r4 r hr hC, r3 r hr,
      r2 r hr h25]
  have gv : ∀ r ∈ calleeRegs, r ≠ .X25 → r ≠ .X21 → r ≠ .X23 → r ≠ .X22 →
      (s6.data.regs.getXReg r).toBitVec = (s.data.regs.getXReg r).toBitVec := fun r hr a b c d ↦ by
    rw [r6 r hr a b c d]
  have hd6 : s6.data.dmem = s5.data.dmem := hm6.dmem_eq (fE_wf hS hb5.kept) em
  have hker6 : EWsAt s6.data.dmem (out m0) (KS m0 14).toList := by
    rw [hd6]; exact hker5
  simp only [PcOk] at hpc6
  have hn14 : np m0 = 14 := by omega
  refine .done _ ⟨hpc6.trans (hp.label label_5_at), hb6, ?_, by rw [hn14]; exact hker6⟩
  rw [show s6.data.regs.X19 = s6.data.regs.getXReg .X19 from rfl,
    gv .X19 (by simp [calleeRegs]) (by simp) (by simp) (by simp) (by simp)]
  exact hI.x19

end

end NativeRustcVmArm.Field.EqKernelScaled
