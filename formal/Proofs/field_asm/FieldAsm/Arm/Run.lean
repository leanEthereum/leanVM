module

public import FieldAsm.Common.Quad
public import Bridge.FieldAsm.Statement.Arm

/-!
# Running a straight-line AArch64 fragment

`arm_step` runs one instruction of a fragment: its result becomes the next state's register.

After the last one, `arm_keeps` discharges the frame register by register.

`arm_eval` then evaluates the registers on the inputs, and `arm_limb` closes a limb of a product.
-/

@[expose] public section

namespace FieldAsm.Arm

open LeanVM.Parameters FieldAsm.Statement FieldAsm.Statement.Arm NativeRustcArm

/-- One directive that falls through to `s'`, from which the rest of the fragment runs. -/
theorem runs_step [Host] {d : Directive} {p : Program} {Q : MachineData → Prop} {s : MachineData}
    (s' : MachineData)
    (h : ∀ r next jmp post, (next s').All post → (d.interp s r next jmp).All post)
    (hp : Runs p s' Q) : Runs (d :: p) s Q := by
  intro k hk
  refine eventually_trans _ _ _ _ (Host.eventually_of_interp hk (h _ _ _ _ ?_)) fun _ hq => hq
  simp only [Effects.All]
  simpa only [List.length_cons, Nat.add_comm p.length 1, Nat.add_assoc] using hp (k + 1) hk.cons.2

/-- The empty fragment ends where it starts. -/
theorem runs_nil [Host] {Q : MachineData → Prop} {s : MachineData} (h : Q s) : Runs [] s Q :=
  fun _ _ => Eventually.done _ (by exact ⟨by simp, h⟩)

/-- Reading a vector register after a write of one. -/
theorem get_set (z : VRegs) (r r' : VReg) (v : BitVec 128) :
    (z.set r v).get r' = if r = r' then v else z.get r' := by
  by_cases h : r = r'
  · subst h; simp
  · simp [h, VRegs.get_set_of_ne _ (Ne.symm h)]

end FieldAsm.Arm

namespace FieldAsm.Statement.Arm.Keeps

open NativeRustcArm

/-- Registers `z` that agree with `z₀` outside `writes`. -/
def Frame (writes : List VReg) (z₀ z : VRegs) : Prop := ∀ r ∉ writes, z.get r = z₀.get r

/-- No register has changed yet. -/
theorem Frame.refl (writes : List VReg) (z : VRegs) : Frame writes z z := fun _ _ => rfl

/-- A write of a listed register keeps the frame. -/
theorem Frame.set {writes : List VReg} {z₀ z : VRegs} {r : VReg} {v : BitVec 128}
    (h : Frame writes z₀ z) (hr : r ∈ writes) : Frame writes z₀ (z.set r v) := fun r' hr' => by
  simp only [FieldAsm.Arm.get_set, show ¬r = r' from fun e => hr' (e ▸ hr), ↓reduceIte, h r' hr']

/-- A run that writes only vector registers, those of `writes`, keeps the frame. -/
theorem of_frame {writes : List VReg} {s : MachineData} {z : VRegs} (h : Frame writes s.vregs z) :
    Keeps writes s { regs := s.regs, vregs := z, status := s.status, dmem := s.dmem } :=
  ⟨rfl, rfl, rfl, h⟩


/-- The general registers are unchanged. -/
theorem regs {writes : List VReg} {s s' : MachineData} (h : Keeps writes s s') : s'.regs = s.regs := h.1

/-- The flags are unchanged. -/
theorem status {writes : List VReg} {s s' : MachineData} (h : Keeps writes s s') : s'.status = s.status := h.2.1

/-- Memory is unchanged. -/
theorem dmem {writes : List VReg} {s s' : MachineData} (h : Keeps writes s s') : s'.dmem = s.dmem := h.2.2.1

/-- A vector register outside the list is unchanged. -/
theorem get {writes : List VReg} {s s' : MachineData} (h : Keeps writes s s') (r : VReg) (hr : r ∉ writes) :
    s'.vregs.get r = s.vregs.get r := h.2.2.2 r hr

end FieldAsm.Statement.Arm.Keeps

namespace FieldAsm.Statement.Arm.KeepsGprs

open NativeRustcArm

/-- The frame from its parts. -/
theorem intro {g : List XReg} {w : List VReg} {s s' : MachineData}
    (hg : ∀ r ∉ g, s'.regs.getXReg r = s.regs.getXReg r) (hsp : s'.regs.SP = s.regs.SP)
    (hst : s'.status = s.status) (hd : s'.dmem = s.dmem) (hv : ∀ r ∉ w, s'.vregs.get r = s.vregs.get r) :
    KeepsGprs g w s s' :=
  ⟨hg, hsp, hst, hd, hv⟩

/-- A general register outside the list is unchanged. -/
theorem gpr {g : List XReg} {w : List VReg} {s s' : MachineData} (h : KeepsGprs g w s s') (r : XReg)
    (hr : r ∉ g) : s'.regs.getXReg r = s.regs.getXReg r := h.1 r hr

/-- The stack pointer is unchanged. -/
theorem sp {g : List XReg} {w : List VReg} {s s' : MachineData} (h : KeepsGprs g w s s') :
    s'.regs.SP = s.regs.SP := h.2.1

/-- The flags are unchanged. -/
theorem status {g : List XReg} {w : List VReg} {s s' : MachineData} (h : KeepsGprs g w s s') :
    s'.status = s.status := h.2.2.1

/-- Memory is unchanged. -/
theorem dmem {g : List XReg} {w : List VReg} {s s' : MachineData} (h : KeepsGprs g w s s') :
    s'.dmem = s.dmem := h.2.2.2.1

/-- A vector register outside the list is unchanged. -/
theorem get {g : List XReg} {w : List VReg} {s s' : MachineData} (h : KeepsGprs g w s s') (r : VReg)
    (hr : r ∉ w) : s'.vregs.get r = s.vregs.get r := h.2.2.2.2 r hr

/-- Nothing has changed yet. -/
theorem refl (g : List XReg) (w : List VReg) (s : MachineData) : KeepsGprs g w s s :=
  intro (fun _ _ => rfl) rfl rfl rfl fun _ _ => rfl

/-- `Keeps`' frame is within `KeepsGprs`'. -/
theorem of_keeps {w : List VReg} {s s' : MachineData} (g : List XReg) (h : Keeps w s s') : KeepsGprs g w s s' :=
  intro (fun _ _ => by rw [h.regs]) (by rw [h.regs]) h.status h.dmem h.get

/-- A frame within a larger one. -/
theorem mono {g g' : List XReg} {w w' : List VReg} {s s' : MachineData} (h : KeepsGprs g w s s')
    (hg : ∀ r ∈ g, r ∈ g') (hw : ∀ r ∈ w, r ∈ w') : KeepsGprs g' w' s s' :=
  intro (fun r hr => h.gpr r fun h => hr (hg r h)) h.sp h.status h.dmem fun r hr => h.get r fun h => hr (hw r h)

/-- Two runs in one frame. -/
theorem trans {g : List XReg} {w : List VReg} {s s' s'' : MachineData} (h : KeepsGprs g w s s')
    (h' : KeepsGprs g w s' s'') : KeepsGprs g w s s'' :=
  intro (fun r hr => by rw [h'.gpr r hr, h.gpr r hr]) (by rw [h'.sp, h.sp]) (by rw [h'.status, h.status])
    (by rw [h'.dmem, h.dmem]) fun r hr => by rw [h'.get r hr, h.get r hr]

end FieldAsm.Statement.Arm.KeepsGprs

namespace FieldAsm.Arm

open LeanVM.Parameters LeanVM.Fast.Field FieldAsm.Statement FieldAsm.Statement.Arm

/-- The low lane of `q2 h l` is `l`. -/
theorem lane0_q2 (h l : BitVec 64) : (q2 h l).lane 64 0 = l := BitVec.extractLsb'_append_eq_right

/-- The high lane of `q2 h l` is `h`. -/
theorem lane1_q2 (h l : BitVec 64) : (q2 h l).lane 64 1 = h := high_q2 h l

/-- The low lane is the low quadword. -/
theorem lane0_eq_low (v : BitVec 128) : v.lane 64 0 = low v := by
  ext i hi; simp [BitVec.lane, low]

/-- `EXT #8` of `[l, h]` by itself swaps the quadwords. -/
theorem ext8_q2 (h l : BitVec 64) : ((q2 h l ++ q2 h l) >>> (8 * 8)).take 128 = q2 l h := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.take, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append, getLsbD_q2]
  by_cases h1 : i < 64
  · simp [h1, hi, show ¬8 * 8 + i < 64 by omega, show 8 * 8 + i < 128 by omega, show 8 * 8 + i - 64 = i by omega]
  · simp [h1, hi, show ¬8 * 8 + i < 128 by omega, show 8 * 8 + i - 128 = i - 64 by omega,
      show ¬64 ≤ i - 64 by omega]

/-- The modulus's high lane. -/
theorem modulus_lane1 : modulus.lane 64 1 = 0x1B#64 := by decide

/-- The shifts of `a` that `x^4 + x^3 + x + 1` adds, as quadwords. -/
private theorem shifts_q2 (a : BitVec 64) :
    (a.zeroExtend 128 ^^^ a.zeroExtend 128 <<< 1 ^^^ a.zeroExtend 128 <<< 3 ^^^ a.zeroExtend 128 <<< 4) =
      q2 (a >>> 63 ^^^ a >>> 61 ^^^ a >>> 60) (a ^^^ a <<< 1 ^^^ a <<< 3 ^^^ a <<< 4) := by
  ext i hi
  rw [getElem_q2 _ _ _ hi]
  by_cases h : i < 64
  · simp [h, ← BitVec.getLsbD_eq_getElem, hi, show i - 1 < 128 by omega, show i - 3 < 128 by omega,
      show i - 4 < 128 by omega]
  · simp only [h, dite_false]
    simp [BitVec.getLsbD_of_ge a i (by omega), show 63 + (i - 64) = i - 1 by omega,
      show 61 + (i - 64) = i - 3 by omega, show 60 + (i - 64) = i - 4 by omega, show ¬i = 0 by omega,
      show ¬i < 3 by omega, show ¬i < 4 by omega]

/-- The carry-less product by `x^4 + x^3 + x + 1`: the shifts it adds, and what they carry past `x^63`. -/
theorem clmul_modulus (a : BitVec 64) :
    BitVec.clmul a 0x1B#64 = q2 (a >>> 63 ^^^ a >>> 61 ^^^ a >>> 60) (a ^^^ a <<< 1 ^^^ a <<< 3 ^^^ a <<< 4) := by
  rw [clmul_comm, clmul_eq_clmulWide, (clmulWide_add 5 59 _ _ _ : clmulWide 64 _ _ _ = _),
    show (0x1B#64) >>> 5 = 0 by decide, clmulWide_zero_left, ← shifts_q2]
  simp [clmulWide]

/-- The reduction of `d = hi x^64 + lo`: `hi * 0x1B = [t, c]`, `c * 0x1B = [u, 0]`, the low quadword `lo ^ t ^ u`. -/
theorem fold_eq_reduceBV (d : BitVec 128) :
    low (d ^^^ BitVec.clmul (d.lane 64 1) 0x1B#64 ^^^
      BitVec.clmul ((BitVec.clmul (d.lane 64 1) 0x1B#64).lane 64 1) 0x1B#64) = reduceBV (high d) (low d) := by
  rw [show d.lane 64 1 = high d from rfl, clmul_modulus, lane1_q2, clmul_modulus, low_xor, low_xor, low_q2, low_q2]
  simp only [reduceBV]

/-- Runs the next instruction: its result is the next state's register. -/
scoped macro "arm_step" : tactic => `(tactic| (
  refine runs_step ?s (fun r next jmp post hn => ?h) ?p
  case h =>
    simp only [Directive.interp, Instr.interp, Operation.interp, MachineData.setV, Effects.All] at hn ⊢
    exact hn))

/-- Discharges the frame of a run of listed vector register writes. -/
scoped macro "arm_keeps" : tactic => `(tactic| (
  refine Keeps.of_frame ?_
  repeat (with_reducible refine Keeps.Frame.set ?_ (by simp))
  exact Keeps.Frame.refl _ _))

/-- Evaluates the registers a run of `arm_step` left, from the inputs `hs`. -/
scoped macro "arm_eval" " [" hs:ident,* "]" : tactic => `(tactic| (
  simp only [vreg, get_set, reduceCtorEq, ↓reduceIte, lane0_q2, lane1_q2, ext8_q2, modulus_lane1,
    $[$hs:ident],*]))

/-- Closes a limb `c`: both sides become sums of `K` products' lanes, which cancel in pairs. -/
scoped macro "arm_limb" c:ident : tactic => `(tactic| (
  rw [lane0_eq_low, fold_eq_reduceBV]
  simp only [$c:ident, bits, clmul_xor_left, clmul_xor_right, high_xor, low_xor, reduceBV_xor, ← lane_mul, ofK,
    lane_add, UInt64.toBitVec_xor, lane_mul_zero, BitVec.xor_zero, BitVec.zero_xor, lane_mul_comm]
  try (ac_nf; all_goals simp only [xor_xor_cancel_left, BitVec.xor_self, BitVec.xor_zero])))

/-- Proves an `E` fragment's limbs once its inputs `hs` are known: runs it and closes each limb. -/
scoped macro "arm_e_close" code:ident hs:ident* : tactic => `(tactic| (
  simp only [$code:ident]
  repeat arm_step
  refine runs_nil ⟨?_, ?_, by arm_keeps⟩
  all_goals simp only [vreg, pair_eq_q2] at $[$hs]* ⊢
  · arm_eval [$[$hs],*]
    simp only [q2]
    congr 1
    · arm_limb mul_c1
    · arm_limb mul_c0
  · arm_eval [$[$hs],*]
    rw [← lane0_eq_low]
    arm_limb mul_c2))

end FieldAsm.Arm
