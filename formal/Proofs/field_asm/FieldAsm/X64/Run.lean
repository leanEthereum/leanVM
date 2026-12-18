module

public import FieldAsm.X64.Lanes

/-!
# Running a straight-line fragment

`field_step` runs one instruction of a fragment: its result becomes the next state's register.

After the last one, `field_keeps` discharges the frame register by register.

`field_eval` then evaluates the registers on the inputs, and `field_limb` closes a limb of an `E` product.
-/

@[expose] public section

namespace FieldAsm.X64

open LeanVM.Parameters FieldAsm.Statement FieldAsm.Statement.X64

/-- One directive that falls through to `s'`, from which the rest of the fragment runs. -/
theorem wp_step [Host] {d : Directive} {p : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} (s' : MachineData)
    (h : ∀ r next jmp post, (next s').All post → (d.interp s r next jmp).All post)
    (hp : Program.wp p Q E s') : Program.wp (d :: p) Q E s := by
  refine Program.wp_cons fun k hk => Host.eventually_of_interp (p := []) hk (h _ _ _ _ ?_)
  exact Or.inl ⟨rfl, hp⟩

/-- The empty fragment ends where it starts. -/
theorem wp_nil [Host] {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    (h : Q s) : Program.wp [] Q E s :=
  fun _ _ => Eventually.done _ (Or.inl ⟨by simp, h⟩)

/-- One directive whose next state depends on a value it leaves undefined, as `test` leaves `af`. -/
theorem wp_undef [Host] {d : Directive} {p : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {α : Type} (s' : α → MachineData)
    (h : ∀ r next jmp post, (∀ a, (next (s' a)).All post) → (d.interp s r next jmp).All post)
    (hp : ∀ a, Program.wp p Q E (s' a)) : Program.wp (d :: p) Q E s := by
  refine Program.wp_cons fun k hk => Host.eventually_of_interp (p := []) hk (h _ _ _ _ fun a => ?_)
  exact Or.inl ⟨rfl, hp a⟩

/-- A conditional jump: taken, it leaves the fragment at its label's address; otherwise the rest runs. -/
theorem wp_jcc [Host] {cc : CondCode} {l : Label} {p : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData}
    (h : if cc.interp s.status then E (label l) s else Program.wp p Q E s) :
    Program.wp (.instr (.regular .W64 .W64 (.jcc cc l)) :: p) Q E s := by
  refine Program.wp_cons fun k hk => Host.eventually_of_interp (p := []) hk ?_
  simp only [Directive.interp, Instr.interp, Operation.interp, Effects.All]
  split
  · simp only [‹cc.interp s.status = true›] at h
    exact Or.inr h
  · simp only [‹¬cc.interp s.status = true›] at h
    exact Or.inl ⟨rfl, h⟩

/-- Writing a full register leaves the others. -/
private theorem _root_.RegZmms.get512_set512 (z : RegZmms) (r r' : RegMm) (v : BitVec 512) :
    (z.set512 r v).get512 r' = if r = r' then v else z.get512 r' := by
  cases r <;> cases r' <;> rfl

/-- Reading an xmm register after a VEX write of one. -/
theorem get_setAvxReg (s : MachineData) (r r' : RegMm) (v : BitVec 128) :
    (s.setAvxReg (.xmm r) v).zmms.get (.xmm r') = if r = r' then v else s.zmms.get (.xmm r') := by
  by_cases h : r = r'
  · subst h
    ext i hi
    simp only [AvxWidth.bits] at hi
    simp [MachineData.setAvxReg, RegZmms.get, RegZmms.set, RegZmms.get512_set512, AvxReg.base,
      BitVec.take, show i < 512 by omega, hi]
  · simp [MachineData.setAvxReg, RegZmms.get, RegZmms.set, RegZmms.get512_set512, AvxReg.base, h]

/-- Reading a zmm register after a write of one. -/
theorem get_setAvxReg_zmm (s : MachineData) (r r' : RegMm) (v : BitVec 512) :
    (s.setAvxReg (.zmm r) v).zmms.get (.zmm r') = if r = r' then v else s.zmms.get (.zmm r') := by
  simp only [MachineData.setAvxReg, RegZmms.get, RegZmms.set, RegZmms.get512_set512, AvxReg.base]
  split <;> simp [BitVec.take]

/-- Reading an xmm register after a write of a zmm one: its low block. -/
theorem get_xmm_setAvxReg_zmm (s : MachineData) (r r' : RegMm) (v : BitVec 512) :
    (s.setAvxReg (.zmm r) v).zmms.get (.xmm r') = if r = r' then v.lane 128 0 else s.zmms.get (.xmm r') := by
  simp only [MachineData.setAvxReg, RegZmms.get, RegZmms.set, RegZmms.get512_set512, AvxReg.base]
  split <;> simp [BitVec.take, BitVec.lane]

/-- Reading a ymm register after a VEX write of one. -/
theorem get_setAvxReg_ymm (s : MachineData) (r r' : RegMm) (v : BitVec 256) :
    (s.setAvxReg (.ymm r) v).zmms.get (.ymm r') = if r = r' then v else s.zmms.get (.ymm r') := by
  simp only [MachineData.setAvxReg, RegZmms.get, RegZmms.set, RegZmms.get512_set512, AvxReg.base]
  split
  · ext i hi
    simp only [AvxWidth.bits] at hi
    simp [BitVec.take, show i < 512 by omega, BitVec.getLsbD_eq_getElem hi]
  · rfl

/-- Reading an xmm register after a VEX write of a ymm one: its low block. -/
theorem get_xmm_setAvxReg_ymm (s : MachineData) (r r' : RegMm) (v : BitVec 256) :
    (s.setAvxReg (.ymm r) v).zmms.get (.xmm r') = if r = r' then v.lane 128 0 else s.zmms.get (.xmm r') := by
  simp only [MachineData.setAvxReg, RegZmms.get, RegZmms.set, RegZmms.get512_set512, AvxReg.base]
  split
  · ext i hi
    simp only [AvxWidth.bits] at hi
    simp [BitVec.take, BitVec.lane, show i < 512 by omega]
  · rfl

/-- Reading a zmm register after a VEX write of a ymm one: the value, zero-extended. -/
theorem get_zmm_setAvxReg_ymm (s : MachineData) (r r' : RegMm) (v : BitVec 256) :
    (s.setAvxReg (.ymm r) v).zmms.get (.zmm r') = if r = r' then v.zeroExtend 512 else s.zmms.get (.zmm r') := by
  simp only [MachineData.setAvxReg, RegZmms.get, RegZmms.set, RegZmms.get512_set512, AvxReg.base]
  split <;> simp [BitVec.take]

/-- An xmm register is the low block of its zmm register. -/
theorem xmm_eq_lane (s : MachineData) (r : RegMm) : s.zmms.get (.xmm r) = (s.zmms.get (.zmm r)).lane 128 0 := by
  simp [RegZmms.get, AvxReg.base, BitVec.take, BitVec.lane]

/-- A write of a zmm register leaves the others. -/
private theorem get512_setAvxReg_zmm (s : MachineData) (r r' : RegMm) (v : BitVec 512) (h : r ≠ r') :
    (s.setAvxReg (.zmm r) v).zmms.get512 r' = s.zmms.get512 r' := by
  simp [MachineData.setAvxReg, RegZmms.set, RegZmms.get512_set512, h]

/-- A write of a vector register leaves the general registers. -/
theorem regs_setAvxReg (s : MachineData) {w : AvxWidth} (r : AvxReg w) (v : w.type) :
    (s.setAvxReg r v).regs = s.regs := rfl

/-- A write of a vector register leaves the memory. -/
theorem dmem_setAvxReg (s : MachineData) {w : AvxWidth} (r : AvxReg w) (v : w.type) :
    (s.setAvxReg r v).dmem = s.dmem := rfl

/-- A VEX write of a ymm register leaves the other full registers. -/
theorem get512_setAvxReg_ymm (s : MachineData) (r r' : RegMm) (v : BitVec 256) (h : r ≠ r') :
    (s.setAvxReg (.ymm r) v).zmms.get512 r' = s.zmms.get512 r' := by
  simp [MachineData.setAvxReg, RegZmms.set, RegZmms.get512_set512, h]

/-- A VEX write of an xmm register leaves the other full registers. -/
theorem get512_setAvxReg (s : MachineData) (r r' : RegMm) (v : BitVec 128) (h : r ≠ r') :
    (s.setAvxReg (.xmm r) v).zmms.get512 r' = s.zmms.get512 r' := by
  simp [MachineData.setAvxReg, RegZmms.set, RegZmms.get512_set512, h]

end FieldAsm.X64

namespace FieldAsm.Statement.X64.Keeps

/-- Nothing has changed yet. -/
theorem refl (writes : List RegMm) (s : MachineData) : Keeps writes s s :=
  ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

/-- A write of a listed register keeps the frame. -/
theorem set {writes : List RegMm} {s s' : MachineData} {r : RegMm} {v : BitVec 128}
    (h : Keeps writes s s') (hr : r ∈ writes) : Keeps writes s (s'.setAvxReg (.xmm r) v) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, h3, h4, fun r' hr' => ?_⟩
  rw [FieldAsm.X64.get512_setAvxReg _ _ _ _ (by rintro rfl; exact hr' hr), h5 r' hr']

/-- A write of a listed zmm register keeps the frame. -/
theorem setZmm {writes : List RegMm} {s s' : MachineData} {r : RegMm} {v : BitVec 512}
    (h : Keeps writes s s') (hr : r ∈ writes) : Keeps writes s (s'.setAvxReg (.zmm r) v) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, h3, h4, fun r' hr' => ?_⟩
  rw [FieldAsm.X64.get512_setAvxReg_zmm _ _ _ _ (by rintro rfl; exact hr' hr), h5 r' hr']

/-- A VEX write of a listed ymm register keeps the frame. -/
theorem setYmm {writes : List RegMm} {s s' : MachineData} {r : RegMm} {v : BitVec 256}
    (h : Keeps writes s s') (hr : r ∈ writes) : Keeps writes s (s'.setAvxReg (.ymm r) v) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, h3, h4, fun r' hr' => ?_⟩
  rw [FieldAsm.X64.get512_setAvxReg_ymm _ _ _ _ (by rintro rfl; exact hr' hr), h5 r' hr']

/-- Two runs in turn keep the frame of a list that holds both lists. -/
theorem trans {w w' ws : List RegMm} {s s' s'' : MachineData} (h : Keeps w s s') (h' : Keeps w' s' s'')
    (hw : w ⊆ ws) (hw' : w' ⊆ ws) : Keeps ws s s'' :=
  ⟨by rw [h'.1, h.1], by rw [h'.2.1, h.2.1], by rw [h'.2.2.1, h.2.2.1], by rw [h'.2.2.2.1, h.2.2.2.1],
    fun r hr => by rw [h'.2.2.2.2 r fun h => hr (hw' h), h.2.2.2.2 r fun h => hr (hw h)]⟩

end FieldAsm.Statement.X64.Keeps

namespace FieldAsm.X64

open LeanVM.Parameters FieldAsm.Statement FieldAsm.Statement.X64

/-- Runs the next instruction: its result is the next state's register. -/
scoped macro "field_step" : tactic => `(tactic| (
  refine wp_step ?s (fun r next jmp post hn => ?h) ?p
  case h =>
    simp only [Directive.interp, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp,
      MachineData.setAvx, Effects.All, ConstExpr.interp, get_setAvxReg, get_setAvxReg_zmm, get_xmm_setAvxReg_zmm,
      get_setAvxReg_ymm, get_xmm_setAvxReg_ymm, get_zmm_setAvxReg_ymm,
      Int64.toBitVec_ofNat, BitVec.take, reduceCtorEq, eq_self, ite_true, ite_false] at hn ⊢
    exact hn))

/-- Discharges the frame of a run of listed register writes. -/
scoped macro "field_keeps" : tactic => `(tactic| (
  repeat (first | with_reducible refine Keeps.set ?_ (by simp) | with_reducible refine Keeps.setZmm ?_ (by simp) |
    with_reducible refine Keeps.setYmm ?_ (by simp))
  exact Keeps.refl _ _))

/-- Cancels the terms two sums of `K` products' lanes share. -/
scoped macro "field_cancel" : tactic => `(tactic| (
  ac_nf
  all_goals simp only [xor_xor_cancel_left, BitVec.xor_self, BitVec.xor_zero]))

/-- Closes a limb: both sides become sums of `K` products' lanes, which cancel in pairs. -/
scoped syntax "field_limb" (ppSpace ident)? : tactic

scoped macro_rules
  | `(tactic| field_limb $c:ident) => `(tactic| (simp only [$c:ident]; field_limb))
  | `(tactic| field_limb) => `(tactic| (
    simp only [clmul_xor_left, clmul_xor_right, high_xor, low_xor, reduceBV_xor, ← lane_mul, ofK, lane_add,
      UInt64.toBitVec_xor, lane_mul_zero, BitVec.xor_zero, BitVec.zero_xor, lane_mul_comm]
    try field_cancel))

/-- Evaluates the registers a run of `field_step` left, from the inputs `hs`. -/
scoped macro "field_eval" " [" hs:ident,* "]" : tactic => `(tactic| (
  simp only [xmm, get_setAvxReg, reduceCtorEq, ite_false, ite_true, BitVec.reduceExtractLsb', shuffleDwords_swap,
    q2_xor, clmulLanes_lo, clmulLanes_hi, clmulLanes_hl, ternaryLogic_xor3, unpackQwords_lo, unpackQwords_hi,
    mapLanes_q2, shuffle_spill, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceLT, low_q2,
    $[$hs:ident],*]))

end FieldAsm.X64
