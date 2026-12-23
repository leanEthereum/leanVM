module

public import Elf.X64.Sym.Sound.Data
public import Elf.X64.Sym.Sound.VecOps

open Kraken.X64 (Operation)

/-!
# BMI instructions are sound

`OpOk` for `SHLX`, `SHRX`, `SARX`, `RORX`, `ANDN`, `MULX`, `POPCNT` and `LZCNT`: the symbolic step's operands, values
and flags are Kraken's, whatever Kraken chooses for the flags it leaves undefined. Ported from
Tom Wambsgans's pull request 909.
-/

namespace NativeRustcX64.Sym

public section

variable [Kraken.Labels] {env : Env} {w : Width}

omit [Kraken.Labels] in
/-- A shift count of width `w` is the register of that width's, masked. -/
theorem shiftCount_low (w : Width) (y : BitVec 64) :
    shiftCount w y = (low w y).toNat &&& shiftMask w := by
  have h5 : ∀ x : Nat, x &&& 0x1f = x % 2 ^ 5 := fun x => Nat.and_two_pow_sub_one_eq_mod x 5
  have h6 : ∀ x : Nat, x &&& 0x3f = x % 2 ^ 6 := fun x => Nat.and_two_pow_sub_one_eq_mod x 6
  unfold shiftCount
  cases w <;> simp only [shiftMask, toNat_low, Width.bits, h5, h6] <;> omega

omit [Kraken.Labels] in
theorem ofInt_mul_unsigned {n : Nat} (x y : BitVec n) :
    BitVec.ofInt n (x.unsigned * y.unsigned) = x * y := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.unsigned, BitVec.toNat_mul, ← Int.natCast_mul, BitVec.ofInt_natCast,
    BitVec.toNat_ofNat]

/-- The flags of `ANDN`: CF clear, OF clear, ZF and SF of the result. -/
theorem flagsOk_andn {r : Sym} {v : w.type} (hr : r.eval env = ext w v) (st : StatusFlags) :
    FlagsOk env (logicFlags w r) { st with cf := false, zf := v == 0, sf := v.msb, of := false } := by
  refine ⟨fun b hb => ?_, fun b hb => ?_, fun b hb => ?_, fun b hb => ?_⟩ <;> cases hb
  · rfl
  · rw [eval_mkCmp]
    simp only [CmpOp.apply, hr, low_ext, Sym.eval, low_zero]
    rfl
  · rw [eval_mkMsb, hr, low_ext]
  · rfl

/-- A shift by a register count whose value is `F` of the source and the masked count. -/
theorem shiftX_ok (op : BinOp) (F : w.type → Nat → w.type)
    (hF : ∀ x y, op.apply w x y = ext w (F (low w x) (shiftCount w y))) {dst : Reg w}
    {src : RegOrMem w} {cnt : Reg w} {S S' : SState} {x : Exit} {m : MachineData}
    (hwf : env.WFRo) (hm : Match env S m) (h : Step.shiftX op dst src cnt S = some (S', x))
    (p : Std.Rco Int64) :
    (src.interp m p (fun a s =>
      Kraken.Effects.done ⟨s.setReg dst (F a ((s.regs.get cnt).toNat &&& shiftMask w)), p.upper⟩)).AllEnv env
      (fun st => Match env S' st.data ∧ PcOk env x p.upper st) := by
  simp only [Step.shiftX, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨a, ha, n, hn, h⟩ := h
  obtain ⟨hS, rfl⟩ := step_write h
  refine hm.readRM hwf ha p (done_fall (hm.setR hS ?_))
  rw [eval_mkBin, hF, hm.getR hn, shiftCount_low]

theorem ok_shlx (dst : Reg w) (src : RegOrMem w) (cnt : Reg w) : OpOk env (.shlx dst src cnt) :=
  fun _ _ _ _ p hwf hm h _ => by
    cases w <;> exact shiftX_ok .shl (· <<< ·) (fun _ _ => rfl) hwf hm h p

theorem ok_shrx (dst : Reg w) (src : RegOrMem w) (cnt : Reg w) : OpOk env (.shrx dst src cnt) :=
  fun _ _ _ _ p hwf hm h _ => by
    cases w <;> exact shiftX_ok .shr (·.ushiftRight ·) (fun _ _ => rfl) hwf hm h p

theorem ok_sarx (dst : Reg w) (src : RegOrMem w) (cnt : Reg w) : OpOk env (.sarx dst src cnt) :=
  fun _ _ _ _ p hwf hm h _ => by
    cases w <;> exact shiftX_ok .sar (·.sshiftRight ·) (fun _ _ => rfl) hwf hm h p

theorem ok_rorx (dst : Reg w) (src : RegOrMem w) (imm : ConstExpr) : OpOk env (.rorx dst src imm) := by
  intro S S' x m p hwf hm h _
  change Step.rorx dst src imm S = some (S', x) at h
  simp only [Step.rorx, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨a, ha, k, hk, h⟩ := h
  obtain ⟨hS, rfl⟩ := step_write h
  obtain ⟨i, rfl, rfl⟩ := imm8_spec hk
  unfold Operation.interp
  refine hm.readRM hwf ha p ?_
  refine done_fall (hm.setR hS ?_)
  have hk' : (low .W8 (BitVec.ofNat 64 (i.toBitVec.take 8).toNat)).toNat = (i.toBitVec.take 8).toNat := by
    rw [toNat_low, BitVec.toNat_ofNat]
    have := (i.toBitVec.take 8).isLt
    simp only [Width.bits] at this ⊢
    omega
  rw [eval_mkBin]
  simp only [BinOp.apply, shiftCount, Sym.eval, hk']
  cases w <;> rfl

/-- `PDEP`/`PEXT`: the value is `F` of the source and the mask. -/
theorem bitsX_ok (op : BinOp) (F : w.type → w.type → w.type)
    (hF : ∀ x y, op.apply w x y = ext w (F (low w x) (low w y))) {dst src : Reg w}
    {mask : RegOrMem w} {S S' : SState} {x : Exit} {m : MachineData} (hwf : env.WFRo)
    (hm : Match env S m) (h : Step.bitsX op dst src mask S = some (S', x)) (p : Std.Rco Int64) :
    (mask.interp m p (fun y s => Kraken.Effects.done ⟨s.setReg dst (F (s.regs.get src) y), p.upper⟩)).AllEnv env
      (fun st => Match env S' st.data ∧ PcOk env x p.upper st) := by
  simp only [Step.bitsX, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨y, hy, a, ha, h⟩ := h
  obtain ⟨hS, rfl⟩ := step_write h
  refine hm.readRM hwf hy p (done_fall (hm.setR hS ?_))
  rw [eval_mkBin, hF, hm.getR ha]

theorem ok_pdep (dst src : Reg w) (mask : RegOrMem w) : OpOk env (.pdep dst src mask) :=
  fun _ _ _ _ p hwf hm h _ => bitsX_ok .pdep (·.pdep ·) (fun _ _ => rfl) hwf hm h p

theorem ok_pext (dst src : Reg w) (mask : RegOrMem w) : OpOk env (.pext dst src mask) :=
  fun _ _ _ _ p hwf hm h _ => bitsX_ok .pext (·.pext ·) (fun _ _ => rfl) hwf hm h p

theorem ok_andn (dst src1 : Reg w) (src2 : RegOrMem w) : OpOk env (.andn dst src1 src2) := by
  intro S S' x m p hwf hm h _
  change Step.andn dst src1 src2 S = some (S', x) at h
  simp only [Step.andn, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨b, hb, a, ha, h⟩ := h
  obtain ⟨hS, rfl⟩ := step_write h
  have hr : (mkBin .and w (mkUn .not w a) b).eval env =
      ext w (~~~m.regs.get src1 &&& low w (b.eval env)) := by
    rw [eval_mkBin, eval_mkUn, hm.getR ha]
    simp only [BinOp.apply, UnOp.apply, low_ext]
  unfold Operation.interp
  refine hm.readRM hwf hb p ?_
  exact fun st => done_fall ((hm.setFlags (logicFlags w _) (flagsOk_andn hr st)).setR hS hr)

omit [Kraken.Labels] in
theorem take8_low (w : Width) (y : BitVec 64) : (low w y).take 8 = low .W8 y := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.take, BitVec.extractLsb'_toNat, Nat.shiftRight_zero, toNat_low]
  cases w <;> simp only [Width.bits] <;> omega

/-- The flags of `BZHI`: CF `cf`, OF clear, ZF and SF of the result. -/
theorem flagsOk_bmi {r : Sym} {v : w.type} (hr : r.eval env = ext w v) {cf : SBool} {c : Bool}
    (hc : c = cf.eval env) (st : StatusFlags) :
    FlagsOk env (resultFlags w r (some cf) (some (.lit false)))
      { st with cf := c, zf := v == 0, sf := v.msb, of := false } := by
  refine ⟨fun b hb => ?_, fun b hb => ?_, fun b hb => ?_, fun b hb => ?_⟩ <;> cases hb
  · exact hc
  · rw [eval_mkCmp]
    simp only [CmpOp.apply, hr, low_ext, Sym.eval, low_zero]
    rfl
  · rw [eval_mkMsb, hr, low_ext]
  · rfl

theorem ok_bzhi (dst : Reg w) (src : RegOrMem w) (index : Reg w) : OpOk env (.bzhi dst src index) := by
  intro S S' x m p hwf hm h _
  change Step.bzhi dst src index S = some (S', x) at h
  simp only [Step.bzhi, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨a, ha, n, hn, h⟩ := h
  obtain ⟨hS, rfl⟩ := step_write h
  have h8 : (m.regs.get index).take 8 = low .W8 (n.eval env) := by rw [hm.getR hn, take8_low]
  have hr : (mkBin .bzhi w a n).eval env = ext w
      (((low w (a.eval env)).setWidth ((m.regs.get index).take 8).toNat).setWidth w.bits) := by
    rw [eval_mkBin, h8]
    rfl
  have hc : decide (w.bits ≤ ((m.regs.get index).take 8).toNat) =
      (mkNot (mkCmp .ult .W8 n (.lit w.bits))).eval env := by
    have hb : (low .W8 (BitVec.ofNat 64 w.bits)).toNat = w.bits := by cases w <;> rfl
    rw [eval_mkNot, eval_mkCmp, h8]
    simp only [CmpOp.apply, Sym.eval, BitVec.ult, hb]
    by_cases hx : (low .W8 (n.eval env)).toNat < w.bits
    · simp only [hx, decide_true, Bool.not_true, decide_eq_false_iff_not, Nat.not_le]
    · simp only [hx, decide_false, Bool.not_false, decide_eq_true_eq]
      omega
  unfold Operation.interp
  refine hm.readRM hwf ha p ?_
  exact fun st => done_fall ((hm.setFlags _ (flagsOk_bmi hr hc st)).setR hS hr)

theorem ok_mulx (hi lo : Reg w) (src : RegOrMem w) : OpOk env (.mulx hi lo src) := by
  intro S S' x m p hwf hm h _
  change Step.mulx hi lo src S = some (S', x) at h
  simp only [Step.mulx, Option.bind_eq_bind, Option.bind_eq_some_iff, fall, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨a, ha, b, hb, S₁, hS₁, S₂, hS₂, rfl, rfl⟩ := h
  unfold Operation.interp
  refine hm.readRM hwf ha p ?_
  have h₁ : (mkBin .mul w a b).eval env = ext w (BitVec.ofInt w.bits
      ((low w (a.eval env)).unsigned * (m.regs.get (.low .rdx w)).unsigned)) := by
    rw [eval_mkBin, hm.getR hb, ofInt_mul_unsigned]
    rfl
  have h₂ : (mkBin .mulhi w a b).eval env = ext w (BitVec.ofInt w.bits
      (((low w (a.eval env)).unsigned * (m.regs.get (.low .rdx w)).unsigned) >>> w.bits)) := by
    rw [eval_mkBin, hm.getR hb]
    rfl
  exact done_fall ((hm.setR hS₁ h₁).setR hS₂ h₂)

theorem ok_popcnt (dst : Reg w) (src : RegOrMem w) : OpOk env (.popcnt dst src) := by
  intro S S' x m p hwf hm h _
  change Step.count .popcnt dst src S = some (S', x) at h
  simp only [Step.count, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨a, ha, h⟩ := h
  obtain ⟨hS, rfl⟩ := step_write h
  unfold Operation.interp
  refine hm.readRM hwf ha p ?_
  have hv : (mkUn .popcnt w a).eval env = ext w (low w (a.eval env)).cpop := by rw [eval_mkUn]; rfl
  exact done_fall ((hm.setFlags _ (flagsOk_unknown
    ⟨false, false, false, low w (a.eval env) == 0, false, false⟩)).setR hS hv)

theorem ok_lzcnt (dst : Reg w) (src : RegOrMem w) : OpOk env (.lzcnt dst src) := by
  intro S S' x m p hwf hm h _
  change Step.count .clz dst src S = some (S', x) at h
  simp only [Step.count, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨a, ha, h⟩ := h
  obtain ⟨hS, rfl⟩ := step_write h
  unfold Operation.interp
  refine hm.readRM hwf ha p ?_
  have hv : (mkUn .clz w a).eval env = ext w (low w (a.eval env)).clz := by rw [eval_mkUn]; rfl
  exact fun st => done_fall ((hm.setFlags _ (flagsOk_unknown
    ⟨low w (a.eval env) == 0, st.pf, st.af, (low w (a.eval env)).clz == 0, st.sf, st.of⟩)).setR hS hv)

theorem ok_tzcnt (dst : Reg w) (src : RegOrMem w) : OpOk env (.tzcnt dst src) := by
  intro S S' x m p hwf hm h _
  change Step.count .ctz dst src S = some (S', x) at h
  simp only [Step.count, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨a, ha, h⟩ := h
  obtain ⟨hS, rfl⟩ := step_write h
  unfold Operation.interp
  refine hm.readRM hwf ha p ?_
  have hv : (mkUn .ctz w a).eval env = ext w (low w (a.eval env)).ctz := by rw [eval_mkUn]; rfl
  exact fun st => done_fall ((hm.setFlags _ (flagsOk_unknown
    ⟨low w (a.eval env) == 0, st.pf, st.af, (low w (a.eval env)).ctz == 0, st.sf, st.of⟩)).setR hS hv)

theorem bsr_ok_32 {r : Reg64} {src : RegOrMem Width.W32}
    {S S' : SState} {m : MachineData} (hwf : env.WFRo) (hm : Match env S m) (p : Std.Rco Int64)
    (h : Step.bsr (.low r Width.W32) src S = some (S', Exit.fall)) :
    (Operation.bsr (.low r Width.W32) src |>.interp p m (fun m' => .done ⟨m', p.upper⟩)
      (fun a m' => .done ⟨m', a⟩)).AllEnv env (fun st => Match env S' st.data ∧ PcOk env Exit.fall p.upper st) := by
  simp only [Step.bsr, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨a, ha, old, hold, S₁, hS1, hfall⟩ := h
  simp only [fall, Option.some.injEq, Prod.mk.injEq, and_true] at hfall
  subst hfall
  simp only [SState.setR] at hS1
  cases hS1
  have hold' : S.reg r = some old := by simpa [SState.getR] using hold
  have hr := hm.regs r old hold'
  unfold Operation.interp
  refine hm.readRM hwf ha p fun st => ?_
  refine ⟨?_, rfl⟩
  have hcz : (mkCmp .eq Width.W32 a (.lit 0)).eval env = (low Width.W32 (a.eval env) == 0) := by
    rw [eval_mkCmp]
    simp only [CmpOp.apply, Sym.eval, low_zero]
    rfl
  have hf : FlagsOk env ⟨none, some (mkCmp .eq Width.W32 a (.lit 0)), none, none⟩
      { st with zf := low Width.W32 (a.eval env) == 0 } :=
    ⟨nofun, fun b hb => by cases hb; exact hcz.symm, nofun, nofun⟩
  have hm1 := (hm.setFlags _ hf).set64 r (v := some (mkIte (mkCmp .eq Width.W32 a (.lit 0)) old (mkUn .bsr Width.W32 a)))
    (x := if (low Width.W32 (a.eval env) == 0) = true then m.regs.get64 r else
      ext Width.W32 (BitVec.ofNat Width.W32.bits (Width.W32.bits - 1) - (low Width.W32 (a.eval env)).clz)) (fun u hu => by
    cases hu
    rw [eval_mkIte, hcz, eval_mkUn, ← hr]
    split <;> rfl)
  refine Eq.mp (congrArg (fun x => Match env _ x) ?_) hm1
  by_cases hz : low Width.W32 (a.eval env) = 0
  · simp [hz, set64_get64_self]
  · simp only [MachineData.setReg, Reg64s.set, ext, beq_iff_eq, hz, ↓reduceIte]

theorem bsr_ok_64 {r : Reg64} {src : RegOrMem Width.W64}
    {S S' : SState} {m : MachineData} (hwf : env.WFRo) (hm : Match env S m) (p : Std.Rco Int64)
    (h : Step.bsr (.low r Width.W64) src S = some (S', Exit.fall)) :
    (Operation.bsr (.low r Width.W64) src |>.interp p m (fun m' => .done ⟨m', p.upper⟩)
      (fun a m' => .done ⟨m', a⟩)).AllEnv env (fun st => Match env S' st.data ∧ PcOk env Exit.fall p.upper st) := by
  simp only [Step.bsr, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨a, ha, old, hold, S₁, hS1, hfall⟩ := h
  simp only [fall, Option.some.injEq, Prod.mk.injEq, and_true] at hfall
  subst hfall
  simp only [SState.setR] at hS1
  cases hS1
  have hold' : S.reg r = some old := by simpa [SState.getR] using hold
  have hr := hm.regs r old hold'
  unfold Operation.interp
  refine hm.readRM hwf ha p fun st => ?_
  refine ⟨?_, rfl⟩
  have hcz : (mkCmp .eq Width.W64 a (.lit 0)).eval env = (low Width.W64 (a.eval env) == 0) := by
    rw [eval_mkCmp]
    simp only [CmpOp.apply, Sym.eval, low_zero]
    rfl
  have hf : FlagsOk env ⟨none, some (mkCmp .eq Width.W64 a (.lit 0)), none, none⟩
      { st with zf := low Width.W64 (a.eval env) == 0 } :=
    ⟨nofun, fun b hb => by cases hb; exact hcz.symm, nofun, nofun⟩
  have hm1 := (hm.setFlags _ hf).set64 r (v := some (mkIte (mkCmp .eq Width.W64 a (.lit 0)) old (mkUn .bsr Width.W64 a)))
    (x := if (low Width.W64 (a.eval env) == 0) = true then m.regs.get64 r else
      ext Width.W64 (BitVec.ofNat Width.W64.bits (Width.W64.bits - 1) - (low Width.W64 (a.eval env)).clz)) (fun u hu => by
    cases hu
    rw [eval_mkIte, hcz, eval_mkUn, ← hr]
    split <;> rfl)
  refine Eq.mp (congrArg (fun x => Match env _ x) ?_) hm1
  by_cases hz : low Width.W64 (a.eval env) = 0
  · simp [hz, set64_get64_self]
  · simp only [MachineData.setReg, Reg64s.set, ext, beq_iff_eq, hz, ↓reduceIte]
    simp

theorem ok_bsr (dst : Reg w) (src : RegOrMem w) : OpOk env (.bsr dst src) := by
  intro S S' x m p hwf hm h _
  change Step.bsr dst src S = some (S', x) at h
  cases dst with
  | low r _ =>
    cases w with
    | W8 => cases h
    | W16 => cases h
    | W32 =>
      have hx : x = Exit.fall := by
        simp only [Step.bsr, Option.bind_eq_bind, Option.bind_eq_some_iff, fall, Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨_, _, _, _, _, _, _, rfl⟩ := h
        rfl
      subst hx
      exact bsr_ok_32 hwf hm p h
    | W64 =>
      have hx : x = Exit.fall := by
        simp only [Step.bsr, Option.bind_eq_bind, Option.bind_eq_some_iff, fall, Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨_, _, _, _, _, _, _, rfl⟩ := h
        rfl
      subst hx
      exact bsr_ok_64 hwf hm p h
  | _ => cases h

theorem eval_eq_zero (a : Sym) : (mkCmp .eq w a (.lit 0)).eval env = (low w (a.eval env) == 0) := by
  rw [eval_mkCmp]
  simp only [CmpOp.apply, Sym.eval, low_zero]
  rfl

theorem ok_blsr (dst : Reg w) (src : RegOrMem w) : OpOk env (.blsr dst src) := by
  intro S S' x m p hwf hm h _
  change Step.blsr dst src S = some (S', x) at h
  simp only [Step.blsr, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨a, ha, h⟩ := h
  obtain ⟨hS, rfl⟩ := step_write h
  have hr : (mkBin .and w a (mkBin .sub w a (.lit 1))).eval env =
      ext w (low w (a.eval env) &&& (low w (a.eval env) - 1)) := by
    rw [eval_mkBin, eval_mkBin]
    simp only [BinOp.apply, Sym.eval, low_ext, low_one]
    rfl
  unfold Operation.interp
  refine hm.readRM hwf ha p ?_
  exact fun st => done_fall ((hm.setFlags _ (flagsOk_bmi hr (eval_eq_zero a).symm st)).setR hS hr)

end

end NativeRustcX64.Sym
