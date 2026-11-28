module

public import X86.Sym.Sound.Data

/-!
# BMI and bit-count instructions are sound

`OpOk` for `SHLX`, `SHRX`, `SARX`, `RORX`, `ANDN`, `BLSR`, `BZHI`, `TZCNT`, `LZCNT`, `POPCNT`, `MULX` and `MOVBE`:
the symbolic step's operands, values and flags are Kraken's, whatever Kraken chooses for the flags it leaves
undefined.
-/

namespace X86.Sym

public section

variable [Labels] {env : Env} {w : Width}

omit [Labels] in
/-- A shift count of width `w` is the register of that width's, masked. -/
theorem shiftCount_low (w : Width) (y : BitVec 64) : shiftCount w y = (low w y).toNat &&& shiftMask w := by
  have h5 : ∀ x : Nat, x &&& 0x1f = x % 2 ^ 5 := fun x => Nat.and_two_pow_sub_one_eq_mod x 5
  have h6 : ∀ x : Nat, x &&& 0x3f = x % 2 ^ 6 := fun x => Nat.and_two_pow_sub_one_eq_mod x 6
  unfold shiftCount
  cases w <;> simp only [shiftMask, toNat_low, Width.bits, h5, h6] <;> omega

omit [Labels] in
theorem take8_low (w : Width) (y : BitVec 64) : (low w y).take 8 = low .W8 y := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.take, BitVec.extractLsb'_toNat, Nat.shiftRight_zero, toNat_low]
  cases w <;> simp only [Width.bits] <;> omega

omit [Labels] in
theorem ofInt_mul_unsigned {n : Nat} (x y : BitVec n) : BitVec.ofInt n (x.unsigned * y.unsigned) = x * y := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.unsigned, BitVec.toNat_mul, ← Int.natCast_mul, BitVec.ofInt_natCast, BitVec.toNat_ofNat]

/-- The flags of `ANDN`, `BLSR`, `BZHI`: CF `cf`, OF clear, ZF and SF of the result. -/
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

theorem eval_eq_zero (a : Sym) : (mkCmp .eq w a (.lit 0)).eval env = (low w (a.eval env) == 0) := by
  rw [eval_mkCmp]
  simp only [CmpOp.apply, Sym.eval, low_zero]
  rfl

/-- A shift by a register count whose value is `F` of the source and the masked count. -/
theorem shiftX_ok (op : BinOp) (F : w.type → Nat → w.type)
    (hF : ∀ x y, op.apply w x y = ext w (F (low w x) (shiftCount w y))) {dst : Reg w} {src : RegOrMem w}
    {cnt : Reg w} {S S' : SState} {x : Exit} {m : MachineData} (hwf : env.WF) (hm : Match env S m)
    (h : Step.shiftX op dst src cnt S = some (S', x)) (p : Std.Rco Int64) :
    (src.interp m p (fun a s => Effects.done
      ⟨s.setReg dst (F a ((s.regs.get cnt).toNat &&& shiftMask w)), p.upper⟩)).All
      (fun st => Match env S' st.data ∧ PcOk env x p.upper st) := by
  simp only [Step.shiftX, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨a, ha, n, hn, h⟩ := h
  obtain ⟨hS, rfl⟩ := step_write h
  refine hm.readRM hwf ha p (done_fall (hm.setR hS ?_))
  rw [eval_mkBin, hF, hm.getR hn, shiftCount_low]

theorem ok_shlx (dst : Reg w) (src : RegOrMem w) (cnt : Reg w) : OpOk env (.shlx dst src cnt) :=
  fun _ _ _ _ p hwf hm h _ => by cases w <;> exact shiftX_ok .shl (· <<< ·) (fun _ _ => rfl) hwf hm h p

theorem ok_shrx (dst : Reg w) (src : RegOrMem w) (cnt : Reg w) : OpOk env (.shrx dst src cnt) :=
  fun _ _ _ _ p hwf hm h _ => by cases w <;> exact shiftX_ok .shr (·.ushiftRight ·) (fun _ _ => rfl) hwf hm h p

theorem ok_sarx (dst : Reg w) (src : RegOrMem w) (cnt : Reg w) : OpOk env (.sarx dst src cnt) :=
  fun _ _ _ _ p hwf hm h _ => by cases w <;> exact shiftX_ok .sar (·.sshiftRight ·) (fun _ _ => rfl) hwf hm h p

theorem ok_rorx (dst : Reg w) (src : RegOrMem w) (imm : ConstExpr) : OpOk env (.rorx dst src imm) := by
  intro S S' x m p hwf hm h _
  change Step.rorx dst src imm S = some (S', x) at h
  simp only [Step.rorx, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨a, ha, k, hk, h⟩ := h
  obtain ⟨hS, rfl⟩ := step_write h
  unfold Operation.interp
  refine hm.readRM hwf ha p ?_
  refine done_fall (hm.setR hS ?_)
  have hk' : (low .W8 (BitVec.ofNat 64 k)).toNat = k := by
    have := immByte_lt hk
    rw [toNat_low, BitVec.toNat_ofNat]
    simp only [Width.bits]
    omega
  rw [eval_mkBin]
  simp only [BinOp.apply, shiftCount, Sym.eval, hk', immByte_toNat hk p]
  cases w <;> rfl

theorem ok_andn (dst src1 : Reg w) (src2 : RegOrMem w) : OpOk env (.andn dst src1 src2) := by
  intro S S' x m p hwf hm h _
  change Step.andn dst src1 src2 S = some (S', x) at h
  simp only [Step.andn, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨b, hb, a, ha, h⟩ := h
  obtain ⟨hS, rfl⟩ := step_write h
  have hr : (mkBin .and w (mkUn .not w a) b).eval env = ext w (~~~m.regs.get src1 &&& low w (b.eval env)) := by
    rw [eval_mkBin, eval_mkUn, hm.getR ha]
    simp only [BinOp.apply, UnOp.apply, low_ext]
  unfold Operation.interp
  refine hm.readRM hwf hb p ?_
  exact fun st => done_fall ((hm.setFlags (logicFlags w _) (flagsOk_bmi hr rfl st)).setR hS hr)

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

theorem ok_bzhi (dst : Reg w) (src : RegOrMem w) (index : Reg w) : OpOk env (.bzhi dst src index) := by
  intro S S' x m p hwf hm h _
  change Step.bzhi dst src index S = some (S', x) at h
  simp only [Step.bzhi, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨a, ha, n, hn, h⟩ := h
  obtain ⟨hS, rfl⟩ := step_write h
  have h8 : (m.regs.get index).take 8 = low .W8 (n.eval env) := by rw [hm.getR hn, take8_low]
  have hr : (mkBin .bzhi w a n).eval env = ext w (if ((m.regs.get index).take 8).toNat < w.bits
      then low w (a.eval env) &&& (((1 : w.type) <<< ((m.regs.get index).take 8).toNat) - 1)
      else low w (a.eval env)) := by
    rw [eval_mkBin, h8]
    rfl
  have hc : decide (((m.regs.get index).take 8).toNat ≥ w.bits) =
      (mkNot (mkCmp .ult .W8 n (.lit w.bits))).eval env := by
    have hb : (low .W8 (BitVec.ofNat 64 w.bits)).toNat = w.bits := by cases w <;> rfl
    rw [eval_mkNot, eval_mkCmp, h8]
    simp only [CmpOp.apply, Sym.eval, BitVec.ult, hb]
    by_cases hx : (low .W8 (n.eval env)).toNat < w.bits
    · simp only [hx, decide_true, Bool.not_true, ge_iff_le, decide_eq_false_iff_not, Nat.not_le]
    · simp only [hx, decide_false, Bool.not_false, ge_iff_le, decide_eq_true_eq]
      omega
  unfold Operation.interp
  refine hm.readRM hwf ha p ?_
  exact fun st => done_fall ((hm.setFlags _ (flagsOk_bmi hr hc st)).setR hS hr)

/-- `TZCNT`, `LZCNT`: the count `F` of the source. -/
theorem zcnt_ok (op : UnOp) (F : w.type → w.type) (hF : ∀ x, op.apply w x = ext w (F (low w x)))
    {dst : Reg w} {src : RegOrMem w} {S S' : SState} {x : Exit} {m : MachineData} (hwf : env.WF)
    (hm : Match env S m) (h : Step.zcnt op dst src S = some (S', x)) (p : Std.Rco Int64) :
    (src.interp m p (fun a s => undefined (fun (st : StatusFlags) => Effects.done
      ⟨{ (s.setReg dst (F a)) with status := { st with cf := a == 0, zf := F a == 0 } }, p.upper⟩))).All
      (fun st => Match env S' st.data ∧ PcOk env x p.upper st) := by
  simp only [Step.zcnt, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨a, ha, h⟩ := h
  obtain ⟨hS, rfl⟩ := step_write h
  have hr : (mkUn op w a).eval env = ext w (F (low w (a.eval env))) := by rw [eval_mkUn, hF]
  refine hm.readRM hwf ha p fun st => ?_
  have hf : FlagsOk env ⟨some (mkCmp .eq w a (.lit 0)), some (mkCmp .eq w (mkUn op w a) (.lit 0)), none, none⟩
      { st with cf := low w (a.eval env) == 0, zf := F (low w (a.eval env)) == 0 } := by
    refine ⟨fun b hb => ?_, fun b hb => ?_, nofun, nofun⟩ <;> cases hb
    · exact (eval_eq_zero a).symm
    · rw [eval_eq_zero, hr, low_ext]
  exact done_fall ((hm.setFlags _ hf).setR hS hr)

theorem ok_tzcnt (dst : Reg w) (src : RegOrMem w) : OpOk env (.tzcnt dst src) :=
  fun _ _ _ _ p hwf hm h _ => zcnt_ok .tzcnt BitVec.ctz (fun _ => rfl) hwf hm h p

theorem ok_lzcnt (dst : Reg w) (src : RegOrMem w) : OpOk env (.lzcnt dst src) :=
  fun _ _ _ _ p hwf hm h _ => zcnt_ok .lzcnt BitVec.clz (fun _ => rfl) hwf hm h p

theorem ok_popcnt (dst : Reg w) (src : RegOrMem w) : OpOk env (.popcnt dst src) := by
  intro S S' x m p hwf hm h _
  change Step.popcnt dst src S = some (S', x) at h
  simp only [Step.popcnt, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨a, ha, h⟩ := h
  obtain ⟨hS, rfl⟩ := step_write h
  unfold Operation.interp
  refine hm.readRM hwf ha p ?_
  have hf : FlagsOk env ⟨some (.lit false), some (mkCmp .eq w a (.lit 0)), some (.lit false), some (.lit false)⟩
      { cf := false, pf := false, af := false, zf := low w (a.eval env) == 0, sf := false, of := false } := by
    refine ⟨fun b hb => ?_, fun b hb => ?_, fun b hb => ?_, fun b hb => ?_⟩ <;> cases hb
    · rfl
    · exact (eval_eq_zero a).symm
    · rfl
    · rfl
  exact done_fall ((hm.setFlags _ hf).setR hS (by rw [eval_mkUn]; rfl))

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

theorem ok_movbe (dst : Dst w) (src : RegOrMem w) : OpOk env (.movbe dst src) := by
  intro S S' x m p hwf hm h _
  change Step.movbe dst src S = some (S', x) at h
  simp only [Step.movbe, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨a, ha, h⟩ := h
  obtain ⟨hS, rfl⟩ := step_write h
  unfold Operation.interp
  refine hm.readRM hwf ha p ?_
  exact hm.writeDst hwf hS (by rw [eval_mkUn]; rfl) p fun _ hm' => done_fall hm'

end

end X86.Sym
