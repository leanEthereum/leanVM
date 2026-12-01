module

public import X86.Auto.ApMDefs
public import X86.Sym
public import X86.Pilot.ReduceMap

/-!
# `apply_map`: the square's terms evaluated

The binary squares each limb with `vpclmulqdq` on a zero-extended load, xors the two squares and doubles the second
(`add`, `shld`): the walk's terms as `cl`.
-/

namespace X86.Auto.ApM

open X86 X86.Sym X86.Model
open X86.Pilot.ReduceMap (add_self_shl)

@[expose] public section

theorem shld1 (hi lo : BitVec 64) :
    BitVec.setWidth Width.W64.bits (((hi.append lo) <<< 1).drop Width.W64.bits) = hi <<< 1 ||| lo >>> 63 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  have h64 : i < 64 := hi'
  simp only [Width.bits, BitVec.getLsbD_setWidth, BitVec.drop, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb']
  rcases Nat.eq_zero_or_pos i with rfl | hp
  · simp
    show (hi ++ lo).getLsbD 63 = lo.getLsbD 63
    rw [BitVec.getLsbD_append]
    simp
  · have h1 : ¬ (64 + i - 1 < 64) := by omega
    have h2 : 64 + i - 1 - 64 = i - 1 := by omega
    have h3 : lo.getLsbD (63 + i) = false := BitVec.getLsbD_of_ge lo (63 + i) (by omega)
    simp [h3, h64, show ¬ (i < 1) by omega, show 64 + i < 128 by omega]
    rw [BitVec.getLsbD_append]
    simp [show ¬ (63 + i < 64) by omega, show 63 + i - 64 = i - 1 by omega]

section
variable [Labels] (env : Env)

/-- The carry-less square of a limb, its lane `j`. -/
def clT (x : Sym) (j : Nat) : Sym :=
  Sym.vlane (VSym.un VUn.low AvxWidth.W128 (VSym.bin (VBin.clmul 0) AvxWidth.W128
    (VSym.lanes4 x (.lit 0) (.lit 0) (.lit 0)) (VSym.lanes4 x (.lit 0) (.lit 0) (.lit 0)))) j

theorem ev_clT (x : Sym) (j : Nat) : (clT x j).eval env = (cl (x.eval env)).extractLsb' (64 * j) 64 := by
  unfold clT cl
  have e1 : ∀ y : BitVec 64, vlow .W128 ((0#64 ++ 0#64 ++ (0#64 ++ y)).setWidth 512) = 0#64 ++ y :=
    fun y => vlow_W128_append (0#64 ++ 0#64) (0#64 ++ y)
  simp only [Sym.eval, VSym.eval, VUn.apply, VBin.apply, clmul, vlow_vext, BitVec.zeroExtend_eq_setWidth, e1]
  rw [lane_vext]

/-- The xor of two squares' lanes. -/
def xT (a b c d : Sym) (j : Nat) : Sym :=
  Sym.vlane (VSym.un VUn.low AvxWidth.W128 (VSym.bin VBin.xor AvxWidth.W128
    (VSym.lanes4 a b (.lit 0) (.lit 0)) (VSym.lanes4 c d (.lit 0) (.lit 0)))) j

theorem ev_xT (a b c d : Sym) :
    (xT a b c d 0).eval env = a.eval env ^^^ c.eval env ∧ (xT a b c d 1).eval env = b.eval env ^^^ d.eval env := by
  have e2 : ∀ y z : BitVec 64, vlow .W128 ((0#64 ++ 0#64 ++ (y ++ z)).setWidth 512) = y ++ z :=
    fun y z => vlow_W128_append (0#64 ++ 0#64) (y ++ z)
  unfold xT
  simp only [Sym.eval, VSym.eval, VUn.apply, VBin.apply, vlow_vext, BitVec.zeroExtend_eq_setWidth, e2, lane_vext]
  rw [BitVec.extractLsb'_xor, BitVec.extractLsb'_xor]
  exact ⟨by rw [BitVec.extractLsb'_append64_lo, BitVec.extractLsb'_append64_lo],
    by rw [BitVec.extractLsb'_append64_hi, BitVec.extractLsb'_append64_hi]⟩

/-- The four words the binary stages for `try_map`: `s0 ^ s1` (two lanes) and `s1 << 1` (two words). -/
def t128 : Sym := xT (clT (.var 25) 0) (clT (.var 25) 1) (clT (.var 24) 0) (clT (.var 24) 1) 0
def t136 : Sym := xT (clT (.var 25) 0) (clT (.var 25) 1) (clT (.var 24) 0) (clT (.var 24) 1) 1
def t144 : Sym := .bin .add .W64 (clT (.var 25) 0) (clT (.var 25) 0)
def t152 : Sym := .tern .shld .W64 (clT (.var 25) 1) (clT (.var 25) 0) (.lit 1)

theorem ev_stage (a b : BitVec 64) (h24 : env.vars 24 = a) (h25 : env.vars 25 = b) :
    t128.eval env = (cl a ^^^ cl b).extractLsb' 0 64 ∧ t136.eval env = (cl a ^^^ cl b).extractLsb' 64 64 ∧
    t144.eval env = (cl b).extractLsb' 0 64 <<< 1 ∧
    t152.eval env = ((cl b).extractLsb' 64 64 <<< 1 ||| (cl b).extractLsb' 0 64 >>> 63) := by
  have hx := ev_xT env (clT (.var 25) 0) (clT (.var 25) 1) (clT (.var 24) 0) (clT (.var 24) 1)
  have c25 : ∀ j, (clT (.var 25) j).eval env = (cl b).extractLsb' (64 * j) 64 := fun j => by
    rw [ev_clT, show (Sym.var 25).eval env = b from h25]
  have c24 : ∀ j, (clT (.var 24) j).eval env = (cl a).extractLsb' (64 * j) 64 := fun j => by
    rw [ev_clT, show (Sym.var 24).eval env = a from h24]
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (xT _ _ _ _ 0).eval env = _
    rw [hx.1, c25, c24, BitVec.extractLsb'_xor]
    exact BitVec.xor_comm _ _
  · show (xT _ _ _ _ 1).eval env = _
    rw [hx.2, c25, c24, BitVec.extractLsb'_xor]
    exact BitVec.xor_comm _ _
  · show (Sym.bin .add .W64 _ _).eval env = _
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, c25]
    exact add_self_shl _
  · show (Sym.tern .shld .W64 _ _ _).eval env = _
    simp only [Sym.eval, TernOp.apply, low_W64, ext_W64, c25]
    have hs : shiftCount Width.W64 1#64 = 1 := by decide
    rw [hs]
    split
    · rename_i h
      exact absurd h (by decide)
    · exact shld1 _ _

/-- The squaring pair loop's flag (`cl = 1` merged into RCX, bit 0 tested). -/
def flagR : SBool :=
  (SBool.cmp .eq .W8 (.bin .and .W8 (.un .trunc .W32 (.bin .merge .W8 (.reg .rcx) (.lit 1))) (.lit 1)) (.lit 0)).not

theorem flag_set : flagR.eval env = true := by
  show (!(low .W8 (BinOp.apply .and .W8 (UnOp.apply .trunc .W32 (BinOp.apply .merge .W8 (env.regs .rcx)
    (BitVec.ofNat 64 1))) (BitVec.ofNat 64 1)) == low .W8 (BitVec.ofNat 64 0))) = true
  rw [Bool.not_eq_true', beq_eq_false_iff_ne]
  intro h
  have := congrArg (fun v => v.getLsbD 0) h
  simp [BinOp.apply, UnOp.apply, low, ext, BitVec.replaceLow, Width.bits] at this
  rw [BitVec.getElem_append] at this
  simp at this

/-- The early exit of the pair loop is infeasible. -/
theorem flagBad [XHostV] {k : Nat} {lf : Leaf} {st : MachineState} (hl : Leaf.Holds env k lf st)
    (hc : lf.conds = [(flagR, false)]) : False := by
  have h := hl.2.1
  rw [hc] at h
  have h1 : flagR.eval env = false := h.1
  rw [flag_set] at h1
  exact Bool.noConfusion h1

omit [Labels] in
/-- `movb $1, %cl`: the flag byte's low bit is set. -/
theorem merge1 (x : BitVec 64) : (BinOp.merge.apply Width.W8 x 1#64).getLsbD 0 = true := by
  simp [BinOp.apply, low, BitVec.replaceLow, Width.bits]
  rw [BitVec.getElem_append]
  simp

omit [Labels] in
/-- `incl %r12d`: the counter plus one, below 2^32. -/
theorem add32 (a : BitVec 64) (h : a.toNat < 8) : (BinOp.add.apply Width.W32 a 1#64).toNat = a.toNat + 1 := by
  simp [BinOp.apply, low, ext, Width.bits, BitVec.toNat_add]
  omega

omit [Labels] in
/-- The early exit of the pair loop at the end: the flag's low bit is set. -/
theorem flag0 (x : BitVec 64) (h : x.getLsbD 0 = true)
    (hc : CmpOp.eq.apply Width.W8 (BinOp.and.apply Width.W8 ((UnOp.bytes 0 1).apply Width.W64 x) 1#64) 0#64 = true) :
    False := by
  simp [BinOp.apply, UnOp.apply, CmpOp.apply, low, ext, Width.bits, Sym.bytesOf] at hc
  have := congrArg BitVec.toNat hc
  simp [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.and_one_is_mod] at this
  simp [BitVec.getLsbD] at h
  omega

end

end

end X86.Auto.ApM
