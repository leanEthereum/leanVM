module

public import X86.Pilot.XmulXAt
public import X86.Sym.LaneSimp

/-!
# `induce_basis`' tables task: the products of `novel_basis_at`'s step

The step's three carry-less products as the walk leaves them (`w * inverse` with the inverse broadcast, `w * w`,
`w * root` against the 16-byte pair) and their lanes.
-/

namespace X86.Pilot.NC37Lanes

open X86 X86.Sym
open X86.Pilot.ReduceMap (red64)

@[expose] public section

/-- `w` in lane 0. -/
def wV : VSym := .lanes4 (.reg .r14) (.lit 0) (.lit 0) (.lit 0)
/-- `w * inverse`, `w * w`, `w * root`. -/
def pI : VSym := .bin (.clmul 0) .W128 wV (.un (.broadcast 64) .W128 (.lanes4 (.load 1 8 8) (.lit 0) (.lit 0) (.lit 0)))
def pW : VSym := .bin (.clmul 0) .W128 wV wV
def pR : VSym := .bin (.clmul 0) .W128 wV (.lanes4 (.load 1 0 8) (.load 1 8 8) (.lit 0) (.lit 0))

section
variable [Labels] (E : Env)

theorem pI_lane0 : (Sym.vlane pI 0).eval E = (BitVec.clmul (E.regs .r14) (E.load 1 8 8)).extractLsb' 0 64 := by
  simp only [pI, wV, Sym.eval, VSym.eval, VBin.apply, VUn.apply]
  lane_simp

theorem pI_lane1 : (Sym.vlane pI 1).eval E = (BitVec.clmul (E.regs .r14) (E.load 1 8 8)).extractLsb' 64 64 := by
  simp only [pI, wV, Sym.eval, VSym.eval, VBin.apply, VUn.apply]
  lane_simp

theorem pW_lane1 : (Sym.vlane pW 1).eval E = (BitVec.clmul (E.regs .r14) (E.regs .r14)).extractLsb' 64 64 := by
  simp only [pW, wV, Sym.eval, VSym.eval, VBin.apply]
  lane_simp

theorem pR_lane1 : (Sym.vlane pR 1).eval E = (BitVec.clmul (E.regs .r14) (E.load 1 0 8)).extractLsb' 64 64 := by
  simp only [pR, wV, Sym.eval, VSym.eval, VBin.apply]
  lane_simp

theorem lo_lane0 : (Sym.vlane (.bin .xor .W128 pR pW) 0).eval E =
    (BitVec.clmul (E.regs .r14) (E.load 1 0 8)).extractLsb' 0 64 ^^^
      (BitVec.clmul (E.regs .r14) (E.regs .r14)).extractLsb' 0 64 := by
  simp only [pR, pW, wV, Sym.eval, VSym.eval, VBin.apply]
  lane_simp

end

/-- The next `w`, as the binary computes it: `lo` the low lanes of both products, `hw` and `hr` their high lanes. -/
def nxS (lo hw hr : Sym) : Sym :=
  .bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 lo
    (.bin .xor .W64 (.bin .add .W64 (ReduceMap.vS hw) (ReduceMap.vS hw)) (.bin .mul .W64 (ReduceMap.vS hw) (.lit 8))))
    (.bin .shl .W64 (ReduceMap.vS hw) (.lit 4))) (.bin .add .W64 (ReduceMap.vS hr) (ReduceMap.vS hr)))
    (.bin .xor .W64 (.bin .shl .W64 (ReduceMap.vS hr) (.lit 4)) (.bin .mul .W64 (ReduceMap.vS hr) (.lit 8))))
    (.bin .xor .W64 (ReduceMap.vS hw) (ReduceMap.vS hr))

/-- The next `w` of the walk; `what[t]` as stored. -/
def nxW : Sym := nxS (.vlane (.bin .xor .W128 pR pW) 0) (.vlane pW 1) (.vlane pR 1)
def whS : Sym := XmulXAt.redX (.vlane pI 0) (.vlane pI 1)

section
variable [Labels] (E : Env)

theorem vS_eval (x : Sym) : (ReduceMap.vS x).eval E =
    x.eval E ^^^ (x.eval E >>> 63 ^^^ x.eval E >>> 61 ^^^ x.eval E >>> 60) := by
  have hu : ∀ (x : BitVec 64) (n : Nat), x.ushiftRight n = x >>> n := fun _ _ => rfl
  simp only [ReduceMap.vS, Sym.eval, BinOp.apply, low_W64, ext_W64,
    show shiftCount .W64 (BitVec.ofNat 64 60) = 60 from rfl, show shiftCount .W64 (BitVec.ofNat 64 61) = 61 from rfl,
    show shiftCount .W64 (BitVec.ofNat 64 63) = 63 from rfl, hu]
  ac_rfl

omit [Labels] in
theorem shl4 (x : BitVec 64) : BinOp.apply .shl .W64 x (BitVec.ofNat 64 4) = x <<< (4 : Nat) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rfl

theorem nxS_eval {lo hw hr : Sym} {a b : BitVec 64} (h : lo.eval E = a ^^^ b) :
    (nxS lo hw hr).eval E = red64 b (hw.eval E) ^^^ red64 a (hr.eval E) := by
  have hu : ∀ (x : BitVec 64) (n : Nat), x.ushiftRight n = x >>> n := fun _ _ => rfl
  simp only [nxS, ReduceMap.vS, Sym.eval]
  simp only [shl4]
  simp only [BinOp.apply, low_W64, ext_W64,
    show shiftCount .W64 (BitVec.ofNat 64 60) = 60 from rfl, show shiftCount .W64 (BitVec.ofNat 64 61) = 61 from rfl,
    show shiftCount .W64 (BitVec.ofNat 64 63) = 63 from rfl, hu]
  simp only [ReduceMap.add_self_shl, ReduceMap.mul8_shl]
  rw [h]
  simp only [red64]
  simp only [show ∀ x : BitVec 64, x >>> 63 ^^^ x >>> 61 ^^^ x >>> 60 = x >>> 60 ^^^ (x >>> 61 ^^^ x >>> 63) from
    fun _ => by ac_rfl]
  ac_rfl

/-- **The next `w`**: `w * w + w * root`. -/
theorem nxW_eval : nxW.eval E = XmulXAt.mulF64 (E.regs .r14) (E.regs .r14) ^^^
    XmulXAt.mulF64 (E.regs .r14) (E.load 1 0 8) := by
  rw [nxW, nxS_eval E (lo_lane0 E), pW_lane1, pR_lane1]
  rfl

/-- **`what[t]`**: `w * inverse`. -/
theorem whS_eval : whS.eval E = XmulXAt.mulF64 (E.regs .r14) (E.load 1 8 8) := by
  rw [whS, XmulXAt.redX_eval, pI_lane0, pI_lane1]
  rfl

end

end

end X86.Pilot.NC37Lanes
