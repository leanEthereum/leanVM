module

public import ProverX64V3Clmul.Pool.FillEq.VecExec
public meta import ProverX64V3Clmul.Pool.FillEq.VecExec
public import ProverAsm.FieldLanes64.Mul
public import ProverAsm.FieldLanes64.Seq
public import ProverAsm.FieldE.Equiv
public meta import Lean.Elab.Tactic

/-!
# A block's four products, run by the symbolic executor (x86-64)

`b21` (`L19`) multiplies `h` (`RowRegs h`, YMM1 to YMM6) by four entries of `low` (96 bytes from
`R8 + R15 - 64`, region `0`), two at a time (`x86_64::mul_vec2`), and stores the four products
(96 bytes from `R10 + R15 - 64`, region `1`). The executor runs it but for its four `vpshufb`,
whose masks are not literals (`G_SPILL_256`'s lookup by the top nibbles): `ga` to `ge` run the
slices between them, each lookup's four lanes the environment's variables `vars4 i` (`step_vpshufb`
in `Group.lean`).

The algebra: a lane of the run is a sum of carry-less products' words (`clo`, `chi`) of the
limbs, shifted, and lookups. `limb_mul` writes a limb of `FieldE.mul` the same way (`dOf`, the
unreduced coefficients); `group_alg` brings both to one form (`ac_nf`, the products generalized by
`gen_clmul`) and closes them by `ac_rfl`.
-/

namespace ProverX64V3Clmul.Pool.FillEq

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool ProverX64V3Clmul.Pool.Closure0Closure02

@[expose] public section

/-- The addresses `R8 + R15` and `R10 + R15`, 64 above `low`'s four entries and the output. -/
def inAddrS : Sym := mkAdd64 (.reg .r8) (mkBin .mul .W64 (.reg .r15) (.lit 1))
def outAddrS : Sym := mkAdd64 (.reg .r10) (mkBin .mul .W64 (.reg .r15) (.lit 1))

/-- A register's lanes above the YMM half, its atoms. -/
def upperL (r : RegMm) : List Sym := [.vreg r 4, .vreg r 5, .vreg r 6, .vreg r 7]

/-- A packed limb: lane `0` (its atom) in lanes `0` and `2`. -/
def evenL (r : RegMm) : List Sym := [.vreg r 0, .lit 0, .vreg r 0, .lit 0] ++ upperL r

/-- `G_SPILL_256`'s qwords. -/
def spillL : List Sym :=
  [.lit 0x6c77415a362d1b00, .lit 0xc3d8eef59982b4af, .lit 0x6c77415a362d1b00,
    .lit 0xc3d8eef59982b4af] ++ upperL .mm0

/-- At `L19`: region 0 `low`'s four entries (read-only), region 1 the output, YMM0 the table,
YMM1 to YMM6 the row's packed limbs. -/
def groupS : SState :=
  ((((((((initRo [0] [96, 96] [] [] [] [(inAddrS, 0, 64), (outAddrS, 1, 64)]).setVReg .mm0
    spillL).setVReg .mm1 (evenL .mm1)).setVReg .mm2 (evenL .mm2)).setVReg .mm3
    (evenL .mm3)).setVReg .mm4 (evenL .mm4)).setVReg .mm5 (evenL .mm5)).setVReg .mm6 (evenL .mm6))

/-- A lookup's four lanes: the variables from `i`. -/
def vars4 (i : Nat) : List Sym := [.var i, .var (i + 1), .var (i + 2), .var (i + 3)]

end

set_option Elab.async false

sym_part ga := exec (slice b21 0 22) groupS
sym_part gb := exec (slice b21 23 8) (ga.out.setVReg .mm9 (vars4 0))
sym_part gc := exec (slice b21 32 27) (gb.out.setVReg .mm9 (vars4 4))
sym_part gd := exec (slice b21 60 8) (gc.out.setVReg .mm11 (vars4 8))
sym_part ge := exec (slice b21 69 18) (gd.out.setVReg .mm12 (vars4 12))

public section

theorem group_out : ga.exit = .fall ∧ gb.exit = .fall ∧ gc.exit = .fall ∧ gd.exit = .fall ∧
    ge.exit = .fall ∧ ge.out.vreg .mm0 = some spillL ∧ ge.out.vreg .mm1 = some (evenL .mm1) ∧
    ge.out.vreg .mm2 = some (evenL .mm2) ∧ ge.out.vreg .mm3 = some (evenL .mm3) ∧
    ge.out.vreg .mm4 = some (evenL .mm4) ∧ ge.out.vreg .mm5 = some (evenL .mm5) ∧
    ge.out.vreg .mm6 = some (evenL .mm6) ∧ GPowers.keepsAll ge.out allRegs = true ∧
    ga.out.vreg .mm0 = some spillL ∧ gb.out.vreg .mm0 = some spillL ∧
    gc.out.vreg .mm0 = some spillL ∧ gd.out.vreg .mm0 = some spillL ∧
    ge.out.mem.map (fun w ↦ (w.r, w.off, w.n)) = [(1, 88, 8), (1, 80, 8), (1, 72, 8), (1, 64, 8),
      (1, 56, 8), (1, 48, 8), (1, 40, 8), (1, 32, 8), (1, 24, 8), (1, 16, 8), (1, 8, 8),
      (1, 0, 8)] := by
  decide +kernel

end

/-! ## The algebra -/

public section

/-- The low and high words of a carry-less product of words. -/
def clo (x y : BitVec 64) : BitVec 64 := (BitVec.clmul x y).setWidth 64
def chi (x y : BitVec 64) : BitVec 64 := (BitVec.clmul x y >>> 64).setWidth 64

theorem apply_clmul (x y : BitVec 64) : BinOp.apply .clmul .W64 x y = clo x y := by
  simp [BinOp.apply, clo, ext, Width.bits]
theorem apply_clmulhi (x y : BitVec 64) : BinOp.apply .clmulhi .W64 x y = chi x y := by
  simp [BinOp.apply, chi, ext, Width.bits]
theorem lane0_clmul (x y : BitVec 64) : (BitVec.clmul x y).lane 64 0 = clo x y :=
  ProverAsm.Field.lane_zero _
theorem lane1_clmul (x y : BitVec 64) : (BitVec.clmul x y).lane 64 1 = chi x y :=
  ProverAsm.Field.lane_one _

theorem sc3 : shiftCount .W64 (BitVec.ofNat 64 3) = 3 := by decide
theorem sc32 : shiftCount .W64 (BitVec.ofNat 64 32) = 32 := by decide
theorem sc60 : shiftCount .W64 (BitVec.ofNat 64 60) = 60 := by decide

/-- A qword rebuilt from its two dwords (`vpshufd`'s lanes). -/
theorem dw_recombine (x : BitVec 64) :
    BinOp.apply .or .W64 (UnOp.apply .trunc .W32 x)
      (BinOp.apply .shl .W64 (BinOp.apply .shr .W64 x (BitVec.ofNat 64 32))
        (BitVec.ofNat 64 32)) = x := by
  simp only [BinOp.apply, UnOp.apply, sc32, ext, low, Width.bits]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h : i < 32
  · simp [h, hi]
  · simp [h, hi]
    rw [show 32 + (i - 32) = i by omega, BitVec.getLsbD_eq_getElem hi]

open ProverAsm.FieldE in
/-- The unreduced coefficients of `a · b`, `x86_64::karatsuba` folded. -/
def dOf (a b : F192) : Nat → BitVec 128
  | 0 => BitVec.clmul a.c0 b.c0 ^^^ BitVec.clmul (a.c1 ^^^ a.c2) (b.c1 ^^^ b.c2) ^^^
      BitVec.clmul a.c1 b.c1 ^^^ BitVec.clmul a.c2 b.c2
  | 1 => BitVec.clmul a.c0 b.c0 ^^^ BitVec.clmul (a.c1 ^^^ a.c2) (b.c1 ^^^ b.c2) ^^^
      BitVec.clmul (a.c0 ^^^ a.c1) (b.c0 ^^^ b.c1)
  | _ => BitVec.clmul a.c0 b.c0 ^^^ BitVec.clmul a.c1 b.c1 ^^^
      BitVec.clmul (a.c0 ^^^ a.c2) (b.c0 ^^^ b.c2)

/-- Limb `k` of an `F192`. -/
def limb (c : ProverAsm.FieldE.F192) : Nat → BitVec 64
  | 0 => c.c0
  | 1 => c.c1
  | _ => c.c2

open ProverAsm.FieldE in
/-- **A limb of the product** is the reduction of its unreduced coefficient's words. -/
theorem limb_mul (a b : F192) (k : Nat) :
    limb (ProverAsm.FieldE.mul a b) k =
      ProverAsm.FieldLanes64.reduceLane ((dOf a b k).lane 64 0) ((dOf a b k).lane 64 1) := by
  simp only [ProverAsm.FieldE.mul, F192Unreduced.reduce_eq, mulUnreduced_eq, reduce_eq_lanes,
    ProverAsm.FieldLanes64.reduceLane_eq]
  match k with
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => rfl

end

/-- Generalize every carry-less product's word (`clo`, `chi`) of the goal, so that `ac_rfl` sees
equal products, whatever the instances their arguments carry, as one atom. -/
syntax "gen_clmul" : tactic
open Lean Elab Tactic Meta in
elab_rules : tactic
  | `(tactic| gen_clmul) => do
    for _ in [0:1000] do
      let g ← getMainGoal
      let t ← instantiateMVars (← g.getType)
      let some e := t.find? fun e ↦ e.isAppOfArity ``clo 2 || e.isAppOfArity ``chi 2 | return
      let (_, g') ← g.generalize #[{ expr := e }]
      replaceMainGoal [g']

/-- Close `lane = model` for a lane of the run: the words of the products, the dword rebuilds,
`x + x` as `x << 1`, shifts by literals, then one normal form of both sides. -/
macro "group_alg" : tactic => `(tactic| (
  simp only [dw_recombine, ProverAsm.FieldLanes64.reduceLane, dOf, apply_clmul, apply_clmulhi,
    ProverAsm.Lanes.lane_xor, lane0_clmul, lane1_clmul]
  simp only [BinOp.apply, low_W64, ext_W64, sc3, sc60,
    ProverAsm.FieldLanes64.Seq.add_self_eq_shiftLeft_one, BitVec.shiftLeft_xor_distrib,
    ← BitVec.shiftLeft_add, Nat.reduceAdd]
  ac_nf
  gen_clmul
  ac_rfl))

end ProverX64V3Clmul.Pool.FillEq
