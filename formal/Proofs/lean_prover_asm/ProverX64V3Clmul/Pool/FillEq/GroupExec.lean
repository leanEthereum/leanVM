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
(96 bytes from `R10 + R15 - 64`, region `1`). Its four `vpshufb` look up `G_SPILL_256` by masks
that are not literals (the top nibbles): the executor gives each lane as `shufLaneSym` of the
table and the mask (`lookups_out`). `ga` to `ge` run the block in slices that end after each
lookup, and the next slice starts with the lookup's four lanes as environment variables
(`vars4 i`, `Match.withVReg`), so the stored values stay small.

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

sym_part m1 := exec (slice b21 0 22) groupS
sym_part ga := exec (slice b21 0 23) groupS
sym_part m2 := exec (slice b21 23 8) (ga.out.setVReg .mm9 (vars4 0))
sym_part gb := exec (slice b21 23 9) (ga.out.setVReg .mm9 (vars4 0))
sym_part m3 := exec (slice b21 32 27) (gb.out.setVReg .mm9 (vars4 4))
sym_part gc := exec (slice b21 32 28) (gb.out.setVReg .mm9 (vars4 4))
sym_part m4 := exec (slice b21 60 8) (gc.out.setVReg .mm11 (vars4 8))
sym_part gd := exec (slice b21 60 9) (gc.out.setVReg .mm11 (vars4 8))
sym_part ge := exec (slice b21 69 18) (gd.out.setVReg .mm12 (vars4 12))

@[expose] public section

/-- The four lookups' masks, the lanes the executor has before each `vpshufb`. -/
def mask1 : List Sym := (m1.out.vreg .mm9).getD []
def mask2 : List Sym := (m2.out.vreg .mm9).getD []
def mask3 : List Sym := (m3.out.vreg .mm11).getD []
def mask4 : List Sym := (m4.out.vreg .mm12).getD []

/-- The fallback write. -/
def noWrite : Write := ⟨0, 0, 0, .lit 0⟩

end

public section

/-- Each lookup is the executor's `vpshufb` by a symbolic mask (`shufLaneSym`) of the table. -/
theorem lookups_out : ga.out.vreg .mm9 = some (mkLanes 4 (shufLaneSym spillL mask1)) ∧
    gb.out.vreg .mm9 = some (mkLanes 4 (shufLaneSym spillL mask2)) ∧
    gc.out.vreg .mm11 = some (mkLanes 4 (shufLaneSym spillL mask3)) ∧
    gd.out.vreg .mm12 = some (mkLanes 4 (shufLaneSym spillL mask4)) := by
  decide +kernel

theorem group_out : ga.exit = .fall ∧ gb.exit = .fall ∧ gc.exit = .fall ∧ gd.exit = .fall ∧
    ge.exit = .fall ∧ ge.out.vreg .mm0 = some spillL ∧ ge.out.vreg .mm1 = some (evenL .mm1) ∧
    ge.out.vreg .mm2 = some (evenL .mm2) ∧ ge.out.vreg .mm3 = some (evenL .mm3) ∧
    ge.out.vreg .mm4 = some (evenL .mm4) ∧ ge.out.vreg .mm5 = some (evenL .mm5) ∧
    ge.out.vreg .mm6 = some (evenL .mm6) ∧ GPowers.keepsAll ge.out allRegs = true := by
  decide +kernel

/-- The stores: byte `i < 96` of the output is byte `i % 8` of qword `i / 8`, the write
`11 - i / 8` of the list. -/
theorem group_writes : ∀ i < 96,
    findWrite 1 i ge.out.mem = some ((ge.out.mem.getD (11 - i / 8) noWrite).v, i % 8) := by
  decide +kernel

theorem group_written : ∀ w ∈ ge.out.mem, w.r = 1 ∧ w.off + w.n ≤ 96 := by decide +kernel

end

/-! ## The algebra -/

@[expose] public section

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

/-- The 64-bit operations at `BitVec 64`, not `Width.W64.type`, so that `ac_rfl` sees one
`xor`. -/
theorem apply_xor64 (x y : BitVec 64) : BinOp.apply .xor .W64 x y = x ^^^ y := rfl
theorem apply_add64 (x y : BitVec 64) : BinOp.apply .add .W64 x y = x + y := rfl
theorem apply_shl3 (x : BitVec 64) : BinOp.apply .shl .W64 x (BitVec.ofNat 64 3) = x <<< 3 := by
  simp only [BinOp.apply, sc3]; rfl
theorem apply_shr60 (x : BitVec 64) : BinOp.apply .shr .W64 x (BitVec.ofNat 64 60) = x >>> 60 := by
  simp only [BinOp.apply, sc60]; rfl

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

/-- The entry and the coefficient of lookup lane `n`: the first two lookups are the first two
entries', the last two the last two's; each pair's first lookup the coefficients of `y^0` and
`y^1`, its second that of `y^2`, twice. -/
def varEC : Nat → Nat × Nat
  | 0 => (0, 0) | 1 => (0, 1) | 2 => (1, 0) | 3 => (1, 1)
  | 4 => (0, 2) | 5 => (0, 2) | 6 => (1, 2) | 7 => (1, 2)
  | 8 => (2, 0) | 9 => (2, 1) | 10 => (3, 0) | 11 => (3, 1)
  | 12 => (2, 2) | 13 => (2, 2) | 14 => (3, 2) | _ => (3, 2)

/-- The high word of lookup lane `n`'s unreduced coefficient of `h · l e`. -/
def hiOf (h : ProverAsm.FieldE.F192) (l : Nat → ProverAsm.FieldE.F192) (n : Nat) : BitVec 64 :=
  (dOf h (l (varEC n).1) (varEC n).2).lane 64 1

/-- Lookup lane `n`'s value: `G_SPILL_256` at the top nibble of its high word. -/
def spillVar (h : ProverAsm.FieldE.F192) (l : Nat → ProverAsm.FieldE.F192) (n : Nat) :
    BitVec 64 :=
  ProverAsm.FieldLanes64.gSpill (hiOf h l n >>> 60)

/-- The values the run reads, in the environment: the row's packed limbs (lane `0` of YMM1 to
YMM6), the four entries' limbs (region 0) and the lookups (the variables). -/
structure Atoms [Kraken.Labels] (env : Env) (H : ProverAsm.FieldE.F192)
    (L : Nat → ProverAsm.FieldE.F192) : Prop where
  r1 : lane64 (env.zmms .mm1) 0 = H.c0
  r2 : lane64 (env.zmms .mm2) 0 = H.c1
  r3 : lane64 (env.zmms .mm3) 0 = H.c2
  r4 : lane64 (env.zmms .mm4) 0 = H.c0 ^^^ H.c1
  r5 : lane64 (env.zmms .mm5) 0 = H.c0 ^^^ H.c2
  r6 : lane64 (env.zmms .mm6) 0 = H.c1 ^^^ H.c2
  ld : ∀ e < 4, ∀ k < 3, env.load 0 (24 * e + 8 * k) 8 = limb (L e) k
  vars : ∀ n < 16, env.vars n = spillVar H L n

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
  simp only [apply_xor64, apply_add64, apply_shl3, apply_shr60,
    ProverAsm.FieldLanes64.Seq.add_self_eq_shiftLeft_one, BitVec.shiftLeft_xor_distrib,
    ← BitVec.shiftLeft_add, Nat.reduceAdd]
  ac_nf
  try (gen_clmul; ac_rfl)))

public section

set_option linter.unusedSimpArgs false in
theorem mask1_eval [Kraken.Labels] {env : Env} {H : ProverAsm.FieldE.F192}
    {L : Nat → ProverAsm.FieldE.F192} (ha : Atoms env H L) :
    ∀ j < 4, (vlaneAt mask1 j).eval env = hiOf H L (0 + j) >>> 60 := by
  have l00 := ha.ld 0 (by decide) 0 (by decide)
  have l01 := ha.ld 0 (by decide) 1 (by decide)
  have l02 := ha.ld 0 (by decide) 2 (by decide)
  have l10 := ha.ld 1 (by decide) 0 (by decide)
  have l11 := ha.ld 1 (by decide) 1 (by decide)
  have l12 := ha.ld 1 (by decide) 2 (by decide)
  have l20 := ha.ld 2 (by decide) 0 (by decide)
  have l21 := ha.ld 2 (by decide) 1 (by decide)
  have l22 := ha.ld 2 (by decide) 2 (by decide)
  have l30 := ha.ld 3 (by decide) 0 (by decide)
  have l31 := ha.ld 3 (by decide) 1 (by decide)
  have l32 := ha.ld 3 (by decide) 2 (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, limb] at l00 l01 l02 l10 l11 l12 l20 l21 l22 l30 l31 l32
  have v0 := ha.vars 0 (by decide)
  have v1 := ha.vars 1 (by decide)
  have v2 := ha.vars 2 (by decide)
  have v3 := ha.vars 3 (by decide)
  have v4 := ha.vars 4 (by decide)
  have v5 := ha.vars 5 (by decide)
  have v6 := ha.vars 6 (by decide)
  have v7 := ha.vars 7 (by decide)
  have v8 := ha.vars 8 (by decide)
  have v9 := ha.vars 9 (by decide)
  have v10 := ha.vars 10 (by decide)
  have v11 := ha.vars 11 (by decide)
  have v12 := ha.vars 12 (by decide)
  have v13 := ha.vars 13 (by decide)
  have v14 := ha.vars 14 (by decide)
  have v15 := ha.vars 15 (by decide)
  simp only [spillVar, hiOf, varEC] at v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
  intro j hj
  interval_cases j <;>
  · delta mask1 m1.out
    simp only [SState.vreg, vlookup, vlaneAt, List.getD_cons_zero, List.getD_cons_succ,
      Option.getD_some, reduceIte, Sym.eval, ha.r1, ha.r2, ha.r3, ha.r4, ha.r5, ha.r6,
      l00, l01, l02, l10, l11, l12, l20, l21, l22, l30, l31, l32, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, hiOf, varEC, Nat.reduceAdd]
    group_alg

set_option linter.unusedSimpArgs false in
theorem mask2_eval [Kraken.Labels] {env : Env} {H : ProverAsm.FieldE.F192}
    {L : Nat → ProverAsm.FieldE.F192} (ha : Atoms env H L) :
    ∀ j < 4, (vlaneAt mask2 j).eval env = hiOf H L (4 + j) >>> 60 := by
  have l00 := ha.ld 0 (by decide) 0 (by decide)
  have l01 := ha.ld 0 (by decide) 1 (by decide)
  have l02 := ha.ld 0 (by decide) 2 (by decide)
  have l10 := ha.ld 1 (by decide) 0 (by decide)
  have l11 := ha.ld 1 (by decide) 1 (by decide)
  have l12 := ha.ld 1 (by decide) 2 (by decide)
  have l20 := ha.ld 2 (by decide) 0 (by decide)
  have l21 := ha.ld 2 (by decide) 1 (by decide)
  have l22 := ha.ld 2 (by decide) 2 (by decide)
  have l30 := ha.ld 3 (by decide) 0 (by decide)
  have l31 := ha.ld 3 (by decide) 1 (by decide)
  have l32 := ha.ld 3 (by decide) 2 (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, limb] at l00 l01 l02 l10 l11 l12 l20 l21 l22 l30 l31 l32
  have v0 := ha.vars 0 (by decide)
  have v1 := ha.vars 1 (by decide)
  have v2 := ha.vars 2 (by decide)
  have v3 := ha.vars 3 (by decide)
  have v4 := ha.vars 4 (by decide)
  have v5 := ha.vars 5 (by decide)
  have v6 := ha.vars 6 (by decide)
  have v7 := ha.vars 7 (by decide)
  have v8 := ha.vars 8 (by decide)
  have v9 := ha.vars 9 (by decide)
  have v10 := ha.vars 10 (by decide)
  have v11 := ha.vars 11 (by decide)
  have v12 := ha.vars 12 (by decide)
  have v13 := ha.vars 13 (by decide)
  have v14 := ha.vars 14 (by decide)
  have v15 := ha.vars 15 (by decide)
  simp only [spillVar, hiOf, varEC] at v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
  intro j hj
  interval_cases j <;>
  · delta mask2 m2.out
    simp only [SState.vreg, vlookup, vlaneAt, List.getD_cons_zero, List.getD_cons_succ,
      Option.getD_some, reduceIte, Sym.eval, ha.r1, ha.r2, ha.r3, ha.r4, ha.r5, ha.r6,
      l00, l01, l02, l10, l11, l12, l20, l21, l22, l30, l31, l32, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, hiOf, varEC, Nat.reduceAdd]
    group_alg

set_option linter.unusedSimpArgs false in
theorem mask3_eval [Kraken.Labels] {env : Env} {H : ProverAsm.FieldE.F192}
    {L : Nat → ProverAsm.FieldE.F192} (ha : Atoms env H L) :
    ∀ j < 4, (vlaneAt mask3 j).eval env = hiOf H L (8 + j) >>> 60 := by
  have l00 := ha.ld 0 (by decide) 0 (by decide)
  have l01 := ha.ld 0 (by decide) 1 (by decide)
  have l02 := ha.ld 0 (by decide) 2 (by decide)
  have l10 := ha.ld 1 (by decide) 0 (by decide)
  have l11 := ha.ld 1 (by decide) 1 (by decide)
  have l12 := ha.ld 1 (by decide) 2 (by decide)
  have l20 := ha.ld 2 (by decide) 0 (by decide)
  have l21 := ha.ld 2 (by decide) 1 (by decide)
  have l22 := ha.ld 2 (by decide) 2 (by decide)
  have l30 := ha.ld 3 (by decide) 0 (by decide)
  have l31 := ha.ld 3 (by decide) 1 (by decide)
  have l32 := ha.ld 3 (by decide) 2 (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, limb] at l00 l01 l02 l10 l11 l12 l20 l21 l22 l30 l31 l32
  have v0 := ha.vars 0 (by decide)
  have v1 := ha.vars 1 (by decide)
  have v2 := ha.vars 2 (by decide)
  have v3 := ha.vars 3 (by decide)
  have v4 := ha.vars 4 (by decide)
  have v5 := ha.vars 5 (by decide)
  have v6 := ha.vars 6 (by decide)
  have v7 := ha.vars 7 (by decide)
  have v8 := ha.vars 8 (by decide)
  have v9 := ha.vars 9 (by decide)
  have v10 := ha.vars 10 (by decide)
  have v11 := ha.vars 11 (by decide)
  have v12 := ha.vars 12 (by decide)
  have v13 := ha.vars 13 (by decide)
  have v14 := ha.vars 14 (by decide)
  have v15 := ha.vars 15 (by decide)
  simp only [spillVar, hiOf, varEC] at v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
  intro j hj
  interval_cases j <;>
  · delta mask3 m3.out
    simp only [SState.vreg, vlookup, vlaneAt, List.getD_cons_zero, List.getD_cons_succ,
      Option.getD_some, reduceIte, Sym.eval, ha.r1, ha.r2, ha.r3, ha.r4, ha.r5, ha.r6,
      l00, l01, l02, l10, l11, l12, l20, l21, l22, l30, l31, l32, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, hiOf, varEC, Nat.reduceAdd]
    group_alg

set_option linter.unusedSimpArgs false in
theorem mask4_eval [Kraken.Labels] {env : Env} {H : ProverAsm.FieldE.F192}
    {L : Nat → ProverAsm.FieldE.F192} (ha : Atoms env H L) :
    ∀ j < 4, (vlaneAt mask4 j).eval env = hiOf H L (12 + j) >>> 60 := by
  have l00 := ha.ld 0 (by decide) 0 (by decide)
  have l01 := ha.ld 0 (by decide) 1 (by decide)
  have l02 := ha.ld 0 (by decide) 2 (by decide)
  have l10 := ha.ld 1 (by decide) 0 (by decide)
  have l11 := ha.ld 1 (by decide) 1 (by decide)
  have l12 := ha.ld 1 (by decide) 2 (by decide)
  have l20 := ha.ld 2 (by decide) 0 (by decide)
  have l21 := ha.ld 2 (by decide) 1 (by decide)
  have l22 := ha.ld 2 (by decide) 2 (by decide)
  have l30 := ha.ld 3 (by decide) 0 (by decide)
  have l31 := ha.ld 3 (by decide) 1 (by decide)
  have l32 := ha.ld 3 (by decide) 2 (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, limb] at l00 l01 l02 l10 l11 l12 l20 l21 l22 l30 l31 l32
  have v0 := ha.vars 0 (by decide)
  have v1 := ha.vars 1 (by decide)
  have v2 := ha.vars 2 (by decide)
  have v3 := ha.vars 3 (by decide)
  have v4 := ha.vars 4 (by decide)
  have v5 := ha.vars 5 (by decide)
  have v6 := ha.vars 6 (by decide)
  have v7 := ha.vars 7 (by decide)
  have v8 := ha.vars 8 (by decide)
  have v9 := ha.vars 9 (by decide)
  have v10 := ha.vars 10 (by decide)
  have v11 := ha.vars 11 (by decide)
  have v12 := ha.vars 12 (by decide)
  have v13 := ha.vars 13 (by decide)
  have v14 := ha.vars 14 (by decide)
  have v15 := ha.vars 15 (by decide)
  simp only [spillVar, hiOf, varEC] at v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
  intro j hj
  interval_cases j <;>
  · delta mask4 m4.out
    simp only [SState.vreg, vlookup, vlaneAt, List.getD_cons_zero, List.getD_cons_succ,
      Option.getD_some, reduceIte, Sym.eval, ha.r1, ha.r2, ha.r3, ha.r4, ha.r5, ha.r6,
      l00, l01, l02, l10, l11, l12, l20, l21, l22, l30, l31, l32, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, hiOf, varEC, Nat.reduceAdd]
    group_alg

set_option maxRecDepth 8000 in
set_option linter.unusedSimpArgs false in
/-- **The stored qwords**: write `11 - q` is limb `q % 3` of `h · l (q / 3)`. -/
theorem store_eval [Kraken.Labels] {env : Env} {H : ProverAsm.FieldE.F192}
    {L : Nat → ProverAsm.FieldE.F192} (ha : Atoms env H L) :
    ∀ q < 12, (ge.out.mem.getD (11 - q) noWrite).v.eval env =
      limb (ProverAsm.FieldE.mul H (L (q / 3))) (q % 3) := by
  have l00 := ha.ld 0 (by decide) 0 (by decide)
  have l01 := ha.ld 0 (by decide) 1 (by decide)
  have l02 := ha.ld 0 (by decide) 2 (by decide)
  have l10 := ha.ld 1 (by decide) 0 (by decide)
  have l11 := ha.ld 1 (by decide) 1 (by decide)
  have l12 := ha.ld 1 (by decide) 2 (by decide)
  have l20 := ha.ld 2 (by decide) 0 (by decide)
  have l21 := ha.ld 2 (by decide) 1 (by decide)
  have l22 := ha.ld 2 (by decide) 2 (by decide)
  have l30 := ha.ld 3 (by decide) 0 (by decide)
  have l31 := ha.ld 3 (by decide) 1 (by decide)
  have l32 := ha.ld 3 (by decide) 2 (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, limb] at l00 l01 l02 l10 l11 l12 l20 l21 l22 l30 l31 l32
  have v0 := ha.vars 0 (by decide)
  have v1 := ha.vars 1 (by decide)
  have v2 := ha.vars 2 (by decide)
  have v3 := ha.vars 3 (by decide)
  have v4 := ha.vars 4 (by decide)
  have v5 := ha.vars 5 (by decide)
  have v6 := ha.vars 6 (by decide)
  have v7 := ha.vars 7 (by decide)
  have v8 := ha.vars 8 (by decide)
  have v9 := ha.vars 9 (by decide)
  have v10 := ha.vars 10 (by decide)
  have v11 := ha.vars 11 (by decide)
  have v12 := ha.vars 12 (by decide)
  have v13 := ha.vars 13 (by decide)
  have v14 := ha.vars 14 (by decide)
  have v15 := ha.vars 15 (by decide)
  simp only [spillVar, hiOf, varEC] at v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
  intro q hq
  interval_cases q <;>
  · rw [limb_mul]
    delta ge.out
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.reduceSub, Nat.reduceDiv,
      Nat.reduceMod, Sym.eval, ha.r1, ha.r2, ha.r3, ha.r4, ha.r5, ha.r6, l00, l01, l02, l10, l11, l12, l20, l21, l22, l30, l31, l32, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]
    group_alg

end

end ProverX64V3Clmul.Pool.FillEq
