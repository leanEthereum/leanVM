module

public import ProverX64V3Clmul.Pool.FillEq.GroupExec
public meta import ProverX64V3Clmul.Pool.FillEq.GroupExec
public import Bridge.ProverX64V3Clmul.Code.Field.MultilinearFillEqDoubling
public meta import Bridge.ProverX64V3Clmul.Code.Field.MultilinearFillEqDoubling
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import ProverAsm.Heavy
public import ProverX64V3Clmul.Pool.FillEq.Group
public meta import Lean.Elab.Tactic

/-!
# `fill_eq_doubling`'s block of four, run by the symbolic executor (x86-64)

`MultilinearFillEqDoubling.code`, 356 directives. The block loop (`.LBB758_7`, directive 64)
multiplies four entries of `lo` (96 bytes from `R9 - 64`, region 0) by the level's coordinate `rk`
(its limbs packed in YMM5 to YMM7, their pairwise `xor`s in YMM8 to YMM10, each in lanes `0` and
`2`), two at a time (`x86_64::mul_vec2`), stores the four products to `hi` (96 bytes from
`R9 + RBP - 64`, region 1) and adds them to `lo`, then steps R9 by 96 and counts R13 down: back to
directive 64, or on to the tail (`.LBB758_8`, directive 160).

Its four `vpshufb` look up `G_SPILL_256` (YMM1, `spill4`) by masks that are not literals. As in
`fill_eq_table`'s block (`Pool.FillEq.GroupExec`), the walks end after each lookup, and the next
starts with the lookup's lanes as environment variables (`vars4 i`), so that the stored values stay
small: `wM*` end before a lookup (its mask), `wG*` after it.
-/

namespace ProverX64V3Clmul.Mle.FillDbl

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Field.MultilinearFillEqDoubling
open ProverX64V3Clmul.Pool.FillEq (vars4 evenL upperL noWrite)

@[expose] public section

/-- `G_SPILL_256`'s qwords, YMM1 as `vmovdqa .LCPI758_0(%rip), %ymm1` leaves it (the lanes above
zero). -/
def spill4 : List Sym :=
  [.lit 0x6c77415a362d1b00, .lit 0xc3d8eef59982b4af, .lit 0x6c77415a362d1b00,
    .lit 0xc3d8eef59982b4af]

/-- The address `R9 + RBP`, 64 above `hi`'s four entries. -/
def hiAddrS : Sym := mkAdd64 (.reg .r9) (mkBin .mul .W64 (.reg .rbp) (.lit 1))

/-- At `.LBB758_7`: region 0 `lo`'s four entries, region 1 `hi`'s, YMM1 the table, YMM5 to YMM10
`rk`'s packed limbs. -/
def blockS : SState :=
  ((((((((init [96, 96] [] [] [] [(.reg .r9, 0, 64), (hiAddrS, 1, 64)]).setVReg .mm1
    spill4).setVReg .mm5 (evenL .mm5)).setVReg .mm6 (evenL .mm6)).setVReg .mm7
    (evenL .mm7)).setVReg .mm8 (evenL .mm8)).setVReg .mm9 (evenL .mm9)).setVReg .mm10
    (evenL .mm10))

/-- The general registers the block keeps: all but R9 and R13. -/
def blockKept : List Reg64 :=
  [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rsp, .rbp, .r8, .r10, .r11, .r12, .r14, .r15]

end

set_option Elab.async false

sym_walk wM0 := run code (jumpTable code) [86] 64 blockS
sym_walk wG0 := run code (jumpTable code) [87] 64 blockS
sym_walk wM1 := run code (jumpTable code) [95] 87 (wG0.S0.setVReg .mm3 (vars4 0))
sym_walk wG1 := run code (jumpTable code) [96] 87 (wG0.S0.setVReg .mm3 (vars4 0))
sym_walk wM2 := run code (jumpTable code) [123] 96 (wG1.S0.setVReg .mm3 (vars4 4))
sym_walk wG2 := run code (jumpTable code) [124] 96 (wG1.S0.setVReg .mm3 (vars4 4))
sym_walk wM3 := run code (jumpTable code) [132] 124 (wG2.S0.setVReg .mm4 (vars4 8))
sym_walk wG3 := run code (jumpTable code) [133] 124 (wG2.S0.setVReg .mm4 (vars4 8))
sym_walk wG4 := run code (jumpTable code) [64, 160] 133 (wG3.S0.setVReg .mm4 (vars4 12))

@[expose] public section

/-- The four lookups' masks, the lanes the executor has before each `vpshufb`. -/
def mask0 : List Sym := (wM0.S0.vreg .mm3).getD []
def mask1 : List Sym := (wM1.S0.vreg .mm3).getD []
def mask2 : List Sym := (wM2.S0.vreg .mm4).getD []
def mask3 : List Sym := (wM3.S0.vreg .mm4).getD []

/-- R13 after `decq`. -/
def r13Dec : Sym := .bin .sub .W64 (.reg .r13) (.lit 1)

end

public section

/-- Each lookup is the executor's `vpshufb` by a symbolic mask (`shufLaneSym`) of the table. -/
theorem lookups_out : wG0.S0.vreg .mm3 = some (mkLanes 4 (shufLaneSym spill4 mask0)) ∧
    wG1.S0.vreg .mm3 = some (mkLanes 4 (shufLaneSym spill4 mask1)) ∧
    wG2.S0.vreg .mm4 = some (mkLanes 4 (shufLaneSym spill4 mask2)) ∧
    wG3.S0.vreg .mm4 = some (mkLanes 4 (shufLaneSym spill4 mask3)) := by
  decide +kernel

theorem block_out : wG4.S0.vreg .mm1 = some spill4 ∧ wG4.S0.vreg .mm5 = some (evenL .mm5) ∧
    wG4.S0.vreg .mm6 = some (evenL .mm6) ∧ wG4.S0.vreg .mm7 = some (evenL .mm7) ∧
    wG4.S0.vreg .mm8 = some (evenL .mm8) ∧ wG4.S0.vreg .mm9 = some (evenL .mm9) ∧
    wG4.S0.vreg .mm10 = some (evenL .mm10) ∧
    ProverX64V3Clmul.Pool.GPowers.keepsAll wG4.S0 blockKept = true ∧
    wG4.S0.reg .r9 = some (.bin .add .W64 (.lit 96) (.reg .r9)) ∧
    wG4.S0.reg .r13 = some r13Dec := by
  decide +kernel

/-- The stores: byte `i < 96` of `lo` is byte `i % 8` of qword `i / 8`, the write `11 - i / 8` of
the list, and of `hi` the write `23 - i / 8`. -/
theorem block_writes : ∀ i < 96,
    findWrite 0 i wG4.S0.mem = some ((wG4.S0.mem.getD (11 - i / 8) noWrite).v, i % 8) ∧
    findWrite 1 i wG4.S0.mem = some ((wG4.S0.mem.getD (23 - i / 8) noWrite).v, i % 8) := by
  decide +kernel

theorem block_written : ∀ w ∈ wG4.S0.mem, w.r < 2 ∧ w.off + w.n ≤ 96 := by decide +kernel

end

/-! ## The algebra

What the walks compute, in the environment of the block: `BAtoms env H L` says that YMM5 to YMM10
hold `H = rk`'s packed limbs, that region 0 holds `lo`'s four entries `L e`, and that the variables
are the lookups (`spillVar H L`). Then each lookup's mask is the top nibble of an unreduced
coefficient's high word (`mask*_eval`), each store to `hi` a limb of `H · L e` (`storeHi_eval`) and
each store to `lo` that limb plus `L e`'s (`storeLo_eval`), by `Pool.FillEq.group_alg`, as for
`fill_eq_table`'s block. The walks' states are unfolded here, in their module.
-/

open ProverX64V3Clmul.Pool.FillEq (limb limb_mul spillVar hiOf varEC dOf)

public section

/-- The values the block reads, in the environment: `rk`'s packed limbs (lane `0` of YMM5 to
YMM10), `lo`'s four entries' limbs (region 0) and the lookups (the variables). -/
structure BAtoms [Kraken.Labels] (env : Env) (H : ProverAsm.FieldE.F192)
    (L : Nat → ProverAsm.FieldE.F192) : Prop where
  r5 : lane64 (env.zmms .mm5) 0 = H.c0
  r6 : lane64 (env.zmms .mm6) 0 = H.c1
  r7 : lane64 (env.zmms .mm7) 0 = H.c2
  r8 : lane64 (env.zmms .mm8) 0 = H.c0 ^^^ H.c1
  r9 : lane64 (env.zmms .mm9) 0 = H.c0 ^^^ H.c2
  r10 : lane64 (env.zmms .mm10) 0 = H.c1 ^^^ H.c2
  ld : ∀ e < 4, ∀ q < 3, env.load 0 (24 * e + 8 * q) 8 = limb (L e) q
  vars : ∀ n < 16, env.vars n = spillVar H L n

end

/-- Close a lane of the block's run against the model: the atoms' facts (`ha : BAtoms env H L`),
then the definitions `ids` unfolded, then `group_alg`. -/
macro "block_alg " ha:term:max " [" ids:ident,* "]" : tactic => `(tactic| (
    have l00 := ($ha).ld 0 (by decide) 0 (by decide)
    have l01 := ($ha).ld 0 (by decide) 1 (by decide)
    have l02 := ($ha).ld 0 (by decide) 2 (by decide)
    have l10 := ($ha).ld 1 (by decide) 0 (by decide)
    have l11 := ($ha).ld 1 (by decide) 1 (by decide)
    have l12 := ($ha).ld 1 (by decide) 2 (by decide)
    have l20 := ($ha).ld 2 (by decide) 0 (by decide)
    have l21 := ($ha).ld 2 (by decide) 1 (by decide)
    have l22 := ($ha).ld 2 (by decide) 2 (by decide)
    have l30 := ($ha).ld 3 (by decide) 0 (by decide)
    have l31 := ($ha).ld 3 (by decide) 1 (by decide)
    have l32 := ($ha).ld 3 (by decide) 2 (by decide)
    simp only [Nat.reduceMul, Nat.reduceAdd, limb] at l00 l01 l02 l10 l11 l12 l20 l21 l22 l30 l31 l32
    have v0 := ($ha).vars 0 (by decide)
    have v1 := ($ha).vars 1 (by decide)
    have v2 := ($ha).vars 2 (by decide)
    have v3 := ($ha).vars 3 (by decide)
    have v4 := ($ha).vars 4 (by decide)
    have v5 := ($ha).vars 5 (by decide)
    have v6 := ($ha).vars 6 (by decide)
    have v7 := ($ha).vars 7 (by decide)
    have v8 := ($ha).vars 8 (by decide)
    have v9 := ($ha).vars 9 (by decide)
    have v10 := ($ha).vars 10 (by decide)
    have v11 := ($ha).vars 11 (by decide)
    have v12 := ($ha).vars 12 (by decide)
    have v13 := ($ha).vars 13 (by decide)
    have v14 := ($ha).vars 14 (by decide)
    have v15 := ($ha).vars 15 (by decide)
    simp only [spillVar, hiOf, varEC] at v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
    unfold $[$(ids.getElems)]*
    simp only [SState.vreg, vlookup, vlaneAt, List.getD_cons_zero, List.getD_cons_succ,
      Option.getD_some, reduceIte, Sym.eval, ($ha).r5, ($ha).r6, ($ha).r7, ($ha).r8, ($ha).r9,
      ($ha).r10, l00, l01, l02, l10, l11, l12, l20, l21, l22, l30, l31, l32, v0, v1, v2, v3, v4,
      v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, hiOf, varEC, limb, Nat.reduceAdd,
      Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod]
    group_alg))

public section

variable [Kraken.Labels] {env : Env} {H : ProverAsm.FieldE.F192} {L : Nat → ProverAsm.FieldE.F192}

set_option linter.unusedSimpArgs false

theorem mask0_eval (ha : BAtoms env H L) :
    ∀ j < 4, (vlaneAt mask0 j).eval env = hiOf H L (0 + j) >>> 60 := by
  intro j hj
  interval_cases j <;> block_alg ha [mask0, wM0.S0]

theorem mask1_eval (ha : BAtoms env H L) :
    ∀ j < 4, (vlaneAt mask1 j).eval env = hiOf H L (4 + j) >>> 60 := by
  intro j hj
  interval_cases j <;> block_alg ha [mask1, wM1.S0]

theorem mask2_eval (ha : BAtoms env H L) :
    ∀ j < 4, (vlaneAt mask2 j).eval env = hiOf H L (8 + j) >>> 60 := by
  intro j hj
  interval_cases j <;> block_alg ha [mask2, wM2.S0]

theorem mask3_eval (ha : BAtoms env H L) :
    ∀ j < 4, (vlaneAt mask3 j).eval env = hiOf H L (12 + j) >>> 60 := by
  intro j hj
  interval_cases j <;> block_alg ha [mask3, wM3.S0]

set_option maxRecDepth 8000 in
/-- **The stores to `hi`**: write `23 - q` is limb `q % 3` of `rk · L (q / 3)`. -/
theorem storeHi_eval (ha : BAtoms env H L) :
    ∀ q < 12, (wG4.S0.mem.getD (23 - q) noWrite).v.eval env =
      limb (ProverAsm.FieldE.mul H (L (q / 3))) (q % 3) := by
  intro q hq
  interval_cases q <;> (rw [limb_mul]; block_alg ha [wG4.S0])

set_option maxRecDepth 8000 in
/-- **The stores to `lo`**: write `11 - q` is limb `q % 3` of `L (q / 3)` plus that of
`rk · L (q / 3)`. -/
theorem storeLo_eval (ha : BAtoms env H L) :
    ∀ q < 12, (wG4.S0.mem.getD (11 - q) noWrite).v.eval env =
      limb (L (q / 3)) (q % 3) ^^^ limb (ProverAsm.FieldE.mul H (L (q / 3))) (q % 3) := by
  intro q hq
  interval_cases q <;> (rw [limb_mul]; block_alg ha [wG4.S0])

end

end ProverX64V3Clmul.Mle.FillDbl
