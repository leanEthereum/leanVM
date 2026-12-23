module

public import Elf.X64.Sym
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.SkipClmulSkipBlockClosure1
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.SkipClmulSkipBlockClosure1
public import ProverAsm.Model.KeccakGkr.Clmul.Skip

/-!
# `run_group`'s cofactor loop, run by the symbolic executor (x86-64)

`b91` (`.LBB236_114`) of `skip_sums`' `drain_into_slots` closure is one iteration `q` of
`run_group`'s first loop (`skip_clmul.rs:145`): the two cofactors of pack `q` of the group,
`cofactor(e[1][q], w[0], e[3][q], w[1])` and `cofactor(e[3][q], w[2], e[0][q], w[3])`, stored at
`cofactors[c][k][q]`. RAX runs from `-512` to `0` by `32`, `q = 16 + RAX / 32`.

The run starts from `cofS`, in which
- region 0 is the group's values `e[x][q]` on the stack, from `RSP + RAX + 4256`, `e[x][q]` at
  offset `512 x` (`run_group`'s `e`, five arrays of sixteen registers from `RSP + 3744`);
- region 1 is the stack words of the weights the loop does not keep in registers, from
  `RSP + 3360`;
- region 2 is `SkipBlock.cofactors` from `R15 + RAX + 22272`, word `k` of cofactor `c` at
  `512 (4 c + k)` (the box at R15, `cofactors` at byte `21760` of it);
- YMM12 and YMM14 hold words `0` and `2` of `w[0]`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1

@[expose] public section

/-- `RSP + RAX` and `R15 + RAX`, the loop's two indexed bases. -/
def stackIdxS : Sym := mkAdd64 (.reg .rsp) (mkBin .mul .W64 (.reg .rax) (.lit 1))
def boxIdxS : Sym := mkAdd64 (.reg .r15) (mkBin .mul .W64 (.reg .rax) (.lit 1))

/-- A vector register's eight lanes, its atoms. -/
def atomsL (r : RegMm) : List Sym := mkLanes 8 (Sym.vreg r)

/-- At `.LBB236_114`: region 0 the group's values `e[0][q]` to `e[3][q]` (read-only), region 1 the
weights' stack words (read-only), region 2 the cofactors; all three 32-aligned. -/
def cofS : SState :=
  ((initRo [0, 1] [1568, 320, 3616] [] []
    [alignFact 0 32, alignFact 1 32, alignFact 2 32]
    [(stackIdxS, 0, -4256), (.reg .rsp, 1, -3360), (boxIdxS, 2, -22272)]).setVReg .mm12
    (atomsL .mm12)).setVReg .mm14 (atomsL .mm14)

end

set_option Elab.async false

sym_part cof := exec b91 cofS

@[expose] public section

/-- The fallback write. -/
def noWrite : Write := ⟨0, 0, 0, .lit 0⟩

/-- Store `s` of the run, lane `s % 4` of word `s / 4 % 4` of cofactor `s / 16`; the newest write
is the list's head. -/
def cofW (s : Nat) : Sym := (cof.out.mem.getD (31 - s) noWrite).v

/-- The offset in region 1 of word `k` of weight `x`, for the words not in YMM12 and YMM14. -/
def wOff : Nat → Nat → Nat
  | 0, _ => 288
  | 1, 0 => 256 | 1, 1 => 0 | 1, _ => 224
  | 2, 0 => 192 | 2, 1 => 160 | 2, _ => 128
  | _, 0 => 96 | _, 1 => 64 | _, _ => 32

/-- The value at word `x`, lane `j` of region 0. -/
def eS (x j : Nat) : Sym := .load 0 (512 * x + 8 * j) 8

/-- Lane `j` of word `k` of weight `x`: YMM12 and YMM14 for words `0` and `2` of `w[0]`, the stack
for the others. -/
def wS (x k j : Nat) : Sym :=
  if x = 0 ∧ k = 0 then .vreg .mm12 j
  else if x = 0 ∧ k = 2 then .vreg .mm14 j
  else .load 1 (wOff x k + 8 * j) 8

/-- Lane `j` of `b·wb[k] + a·wa[k]`, the products' low (`clmul`) or high (`clmulhi`) words. -/
def partS (op : BinOp) (a wa b wb k j : Nat) : Sym :=
  .bin .xor .W64 (.bin op .W64 (eS b j) (wS wb k j)) (.bin op .W64 (eS a j) (wS wa k j))

/-- Lane `j` of word `n` of a cofactor `wa·a + wb·b`, the operands' positions and weights. -/
def cofactorS (a wa b wb n j : Nat) : Sym :=
  if n = 0 then partS .clmul a wa b wb 0 j
  else if n = 1 then .bin .xor .W64 (partS .clmul a wa b wb 1 j) (partS .clmulhi a wa b wb 0 j)
  else if n = 2 then .bin .xor .W64 (partS .clmul a wa b wb 2 j) (partS .clmulhi a wa b wb 1 j)
  else partS .clmulhi a wa b wb 2 j

/-- Cofactor `c` of `run_group`: `w[0]·e[1] + w[1]·e[3]`, `w[2]·e[3] + w[3]·e[0]`. -/
def cofLane (c n j : Nat) : Sym :=
  if c = 0 then cofactorS 1 0 3 1 n j else cofactorS 3 2 0 3 n j

end

public section

theorem cof_out : cof.exit = .cond (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 32) (.reg .rax)) (.lit 0)).not
      ".LSkipClmulSkipBlockClosure1_114" ∧
    cof.out.reg .rax = some (.bin .add .W64 (.lit 32) (.reg .rax)) ∧
    (∀ r ∈ allRegs, r ≠ .rax → cof.out.reg r = some (.reg r)) ∧
    cof.out.vreg .mm12 = some (atomsL .mm12) ∧ cof.out.vreg .mm14 = some (atomsL .mm14) := by
  decide +kernel

/-- **The stores**: byte `b` of word `k` of cofactor `c` is byte `b % 8` of store
`4 (4 c + k) + b / 8`. -/
theorem cof_writes : ∀ c < 2, ∀ k < 4, ∀ b < 32,
    findWrite 2 (512 * (4 * c + k) + b) cof.out.mem =
      some (cofW (4 * (4 * c + k) + b / 8), b % 8) := by
  decide +kernel

/-- **The stored values**, as the cofactors of the loaded values. -/
theorem cof_sym : ∀ c < 2, ∀ n < 4, ∀ j < 4, cofW (4 * (4 * c + n) + j) = cofLane c n j := by
  decide +kernel

theorem cof_written : ∀ w ∈ cof.out.mem, w.r = 2 ∧ w.n = 8 ∧ w.off % 512 + 8 ≤ 32 ∧
    w.off + 8 ≤ 3616 := by
  decide +kernel

end

/-! ## The algebra -/

public section

theorem apply_clmul (x y : BitVec 64) :
    BinOp.apply .clmul .W64 x y = ProverAsm.Model.KeccakGkr.Clmul.lo (BitVec.clmul x y) := by
  simp [BinOp.apply, ProverAsm.Model.KeccakGkr.Clmul.lo, ext, Width.bits]

theorem apply_clmulhi (x y : BitVec 64) :
    BinOp.apply .clmulhi .W64 x y = ProverAsm.Model.KeccakGkr.Clmul.hi (BitVec.clmul x y) := by
  simp [BinOp.apply, ProverAsm.Model.KeccakGkr.Clmul.hi, ext, Width.bits]

theorem apply_xor64 (x y : BitVec 64) : BinOp.apply .xor .W64 x y = x ^^^ y := rfl

open ProverAsm.Model.KeccakGkr.Clmul in
/-- What the run reads: the group's values `e x` at pack `q` (region 0), the weights `w x k`
(region 1, YMM12 and YMM14). -/
structure CofAtoms [Kraken.Labels] (env : Env) (e : Nat → Ymm) (w : Nat → Nat → Ymm) : Prop where
  ld : ∀ x < 4, x ≠ 2 → ∀ j : Fin 4, env.load 0 (512 * x + 8 * j) 8 = e x j
  wld : ∀ x < 4, ∀ k < 3, (x, k) ≠ (0, 0) → (x, k) ≠ (0, 2) → ∀ j : Fin 4,
    env.load 1 (wOff x k + 8 * j) 8 = w x k j
  r12 : ∀ j : Fin 4, lane64 (env.zmms .mm12) j = w 0 0 j
  r14 : ∀ j : Fin 4, lane64 (env.zmms .mm14) j = w 0 2 j

open ProverAsm.Model.KeccakGkr.Clmul

set_option linter.unusedSimpArgs false in
/-- **Lane `j` of a cofactor's words**: per weight word `k`, the low (`L k`) and the high (`H k`)
words of the two products, the high words carried into the next word. -/
theorem cofactor_lane (a b : Ymm) (wa wb : Nat → Ymm) (n : Nat) (j : Fin 4) :
    cofactor a wa b wb n j =
      let L := fun k ↦ lo (BitVec.clmul (b j) (wb k j)) ^^^ lo (BitVec.clmul (a j) (wa k j))
      let H := fun k ↦ hi (BitVec.clmul (b j) (wb k j)) ^^^ hi (BitVec.clmul (a j) (wa k j))
      if n = 0 then L 0 else if n = 1 then L 1 ^^^ H 0 else if n = 2 then L 2 ^^^ H 1 else H 2 := by
  unfold cofactor
  split_ifs <;> fin_cases j <;>
    simp [Ymm.unpacklo, Ymm.high, Ymm.clmul_00, Ymm.clmul_11, Ymm.ofLanes, lo_xor, hi_xor] <;>
    ac_rfl

/-- Cofactor `c` of `run_group` at the values `e` and the weights `w`. -/
def cofVal (e : Nat → Ymm) (w : Nat → Nat → Ymm) (c : Nat) : Nat → Ymm :=
  if c = 0 then cofactor (e 1) (w 0) (e 3) (w 1) else cofactor (e 3) (w 2) (e 0) (w 3)

set_option linter.unusedSimpArgs false in
/-- **A stored lane is the model's**: lane `j` of word `n` of cofactor `c`. -/
theorem cofLane_eval [Kraken.Labels] {env : Env} {e : Nat → Ymm} {w : Nat → Nat → Ymm} (ha : CofAtoms env e w)
    {c n : Nat} (hc : c < 2) (hn : n < 4) (j : Fin 4) :
    (cofLane c n j).eval env = cofVal e w c n j := by
  have he : ∀ x < 4, x ≠ 2 → (eS x j).eval env = e x j := fun x hx h2 ↦ ha.ld x hx h2 j
  have hw : ∀ x < 4, ∀ k < 3, (wS x k j).eval env = w x k j := by
    intro x hx k hk
    unfold wS
    split_ifs with h0 h2
    · obtain ⟨rfl, rfl⟩ := h0; exact ha.r12 j
    · obtain ⟨rfl, rfl⟩ := h2; exact ha.r14 j
    · exact ha.wld x hx k hk (fun h ↦ h0 (by simp_all)) (fun h ↦ h2 (by simp_all)) j
  interval_cases c <;> interval_cases n <;>
    simp only [cofLane, cofactorS, partS, cofVal, cofactor_lane, Sym.eval, apply_clmul,
      apply_clmulhi, apply_xor64, he 0 (by omega) (by omega), he 1 (by omega) (by omega),
      he 3 (by omega) (by omega), hw 0 (by omega) 0 (by omega), hw 0 (by omega) 1 (by omega),
      hw 0 (by omega) 2 (by omega), hw 1 (by omega) 0 (by omega), hw 1 (by omega) 1 (by omega),
      hw 1 (by omega) 2 (by omega), hw 2 (by omega) 0 (by omega), hw 2 (by omega) 1 (by omega),
      hw 2 (by omega) 2 (by omega), hw 3 (by omega) 0 (by omega), hw 3 (by omega) 1 (by omega),
      hw 3 (by omega) 2 (by omega), reduceIte, Nat.reduceEqDiff, ite_true, ite_false,
      one_ne_zero, OfNat.ofNat_ne_zero]

end

end ProverX64V3Clmul.KeccakGkr.Skip
