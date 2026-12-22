module

public import Elf.X64.Sym
public import ProverX64V3Clmul.Pool.Basic
public meta import ProverX64V3Clmul.Pool.Basic
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.SkipClmulSkipBlockClosure1
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.SkipClmulSkipBlockClosure1
public import ProverX64V3Clmul.KeccakGkr.Skip.CofactorExec
public import ProverX64V3Clmul.KeccakGkr.Skip.GetExec
public import ProverAsm.Model.KeccakGkr.Clmul.LayerLink

namespace ProverX64V3Clmul.KeccakGkr.Skip

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1
open ProverX64V3Clmul.Pool (slice)

@[expose] public section

/-! ## The run's words, written short -/

namespace AM

def x2 (a b : Sym) : Sym := .bin .xor .W64 a b
/-- `a` times word `k` of the group's weight, at region `gr`: the product's low and high words. -/
def cl (gr : Nat) (a : Sym) (k : Nat) : Sym := .bin .clmul .W64 a (.load gr (8 * k) 8)
def ch (gr : Nat) (a : Sym) (k : Nat) : Sym := .bin .clmulhi .W64 a (.load gr (8 * k) 8)
/-- A word split into its two dwords and put back together (`vpblendd`'s dword lanes). -/
def sp (x : Sym) : Sym :=
  .bin .or .W64 (.un .trunc .W32 x) (.bin .shl .W64 (.bin .shr .W64 x (.lit 32)) (.lit 32))
/-- Word `t` of the totals, at region `tr`. -/
def tt (tr t : Nat) : Sym := .load tr (8 * t) 8
def z : Sym := .lit 0

/-- `get`'s four words as the slot's loads leave them (`get_eval`): `halfS 0 0` and
`halfS k 0 ⊕ halfS (k - 1) 1`. -/
def g : Nat → Sym
  | 0 => halfS 0 0
  | k + 1 => x2 (halfS (k + 1) 0) (halfS k 1)

end AM

open AM in
/-- The seven words both reductions store, total word `t` at `8 t` of region `tr`, newest first,
for `get`'s words in region 0 and the group's weight in region `gr`. -/
def amWords (gr tr : Nat) : List Sym :=
  let cl := cl gr; let ch := ch gr; let tt := tt tr
  [x2 (tt 6) (ch (g 3) 2),
  x2 (x2 z (tt 5)) (x2 (x2 (x2 z (sp (ch (g 2) 2))) (sp (ch (g 3) 1))) (sp (cl (g 3) 2))),
  x2 (x2 z (tt 4)) (x2 (x2 (x2 (x2 (sp (ch (g 1) 2)) (sp (ch (g 2) 1))) (sp (cl (g 2) 2)))
    (sp (ch (g 3) 0))) (sp (cl (g 3) 1))),
  x2 (x2 (sp (ch (g 0) 2)) (tt 3)) (x2 (x2 (x2 (x2 (sp (ch (g 1) 1)) (sp (cl (g 1) 2)))
    (sp (ch (g 2) 0))) (sp (cl (g 2) 1))) (sp (cl (g 3) 0))),
  x2 (x2 z (tt 2)) (x2 (x2 (x2 (x2 (sp (ch (g 0) 1)) (sp (cl (g 0) 2))) (sp (sp (ch (g 1) 0))))
    (sp (cl (g 1) 1))) (sp (cl (g 2) 0))),
  x2 (x2 (cl (g 1) 0) (cl (g 0) 1)) (x2 (ch (g 0) 0) (tt 1)),
  x2 (tt 0) (cl (g 0) 0)]

/-- The stores of `amWords` at region `tr`. -/
def amMem (gr tr : Nat) : List Write :=
  (List.range 7).reverse.zipWith (fun t v ↦ ⟨tr, 8 * t, 8, v⟩) (amWords gr tr)

/-! ## The first reduction, `b130`: group `0`, slot `i < 64 ? i : 128` (RDI) -/

/-- RDI's slot, times `128`. -/
def slot0S : Sym :=
  .bin .shl .W64 (.ite (.cmp .ult .W64 (.reg .rdi) (.lit 64)) (.reg .rdi) (.lit 128)) (.lit 7)

/-- `R15` plus it: the slot's sums. -/
def acc0S : Sym := mkAdd64 (.reg .r15) (mkBin .mul .W64 slot0S (.lit 1))

/-- The group's weight: `groups.ptr + 24 RAX`, the vector's header at region 2. -/
def grp0S : Sym :=
  mkAdd64 (.load 2 8 8) (mkBin .mul .W64 (.bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .rax)
    (.lit 2))) (.lit 8))

/-- At `b130`: region 0 the slot's sums, region 1 the stack (`&groups` at `RSP + 32`), region 2
`groups`' header, region 3 the group's weight (all four read-only), region 4 the slot's totals at
RDX. -/
def red0S : SState :=
  initRo [0, 1, 2, 3] [128, 40, 24, 24, 56] [(.rsp, .ptr 1 0)] [] []
    [(acc0S, 0, 0), (.load 1 32 8, 2, 0), (grp0S, 3, 0), (.reg .rdx, 4, 0)]

/-! ## The second reduction, `b133`: group `1`, slot `i < 64 ? 64 + i : 129` (RDX) -/

def slot1S : Sym :=
  .bin .shl .W64 (.ite (.not (.cmp .ult .W64 (.reg .rdx) (.lit 64))) (.lit 129)
    (.bin .add .W64 (.reg .rdx) (.lit 64))) (.lit 7)

def acc1S : Sym := mkAdd64 (.reg .r15) (mkBin .mul .W64 slot1S (.lit 1))

/-- The group's weight: `groups.ptr + 24 R12`, the vector's header at RAX (region 2). -/
def grp1S : Sym :=
  mkAdd64 (.load 2 8 8) (mkBin .mul .W64 (.bin .add .W64 (.reg .r12) (.bin .mul .W64 (.reg .r12)
    (.lit 2))) (.lit 8))

/-- At `b133`: region 0 the slot's sums, region 2 `groups`' header at RAX, region 3 the group's
weight (read-only), region 1 the stack (the totals' cursor at `RSP + 16`), region 4 the totals. -/
def red1S : SState :=
  initRo [0, 2, 3] [128, 24, 24, 24, 56] [(.rsp, .ptr 1 0)] [] []
    [(acc1S, 0, 0), (.reg .rax, 2, 0), (grp1S, 3, 0), (.load 1 16 8, 4, 0)]

/-- The stack's 512 bytes at RSP, read-only: `b127`, `b131`, `b134`. -/
def stkS : SState := initRo [0] [512] [(.rsp, .ptr 0 0)]

/-- At `b128`: the stack (it stores `&groups` at `RSP + 32`), and the task closure at
`RSP + 240` (read-only). -/
def b128S : SState := initRo [1] [512, 32] [(.rsp, .ptr 0 0)] [] [] [(.load 0 240 8, 1, 0)]

/-- At `b129` and `b132`, the bound check of the group's index: region 0 the stack, region 1
`groups`' header (at `RSP + 32`, or at RAX for `b132`). -/
def chk0S : SState := initRo [0, 1] [40, 24] [(.rsp, .ptr 0 0)] [] [] [(.load 0 32 8, 1, 0)]
def chk1S : SState := initRo [0, 1] [40, 24] [(.rsp, .ptr 0 0)] [] [] [(.reg .rax, 1, 0)]

end

set_option Elab.async false

sym_part rd127 := exec b127 stkS
sym_part rd128 := exec b128 b128S
sym_part rd131 := exec b131 stkS
sym_part rd134 := exec b134 stkS
sym_part chk0 := exec b129 chk0S
sym_part chk1 := exec b132 chk1S
sym_part red0 := exec b130 red0S
sym_part red1 := exec b133 red1S

public section

theorem stkS_reg : stkS.reg .rsp = some (.ptr 0 0) ∧
    ∀ r ∈ allRegs, r ≠ .rsp → stkS.reg r = some (.reg r) := by decide +kernel
theorem b128S_reg : b128S.reg .rsp = some (.ptr 0 0) ∧
    ∀ r ∈ allRegs, r ≠ .rsp → b128S.reg r = some (.reg r) := by decide +kernel

/-- `b127`: the totals' length (`RSP + 488`) tested against zero, the row (`RSP + 472`) in RAX. -/
theorem rd127_out : rd127.exit = .cond (.cmp .eq .W64 (.bin .and .W64 (.load 0 488 8) (.load 0 488 8))
      (.lit 0)) ".LSkipClmulSkipBlockClosure1_156" ∧ rd127.out.mem = [] ∧
    rd127.out.reg .rax = some (.load 0 472 8) ∧ rd127.out.reg .rcx = some (.load 0 488 8) ∧
    ∀ r ∈ allRegs, r ≠ .rax → r ≠ .rcx → rd127.out.reg r = some ((stkS.reg r).getD (.reg r)) := by
  decide +kernel

/-- `b128`: R13 the totals' end, RDX their start (`RSP + 16`), RAX twice the row, `&groups` from
the task closure stored at `RSP + 32`, RDI zero. -/
theorem rd128_out : rd128.exit = .fall ∧ rd128.out.mem = [⟨0, 32, 8, .load 1 24 8⟩] ∧
    rd128.out.reg .rax = some (.bin .add .W64 (.reg .rax) (.reg .rax)) ∧
    rd128.out.reg .rdx = some (.load 0 16 8) ∧ rd128.out.reg .rdi = some (.lit 0) ∧
    rd128.out.reg .r13 = some (.bin .add .W64 (.load 0 16 8) (.bin .mul .W64 (.reg .rcx) (.lit 56))) ∧
    ∀ r ∈ allRegs, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → r ≠ .rdi → r ≠ .r13 →
      rd128.out.reg r = some ((b128S.reg r).getD (.reg r)) := by
  decide +kernel

/-- `b131`: R12 the next group's index, RDX zero, RAX `&groups` (`RSP + 32`). -/
theorem rd131_out : rd131.exit = .fall ∧ rd131.out.mem = [] ∧
    rd131.out.reg .rax = some (.load 0 32 8) ∧ rd131.out.reg .rdx = some (.lit 0) ∧
    rd131.out.reg .r12 = some (.bin .add .W64 (.reg .rax) (.lit 1)) ∧
    ∀ r ∈ allRegs, r ≠ .rax → r ≠ .rdx → r ≠ .r12 → r ≠ .r14 →
      rd131.out.reg r = some ((stkS.reg r).getD (.reg r)) := by
  decide +kernel

/-- `b134`: the next task (`RSP + 480`) against the claim's end (`RSP + 248`); R12, R13 restored. -/
theorem rd134_out : rd134.exit = .cond (.not (.cmp .eq .W64 (.load 0 480 8) (.load 0 248 8)))
      ".LSkipClmulSkipBlockClosure1_46" ∧ rd134.out.mem = [] ∧
    rd134.out.reg .rdi = some (.load 0 480 8) ∧ rd134.out.reg .r12 = some (.load 0 464 8) ∧
    rd134.out.reg .r13 = some (.load 0 240 8) ∧
    ∀ r ∈ allRegs, r ≠ .rdi → r ≠ .r12 → r ≠ .r13 →
      rd134.out.reg r = some ((stkS.reg r).getD (.reg r)) := by
  decide +kernel

theorem chk0_out : chk0.exit = .cond (.not (.cmp .ult .W64 (.reg .rax) (.load 1 16 8)))
      ".LSkipClmulSkipBlockClosure1_57" ∧ chk0.out.mem = [] ∧
    ∀ r ∈ allRegs, r ≠ .rsi → chk0.out.reg r = some ((chk0S.reg r).getD (.reg r)) := by
  decide +kernel

theorem chk1_out : chk1.exit = .cond (.not (.cmp .ult .W64 (.reg .r12) (.load 1 16 8)))
      ".LSkipClmulSkipBlockClosure1_153" ∧ chk1.out.mem = [] ∧
    ∀ r ∈ allRegs, r ≠ .rsi → chk1.out.reg r = some ((chk1S.reg r).getD (.reg r)) := by
  decide +kernel

theorem red0_out : red0.exit = .cond (.not (.cmp .eq .W64 (.bin .add .W64 (.lit 56) (.reg .rdx))
      (.reg .r13))) ".LSkipClmulSkipBlockClosure1_56" ∧
    red0.out.mem = amMem 3 4 ∧
    red0.out.reg .rdi = some (.bin .add .W64 (.reg .rdi) (.lit 1)) ∧
    red0.out.reg .rdx = some (.bin .add .W64 (.lit 56) (.reg .rdx)) ∧
    red0.out.reg .rcx = some (.reg .r13) ∧
    ∀ r ∈ [.rax, .rsp, .rbp, .r13, .r15], red0.out.reg r = some ((red0S.reg r).getD (.reg r)) := by
  decide +kernel

theorem red1_out : red1.exit = .cond (.not (.cmp .eq .W64 (.bin .add .W64 (.lit 56) (.load 1 16 8))
      (.reg .r13))) ".LSkipClmulSkipBlockClosure1_152" ∧
    red1.out.mem = ⟨1, 16, 8, .bin .add .W64 (.lit 56) (.load 1 16 8)⟩ :: amMem 3 4 ∧
    red1.out.reg .rdx = some (.bin .add .W64 (.reg .rdx) (.lit 1)) ∧
    red1.out.reg .rbx = some (.bin .add .W64 (.lit 56) (.load 1 16 8)) ∧
    ∀ r ∈ [.rax, .rcx, .rsp, .rbp, .r12, .r13, .r14, .r15],
      red1.out.reg r = some ((red1S.reg r).getD (.reg r)) := by
  decide +kernel

/-- The initial states' registers: RSP the stack, the others themselves. -/
theorem chk0S_reg : chk0S.reg .rsp = some (.ptr 0 0) ∧
    ∀ r ∈ allRegs, r ≠ .rsp → chk0S.reg r = some (.reg r) := by decide +kernel
theorem chk1S_reg : chk1S.reg .rsp = some (.ptr 0 0) ∧
    ∀ r ∈ allRegs, r ≠ .rsp → chk1S.reg r = some (.reg r) := by decide +kernel
theorem red0S_reg : red0S.reg .rsp = some (.ptr 1 0) ∧
    ∀ r ∈ allRegs, r ≠ .rsp → red0S.reg r = some (.reg r) := by decide +kernel
theorem red1S_reg : red1S.reg .rsp = some (.ptr 1 0) ∧
    ∀ r ∈ allRegs, r ≠ .rsp → red1S.reg r = some (.reg r) := by decide +kernel

/-- The stores' words: total word `t`, byte `j`. -/
theorem amMem_find : ∀ t < 7, ∀ j < 8,
    findWrite 4 (8 * t + j) (amMem 3 4) = some ((amWords 3 4).getD (6 - t) AM.z, j) := by
  decide +kernel

theorem red1_find : ∀ t < 7, ∀ j < 8,
    findWrite 4 (8 * t + j) red1.out.mem = some ((amWords 3 4).getD (6 - t) AM.z, j) := by
  rw [red1_out.2.1]; decide +kernel

/-- `b133`'s store of the totals' cursor at `RSP + 16`. -/
theorem red1_findStk : ∀ j < 8,
    findWrite 1 (16 + j) red1.out.mem = some (.bin .add .W64 (.lit 56) (.load 1 16 8), j) := by
  rw [red1_out.2.1]; decide +kernel

theorem red1_written : ∀ w ∈ red1.out.mem,
    (w.r = 4 ∧ w.off + w.n ≤ 56) ∨ (w.r = 1 ∧ w.off = 16 ∧ w.n = 8) := by
  rw [red1_out.2.1]; decide +kernel

/-- The stores: the totals' 56 bytes. -/
theorem amMem_written : ∀ w ∈ amMem 3 4, w.r = 4 ∧ w.off + w.n ≤ 56 := by decide +kernel

open ProverAsm.Model.KeccakGkr.Clmul

/-- **`add_mul` of four words by three**, word by word: total word `t` plus the products'
low words at `i + k = t` and high words at `i + k + 1 = t`. -/
theorem addMul43 (tot a b : ℕ → BitVec 64) :
    let L := fun i k ↦ lo (BitVec.clmul (a i) (b k))
    let H := fun i k ↦ hi (BitVec.clmul (a i) (b k))
    addMul 4 3 tot a b 0 = tot 0 ^^^ L 0 0 ∧
    addMul 4 3 tot a b 1 = tot 1 ^^^ L 0 1 ^^^ L 1 0 ^^^ H 0 0 ∧
    addMul 4 3 tot a b 2 = tot 2 ^^^ L 0 2 ^^^ L 1 1 ^^^ L 2 0 ^^^ H 0 1 ^^^ H 1 0 ∧
    addMul 4 3 tot a b 3 = tot 3 ^^^ L 1 2 ^^^ L 2 1 ^^^ L 3 0 ^^^ H 0 2 ^^^ H 1 1 ^^^ H 2 0 ∧
    addMul 4 3 tot a b 4 = tot 4 ^^^ L 2 2 ^^^ L 3 1 ^^^ H 1 2 ^^^ H 2 1 ^^^ H 3 0 ∧
    addMul 4 3 tot a b 5 = tot 5 ^^^ L 3 2 ^^^ H 2 2 ^^^ H 3 1 ∧
    addMul 4 3 tot a b 6 = tot 6 ^^^ H 3 2 := by
  intro L H
  simp only [addMul, List.range_succ, List.range_zero, List.nil_append,
    Function.update_apply]
  simp only [L, H]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> ac_rfl

theorem sp_eval [Kraken.Labels] (env : Env) (x : Sym) : (AM.sp x).eval env = x.eval env := by
  simp only [AM.sp, Sym.eval, UnOp.apply, BinOp.apply]
  generalize x.eval env = v
  simp [ext, low, Width.bits, shiftCount, shiftMask]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi64 : i < 64 := hi
  by_cases h : i < 32
  · simp [h, hi64]
  · simp only [h, hi64, show 32 + (i - 32) = i by omega, BitVec.getLsbD_or, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, decide_true, decide_false]
    simp [hi64]

/-- **The run's stores are `add_mul`'s words**: with `get`'s words `a` in the registers as `gsum`
leaves them, the group's weight `b` in region `gr` and the totals `tot` in region `tr`, the store
at `8 t` is word `t` of `addMul 4 3 tot a b`. -/
theorem amWords_eval [Kraken.Labels] {env : Env} {gr tr : Nat} {tot a b : ℕ → BitVec 64}
    (ha : ∀ k < 4, (AM.g k).eval env = a k) (hb : ∀ k < 3, env.load gr (8 * k) 8 = b k)
    (ht : ∀ t < 7, env.load tr (8 * t) 8 = tot t) :
    ∀ t < 7, ((amWords gr tr).getD (6 - t) AM.z).eval env = addMul 4 3 tot a b t := by
  have ha0 := ha 0 (by omega); have ha1 := ha 1 (by omega); have ha2 := ha 2 (by omega)
  have ha3 := ha 3 (by omega)
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := addMul43 tot a b
  have hb0 : env.load gr 0 8 = b 0 := hb 0 (by omega)
  have hb1 : env.load gr 8 8 = b 1 := hb 1 (by omega)
  have hb2 : env.load gr 16 8 = b 2 := hb 2 (by omega)
  have ht0 : env.load tr 0 8 = tot 0 := ht 0 (by omega)
  have ht1 : env.load tr 8 8 = tot 1 := ht 1 (by omega)
  have ht2 : env.load tr 16 8 = tot 2 := ht 2 (by omega)
  have ht3 : env.load tr 24 8 = tot 3 := ht 3 (by omega)
  have ht4 : env.load tr 32 8 = tot 4 := ht 4 (by omega)
  have ht5 : env.load tr 40 8 = tot 5 := ht 5 (by omega)
  have ht6 : env.load tr 48 8 = tot 6 := ht 6 (by omega)
  intro t htl
  interval_cases t <;>
  simp only [amWords, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero] <;>
  simp only [AM.x2, AM.cl, AM.ch, AM.tt, AM.z, sp_eval, Nat.mul_zero, Nat.mul_one, Nat.reduceMul, Sym.eval, apply_xor64, apply_clmul, apply_clmulhi, ha0, ha1, ha2, ha3, hb0, hb1, hb2,
    ht0, ht1, ht2, ht3, ht4, ht5, ht6, h0, h1, h2, h3, h4, h5, h6] <;>
  ac_rfl

/-- **`get`'s words, as the reductions read them**: with slot `p`'s sums of `sb` in region 0. -/
theorem g_eval [Kraken.Labels] {env : Env} (sb : SkipBlock) (p : Nat)
    (hld : ∀ k < 4, ∀ j : Fin 4, env.load 0 (32 * k + 8 * j) 8 = sb.acc p k j) :
    ∀ k < 4, (AM.g k).eval env = getW sb p k := by
  obtain ⟨h0, h1, h2, h3⟩ := get_eval sb p hld
  intro k hk
  interval_cases k
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- **A reduction's stores are `add_mul` of the slot's `get`**: with slot `p`'s sums of `sb` in
region 0, the group's weight `b` in region `gr` and the totals `tot` in region `tr`, the store at
`8 t` is word `t` of `addMul 4 3 tot (getW sb p) b`. -/
theorem amWords_get [Kraken.Labels] {env : Env} {gr tr : Nat} (sb : SkipBlock) (p : Nat)
    {tot b : ℕ → BitVec 64}
    (hld : ∀ k < 4, ∀ j : Fin 4, env.load 0 (32 * k + 8 * j) 8 = sb.acc p k j)
    (hb : ∀ k < 3, env.load gr (8 * k) 8 = b k) (ht : ∀ t < 7, env.load tr (8 * t) 8 = tot t) :
    ∀ t < 7, ((amWords gr tr).getD (6 - t) AM.z).eval env = addMul 4 3 tot (getW sb p) b t :=
  amWords_eval (g_eval sb p hld) hb ht

end

end ProverX64V3Clmul.KeccakGkr.Skip
