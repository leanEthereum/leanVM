module

public import ProverX64V3Clmul.Pool.GPowers.Contract
public meta import ProverX64V3Clmul.Pool.GPowers.Contract
public import ProverX64V3Clmul.Pool.Pdep
public import ProverX64V3Clmul.Pool.GPowers.SeedModel

/-!
# The trampoline's vector code, run by the symbolic executor (x86-64)

`b1`'s two moves and the seed's blocks, from a state where XMM0 and XMM1 hold the seed's constants
(`seedS`: their low two lanes the constants' literals, the others their atoms):

- `b8` (`L12`): RAX `1`, RBX `2` (`g`), R11 `0`, then `L13`;
- `b11` (`L13`): the exponent's low bit, `0` to `L15`;
- `b12`: the product `mulAsm RAX RBX` into RAX. The executor shuffles bytes by a literal mask only,
  so it runs up to `vpshufb` (`v12a`), the mask's lanes (XMM4) then being the high word of a
  product, below `16`, and from `vpshufb` on with that word as a literal `c` (`v12b c`) for each
  `c < 16` (`v12b_out`);
- `b10` (`L15`): the square `sqAsm` of RBX, the exponent R11:R10 shifted right by one, and `L16`
  if it is then `0`. Around its two `pdep`s (`step_pdep`) it runs in three slices, the `pdep`s'
  results the environment's variables `0` and `1`.

`v1` runs `b1`'s moves from a state with the constant's 16 bytes at region `0`, `.LCPI766_0`, its
base 16-aligned by a bound (`alignFact`).
-/

namespace ProverX64V3Clmul.Pool.GPowers

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool ProverX64V3Clmul.Pool.Closure0Closure0
open ProverAsm.Runtime (gPowersConst)

@[expose] public section

/-- XMM0's and XMM1's lanes in `seedS`: the constants' two lanes, then the atoms. -/
def lanes0 : List Sym := [.lit 27, .lit 0] ++ (List.range 6).map fun j ↦ .vreg .mm0 (j + 2)
def lanes1 : List Sym := [.lit constLo, .lit constHi] ++ (List.range 6).map fun j ↦ .vreg .mm1 (j + 2)

/-- A seed block's starting state: every register its atom, XMM0 and XMM1 the constants. -/
def seedS : SState := ((init []).setVReg .mm0 lanes0).setVReg .mm1 lanes1

/-- The product's sum before the lookup, `r · b`'s low word and its high word times `27`'s. -/
def prodS : Sym :=
  .bin .xor .W64 (.bin .clmul .W64 (.reg .rax) (.reg .rbx))
    (.bin .clmul .W64 (.bin .clmulhi .W64 (.reg .rax) (.reg .rbx)) (.lit 27))

/-- The high word that indexes the lookup. -/
def idxS : Sym := .bin .clmulhi .W64 (.bin .clmulhi .W64 (.reg .rax) (.reg .rbx)) (.lit 27)

/-- RAX after `b12` with the index `c`: the sum, and the looked-up byte unless it is `0`. -/
def raxS (c : Nat) : Sym := if spillByte c = 0 then prodS else .bin .xor .W64 prodS (.lit (spillByte c))

/-- The square's spill `sqV` of the high half (the variable `1`), and the square `sqAsm`. -/
def sqVS : Sym :=
  .bin .xor .W64 (.bin .or .W64 (.bin .shr .W64 (.var 1) (.lit 60)) (.bin .shr .W64 (.var 1) (.lit 61)))
    (.var 1)
def sqS : Sym :=
  .bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shl .W64 sqVS (.lit 4)) (.bin .mul .W64 sqVS (.lit 8)))
    (.bin .xor .W64 (.bin .add .W64 sqVS sqVS) (.var 0))) sqVS

/-- The exponent's halves shifted right by one. -/
def expLoS : Sym := .tern .shrd .W64 (.reg .r10) (.reg .r11) (.lit 1)
def expHiS : Sym := .bin .shr .W64 (.reg .r11) (.lit 1)

/-- The registers `b12`, `b8` and `b10` keep, each its atom. -/
def allButRax : List Reg64 :=
  [.rbx, .rcx, .rdx, .rsi, .rdi, .rsp, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]
def b8Kept : List Reg64 :=
  [.rcx, .rdx, .rsi, .rdi, .rsp, .rbp, .r8, .r9, .r10, .r12, .r13, .r14, .r15]
def b10Kept : List Reg64 := [.rax, .rcx, .rdx, .rsi, .rdi, .rsp, .rbp, .r8, .r9, .r13]

/-- At `b1`'s moves: region 0 the constant, at the label `.LCPI766_0`, 16-aligned. -/
def vmovS : SState := { init [16] [] [(gPowersConst, 0)] [alignFact 0 16] with roRegions := [0] }

end

set_option Elab.async false

sym_part v1 := exec (slice b1 4 2) vmovS
sym_part v8 := exec b8 seedS
sym_part v11 := exec b11 seedS
sym_part v12a := exec (slice b12 0 5) seedS
sym_part v10a := exec (slice b10 0 1) seedS
sym_part v10b := exec (slice b10 2 1) (seedS.setReg .r14 (some (.var 0)))
sym_part v10c := exec (slice b10 4 19) (v10b.out.setReg .rbx (some (.var 1)))

@[expose] public section

/-- `b12` from `vpshufb` on, with XMM4's two lanes the literal `c`. -/
def v12b (c : Nat) : Option (SState × Exit) :=
  exec (slice b12 5 5) (v12a.out.setVReg .mm4 [.lit c, .lit c])

/-- What `v12b_out` checks of a run of `v12b`. -/
def v12bOk (c : Nat) : Option (SState × Exit) → Bool
  | some (S, x) => x == .jump label_15 && S.reg .rax == some (raxS c) &&
      keepsAll S allButRax && S.vreg .mm0 == some lanes0 && S.vreg .mm1 == some lanes1 &&
      S.mem.isEmpty
  | none => false

end

public section

theorem v1_out : v1.exit = .fall ∧ v1.out.vreg .mm0 = some [.reg .rax] ∧
    v1.out.vreg .mm1 = some [.load 0 0 8, .load 0 8 8] ∧ keepsAll v1.out allRegs = true ∧
    v1.out.mem = [] := by decide +kernel

theorem v8_out : v8.exit = .jump label_13 ∧ v8.out.reg .rax = some (.lit 1) ∧
    v8.out.reg .rbx = some (.lit 2) ∧ v8.out.reg .r11 = some (.lit 0) ∧
    keepsAll v8.out b8Kept = true ∧ v8.out.vreg .mm0 = some lanes0 ∧
    v8.out.vreg .mm1 = some lanes1 ∧ v8.out.mem = [] := by decide +kernel

theorem v11_out : v11.exit = .cond (.cmp .eq .W8 (.bin .and .W8 (.reg .r10) (.lit 1)) (.lit 0))
      label_15 ∧ keepsAll v11.out allRegs = true ∧ v11.out.vreg .mm0 = some lanes0 ∧
    v11.out.vreg .mm1 = some lanes1 ∧ v11.out.mem = [] := by decide +kernel

theorem v12a_out : v12a.exit = .fall ∧ v12a.out.vreg .mm4 = some [
      .bin .or .W64 (.un .trunc .W32 idxS) (.bin .shl .W64 (.bin .shr .W64 idxS (.lit 32)) (.lit 32)),
      .bin .or .W64 (.un .trunc .W32 idxS) (.bin .shl .W64 (.bin .shr .W64 idxS (.lit 32)) (.lit 32))] ∧
    v12a.out.mem = [] := by decide +kernel

theorem v12b_out : ∀ c : Fin 16, v12bOk c (v12b c) = true := by decide +kernel

theorem v10a_out : v10a.exit = .fall ∧ v10a.out = seedS := by decide +kernel

theorem slice_b10_1 : slice b10 1 1 = [pdepDir .r14 .rbx .r9] := by decide +kernel
theorem slice_b10_3 : slice b10 3 1 = [pdepDir .rbx .rbx .r9] := by decide +kernel

theorem seedS_reg (r : Reg64) : seedS.reg r = some (.reg r) := by cases r <;> rfl

/-- `b12`'s run from `vpshufb`, the index `c < 16`. -/
theorem v12b_spec {c : Nat} (hc : c < 16) : ∃ S, v12b c = some (S, .jump label_15) ∧
    S.reg .rax = some (raxS c) ∧ keepsAll S allButRax = true ∧ S.vreg .mm0 = some lanes0 ∧
    S.vreg .mm1 = some lanes1 ∧ S.mem = [] := by
  have h := v12b_out ⟨c, hc⟩
  simp only at h
  generalize v12b c = r at h ⊢
  rcases r with _ | ⟨S, x⟩
  · cases h
  · simp only [v12bOk, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
    obtain ⟨⟨⟨⟨⟨hx, hr⟩, hk⟩, h0⟩, h1⟩, hm⟩ := h
    exact ⟨S, by rw [hx], hr, hk, h0, h1, hm⟩

theorem v10c_out : v10c.exit = .cond (.cmp .eq .W64 (.bin .or .W64 expLoS expHiS) (.lit 0)) label_16 ∧
    v10c.out.reg .rbx = some sqS ∧ v10c.out.reg .r10 = some expLoS ∧ v10c.out.reg .r11 = some expHiS ∧
    keepsAll v10c.out b10Kept = true ∧
    v10c.out.vreg .mm0 = some lanes0 ∧ v10c.out.vreg .mm1 = some lanes1 ∧ v10c.out.mem = [] := by
  decide +kernel

theorem v10b_out : v10b.exit = .fall ∧ v10b.out.reg .rbx = some (.bin .shr .W64 (.reg .rbx) (.lit 32)) ∧
    v10b.out.reg .r14 = some (.var 0) ∧ v10b.out.reg .r9 = some (.reg .r9) := by decide +kernel

end

end ProverX64V3Clmul.Pool.GPowers
