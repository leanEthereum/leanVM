module

public import ProverX64V3Clmul.Pool.Leaves.Cuts
public meta import ProverX64V3Clmul.Pool.Leaves.Cuts
public import ProverAsm.Witness.X64.Lanes.Tpl
public meta import ProverAsm.Witness.X64.Lanes.Tpl
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy

/-!
# `build_leaves`' trampoline: its loops of stores, walked

The loops inside a block's step that the cuts do not split (their stores' addresses move), each a
walk from its head to its head or its exit, from a template (`ProverAsm.Witness.X64.Lanes.Tpl`):

- the three stream copies' middles (`Stream::copy`, `.LBB379_29`, `_33`, `_37`, directives `269`,
  `335`, `402`): each iteration copies 64 bytes by two `vmovups`/`vmovntdq` pairs. A loop is an
  `NtLoop`; `NtLoop.Ok`, decided here, is what its proof (`Leaves.NtLoop`) needs of its template and
  walk;
- the two paddings (`.LBB379_21`, `_24`, directives `188`, `215`): each iteration sets a 24-byte
  slot to `F192::ONE`. A loop is a `PadLoop`; `PadLoop.Ok` is decided here (`Leaves.PadLoop`).
-/

namespace ProverX64V3Clmul.Pool.Leaves

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Bus.BuildLeavesClosure8Closure0
open ProverAsm.Witness.X64.Lanes (Tpl)

@[expose] public section

/-! ## The templates -/

/-- The leaves' copy's loop: RBP the destination `A` (ghost 70), RDX the offset `c` (71), RCX the
source past 32 (72), RAX the bound (61). -/
def ntAT : Tpl where
  sizes := [64, 64]
  ro := [1]
  regs := [(.rbp, .var 70), (.rdx, .var 71), (.rcx, .var 72), (.rax, .var 61)]
  bounds := [alignFact 0 32]
  aliases := [(.bin .add .W64 (.var 71) (.var 70), 0, 0),
    (.bin .add .W64 (.lit 32) (.bin .add .W64 (.var 71) (.var 70)), 0, 32),
    (.bin .add .W64 (.var 72) (.var 71), 1, 32)]

/-- The fours' and the sixteens' copies' loop: RCX the destination (70), RDI the offset (71), RSI
the destination past 32 (73), RDX the source past 32 (72), RAX the bound (61). -/
def ntBT : Tpl where
  sizes := [64, 64]
  ro := [1]
  regs := [(.rcx, .var 70), (.rdi, .var 71), (.rsi, .var 73), (.rdx, .var 72), (.rax, .var 61)]
  bounds := [alignFact 0 32]
  aliases := [(.bin .add .W64 (.var 70) (.var 71), 0, 0), (.bin .add .W64 (.var 73) (.var 71), 0, 32),
    (.bin .add .W64 (.var 72) (.var 71), 1, 32)]

/-- A padding's loop, its slots at body offset `o0` from RSP: RSP (ghost 90), RAX the slot's offset
(91), `bnd` the end (92); region 0 the slot, region 1 `F192::ONE`. -/
def padT (bnd : Reg64) (o0 : Nat) : Tpl where
  sizes := [24, 24]
  ro := [1]
  regs := [(.rsp, .var 90), (.rax, .var 91), (bnd, .var 92)]
  labels := [(oneL, 1)]
  aliases := [(.bin .add .W64 (.var 90) (.var 91), 0, -(o0 : Int))]
  known := [⟨1, 0, 8, .lit 1⟩, ⟨1, 8, 8, .lit 0⟩, ⟨1, 16, 8, .lit 0⟩]

end

set_option Elab.async false

public section

sym_walk wNA := run code (jumpTable code) [269, 280] 269 ntAT.S
sym_walk wNB2 := run code (jumpTable code) [335, 345] 335 ntBT.S
sym_walk wNB3 := run code (jumpTable code) [402, 112] 402 ntBT.S
sym_walk wP4 := run code (jumpTable code) [188, 195] 188 (padT .rdx 3256).S
sym_walk wP16 := run code (jumpTable code) [215, 222] 215 (padT .rsi 184).S

end

@[expose] public section

/-! ## A stream copy's loop -/

/-- A stream copy's loop: its template, the walk's state, its head and exit, the offset's register
and the register an iteration overwrites besides it. -/
structure NtLoop where
  T : Tpl
  S0 : SState
  head : Nat
  out : Nat
  cr : Reg64
  clob : Reg64

/-- The loop's test: the next offset below the bound. -/
def ntCond : SBool := .cmp .ult .W64 (.bin .add .W64 (.lit 64) (.var 71)) (.var 61)

/-- The aliases a loop's template may have. -/
def ntAliases : List (Sym × Nat × Int) :=
  [(.bin .add .W64 (.var 71) (.var 70), 0, 0), (.bin .add .W64 (.var 70) (.var 71), 0, 0),
    (.bin .add .W64 (.lit 32) (.bin .add .W64 (.var 71) (.var 70)), 0, 32),
    (.bin .add .W64 (.var 73) (.var 71), 0, 32), (.bin .add .W64 (.var 72) (.var 71), 1, 32)]

/-- What a loop's template and walk state must be: the two 64-byte chunks, the source's read-only,
the destination's 32-aligned; registers the ghosts, the offset's register exactly the offset's,
the others kept; each byte of the destination's chunk the source's. -/
abbrev NtLoop.Ok (L : NtLoop) : Prop :=
  L.T.sizes = [64, 64] ∧ L.T.ro = [1] ∧ L.T.bounds = [alignFact 0 32] ∧ L.T.labels.isEmpty ∧
    L.T.known.isEmpty ∧ L.T.vregs.isEmpty ∧ (∀ a ∈ L.T.aliases, a ∈ ntAliases) ∧
    (∀ p ∈ L.T.regs, p.2 ∈ [Sym.var 70, .var 71, .var 72, .var 73, .var 61] ∧
      (p.1 = L.cr ↔ p.2 = .var 71) ∧ (p.1 = L.cr ∨ p.1 ≠ L.clob)) ∧
    L.S0.reg L.cr = some (.bin .add .W64 (.lit 64) (.var 71)) ∧
    (∀ r ∈ allRegs, r = L.cr ∨ r = L.clob ∨ L.S0.reg r = L.T.S.reg r) ∧
    (∀ r ∈ allRegs, (L.T.S.reg r).isSome) ∧
    (∀ i < 64, findWrite 0 i L.S0.mem = some (.load 1 (8 * (i / 8)) 8, i % 8)) ∧
    writesWithin L.S0 [(0, 0, 64)] = true

/-- The loop's walk: back to its head while the test holds, else its exit. -/
abbrev NtLoop.Walk (L : NtLoop) : Prop :=
  run code (jumpTable code) [L.head, L.out] L.head L.T.S =
    some [⟨[(ntCond, true)], L.S0, .at L.head⟩, ⟨[(ntCond, false)], L.S0, .at L.out⟩]

/-- The three loops. -/
def ntA : NtLoop := ⟨ntAT, wNA.S0, 269, 280, .rdx, .rsi⟩
def ntB2 : NtLoop := ⟨ntBT, wNB2.S0, 335, 345, .rdi, .r8⟩
def ntB3 : NtLoop := ⟨ntBT, wNB3.S0, 402, 112, .rdi, .r8⟩

/-! ## A padding's loop -/

/-- A padding's loop: its bound's register, its slots' body offset, its walk state, head and exit. -/
structure PadLoop where
  bnd : Reg64
  o0 : Nat
  S0 : SState
  head : Nat
  out : Nat

/-- The padding's test: the next slot not at the end. -/
def padCond : SBool := .not (.cmp .eq .W64 (.var 92) (.bin .add .W64 (.lit 24) (.var 91)))

/-- What a padding's walk state must be: the slot `F192::ONE`'s bytes, RAX advanced by 24, the other
registers kept. -/
abbrev PadLoop.Ok (P : PadLoop) : Prop :=
  P.S0.reg .rax = some (.bin .add .W64 (.lit 24) (.var 91)) ∧
    (∀ r ∈ allRegs, r = .rax ∨ P.S0.reg r = (padT P.bnd P.o0).S.reg r) ∧
    (∀ r ∈ allRegs, ((padT P.bnd P.o0).S.reg r).isSome) ∧
    (∀ i < 24, findWrite 0 i P.S0.mem = some (.lit (if i / 8 = 0 then 1 else 0), i % 8)) ∧
    writesWithin P.S0 [(0, 0, 24)] = true ∧ P.bnd ≠ .rax ∧ P.bnd ≠ .rsp

/-- The padding's walk: back to its head while the test holds, else its exit. -/
abbrev PadLoop.Walk (P : PadLoop) : Prop :=
  run code (jumpTable code) [P.head, P.out] P.head (padT P.bnd P.o0).S =
    some [⟨[(padCond, true)], P.S0, .at P.head⟩, ⟨[(padCond, false)], P.S0, .at P.out⟩]

/-- The two paddings. -/
def pad4L : PadLoop := ⟨.rdx, 3256, wP4.S0, 188, 195⟩
def pad16L : PadLoop := ⟨.rsi, 184, wP16.S0, 215, 222⟩

end

public section

theorem ntA_ok : ntA.Ok := by heavy_decide
theorem ntB2_ok : ntB2.Ok := by heavy_decide
theorem ntB3_ok : ntB3.Ok := by heavy_decide
theorem pad4_ok : pad4L.Ok := by heavy_decide
theorem pad16_ok : pad16L.Ok := by heavy_decide

theorem ntA_walk : ntA.Walk := wNA.trans rfl
theorem ntB2_walk : ntB2.Walk := wNB2.trans rfl
theorem ntB3_walk : ntB3.Walk := wNB3.trans rfl
theorem pad4_walk : pad4L.Walk := wP4.trans rfl
theorem pad16_walk : pad16L.Walk := wP16.trans rfl

end

end ProverX64V3Clmul.Pool.Leaves
