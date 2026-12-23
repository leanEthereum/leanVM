module

public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Heavy
public import ProverX64V3Clmul.Pool.GPowers.Exec
public import Bridge.ProverX64V3Clmul.Code.Field.MultilinearFoldLadder
public import ProverX64V3Clmul.Mle.FoldLadder.Contract
public meta import ProverX64V3Clmul.Mle.FoldLadder.Contract
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Pool.GPowers.Exec
public meta import Bridge.ProverX64V3Clmul.Code.Field.MultilinearFoldLadder

/-!
# `fold_ladder`'s walks (x86-64)

`MultilinearFoldLadder.code` (directives as `MultilinearFoldLadder.code`'s indices):
- `wEntry` from the entry (`entryS`): region 0 the 88 bytes from 80 below the entry's RSP (the
  frame, the entry's return address at 80), region 1 the header at RSI, region 2 the table
  `.LCPI761_0`; the pushes and the spills of RDI and RSI; no coordinate to `L7` (102), else to `L3`
  (30) with RAX the first coordinate, RDI the end of `point`, R9 the buffer, R14 the length, XMM0
  the table;
- `wL2` from `L2` (26): the next coordinate, to `L7` past the last, else to `L3`;
- `wL3` from `L3` (30), region 0 the coordinate at RAX: the length halved; none left to `L2`, else
  to `L5` (44) with the coordinate's words in XMM1 to XMM3, `i = 0`;
- `wPre` from `L5` (44), region 0 the two entries `cur[2i]`, `cur[2i + 1]` at `R9 + 2 R12`: the
  bounds checks (to the panics at 132 and 135), then the operands of `interp` up to the inlined
  product (56);
- `wPost` from 95, region 0 `cur[i]` at `R9 + R12`: the result's stores, `i + 1`, to `L5` or `L2`;
- `wL7` from `L7` (102): region 0 the frame, region 1 the header, region 2 `cur[0]`, region 3 the
  result, region 4 `free`'s GOT slot: the panic on an empty `cur`, the result's stores, the pops,
  `ret` for no capacity, else the tail call of `free`.
-/

namespace ProverX64V3Clmul.Mle.FoldLadder

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Field.MultilinearFoldLadder

@[expose] public section

def entryS : SState :=
  { init [88, 24, 16] [(.rsp, .ptr 0 80), (.rsi, .ptr 1 0)] [(foldConst, 2)] [alignFact 2 16] with
    roRegions := [1, 2] }

/-- The vector registers `rs` their atoms. -/
def withAtoms (S : SState) : List RegMm → SState
  | [] => S
  | r :: rs => withAtoms (S.setVReg r (mkLanes 8 (.vreg r))) rs

def l2S : SState := withAtoms (init [] []) [.mm0]

def l3S : SState :=
  withAtoms { init [24] [] (aliases := [(.reg .rax, 0, 0)]) with roRegions := [0] } [.mm0]

def loopS : SState :=
  withAtoms
    { init [48] [] (aliases := [(.bin .add .W64 (.reg .r9) (.bin .mul .W64 (.reg .r12) (.lit 2)), 0, 0)])
      with roRegions := [0] } [.mm0, .mm1, .mm2, .mm3]

def storeS : SState :=
  withAtoms (init [24] [] (aliases := [(.bin .add .W64 (.reg .r9) (.reg .r12), 0, 0)]))
    [.mm0, .mm1, .mm2, .mm3, .mm4]

def l7S : SState :=
  { init [88, 24, 24, 24, 8] [(.rsp, .ptr 0 8)]
      (aliases := [(.load 0 16 8, 1, 0), (.load 1 8 8, 2, 0), (.load 0 24 8, 3, 0),
        (.label "free@GOTPCREL", 4, 0)]) with roRegions := [1, 4] }.withKnownBytes 4 0 8 (.label "free")

def panicS : SState := init [40] [(.rsp, .ptr 0 8)]

end

set_option Elab.async false

sym_walk wEntry := run code (jumpTable code) [30, 102] 0 entryS
sym_walk wL2 := run code (jumpTable code) [30, 102] 26 l2S
sym_walk wL3 := run code (jumpTable code) [26, 44] 30 l3S
sym_walk wPre := run code (jumpTable code) [56, 132, 135] 44 loopS
sym_walk wPost := run code (jumpTable code) [44, 26] 95 storeS
sym_walk wL7 := run code (jumpTable code) [] 102 l7S
sym_walk wP6 := run code (jumpTable code) [] 132 panicS
sym_walk wP16 := run code (jumpTable code) [] 135 panicS

@[expose] public section

/-- The entry's writes: the spills of RSI and RDI, the pushes. -/
def entryWrites : List Write :=
  [⟨0, 16, 8, .ptr 1 0⟩, ⟨0, 24, 8, .reg .rdi⟩, ⟨0, 32, 8, .reg .rbx⟩, ⟨0, 40, 8, .reg .r12⟩,
    ⟨0, 48, 8, .reg .r13⟩, ⟨0, 56, 8, .reg .r14⟩, ⟨0, 64, 8, .reg .r15⟩, ⟨0, 72, 8, .reg .rbp⟩]

/-- The callee-saved register pushed at the frame's offset `32 + 8 j`, `j < 6`. -/
def pushedAt : Nat → Reg64
  | 0 => .rbx | 1 => .r12 | 2 => .r13 | 3 => .r14 | 4 => .r15 | _ => .rbp

/-- The end of `point`: `rdx + 8 (rcx + 2 rcx)`. -/
def rdiS : Sym :=
  .bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.bin .add .W64 (.reg .rcx) (.bin .mul .W64 (.reg .rcx) (.lit 2)))
    (.lit 8))

/-- The bounds of the loop's checks: the length rounded up to even, and down. -/
def r10S : Sym := .bin .and .W64 (.bin .add .W64 (.load 1 16 8) (.lit 1)) (.lit 18446744073709551614)
def r11S : Sym := .bin .and .W64 (.load 1 16 8) (.lit 18446744073709551614)

/-- A pair of words xored. -/
def xr (a b : Sym) : Sym := .bin .xor .W64 a b

/-- The coordinate's words in XMM1 to XMM3, as `L3` loads them. -/
def x1L : List Sym := [.load 0 0 8, .load 0 8 8]
def x2L : List Sym := [.load 0 16 8, xr (.load 0 8 8) (.load 0 0 8)]
def x3L : List Sym := [xr (.load 0 16 8) (.load 0 0 8), xr (.load 0 16 8) (.load 0 8 8)]

/-- The halved length. -/
def halfS : Sym := .bin .shr .W64 (.reg .r14) (.lit 1)

/-- The result's stores. -/
def storeWrites : List Write :=
  [⟨0, 16, 8, .reg .r13⟩, ⟨0, 8, 8, .vreg .mm4 1⟩, ⟨0, 0, 8, .vreg .mm4 0⟩]

/-- The result's stores at the end: `cur[0]`'s words. -/
def outWrites : List Write :=
  [⟨3, 8, 8, .load 2 8 8⟩, ⟨3, 0, 8, .load 2 0 8⟩, ⟨3, 16, 8, .load 2 16 8⟩]

end

public section

open ProverX64V3Clmul.Pool.GPowers (keepsAll)

theorem entryNone : wEntry.S0.mem = entryWrites ∧ wEntry.S0.reg .rsp = some (.ptr 0 8) ∧
    wEntry.S0.reg .rsi = some (.load 1 16 8) := by
  decide +kernel

theorem entryLoop : wEntry.S1.mem = entryWrites ∧ wEntry.S1.reg .rsp = some (.ptr 0 8) ∧
    wEntry.S1.reg .rax = some (.reg .rdx) ∧ wEntry.S1.reg .rsi = some (.load 1 16 8) ∧
    wEntry.S1.reg .rdi = some rdiS ∧ wEntry.S1.reg .r9 = some (.load 1 8 8) ∧
    wEntry.S1.reg .r10 = some r10S ∧ wEntry.S1.reg .r11 = some r11S ∧
    wEntry.S1.reg .r14 = some (.load 1 16 8) ∧ wEntry.S1.vreg .mm0 = some [.load 2 0 8, .load 2 8 8] := by
  decide +kernel

theorem l2Step : wL2.S0.mem = [] ∧
    wL2.S0.reg .rax = some (.bin .add .W64 (.lit 24) (.reg .rax)) ∧
    keepsAll wL2.S0 [.rsp, .rsi, .rdi, .r9, .r10, .r11, .r14] = true ∧
    wL2.S0.vreg .mm0 = some (mkLanes 8 (.vreg .mm0)) := by
  decide +kernel

theorem l3Skip : wL3.S0.mem = [] ∧ wL3.S0.reg .r14 = some halfS ∧
    keepsAll wL3.S0 [.rax, .rsp, .rsi, .rdi, .r9, .r10, .r11] = true ∧
    wL3.S0.vreg .mm0 = some (mkLanes 8 (.vreg .mm0)) := by
  decide +kernel

theorem l3Loop : wL3.S1.mem = [] ∧ wL3.S1.reg .r14 = some halfS ∧
    wL3.S1.reg .rcx = some (.lit 0) ∧ wL3.S1.reg .r12 = some (.lit 0) ∧
    wL3.S1.reg .r15 = some (.bin .add .W64 halfS halfS) ∧
    keepsAll wL3.S1 [.rax, .rsp, .rsi, .rdi, .r9, .r10, .r11] = true ∧
    wL3.S1.vreg .mm0 = some (mkLanes 8 (.vreg .mm0)) ∧ wL3.S1.vreg .mm1 = some x1L ∧
    wL3.S1.vreg .mm2 = some x2L ∧ wL3.S1.vreg .mm3 = some x3L := by
  decide +kernel

theorem preBody : wPre.S2.mem = [] ∧ wPre.S2.reg .rbx = some (.load 0 16 8) ∧
    wPre.S2.reg .rbp = some (xr (.load 0 40 8) (.load 0 16 8)) ∧
    keepsAll wPre.S2 [.rax, .rcx, .rsp, .rsi, .rdi, .r9, .r10, .r11, .r12, .r14, .r15] = true ∧
    wPre.S2.vreg .mm0 = some (mkLanes 8 (.vreg .mm0)) ∧
    wPre.S2.vreg .mm1 = some (mkLanes 8 (.vreg .mm1)) ∧
    wPre.S2.vreg .mm2 = some (mkLanes 8 (.vreg .mm2)) ∧
    wPre.S2.vreg .mm3 = some (mkLanes 8 (.vreg .mm3)) ∧
    wPre.S2.vreg .mm4 = some [.load 0 0 8, .load 0 8 8] ∧
    wPre.S2.vreg .mm5 = some [xr (.load 0 40 8) (.load 0 16 8), xr (.load 0 40 8) (.load 0 16 8)] ∧
    wPre.S2.vreg .mm6 = some [xr (.load 0 0 8) (.load 0 24 8), xr (.load 0 8 8) (.load 0 32 8)] := by
  decide +kernel

theorem postStep : wPost.S0.mem = storeWrites ∧
    wPost.S0.reg .rcx = some (.bin .add .W64 (.lit 2) (.reg .rcx)) ∧
    wPost.S0.reg .r12 = some (.bin .add .W64 (.lit 24) (.reg .r12)) ∧
    keepsAll wPost.S0 [.rax, .rsp, .rsi, .rdi, .r9, .r10, .r11, .r14, .r15] = true ∧
    wPost.S0.vreg .mm0 = some (mkLanes 8 (.vreg .mm0)) ∧
    wPost.S0.vreg .mm1 = some (mkLanes 8 (.vreg .mm1)) ∧
    wPost.S0.vreg .mm2 = some (mkLanes 8 (.vreg .mm2)) ∧
    wPost.S0.vreg .mm3 = some (mkLanes 8 (.vreg .mm3)) := by
  decide +kernel

theorem l7Free : wL7.S2.mem = outWrites ∧ wL7.S2.reg .rsp = some (.ptr 0 80) ∧
    wL7.S2.reg .rdi = some (.load 1 8 8) ∧
    ∀ j < 6, wL7.S2.reg (pushedAt j) = some (.load 0 (32 + 8 * j) 8) := by
  decide +kernel

theorem entryWrites_in : ∀ w ∈ entryWrites, w.r = 0 ∧ 16 ≤ w.off ∧ w.off + w.n ≤ 80 := by decide

theorem entryWrites_pushed : ∀ j < 6, ∀ t < 8,
    findWrite 0 (32 + 8 * j + t) entryWrites = some (.reg (pushedAt j), t) := by
  decide

theorem entryWrites_spill : ∀ t < 8, findWrite 0 (16 + t) entryWrites = some (.ptr 1 0, t) ∧
    findWrite 0 (24 + t) entryWrites = some (.reg .rdi, t) := by
  decide

theorem storeWrites_in : ∀ w ∈ storeWrites, w.r = 0 ∧ w.off + w.n ≤ 24 := by decide

theorem storeWrites_find : ∀ t < 8, findWrite 0 (0 + t) storeWrites = some (.vreg .mm4 0, t) ∧
    findWrite 0 (8 + t) storeWrites = some (.vreg .mm4 1, t) ∧
    findWrite 0 (16 + t) storeWrites = some (.reg .r13, t) := by
  decide

theorem outWrites_in : ∀ w ∈ outWrites, w.r = 3 ∧ w.off + w.n ≤ 24 := by decide

theorem outWrites_find : ∀ t < 8, findWrite 3 (0 + t) outWrites = some (.load 2 0 8, t) ∧
    findWrite 3 (8 + t) outWrites = some (.load 2 8 8, t) ∧
    findWrite 3 (16 + t) outWrites = some (.load 2 16 8, t) := by
  decide

end

end ProverX64V3Clmul.Mle.FoldLadder
