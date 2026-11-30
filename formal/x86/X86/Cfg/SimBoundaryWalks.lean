module

public import X86.Cfg.Sim2Alloc
public import X86.Code.F.Layout_boundary_blocks_9b0efd2c
public meta import X86.Code.F.Layout_boundary_blocks_9b0efd2c
public meta import X86.Sym
public meta import X86.Cfg.Sim2Kit

/-!
# `cpu::layout::boundary_blocks`: cuts, walks and edge checks

Eight cuts: the entry, back from `g_pow` (17), the merge before the first `malloc` (28), back from each
`malloc` (31, 69, 77, 93) and from `grow_amortized` (50). Region 0 is the frame from the calls' return slot up, 1
`out`, 2 and 3 the read-only constants, 4 the bytecode block's coordinates (96 bytes from `malloc`, then 512 after
`grow_amortized`), 5 the three blocks, 6 the state block's coordinates, 7 the memory block's. Every edge is one
decision.
-/

namespace X86.Cfg.Boundary

open X86 X86.Sym X86.Cfg X86.Code.F.Layout_boundary_blocks_9b0efd2c

@[expose] public section

def lAnon : Label := ".Lanon.9e5b8a2d7c0f"
def lCpi : Label := ".LCPI.Layout_boundary_blocks_9b0efd2c.1"
/-- The constants' words. -/
def lw : List Write :=
  [⟨2, 0, 8, .lit 0⟩, ⟨2, 8, 8, .lit 1⟩, ⟨2, 16, 8, .lit 0⟩, ⟨2, 24, 8, .lit 0⟩, ⟨3, 0, 4, .lit 0x80005⟩]
/-- The pushes and the return address. -/
def ws : List Write := [⟨0, 80, 8, .var 1⟩, ⟨0, 88, 8, .var 12⟩, ⟨0, 96, 8, .var 13⟩, ⟨0, 104, 8, .var 14⟩,
  ⟨0, 112, 8, .var 15⟩, ⟨0, 120, 8, .var 7⟩, ⟨0, 128, 8, .var 16⟩]
def rs0 : List (Nat × Nat) := [(17, 136), (5, 24), (18, 32), (19, 4)]
def labs : List (Label × Nat) := [(lAnon, 2), (lCpi, 3)]
/-- The bytecode block's first three coordinates. -/
def cw4 : List Write := [⟨4, 0, 4, .lit 0⟩, ⟨4, 8, 8, .lit 4⟩, ⟨4, 32, 4, .lit 4⟩,
  ⟨4, 64, 4, .un .trunc .W32 (.var 21)⟩, ⟨4, 72, 8, .var 22⟩, ⟨4, 80, 8, .lit 0⟩, ⟨4, 88, 8, .lit 0⟩]
/-- Its other thirteen, `Public(j)` for `j` from 3. -/
def loopW : List Write :=
  (List.range 13).flatMap fun j => [⟨4, 96 + 32 * j, 4, .lit 5⟩, ⟨4, 104 + 32 * j, 8, .lit (3 + j)⟩]
/-- The frame's words after `grow_amortized`'s loop: the state's value, the vector's header. -/
def fw : List Write := [⟨0, 8, 8, .var 24⟩, ⟨0, 24, 8, .var 27⟩, ⟨0, 32, 8, .ptr 4 0⟩, ⟨0, 40, 8, .lit 16⟩]
/-- The state block's coordinates. -/
def cw6 : List Write := [⟨6, 0, 4, .lit 0⟩, ⟨6, 8, 8, .lit 1⟩, ⟨6, 32, 4, .lit 0⟩, ⟨6, 40, 8, .var 24⟩,
  ⟨6, 48, 8, .lit 0⟩, ⟨6, 56, 8, .lit 0⟩, ⟨6, 64, 8, .lit 0⟩, ⟨6, 72, 8, .lit 1⟩, ⟨6, 80, 8, .lit 0⟩,
  ⟨6, 88, 8, .lit 0⟩]

def c0 : Cut2 := Cut2.entry 128 [(5, 24)] [(lAnon, 32), (lCpi, 4)] lw 17

/-- Back from `g_pow`: its result (20) in RAX. -/
def cG : Cut2 where
  i := 17
  rs := rs0
  labels := labs
  dirty := [(0, 0, 128)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r14, .var 3), (.rbp, .var 2), (.rax, .var 20)]
  words := ws ++ lw

/-- Before the first `malloc`: the state's coordinates' tag (21), the memory's count (22), the bytecode's (23), the
state's value (24, at 8). -/
def c4 : Cut2 where
  i := 28
  rs := rs0
  ret := 31
  labels := labs
  dirty := [(0, 0, 128)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r14, .var 3), (.rbp, .var 2), (.r15, .var 21), (.r13, .var 22),
    (.r12, .var 23)]
  words := ws ++ lw ++ [⟨0, 8, 8, .var 24⟩]

/-- Back from `malloc(96)`: the block (25) region 4. -/
def cM1 : Cut2 where
  i := 31
  rs := rs0 ++ [(25, 96)]
  ret := 50
  labels := labs
  born := [4]
  dirty := [(0, 0, 128), (4, 0, 96)]
  regs := c4.regs ++ [(.rax, .ptr 4 0)]
  words := c4.words

/-- Back from `grow_amortized`: the block moved (26, 512 bytes), its capacity (27) at 24, `Ok` (31) in RAX. -/
def cGA : Cut2 where
  i := 50
  rs := rs0 ++ [(26, 512)]
  ret := 69
  labels := labs
  born := [4]
  dirty := [(0, 0, 128), (4, 0, 512)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r14, .var 3), (.rbp, .var 2), (.r15, .var 21), (.r13, .lit 3),
    (.r12, .var 23), (.rax, .var 31)]
  words := ws ++ lw ++ [⟨0, 8, 8, .var 24⟩, ⟨0, 24, 8, .var 27⟩, ⟨0, 32, 8, .ptr 4 0⟩, ⟨0, 40, 8, .lit 3⟩] ++ cw4

/-- Back from `malloc(240)`: the blocks (28) region 5. -/
def cM2 : Cut2 where
  i := 69
  rs := rs0 ++ [(26, 512), (28, 240)]
  ret := 77
  labels := labs
  born := [4, 5]
  dirty := [(0, 0, 128), (4, 0, 512), (5, 0, 240)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r14, .var 3), (.rbp, .var 2), (.r15, .var 21), (.r12, .var 23),
    (.rax, .ptr 5 0)]
  words := ws ++ lw ++ fw ++ cw4 ++ loopW

/-- Back from the second `malloc(96)`: the state's coordinates (29) region 6. -/
def cM3 : Cut2 where
  i := 77
  rs := rs0 ++ [(26, 512), (28, 240), (29, 96)]
  ret := 93
  labels := labs
  born := [4, 5, 6]
  dirty := [(0, 0, 128), (4, 0, 512), (5, 0, 240), (6, 0, 96)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 3), (.r14, .var 2), (.rbp, .var 2), (.r15, .var 21), (.r12, .var 23),
    (.r13, .ptr 5 0), (.rax, .ptr 6 0)]
  words := ws ++ lw ++ fw ++ [⟨0, 16, 8, .ptr 1 0⟩] ++ cw4 ++ loopW

/-- Back from `malloc(160)`: the memory's coordinates (30) region 7. -/
def cM4 : Cut2 where
  i := 93
  rs := rs0 ++ [(26, 512), (28, 240), (29, 96), (30, 160)]
  labels := labs
  born := [4, 5, 6, 7]
  dirty := [(0, 0, 128), (4, 0, 512), (5, 0, 240), (6, 0, 96), (7, 0, 160)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 3), (.r14, .var 2), (.rbp, .ptr 6 0), (.r15, .var 21), (.r12, .var 23),
    (.r13, .ptr 5 0), (.rax, .ptr 7 0)]
  words := ws ++ lw ++ fw ++ [⟨0, 16, 8, .ptr 1 0⟩] ++ cw4 ++ loopW ++ cw6

/-- The result's words: `out`, the blocks, the memory block's coordinates (region 7). -/
def outW : List Write := [⟨1, 0, 8, .lit 3⟩, ⟨1, 8, 8, .ptr 5 0⟩, ⟨1, 16, 8, .lit 3⟩,
  ⟨5, 0, 8, .lit 0⟩, ⟨5, 16, 8, .lit 3⟩, ⟨5, 24, 8, .ptr 6 0⟩, ⟨5, 32, 8, .lit 3⟩, ⟨5, 40, 8, .lit 0⟩,
  ⟨5, 48, 8, .lit 8⟩, ⟨5, 56, 8, .lit 0⟩, ⟨5, 64, 8, .lit 0⟩, ⟨5, 72, 8, .lit 1⟩, ⟨5, 80, 8, .lit 0⟩,
  ⟨5, 96, 8, .lit 5⟩, ⟨5, 104, 8, .ptr 7 0⟩, ⟨5, 112, 8, .lit 5⟩, ⟨5, 120, 8, .lit 0⟩, ⟨5, 128, 8, .lit 8⟩,
  ⟨5, 136, 8, .lit 0⟩, ⟨5, 144, 8, .var 2⟩, ⟨5, 152, 8, .bin .shl .W64 (.lit 1) (.var 2)⟩, ⟨5, 160, 8, .lit 0⟩,
  ⟨5, 176, 8, .var 27⟩, ⟨5, 184, 8, .ptr 4 0⟩, ⟨5, 192, 8, .lit 16⟩, ⟨5, 200, 8, .lit 0⟩, ⟨5, 208, 8, .lit 8⟩,
  ⟨5, 216, 8, .lit 0⟩, ⟨5, 224, 8, .var 3⟩, ⟨5, 232, 8, .bin .shl .W64 (.lit 1) (.var 3)⟩,
  ⟨7, 0, 4, .lit 0⟩, ⟨7, 8, 8, .lit 2⟩, ⟨7, 32, 4, .lit 4⟩, ⟨7, 64, 4, .un .trunc .W32 (.var 21)⟩,
  ⟨7, 72, 8, .var 23⟩, ⟨7, 80, 8, .lit 0⟩, ⟨7, 88, 8, .lit 0⟩, ⟨7, 96, 4, .lit 1⟩, ⟨7, 104, 8, .lit 0⟩,
  ⟨7, 128, 4, .lit 1⟩, ⟨7, 136, 8, .lit 1⟩]

/-- The exit's words, over `cM4`'s regions: the result's, the coordinates `cM4` carries. -/
def cX : Cut2 := { cM4 with words := outW ++ cw4 ++ loopW ++ cw6 }

sym_walk w0 := run code jumps [28] 0 c0.S
sym_walk wG := run code jumps [28] 17 cG.S
sym_walk wC4 := run code jumps [28] 28 c4.S
sym_walk wM1 := run code jumps [28] 31 cM1.S
sym_walk wGA := run code jumps [28] 50 cGA.S
sym_walk wM2 := run code jumps [28] 69 cM2.S
sym_walk wM3 := run code jumps [28] 77 cM3.S
sym_walk wM4 := run code jumps [28] 93 cM4.S

def fr : List (Nat × Nat × Nat) := [(0, 0, 128)]

theorem ok0G : callOk2 [] [(.rax, 20)] [] c0 cG 4 w0.S1 fr [] [] [] = true := by decide +kernel
theorem ok04 : edgeOk2 [] c0 c4 4 w0.S0 fr = true := by decide +kernel
theorem okG4 : edgeOk2 [] cG c4 4 wG.S0 fr = true := by decide +kernel
theorem ok4M : callOk2 [] [(.rax, 25)] [] c4 cM1 4 wC4.S0 fr [] [] [] = true := by decide +kernel
theorem okMG : callOk2 [] [(.rax, 31)] [(0, 24, 27), (0, 32, 26)] cM1 cGA 4 wM1.S1 (fr ++ [(4, 0, 96)])
    [(0, 24, 40), (4, 0, 96)] [4] [(4, 4, 96)] = true := by decide +kernel
theorem okGM : callOk2 [] [(.rax, 28)] [] cGA cM2 5 wGA.S1 (fr ++ [(4, 0, 512)]) [] [] [] = true := by decide +kernel
theorem okM3 : callOk2 [] [(.rax, 29)] [] cM2 cM3 6 wM2.S1 fr [] [] [] = true := by decide +kernel
theorem okM4 : callOk2 [] [(.rax, 30)] [] cM3 cM4 7 wM3.S1 (fr ++ [(6, 0, 96)]) [] [] [] = true := by
  decide +kernel
theorem okX : exitOk 128 cM4.toCut wM4.S1 (.var 16) [(1, 0, 24), (5, 0, 240), (7, 0, 160), (0, 0, 128)] = true := by
  decide +kernel
theorem okXw : cX.words.all (wordOk [] [] cM4.toCut cX.toCut wM4.S1) = true := by decide +kernel

/-! ## Facts of the leaves the edges' proofs read -/

def gs : List Nat := [21, 22, 23, 24, 26, 27, 28, 29, 30]

theorem inf04 : (infer [] [] c0.toCut c4.toCut w0.S0).lookup 21 = some (.lit 0) ∧
    (infer [] [] c0.toCut c4.toCut w0.S0).lookup 22 = some (.lit 1) ∧
    (infer [] [] c0.toCut c4.toCut w0.S0).lookup 23 = some (.lit 1) ∧
    (infer [] [] c0.toCut c4.toCut w0.S0).lookup 24 = some (.lit 1) := by decide +kernel
theorem infG4 : (infer [] [] cG.toCut c4.toCut wG.S0).lookup 21 = some (.lit 1) ∧
    (infer [] [] cG.toCut c4.toCut wG.S0).lookup 22 = some (.lit 3) ∧
    (infer [] [] cG.toCut c4.toCut wG.S0).lookup 23 = some (.lit 2) ∧
    (infer [] [] cG.toCut c4.toCut wG.S0).lookup 24 = some (.var 20) := by decide +kernel
theorem inf4M :
    gs.all (fun j => sv (infer [] (exOf [(.rax, 25)] []) c4.toCut cM1.toCut wC4.S0) j == .var j) = true := by
  decide +kernel
theorem infMG : gs.all (fun j => sv (infer [] (exOf [(.rax, 31)] [(0, 24, 27), (0, 32, 26)]) cM1.toCut cGA.toCut
    wM1.S1) j == .var j) = true := by decide +kernel
theorem infGM :
    gs.all (fun j => sv (infer [] (exOf [(.rax, 28)] []) cGA.toCut cM2.toCut wGA.S1) j == .var j) = true := by
  decide +kernel
theorem infM3 :
    gs.all (fun j => sv (infer [] (exOf [(.rax, 29)] []) cM2.toCut cM3.toCut wM2.S1) j == .var j) = true := by
  decide +kernel
theorem infM4 :
    gs.all (fun j => sv (infer [] (exOf [(.rax, 30)] []) cM3.toCut cM4.toCut wM3.S1) j == .var j) = true := by
  decide +kernel

theorem ww0 : writesWithin w0.S0 fr = true ∧ writesWithin w0.S1 fr = true ∧ writesWithin wG.S0 fr = true ∧
    writesWithin wC4.S0 fr = true ∧ writesWithin wM1.S1 (fr ++ [(4, 0, 96)]) = true ∧
    writesWithin wGA.S1 (fr ++ [(4, 0, 512)]) = true ∧ writesWithin wM2.S1 fr = true ∧
    writesWithin wM3.S1 (fr ++ [(6, 0, 96)]) = true ∧
    writesWithin wM4.S1 [(1, 0, 24), (5, 0, 240), (7, 0, 160), (0, 0, 128)] = true := by decide +kernel

theorem fc0 : frameCall c0.toCut w0.S1 128 = true ∧ frameCall cM1.toCut wM1.S1 128 = true := by decide +kernel

theorem rdi0 : w0.S1.reg .rdi = some (.un .not .W64 (.bin .shl .W64 (.lit 18446744073709551615) (.var 3))) := by
  decide +kernel

theorem shM : mallocShape c4 cM1 wC4.S0 128 4 25 96 = true ∧ mallocShape cGA cM2 wGA.S1 128 5 28 240 = true ∧
    mallocShape cM2 cM3 wM2.S1 128 6 29 96 = true ∧ mallocShape cM3 cM4 wM3.S1 128 7 30 160 = true := by
  decide +kernel

/-- `grow_amortized(&self, 3, 13, 8, 32)`, `self` at frame offset 24 holding `{3, block}`, `len` 3 above it. -/
theorem gaRegs : wM1.S1.reg .rdi = some (.ptr 0 24) ∧ wM1.S1.reg .rsi = some (.lit 3) ∧
    wM1.S1.reg .rdx = some (.lit 13) ∧ wM1.S1.reg .rcx = some (.lit 8) ∧ wM1.S1.reg .r8 = some (.lit 32) ∧
    loadSym wM1.S1.mem 0 24 8 = .lit 3 ∧ loadSym wM1.S1.mem 0 32 8 = .ptr 4 0 ∧
    wM1.S1.regions = [136, 24, 32, 4, 96] ∧ ptrAt cM1.toCut wM1.S1 .rdi 0 24 16 = true := by decide +kernel

end

end X86.Cfg.Boundary
