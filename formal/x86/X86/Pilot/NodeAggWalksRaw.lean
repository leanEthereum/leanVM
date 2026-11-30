module

public import X86.Pilot.NodeAggWalks
public import X86.Sym.Copy
public meta import X86.Code.F.Node_aggregate_with
public meta import X86.Sym

/-!
# `Node_aggregate_with`: the walks of the raw claims (273 to 383)

From 273 on RBP is no frame pointer (it holds the leanXMSS claims' block), so these states have none (the generated
`S273`, `S287` assume one). The copy loops (287, 362) read a signer's first 64 bytes (region 1, R15 32 bytes in)
through the frame (384 to 416, 704 to 768) into the claims' block (region 2 at RDX).
-/

namespace X86.Pilot.NodeAggWalks

open X86.Sym X86.Code.F.Node_aggregate_with

@[expose] public section

/-- The raw claims' cuts: the copy loops' heads, their merges (311, 383), 337 and 349 part the leanSPHINCS calls. -/
def cutsR : List Nat := [28, 287, 311, 337, 349, 362, 383]

def R273 : SState := (init [1424] [(.rsp, .ptr 0 32), (.r14, .ptr 0 960)]).withAlign 0 4
def R287 : SState := (((init [1424, 64, 64] [(.rsp, .ptr 0 32), (.rax, .ptr 0 768), (.rcx, .ptr 0 432)]).withAlign 0
  4).withAlias (.reg .r15) 1 32).withAlias (.reg .rdx) 2 0
def R311 : SState := ((init [1424, 24] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.reg .r8) 1 0
def R337 : SState := (init [1424] [(.rsp, .ptr 0 32)]).withAlign 0 4
def R332 : SState := (init [1424] [(.rsp, .ptr 0 32)]).withAlign 0 4
def R349 : SState := (init [1424] [(.rsp, .ptr 0 32), (.r14, .ptr 0 960)]).withAlign 0 4
def R362 : SState := (((init [1424, 64, 64] [(.rsp, .ptr 0 32), (.rax, .ptr 0 768), (.rcx, .ptr 0 432)]).withAlign 0
  4).withAlias (.reg .r15) 1 32).withAlias (.reg .rdx) 2 0

sym_walk wR273 := run code jumps cutsR 273 R273
sym_walk wR287 := run code jumps cutsR 287 R287
sym_walk wR311 := run code jumps cutsR 311 R311
sym_walk wR337 := run code jumps cutsR 337 R337
sym_walk wR332 := run code jumps cutsR 332 R332
sym_walk wR349 := run code jumps cutsR 349 R349
sym_walk wR362 := run code jumps cutsR 362 R362

theorem wR273_ok : (keeps wR273.S0 [.rax, .rcx, .rdx, .rsi, .r9, .r10, .r11, .r12, .r13, .r15] &&
    wR273.S0.reg .rbx == some (.load 0 976 8) && wR273.S0.reg .rdi == some (.reg .rbx) &&
    wR273.S0.reg .rbp == some (.load 0 968 8) && wR273.S0.reg .rsp == some (.ptr 0 32) &&
    wR273.S0.reg .r8 == some (.load 0 80 8) && wR273.S0.reg .r14 == some (.ptr 0 960) && wR273.S0.mem == [] &&
    wR273.S0.regions == [1424] &&
    keeps wR273.S1 [.r9, .r10, .r11, .r12, .r13] && wR273.S1.reg .rax == some (.ptr 0 768) &&
    wR273.S1.reg .rbx == some (.load 0 976 8) && wR273.S1.reg .rcx == some (.ptr 0 432) &&
    wR273.S1.reg .rdx == some (.bin .add .W64 (.load 0 968 8) (.bin .shl .W64 (.load 0 976 8) (.lit 6))) &&
    wR273.S1.reg .rsi == some (.lit 0) && wR273.S1.reg .rdi == some (.un .neg .W64 (.reg .rbx)) &&
    wR273.S1.reg .rbp == some (.load 0 968 8) && wR273.S1.reg .rsp == some (.ptr 0 32) &&
    wR273.S1.reg .r8 == some (.load 0 80 8) && wR273.S1.reg .r14 == some (.ptr 0 960) &&
    wR273.S1.reg .r15 == some (.bin .add .W64 (.lit 32) (.reg .r15)) && wR273.S1.mem == [] &&
    wR273.S1.regions == [1424]) = true := by
  decide +kernel

/-- The copy loop's turn: the counters, the frame and block writes, the block's 64 bytes the signer's. -/
theorem wR287_ok : (keeps wR287.S0 [.rbx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    wR287.S0.reg .rax == some (.ptr 0 768) && wR287.S0.reg .rcx == some (.ptr 0 432) &&
    wR287.S0.reg .rdx == some (.bin .add .W64 (.lit 64) (.reg .rdx)) &&
    wR287.S0.reg .rsi == some (.bin .sub .W64 (.reg .rsi) (.lit 1)) && wR287.S0.reg .rsp == some (.ptr 0 32) &&
    wR287.S0.reg .r15 == some (.bin .add .W64 (.lit 2468) (.reg .r15)) &&
    writesWithin wR287.S0 [(0, 416, 448), (0, 736, 800), (2, 0, 64)] && copyOk wR287.S0.mem 2 0 1 0 64 &&
    wR287.S0.regions == [1424, 64, 64] &&
    keeps wR287.S1 [.rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    wR287.S1.reg .rax == some (.ptr 0 768) && wR287.S1.reg .rcx == some (.ptr 0 432) &&
    wR287.S1.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.bin .sub .W64 (.reg .rsi) (.lit 1))) &&
    wR287.S1.reg .rdx == some (.bin .add .W64 (.lit 64) (.reg .rdx)) &&
    wR287.S1.reg .rsi == some (.bin .sub .W64 (.reg .rsi) (.lit 1)) && wR287.S1.reg .rsp == some (.ptr 0 32) &&
    wR287.S1.reg .r15 == some (.bin .add .W64 (.lit 2468) (.reg .r15)) &&
    writesWithin wR287.S1 [(0, 416, 448), (0, 736, 800), (2, 0, 64)] && copyOk wR287.S1.mem 2 0 1 0 64 &&
    wR287.S1.regions == [1424, 64, 64]) = true := by
  decide +kernel

theorem wR311_ok : (keeps wR311.S0 [.rbx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13] &&
    wR311.S0.reg .rax == some (.load 0 960 8) &&
    wR311.S0.reg .rdi == some (.bin .shl .W64 (.load 1 16 8) (.lit 6)) && wR311.S0.reg .rsp == some (.ptr 0 32) &&
    wR311.S0.reg .r14 == some (.load 1 16 8) && wR311.S0.reg .r15 == some (.load 1 8 8) &&
    loadSym wR311.S0.mem 0 152 8 == .load 0 960 8 && writesWithin wR311.S0 [(0, 152, 160)] &&
    wR311.S0.regions == [1424, 24] &&
    keeps wR311.S1 [.rbx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13] &&
    wR311.S1.reg .rax == some (.load 0 960 8) && wR311.S1.reg .rsi == some (.lit 1) &&
    wR311.S1.reg .rdi == some (.bin .shl .W64 (.load 1 16 8) (.lit 6)) && wR311.S1.reg .rsp == some (.ptr 0 24) &&
    wR311.S1.reg .r14 == some (.load 1 16 8) && wR311.S1.reg .r15 == some (.load 1 8 8) &&
    loadSym wR311.S1.mem 0 24 8 == .retAddr && loadSym wR311.S1.mem 0 152 8 == .load 0 960 8 &&
    writesWithin wR311.S1 [(0, 24, 32), (0, 152, 160)] && wR311.S1.regions == [1424, 24]) = true := by
  decide +kernel

theorem wR337_ok : (keeps wR337.S0 [.rbx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r15] &&
    wR337.S0.reg .rax == some (.lit 1) && wR337.S0.reg .rcx == some (.lit 0) &&
    wR337.S0.reg .rsi == some (.reg .r14) && wR337.S0.reg .rdi == some (.ptr 0 960) &&
    wR337.S0.reg .rsp == some (.ptr 0 24) && wR337.S0.reg .r13 == some (.reg .r14) &&
    wR337.S0.reg .r14 == some (.ptr 0 960) && loadSym wR337.S0.mem 0 24 8 == .retAddr &&
    loadSym wR337.S0.mem 0 976 8 == .lit 0 && loadSym wR337.S0.mem 0 968 8 == .lit 1 &&
    loadSym wR337.S0.mem 0 960 8 == .lit 0 && writesWithin wR337.S0 [(0, 24, 32), (0, 960, 984)] &&
    wR337.S0.regions == [1424]) = true := by
  decide +kernel

theorem wR332_ok : (keeps wR332.S1 [.rax, .rbx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r15] &&
    wR332.S1.reg .rcx == some (.reg .r14) && wR332.S1.reg .rsi == some (.reg .r14) &&
    wR332.S1.reg .rdi == some (.ptr 0 960) && wR332.S1.reg .rsp == some (.ptr 0 24) &&
    wR332.S1.reg .r13 == some (.reg .r14) && wR332.S1.reg .r14 == some (.ptr 0 960) &&
    loadSym wR332.S1.mem 0 24 8 == .retAddr && loadSym wR332.S1.mem 0 976 8 == .lit 0 &&
    loadSym wR332.S1.mem 0 968 8 == .reg .rax && loadSym wR332.S1.mem 0 960 8 == .reg .r14 &&
    writesWithin wR332.S1 [(0, 24, 32), (0, 960, 984)] && wR332.S1.regions == [1424]) = true := by
  decide +kernel

theorem wR349_ok : (keeps wR349.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r9, .r10, .r11, .r12, .r13, .r15] &&
    wR349.S0.reg .rdi == some (.load 0 968 8) && wR349.S0.reg .rsp == some (.ptr 0 32) &&
    wR349.S0.reg .r8 == some (.load 0 976 8) && wR349.S0.reg .r14 == some (.ptr 0 960) &&
    loadSym wR349.S0.mem 0 136 8 == .load 0 968 8 && writesWithin wR349.S0 [(0, 136, 144)] &&
    wR349.S0.regions == [1424] &&
    keeps wR349.S1 [.rbx, .rbp, .r9, .r10, .r11, .r12] && wR349.S1.reg .rax == some (.ptr 0 768) &&
    wR349.S1.reg .rcx == some (.ptr 0 432) &&
    wR349.S1.reg .rdx == some (.bin .add .W64 (.load 0 968 8) (.bin .shl .W64 (.load 0 976 8) (.lit 6))) &&
    wR349.S1.reg .rsi == some (.lit 0) && wR349.S1.reg .rdi == some (.load 0 968 8) &&
    wR349.S1.reg .rsp == some (.ptr 0 32) && wR349.S1.reg .r8 == some (.load 0 976 8) &&
    wR349.S1.reg .r13 == some (.un .neg .W64 (.reg .r13)) && wR349.S1.reg .r14 == some (.ptr 0 960) &&
    wR349.S1.reg .r15 == some (.bin .add .W64 (.lit 32) (.reg .r15)) &&
    loadSym wR349.S1.mem 0 136 8 == .load 0 968 8 && writesWithin wR349.S1 [(0, 136, 144)] &&
    wR349.S1.regions == [1424]) = true := by
  decide +kernel

theorem wR362_ok : (keeps wR362.S0 [.rbx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    wR362.S0.reg .rax == some (.ptr 0 768) && wR362.S0.reg .rcx == some (.ptr 0 432) &&
    wR362.S0.reg .rdx == some (.bin .add .W64 (.lit 64) (.reg .rdx)) &&
    wR362.S0.reg .rsi == some (.bin .sub .W64 (.reg .rsi) (.lit 1)) && wR362.S0.reg .rsp == some (.ptr 0 32) &&
    wR362.S0.reg .r15 == some (.bin .add .W64 (.lit 7804) (.reg .r15)) &&
    writesWithin wR362.S0 [(0, 416, 448), (0, 736, 800), (2, 0, 64)] && copyOk wR362.S0.mem 2 0 1 0 64 &&
    wR362.S0.regions == [1424, 64, 64] &&
    keeps wR362.S1 [.rbx, .rdi, .rbp, .r9, .r10, .r11, .r12, .r13, .r14] &&
    wR362.S1.reg .rax == some (.ptr 0 768) && wR362.S1.reg .rcx == some (.ptr 0 432) &&
    wR362.S1.reg .r8 == some (.bin .sub .W64 (.reg .r8) (.bin .sub .W64 (.reg .rsi) (.lit 1))) &&
    wR362.S1.reg .rdx == some (.bin .add .W64 (.lit 64) (.reg .rdx)) &&
    wR362.S1.reg .rsi == some (.bin .sub .W64 (.reg .rsi) (.lit 1)) && wR362.S1.reg .rsp == some (.ptr 0 32) &&
    wR362.S1.reg .r15 == some (.bin .add .W64 (.lit 7804) (.reg .r15)) &&
    writesWithin wR362.S1 [(0, 416, 448), (0, 736, 800), (2, 0, 64)] && copyOk wR362.S1.mem 2 0 1 0 64 &&
    wR362.S1.regions == [1424, 64, 64]) = true := by
  decide +kernel

end

end X86.Pilot.NodeAggWalks
