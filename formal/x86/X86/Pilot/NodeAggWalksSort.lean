module

public import X86.Pilot.NodeAggWalks
public meta import X86.Code.F.Node_aggregate_with
public meta import X86.Sym

/-!
# `Node_aggregate_with`: the walks of the sort check (174 to 198) and of the raw claims' vector (252)

The sort check's byte loop clobbers RBX's and RBP's low bytes, so these states assume no frame pointer (the generated
`S174` to `S198` do). Cut 193 is walked through (the byte loop's index runs over both halves). The error exits are
stuck leaves (the result's slot is not a region), refuted from the claims' order.
-/

namespace X86.Pilot.NodeAggWalks

open X86.Sym X86.Code.F.Node_aggregate_with

@[expose] public section

/-- The sort check's cuts; 257 parts the raw claims' two calls (`__rust_alloc`, `reserve`) into two walks. -/
def cutsT : List Nat := [28, 174, 180, 187, 198, 257]

def T174 : SState := ((init [1424, 24] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.reg .r15) 1 0
def T180 : SState := ((init [1424, 24] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.bin .add .W64 (.reg .rcx)
    (.reg .r8)) 1 0
/-- From 180 with both lists done: no region (the next header may be past the block), the read a stuck leaf. -/
def T180e : SState := (init [1424] [(.rsp, .ptr 0 32)]).withAlign 0 4
def T187 : SState := (init [1424] [(.rsp, .ptr 0 32)]).withAlign 0 4
def T198 : SState := ((init [1424, 65] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.bin .add .W64 (.reg .r9)
    (.reg .r11)) 1 64
def T252 : SState := (init [1424] [(.rsp, .ptr 0 32)]).withAlign 0 4
def T257 : SState := (init [1424] [(.rsp, .ptr 0 32)]).withAlign 0 4

sym_walk wT174 := run code jumps cutsT 174 T174
sym_walk wT180 := run code jumps cutsT 180 T180
sym_walk wT180e := run code jumps cutsT 180 T180e
sym_walk wT187 := run code jumps cutsT 187 T187
sym_walk wT198 := run code jumps cutsT 198 T198
sym_walk wT252 := run code jumps cutsT 252 T252
sym_walk wT257 := run code jumps cutsT 257 T257

theorem wT174_ok : (keeps wT174.S3 [.rax, .rbx, .rsi, .rdi, .rbp, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    wT174.S3.reg .rcx == some (.reg .rdx) && wT174.S3.reg .rdx == some (.bin .add .W64 (.reg .rdx) (.lit 48)) &&
    wT174.S3.reg .r8 == some (.lit 0) && wT174.S3.reg .rsp == some (.ptr 0 32) && wT174.S3.mem == [] &&
    wT174.S3.regions == [1424, 24] &&
    keeps wT174.S1 [.rbx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    wT174.S1.reg .rax == some (.reg .r15) && wT174.S1.reg .rdx == some (.load 1 16 8) &&
    wT174.S1.reg .rdi == some (.bin .shl .W64 (.load 1 16 8) (.lit 6)) && wT174.S1.reg .rsp == some (.ptr 0 32) &&
    wT174.S1.reg .r15 == some (.load 1 8 8) && loadSym wT174.S1.mem 0 64 8 == .reg .r15 &&
    writesWithin wT174.S1 [(0, 64, 72)] && wT174.S1.regions == [1424, 24] &&
    keeps wT174.S2 [.rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] && wT174.S2.reg .rax == some (.reg .r15) &&
    wT174.S2.reg .rbx == some (.load 1 16 8) && wT174.S2.reg .rdx == some (.load 1 16 8) &&
    wT174.S2.reg .rsi == some (.lit 1) && wT174.S2.reg .rdi == some (.bin .shl .W64 (.load 1 16 8) (.lit 6)) &&
    wT174.S2.reg .rsp == some (.ptr 0 24) && wT174.S2.reg .r15 == some (.load 1 8 8) &&
    loadSym wT174.S2.mem 0 24 8 == .retAddr && loadSym wT174.S2.mem 0 64 8 == .reg .r15 &&
    writesWithin wT174.S2 [(0, 24, 32), (0, 64, 72)] && wT174.S2.regions == [1424, 24]) = true := by
  decide +kernel

theorem wT180_ok : (keeps wT180.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14,
    .r15] && wT180.S0.reg .rsp == some (.ptr 0 32) && wT180.S0.mem == [] && wT180.S0.regions == [1424, 24] &&
    keeps wT180.S1 [.rax, .rbx, .rcx, .rdx, .rbp, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    wT180.S1.reg .rsi == some (.bin .add .W64 (.reg .r8) (.lit 24)) &&
    wT180.S1.reg .rdi == some (.bin .add .W64 (.lit 64) (.load 1 8 8)) && wT180.S1.reg .r8 == some (.load 1 16 8) &&
    wT180.S1.reg .rsp == some (.ptr 0 32) && wT180.S1.mem == [] && wT180.S1.regions == [1424, 24]) = true := by
  decide +kernel

theorem wT180e_ok : (keeps wT180e.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13,
    .r14, .r15] && wT180e.S0.reg .rsp == some (.ptr 0 32) && wT180e.S0.mem == []) = true := by
  decide +kernel

theorem wT187_ok : (keeps wT187.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r9, .r10, .r11, .r12, .r13, .r14, .r15]
    && wT187.S0.reg .r8 == some (.reg .rsi) && wT187.S0.reg .rsp == some (.ptr 0 32) && wT187.S0.mem == [] &&
    keeps wT187.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r12, .r13, .r14, .r15] &&
    wT187.S1.reg .r8 == some (.bin .sub .W64 (.reg .r8) (.lit 1)) && wT187.S1.reg .r9 == some (.reg .rdi) &&
    wT187.S1.reg .r10 == some (.lit 1) && wT187.S1.reg .r11 == some (.lit 0) &&
    wT187.S1.reg .rsp == some (.ptr 0 32) && wT187.S1.mem == []) = true := by
  decide +kernel

theorem wT198_ok : (keeps wT198.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r12, .r13, .r14, .r15] &&
    wT198.S1.reg .r9 == some (.bin .add .W64 (.lit 32) (.reg .r9)) &&
    wT198.S1.reg .r10 == some (.bin .add .W64 (.reg .r10) (.lit 1)) && wT198.S1.reg .r11 == some (.lit 0) &&
    wT198.S1.reg .rsp == some (.ptr 0 32) && wT198.S1.mem == [] &&
    keeps wT198.S2 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r12, .r13, .r14, .r15] &&
    wT198.S2.reg .r11 == some (.bin .add .W64 (.reg .r11) (.lit 1)) && wT198.S2.reg .rsp == some (.ptr 0 32) &&
    wT198.S2.mem == [] &&
    keeps wT198.S3 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r12, .r13, .r14, .r15] &&
    wT198.S3.reg .rdi == some (.bin .add .W64 (.lit 64) (.reg .rdi)) &&
    wT198.S3.reg .r11 == some (.bin .add .W64 (.reg .r11) (.lit 1)) && wT198.S3.reg .rsp == some (.ptr 0 32) &&
    wT198.S3.mem == []) = true := by
  decide +kernel

theorem wT257_ok : (keeps wT257.S0 [.rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r15] &&
    wT257.S0.reg .rax == some (.lit 1) && wT257.S0.reg .rbx == some (.reg .rdx) &&
    wT257.S0.reg .rcx == some (.lit 0) && wT257.S0.reg .rsi == some (.reg .rdx) &&
    wT257.S0.reg .rdi == some (.ptr 0 960) && wT257.S0.reg .rsp == some (.ptr 0 24) &&
    wT257.S0.reg .r13 == some (.lit 288230376151711743) && wT257.S0.reg .r14 == some (.ptr 0 960) &&
    loadSym wT257.S0.mem 0 24 8 == .retAddr && loadSym wT257.S0.mem 0 976 8 == .lit 0 &&
    loadSym wT257.S0.mem 0 968 8 == .lit 1 && loadSym wT257.S0.mem 0 960 8 == .lit 0 &&
    loadSym wT257.S0.mem 0 80 8 == .reg .r14 && loadSym wT257.S0.mem 0 112 8 == .reg .r13 &&
    writesWithin wT257.S0 [(0, 24, 32), (0, 80, 88), (0, 112, 120), (0, 960, 984)] &&
    wT257.S0.regions == [1424]) = true := by
  decide +kernel

theorem wT252_ok : (keeps wT252.S0 [.rax, .rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r15] &&
    wT252.S0.reg .rcx == some (.reg .rbx) && wT252.S0.reg .rdx == some (.reg .rbx) &&
    wT252.S0.reg .rsi == some (.reg .rbx) && wT252.S0.reg .rdi == some (.ptr 0 960) &&
    wT252.S0.reg .rsp == some (.ptr 0 24) && wT252.S0.reg .r13 == some (.lit 288230376151711743) &&
    wT252.S0.reg .r14 == some (.ptr 0 960) && loadSym wT252.S0.mem 0 24 8 == .retAddr &&
    loadSym wT252.S0.mem 0 976 8 == .lit 0 && loadSym wT252.S0.mem 0 968 8 == .reg .rax &&
    loadSym wT252.S0.mem 0 960 8 == .reg .rbx && loadSym wT252.S0.mem 0 80 8 == .reg .r14 &&
    loadSym wT252.S0.mem 0 112 8 == .reg .r13 &&
    writesWithin wT252.S0 [(0, 24, 32), (0, 80, 88), (0, 112, 120), (0, 960, 984)] &&
    wT252.S0.regions == [1424]) = true := by
  decide +kernel

end

end X86.Pilot.NodeAggWalks
