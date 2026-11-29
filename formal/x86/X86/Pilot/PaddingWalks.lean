module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.Padding
public meta import X86.Code.F.Padding
public meta import X86.Sym

/-!
# Walks of `tables::Table::padding`

From `scripts/walkgen.py Padding`. Walk `wI` starts at directive `I`. Region 0 is the stack: 520 bytes up to the
return address's end, RSP at its offset in each walk; region 1 of `w0` the table's width, of `w32` the row's buffer,
region 2 of `w32` the result.
-/

namespace X86.Pilot.Padding

open X86.Sym X86.Code.F.Padding

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w0` from directive 0, the entry; regions 1 at `.bin .add .W64 (.bin .mul .W64 (.un (.zext .W8) .W32
(.reg .rsi)) (.lit 8)) (.label ".Lanon.3825c34f5a8ce124acc549245dc313b3.9")`. -/
def S0 : SState := (init [520, 8] [(.rsp, .ptr 0 512)]).withAlias (.bin .add .W64 (.bin .mul .W64 (.un (.zext .W8)
    .W32 (.reg .rsi)) (.lit 8)) (.label ".Lanon.3825c34f5a8ce124acc549245dc313b3.9" )) 1 0
/-- Walk `w23` from directive 23, `leaq 8(%rsp), %r15`. -/
def S23 : SState := init [520] [(.r14, .ptr 0 264), (.rsp, .ptr 0 8)]
/-- Walk `w27` from directive 27, `leaq 48(%rsp), %r12`. -/
def S27 : SState := init [520] [(.r14, .ptr 0 264), (.r15, .ptr 0 16), (.rsp, .ptr 0 8)]
/-- Walk `w32` from directive 32, `movq %r13, 200(%r12)`; regions 1 at `.load 0 24 8`, 2 at `.reg .rbx`. -/
def S32 : SState := ((init [520, 520, 24] [(.r12, .ptr 0 56), (.r14, .ptr 0 264), (.r15, .ptr 0 16), (.rsp, .ptr 0
    8)]).withAlias (.load 0 24 8) 1 0).withAlias (.reg .rbx) 2 0

sym_walk w0 := run code jumps [] 0 S0
sym_walk w23 := run code jumps [] 23 S23
sym_walk w27 := run code jumps [] 27 S27
sym_walk w32 := run code jumps [] 32 S32

theorem w0_ok : (csOk w0.S0 && keeps w0.S0 [.rcx, .rdx, .rdi, .r8, .r9, .r10, .r11] &&
    w0.S0.reg .rax == some (.un (.zext .W8) .W32 (.reg .rsi)) && w0.S0.reg .rsi == some (.load 1 0 8) &&
    w0.S0.reg .rsp == some (.ptr 0 512) && loadSym w0.S0.mem 0 472 8 == .reg .rbx &&
    loadSym w0.S0.mem 0 480 8 == .reg .r12 && loadSym w0.S0.mem 0 488 8 == .reg .r13 &&
    loadSym w0.S0.mem 0 496 8 == .reg .r14 && loadSym w0.S0.mem 0 504 8 == .reg .r15 &&
    writesWithin w0.S0 [(0, 472, 512)] && w0.S0.regions == [520, 8] &&
    keeps w0.S1 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r15] &&
    w0.S1.reg .rbx == some (.reg .rdi) && w0.S1.reg .rdi == some (.ptr 0 264) && w0.S1.reg .rsp == some (.ptr 0 0) &&
    w0.S1.reg .r13 == some (.lit 0) && w0.S1.reg .r14 == some (.ptr 0 264) && loadSym w0.S1.mem 0 0 8 == .retAddr &&
    loadSym w0.S1.mem 0 456 8 == .lit 0 && loadSym w0.S1.mem 0 288 8 == .lit 0 &&
    loadSym w0.S1.mem 0 280 8 == .lit 0 && loadSym w0.S1.mem 0 272 8 == .lit 0 &&
    loadSym w0.S1.mem 0 264 8 == .lit 0 && loadSym w0.S1.mem 0 320 8 == .lit 0 &&
    loadSym w0.S1.mem 0 312 8 == .lit 0 && loadSym w0.S1.mem 0 304 8 == .lit 0 &&
    loadSym w0.S1.mem 0 296 8 == .lit 0 && loadSym w0.S1.mem 0 352 8 == .lit 0 &&
    loadSym w0.S1.mem 0 344 8 == .lit 0 && loadSym w0.S1.mem 0 336 8 == .lit 0 &&
    loadSym w0.S1.mem 0 328 8 == .lit 0 && loadSym w0.S1.mem 0 384 8 == .lit 0 &&
    loadSym w0.S1.mem 0 376 8 == .lit 0 && loadSym w0.S1.mem 0 368 8 == .lit 0 &&
    loadSym w0.S1.mem 0 360 8 == .lit 0 && loadSym w0.S1.mem 0 416 8 == .lit 0 &&
    loadSym w0.S1.mem 0 408 8 == .lit 0 && loadSym w0.S1.mem 0 400 8 == .lit 0 &&
    loadSym w0.S1.mem 0 392 8 == .lit 0 && loadSym w0.S1.mem 0 448 8 == .lit 0 &&
    loadSym w0.S1.mem 0 440 8 == .lit 0 && loadSym w0.S1.mem 0 432 8 == .lit 0 &&
    loadSym w0.S1.mem 0 424 8 == .lit 0 && loadSym w0.S1.mem 0 472 8 == .reg .rbx &&
    loadSym w0.S1.mem 0 480 8 == .reg .r12 && loadSym w0.S1.mem 0 488 8 == .reg .r13 &&
    loadSym w0.S1.mem 0 496 8 == .reg .r14 && loadSym w0.S1.mem 0 504 8 == .reg .r15 &&
    writesWithin w0.S1 [(0, 0, 8), (0, 264, 464), (0, 472, 512)] && w0.S1.regions == [520, 8]) = true := by
  decide +kernel

theorem w0_tail : (csOk w0.S0 && w0.S0.reg .rsi == some (.load 1 0 8) && w0.S0.reg .rsp == some (.ptr 0 512) &&
    keeps w0.S0 [.rdi] && writesWithin w0.S0 [(0, 472, 512)] && w0.S0.regions == [520, 8]) = true := by
  decide +kernel

/-- The pushes and the return address as `w0`'s Keccak leaf leaves them. -/
def pushSyms : List (Nat × Sym) :=
  [(472, .reg .rbx), (480, .reg .r12), (488, .reg .r13), (496, .reg .r14), (504, .reg .r15), (512, .load 0 512 8)]

theorem w0_keccak : (w0.S1.reg .rbx == some (.reg .rdi) && w0.S1.reg .rdi == some (.ptr 0 264) &&
    w0.S1.reg .r14 == some (.ptr 0 264) && keeps w0.S1 [.rbp] &&
    w0.S1.reg .rsp == some (.ptr 0 0) && (List.range 25).all (fun j => loadSym w0.S1.mem 0 (264 + 8 * j) 8 == .lit 0) &&
    pushSyms.all (fun p => loadSym w0.S1.mem 0 p.1 8 == p.2) &&
    writesWithin w0.S1 [(0, 0, 8), (0, 264, 464), (0, 472, 512)] && w0.S1.regions == [520, 8]) = true := by
  decide +kernel

theorem w32_k : (popsOk w32.S1 0 [(.rbx, 472), (.r12, 480), (.r13, 488), (.r14, 496), (.r15, 504)] &&
    w32.S1.reg .rsp == some (.ptr 0 520) && loadSym w32.S1.mem 2 0 8 == .load 0 16 8 &&
    loadSym w32.S1.mem 2 8 8 == .load 0 24 8 && loadSym w32.S1.mem 2 16 8 == .load 0 32 8 &&
    (List.range 25).all (fun j => loadSym w32.S1.mem 1 (320 + 8 * j) 8 == .load 0 (56 + 8 * j) 8) &&
    writesWithin w32.S1 [(0, 256, 264), (1, 320, 520), (2, 0, 24)] && w32.S1.regions == [520, 520, 24]) = true := by
  decide +kernel

theorem w23_ok : (keeps w23.S0 [.rax, .rbx, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13] &&
    w23.S0.reg .rsi == some (.lit 92) && w23.S0.reg .rdi == some (.ptr 0 16) && w23.S0.reg .rsp == some (.ptr 0 0) &&
    w23.S0.reg .r14 == some (.ptr 0 264) && w23.S0.reg .r15 == some (.ptr 0 16) &&
    loadSym w23.S0.mem 0 0 8 == .retAddr && writesWithin w23.S0 [(0, 0, 8)] && w23.S0.regions == [520]) = true := by
  decide +kernel

theorem w27_ok : (keeps w27.S0 [.rax, .rbx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r13] &&
    w27.S0.reg .rdx == some (.lit 200) && w27.S0.reg .rsi == some (.ptr 0 264) &&
    w27.S0.reg .rdi == some (.ptr 0 56) && w27.S0.reg .rsp == some (.ptr 0 0) &&
    w27.S0.reg .r12 == some (.ptr 0 56) && w27.S0.reg .r14 == some (.ptr 0 264) &&
    w27.S0.reg .r15 == some (.ptr 0 16) && loadSym w27.S0.mem 0 0 8 == .retAddr && writesWithin w27.S0 [(0, 0, 8)] &&
    w27.S0.regions == [520]) = true := by
  decide +kernel

theorem w32_ok : (keeps w32.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13] &&
    w32.S0.reg .rsp == some (.ptr 0 8) && w32.S0.reg .r12 == some (.ptr 0 56) &&
    w32.S0.reg .r14 == some (.ptr 0 264) && w32.S0.reg .r15 == some (.ptr 0 16) &&
    loadSym w32.S0.mem 0 256 8 == .reg .r13 && writesWithin w32.S0 [(0, 256, 264)] &&
    w32.S0.regions == [520, 520, 24] && keeps w32.S1 [.rsi, .rdi, .rbp, .r8, .r9, .r10, .r11] &&
    w32.S1.reg .rax == some (.load 0 32 8) && w32.S1.reg .rbx == some (.load 0 472 8) &&
    w32.S1.reg .rcx == some (.lit 25) && w32.S1.reg .rdx == some (.load 0 248 8) &&
    w32.S1.reg .rsp == some (.ptr 0 520) && w32.S1.reg .r12 == some (.load 0 480 8) &&
    w32.S1.reg .r13 == some (.load 0 488 8) && w32.S1.reg .r14 == some (.load 0 496 8) &&
    w32.S1.reg .r15 == some (.load 0 504 8) && loadSym w32.S1.mem 2 8 8 == .load 0 24 8 &&
    loadSym w32.S1.mem 2 0 8 == .load 0 16 8 && loadSym w32.S1.mem 2 16 8 == .load 0 32 8 &&
    loadSym w32.S1.mem 1 512 8 == .load 0 248 8 && loadSym w32.S1.mem 1 504 8 == .load 0 240 8 &&
    loadSym w32.S1.mem 1 496 8 == .load 0 232 8 && loadSym w32.S1.mem 1 488 8 == .load 0 224 8 &&
    loadSym w32.S1.mem 1 480 8 == .load 0 216 8 && loadSym w32.S1.mem 1 472 8 == .load 0 208 8 &&
    loadSym w32.S1.mem 1 464 8 == .load 0 200 8 && loadSym w32.S1.mem 1 456 8 == .load 0 192 8 &&
    loadSym w32.S1.mem 1 448 8 == .load 0 184 8 && loadSym w32.S1.mem 1 440 8 == .load 0 176 8 &&
    loadSym w32.S1.mem 1 432 8 == .load 0 168 8 && loadSym w32.S1.mem 1 424 8 == .load 0 160 8 &&
    loadSym w32.S1.mem 1 416 8 == .load 0 152 8 && loadSym w32.S1.mem 1 408 8 == .load 0 144 8 &&
    loadSym w32.S1.mem 1 400 8 == .load 0 136 8 && loadSym w32.S1.mem 1 392 8 == .load 0 128 8 &&
    loadSym w32.S1.mem 1 384 8 == .load 0 120 8 && loadSym w32.S1.mem 1 376 8 == .load 0 112 8 &&
    loadSym w32.S1.mem 1 368 8 == .load 0 104 8 && loadSym w32.S1.mem 1 360 8 == .load 0 96 8 &&
    loadSym w32.S1.mem 1 352 8 == .load 0 88 8 && loadSym w32.S1.mem 1 344 8 == .load 0 80 8 &&
    loadSym w32.S1.mem 1 336 8 == .load 0 72 8 && loadSym w32.S1.mem 1 328 8 == .load 0 64 8 &&
    loadSym w32.S1.mem 1 320 8 == .load 0 56 8 && loadSym w32.S1.mem 0 256 8 == .reg .r13 &&
    writesWithin w32.S1 [(0, 256, 264), (1, 320, 520), (2, 0, 24)] && w32.S1.regions == [520, 520, 24]) = true := by
  decide +kernel

end

end X86.Pilot.Padding
