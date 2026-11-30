module

public import X86.Spec.Kit
public import X86.Code.F.Stack_open_open
public meta import X86.Code.F.Stack_open_open
public meta import X86.Sym

/-!
# `stack_open::open`: `coordinate_weights`' walks with their own regions and cuts

The generated walks from 179, 204 and 238 reach the turn's store at frame `1264 + 16 w` and give it a region
overlapping the frame's. These walks cut at 242 (a coefficient's end), 253 and 265 (a stage's empty or null
descriptor, refuted), 256 (a stage's end) and 268 (the store): each has the frame as its one region but `w195` (the
coefficient at R9, its own region, apart from the 64 bytes around the return slot) and `w268` (the slot, 16 bytes
aliased at `B m + 16 w + 1264`, apart from the frame below 1264). `w179z`/`w179o` run stage 0/1 (RAX a literal).
-/

namespace X86.Pilot.StackOpenWalksJ

open X86.Sym X86.Code.F.Stack_open_open

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

def S179z : SState := (init [5456] [(.rax, .lit 0), (.r14, .ptr 0 224), (.rbx, .ptr 0 720), (.rdx, .ptr 0 3368),
  (.rsp, .ptr 0 32)]).withAlign 0 4
def S179o : SState := (init [5456] [(.rax, .lit 1), (.r14, .ptr 0 224), (.rbx, .ptr 0 720), (.rdx, .ptr 0 3368),
  (.rsp, .ptr 0 32)]).withAlign 0 4
def S195 : SState := ((init [64, 16] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.reg .r9) 1 0
def SF : SState := (init [5456] [(.r14, .ptr 0 224), (.rbx, .ptr 0 720), (.rsp, .ptr 0 32)]).withAlign 0 4
def S268 : SState := ((init [1296, 16] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias
  (.bin .add .W64 (.ptr 0 32) (.bin .shl .W64 (.load 0 80 8) (.lit 4))) 1 (-1264)

sym_walk w179z := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 242, 253, 256, 265, 268, 353, 380, 385, 479,
    508, 547, 582, 601, 621, 798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807,
    1962, 1973, 1984, 2086, 2120, 2145, 2171, 2353] 179 S179z
sym_walk w179o := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 242, 253, 256, 265, 268, 353, 380, 385, 479,
    508, 547, 582, 601, 621, 798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807,
    1962, 1973, 1984, 2086, 2120, 2145, 2171, 2353] 179 S179o
sym_walk w195 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 242, 253, 256, 265, 268, 353, 380, 385, 479,
    508, 547, 582, 601, 621, 798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807,
    1962, 1973, 1984, 2086, 2120, 2145, 2171, 2353] 195 S195
sym_walk w204 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 242, 253, 256, 265, 268, 353, 380, 385, 479,
    508, 547, 582, 601, 621, 798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807,
    1962, 1973, 1984, 2086, 2120, 2145, 2171, 2353] 204 SF
sym_walk w238 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 242, 253, 256, 265, 268, 353, 380, 385, 479,
    508, 547, 582, 601, 621, 798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807,
    1962, 1973, 1984, 2086, 2120, 2145, 2171, 2353] 238 SF
sym_walk w242 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 242, 253, 256, 265, 268, 353, 380, 385, 479,
    508, 547, 582, 601, 621, 798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807,
    1962, 1973, 1984, 2086, 2120, 2145, 2171, 2353] 242 SF
sym_walk w256 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 242, 253, 256, 265, 268, 353, 380, 385, 479,
    508, 547, 582, 601, 621, 798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807,
    1962, 1973, 1984, 2086, 2120, 2145, 2171, 2353] 256 SF
sym_walk w268 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 242, 253, 256, 265, 268, 353, 380, 385, 479,
    508, 547, 582, 601, 621, 798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807,
    1962, 1973, 1984, 2086, 2120, 2145, 2171, 2353] 268 S268

sym_walk w209 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 242, 253, 256, 265, 268, 353, 380, 385, 479,
    508, 547, 582, 601, 621, 798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807,
    1962, 1973, 1984, 2086, 2120, 2145, 2171, 2353] 209 SF

/-- A limb's carry-less square, as walk `w209` computes it. -/
def cq (r : Reg64) : VSym := .un .low .W128 (.bin (.clmul 0) .W128 (.lanes4 (.reg r) (.lit 0) (.lit 0) (.lit 0))
  (.lanes4 (.reg r) (.lit 0) (.lit 0) (.lit 0)))
def lq (r : Reg64) : VSym := .lanes4 (.vlane (cq r) 0) (.vlane (cq r) 1) (.lit 0) (.lit 0)
/-- The two squares' sum. -/
def xq : VSym := .un .low .W128 (.bin .xor .W128 (lq .r12) (lq .r15))

/-- The stage's first coefficient's state (its descriptor at region offset `p`, RAX `a`). -/
def ok179 (S : SState) (a p : Nat) : Bool :=
  keeps S [.rsi, .rbp, .r10, .r11, .r12, .r15] && S.reg .rax == some (.lit a) && S.reg .rbx == some (.ptr 0 720) &&
    S.reg .rdx == some (.ptr 0 3368) && S.reg .rsp == some (.ptr 0 32) && S.reg .rdi == some (.lit 0) &&
    S.reg .r8 == some (.lit 0) && S.reg .r9 == some (.load 0 p 8) && S.reg .r13 == some (.load 0 (p + 16) 4) &&
    S.reg .r14 == some (.ptr 0 224) &&
    loadSym S.mem 0 88 8 == .bin .add .W64 (.load 0 p 8) (.bin .shl .W64 (.load 0 (p + 8) 8) (.lit 4)) &&
    loadSym S.mem 0 104 8 == .reg .rsi && writesWithin S [(0, 88, 96), (0, 104, 112)] && S.regions == [5456]

theorem w179z_ok : ok179 w179z.S2 0 3368 = true := by decide +kernel
theorem w179o_ok : ok179 w179o.S2 3 3392 = true := by decide +kernel

theorem w209_ok : (keeps w209.S0 [.r8, .r9, .r10, .r11, .r12, .r13, .r15] && w209.S0.reg .rbx == some (.ptr 0 720) &&
    w209.S0.reg .rsi == some (.ptr 0 720) && w209.S0.reg .rdi == some (.ptr 0 224) &&
    w209.S0.reg .rbp == some (.bin .add .W32 (.reg .rbp) (.lit 1)) && w209.S0.reg .rsp == some (.ptr 0 24) &&
    w209.S0.reg .r14 == some (.ptr 0 224) && loadSym w209.S0.mem 0 24 8 == .retAddr &&
    loadSym w209.S0.mem 0 720 8 == .vlane xq 0 && loadSym w209.S0.mem 0 728 8 == .vlane xq 1 &&
    loadSym w209.S0.mem 0 736 8 == .bin .add .W64 (.vlane (cq .r12) 0) (.vlane (cq .r12) 0) &&
    loadSym w209.S0.mem 0 744 8 == .tern .shld .W64 (.vlane (cq .r12) 1) (.vlane (cq .r12) 0) (.lit 1) &&
    writesWithin w209.S0 [(0, 24, 32), (0, 224, 240), (0, 592, 608), (0, 720, 752)] &&
    w209.S0.regions == [5456]) = true := by decide +kernel

theorem w195_ok : (keeps w195.S0 [.rax, .rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w195.S0.reg .rcx == some (.reg .r12) && w195.S0.reg .rdx == some (.reg .r15) &&
    w195.S0.reg .rsi == some (.load 1 8 8) && w195.S0.reg .rdi == some (.load 1 0 8) &&
    w195.S0.reg .rsp == some (.ptr 0 24) && loadSym w195.S0.mem 0 24 8 == .retAddr &&
    loadSym w195.S0.mem 0 48 8 == .reg .r9 && loadSym w195.S0.mem 0 40 8 == .reg .rdi &&
    loadSym w195.S0.mem 0 56 8 == .reg .r8 && writesWithin w195.S0 [(0, 24, 64)] &&
    w195.S0.regions == [64, 16]) = true := by decide +kernel

theorem w204_ok : (keeps w204.S1 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w204.S1.reg .rbx == some (.ptr 0 720) && w204.S1.reg .r14 == some (.ptr 0 224) &&
    w204.S1.reg .rsp == some (.ptr 0 32) && w204.S1.reg .rbp == some (.lit 0) &&
    loadSym w204.S1.mem 0 72 8 == .reg .rdx && loadSym w204.S1.mem 0 112 8 == .reg .rax &&
    writesWithin w204.S1 [(0, 72, 80), (0, 112, 120)] && w204.S1.regions == [5456]) = true := by decide +kernel

theorem w238_ok : (keeps w238.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13] &&
    w238.S0.reg .rbx == some (.ptr 0 720) && w238.S0.reg .r14 == some (.ptr 0 224) &&
    w238.S0.reg .rsp == some (.ptr 0 32) && w238.S0.reg .r12 == some (.load 0 232 8) &&
    w238.S0.reg .r15 == some (.load 0 224 8) && w238.S0.mem == [] && w238.S0.regions == [5456]) = true := by
  decide +kernel

theorem w242_ok : (keeps w242.S0 [.rax, .rdx, .rsi, .rbp, .r10, .r11, .r12, .r13, .r15] &&
    w242.S0.reg .rbx == some (.ptr 0 720) && w242.S0.reg .r14 == some (.ptr 0 224) &&
    w242.S0.reg .rsp == some (.ptr 0 32) && w242.S0.reg .rcx == some (.load 0 88 8) &&
    w242.S0.reg .rdi == some (.bin .xor .W64 (.load 0 40 8) (.load 0 72 8)) &&
    w242.S0.reg .r8 == some (.bin .xor .W64 (.load 0 56 8) (.load 0 112 8)) &&
    w242.S0.reg .r9 == some (.bin .add .W64 (.lit 16) (.load 0 48 8)) && w242.S0.mem == [] &&
    w242.S0.regions == [5456]) = true := by decide +kernel

theorem w256_ok : (keeps w256.S0 [.rcx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13] && w256.S0.reg .rax == some (.lit 1) &&
    w256.S0.reg .rbx == some (.ptr 0 720) && w256.S0.reg .rdx == some (.ptr 0 3368) &&
    w256.S0.reg .rsi == some (.bin .merge .W8 (.reg .rsi) (.lit 1)) && w256.S0.reg .rsp == some (.ptr 0 32) &&
    w256.S0.reg .r12 == some (.reg .rdi) && w256.S0.reg .r14 == some (.ptr 0 224) &&
    w256.S0.reg .r15 == some (.reg .r8) && w256.S0.mem == [] && w256.S0.regions == [5456]) = true := by
  decide +kernel

theorem w268_ok : (keeps w268.S0 [.rbx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w268.S0.reg .rcx == some (.bin .add .W64 (.load 0 80 8) (.lit 1)) && w268.S0.reg .rsp == some (.ptr 0 32) &&
    loadSym w268.S0.mem 1 8 8 == .reg .rdi && loadSym w268.S0.mem 1 0 8 == .reg .r8 &&
    writesWithin w268.S0 [(1, 0, 16)] && w268.S0.regions == [1296, 16] &&
    keeps w268.S1 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w268.S1.reg .rdx == some (.lit 2048) && w268.S1.reg .rsi == some (.ptr 0 1296) &&
    w268.S1.reg .rdi == some (.ptr 0 3352) && w268.S1.reg .rsp == some (.ptr 0 24) &&
    loadSym w268.S1.mem 0 24 8 == .retAddr && loadSym w268.S1.mem 1 8 8 == .reg .rdi &&
    loadSym w268.S1.mem 1 0 8 == .reg .r8 && writesWithin w268.S1 [(0, 24, 32), (1, 0, 16)] &&
    w268.S1.regions == [1296, 16]) = true := by decide +kernel

end

end X86.Pilot.StackOpenWalksJ
