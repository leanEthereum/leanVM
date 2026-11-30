module

public import X86.Spec.Kit
public import X86.Code.F.New_call_48a0ed0b
public meta import X86.Code.F.New_call_48a0ed0b
public meta import X86.Sym

/-!
# `gkr::Layer::pass`'s pool task: the walks

`New_call_13`: `map_collect`'s task over the blocks `s..e` of `fold_reduce` inside `map_reduce_chunks_mut`
(`Layer::pass`, `crates/stable_prover/lean_vm_core/src/gkr.rs`). Region 0 is the frame aligned to 32 bytes, from 32
below RSP (so RSP is `.ptr 0 32` and RSP-relative `n` is frame offset `n + 32`), 2368 bytes; the entry and exit walks
see the pushes and the return address instead. Cuts: the block head (22), the task head (58), the tree head
(`wT t`, one walk per tree, 109), the group head (133), the group's end (164), a fold turn (195), the `None` arm's turn
(`wH i`, 262), the reduction into the messages (`wZ t`, 300) and the exit (391). A group padded with ones is filled in
the walk that decides it (64 stores, unrolled). Checks were read off the walks by `walkgen`'s report; the slice
entries (`wK_ent`) and the reduction's words are templates.
-/

namespace X86.Pilot.NC13Walks

open X86.Sym X86.Code.F.New_call_48a0ed0b

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

def cuts : List Nat := [10, 22, 58, 109, 133, 164, 195, 262, 300, 391]

/-- The second and third views' addresses, as the task head forms them. -/
def vw1 : Sym := .bin .add .W64 (.lit 32) (.load 0 144 8)
def vw2 : Sym := .bin .add .W64 (.lit 32) vw1
/-- A fold turn's four rows, 224 below the turn's last row pointer. -/
def rowS : Sym := .bin .add .W64 (.reg .r14) (.bin .mul .W64 (.reg .r12) (.lit 2))
/-- A fold turn's eight output values. -/
def outS : Sym := .bin .add .W64 (.reg .r15) (.reg .r12)
/-- The reduction's frame words for tree `t`: its messages' slot pointer (at 176) and `t` (at 64). -/
def kw (t : Nat) : List Write := [⟨0, 176, 8, .ptr 0 (520 + 64 * t)⟩, ⟨0, 64, 8, .lit t⟩]
/-- `S.withKnownList (kw t)`, written here so that `sym_walk` can run it. -/
def withKw (S : SState) (t : Nat) : SState := { S with known := kw t ++ S.known }
def SE : SState := init [56] [(.rsp, .ptr 0 48)]
def SP : SState := ((init [2368, 40] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.reg .rdi) 1 0
def SI : SState := (((init [2368, 8, 8] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.load 0 120 8) 1 0).withAlias
    (.load 0 112 8) 2 0
def SB : SState := (((init [2368, 16, 40] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.load 0 96 8) 1 0).withAlias
    (.load 1 8 8) 2 0
def SK : SState := ((((init [2368, 32, 32, 32] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.load 0 144 8) 1
    0).withAlias vw1 2 0).withAlias vw2 3 0
def ST0 : SState := (init [2368] [(.rsp, .ptr 0 32), (.r12, .lit 0)]).withAlign 0 5
def ST1 : SState := (init [2368] [(.rsp, .ptr 0 32), (.r12, .lit 1)]).withAlign 0 5
def ST2 : SState := (init [2368] [(.rsp, .ptr 0 32), (.r12, .lit 2)]).withAlign 0 5
def SF : SState := (init [2368] [(.rsp, .ptr 0 32)]).withAlign 0 5
def SG : SState := (((((init [2368, 8, 8, 48, 1024] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.load 0 216 8) 1
    0).withAlias (.load 0 208 8) 2 0).withAlias (.reg .r13) 3 0).withAlias (.reg .r15) 4 0
def SQ : SState := (((((((init [2368, 8, 1, 128, 48, 1024] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.load 0 192
    8) 1 0).withAlias (.load 0 200 8) 2 0).withAlias (.load 0 184 8) 3 0).withAlign 3 5).withAlias (.reg .r13) 4
    0).withAlias (.reg .r15) 5 0
def SR : SState := ((init [2368, 256] [(.rsp, .ptr 0 32), (.r13, .ptr 0 1056), (.rbx, .ptr 0 800)]).withAlign 0
    5).withAlias rowS 1 224
def SU : SState := (init [2368] [(.rsp, .ptr 0 32), (.r13, .ptr 0 1056), (.rbx, .ptr 0 800)]).withAlign 0 5
def SO : SState := ((init [2368, 128] [(.rsp, .ptr 0 32), (.r13, .ptr 0 1056), (.rbx, .ptr 0 800)]).withAlign 0
    5).withAlias outS 1 0
def SL : SState := (init [2368] [(.rsp, .ptr 0 32), (.r14, .ptr 0 1056)]).withAlign 0 5
def SH0 : SState := ((init [2368, 48] [(.rsp, .ptr 0 32), (.rax, .lit 0), (.r12, .lit 0)]).withAlign 0 5).withAlias
    (.reg .r13) 1 0
def SH1 : SState := ((init [2368, 48] [(.rsp, .ptr 0 32), (.rax, .lit 1), (.r12, .lit 1)]).withAlign 0 5).withAlias
    (.reg .r13) 1 0
def SC0 : SState := ((init [2368, 48] [(.rsp, .ptr 0 32), (.r12, .lit 0)]).withAlign 0 5).withAlias (.reg .r13) 1 0
def SC1 : SState := ((init [2368, 48] [(.rsp, .ptr 0 32), (.r12, .lit 1)]).withAlign 0 5).withAlias (.reg .r13) 1 0
def SD : SState := (init [2368] [(.rsp, .ptr 0 32), (.r13, .ptr 0 1056)]).withAlign 0 5
def SJ0 : SState := (init [2368] [(.rsp, .ptr 0 32), (.r12, .lit 0)]).withAlign 0 5
def SJ1 : SState := (init [2368] [(.rsp, .ptr 0 32), (.r12, .lit 1)]).withAlign 0 5
def SZ0 : SState := withKw ((init [2368] [(.rsp, .ptr 0 32)]).withAlign 0 5) 0
def SZ1 : SState := withKw ((init [2368] [(.rsp, .ptr 0 32)]).withAlign 0 5) 1
def SZ2 : SState := withKw ((init [2368] [(.rsp, .ptr 0 32)]).withAlign 0 5) 2
def SY : SState := (init [2368] [(.rsp, .ptr 0 32), (.r15, .ptr 0 1312)]).withAlign 0 5
def SX : SState := init [56] [(.rbp, .ptr 0 40)]

sym_walk wE := run code jumps cuts 0 SE
sym_walk wP := run code jumps cuts 10 SP
sym_walk wI := run code jumps cuts 22 SI
sym_walk wB := run code jumps cuts 38 SB
sym_walk wK := run code jumps cuts 58 SK
sym_walk wT0 := run code jumps cuts 109 ST0
sym_walk wT1 := run code jumps cuts 109 ST1
sym_walk wT2 := run code jumps cuts 109 ST2
sym_walk wM := run code jumps cuts 122 SF
sym_walk wN := run code jumps cuts 164 SF
sym_walk wA := run code jumps cuts 250 SF
sym_walk wG := run code jumps cuts 133 SG
sym_walk wQ := run code jumps cuts 153 SQ
sym_walk wR := run code jumps cuts 195 SR
sym_walk wU := run code jumps cuts 217 SU
sym_walk wO := run code jumps cuts 220 SO
sym_walk wL := run code jumps cuts 246 SL
sym_walk wH0 := run code jumps cuts 262 SH0
sym_walk wH1 := run code jumps cuts 262 SH1
sym_walk wC0 := run code jumps cuts 270 SC0
sym_walk wC1 := run code jumps cuts 270 SC1
sym_walk wD := run code jumps cuts 286 SD
sym_walk wJ0 := run code jumps cuts 291 SJ0
sym_walk wJ1 := run code jumps cuts 291 SJ1
sym_walk wZ0 := run code jumps cuts 300 SZ0
sym_walk wZ1 := run code jumps cuts 300 SZ1
sym_walk wZ2 := run code jumps cuts 300 SZ2
sym_walk wY := run code jumps cuts 383 SY
sym_walk wW := run code jumps cuts 387 SY
sym_walk wX := run code jumps cuts 391 SX

theorem wE_ok : (keeps wE.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    wE.S0.reg .rbp == some (.ptr 0 40) &&
    wE.S0.reg .rsp == some (.bin .sub .W64 (.bin .and .W64 (.ptr 0 0) (.lit 18446744073709551584)) (.lit 2336)) &&
    loadSym wE.S0.mem 0 0 8 == .reg .rbx && loadSym wE.S0.mem 0 8 8 == .reg .r12 &&
    loadSym wE.S0.mem 0 16 8 == .reg .r13 && loadSym wE.S0.mem 0 24 8 == .reg .r14 &&
    loadSym wE.S0.mem 0 32 8 == .reg .r15 && loadSym wE.S0.mem 0 40 8 == .reg .rbp &&
    writesWithin wE.S0 [(0, 0, 48)] && wE.S0.regions == [56]) = true := by
  decide +kernel

theorem wP_ok : (csOk wP.S0 && keeps wP.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    wP.S0.reg .rsp == some (.ptr 0 32) && loadSym wP.S0.mem 0 128 8 == .reg .rdx &&
    writesWithin wP.S0 [(0, 128, 136)] && wP.S0.regions == [2368, 40] && csOk wP.S1 &&
    keeps wP.S1 [.rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] && wP.S1.reg .rax == some (.reg .rsi) &&
    wP.S1.reg .rcx == some (.load 1 24 8) && wP.S1.reg .rsp == some (.ptr 0 32) &&
    loadSym wP.S1.mem 0 96 8 == .load 1 24 8 && loadSym wP.S1.mem 0 112 8 == .load 1 16 8 &&
    loadSym wP.S1.mem 0 120 8 == .load 1 8 8 && loadSym wP.S1.mem 0 104 8 == .load 1 32 8 &&
    loadSym wP.S1.mem 0 128 8 == .reg .rdx && writesWithin wP.S1 [(0, 96, 136)] &&
    wP.S1.regions == [2368, 40]) = true := by
  decide +kernel

theorem wI_ok : (csOk wI.S0 && keeps wI.S0 [.rax, .r8, .r9, .r10, .r11] && wI.S0.reg .rcx == some (.load 0 112 8) &&
    wI.S0.reg .rdx == some (.load 2 0 8) && wI.S0.reg .rsi == some (.load 1 0 8) &&
    wI.S0.reg .rdi == some (.reg .rax) && wI.S0.reg .rsp == some (.ptr 0 24) &&
    loadSym wI.S0.mem 0 24 8 == .retAddr && loadSym wI.S0.mem 0 136 8 == .reg .rax &&
    loadSym wI.S0.mem 0 536 8 == .lit 0 && loadSym wI.S0.mem 0 528 8 == .lit 0 &&
    loadSym wI.S0.mem 0 520 8 == .lit 0 && loadSym wI.S0.mem 0 512 8 == .lit 0 &&
    loadSym wI.S0.mem 0 568 8 == .lit 0 && loadSym wI.S0.mem 0 560 8 == .lit 0 &&
    loadSym wI.S0.mem 0 552 8 == .lit 0 && loadSym wI.S0.mem 0 544 8 == .lit 0 &&
    loadSym wI.S0.mem 0 600 8 == .lit 0 && loadSym wI.S0.mem 0 592 8 == .lit 0 &&
    loadSym wI.S0.mem 0 584 8 == .lit 0 && loadSym wI.S0.mem 0 576 8 == .lit 0 &&
    loadSym wI.S0.mem 0 632 8 == .lit 0 && loadSym wI.S0.mem 0 624 8 == .lit 0 &&
    loadSym wI.S0.mem 0 616 8 == .lit 0 && loadSym wI.S0.mem 0 608 8 == .lit 0 &&
    loadSym wI.S0.mem 0 664 8 == .lit 0 && loadSym wI.S0.mem 0 656 8 == .lit 0 &&
    loadSym wI.S0.mem 0 648 8 == .lit 0 && loadSym wI.S0.mem 0 640 8 == .lit 0 &&
    loadSym wI.S0.mem 0 696 8 == .lit 0 && loadSym wI.S0.mem 0 688 8 == .lit 0 &&
    loadSym wI.S0.mem 0 680 8 == .lit 0 && loadSym wI.S0.mem 0 672 8 == .lit 0 &&
    writesWithin wI.S0 [(0, 24, 32), (0, 136, 144), (0, 512, 704)] && wI.S0.regions == [2368, 8, 8]) = true := by
  decide +kernel

theorem wB_ok : (keeps wB.S0 [.rax, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13] &&
wB.S0.reg .rbx == some (.bin .add .W64 (.load 0 104 8) (.bin .shl .W64 (.bin .add .W64 (.load 0 136 8) (.bin .mul .W64
      (.load 0 136 8) (.lit 2))) (.lit 6))) && wB.S0.reg .rdx == some (.lit 192) &&
    wB.S0.reg .rsi == some (.ptr 0 512) && wB.S0.reg .rdi == some (.ptr 0 1312) &&
    wB.S0.reg .rsp == some (.ptr 0 24) && wB.S0.reg .r14 == some (.bin .add .W64 (.load 0 136 8) (.lit 1)) &&
    wB.S0.reg .r15 == some (.ptr 0 1312) && loadSym wB.S0.mem 0 24 8 == .retAddr &&
    loadSym wB.S0.mem 0 152 8 == .reg .rdx && writesWithin wB.S0 [(0, 24, 32), (0, 152, 160)] &&
    wB.S0.regions == [2368, 16, 40] &&
    keeps wB.S1 [.rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    wB.S1.reg .rax == some (.bin .add .W64 (.load 2 24 8) (.lit 32)) && wB.S1.reg .rbx == some (.reg .rax) &&
    wB.S1.reg .rcx == some (.load 2 24 8) && wB.S1.reg .rsp == some (.ptr 0 32) &&
    loadSym wB.S1.mem 0 184 8 == .bin .add .W64 (.load 2 24 8) (.lit 32) &&
    loadSym wB.S1.mem 0 200 8 == .load 2 24 8 && loadSym wB.S1.mem 0 192 8 == .load 2 32 8 &&
    loadSym wB.S1.mem 0 208 8 == .load 2 16 8 && loadSym wB.S1.mem 0 216 8 == .load 2 8 8 &&
    loadSym wB.S1.mem 0 168 8 == .load 2 0 8 && loadSym wB.S1.mem 0 144 8 == .load 1 0 8 &&
    loadSym wB.S1.mem 0 152 8 == .reg .rdx && writesWithin wB.S1 [(0, 144, 160), (0, 168, 176), (0, 184, 224)] &&
    wB.S1.regions == [2368, 16, 40]) = true := by
  decide +kernel

theorem wK_ok : (keeps wK.S0 [.rbx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    wK.S0.reg .rax == some (.ptr 0 744) && wK.S0.reg .rcx == some (.lit 8) && wK.S0.reg .rdx == some (.lit 0) &&
    wK.S0.reg .rsi == some (.bin .add .W64 (.lit 32) (.bin .add .W64 (.lit 32) (.load 0 144 8))) &&
    wK.S0.reg .rsp == some (.ptr 0 32) && wK.S0.reg .r12 == some (.lit 0) && wK.S0.reg .r15 == some (.ptr 0 520) &&
    loadSym wK.S0.mem 0 48 8 == .reg .rbx && loadSym wK.S0.mem 0 792 8 == .lit 0 &&
    loadSym wK.S0.mem 0 768 8 == .lit 0 && loadSym wK.S0.mem 0 760 8 == .lit 8 &&
    loadSym wK.S0.mem 0 752 8 == .lit 0 && loadSym wK.S0.mem 0 744 8 == .lit 8 &&
    loadSym wK.S0.mem 0 784 8 == .lit 0 && loadSym wK.S0.mem 0 776 8 == .lit 8 &&
    loadSym wK.S0.mem 0 160 8 == .bin .add .W64 (.reg .rbx) (.lit 1) && loadSym wK.S0.mem 0 1352 8 == .lit 0 &&
    loadSym wK.S0.mem 0 1344 8 == .lit 8 && loadSym wK.S0.mem 0 1336 8 == .lit 0 &&
    loadSym wK.S0.mem 0 1328 8 == .lit 8 && loadSym wK.S0.mem 0 1320 8 == .lit 0 &&
    loadSym wK.S0.mem 0 1312 8 == .lit 8 && loadSym wK.S0.mem 0 1064 8 == .bin .add .W64 (.lit 32) (.load 0 144 8) &&
    loadSym wK.S0.mem 0 1056 8 == .load 0 144 8 &&
    loadSym wK.S0.mem 0 1072 8 == .bin .add .W64 (.lit 32) (.bin .add .W64 (.lit 32) (.load 0 144 8)) &&
    loadSym wK.S0.mem 0 240 8 == .bin .add .W64 (.lit 32) (.bin .add .W64 (.lit 32) (.load 0 144 8)) &&
    loadSym wK.S0.mem 0 232 8 == .bin .add .W64 (.lit 32) (.load 0 144 8) &&
    loadSym wK.S0.mem 0 224 8 == .load 0 144 8 &&
    writesWithin wK.S0 [(0, 48, 56), (0, 160, 168), (0, 224, 248), (0, 744, 800), (0, 1056, 1080), (0, 1312, 1360)] &&
    wK.S0.regions == [2368, 32, 32, 32] && keeps wK.S1 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    wK.S1.reg .rax == some (.ptr 0 744) &&
wK.S1.reg .rcx == some (.bin .add .W64 (.load 3 0 8) (.bin .shl .W64 (.bin .mul .W64 (.load 3 8 8) (.reg .rbx)) (.lit
      4))) && wK.S1.reg .rsi == some (.bin .add .W64 (.lit 32) (.bin .add .W64 (.lit 32) (.load 0 144 8))) &&
    wK.S1.reg .rdi == some (.load 3 8 8) && wK.S1.reg .rsp == some (.ptr 0 32) && wK.S1.reg .r12 == some (.lit 0) &&
    wK.S1.reg .r15 == some (.ptr 0 520) && loadSym wK.S1.mem 0 48 8 == .reg .rbx &&
    loadSym wK.S1.mem 0 792 8 == .lit 0 && loadSym wK.S1.mem 0 768 8 == .lit 0 &&
    loadSym wK.S1.mem 0 760 8 == .lit 8 && loadSym wK.S1.mem 0 752 8 == .lit 0 &&
    loadSym wK.S1.mem 0 744 8 == .lit 8 &&
loadSym wK.S1.mem 0 776 8 == .bin .add .W64 (.load 3 0 8) (.bin .shl .W64 (.bin .mul .W64 (.load 3 8 8) (.reg .rbx))
      (.lit 4)) && loadSym wK.S1.mem 0 160 8 == .bin .add .W64 (.reg .rbx) (.lit 1) &&
loadSym wK.S1.mem 0 1344 8 == .bin .add .W64 (.load 3 0 8) (.bin .shl .W64 (.bin .mul .W64 (.load 3 8 8) (.reg .rbx))
      (.lit 4)) && loadSym wK.S1.mem 0 1336 8 == .lit 0 && loadSym wK.S1.mem 0 1328 8 == .lit 8 &&
    loadSym wK.S1.mem 0 1320 8 == .lit 0 && loadSym wK.S1.mem 0 1312 8 == .lit 8 &&
    loadSym wK.S1.mem 0 1064 8 == .bin .add .W64 (.lit 32) (.load 0 144 8) &&
    loadSym wK.S1.mem 0 1056 8 == .load 0 144 8 &&
    loadSym wK.S1.mem 0 1072 8 == .bin .add .W64 (.lit 32) (.bin .add .W64 (.lit 32) (.load 0 144 8)) &&
    loadSym wK.S1.mem 0 240 8 == .bin .add .W64 (.lit 32) (.bin .add .W64 (.lit 32) (.load 0 144 8)) &&
    loadSym wK.S1.mem 0 232 8 == .bin .add .W64 (.lit 32) (.load 0 144 8) &&
    loadSym wK.S1.mem 0 224 8 == .load 0 144 8 &&
    writesWithin wK.S1 [(0, 48, 56), (0, 160, 168), (0, 224, 248), (0, 744, 800), (0, 1056, 1080), (0, 1312, 1360)] &&
    wK.S1.regions == [2368, 32, 32, 32] && keeps wK.S2 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    wK.S2.reg .rax == some (.ptr 0 744) && wK.S2.reg .rcx == some (.lit 8) && wK.S2.reg .rdx == some (.lit 0) &&
    wK.S2.reg .rsi == some (.bin .add .W64 (.lit 32) (.bin .add .W64 (.lit 32) (.load 0 144 8))) &&
    wK.S2.reg .rdi == some (.load 2 8 8) && wK.S2.reg .rsp == some (.ptr 0 32) && wK.S2.reg .r12 == some (.lit 0) &&
    wK.S2.reg .r15 == some (.ptr 0 520) && loadSym wK.S2.mem 0 48 8 == .reg .rbx &&
    loadSym wK.S2.mem 0 792 8 == .lit 0 &&
loadSym wK.S2.mem 0 760 8 == .bin .add .W64 (.load 2 0 8) (.bin .shl .W64 (.bin .mul .W64 (.load 2 8 8) (.reg .rbx))
      (.lit 4)) && loadSym wK.S2.mem 0 752 8 == .lit 0 && loadSym wK.S2.mem 0 744 8 == .lit 8 &&
    loadSym wK.S2.mem 0 784 8 == .lit 0 && loadSym wK.S2.mem 0 776 8 == .lit 8 &&
    loadSym wK.S2.mem 0 160 8 == .bin .add .W64 (.reg .rbx) (.lit 1) && loadSym wK.S2.mem 0 1352 8 == .lit 0 &&
    loadSym wK.S2.mem 0 1344 8 == .lit 8 &&
loadSym wK.S2.mem 0 1328 8 == .bin .add .W64 (.load 2 0 8) (.bin .shl .W64 (.bin .mul .W64 (.load 2 8 8) (.reg .rbx))
      (.lit 4)) && loadSym wK.S2.mem 0 1320 8 == .lit 0 && loadSym wK.S2.mem 0 1312 8 == .lit 8 &&
    loadSym wK.S2.mem 0 1064 8 == .bin .add .W64 (.lit 32) (.load 0 144 8) &&
    loadSym wK.S2.mem 0 1056 8 == .load 0 144 8 &&
    loadSym wK.S2.mem 0 1072 8 == .bin .add .W64 (.lit 32) (.bin .add .W64 (.lit 32) (.load 0 144 8)) &&
    loadSym wK.S2.mem 0 240 8 == .bin .add .W64 (.lit 32) (.bin .add .W64 (.lit 32) (.load 0 144 8)) &&
    loadSym wK.S2.mem 0 232 8 == .bin .add .W64 (.lit 32) (.load 0 144 8) &&
    loadSym wK.S2.mem 0 224 8 == .load 0 144 8 &&
    writesWithin wK.S2 [(0, 48, 56), (0, 160, 168), (0, 224, 248), (0, 744, 800), (0, 1056, 1080), (0, 1312, 1360)] &&
    wK.S2.regions == [2368, 32, 32, 32] && keeps wK.S3 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    wK.S3.reg .rax == some (.ptr 0 744) &&
wK.S3.reg .rcx == some (.bin .add .W64 (.load 3 0 8) (.bin .shl .W64 (.bin .mul .W64 (.load 3 8 8) (.reg .rbx)) (.lit
      4))) && wK.S3.reg .rsi == some (.bin .add .W64 (.lit 32) (.bin .add .W64 (.lit 32) (.load 0 144 8))) &&
    wK.S3.reg .rdi == some (.load 3 8 8) && wK.S3.reg .rsp == some (.ptr 0 32) && wK.S3.reg .r12 == some (.lit 0) &&
    wK.S3.reg .r15 == some (.ptr 0 520) && loadSym wK.S3.mem 0 48 8 == .reg .rbx &&
    loadSym wK.S3.mem 0 792 8 == .lit 0 &&
loadSym wK.S3.mem 0 760 8 == .bin .add .W64 (.load 2 0 8) (.bin .shl .W64 (.bin .mul .W64 (.load 2 8 8) (.reg .rbx))
      (.lit 4)) && loadSym wK.S3.mem 0 752 8 == .lit 0 && loadSym wK.S3.mem 0 744 8 == .lit 8 &&
loadSym wK.S3.mem 0 776 8 == .bin .add .W64 (.load 3 0 8) (.bin .shl .W64 (.bin .mul .W64 (.load 3 8 8) (.reg .rbx))
      (.lit 4)) && loadSym wK.S3.mem 0 160 8 == .bin .add .W64 (.reg .rbx) (.lit 1) &&
loadSym wK.S3.mem 0 1344 8 == .bin .add .W64 (.load 3 0 8) (.bin .shl .W64 (.bin .mul .W64 (.load 3 8 8) (.reg .rbx))
      (.lit 4)) &&
loadSym wK.S3.mem 0 1328 8 == .bin .add .W64 (.load 2 0 8) (.bin .shl .W64 (.bin .mul .W64 (.load 2 8 8) (.reg .rbx))
      (.lit 4)) && loadSym wK.S3.mem 0 1320 8 == .lit 0 && loadSym wK.S3.mem 0 1312 8 == .lit 8 &&
    loadSym wK.S3.mem 0 1064 8 == .bin .add .W64 (.lit 32) (.load 0 144 8) &&
    loadSym wK.S3.mem 0 1056 8 == .load 0 144 8 &&
    loadSym wK.S3.mem 0 1072 8 == .bin .add .W64 (.lit 32) (.bin .add .W64 (.lit 32) (.load 0 144 8)) &&
    loadSym wK.S3.mem 0 240 8 == .bin .add .W64 (.lit 32) (.bin .add .W64 (.lit 32) (.load 0 144 8)) &&
    loadSym wK.S3.mem 0 232 8 == .bin .add .W64 (.lit 32) (.load 0 144 8) &&
    loadSym wK.S3.mem 0 224 8 == .load 0 144 8 &&
    writesWithin wK.S3 [(0, 48, 56), (0, 160, 168), (0, 224, 248), (0, 744, 800), (0, 1056, 1080), (0, 1312, 1360)] &&
    wK.S3.regions == [2368, 32, 32, 32] && keeps wK.S4 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    wK.S4.reg .rax == some (.ptr 0 744) && wK.S4.reg .rcx == some (.lit 8) && wK.S4.reg .rdx == some (.lit 0) &&
    wK.S4.reg .rsi == some (.bin .add .W64 (.lit 32) (.bin .add .W64 (.lit 32) (.load 0 144 8))) &&
    wK.S4.reg .rdi == some (.load 1 8 8) && wK.S4.reg .rsp == some (.ptr 0 32) && wK.S4.reg .r12 == some (.lit 0) &&
    wK.S4.reg .r15 == some (.ptr 0 520) && loadSym wK.S4.mem 0 48 8 == .reg .rbx &&
    loadSym wK.S4.mem 0 792 8 == .lit 0 && loadSym wK.S4.mem 0 768 8 == .lit 0 &&
    loadSym wK.S4.mem 0 760 8 == .lit 8 &&
loadSym wK.S4.mem 0 744 8 == .bin .add .W64 (.load 1 0 8) (.bin .shl .W64 (.bin .mul .W64 (.load 1 8 8) (.reg .rbx))
      (.lit 4)) && loadSym wK.S4.mem 0 784 8 == .lit 0 && loadSym wK.S4.mem 0 776 8 == .lit 8 &&
    loadSym wK.S4.mem 0 160 8 == .bin .add .W64 (.reg .rbx) (.lit 1) && loadSym wK.S4.mem 0 1352 8 == .lit 0 &&
    loadSym wK.S4.mem 0 1344 8 == .lit 8 && loadSym wK.S4.mem 0 1336 8 == .lit 0 &&
    loadSym wK.S4.mem 0 1328 8 == .lit 8 &&
loadSym wK.S4.mem 0 1312 8 == .bin .add .W64 (.load 1 0 8) (.bin .shl .W64 (.bin .mul .W64 (.load 1 8 8) (.reg .rbx))
      (.lit 4)) && loadSym wK.S4.mem 0 1064 8 == .bin .add .W64 (.lit 32) (.load 0 144 8) &&
    loadSym wK.S4.mem 0 1056 8 == .load 0 144 8 &&
    loadSym wK.S4.mem 0 1072 8 == .bin .add .W64 (.lit 32) (.bin .add .W64 (.lit 32) (.load 0 144 8)) &&
    loadSym wK.S4.mem 0 240 8 == .bin .add .W64 (.lit 32) (.bin .add .W64 (.lit 32) (.load 0 144 8)) &&
    loadSym wK.S4.mem 0 232 8 == .bin .add .W64 (.lit 32) (.load 0 144 8) &&
    loadSym wK.S4.mem 0 224 8 == .load 0 144 8 &&
    writesWithin wK.S4 [(0, 48, 56), (0, 160, 168), (0, 224, 248), (0, 744, 800), (0, 1056, 1080), (0, 1312, 1360)] &&
    wK.S4.regions == [2368, 32, 32, 32] && keeps wK.S5 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    wK.S5.reg .rax == some (.ptr 0 744) &&
wK.S5.reg .rcx == some (.bin .add .W64 (.load 3 0 8) (.bin .shl .W64 (.bin .mul .W64 (.load 3 8 8) (.reg .rbx)) (.lit
      4))) && wK.S5.reg .rsi == some (.bin .add .W64 (.lit 32) (.bin .add .W64 (.lit 32) (.load 0 144 8))) &&
    wK.S5.reg .rdi == some (.load 3 8 8) && wK.S5.reg .rsp == some (.ptr 0 32) && wK.S5.reg .r12 == some (.lit 0) &&
    wK.S5.reg .r15 == some (.ptr 0 520) && loadSym wK.S5.mem 0 48 8 == .reg .rbx &&
    loadSym wK.S5.mem 0 792 8 == .lit 0 && loadSym wK.S5.mem 0 768 8 == .lit 0 &&
    loadSym wK.S5.mem 0 760 8 == .lit 8 &&
loadSym wK.S5.mem 0 744 8 == .bin .add .W64 (.load 1 0 8) (.bin .shl .W64 (.bin .mul .W64 (.load 1 8 8) (.reg .rbx))
      (.lit 4)) &&
loadSym wK.S5.mem 0 776 8 == .bin .add .W64 (.load 3 0 8) (.bin .shl .W64 (.bin .mul .W64 (.load 3 8 8) (.reg .rbx))
      (.lit 4)) && loadSym wK.S5.mem 0 160 8 == .bin .add .W64 (.reg .rbx) (.lit 1) &&
loadSym wK.S5.mem 0 1344 8 == .bin .add .W64 (.load 3 0 8) (.bin .shl .W64 (.bin .mul .W64 (.load 3 8 8) (.reg .rbx))
      (.lit 4)) && loadSym wK.S5.mem 0 1336 8 == .lit 0 && loadSym wK.S5.mem 0 1328 8 == .lit 8 &&
loadSym wK.S5.mem 0 1312 8 == .bin .add .W64 (.load 1 0 8) (.bin .shl .W64 (.bin .mul .W64 (.load 1 8 8) (.reg .rbx))
      (.lit 4)) && loadSym wK.S5.mem 0 1064 8 == .bin .add .W64 (.lit 32) (.load 0 144 8) &&
    loadSym wK.S5.mem 0 1056 8 == .load 0 144 8 &&
    loadSym wK.S5.mem 0 1072 8 == .bin .add .W64 (.lit 32) (.bin .add .W64 (.lit 32) (.load 0 144 8)) &&
    loadSym wK.S5.mem 0 240 8 == .bin .add .W64 (.lit 32) (.bin .add .W64 (.lit 32) (.load 0 144 8)) &&
    loadSym wK.S5.mem 0 232 8 == .bin .add .W64 (.lit 32) (.load 0 144 8) &&
    loadSym wK.S5.mem 0 224 8 == .load 0 144 8 &&
    writesWithin wK.S5 [(0, 48, 56), (0, 160, 168), (0, 224, 248), (0, 744, 800), (0, 1056, 1080), (0, 1312, 1360)] &&
    wK.S5.regions == [2368, 32, 32, 32] && keeps wK.S6 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    wK.S6.reg .rax == some (.ptr 0 744) && wK.S6.reg .rcx == some (.lit 8) && wK.S6.reg .rdx == some (.lit 0) &&
    wK.S6.reg .rsi == some (.bin .add .W64 (.lit 32) (.bin .add .W64 (.lit 32) (.load 0 144 8))) &&
    wK.S6.reg .rdi == some (.load 2 8 8) && wK.S6.reg .rsp == some (.ptr 0 32) && wK.S6.reg .r12 == some (.lit 0) &&
    wK.S6.reg .r15 == some (.ptr 0 520) && loadSym wK.S6.mem 0 48 8 == .reg .rbx &&
    loadSym wK.S6.mem 0 792 8 == .lit 0 &&
loadSym wK.S6.mem 0 760 8 == .bin .add .W64 (.load 2 0 8) (.bin .shl .W64 (.bin .mul .W64 (.load 2 8 8) (.reg .rbx))
      (.lit 4)) &&
loadSym wK.S6.mem 0 744 8 == .bin .add .W64 (.load 1 0 8) (.bin .shl .W64 (.bin .mul .W64 (.load 1 8 8) (.reg .rbx))
      (.lit 4)) && loadSym wK.S6.mem 0 784 8 == .lit 0 && loadSym wK.S6.mem 0 776 8 == .lit 8 &&
    loadSym wK.S6.mem 0 160 8 == .bin .add .W64 (.reg .rbx) (.lit 1) && loadSym wK.S6.mem 0 1352 8 == .lit 0 &&
    loadSym wK.S6.mem 0 1344 8 == .lit 8 &&
loadSym wK.S6.mem 0 1328 8 == .bin .add .W64 (.load 2 0 8) (.bin .shl .W64 (.bin .mul .W64 (.load 2 8 8) (.reg .rbx))
      (.lit 4)) &&
loadSym wK.S6.mem 0 1312 8 == .bin .add .W64 (.load 1 0 8) (.bin .shl .W64 (.bin .mul .W64 (.load 1 8 8) (.reg .rbx))
      (.lit 4)) && loadSym wK.S6.mem 0 1064 8 == .bin .add .W64 (.lit 32) (.load 0 144 8) &&
    loadSym wK.S6.mem 0 1056 8 == .load 0 144 8 &&
    loadSym wK.S6.mem 0 1072 8 == .bin .add .W64 (.lit 32) (.bin .add .W64 (.lit 32) (.load 0 144 8)) &&
    loadSym wK.S6.mem 0 240 8 == .bin .add .W64 (.lit 32) (.bin .add .W64 (.lit 32) (.load 0 144 8)) &&
    loadSym wK.S6.mem 0 232 8 == .bin .add .W64 (.lit 32) (.load 0 144 8) &&
    loadSym wK.S6.mem 0 224 8 == .load 0 144 8 &&
    writesWithin wK.S6 [(0, 48, 56), (0, 160, 168), (0, 224, 248), (0, 744, 800), (0, 1056, 1080), (0, 1312, 1360)] &&
    wK.S6.regions == [2368, 32, 32, 32] && keeps wK.S7 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    wK.S7.reg .rax == some (.ptr 0 744) &&
wK.S7.reg .rcx == some (.bin .add .W64 (.load 3 0 8) (.bin .shl .W64 (.bin .mul .W64 (.load 3 8 8) (.reg .rbx)) (.lit
      4))) && wK.S7.reg .rsi == some (.bin .add .W64 (.lit 32) (.bin .add .W64 (.lit 32) (.load 0 144 8))) &&
    wK.S7.reg .rdi == some (.load 3 8 8) && wK.S7.reg .rsp == some (.ptr 0 32) && wK.S7.reg .r12 == some (.lit 0) &&
    wK.S7.reg .r15 == some (.ptr 0 520) && loadSym wK.S7.mem 0 48 8 == .reg .rbx &&
    loadSym wK.S7.mem 0 792 8 == .lit 0 &&
loadSym wK.S7.mem 0 760 8 == .bin .add .W64 (.load 2 0 8) (.bin .shl .W64 (.bin .mul .W64 (.load 2 8 8) (.reg .rbx))
      (.lit 4)) &&
loadSym wK.S7.mem 0 744 8 == .bin .add .W64 (.load 1 0 8) (.bin .shl .W64 (.bin .mul .W64 (.load 1 8 8) (.reg .rbx))
      (.lit 4)) &&
loadSym wK.S7.mem 0 776 8 == .bin .add .W64 (.load 3 0 8) (.bin .shl .W64 (.bin .mul .W64 (.load 3 8 8) (.reg .rbx))
      (.lit 4)) && loadSym wK.S7.mem 0 160 8 == .bin .add .W64 (.reg .rbx) (.lit 1) &&
loadSym wK.S7.mem 0 1344 8 == .bin .add .W64 (.load 3 0 8) (.bin .shl .W64 (.bin .mul .W64 (.load 3 8 8) (.reg .rbx))
      (.lit 4)) &&
loadSym wK.S7.mem 0 1328 8 == .bin .add .W64 (.load 2 0 8) (.bin .shl .W64 (.bin .mul .W64 (.load 2 8 8) (.reg .rbx))
      (.lit 4)) &&
loadSym wK.S7.mem 0 1312 8 == .bin .add .W64 (.load 1 0 8) (.bin .shl .W64 (.bin .mul .W64 (.load 1 8 8) (.reg .rbx))
      (.lit 4)) && loadSym wK.S7.mem 0 1064 8 == .bin .add .W64 (.lit 32) (.load 0 144 8) &&
    loadSym wK.S7.mem 0 1056 8 == .load 0 144 8 &&
    loadSym wK.S7.mem 0 1072 8 == .bin .add .W64 (.lit 32) (.bin .add .W64 (.lit 32) (.load 0 144 8)) &&
    loadSym wK.S7.mem 0 240 8 == .bin .add .W64 (.lit 32) (.bin .add .W64 (.lit 32) (.load 0 144 8)) &&
    loadSym wK.S7.mem 0 232 8 == .bin .add .W64 (.lit 32) (.load 0 144 8) &&
    loadSym wK.S7.mem 0 224 8 == .load 0 144 8 &&
    writesWithin wK.S7 [(0, 48, 56), (0, 160, 168), (0, 224, 248), (0, 744, 800), (0, 1056, 1080), (0, 1312, 1360)] &&
    wK.S7.regions == [2368, 32, 32, 32]) = true := by
  decide +kernel

theorem wT0_ok : (keeps wT0.S0 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r13] && wT0.S0.reg .rax == some (.lit 0) &&
    wT0.S0.reg .rcx == some (.ptr 0 744) && wT0.S0.reg .rdx == some (.lit 1024) &&
    wT0.S0.reg .rsi == some (.lit 0) && wT0.S0.reg .rdi == some (.ptr 0 1312) &&
    wT0.S0.reg .rsp == some (.ptr 0 24) && wT0.S0.reg .r12 == some (.lit 0) &&
    wT0.S0.reg .r14 == some (.load 0 752 8) && wT0.S0.reg .r15 == some (.load 0 744 8) &&
    loadSym wT0.S0.mem 0 24 8 == .retAddr && loadSym wT0.S0.mem 0 64 8 == .lit 0 &&
    loadSym wT0.S0.mem 0 176 8 == .reg .r15 && writesWithin wT0.S0 [(0, 24, 32), (0, 64, 72), (0, 176, 184)] &&
    wT0.S0.regions == [2368]) = true := by
  decide +kernel

theorem wT1_ok : (keeps wT1.S0 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r13] && wT1.S0.reg .rax == some (.lit 16) &&
    wT1.S0.reg .rcx == some (.ptr 0 744) && wT1.S0.reg .rdx == some (.lit 1024) &&
    wT1.S0.reg .rsi == some (.lit 0) && wT1.S0.reg .rdi == some (.ptr 0 1312) &&
    wT1.S0.reg .rsp == some (.ptr 0 24) && wT1.S0.reg .r12 == some (.lit 1) &&
    wT1.S0.reg .r14 == some (.load 0 768 8) && wT1.S0.reg .r15 == some (.load 0 760 8) &&
    loadSym wT1.S0.mem 0 24 8 == .retAddr && loadSym wT1.S0.mem 0 64 8 == .lit 1 &&
    loadSym wT1.S0.mem 0 176 8 == .reg .r15 && writesWithin wT1.S0 [(0, 24, 32), (0, 64, 72), (0, 176, 184)] &&
    wT1.S0.regions == [2368]) = true := by
  decide +kernel

theorem wT2_ok : (keeps wT2.S0 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r13] && wT2.S0.reg .rax == some (.lit 32) &&
    wT2.S0.reg .rcx == some (.ptr 0 744) && wT2.S0.reg .rdx == some (.lit 1024) &&
    wT2.S0.reg .rsi == some (.lit 0) && wT2.S0.reg .rdi == some (.ptr 0 1312) &&
    wT2.S0.reg .rsp == some (.ptr 0 24) && wT2.S0.reg .r12 == some (.lit 2) &&
    wT2.S0.reg .r14 == some (.load 0 784 8) && wT2.S0.reg .r15 == some (.load 0 776 8) &&
    loadSym wT2.S0.mem 0 24 8 == .retAddr && loadSym wT2.S0.mem 0 64 8 == .lit 2 &&
    loadSym wT2.S0.mem 0 176 8 == .reg .r15 && writesWithin wT2.S0 [(0, 24, 32), (0, 64, 72), (0, 176, 184)] &&
    wT2.S0.regions == [2368]) = true := by
  decide +kernel

theorem wM_ok : (keeps wM.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    wM.S0.reg .rsp == some (.ptr 0 32) &&
    wM.S0.reg .r14 == some (.bin .and .W64 (.bin .shl .W64 (.reg .r14) (.lit 4)) (.lit 18446744073709550592)) &&
    loadSym wM.S0.mem 0 72 8 == .bin .and .W64 (.bin .shl .W64 (.reg .r14) (.lit 4)) (.lit 18446744073709550592) &&
    writesWithin wM.S0 [(0, 72, 80)] && wM.S0.regions == [2368] &&
    keeps wM.S1 [.rbx, .rcx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r15] &&
    wM.S1.reg .rax == some (.load 0 64 8) && wM.S1.reg .rdx == some (.lit 0) && wM.S1.reg .rsp == some (.ptr 0 32) &&
wM.S1.reg .r13 == some (.bin .add .W64 (.load 0 168 8) (.bin .shl .W64 (.bin .add .W64 (.load 0 64 8) (.bin .mul .W64
      (.load 0 64 8) (.lit 2))) (.lit 4))) &&
    wM.S1.reg .r14 == some (.bin .and .W64 (.bin .shl .W64 (.reg .r14) (.lit 4)) (.lit 18446744073709550592)) &&
loadSym wM.S1.mem 0 88 8 == .bin .add .W64 (.load 0 168 8) (.bin .shl .W64 (.bin .add .W64 (.load 0 64 8) (.bin .mul
      .W64 (.load 0 64 8) (.lit 2))) (.lit 4)) &&
loadSym wM.S1.mem 0 72 8 == .bin .add .W64 (.reg .r15) (.bin .and .W64 (.bin .shl .W64 (.reg .r14) (.lit 4)) (.lit
      18446744073709550592)) && writesWithin wM.S1 [(0, 72, 80), (0, 88, 96)] &&
    wM.S1.regions == [2368]) = true := by
  decide +kernel

theorem wN_ok : (keeps wN.S0 [.rax, .rbx, .rcx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    wN.S0.reg .rdx == some (.bin .add .W64 (.reg .rdx) (.lit 1)) && wN.S0.reg .rsp == some (.ptr 0 32) &&
    wN.S0.reg .r15 == some (.bin .add .W64 (.lit 1024) (.reg .r15)) && wN.S0.mem == [] &&
    wN.S0.regions == [2368]) = true := by
  decide +kernel

theorem wA_ok : (csOk wA.S0 && keeps wA.S0 [.rax, .rcx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    wA.S0.reg .rdx == some (.load 0 40 8) && wA.S0.reg .rsp == some (.ptr 0 32) && wA.S0.mem == [] &&
    wA.S0.regions == [2368]) = true := by
  decide +kernel

theorem wG_ok : (keeps wG.S0 [.rbx, .rdx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] &&
    wG.S0.reg .rax == some (.lit 1024) && wG.S0.reg .rcx == some (.load 2 0 8) &&
    wG.S0.reg .rsi == some (.bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.load 1 0 8) (.reg .rbx))) &&
    wG.S0.reg .rsp == some (.ptr 0 32) &&
wG.S0.reg .r12 == some (.bin .sub .W64 (.load 3 16 8) (.bin .mul .W64 (.bin .mul .W64 (.load 2 0 8) (.bin .add .W64
      (.reg .rdx) (.bin .mul .W64 (.load 1 0 8) (.reg .rbx)))) (.lit 4))) &&
wG.S0.reg .r14 == some (.bin .mul .W64 (.load 2 0 8) (.bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.load 1 0 8) (.reg
      .rbx)))) && loadSym wG.S0.mem 4 1016 8 == .lit 0 && loadSym wG.S0.mem 4 1008 8 == .lit 1 &&
    loadSym wG.S0.mem 4 1000 8 == .lit 0 && loadSym wG.S0.mem 4 992 8 == .lit 1 &&
    loadSym wG.S0.mem 4 984 8 == .lit 0 && loadSym wG.S0.mem 4 976 8 == .lit 1 &&
    loadSym wG.S0.mem 4 968 8 == .lit 0 && loadSym wG.S0.mem 4 960 8 == .lit 1 &&
    loadSym wG.S0.mem 4 952 8 == .lit 0 && loadSym wG.S0.mem 4 944 8 == .lit 1 &&
    loadSym wG.S0.mem 4 936 8 == .lit 0 && loadSym wG.S0.mem 4 928 8 == .lit 1 &&
    loadSym wG.S0.mem 4 920 8 == .lit 0 && loadSym wG.S0.mem 4 912 8 == .lit 1 &&
    loadSym wG.S0.mem 4 904 8 == .lit 0 && loadSym wG.S0.mem 4 896 8 == .lit 1 &&
    loadSym wG.S0.mem 4 888 8 == .lit 0 && loadSym wG.S0.mem 4 880 8 == .lit 1 &&
    loadSym wG.S0.mem 4 872 8 == .lit 0 && loadSym wG.S0.mem 4 864 8 == .lit 1 &&
    loadSym wG.S0.mem 4 856 8 == .lit 0 && loadSym wG.S0.mem 4 848 8 == .lit 1 &&
    loadSym wG.S0.mem 4 840 8 == .lit 0 && loadSym wG.S0.mem 4 832 8 == .lit 1 &&
    loadSym wG.S0.mem 4 824 8 == .lit 0 && loadSym wG.S0.mem 4 816 8 == .lit 1 &&
    loadSym wG.S0.mem 4 808 8 == .lit 0 && loadSym wG.S0.mem 4 800 8 == .lit 1 &&
    loadSym wG.S0.mem 4 792 8 == .lit 0 && loadSym wG.S0.mem 4 784 8 == .lit 1 &&
    loadSym wG.S0.mem 4 776 8 == .lit 0 && loadSym wG.S0.mem 4 768 8 == .lit 1 &&
    loadSym wG.S0.mem 4 760 8 == .lit 0 && loadSym wG.S0.mem 4 752 8 == .lit 1 &&
    loadSym wG.S0.mem 4 744 8 == .lit 0 && loadSym wG.S0.mem 4 736 8 == .lit 1 &&
    loadSym wG.S0.mem 4 728 8 == .lit 0 && loadSym wG.S0.mem 4 720 8 == .lit 1 &&
    loadSym wG.S0.mem 4 712 8 == .lit 0 && loadSym wG.S0.mem 4 704 8 == .lit 1 &&
    loadSym wG.S0.mem 4 696 8 == .lit 0 && loadSym wG.S0.mem 4 688 8 == .lit 1 &&
    loadSym wG.S0.mem 4 680 8 == .lit 0 && loadSym wG.S0.mem 4 672 8 == .lit 1 &&
    loadSym wG.S0.mem 4 664 8 == .lit 0 && loadSym wG.S0.mem 4 656 8 == .lit 1 &&
    loadSym wG.S0.mem 4 648 8 == .lit 0 && loadSym wG.S0.mem 4 640 8 == .lit 1 &&
    loadSym wG.S0.mem 4 632 8 == .lit 0 && loadSym wG.S0.mem 4 624 8 == .lit 1 &&
    loadSym wG.S0.mem 4 616 8 == .lit 0 && loadSym wG.S0.mem 4 608 8 == .lit 1 &&
    loadSym wG.S0.mem 4 600 8 == .lit 0 && loadSym wG.S0.mem 4 592 8 == .lit 1 &&
    loadSym wG.S0.mem 4 584 8 == .lit 0 && loadSym wG.S0.mem 4 576 8 == .lit 1 &&
    loadSym wG.S0.mem 4 568 8 == .lit 0 && loadSym wG.S0.mem 4 560 8 == .lit 1 &&
    loadSym wG.S0.mem 4 552 8 == .lit 0 && loadSym wG.S0.mem 4 544 8 == .lit 1 &&
    loadSym wG.S0.mem 4 536 8 == .lit 0 && loadSym wG.S0.mem 4 528 8 == .lit 1 &&
    loadSym wG.S0.mem 4 520 8 == .lit 0 && loadSym wG.S0.mem 4 512 8 == .lit 1 &&
    loadSym wG.S0.mem 4 504 8 == .lit 0 && loadSym wG.S0.mem 4 496 8 == .lit 1 &&
    loadSym wG.S0.mem 4 488 8 == .lit 0 && loadSym wG.S0.mem 4 480 8 == .lit 1 &&
    loadSym wG.S0.mem 4 472 8 == .lit 0 && loadSym wG.S0.mem 4 464 8 == .lit 1 &&
    loadSym wG.S0.mem 4 456 8 == .lit 0 && loadSym wG.S0.mem 4 448 8 == .lit 1 &&
    loadSym wG.S0.mem 4 440 8 == .lit 0 && loadSym wG.S0.mem 4 432 8 == .lit 1 &&
    loadSym wG.S0.mem 4 424 8 == .lit 0 && loadSym wG.S0.mem 4 416 8 == .lit 1 &&
    loadSym wG.S0.mem 4 408 8 == .lit 0 && loadSym wG.S0.mem 4 400 8 == .lit 1 &&
    loadSym wG.S0.mem 4 392 8 == .lit 0 && loadSym wG.S0.mem 4 384 8 == .lit 1 &&
    loadSym wG.S0.mem 4 376 8 == .lit 0 && loadSym wG.S0.mem 4 368 8 == .lit 1 &&
    loadSym wG.S0.mem 4 360 8 == .lit 0 && loadSym wG.S0.mem 4 352 8 == .lit 1 &&
    loadSym wG.S0.mem 4 344 8 == .lit 0 && loadSym wG.S0.mem 4 336 8 == .lit 1 &&
    loadSym wG.S0.mem 4 328 8 == .lit 0 && loadSym wG.S0.mem 4 320 8 == .lit 1 &&
    loadSym wG.S0.mem 4 312 8 == .lit 0 && loadSym wG.S0.mem 4 304 8 == .lit 1 &&
    loadSym wG.S0.mem 4 296 8 == .lit 0 && loadSym wG.S0.mem 4 288 8 == .lit 1 &&
    loadSym wG.S0.mem 4 280 8 == .lit 0 && loadSym wG.S0.mem 4 272 8 == .lit 1 &&
    loadSym wG.S0.mem 4 264 8 == .lit 0 && loadSym wG.S0.mem 4 256 8 == .lit 1 &&
    loadSym wG.S0.mem 4 248 8 == .lit 0 && loadSym wG.S0.mem 4 240 8 == .lit 1 &&
    loadSym wG.S0.mem 4 232 8 == .lit 0 && loadSym wG.S0.mem 4 224 8 == .lit 1 &&
    loadSym wG.S0.mem 4 216 8 == .lit 0 && loadSym wG.S0.mem 4 208 8 == .lit 1 &&
    loadSym wG.S0.mem 4 200 8 == .lit 0 && loadSym wG.S0.mem 4 192 8 == .lit 1 &&
    loadSym wG.S0.mem 4 184 8 == .lit 0 && loadSym wG.S0.mem 4 176 8 == .lit 1 &&
    loadSym wG.S0.mem 4 168 8 == .lit 0 && loadSym wG.S0.mem 4 160 8 == .lit 1 &&
    loadSym wG.S0.mem 4 152 8 == .lit 0 && loadSym wG.S0.mem 4 144 8 == .lit 1 &&
    loadSym wG.S0.mem 4 136 8 == .lit 0 && loadSym wG.S0.mem 4 128 8 == .lit 1 &&
    loadSym wG.S0.mem 4 120 8 == .lit 0 && loadSym wG.S0.mem 4 112 8 == .lit 1 &&
    loadSym wG.S0.mem 4 104 8 == .lit 0 && loadSym wG.S0.mem 4 96 8 == .lit 1 &&
    loadSym wG.S0.mem 4 88 8 == .lit 0 && loadSym wG.S0.mem 4 80 8 == .lit 1 && loadSym wG.S0.mem 4 72 8 == .lit 0 &&
    loadSym wG.S0.mem 4 64 8 == .lit 1 && loadSym wG.S0.mem 4 56 8 == .lit 0 && loadSym wG.S0.mem 4 48 8 == .lit 1 &&
    loadSym wG.S0.mem 4 40 8 == .lit 0 && loadSym wG.S0.mem 4 32 8 == .lit 1 && loadSym wG.S0.mem 4 24 8 == .lit 0 &&
    loadSym wG.S0.mem 4 16 8 == .lit 1 && loadSym wG.S0.mem 4 8 8 == .lit 0 && loadSym wG.S0.mem 4 0 8 == .lit 1 &&
    loadSym wG.S0.mem 0 80 8 == .bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.load 1 0 8) (.reg .rbx)) &&
    writesWithin wG.S0 [(0, 80, 88), (4, 0, 1024)] && wG.S0.regions == [2368, 8, 8, 48, 1024] &&
    keeps wG.S1 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] &&
wG.S1.reg .rax == some (.bin .mul .W64 (.bin .mul .W64 (.load 2 0 8) (.bin .add .W64 (.reg .rdx) (.bin .mul .W64
      (.load 1 0 8) (.reg .rbx)))) (.lit 4)) && wG.S1.reg .rcx == some (.load 2 0 8) &&
wG.S1.reg .rdx == some (.bin .mul .W64 (.load 2 0 8) (.bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.load 1 0 8) (.reg
      .rbx)))) && wG.S1.reg .rsi == some (.load 3 40 8) && wG.S1.reg .rdi == some (.load 3 32 8) &&
    wG.S1.reg .rsp == some (.ptr 0 24) &&
wG.S1.reg .r12 == some (.bin .sub .W64 (.load 3 16 8) (.bin .mul .W64 (.bin .mul .W64 (.load 2 0 8) (.bin .add .W64
      (.reg .rdx) (.bin .mul .W64 (.load 1 0 8) (.reg .rbx)))) (.lit 4))) &&
wG.S1.reg .r14 == some (.bin .mul .W64 (.load 2 0 8) (.bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.load 1 0 8) (.reg
      .rbx)))) && loadSym wG.S1.mem 0 24 8 == .retAddr && loadSym wG.S1.mem 0 40 8 == .reg .rdx &&
    loadSym wG.S1.mem 0 80 8 == .bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.load 1 0 8) (.reg .rbx)) &&
    writesWithin wG.S1 [(0, 24, 32), (0, 40, 48), (0, 80, 88)] &&
    wG.S1.regions == [2368, 8, 8, 48, 1024]) = true := by
  decide +kernel

theorem wQ_ok : (csOk wQ.S0 && keeps wQ.S0 [.rsi, .rdi, .r8, .r9, .r10, .r11] &&
    wQ.S0.reg .rax == some (.load 0 200 8) && wQ.S0.reg .rcx == some (.load 1 0 8) &&
    wQ.S0.reg .rdx == some (.load 0 40 8) && wQ.S0.reg .rsp == some (.ptr 0 32) && wQ.S0.mem == [] &&
    wQ.S0.regions == [2368, 8, 1, 128, 48, 1024] &&
    keeps wQ.S1 [.rbx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    wQ.S1.reg .rax == some (.lit 0) && wQ.S1.reg .rcx == some (.bin .add .W64 (.load 0 80 8) (.load 0 80 8)) &&
    wQ.S1.reg .rdx == some (.load 0 40 8) && wQ.S1.reg .rsp == some (.ptr 0 32) && wQ.S1.reg .r12 == some (.lit 0) &&
    loadSym wQ.S1.mem 0 408 8 == .bin .add .W64 (.bin .mul .W64 (.load 0 80 8) (.lit 2)) (.lit 1) &&
    loadSym wQ.S1.mem 0 400 8 == .bin .add .W64 (.load 0 80 8) (.load 0 80 8) &&
    loadSym wQ.S1.mem 0 56 8 == .load 1 0 8 && writesWithin wQ.S1 [(0, 56, 64), (0, 400, 416)] &&
    wQ.S1.regions == [2368, 8, 1, 128, 48, 1024] && csOk wQ.S2 && keeps wQ.S2 [.rsi, .rdi, .r8, .r9, .r10, .r11] &&
    wQ.S2.reg .rax == some (.load 0 184 8) && wQ.S2.reg .rcx == some (.load 1 0 8) &&
    wQ.S2.reg .rdx == some (.load 0 40 8) && wQ.S2.reg .rsp == some (.ptr 0 32) &&
    loadSym wQ.S2.mem 0 952 8 == .load 3 24 8 && loadSym wQ.S2.mem 0 944 8 == .load 3 16 8 &&
    loadSym wQ.S2.mem 0 936 8 == .load 3 8 8 && loadSym wQ.S2.mem 0 928 8 == .load 3 0 8 &&
    loadSym wQ.S2.mem 0 984 8 == .load 3 56 8 && loadSym wQ.S2.mem 0 976 8 == .load 3 48 8 &&
    loadSym wQ.S2.mem 0 968 8 == .load 3 40 8 && loadSym wQ.S2.mem 0 960 8 == .load 3 32 8 &&
    loadSym wQ.S2.mem 0 1016 8 == .load 3 88 8 && loadSym wQ.S2.mem 0 1008 8 == .load 3 80 8 &&
    loadSym wQ.S2.mem 0 1000 8 == .load 3 72 8 && loadSym wQ.S2.mem 0 992 8 == .load 3 64 8 &&
    loadSym wQ.S2.mem 0 1048 8 == .load 3 120 8 && loadSym wQ.S2.mem 0 1040 8 == .load 3 112 8 &&
    loadSym wQ.S2.mem 0 1032 8 == .load 3 104 8 && loadSym wQ.S2.mem 0 1024 8 == .load 3 96 8 &&
    writesWithin wQ.S2 [(0, 928, 1056)] && wQ.S2.regions == [2368, 8, 1, 128, 48, 1024] &&
    keeps wQ.S3 [.rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r15] && wQ.S3.reg .rax == some (.load 4 8 8) &&
    wQ.S3.reg .rbx == some (.ptr 0 800) && wQ.S3.reg .rcx == some (.load 1 0 8) &&
    wQ.S3.reg .rdx == some (.load 0 40 8) && wQ.S3.reg .rsp == some (.ptr 0 32) && wQ.S3.reg .r12 == some (.lit 0) &&
    wQ.S3.reg .r13 == some (.ptr 0 1056) &&
wQ.S3.reg .r14 == some (.bin .add .W64 (.lit 224) (.bin .add .W64 (.load 4 8 8) (.bin .shl .W64 (.reg .r14) (.lit
      6)))) && loadSym wQ.S3.mem 0 56 8 == .load 1 0 8 && loadSym wQ.S3.mem 0 952 8 == .load 3 24 8 &&
    loadSym wQ.S3.mem 0 944 8 == .load 3 16 8 && loadSym wQ.S3.mem 0 936 8 == .load 3 8 8 &&
    loadSym wQ.S3.mem 0 928 8 == .load 3 0 8 && loadSym wQ.S3.mem 0 984 8 == .load 3 56 8 &&
    loadSym wQ.S3.mem 0 976 8 == .load 3 48 8 && loadSym wQ.S3.mem 0 968 8 == .load 3 40 8 &&
    loadSym wQ.S3.mem 0 960 8 == .load 3 32 8 && loadSym wQ.S3.mem 0 1016 8 == .load 3 88 8 &&
    loadSym wQ.S3.mem 0 1008 8 == .load 3 80 8 && loadSym wQ.S3.mem 0 1000 8 == .load 3 72 8 &&
    loadSym wQ.S3.mem 0 992 8 == .load 3 64 8 && loadSym wQ.S3.mem 0 1048 8 == .load 3 120 8 &&
    loadSym wQ.S3.mem 0 1040 8 == .load 3 112 8 && loadSym wQ.S3.mem 0 1032 8 == .load 3 104 8 &&
    loadSym wQ.S3.mem 0 1024 8 == .load 3 96 8 && writesWithin wQ.S3 [(0, 56, 64), (0, 928, 1056)] &&
    wQ.S3.regions == [2368, 8, 1, 128, 48, 1024] && csOk wQ.S4 &&
    keeps wQ.S4 [.rcx, .rsi, .rdi, .r8, .r9, .r10, .r11] && wQ.S4.reg .rax == some (.lit 1024) &&
    wQ.S4.reg .rdx == some (.load 0 40 8) && wQ.S4.reg .rsp == some (.ptr 0 32) &&
    loadSym wQ.S4.mem 5 1016 8 == .lit 0 && loadSym wQ.S4.mem 5 1008 8 == .lit 1 &&
    loadSym wQ.S4.mem 5 1000 8 == .lit 0 && loadSym wQ.S4.mem 5 992 8 == .lit 1 &&
    loadSym wQ.S4.mem 5 984 8 == .lit 0 && loadSym wQ.S4.mem 5 976 8 == .lit 1 &&
    loadSym wQ.S4.mem 5 968 8 == .lit 0 && loadSym wQ.S4.mem 5 960 8 == .lit 1 &&
    loadSym wQ.S4.mem 5 952 8 == .lit 0 && loadSym wQ.S4.mem 5 944 8 == .lit 1 &&
    loadSym wQ.S4.mem 5 936 8 == .lit 0 && loadSym wQ.S4.mem 5 928 8 == .lit 1 &&
    loadSym wQ.S4.mem 5 920 8 == .lit 0 && loadSym wQ.S4.mem 5 912 8 == .lit 1 &&
    loadSym wQ.S4.mem 5 904 8 == .lit 0 && loadSym wQ.S4.mem 5 896 8 == .lit 1 &&
    loadSym wQ.S4.mem 5 888 8 == .lit 0 && loadSym wQ.S4.mem 5 880 8 == .lit 1 &&
    loadSym wQ.S4.mem 5 872 8 == .lit 0 && loadSym wQ.S4.mem 5 864 8 == .lit 1 &&
    loadSym wQ.S4.mem 5 856 8 == .lit 0 && loadSym wQ.S4.mem 5 848 8 == .lit 1 &&
    loadSym wQ.S4.mem 5 840 8 == .lit 0 && loadSym wQ.S4.mem 5 832 8 == .lit 1 &&
    loadSym wQ.S4.mem 5 824 8 == .lit 0 && loadSym wQ.S4.mem 5 816 8 == .lit 1 &&
    loadSym wQ.S4.mem 5 808 8 == .lit 0 && loadSym wQ.S4.mem 5 800 8 == .lit 1 &&
    loadSym wQ.S4.mem 5 792 8 == .lit 0 && loadSym wQ.S4.mem 5 784 8 == .lit 1 &&
    loadSym wQ.S4.mem 5 776 8 == .lit 0 && loadSym wQ.S4.mem 5 768 8 == .lit 1 &&
    loadSym wQ.S4.mem 5 760 8 == .lit 0 && loadSym wQ.S4.mem 5 752 8 == .lit 1 &&
    loadSym wQ.S4.mem 5 744 8 == .lit 0 && loadSym wQ.S4.mem 5 736 8 == .lit 1 &&
    loadSym wQ.S4.mem 5 728 8 == .lit 0 && loadSym wQ.S4.mem 5 720 8 == .lit 1 &&
    loadSym wQ.S4.mem 5 712 8 == .lit 0 && loadSym wQ.S4.mem 5 704 8 == .lit 1 &&
    loadSym wQ.S4.mem 5 696 8 == .lit 0 && loadSym wQ.S4.mem 5 688 8 == .lit 1 &&
    loadSym wQ.S4.mem 5 680 8 == .lit 0 && loadSym wQ.S4.mem 5 672 8 == .lit 1 &&
    loadSym wQ.S4.mem 5 664 8 == .lit 0 && loadSym wQ.S4.mem 5 656 8 == .lit 1 &&
    loadSym wQ.S4.mem 5 648 8 == .lit 0 && loadSym wQ.S4.mem 5 640 8 == .lit 1 &&
    loadSym wQ.S4.mem 5 632 8 == .lit 0 && loadSym wQ.S4.mem 5 624 8 == .lit 1 &&
    loadSym wQ.S4.mem 5 616 8 == .lit 0 && loadSym wQ.S4.mem 5 608 8 == .lit 1 &&
    loadSym wQ.S4.mem 5 600 8 == .lit 0 && loadSym wQ.S4.mem 5 592 8 == .lit 1 &&
    loadSym wQ.S4.mem 5 584 8 == .lit 0 && loadSym wQ.S4.mem 5 576 8 == .lit 1 &&
    loadSym wQ.S4.mem 5 568 8 == .lit 0 && loadSym wQ.S4.mem 5 560 8 == .lit 1 &&
    loadSym wQ.S4.mem 5 552 8 == .lit 0 && loadSym wQ.S4.mem 5 544 8 == .lit 1 &&
    loadSym wQ.S4.mem 5 536 8 == .lit 0 && loadSym wQ.S4.mem 5 528 8 == .lit 1 &&
    loadSym wQ.S4.mem 5 520 8 == .lit 0 && loadSym wQ.S4.mem 5 512 8 == .lit 1 &&
    loadSym wQ.S4.mem 5 504 8 == .lit 0 && loadSym wQ.S4.mem 5 496 8 == .lit 1 &&
    loadSym wQ.S4.mem 5 488 8 == .lit 0 && loadSym wQ.S4.mem 5 480 8 == .lit 1 &&
    loadSym wQ.S4.mem 5 472 8 == .lit 0 && loadSym wQ.S4.mem 5 464 8 == .lit 1 &&
    loadSym wQ.S4.mem 5 456 8 == .lit 0 && loadSym wQ.S4.mem 5 448 8 == .lit 1 &&
    loadSym wQ.S4.mem 5 440 8 == .lit 0 && loadSym wQ.S4.mem 5 432 8 == .lit 1 &&
    loadSym wQ.S4.mem 5 424 8 == .lit 0 && loadSym wQ.S4.mem 5 416 8 == .lit 1 &&
    loadSym wQ.S4.mem 5 408 8 == .lit 0 && loadSym wQ.S4.mem 5 400 8 == .lit 1 &&
    loadSym wQ.S4.mem 5 392 8 == .lit 0 && loadSym wQ.S4.mem 5 384 8 == .lit 1 &&
    loadSym wQ.S4.mem 5 376 8 == .lit 0 && loadSym wQ.S4.mem 5 368 8 == .lit 1 &&
    loadSym wQ.S4.mem 5 360 8 == .lit 0 && loadSym wQ.S4.mem 5 352 8 == .lit 1 &&
    loadSym wQ.S4.mem 5 344 8 == .lit 0 && loadSym wQ.S4.mem 5 336 8 == .lit 1 &&
    loadSym wQ.S4.mem 5 328 8 == .lit 0 && loadSym wQ.S4.mem 5 320 8 == .lit 1 &&
    loadSym wQ.S4.mem 5 312 8 == .lit 0 && loadSym wQ.S4.mem 5 304 8 == .lit 1 &&
    loadSym wQ.S4.mem 5 296 8 == .lit 0 && loadSym wQ.S4.mem 5 288 8 == .lit 1 &&
    loadSym wQ.S4.mem 5 280 8 == .lit 0 && loadSym wQ.S4.mem 5 272 8 == .lit 1 &&
    loadSym wQ.S4.mem 5 264 8 == .lit 0 && loadSym wQ.S4.mem 5 256 8 == .lit 1 &&
    loadSym wQ.S4.mem 5 248 8 == .lit 0 && loadSym wQ.S4.mem 5 240 8 == .lit 1 &&
    loadSym wQ.S4.mem 5 232 8 == .lit 0 && loadSym wQ.S4.mem 5 224 8 == .lit 1 &&
    loadSym wQ.S4.mem 5 216 8 == .lit 0 && loadSym wQ.S4.mem 5 208 8 == .lit 1 &&
    loadSym wQ.S4.mem 5 200 8 == .lit 0 && loadSym wQ.S4.mem 5 192 8 == .lit 1 &&
    loadSym wQ.S4.mem 5 184 8 == .lit 0 && loadSym wQ.S4.mem 5 176 8 == .lit 1 &&
    loadSym wQ.S4.mem 5 168 8 == .lit 0 && loadSym wQ.S4.mem 5 160 8 == .lit 1 &&
    loadSym wQ.S4.mem 5 152 8 == .lit 0 && loadSym wQ.S4.mem 5 144 8 == .lit 1 &&
    loadSym wQ.S4.mem 5 136 8 == .lit 0 && loadSym wQ.S4.mem 5 128 8 == .lit 1 &&
    loadSym wQ.S4.mem 5 120 8 == .lit 0 && loadSym wQ.S4.mem 5 112 8 == .lit 1 &&
    loadSym wQ.S4.mem 5 104 8 == .lit 0 && loadSym wQ.S4.mem 5 96 8 == .lit 1 &&
    loadSym wQ.S4.mem 5 88 8 == .lit 0 && loadSym wQ.S4.mem 5 80 8 == .lit 1 && loadSym wQ.S4.mem 5 72 8 == .lit 0 &&
    loadSym wQ.S4.mem 5 64 8 == .lit 1 && loadSym wQ.S4.mem 5 56 8 == .lit 0 && loadSym wQ.S4.mem 5 48 8 == .lit 1 &&
    loadSym wQ.S4.mem 5 40 8 == .lit 0 && loadSym wQ.S4.mem 5 32 8 == .lit 1 && loadSym wQ.S4.mem 5 24 8 == .lit 0 &&
    loadSym wQ.S4.mem 5 16 8 == .lit 1 && loadSym wQ.S4.mem 5 8 8 == .lit 0 && loadSym wQ.S4.mem 5 0 8 == .lit 1 &&
    writesWithin wQ.S4 [(5, 0, 1024)] && wQ.S4.regions == [2368, 8, 1, 128, 48, 1024]) = true := by
  decide +kernel

theorem wR_ok : (keeps wR.S0 [.rax, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    wR.S0.reg .rbx == some (.ptr 0 800) && wR.S0.reg .rdx == some (.ptr 0 384) &&
    wR.S0.reg .rsi == some (.ptr 0 928) && wR.S0.reg .rdi == some (.ptr 0 1056) &&
    wR.S0.reg .rsp == some (.ptr 0 24) && wR.S0.reg .r13 == some (.ptr 0 1056) &&
    loadSym wR.S0.mem 0 24 8 == .retAddr &&
    loadSym wR.S0.mem 0 504 8 == .bin .xor .W64 (.load 1 184 8) (.load 1 248 8) &&
    loadSym wR.S0.mem 0 496 8 == .bin .xor .W64 (.load 1 176 8) (.load 1 240 8) &&
    loadSym wR.S0.mem 0 488 8 == .bin .xor .W64 (.load 1 168 8) (.load 1 232 8) &&
    loadSym wR.S0.mem 0 480 8 == .bin .xor .W64 (.load 1 160 8) (.load 1 224 8) &&
    loadSym wR.S0.mem 0 472 8 == .bin .xor .W64 (.load 1 152 8) (.load 1 216 8) &&
    loadSym wR.S0.mem 0 464 8 == .bin .xor .W64 (.load 1 144 8) (.load 1 208 8) &&
    loadSym wR.S0.mem 0 456 8 == .bin .xor .W64 (.load 1 136 8) (.load 1 200 8) &&
    loadSym wR.S0.mem 0 448 8 == .bin .xor .W64 (.load 1 128 8) (.load 1 192 8) &&
    loadSym wR.S0.mem 0 440 8 == .bin .xor .W64 (.load 1 56 8) (.load 1 120 8) &&
    loadSym wR.S0.mem 0 432 8 == .bin .xor .W64 (.load 1 48 8) (.load 1 112 8) &&
    loadSym wR.S0.mem 0 424 8 == .bin .xor .W64 (.load 1 40 8) (.load 1 104 8) &&
    loadSym wR.S0.mem 0 416 8 == .bin .xor .W64 (.load 1 32 8) (.load 1 96 8) &&
    loadSym wR.S0.mem 0 408 8 == .bin .xor .W64 (.load 1 24 8) (.load 1 88 8) &&
    loadSym wR.S0.mem 0 400 8 == .bin .xor .W64 (.load 1 16 8) (.load 1 80 8) &&
    loadSym wR.S0.mem 0 392 8 == .bin .xor .W64 (.load 1 8 8) (.load 1 72 8) &&
    loadSym wR.S0.mem 0 384 8 == .bin .xor .W64 (.load 1 0 8) (.load 1 64 8) &&
    loadSym wR.S0.mem 0 280 8 == .load 1 184 8 && loadSym wR.S0.mem 0 272 8 == .load 1 176 8 &&
    loadSym wR.S0.mem 0 264 8 == .load 1 168 8 && loadSym wR.S0.mem 0 256 8 == .load 1 160 8 &&
    loadSym wR.S0.mem 0 312 8 == .load 1 152 8 && loadSym wR.S0.mem 0 304 8 == .load 1 144 8 &&
    loadSym wR.S0.mem 0 296 8 == .load 1 136 8 && loadSym wR.S0.mem 0 288 8 == .load 1 128 8 &&
    loadSym wR.S0.mem 0 344 8 == .load 1 56 8 && loadSym wR.S0.mem 0 336 8 == .load 1 48 8 &&
    loadSym wR.S0.mem 0 328 8 == .load 1 40 8 && loadSym wR.S0.mem 0 320 8 == .load 1 32 8 &&
    loadSym wR.S0.mem 0 376 8 == .load 1 24 8 && loadSym wR.S0.mem 0 368 8 == .load 1 16 8 &&
    loadSym wR.S0.mem 0 360 8 == .load 1 8 8 && loadSym wR.S0.mem 0 352 8 == .load 1 0 8 &&
    writesWithin wR.S0 [(0, 24, 32), (0, 256, 512)] && wR.S0.regions == [2368, 256]) = true := by
  decide +kernel

theorem wU_ok : (keeps wU.S0 [.rax, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    wU.S0.reg .rbx == some (.ptr 0 800) && wU.S0.reg .rsi == some (.ptr 0 1056) &&
    wU.S0.reg .rdi == some (.ptr 0 800) && wU.S0.reg .rsp == some (.ptr 0 24) &&
    wU.S0.reg .r13 == some (.ptr 0 1056) && loadSym wU.S0.mem 0 24 8 == .retAddr &&
    writesWithin wU.S0 [(0, 24, 32)] && wU.S0.regions == [2368]) = true := by
  decide +kernel

theorem wO_ok : (keeps wO.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r14, .r15] &&
    wO.S0.reg .rbx == some (.ptr 0 800) && wO.S0.reg .rsp == some (.ptr 0 32) &&
    wO.S0.reg .r12 == some (.bin .sub .W64 (.reg .r12) (.lit 18446744073709551488)) &&
    wO.S0.reg .r13 == some (.ptr 0 1056) &&
    loadSym wO.S0.mem 1 120 8 == .bin .xor .W64 (.load 0 280 8) (.load 0 920 8) &&
    loadSym wO.S0.mem 1 112 8 == .bin .xor .W64 (.load 0 272 8) (.load 0 912 8) &&
    loadSym wO.S0.mem 1 104 8 == .bin .xor .W64 (.load 0 264 8) (.load 0 904 8) &&
    loadSym wO.S0.mem 1 96 8 == .bin .xor .W64 (.load 0 256 8) (.load 0 896 8) &&
    loadSym wO.S0.mem 1 88 8 == .bin .xor .W64 (.load 0 312 8) (.load 0 888 8) &&
    loadSym wO.S0.mem 1 80 8 == .bin .xor .W64 (.load 0 304 8) (.load 0 880 8) &&
    loadSym wO.S0.mem 1 72 8 == .bin .xor .W64 (.load 0 296 8) (.load 0 872 8) &&
    loadSym wO.S0.mem 1 64 8 == .bin .xor .W64 (.load 0 288 8) (.load 0 864 8) &&
    loadSym wO.S0.mem 1 56 8 == .bin .xor .W64 (.load 0 344 8) (.load 0 856 8) &&
    loadSym wO.S0.mem 1 48 8 == .bin .xor .W64 (.load 0 336 8) (.load 0 848 8) &&
    loadSym wO.S0.mem 1 40 8 == .bin .xor .W64 (.load 0 328 8) (.load 0 840 8) &&
    loadSym wO.S0.mem 1 32 8 == .bin .xor .W64 (.load 0 320 8) (.load 0 832 8) &&
    loadSym wO.S0.mem 1 24 8 == .bin .xor .W64 (.load 0 376 8) (.load 0 824 8) &&
    loadSym wO.S0.mem 1 16 8 == .bin .xor .W64 (.load 0 368 8) (.load 0 816 8) &&
    loadSym wO.S0.mem 1 8 8 == .bin .xor .W64 (.load 0 360 8) (.load 0 808 8) &&
    loadSym wO.S0.mem 1 0 8 == .bin .xor .W64 (.load 0 352 8) (.load 0 800 8) && writesWithin wO.S0 [(1, 0, 128)] &&
    wO.S0.regions == [2368, 128] && keeps wO.S1 [.rax, .rcx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r14, .r15] &&
    wO.S1.reg .rbx == some (.load 0 48 8) && wO.S1.reg .rdx == some (.load 0 40 8) &&
    wO.S1.reg .rsi == some (.load 0 56 8) && wO.S1.reg .rsp == some (.ptr 0 32) &&
    wO.S1.reg .r12 == some (.bin .sub .W64 (.reg .r12) (.lit 18446744073709551488)) &&
    wO.S1.reg .r13 == some (.load 0 88 8) &&
    loadSym wO.S1.mem 1 120 8 == .bin .xor .W64 (.load 0 280 8) (.load 0 920 8) &&
    loadSym wO.S1.mem 1 112 8 == .bin .xor .W64 (.load 0 272 8) (.load 0 912 8) &&
    loadSym wO.S1.mem 1 104 8 == .bin .xor .W64 (.load 0 264 8) (.load 0 904 8) &&
    loadSym wO.S1.mem 1 96 8 == .bin .xor .W64 (.load 0 256 8) (.load 0 896 8) &&
    loadSym wO.S1.mem 1 88 8 == .bin .xor .W64 (.load 0 312 8) (.load 0 888 8) &&
    loadSym wO.S1.mem 1 80 8 == .bin .xor .W64 (.load 0 304 8) (.load 0 880 8) &&
    loadSym wO.S1.mem 1 72 8 == .bin .xor .W64 (.load 0 296 8) (.load 0 872 8) &&
    loadSym wO.S1.mem 1 64 8 == .bin .xor .W64 (.load 0 288 8) (.load 0 864 8) &&
    loadSym wO.S1.mem 1 56 8 == .bin .xor .W64 (.load 0 344 8) (.load 0 856 8) &&
    loadSym wO.S1.mem 1 48 8 == .bin .xor .W64 (.load 0 336 8) (.load 0 848 8) &&
    loadSym wO.S1.mem 1 40 8 == .bin .xor .W64 (.load 0 328 8) (.load 0 840 8) &&
    loadSym wO.S1.mem 1 32 8 == .bin .xor .W64 (.load 0 320 8) (.load 0 832 8) &&
    loadSym wO.S1.mem 1 24 8 == .bin .xor .W64 (.load 0 376 8) (.load 0 824 8) &&
    loadSym wO.S1.mem 1 16 8 == .bin .xor .W64 (.load 0 368 8) (.load 0 816 8) &&
    loadSym wO.S1.mem 1 8 8 == .bin .xor .W64 (.load 0 360 8) (.load 0 808 8) &&
    loadSym wO.S1.mem 1 0 8 == .bin .xor .W64 (.load 0 352 8) (.load 0 800 8) && writesWithin wO.S1 [(1, 0, 128)] &&
    wO.S1.regions == [2368, 128] && keeps wO.S2 [.rax, .rcx, .rbp, .r8, .r9, .r10, .r11, .r15] &&
    wO.S2.reg .rbx == some (.load 0 48 8) && wO.S2.reg .rdx == some (.load 0 80 8) &&
    wO.S2.reg .rsi == some (.load 0 56 8) && wO.S2.reg .rdi == some (.ptr 0 1056) &&
    wO.S2.reg .rsp == some (.ptr 0 24) &&
    wO.S2.reg .r12 == some (.bin .sub .W64 (.reg .r12) (.lit 18446744073709551488)) &&
    wO.S2.reg .r13 == some (.load 0 88 8) && wO.S2.reg .r14 == some (.ptr 0 1056) &&
    loadSym wO.S2.mem 0 24 8 == .retAddr &&
    loadSym wO.S2.mem 1 120 8 == .bin .xor .W64 (.load 0 280 8) (.load 0 920 8) &&
    loadSym wO.S2.mem 1 112 8 == .bin .xor .W64 (.load 0 272 8) (.load 0 912 8) &&
    loadSym wO.S2.mem 1 104 8 == .bin .xor .W64 (.load 0 264 8) (.load 0 904 8) &&
    loadSym wO.S2.mem 1 96 8 == .bin .xor .W64 (.load 0 256 8) (.load 0 896 8) &&
    loadSym wO.S2.mem 1 88 8 == .bin .xor .W64 (.load 0 312 8) (.load 0 888 8) &&
    loadSym wO.S2.mem 1 80 8 == .bin .xor .W64 (.load 0 304 8) (.load 0 880 8) &&
    loadSym wO.S2.mem 1 72 8 == .bin .xor .W64 (.load 0 296 8) (.load 0 872 8) &&
    loadSym wO.S2.mem 1 64 8 == .bin .xor .W64 (.load 0 288 8) (.load 0 864 8) &&
    loadSym wO.S2.mem 1 56 8 == .bin .xor .W64 (.load 0 344 8) (.load 0 856 8) &&
    loadSym wO.S2.mem 1 48 8 == .bin .xor .W64 (.load 0 336 8) (.load 0 848 8) &&
    loadSym wO.S2.mem 1 40 8 == .bin .xor .W64 (.load 0 328 8) (.load 0 840 8) &&
    loadSym wO.S2.mem 1 32 8 == .bin .xor .W64 (.load 0 320 8) (.load 0 832 8) &&
    loadSym wO.S2.mem 1 24 8 == .bin .xor .W64 (.load 0 376 8) (.load 0 824 8) &&
    loadSym wO.S2.mem 1 16 8 == .bin .xor .W64 (.load 0 368 8) (.load 0 816 8) &&
    loadSym wO.S2.mem 1 8 8 == .bin .xor .W64 (.load 0 360 8) (.load 0 808 8) &&
    loadSym wO.S2.mem 1 0 8 == .bin .xor .W64 (.load 0 352 8) (.load 0 800 8) &&
    writesWithin wO.S2 [(0, 24, 32), (1, 0, 128)] && wO.S2.regions == [2368, 128]) = true := by
  decide +kernel

theorem wL_ok : (keeps wL.S0 [.rax, .rbx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    wL.S0.reg .rdx == some (.ptr 0 1312) && wL.S0.reg .rsi == some (.ptr 0 1056) &&
    wL.S0.reg .rdi == some (.reg .r15) && wL.S0.reg .rsp == some (.ptr 0 24) &&
    wL.S0.reg .r14 == some (.ptr 0 1056) && loadSym wL.S0.mem 0 24 8 == .retAddr &&
    writesWithin wL.S0 [(0, 24, 32)] && wL.S0.regions == [2368]) = true := by
  decide +kernel

theorem wH0_ok : (keeps wH0.S0 [.rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] && wH0.S0.reg .rax == some (.lit 0) &&
    wH0.S0.reg .rbx == some (.load 0 400 8) && wH0.S0.reg .rcx == some (.lit 16) &&
    wH0.S0.reg .rdx == some (.bin .shl .W64 (.load 0 400 8) (.lit 4)) && wH0.S0.reg .rsi == some (.load 1 40 8) &&
    wH0.S0.reg .rdi == some (.load 1 32 8) && wH0.S0.reg .rsp == some (.ptr 0 24) &&
    wH0.S0.reg .r12 == some (.lit 0) && loadSym wH0.S0.mem 0 24 8 == .retAddr && writesWithin wH0.S0 [(0, 24, 32)] &&
    wH0.S0.regions == [2368, 48]) = true := by
  decide +kernel

theorem wH1_ok : (keeps wH1.S0 [.rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] && wH1.S0.reg .rax == some (.lit 1) &&
    wH1.S0.reg .rbx == some (.load 0 408 8) && wH1.S0.reg .rcx == some (.lit 16) &&
    wH1.S0.reg .rdx == some (.bin .shl .W64 (.load 0 408 8) (.lit 4)) && wH1.S0.reg .rsi == some (.load 1 40 8) &&
    wH1.S0.reg .rdi == some (.load 1 32 8) && wH1.S0.reg .rsp == some (.ptr 0 24) &&
    wH1.S0.reg .r12 == some (.lit 1) && loadSym wH1.S0.mem 0 24 8 == .retAddr && writesWithin wH1.S0 [(0, 24, 32)] &&
    wH1.S0.regions == [2368, 48]) = true := by
  decide +kernel

theorem wC0_ok : (keeps wC0.S0 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    wC0.S0.reg .rax == some (.lit 1) && wC0.S0.reg .rsp == some (.ptr 0 32) && wC0.S0.reg .r12 == some (.lit 1) &&
    wC0.S0.mem == [] && wC0.S0.regions == [2368, 48] &&
    keeps wC0.S1 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] &&
    wC0.S1.reg .rax == some (.bin .sub .W64 (.load 1 16 8) (.bin .shl .W64 (.reg .rbx) (.lit 6))) &&
    wC0.S1.reg .rsp == some (.ptr 0 32) && wC0.S1.reg .r12 == some (.lit 0) &&
    wC0.S1.reg .r14 == some (.bin .shl .W64 (.reg .rbx) (.lit 6)) && wC0.S1.mem == [] &&
    wC0.S1.regions == [2368, 48] &&
    keeps wC0.S2 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] &&
    wC0.S2.reg .rax == some (.bin .sub .W64 (.load 1 16 8) (.bin .shl .W64 (.reg .rbx) (.lit 6))) &&
    wC0.S2.reg .rsp == some (.ptr 0 32) && wC0.S2.reg .r12 == some (.lit 0) &&
    wC0.S2.reg .r14 == some (.bin .shl .W64 (.reg .rbx) (.lit 6)) && wC0.S2.mem == [] &&
    wC0.S2.regions == [2368, 48] && keeps wC0.S3 [.rbx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r15] &&
    wC0.S3.reg .rax == some (.bin .sub .W64 (.load 1 16 8) (.bin .shl .W64 (.reg .rbx) (.lit 6))) &&
    wC0.S3.reg .rdx == some (.reg .rbx) && wC0.S3.reg .rsi == some (.load 0 56 8) &&
    wC0.S3.reg .rdi == some (.ptr 0 1056) && wC0.S3.reg .rsp == some (.ptr 0 24) &&
    wC0.S3.reg .r12 == some (.lit 0) && wC0.S3.reg .r13 == some (.ptr 0 1056) &&
wC0.S3.reg .r14 == some (.bin .add .W64 (.load 1 8 8) (.bin .shl .W64 (.bin .shl .W64 (.reg .rbx) (.lit 6)) (.lit 4)))
      && loadSym wC0.S3.mem 0 24 8 == .retAddr && writesWithin wC0.S3 [(0, 24, 32)] &&
    wC0.S3.regions == [2368, 48]) = true := by
  decide +kernel

theorem wC1_ok : (keeps wC1.S0 [.rcx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    wC1.S0.reg .rax == some (.lit 1) && wC1.S0.reg .rbx == some (.load 0 48 8) &&
    wC1.S0.reg .rdx == some (.load 0 40 8) && wC1.S0.reg .rsp == some (.ptr 0 32) &&
    wC1.S0.reg .r12 == some (.lit 1) && wC1.S0.mem == [] && wC1.S0.regions == [2368, 48] &&
    keeps wC1.S1 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] &&
    wC1.S1.reg .rax == some (.bin .sub .W64 (.load 1 16 8) (.bin .shl .W64 (.reg .rbx) (.lit 6))) &&
    wC1.S1.reg .rsp == some (.ptr 0 32) && wC1.S1.reg .r12 == some (.lit 1) &&
    wC1.S1.reg .r14 == some (.bin .shl .W64 (.reg .rbx) (.lit 6)) && wC1.S1.mem == [] &&
    wC1.S1.regions == [2368, 48] &&
    keeps wC1.S2 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] &&
    wC1.S2.reg .rax == some (.bin .sub .W64 (.load 1 16 8) (.bin .shl .W64 (.reg .rbx) (.lit 6))) &&
    wC1.S2.reg .rsp == some (.ptr 0 32) && wC1.S2.reg .r12 == some (.lit 1) &&
    wC1.S2.reg .r14 == some (.bin .shl .W64 (.reg .rbx) (.lit 6)) && wC1.S2.mem == [] &&
    wC1.S2.regions == [2368, 48] && keeps wC1.S3 [.rbx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r15] &&
    wC1.S3.reg .rax == some (.bin .sub .W64 (.load 1 16 8) (.bin .shl .W64 (.reg .rbx) (.lit 6))) &&
    wC1.S3.reg .rdx == some (.reg .rbx) && wC1.S3.reg .rsi == some (.load 0 56 8) &&
    wC1.S3.reg .rdi == some (.ptr 0 1056) && wC1.S3.reg .rsp == some (.ptr 0 24) &&
    wC1.S3.reg .r12 == some (.lit 1) && wC1.S3.reg .r13 == some (.ptr 0 1056) &&
wC1.S3.reg .r14 == some (.bin .add .W64 (.load 1 8 8) (.bin .shl .W64 (.bin .shl .W64 (.reg .rbx) (.lit 6)) (.lit 4)))
      && loadSym wC1.S3.mem 0 24 8 == .retAddr && writesWithin wC1.S3 [(0, 24, 32)] &&
    wC1.S3.regions == [2368, 48]) = true := by
  decide +kernel

theorem wD_ok : (keeps wD.S0 [.rax, .rbx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    wD.S0.reg .rdx == some (.ptr 0 1312) && wD.S0.reg .rsi == some (.ptr 0 1056) &&
    wD.S0.reg .rdi == some (.reg .r14) && wD.S0.reg .rsp == some (.ptr 0 24) &&
    wD.S0.reg .r13 == some (.load 0 88 8) && loadSym wD.S0.mem 0 24 8 == .retAddr &&
    writesWithin wD.S0 [(0, 24, 32)] && wD.S0.regions == [2368]) = true := by
  decide +kernel

theorem wJ0_ok : (keeps wJ0.S0 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    wJ0.S0.reg .rax == some (.lit 1) && wJ0.S0.reg .rsp == some (.ptr 0 32) && wJ0.S0.reg .r12 == some (.lit 1) &&
    wJ0.S0.mem == [] && wJ0.S0.regions == [2368]) = true := by
  decide +kernel

theorem wJ1_ok : (keeps wJ1.S0 [.rcx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    wJ1.S0.reg .rax == some (.lit 1) && wJ1.S0.reg .rbx == some (.load 0 48 8) &&
    wJ1.S0.reg .rdx == some (.load 0 40 8) && wJ1.S0.reg .rsp == some (.ptr 0 32) &&
    wJ1.S0.reg .r12 == some (.lit 1) && wJ1.S0.mem == [] && wJ1.S0.regions == [2368]) = true := by
  decide +kernel

theorem wZ0_ok : (keeps wZ0.S0 [.rbp, .r13] && wZ0.S0.reg .rax == some (.lit 64) &&
    wZ0.S0.reg .rbx == some (.load 0 48 8) && wZ0.S0.reg .rcx == some (.ptr 0 2560) &&
    wZ0.S0.reg .rsp == some (.ptr 0 32) && wZ0.S0.reg .r12 == some (.lit 1) &&
    wZ0.S0.reg .r15 == some (.ptr 0 584) && writesWithin wZ0.S0 [(0, 512, 576)] &&
    wZ0.S0.regions == [2368]) = true := by
  decide +kernel

theorem wZ1_ok : (keeps wZ1.S0 [.rbp, .r13] && wZ1.S0.reg .rax == some (.lit 64) &&
    wZ1.S0.reg .rbx == some (.load 0 48 8) && wZ1.S0.reg .rcx == some (.ptr 0 2560) &&
    wZ1.S0.reg .rsp == some (.ptr 0 32) && wZ1.S0.reg .r12 == some (.lit 2) &&
    wZ1.S0.reg .r15 == some (.ptr 0 648) && writesWithin wZ1.S0 [(0, 576, 640)] &&
    wZ1.S0.regions == [2368]) = true := by
  decide +kernel

theorem wZ2_ok : (keeps wZ2.S0 [.rbp, .r13] && wZ2.S0.reg .rax == some (.load 0 160 8) &&
    wZ2.S0.reg .rbx == some (.load 0 160 8) && wZ2.S0.reg .rcx == some (.ptr 0 2560) &&
    wZ2.S0.reg .rsp == some (.ptr 0 32) && wZ2.S0.reg .r12 == some (.lit 3) &&
    wZ2.S0.reg .r15 == some (.ptr 0 712) && writesWithin wZ2.S0 [(0, 640, 704)] && wZ2.S0.regions == [2368] &&
    keeps wZ2.S1 [.rbp, .r13] && wZ2.S1.reg .rax == some (.load 0 160 8) &&
wZ2.S1.reg .rbx == some (.bin .add .W64 (.load 0 104 8) (.bin .shl .W64 (.bin .add .W64 (.load 0 136 8) (.bin .mul
      .W64 (.load 0 136 8) (.lit 2))) (.lit 6))) && wZ2.S1.reg .rcx == some (.ptr 0 2560) &&
    wZ2.S1.reg .rdx == some (.lit 192) && wZ2.S1.reg .rsi == some (.ptr 0 512) &&
    wZ2.S1.reg .rdi == some (.ptr 0 1312) && wZ2.S1.reg .rsp == some (.ptr 0 24) &&
    wZ2.S1.reg .r12 == some (.lit 3) && wZ2.S1.reg .r14 == some (.bin .add .W64 (.load 0 136 8) (.lit 1)) &&
    wZ2.S1.reg .r15 == some (.ptr 0 1312) && loadSym wZ2.S1.mem 0 24 8 == .retAddr &&
    writesWithin wZ2.S1 [(0, 24, 32), (0, 640, 704)] && wZ2.S1.regions == [2368]) = true := by
  decide +kernel

theorem wY_ok : (keeps wY.S0 [.rax, .rbx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    wY.S0.reg .rdx == some (.lit 192) && wY.S0.reg .rsi == some (.ptr 0 1312) &&
    wY.S0.reg .rdi == some (.reg .rbx) && wY.S0.reg .rsp == some (.ptr 0 24) &&
    wY.S0.reg .r15 == some (.ptr 0 1312) && loadSym wY.S0.mem 0 24 8 == .retAddr &&
    writesWithin wY.S0 [(0, 24, 32)] && wY.S0.regions == [2368]) = true := by
  decide +kernel

theorem wW_ok : (keeps wW.S0 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    wW.S0.reg .rax == some (.reg .r14) && wW.S0.reg .rsp == some (.ptr 0 32) &&
    wW.S0.reg .r15 == some (.ptr 0 1312) && wW.S0.mem == [] && wW.S0.regions == [2368]) = true := by
  decide +kernel

theorem wX_ok : (keeps wX.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    wX.S0.reg .rbx == some (.load 0 0 8) && wX.S0.reg .rbp == some (.load 0 40 8) &&
    wX.S0.reg .rsp == some (.ptr 0 56) && wX.S0.reg .r12 == some (.load 0 8 8) &&
    wX.S0.reg .r13 == some (.load 0 16 8) && wX.S0.reg .r14 == some (.load 0 24 8) &&
    wX.S0.reg .r15 == some (.load 0 32 8) && wX.S0.mem == [] && wX.S0.regions == [56]) = true := by
  decide +kernel


/-! ## The slice entries at the task head -/

/-- View `r`'s chunk at task RBX: `base + 16 (width * task)` and `min(width, len - width * task)`. -/
def wdS (r : Nat) : Sym := .bin .mul .W64 (.load r 8 8) (.reg .rbx)
def ptrS (r : Nat) : Sym := .bin .add .W64 (.load r 0 8) (.bin .shl .W64 (wdS r) (.lit 4))
def remS (r : Nat) : Sym := .bin .sub .W64 (.load r 16 8) (wdS r)
def lenS (r : Nat) : Sym := .ite (.cmp .ult .W64 (.load r 8 8) (remS r)) (.load r 8 8) (remS r)
/-- Past view `r`'s chunks: the task is not below its count. -/
def outC (r : Nat) : SBool := .not (.cmp .ult .W64 (.reg .rbx) (.load r 24 8))

/-- Leaf `j`'s state: view `c` (region `c + 1`) in range when bit `2 - c` of `j` is set. -/
def entOk (S : SState) (j c : Nat) : Bool :=
  if j.testBit (2 - c) then
    loadSym S.mem 0 (744 + 16 * c) 8 == ptrS (c + 1) && loadSym S.mem 0 (752 + 16 * c) 8 == lenS (c + 1)
  else loadSym S.mem 0 (744 + 16 * c) 8 == .lit 8 && loadSym S.mem 0 (752 + 16 * c) 8 == .lit 0

theorem wK_ent : ([wK.S0, wK.S1, wK.S2, wK.S3, wK.S4, wK.S5, wK.S6, wK.S7].zipIdx.all fun (S, j) =>
    [0, 1, 2].all (entOk S j)) = true := by
  decide +kernel

/-! ## The reduction into the messages -/

/-- The XOR of an `Acc8` word over its four element pairs (frame offsets `a`, `a + 64`, `a + 128`, `a + 192`). -/
def xS (a : Nat) : Sym :=
  .bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (.load 0 (a + 64) 8) (.load 0 a 8)) (.load 0 (a + 128) 8))
    (.load 0 (a + 192) 8)
/-- Word `j` of a coefficient's sum over the eight elements: its two 128-bit halves XORed. -/
def vS (a j : Nat) : Sym :=
  .vlane (.bin .xor .W128 (.lanes4 (xS (a + 16)) (xS (a + 24)) (.lit 0) (.lit 0))
    (.lanes4 (xS a) (xS (a + 8)) (xS (a + 16)) (xS (a + 24)))) j
/-- `red64`'s fold of the high word, as the binary forms it. -/
def foldS (h : Sym) : Sym :=
  .bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 h (.lit 60)) h)
    (.bin .xor .W64 (.bin .shr .W64 h (.lit 61)) (.bin .shr .W64 h (.lit 63)))
/-- `m ^ red64 lo h`, as the binary forms it. -/
def redS (lo h m : Sym) : Sym :=
  .bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 lo m) (.bin .add .W64 (foldS h) (foldS h)))
    (.bin .xor .W64 (.bin .shl .W64 (foldS h) (.lit 4)) (.bin .mul .W64 (foldS h) (.lit 8)))) (foldS h)
/-- Word `w` of message `c` of tree `t` after the reduction: `acc[c]`'s sum added in. -/
def msgS (t c w : Nat) : Sym :=
  redS (vS (1312 + 256 * c + 32 * w) 0) (vS (1312 + 256 * c + 32 * w) 1) (.load 0 (512 + 64 * t + 16 * c + 8 * w) 8)

theorem wZ_msg : ([(wZ0.S0, 0), (wZ1.S0, 1), (wZ2.S0, 2), (wZ2.S1, 2)].all fun (S, t) =>
    (List.range 4).all fun c => (List.range 2).all fun w =>
      loadSym S.mem 0 (512 + 64 * t + 16 * c + 8 * w) 8 == msgS t c w) = true := by
  decide +kernel

end

end X86.Pilot.NC13Walks
