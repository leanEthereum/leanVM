module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.Child_group_order_2b94b1a9
public meta import X86.Code.F.Child_group_order_2b94b1a9
public meta import X86.Sym

/-!
# `child::group_order`: the walks

`group_order(out, members, n)`: `out` in RDI, `members` (`n` entries of 24 bytes: a place's two words, the `starts`
byte at 16) in RSI and RDX. Region 0 is the stack, 160 bytes up to the return address's end (the entry's RSP at
152, the body's at 16, a callee's return slot at 8): `groups` at 16 (saved across the runs' loop), the `starts`
byte at 24 in the sort and `order`'s capacity in the runs' loop, a swap's scratch at 32 to 56 in the sort and the
runs' vector there in the runs' loop, `order`'s vector at 56, `out` at 80, the members' end at 88, the saves from
104, the return address at 152.

Cuts: 33 (the sort's outer head), 64 (the insertion's head), 88 (a member inserted), 103 (after the sort), 146 (the
runs' head), 180 (after the runs). Region 1 is the member read (`w33`), the pair of entries a swap reads (`w64`, two
terms), the entry the runs' loop reads (`w146`), the runs' element written (`w156`), `out` (`w180`, `w185`); region 2
the entry `w33` writes.
-/

namespace X86.Pilot.GrpOrd

open X86 X86.Sym X86.Code.F.Child_group_order_2b94b1a9

@[expose] public section

def cuts : List Nat := [33, 64, 88, 103, 146, 180]

def S0 : SState := (init [160] [(.rsp, .ptr 0 152)]).withAlign 0 4
def SB : SState := (init [160] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- The entry `i` writes: `order`'s pointer plus `24 i`. -/
def elS : Sym := .bin .add .W64 (.reg .rax) (.bin .mul .W64 (.bin .add .W64 (.reg .r9) (.bin .mul .W64 (.reg .r9)
  (.lit 2))) (.lit 8))
def S33 : SState := (((init [160, 24, 24] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .r14) 1 0).withAlias
  elS 2 0
/-- Entry `j`'s address, `order`'s pointer plus `24 j`, and entry `j - 1`'s as the swap computes it. -/
def jS : Sym := .bin .add .W64 (.reg .rax) (.reg .rcx)
def jS' : Sym := .bin .add .W64 (.lit 18446744073709551592) (.bin .add .W64 (.reg .rax) (.reg .rcx))
def S64 : SState := (((init [160, 48] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias jS 1 24).withAlias jS' 1 0
def S146 : SState := ((init [160, 24] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.bin .add .W64 (.reg .rbx)
  (.reg .r15)) 1 0
/-- The runs' element `r12`, its pointer kept in RBP across `g_pow`. -/
def rS : Sym := .bin .add .W64 (.reg .rbp) (.bin .shl .W64 (.reg .r12) (.lit 4))
def S156 : SState := ((init [160, 16] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias rS 1 0
def S180 : SState := ((init [160, 24] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.load 0 80 8) 1 0

sym_walk w0 := run code jumps cuts 0 S0
sym_walk w18 := run code jumps cuts 18 SB
sym_walk w33 := run code jumps cuts 33 S33
sym_walk w64 := run code jumps cuts 64 S64
sym_walk w88 := run code jumps cuts 88 SB
sym_walk w103 := run code jumps cuts 103 SB
sym_walk w123 := run code jumps cuts 123 SB
sym_walk w146 := run code jumps cuts 146 S146
sym_walk w156 := run code jumps cuts 156 S156
sym_walk w180 := run code jumps cuts 180 S180
sym_walk w185 := run code jumps cuts 185 S180

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- The caller's words: `out`, the pushes, the return address. -/
def wsSyms : List (Nat × Sym) := [(80, .reg .rdi), (104, .reg .rbx), (112, .reg .r12), (120, .reg .r13),
  (128, .reg .r14), (136, .reg .r15), (144, .reg .rbp), (152, .load 0 152 8)]

/-- The entry's writes leave the caller's words. -/
def wsOk (S : SState) : Bool := wsSyms.all fun p => loadSym S.mem 0 p.1 8 == p.2

/-- `24 n`, as the entry computes it. -/
def n24S : Sym := .bin .add .W64 (.bin .mul .W64 (.reg .rdx) (.lit 8))
  (.bin .mul .W64 (.bin .mul .W64 (.reg .rdx) (.lit 8)) (.lit 2))

theorem w0_ok : (w0.S0.reg .rsp == some (.ptr 0 16) && w0.S0.reg .r8 == some (.lit 0) &&
    w0.S0.reg .r9 == some (.lit 0) && loadSym w0.S0.mem 0 56 8 == .lit 0 && loadSym w0.S0.mem 0 64 8 == .lit 8 &&
    loadSym w0.S0.mem 0 72 8 == .lit 0 && wsOk w0.S0 && writesWithin w0.S0 [(0, 56, 152)] &&
    w0.S0.regions == [160] &&
    w0.S1.reg .rsp == some (.ptr 0 8) && w0.S1.reg .rsi == some (.lit 8) && w0.S1.reg .rdi == some n24S &&
    w0.S1.reg .rbx == some (.reg .rdx) && w0.S1.reg .r14 == some (.reg .rsi) && w0.S1.reg .r15 == some n24S &&
    wsOk w0.S1 && writesWithin w0.S1 [(0, 8, 16), (0, 80, 152)] && w0.S1.regions == [160]) = true := by
  decide +kernel

theorem w18_ok : (keeps w18.S1 [.rax, .rbx, .r14] && w18.S1.reg .rdi == some (.reg .rbx) &&
    w18.S1.reg .rsp == some (.ptr 0 16) && w18.S1.reg .r8 == some (.lit 0) && w18.S1.reg .r9 == some (.lit 0) &&
    w18.S1.reg .r10 == some (.bin .add .W64 (.reg .r14) (.reg .r15)) && w18.S1.reg .r11 == some (.lit 0) &&
    w18.S1.reg .r12 == some (.lit 1) && w18.S1.reg .r13 == some (.lit 18446744073709551615) &&
    loadSym w18.S1.mem 0 56 8 == .reg .rbx && loadSym w18.S1.mem 0 64 8 == .reg .rax &&
    loadSym w18.S1.mem 0 72 8 == .lit 0 && loadSym w18.S1.mem 0 88 8 == .bin .add .W64 (.reg .r14) (.reg .r15) &&
    writesWithin w18.S1 [(0, 56, 80), (0, 88, 96)] && w18.S1.regions == [160]) = true := by
  decide +kernel

/-- `starts`, and `groups + starts - 1`. -/
def stS : Sym := .un (.zext .W8) .W32 (.load 1 16 1)
def grpS : Sym := .bin .sub .W64 (.bin .add .W64 (.reg .r8) stS) (.lit 1)

/-- What both of `w33`'s leaves past the push do: member `i`'s entry written at `i`, `starts` saved, `len`. -/
def w33W (S : SState) : Bool :=
  loadSym S.mem 0 24 8 == stS && loadSym S.mem 0 72 8 == .bin .add .W64 (.reg .r9) (.lit 1) &&
    loadSym S.mem 2 0 8 == .load 1 0 8 && loadSym S.mem 2 8 8 == .load 1 8 8 && loadSym S.mem 2 16 8 == grpS &&
    writesWithin S [(0, 24, 32), (0, 72, 80), (2, 0, 24)] && S.regions == [160, 24, 24] &&
    S.reg .rsp == some (.ptr 0 16) && S.reg .rbx == some (.load 1 0 8) && S.reg .rbp == some (.load 1 8 8) &&
    S.reg .r9 == some (.bin .add .W64 (.reg .r9) (.lit 1)) && keeps S [.rdi, .r8, .r10, .r11, .r12, .r13, .r14]

theorem w33_ok : (w33W w33.S0 && keeps w33.S0 [.rax] && w33W w33.S1 && w33.S1.reg .rax == some (.load 0 64 8) &&
    w33.S1.reg .rcx == some (.reg .r11)) = true := by
  decide +kernel

/-- `w64`'s leaves without a swap. -/
def w64N (S : SState) : Bool :=
  S.mem == [] && S.reg .rsp == some (.ptr 0 16) && S.regions == [160, 48] &&
    keeps S [.rax, .rbx, .rcx, .rbp, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14]

theorem w64_ok : (w64N w64.S1 && w64N w64.S3 && w64.S2.reg .rsp == some (.ptr 0 16) &&
    w64.S2.reg .rcx == some (.bin .add .W64 (.lit 18446744073709551592) (.reg .rcx)) &&
    keeps w64.S2 [.rax, .rbx, .rbp, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    loadSym w64.S2.mem 1 0 8 == .load 1 24 8 && loadSym w64.S2.mem 1 8 8 == .load 1 32 8 &&
    loadSym w64.S2.mem 1 16 8 == .load 1 40 8 && loadSym w64.S2.mem 1 24 8 == .load 1 0 8 &&
    loadSym w64.S2.mem 1 32 8 == .load 1 8 8 && loadSym w64.S2.mem 1 40 8 == .load 1 16 8 &&
    writesWithin w64.S2 [(0, 32, 56), (1, 0, 48)] && w64.S2.regions == [160, 48]) = true := by
  decide +kernel

theorem w88_ok : (w88.S0.reg .rsp == some (.ptr 0 16) &&
    w88.S0.reg .r8 == some (.bin .add .W64 (.load 0 24 8) (.reg .r8)) &&
    w88.S0.reg .r11 == some (.bin .add .W64 (.lit 24) (.reg .r11)) &&
    w88.S0.reg .r12 == some (.bin .add .W64 (.reg .r12) (.lit 1)) &&
    w88.S0.reg .r13 == some (.bin .add .W64 (.reg .r13) (.lit 1)) &&
    w88.S0.reg .r14 == some (.bin .add .W64 (.lit 24) (.reg .r14)) &&
    keeps w88.S0 [.rax, .rdi, .r9, .r10] && w88.S0.mem == [] && w88.S0.regions == [160]) = true := by
  decide +kernel

/-- `w103`'s leaves that allocate nothing: `groups`, `order`'s capacity, `runs` empty and dangling. -/
def w103N (S : SState) : Bool :=
  S.reg .rbx == some (.load 0 64 8) && S.reg .rsi == some (.lit 8) && S.reg .r12 == some (.lit 0) &&
    S.reg .rsp == some (.ptr 0 16) && keeps S [.r8] && loadSym S.mem 0 16 8 == .reg .r8 &&
    loadSym S.mem 0 24 8 == .load 0 56 8 && loadSym S.mem 0 32 8 == .lit 0 && loadSym S.mem 0 40 8 == .lit 8 &&
    loadSym S.mem 0 48 8 == .lit 0 && writesWithin S [(0, 16, 56)] && S.regions == [160]

/-- `24 n` from `n` in a register, as the runs' loop's setup computes it. -/
def n24R (r : Reg64) : Sym := .bin .add .W64 (.bin .shl .W64 (.reg r) (.lit 3))
  (.bin .mul .W64 (.bin .shl .W64 (.reg r) (.lit 3)) (.lit 2))

theorem w103_ok : (w103N w103.S0 && w103N w103.S1 && w103.S1.reg .rcx == some (.lit 0) &&
    w103.S1.reg .r14 == some (n24R .r9) && w103.S1.reg .r15 == some (.lit 0) &&
    w103.S2.reg .rdi == some (.bin .shl .W64 (.reg .r8) (.lit 4)) && w103.S2.reg .rsi == some (.lit 8) &&
    w103.S2.reg .rsp == some (.ptr 0 8) && w103.S2.reg .r14 == some (.reg .r9) &&
    loadSym w103.S2.mem 0 16 8 == .reg .r8 && writesWithin w103.S2 [(0, 8,
        24)] && w103.S2.regions == [160]) = true := by
  decide +kernel

theorem w123_ok : (w123.S1.reg .rbx == some (.load 0 64 8) && w123.S1.reg .rcx == some (.lit 0) &&
    w123.S1.reg .rsi == some (.reg .rax) && w123.S1.reg .rsp == some (.ptr 0 16) &&
    w123.S1.reg .r8 == some (.load 0 16 8) && w123.S1.reg .r12 == some (.lit 0) &&
    w123.S1.reg .r14 == some (n24R .r14) && w123.S1.reg .r15 == some (.lit 0) &&
    loadSym w123.S1.mem 0 24 8 == .load 0 56 8 && loadSym w123.S1.mem 0 32 8 == .load 0 16 8 &&
    loadSym w123.S1.mem 0 40 8 == .reg .rax && loadSym w123.S1.mem 0 48 8 == .lit 0 &&
    writesWithin w123.S1 [(0, 24, 56)] && w123.S1.regions == [160]) = true := by
  decide +kernel

/-- `w146`'s leaves calling `g_pow` on the entry's group, `runs`' pointer kept in RBP. -/
def w146C (S : SState) : Bool :=
  S.reg .rdi == some (.load 1 16 8) && S.reg .rbp == some (.reg .rsi) && S.reg .rsp == some (.ptr 0 8) &&
    S.reg .r13 == some (.load 1 16 8) && keeps S [.rbx, .r12, .r14, .r15] && writesWithin S [(0, 8, 16)] &&
    S.regions == [160, 24]

/-- The flag set: CL's low byte 1. -/
def flagS : Sym := .bin .merge .W8 (.reg .rcx) (.lit 1)

theorem w146_ok : (w146C w146.S0 && w146C w146.S2 && w146.S1.reg .rcx == some flagS &&
    w146.S1.reg .rsp == some (.ptr 0 16) && w146.S1.reg .r15 == some (.bin .add .W64 (.lit 24) (.reg .r15)) &&
    keeps w146.S1 [.rax, .rbx, .rsi, .r8, .r12, .r14] && w146.S1.mem == [] && w146.S1.regions == [160, 24]) =
    true := by
  decide +kernel

theorem w156_ok : (w156.S0.reg .rax == some (.reg .r13) && w156.S0.reg .rcx == some flagS &&
    w156.S0.reg .rsi == some (.reg .rbp) && w156.S0.reg .rbp == some (.reg .rax) &&
    w156.S0.reg .rsp == some (.ptr 0 16) && w156.S0.reg .r8 == some (.load 0 16 8) &&
    w156.S0.reg .r12 == some (.bin .add .W64 (.reg .r12) (.lit 1)) &&
    w156.S0.reg .r15 == some (.bin .add .W64 (.lit 24) (.reg .r15)) && keeps w156.S0 [.rbx, .r14] &&
    loadSym w156.S0.mem 0 48 8 == .bin .add .W64 (.reg .r12) (.lit 1) && loadSym w156.S0.mem 1 0 8 == .reg .rax &&
    loadSym w156.S0.mem 1 8 8 == .lit 0 && writesWithin w156.S0 [(0, 48, 56), (1, 0, 16)] &&
    w156.S0.regions == [160, 16]) = true := by
  decide +kernel

/-- The pops. -/
def pops : List (Reg64 × Nat) := [(.rbx, 104), (.r12, 112), (.r13, 120), (.r14, 128), (.r15, 136), (.rbp, 144)]

/-- A return leaf: the pops, `runs` moved to `out`. -/
def retOk (S : SState) : Bool :=
  S.reg .rsp == some (.ptr 0 160) && popsOk S 0 pops && loadSym S.mem 1 0 8 == .load 0 32 8 &&
    loadSym S.mem 1 8 8 == .load 0 40 8 && loadSym S.mem 1 16 8 == .load 0 48 8 && writesWithin S [(1, 0, 24)] &&
    S.regions == [160, 24]

theorem w180_ok : (retOk w180.S1 && w180.S2.reg .rdi == some (.reg .rbx) && w180.S2.reg .rsp == some (.ptr 0 8) &&
    csOk w180.S2 && writesWithin w180.S2 [(0, 8, 16)] && w180.S2.regions == [160, 24] && retOk w185.S1) = true := by
  decide +kernel

end

end X86.Pilot.GrpOrd
