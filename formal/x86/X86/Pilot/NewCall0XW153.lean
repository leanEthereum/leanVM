module

public import X86.Pilot.NewCall0WBase
public import X86.Pilot.NewCall0XW1367
public meta import X86.Code.F.New_call
public meta import X86.Sym
public meta import X86.Pilot.NewCall0XW1367

/-!
# `New_call`'s index loop (153 to 199)

Cuts at 160 and 174 (one call per walk). `w153`: to 160 (the index vector with room) or `grow_one` on it (back at
158). `w158`: its header reloaded, to 160. `w160a..d` (shift `s` = 0..3, region 1 the index vector's block): the
entry `index >> 8 s` stored, the length `s + 1`, `g_pow` of its low byte (back at 168). `w168`: to 174 (the windows
vector with room) or `grow_one` on it (back at 174). `w174a..d` (region 1 the windows vector's block, aliased to its
header's pointer): the power stored, the length `s + 1`; then 153, or for `s = 3` the empty hints' header and
`Hints::push` of `lx_index` (back at 199).
-/

namespace X86.Pilot.NewCall0XW153

open X86.Sym X86.Code.F.New_call X86.Pilot.NewCall0WBase

@[expose] public section

/-- The cuts. -/
def cuts : List Nat := 160 :: 174 :: NewCall0XW1367.cuts

def I153 : SState := (init [3392] [(.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w153 := run code jumps cuts 153 I153

theorem w153_ok : (w153.S0.mem == [] && w153.S0.reg .rsp == some (.ptr 0 16) &&
    keeps w153.S0 [.rbx, .rbp, .r12, .r13, .r14, .r15] && w153.S0.regions == [3392] &&
    keeps w153.S1 [.rbx, .rbp, .r12, .r13, .r14, .r15] && w153.S1.reg .rdi == some (.ptr 0 864) &&
    w153.S1.reg .rsp == some (.ptr 0 8) && loadSym w153.S1.mem 0 8 8 == .retAddr &&
    writesWithin w153.S1 [(0, 8, 16)] && w153.S1.regions == [3392]) = true := by
  decide +kernel

sym_walk w158 := run code jumps cuts 158 I153

theorem w158_ok : (w158.S0.mem == [] && w158.S0.reg .rsp == some (.ptr 0 16) &&
    keeps w158.S0 [.rbx, .rbp, .r12, .r15] && w158.S0.reg .r13 == some (.load 0 864 8) &&
    w158.S0.reg .r14 == some (.load 0 872 8) && w158.S0.regions == [3392]) = true := by
  decide +kernel

/-- From 160 at shift `s`: region 1 the index vector's first `s + 1` entries. -/
def I160 (s : Nat) : SState :=
  (init [3392, 16 * (s + 1)] [(.r12, .lit (8 * s)), (.r14, .ptr 1 0), (.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w160a := run code jumps cuts 160 (I160 0)
sym_walk w160b := run code jumps cuts 160 (I160 1)
sym_walk w160c := run code jumps cuts 160 (I160 2)
sym_walk w160d := run code jumps cuts 160 (I160 3)

/-- The walk from 160 at shift `s`: the entry, the length, `g_pow`'s argument. -/
def ok160 (S : SState) (s : Nat) : Bool :=
  keeps S [.rbx, .rbp, .r13] && S.reg .r12 == some (.lit (8 * s)) && S.reg .r14 == some (.ptr 1 0) &&
    S.reg .r15 == some (.bin .add .W64 (.reg .r15) (.lit 1)) &&
    S.reg .rdi == some (.un (.zext .W8) .W32 (.bin .shr .W64 (.reg .rbp) (.lit (8 * s)))) &&
    S.reg .rsp == some (.ptr 0 8) && loadSym S.mem 0 8 8 == .retAddr &&
    loadSym S.mem 0 880 8 == .bin .add .W64 (.reg .r15) (.lit 1) &&
    loadSym S.mem 1 (16 * s) 8 == .bin .shr .W64 (.reg .rbp) (.lit (8 * s)) &&
    loadSym S.mem 1 (16 * s + 8) 8 == .lit 0 &&
    writesWithin S [(0, 8, 16), (0, 880, 888), (1, 16 * s, 16 * s + 16)] && S.regions == [3392, 16 * (s + 1)]

theorem w160a_ok : ok160 w160a.S0 0 = true := by decide +kernel
theorem w160b_ok : ok160 w160b.S0 1 = true := by decide +kernel
theorem w160c_ok : ok160 w160c.S0 2 = true := by decide +kernel
theorem w160d_ok : ok160 w160d.S0 3 = true := by decide +kernel

sym_walk w168 := run code jumps cuts 168 I153

theorem w168_ok : (w168.S0.mem == [] && w168.S0.reg .rsp == some (.ptr 0 16) &&
    keeps w168.S0 [.rax, .r12, .r13, .r14, .r15] && w168.S0.reg .rbx == some (.reg .rax) &&
    w168.S0.reg .rbp == some (.load 0 856 8) && w168.S0.regions == [3392] &&
    keeps w168.S1 [.rax, .r12, .r13, .r14, .r15] && w168.S1.reg .rbx == some (.reg .rax) &&
    w168.S1.reg .rbp == some (.load 0 856 8) && w168.S1.reg .rdi == some (.ptr 0 840) &&
    w168.S1.reg .rsp == some (.ptr 0 8) && loadSym w168.S1.mem 0 8 8 == .retAddr &&
    writesWithin w168.S1 [(0, 8, 16)] && w168.S1.regions == [3392]) = true := by
  decide +kernel

/-- From 174 at shift `s`: region 1 the windows vector's first `s + 1` entries, its base the header's pointer. -/
def I174 (s : Nat) : SState :=
  ((init [3392, 16 * (s + 1)] [(.rbp, .lit s), (.r15, .lit (s + 1)), (.r12, .lit (8 * s)),
    (.rsp, .ptr 0 16)]).withAlias (.load 0 848 8) 1 0).withAlign 0 4

sym_walk w174a := run code jumps cuts 174 (I174 0)
sym_walk w174b := run code jumps cuts 174 (I174 1)
sym_walk w174c := run code jumps cuts 174 (I174 2)
sym_walk w174d := run code jumps cuts 174 (I174 3)

/-- The walk from 174 at shift `s < 3`: the power and the length stored, back at 153. -/
def ok174 (S : SState) (s : Nat) : Bool :=
  keeps S [.rbx, .r13, .r14] && S.reg .rbp == some (.load 0 40 8) && S.reg .r12 == some (.lit (8 * (s + 1))) &&
    S.reg .r15 == some (.lit (s + 1)) && S.reg .rsp == some (.ptr 0 16) &&
    loadSym S.mem 0 856 8 == .lit (s + 1) && loadSym S.mem 1 (16 * s) 8 == .reg .rbx &&
    loadSym S.mem 1 (16 * s + 8) 8 == .lit 0 &&
    writesWithin S [(0, 856, 864), (1, 16 * s, 16 * s + 16)] && S.regions == [3392, 16 * (s + 1)]

theorem w174a_ok : ok174 w174a.S0 0 = true := by decide +kernel
theorem w174b_ok : ok174 w174b.S0 1 = true := by decide +kernel
theorem w174c_ok : ok174 w174c.S0 2 = true := by decide +kernel

/-- The last: the power and the length stored, the empty hints' header, `Hints::push(lx_index)`'s arguments. -/
theorem w174d_ok : (w174d.S0.reg .rbx == some (.ptr 0 192) && w174d.S0.reg .rcx == some (.ptr 0 864) &&
    w174d.S0.reg .rdx == some (.lit 8) &&
    w174d.S0.reg .rsi == some (.un .trunc .W32 (.label ".Lanon.d09385c813c708e36c6709a273464e33.15")) &&
    w174d.S0.reg .rdi == some (.ptr 0 192) && w174d.S0.reg .rbp == some (.load 0 40 8) &&
    w174d.S0.reg .rsp == some (.ptr 0 8) && w174d.S0.reg .r14 == some (.load 0 32 8) &&
    w174d.S0.reg .r13 == some (.bin .add .W64 (.load 0 32 8) (.lit 32)) &&
    w174d.S0.reg .r15 == some (.bin .add .W64 (.load 0 32 8) (.lit 16)) &&
    loadSym w174d.S0.mem 0 8 8 == .retAddr && loadSym w174d.S0.mem 0 192 8 == .lit 0 &&
    loadSym w174d.S0.mem 0 200 8 == .lit 8 && loadSym w174d.S0.mem 0 208 8 == .lit 0 &&
    loadSym w174d.S0.mem 0 856 8 == .lit 4 && loadSym w174d.S0.mem 1 48 8 == .reg .rbx &&
    loadSym w174d.S0.mem 1 56 8 == .lit 0 &&
    writesWithin w174d.S0 [(0, 8, 16), (0, 192, 216), (0, 856, 864), (1, 48, 64)] &&
    w174d.S0.regions == [3392, 64]) = true := by
  decide +kernel

end

end X86.Pilot.NewCall0XW153
