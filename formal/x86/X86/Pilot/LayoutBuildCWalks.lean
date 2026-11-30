module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Sym.Div
public import X86.Code.F.Layout_build
public meta import X86.Code.F.Layout_build
public meta import X86.Sym

/-!
# `cpu::layout::build`: the walks of a turn's counts (directive 347 to `__rust_alloc`)

Region 0 is the stack as in `LayoutBuildGenWalks` (frame offset `o` at `o + 8`). `wC5` from 347 to the counts' loop
(the table order's bytes at 104); the `DIV` at 359 from `ST` (`D359`); `wC6` from 360 (after the row
count's `DIV`), RSI the table's index, bounded by 6: the count stored at `264 + 8 RSI`, then back to 353 or on to 366;
`wC7` from 366, RBX the table, bounded by 6: the counts copied, the table's count checked against its height, the
width and `skip`'s length, `__rust_alloc(24 nT, 8)`.
-/

namespace X86.Pilot.LayoutBuildCWalks

open X86 X86.Sym X86.Code.F.Layout_build

@[expose] public section

def ST : SState := init [760] [(.rsp, .ptr 0 8)]
def S360 : SState := init [760] [(.rsp, .ptr 0 8)] [] [(.reg .rsi, 6)] []
def S366 : SState := init [760] [(.rsp, .ptr 0 8)] [] [(.reg .rbx, 6)] []
sym_walk wC5 := run code jumps [353] 347 ST
sym_walk wC6 := run code jumps [353, 366] 360 S360
sym_walk wC7 := run code jumps [393] 366 S366

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

theorem wC5_ok : (csOk wC5.S0 && keeps wC5.S0 [.rbx, .rdx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    wC5.S0.reg .rcx == some (.load 0 664 8) && wC5.S0.reg .rsi == some (.lit 0) &&
    wC5.S0.reg .rsp == some (.ptr 0 8) &&
    (List.range 4).all (fun i => findWrite 0 (112 + i) wC5.S0.mem == some (.load 0 140 4, i)) &&
    (List.range 2).all (fun i => findWrite 0 (116 + i) wC5.S0.mem == some (.un .trunc .W16 (.load 0 592 8), i)) &&
    writesWithin wC5.S0 [(0, 112, 118)] && wC5.S0.regions == [760]) = true := by
  decide +kernel

/-- The row count's `DIV` (359). -/
noncomputable def D359 : SState := (divState .W64 .rdi ST).getD ST

theorem v359_div : ((divState .W64 .rdi ST).isSome &&
    keeps D359 [.rbx, .rcx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    D359.reg .rax == some (.bin .udiv .W64 (.reg .rax) (.reg .rdi)) && D359.reg .rsp == some (.ptr 0 8) &&
    D359.mem == [] && D359.regions == [760]) = true := by
  decide +kernel

/-- The count's store: word `j` RAX when RSI is `j`. -/
def selW (j : Nat) : Sym := .ite (.cmp .eq .W64 (.reg .rsi) (.lit j)) (.reg .rax) (.load 0 (272 + 8 * j) 8)

/-- The stores' footprint. -/
def stOk (S : SState) : Bool :=
  (List.range 6).all (fun j => loadSym S.mem 0 (272 + 8 * j) 8 == selW j) && writesWithin S [(0, 272, 320)] &&
    S.regions == [760]

theorem wC6_ok : (keeps wC6.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14,
      .r15] && wC6.S0.reg .rsp == some (.ptr 0 8) && stOk wC6.S0 &&
    keeps wC6.S1 [.rax, .rbx, .rcx, .rdx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    wC6.S1.reg .rsp == some (.ptr 0 8) && wC6.S1.reg .rsi == some (.bin .add .W64 (.reg .rsi) (.lit 1)) &&
    wC6.S1.reg .r14 == some (.bin .merge .W8 (.reg .r14) (.un .trunc .W8 (.loadx 0 113 (.reg .rsi) 1))) &&
    stOk wC6.S1) = true := by
  decide +kernel

/-- The tasks' count `ceil(height / 4096)`, `skip`'s length. -/
def nTS : Sym := .bin .shr .W64 (.bin .add .W64 (.load 0 104 8) (.lit 4095)) (.lit 12)
def r14S : Sym := .ite (.not (.cmp .ult .W64 (.reg .r12) (.reg .rbp))) (.bin .sub .W64 (.reg .r12) (.reg .rbp))
  (.lit 0)

/-- The table's count, selected by RBX from the copy. -/
def selR : Sym := .ite (.cmp .eq .W64 (.reg .rbx) (.lit 0)) (.load 0 272 8)
  (.ite (.cmp .eq .W64 (.reg .rbx) (.lit 1)) (.load 0 280 8)
    (.ite (.cmp .eq .W64 (.reg .rbx) (.lit 2)) (.load 0 288 8)
      (.ite (.cmp .eq .W64 (.reg .rbx) (.lit 3)) (.load 0 296 8)
        (.ite (.cmp .eq .W64 (.reg .rbx) (.lit 4)) (.load 0 304 8) (.load 0 312 8)))))

theorem wC7_ok : (keeps wC7.S2 [.rbp, .r8, .r9, .r10, .r11, .r13, .r15] && wC7.S2.reg .rbx == some nTS &&
    wC7.S2.reg .rdi == some (.bin .add .W64 (.bin .mul .W64 nTS (.lit 8))
      (.bin .mul .W64 (.bin .mul .W64 nTS (.lit 8)) (.lit 2))) &&
    wC7.S2.reg .rsi == some (.lit 8) && wC7.S2.reg .rsp == some (.ptr 0 0) && wC7.S2.reg .r14 == some r14S &&
    loadSym wC7.S2.mem 0 0 8 == .retAddr && loadSym wC7.S2.mem 0 112 8 == selR &&
    loadSym wC7.S2.mem 0 88 8 == .bin .sub .W64 (.load 0 80 8) (.reg .rbp) &&
    loadSym wC7.S2.mem 0 440 8 == .bin .sub .W64 (.load 0 80 8) r14S &&
    writesWithin wC7.S2 [(0, 0, 8), (0, 88, 96), (0, 112, 120), (0, 440, 488)] && wC7.S2.regions == [760]) =
      true := by
  decide +kernel

end

end X86.Pilot.LayoutBuildCWalks
