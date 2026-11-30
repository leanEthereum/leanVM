module

public import X86.Spec.Kit
public import X86.Cfg.Tac2Kit
public import X86.Code.F.Whir_derive_config_72b21fcd
public meta import X86.Code.F.Whir_derive_config_72b21fcd
public meta import X86.Sym

/-!
# The walks of `verifier::whir::derive_config`

From walkgen's draft, recut at the table's read (36) and the loop's joins: the head (68), after the rates' push
(84), after the folds' (91). Region 0 is the stack: 208 bytes up to the return address's end (its base `B`, the
entry's RSP less 200).
-/

namespace X86.Pilot.WdcWalks

open X86.Sym X86.Cfg X86.Code.F.Whir_derive_config_72b21fcd

@[expose] public section

/-- The entry: `out` (region 1). -/
def SE : SState := ((init [208, 16] [(.rsp, .ptr 0 200)]).withAlign 0 4).withAlias (.reg .rdi) 1 0
/-- The table's entry read (directive 36): RAX the row, RCX `log_n - 16` (region 1, the entry). -/
def ST : SState := ((init [208, 16] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.bin .add .W64 (.reg .rax)
  (.bin .shl .W64 (.reg .rcx) (.lit 4))) 1 0
/-- Back from a `malloc`: its block (region 1). -/
def SM : SState := ((init [208, 8] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .rax) 1 0
/-- The head: `rates[len - 1]` (region 1), `folds[len - 1]` (region 2), RAX `len + 1`. -/
def SH : SState := (((init [208, 8, 8] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.bin .add .W64 (.reg .r12)
  (.bin .mul .W64 (.reg .rax) (.lit 8))) 1 16).withAlias (.bin .add .W64 (.reg .r15) (.bin .mul .W64 (.reg .rax)
  (.lit 8))) 2 16
/-- Back from the rates' `grow_one`. -/
def SG : SState := (init [208] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- The rates' push: `rates[len]` (region 1), R13 `len + 1`. -/
def SP : SState := ((init [208, 8] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.bin .add .W64 (.reg .r12)
  (.bin .mul .W64 (.reg .r13) (.lit 8))) 1 8
/-- The folds' push: `folds[len]` (region 1), `out` (region 2). -/
def SQ : SState := (((init [208, 8, 64] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.bin .add .W64 (.load 0 24 8)
  (.bin .mul .W64 (.reg .r13) (.lit 8))) 1 8).withAlias (.load 0 40 8) 2 0
/-- Back from the first `free`, from the second. -/
def SF : SState := (init [208] [(.rsp, .ptr 0 16)]).withAlign 0 4

/-- The cuts. -/
def cuts : List Nat := [36, 68, 84, 91]

sym_walk wE := run code jumps cuts 0 SE
sym_walk wT := run code jumps cuts 36 ST
sym_walk wA := run code jumps cuts 44 SM
sym_walk wB := run code jumps cuts 55 SM
sym_walk wH := run code jumps cuts 68 SH
sym_walk wG := run code jumps cuts 82 SG
sym_walk wP := run code jumps cuts 84 SP
sym_walk wQ := run code jumps cuts 91 SQ
sym_walk wF1 := run code jumps cuts 137 SF
sym_walk wF2 := run code jumps cuts 142 SF

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- The table's row: `240 rate + T - 240`. -/
def rowS : Sym := .bin .add .W64 (.bin .mul .W64 (.reg .rdx) (.lit 240)) (.bin .sub .W64 (.label
  ".Lanon.d44e4f291256") (.lit 240))

/-- The pushes. -/
def savesS : List (Nat × Sym) :=
  [(152, .reg .rbx), (160, .reg .r12), (168, .reg .r13), (176, .reg .r14), (184, .reg .r15), (192, .reg .rbp)]

/-- An `Err(WhirShape)` return. -/
def errOk (S : SState) : Bool := csOk S && S.reg .rsp == some (.ptr 0 208) &&
  loadSym S.mem 1 0 8 == .lit 18446744073709551615 && loadSym S.mem 1 8 8 == .lit 16 &&
  writesWithin S [(0, 152, 200), (1, 0, 16)] && S.regions == [208, 16]

theorem wE_ok : (errOk wE.S0 && errOk wE.S1 && errOk wE.S3 && wE.S2.reg .rbx == some (.reg .rdi) &&
    wE.S2.reg .rcx == some (.bin .add .W64 (.reg .rsi) (.lit 18446744073709551600)) && wE.S2.reg .rax == some rowS &&
    wE.S2.reg .rsp == some (.ptr 0 16) && wE.S2.reg .r13 == some (.reg .rdx) && wE.S2.reg .r14 == some (.reg .rsi) &&
    keeps wE.S2 [.rbp, .r12, .r15] && symsAt wE.S2 0 208 savesS && writesWithin wE.S2 [(0, 152, 200)] &&
    wE.S2.regions == [208, 16]) = true := by
  decide +kernel

theorem wT_ok : (wT.S0.reg .rax == some (.load 1 8 8) && wT.S0.reg .rdx == some (.load 1 0 8) &&
    wT.S0.reg .rdi == some (.lit 8) && wT.S0.reg .rsp == some (.ptr 0 8) &&
    keeps wT.S0 [.rbx, .rbp, .r12, .r13, .r14, .r15] && symsAt wT.S0 0 208 [(72, .load 1 0 8), (80, .load 1 8 8)] &&
    loadSym wT.S0.mem 0 8 8 == .retAddr && writesWithin wT.S0 [(0, 8, 16), (0, 72, 88)] &&
    wT.S0.regions == [208, 16]) = true := by
  decide +kernel

theorem wA_ok : (wA.S1.reg .rdi == some (.lit 8) && wA.S1.reg .rbp == some (.lit 1) &&
    wA.S1.reg .rsp == some (.ptr 0 8) && wA.S1.reg .r15 == some (.reg .rax) && keeps wA.S1 [.rbx, .r12, .r13, .r14] &&
    symsAt wA.S1 0 208 [(16, .lit 1), (24, .reg .rax), (32, .lit 1), (40, .reg .rbx)] &&
    loadSym wA.S1.mem 1 0 8 == .lit 6 && loadSym wA.S1.mem 0 8 8 == .retAddr &&
    writesWithin wA.S1 [(0, 8, 48), (1, 0, 8)] && wA.S1.regions == [208, 8]) = true := by
  decide +kernel

/-- `!((log_n - 12) >> 2)`. -/
def nxS : Sym := .un .not .W64 (.bin .shr .W64 (.bin .add .W64 (.lit 18446744073709551604) (.reg .r14)) (.lit 2))

theorem wB_ok : (wB.S1.reg .rax == some (.lit 2) && wB.S1.reg .rsp == some (.ptr 0 16) &&
    wB.S1.reg .r12 == some (.reg .rax) && keeps wB.S1 [.rbx, .rbp, .r13, .r15] &&
    symsAt wB.S1 0 208 [(48, .reg .rbp), (56, .reg .rax), (64, .reg .rbp), (88, nxS)] &&
    loadSym wB.S1.mem 1 0 8 == .reg .r13 && writesWithin wB.S1 [(0, 48, 72), (0, 88, 96), (1, 0, 8)] &&
    wB.S1.regions == [208, 8]) = true := by
  decide +kernel

end

end X86.Pilot.WdcWalks
