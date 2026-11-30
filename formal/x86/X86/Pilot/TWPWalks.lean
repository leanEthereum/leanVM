module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Cfg.Tac2Kit
public import X86.Code.F.Table_write_pairs
public import X86.Code.F.New_call_6
public meta import X86.Code.F.Table_write_pairs
public meta import X86.Sym

/-!
# The walks of `keccak_gkr::table::write_pairs` (`Table_write_pairs`)

Region 0 is the stack, 352 bytes from 336 below the entry's RSP: the calls' return slot at 0, the capacity at 24, the
slots at 32, the accumulators from 40, the result's pointer at 112, `n` at 120, `blocks` at 128, the captures (the
summand, the source, `eq`) from 136, the chunks' view (`out`, 3200, `len`, `n`) from 168, the fold's closure at 200,
the task's closure at 216 (`&init`, `&n`, `&blocks`, `&fold`, the slots), the staged result from 256, the pushes from
288, the return address at 336 and `eq.len` at 344. `w0` the entry to `malloc(64 blocks)` or, for an empty `out`, the
join (45); `w38` after `malloc` to the join or the null trap; `w45` to `dispatch`; `w61` after it to the XOR loop's
head (78) or, for an empty `out`, the reduction (104); `w78` a turn over slot `R11` (region 0); `w104` the reduction
and the return.
-/

namespace X86.Pilot.TWPWalks

open X86 X86.Sym X86.Cfg X86.Code.F.Table_write_pairs

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- The task's label. -/
def taskL : Label := X86.Code.F.New_call_6.sym

def T0 : SState := init [352] [(.rsp, .ptr 0 336)]
def T8 : SState := init [352] [(.rsp, .ptr 0 8)]
def T78 : SState := (init [64, 352] [(.rsp, .ptr 1 8)]).withAlias (.reg .r11) 0 0
def T104 : SState :=
  (init [352, 32] [(.rsp, .ptr 0 8), (.rbx, .ptr 0 168), (.r15, .ptr 0 136), (.r14, .ptr 0 216)]).withAlias
    (.load 0 112 8) 1 0

sym_walk w0 := run code jumps [45, 78, 104] 0 T0
sym_walk w38 := run code jumps [45, 78, 104] 38 T8
sym_walk w45 := run code jumps [45, 78, 104] 45 T8
sym_walk w61 := run code jumps [45, 78, 104] 61 T8
sym_walk w78 := run code jumps [45, 78, 104] 78 T78
sym_walk w104 := run code jumps [45, 78, 104] 104 T104

/-- `(len + 3199) >> 7`, `n = ceil(len / 3200)` by a magic multiply, `blocks = min(n, 128)`, `64 blocks` in 32 bits. -/
def dS : Sym := .bin .shr .W64 (.bin .add .W64 (.reg .r8) (.lit 3199)) (.lit 7)
def nS : Sym := .bin .mulhi .W64 (.lit 737869762948382065) dS
def tS : Sym := .ite (.cmp .ult .W64 nS (.lit 128)) nS (.lit 128)
def szS : Sym := .bin .shl .W32 (.un .trunc .W32 tS) (.lit 6)

/-- The entry's stores: the result's pointer, `n`, `blocks`, the captures, the view, the fold's closure, the pushes. -/
def wsEnt : List (Nat × Sym) :=
  [(112, .reg .rdi), (120, nS), (128, tS), (136, .reg .rsi), (144, .reg .rdx), (152, .reg .r9), (160, .load 0 344 8),
    (168, .reg .rcx), (176, .lit 3200), (184, .reg .r8), (192, nS), (200, .ptr 0 168), (208, .ptr 0 136),
    (288, .reg .rbx), (296, .reg .r12), (304, .reg .r13), (312, .reg .r14), (320, .reg .r15), (328, .reg .rbp)]

/-- The entry's registers at both leaves. -/
def entRegs (S : SState) : Bool :=
  S.reg .rbp == some tS && S.reg .r12 == some szS && S.reg .r13 == some (.reg .r8) &&
    S.reg .rbx == some (.ptr 0 168) && S.reg .r15 == some (.ptr 0 136) && keeps S [.r14]

/-- `w0`: the empty `out` to the join (`S0`, RAX the dangling 16), else `malloc(64 blocks)` (`S1`). -/
theorem w0_ok : (entRegs w0.S0 && w0.S0.reg .rax == some (.lit 16) && w0.S0.reg .rsp == some (.ptr 0 8) &&
    symsAt w0.S0 0 352 ((24, .lit 0) :: wsEnt) && writesWithin w0.S0 [(0, 24, 32), (0, 112, 216), (0, 288, 336)] &&
    w0.S0.regions == [352] &&
    entRegs w0.S1 && w0.S1.reg .rdi == some szS && w0.S1.reg .rsp == some (.ptr 0 0) && symsAt w0.S1 0 352 wsEnt &&
    loadSym w0.S1.mem 0 0 8 == .retAddr && writesWithin w0.S1 [(0, 0, 8), (0, 112, 216), (0, 288, 336)] &&
    w0.S1.regions == [352]) = true := by
  decide +kernel

/-- `w38`: past the null trap (`S0`), the capacity stored, to the join (`S1`). -/
theorem w38_ok : (w38.S1.reg .rsp == some (.ptr 0 8) && keeps w38.S1 [.rax, .rbx, .rbp, .r12, .r13, .r14, .r15] &&
    symsAt w38.S1 0 352 [(24, .reg .rbp)] && writesWithin w38.S1 [(0, 24, 32)] && w38.S1.regions == [352]) = true := by
  decide +kernel

/-- `w45`: the task's closure, `dispatch(blocks, New_call_6, &closure)`. -/
theorem w45_ok : (w45.S0.reg .rdi == some (.reg .rbp) && w45.S0.reg .rsi == some (.un .trunc .W32 (.label taskL)) &&
    w45.S0.reg .rdx == some (.ptr 0 216) && w45.S0.reg .r14 == some (.ptr 0 216) &&
    w45.S0.reg .rsp == some (.ptr 0 0) && keeps w45.S0 [.rbx, .rbp, .r12, .r13, .r15] &&
    symsAt w45.S0 0 352 [(32, .reg .rax), (216, .ptr 0 23), (224, .ptr 0 120), (232, .ptr 0 128), (240, .ptr 0 200),
      (248, .reg .rax)] && loadSym w45.S0.mem 0 0 8 == .retAddr &&
    writesWithin w45.S0 [(0, 0, 8), (0, 32, 40), (0, 216, 256)] && w45.S0.regions == [352]) = true := by
  decide +kernel

/-- The accumulators zeroed. -/
def accZ : List (Nat × Sym) :=
  [(40, .lit 0), (48, .lit 0), (56, .lit 0), (64, .lit 0), (72, .lit 0), (80, .lit 0), (88, .lit 0), (96, .lit 0)]

/-- The registers `qs` zero. -/
def zeros (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.lit 0)

/-- `w61`: the empty `out` to the reduction (`S0`; `S1` frees a zero capacity, refuted), else the loop's head with
the accumulators zero (`S2`). -/
theorem w61_ok : (w61.S0.reg .rsp == some (.ptr 0 8) && keeps w61.S0 [.rbx, .rbp, .r12, .r13, .r14, .r15] &&
    symsAt w61.S0 0 352 accZ && writesWithin w61.S0 [(0, 40, 104)] && w61.S0.regions == [352] &&
    w61.S2.reg .rsp == some (.ptr 0 8) && keeps w61.S2 [.rbx, .rbp, .r13, .r14, .r15] &&
    w61.S2.reg .r11 == some (.load 0 32 8) && w61.S2.reg .r12 == some (.bin .add .W64 (.load 0 32 8) (.reg .r12)) &&
    zeros w61.S2 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10] &&
    writesWithin w61.S2 [(0, 40, 104)] && w61.S2.regions == [352]) = true := by
  decide +kernel

/-- The accumulators' registers, by word. -/
def accR : List (Reg64 × Nat) :=
  [(.rax, 0), (.rcx, 1), (.r10, 2), (.rdi, 3), (.r9, 4), (.rsi, 5), (.r8, 6), (.rdx, 7)]

def xS (q : Reg64) (w : Nat) : Sym := .bin .xor .W64 (.reg q) (.load 0 (8 * w) 8)

/-- Each accumulator's register XORed with its word of the slot. -/
def xorsOk (S : SState) : Bool := accR.all fun p => S.reg p.1 == some (xS p.1 p.2)

/-- `w78`: the slot XORed in; back to the head (`S0`); after the last slot the accumulators stored, then `free`
(`S2`; `S1`, a zero capacity, refuted). -/
theorem w78_ok : (xorsOk w78.S0 &&
    w78.S0.reg .r11 == some (.bin .add .W64 (.lit 64) (.reg .r11)) && w78.S0.reg .rsp == some (.ptr 1 8) &&
    keeps w78.S0 [.rbx, .rbp, .r12, .r13, .r14, .r15] && w78.S0.mem == [] &&
    w78.S2.reg .rdi == some (.load 1 32 8) && w78.S2.reg .rsp == some (.ptr 1 0) &&
    keeps w78.S2 [.rbx, .rbp, .r12, .r13, .r14, .r15] &&
    symsAt w78.S2 1 352 (accR.map fun p => (40 + 8 * p.2, xS p.1 p.2)) && loadSym w78.S2.mem 1 0 8 == .retAddr &&
    writesWithin w78.S2 [(1, 0, 8), (1, 40, 104)] && w78.S2.regions == [64, 352]) = true := by
  decide +kernel

/-- The pushes' slots. -/
def popL : List (Reg64 × Nat) := [(.rbx, 288), (.r12, 296), (.r13, 304), (.r14, 312), (.r15, 320), (.rbp, 328)]

/-- `hi ^ spill` and the reduction of `hi:lo`, as the binary computes them (`ReduceMap.redS`). -/
def vS (hi : Sym) : Sym :=
  .bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 hi (.lit 60)) hi)
    (.bin .xor .W64 (.bin .shr .W64 hi (.lit 61)) (.bin .shr .W64 hi (.lit 63)))
def redS (lo hi : Sym) : Sym :=
  .bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shl .W64 (vS hi) (.lit 4)) (.bin .mul .W64 (vS hi) (.lit 8)))
    (vS hi)) (.bin .xor .W64 (.bin .add .W64 (vS hi) (vS hi)) lo)

/-- The four result words, reduced. -/
def redsOk (S : SState) : Bool :=
  [0, 1, 2, 3].all fun j => loadSym S.mem 1 (8 * j) 8 == redS (.load 0 (40 + 16 * j) 8) (.load 0 (48 + 16 * j) 8)

/-- The flag test of the first inner turn's exit. -/
def flagC : SBool :=
  (SBool.cmp .eq .W8 (.bin .and .W8 (.un .trunc .W32 (.bin .merge .W8 (.reg .r10) (.lit 1))) (.lit 1)) (.lit 0)).not

/-- `w104`: the four words reduced into the result, the pops, the return (`S0`); `S1` exits the first inner turn,
refuted by `flagC`. -/
theorem w104_ok : (w104.S0.reg .rsp == some (.ptr 0 344) && popsOk w104.S0 0 popL &&
    redsOk w104.S0 &&
    writesWithin w104.S0 [(1, 0, 32), (0, 136, 144), (0, 168, 176), (0, 216, 288)] &&
    w104.S0.regions == [352, 32]) = true := by
  decide +kernel

end

end X86.Pilot.TWPWalks
