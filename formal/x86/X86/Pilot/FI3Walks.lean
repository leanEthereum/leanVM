module

public import X86.Spec.CallStep
public import X86.Code.F.From_iter_1798d114
public meta import X86.Code.F.From_iter_1798d114
public meta import X86.Sym

/-!
# `Vec<Coord>::from_iter` over `&[C]` by `coord`, the walks

Region 0 is the frame: 136 bytes from 128 below the return address (a callee's return address at 0, `out` at 16,
the `Vec`'s capacity, pointer and length at 24, 32, 40, a callee's `Coord` at 48, the pushes at 80 to 120). The entry
(`wE`) reads the iterator (region 1: the slice's start and end, the closure's pointer to `base`), traps when
`32 n > isize::MAX - 7`, returns the empty `Vec` (`out`, region 2) for `n = 0`, else calls `__rust_alloc` (back at 34,
`wA`, to the loop's head 52). A turn (`wL`) reads `base` (region 1) and calls `coord` on element `j` into the frame at
48 (back at 58, `wC`), which copies it to the buffer (region 1) and, after the last, writes the `Vec` to `out`.
-/

namespace X86.Pilot.FI3

open X86.Sym X86.Code.F.From_iter_1798d114

@[expose] public section

def coordL : Label := "_RNvMNtCs6aX68PUoJQI_19stable_lean_vm_core6tablesNtB2_1C5coord"
def allocL : Label := "_RNvCseLJZi906U4A_7___rustc12___rust_alloc"

/-- The entry: the frame, the iterator, `out`. -/
def SE : SState := init [136, 24, 24] [(.rsp, .ptr 0 128), (.rsi, .ptr 1 0), (.rdi, .ptr 2 0)]
/-- Back from `__rust_alloc`: the iterator (region 1, in R15), `out` (region 2, in RBX). -/
def SA : SState := ((init [136, 24, 24] [(.rsp, .ptr 0 8)]).withAlias (.reg .r15) 1 0).withAlias (.reg .rbx) 2 0
/-- The loop's head: `base`'s word (region 1, in RBX). -/
def SL : SState := (init [136, 8] [(.rsp, .ptr 0 8)]).withAlias (.reg .rbx) 1 0
/-- Back from `coord`: the buffer's element (region 1, in R12), `out` (region 2, at 16 in the frame). -/
def SC : SState :=
  ((init [136, 32, 24] [(.rsp, .ptr 0 8)]).withAlias (.reg .r12) 1 0).withAlias (.load 0 16 8) 2 0

sym_walk wE := run code jumps [52] 0 SE
sym_walk wA := run code jumps [52] 34 SA
sym_walk wL := run code jumps [52] 52 SL
sym_walk wC := run code jumps [52] 58 SC

/-- The slice's length in bytes, the element count `n` (`mulhi` by the inverse of 3, shifted by 4), `32 n`. -/
def lenS : Sym := .bin .sub .W64 (.load 1 8 8) (.load 1 0 8)
def nS : Sym := .bin .shr .W64 (.bin .mulhi .W64 (.lit 12297829382473034411) lenS) (.lit 4)
def s32 : Sym := .bin .shl .W64 nS (.lit 5)

/-- The overflow test (`len > isize::MAX - 7 - len / 3` or `32 n > isize::MAX - 7`), as the binary computes it. -/
def ovfC : SBool :=
  .cmp .eq .W8 (.bin .or .W8 (.bin .merge .W8 (.lit 9223372036854775800) (.ite (.and
    (.not (.cmp .ult .W64 s32 (.lit 9223372036854775800))) (.not (.cmp .eq .W64 s32 (.lit 9223372036854775800))))
    (.lit 1) (.lit 0))) (.bin .merge .W8 (.lit 13835058055282163688) (.ite (.and
    (.not (.cmp .ult .W64 lenS (.lit 13835058055282163688))) (.not (.cmp .eq .W64 lenS (.lit 13835058055282163688))))
    (.lit 1) (.lit 0)))) (.lit 0)

/-- `32 n`'s zero test, the slice's emptiness test. -/
def zC : SBool := .cmp .eq .W64 (.bin .and .W64 s32 s32) (.lit 0)
def eC : SBool := .cmp .eq .W64 (.load 1 0 8) (.load 1 8 8)

/-- The pushes. -/
def pushes : List (Reg64 × Nat) := [(.rbx, 80), (.r12, 88), (.r13, 96), (.r14, 104), (.r15, 112), (.rbp, 120)]

def pushOk (S : SState) : Bool :=
  (pushes.all fun q => loadSym S.mem 0 q.2 8 == .reg q.1) && loadSym S.mem 0 128 8 == .load 0 128 8

def keepL (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- The entry: the empty `Vec` returned (`S0`), the impossible head (`S1`), the call to `__rust_alloc` (`S2`), the
overflow (`S3`). -/
theorem wE_ok : (wE.S0.reg .rsp == some (.ptr 0 136) && csOk wE.S0 && loadSym wE.S0.mem 2 0 8 == .lit 0 &&
    loadSym wE.S0.mem 2 8 8 == .lit 8 && loadSym wE.S0.mem 2 16 8 == .lit 0 &&
    writesWithin wE.S0 [(0, 16, 128), (2, 0, 24)] && wE.S0.regions == [136, 24, 24] &&
    wE.S2.reg .rdi == some s32 && wE.S2.reg .rsi == some (.lit 8) && wE.S2.reg .rbx == some (.ptr 2 0) &&
    wE.S2.reg .r13 == some nS && wE.S2.reg .r14 == some (.load 1 0 8) && wE.S2.reg .rbp == some (.load 1 8 8) &&
    wE.S2.reg .r15 == some (.ptr 1 0) && wE.S2.reg .rsp == some (.ptr 0 0) && pushOk wE.S2 &&
    writesWithin wE.S2 [(0, 0, 128)] && wE.S2.regions == [136, 24, 24]) = true := by decide +kernel

/-- Back from `__rust_alloc`: null (`S0`), the impossible empty slice (`S1`), the loop's head (`S2`). -/
theorem wA_ok : (wA.S2.reg .r12 == some (.reg .rax) && wA.S2.reg .rbp == some (.lit 0) &&
    wA.S2.reg .rbx == some (.load 1 16 8) && wA.S2.reg .r15 == some (.ptr 0 48) &&
    wA.S2.reg .rsp == some (.ptr 0 8) && keepL wA.S2 [.r13, .r14] &&
    loadSym wA.S2.mem 0 16 8 == .reg .rbx && loadSym wA.S2.mem 0 24 8 == .reg .r13 &&
    loadSym wA.S2.mem 0 32 8 == .reg .rax && writesWithin wA.S2 [(0, 16, 48)] &&
    wA.S2.regions == [136, 24, 24]) = true := by decide +kernel

theorem wL_ok : (wL.S0.reg .rdx == some (.load 1 0 8) && wL.S0.reg .rsi == some (.reg .r14) &&
    wL.S0.reg .rdi == some (.reg .r15) && wL.S0.reg .rsp == some (.ptr 0 0) && csOk wL.S0 &&
    writesWithin wL.S0 [(0, 0, 8)] && wL.S0.regions == [136, 8]) = true := by decide +kernel

/-- Back from `coord`: the next head (`S0`), the return with the `Vec` (`S1`). -/
theorem wC_ok : (wC.S0.reg .r12 == some (.bin .add .W64 (.lit 32) (.reg .r12)) &&
    wC.S0.reg .rbp == some (.bin .add .W64 (.reg .rbp) (.lit 1)) &&
    wC.S0.reg .r14 == some (.bin .add .W64 (.lit 24) (.reg .r14)) && wC.S0.reg .rsp == some (.ptr 0 8) &&
    keepL wC.S0 [.rbx, .r13, .r15] &&
    ((List.range 4).all fun i => loadSym wC.S0.mem 1 (8 * i) 8 == .load 0 (48 + 8 * i) 8) &&
    writesWithin wC.S0 [(1, 0, 32)] && wC.S0.regions == [136, 32, 24] &&
    wC.S1.reg .rsp == some (.ptr 0 136) && popsOk wC.S1 0 pushes &&
    ((List.range 4).all fun i => loadSym wC.S1.mem 1 (8 * i) 8 == .load 0 (48 + 8 * i) 8) &&
    loadSym wC.S1.mem 2 0 8 == .load 0 24 8 && loadSym wC.S1.mem 2 8 8 == .load 0 32 8 &&
    loadSym wC.S1.mem 2 16 8 == .bin .add .W64 (.reg .rbp) (.lit 1) &&
    writesWithin wC.S1 [(0, 40, 48), (1, 0, 32), (2, 0, 24)] && wC.S1.regions == [136, 32, 24]) = true := by
  decide +kernel

end

end X86.Pilot.FI3
