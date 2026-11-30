module

public import X86.Spec.CallStep
public import X86.Code.F.Coord_83ad8409
public meta import X86.Code.F.Coord_83ad8409
public meta import X86.Sym

/-!
# `tables::C::coord`, the walks

Region 0 is the frame: 120 bytes from 112 below the return address (a callee's return address at 0, the `Vec`'s
capacity, pointer and length at 8, 16, 24, a callee's `Coord` at 32, the pushes at 64 to 104). The entry dispatches
through `.LJTI161_0` on `C`'s tag: one walk per tag (`wE*`), the tag known bytes of the `C` (region 1), the table's
entry a known word (region 2), the output (region 3). `S` allocates (back at 54, `wA`); its loop's head is 70, its
turn calls `coord` on element `j` into the frame at 32 (back at 76, `wC`), which copies it to the buffer (region 1)
and, at the end, writes the `Vec` to the output (region 2).
-/

namespace X86.Pilot.Coord

open X86.Sym X86.Code.F.Coord_83ad8409

@[expose] public section

def jtL : Label := ".LJTI.Coord_83ad8409.0"
def selfL : Label := "_RNvMNtCs6aX68PUoJQI_19stable_lean_vm_core6tablesNtB2_1C5coord"
def allocL : Label := "_RNvCseLJZi906U4A_7___rustc12___rust_alloc"

/-- The entry at tag `t`, the table's entry `l`. -/
def SE (t : Nat) (l : Label) : SState :=
  ((init [120, 24, 40, 32] [(.rsp, .ptr 0 112), (.rsi, .ptr 1 0), (.rdi, .ptr 3 0)] [(jtL, 2)]).withKnownBytes 1 0 4
    (.lit t)).withKnownBytes 2 (8 * t) 8 (.label l)
/-- Back from `__rust_alloc`: the output (region 1). -/
def SA : SState := (init [120, 32] [(.rsp, .ptr 0 8)]).withAlias (.reg .rbx) 1 0
def SL : SState := init [120] [(.rsp, .ptr 0 8)]
/-- Back from the recursive call: the buffer's element (region 1), the output (region 2). -/
def SC : SState := ((init [120, 32, 32] [(.rsp, .ptr 0 8)]).withAlias (.reg .r12) 1 0).withAlias (.reg .rbx) 2 0

sym_walk wE0 := run code ((11, 12) :: jumps) [] 0 (SE 0 ".LCoord_83ad8409_1")
sym_walk wE1 := run code ((11, 43) :: jumps) [] 0 (SE 1 ".LCoord_83ad8409_2")
sym_walk wE2 := run code ((11, 26) :: jumps) [] 0 (SE 2 ".LCoord_83ad8409_3")
sym_walk wE3 := run code ((11, 33) :: jumps) [] 0 (SE 3 ".LCoord_83ad8409_4")
sym_walk wE4 := run code ((11, 17) :: jumps) [70] 0 (SE 4 ".LCoord_83ad8409_5")
sym_walk wA := run code jumps [70] 54 SA
sym_walk wL := run code jumps [70] 70 SL
sym_walk wC := run code jumps [70] 76 SC

/-- The pushes. -/
def pushes : List (Reg64 × Nat) := [(.rbx, 64), (.r12, 72), (.r13, 80), (.r14, 88), (.r15, 96), (.rbp, 104)]

def pushOk (S : SState) : Bool :=
  (pushes.all fun q => loadSym S.mem 0 q.2 8 == .reg q.1) && loadSym S.mem 0 112 8 == .load 0 112 8

def keepL (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- A return from an entry walk with the output's tag `t`. -/
def retOk (S : SState) (t : Nat) : Bool :=
  S.reg .rsp == some (.ptr 0 120) && csOk S && loadSym S.mem 3 0 4 == .lit t &&
    writesWithin S [(0, 64, 112), (3, 0, 24)] && S.regions == [120, 24, 40, 32]

theorem wE0_ok : (retOk wE0.S0 0 && loadSym wE0.S0.mem 3 8 8 == .load 1 8 8) = true := by decide +kernel

theorem wE1_ok : (retOk wE1.S0 1 && loadSym wE1.S0.mem 3 8 8 == .bin .add .W64 (.load 1 8 8) (.reg .rdx)) = true := by
  decide +kernel

theorem wE2_ok : (retOk wE2.S0 2 && loadSym wE2.S0.mem 3 8 8 == .bin .add .W64 (.load 1 8 8) (.reg .rdx) &&
    loadSym wE2.S0.mem 3 4 4 == .load 1 4 4) = true := by decide +kernel

theorem wE3_ok : (retOk wE3.S0 3 && loadSym wE3.S0.mem 3 8 8 == .bin .add .W64 (.reg .rdx) (.load 1 8 8) &&
    loadSym wE3.S0.mem 3 16 8 == .bin .add .W64 (.load 1 16 8) (.reg .rdx) &&
    loadSym wE3.S0.mem 3 4 4 == .load 1 4 4) = true := by decide +kernel

/-- `S`: an empty `Vec` returned (`S0`), the impossible empty allocation with elements (`S1`), the call to
`__rust_alloc` (`S2`), the capacity overflow (`S3`). -/
theorem wE4_ok : (wE4.S0.reg .rsp == some (.ptr 0 120) && csOk wE4.S0 && loadSym wE4.S0.mem 3 0 4 == .lit 6 &&
    writesWithin wE4.S0 [(0, 8, 112), (3, 0, 32)] && wE4.S0.regions == [120, 24, 40, 32] &&
    loadSym wE4.S0.mem 3 8 8 == .lit 0 && loadSym wE4.S0.mem 3 16 8 == .lit 8 &&
    loadSym wE4.S0.mem 3 24 8 == .lit 0 &&
    wE4.S2.reg .rdi == some (.bin .shl .W64 (.load 1 16 8) (.lit 5)) && wE4.S2.reg .rsi == some (.lit 8) &&
    wE4.S2.reg .rbx == some (.ptr 3 0) && wE4.S2.reg .rbp == some (.load 1 16 8) &&
    wE4.S2.reg .r14 == some (.reg .rdx) && wE4.S2.reg .r15 == some (.load 1 8 8) &&
    wE4.S2.reg .rsp == some (.ptr 0 0) && pushOk wE4.S2 && writesWithin wE4.S2 [(0, 0, 112)] &&
    wE4.S2.regions == [120, 24, 40, 32]) = true := by decide +kernel

/-- Back from `__rust_alloc`: null (`S0`), the impossible return (`S1`), the loop's head (`S2`). -/
theorem wA_ok : (wA.S2.reg .r12 == some (.reg .rax) && wA.S2.reg .r13 == some (.lit 0) &&
    wA.S2.reg .rsp == some (.ptr 0 8) && keepL wA.S2 [.rbx, .rbp, .r14, .r15] &&
    loadSym wA.S2.mem 0 8 8 == .reg .rbp && loadSym wA.S2.mem 0 16 8 == .reg .rax &&
    loadSym wA.S2.mem 0 24 8 == .lit 0 && writesWithin wA.S2 [(0, 8, 32)] && wA.S2.regions == [120, 32]) = true := by
  decide +kernel

theorem wL_ok : (wL.S0.reg .rdx == some (.reg .r14) && wL.S0.reg .rsi == some (.reg .r15) &&
    wL.S0.reg .rdi == some (.ptr 0 32) && wL.S0.reg .rsp == some (.ptr 0 0) && csOk wL.S0 &&
    writesWithin wL.S0 [(0, 0, 8)] && wL.S0.regions == [120]) = true := by decide +kernel

/-- Back from the recursive call: the next head (`S0`), the return with the `Vec` (`S1`). -/
theorem wC_ok : (wC.S0.reg .r12 == some (.bin .add .W64 (.lit 32) (.reg .r12)) &&
    wC.S0.reg .r13 == some (.bin .add .W64 (.reg .r13) (.lit 1)) &&
    wC.S0.reg .r15 == some (.bin .add .W64 (.lit 24) (.reg .r15)) && wC.S0.reg .rsp == some (.ptr 0 8) &&
    keepL wC.S0 [.rbx, .rbp, .r14] &&
    ((List.range 4).all fun i => loadSym wC.S0.mem 1 (8 * i) 8 == .load 0 (32 + 8 * i) 8) &&
    writesWithin wC.S0 [(1, 0, 32)] && wC.S0.regions == [120, 32, 32] &&
    wC.S1.reg .rsp == some (.ptr 0 120) && popsOk wC.S1 0 pushes &&
    ((List.range 4).all fun i => loadSym wC.S1.mem 1 (8 * i) 8 == .load 0 (32 + 8 * i) 8) &&
    loadSym wC.S1.mem 2 0 4 == .lit 6 && loadSym wC.S1.mem 2 8 8 == .load 0 8 8 &&
    loadSym wC.S1.mem 2 16 8 == .load 0 16 8 && loadSym wC.S1.mem 2 24 8 == .reg .rbp &&
    writesWithin wC.S1 [(0, 24, 32), (1, 0, 32), (2, 0, 32)] && wC.S1.regions == [120, 32, 32]) = true := by
  decide +kernel

end

end X86.Pilot.Coord
