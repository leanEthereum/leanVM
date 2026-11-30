module

public import X86.Spec.CallStep
public import X86.Code.F.Add_cbd8d89a
public meta import X86.Code.F.Add_cbd8d89a
public meta import X86.Sym

/-!
# `leaf::Formula::add`, the walks

Region 0 is the frame: 224 bytes from 216 below the return address (a word below the callee's return slot at 8, the
locals from 16, the pushes at 168 to 208, the return address at 216), 16-byte aligned. The entry dispatches through
`.LJTI.Add_cbd8d89a.0` on the `Coord`'s tag: one walk per tag (`wE*`), the tag known bytes of the `Coord` (region 1), the table's
entry a known word (region 2). `Const` multiplies and calls `try_map` (back at 41, `wK` adds into the constant, region
1). The term arms call `g_pow` (back at 80, `wG`), multiply and call `try_map` (back at 105). `wP` (the vector's
header region 1, its last element region 2) and `wPz` (an empty vector) test the merge, which `wM` (at 126, the last
element region 1) applies; `wN` (at 129) tests the capacity and calls `grow_one` (back at 134, `wA`); `wS` (at 135, the
new slot region 2) stores the term. `Sum`'s loop head is 164 (`wL`, the recursive call, back at 175, `wC`).
-/

namespace X86.Pilot.FmAdd

open X86.Sym X86.Code.F.Add_cbd8d89a

@[expose] public section

def jtL : Label := ".LJTI.Add_cbd8d89a.0"
def selfL : Label := "_RNvMs0_NtCs6aX68PUoJQI_19stable_lean_vm_core4leafNtB5_7Formula3add"
def gpowL : Label := "_RNvNtCsfbRHrTo4UN0_17stable_primitives5field5g_pow"

/-- `.LJTI.Add_cbd8d89a.0`'s entries, and the directive each starts at. -/
def jtLab : Nat → Label
  | 0 => ".LAdd_cbd8d89a_1" | 1 => ".LAdd_cbd8d89a_7" | 2 => ".LAdd_cbd8d89a_5" | 3 => ".LAdd_cbd8d89a_6" | 4 => ".LAdd_cbd8d89a_4" | 5 => ".LAdd_cbd8d89a_8"
  | _ => ".LAdd_cbd8d89a_22"
def jtDir : Nat → Nat
  | 0 => 15 | 1 => 67 | 2 => 52 | 3 => 57 | 4 => 46 | 5 => 70 | _ => 154

/-- The entry at tag `t`. -/
def SE (t : Nat) : SState :=
  (((init [224, 32, 56] [(.rsp, .ptr 0 216), (.rdi, .ptr 1 0)] [(jtL, 2)]).withKnownBytes 1 0 4
    (.lit t)).withKnownBytes 2 (8 * t) 8 (.label (jtLab t))).withAlign 0 4
/-- Back from `Const`'s `try_map`: the product at RBX (frame 64), the constant (region 1). -/
def SK : SState := ((init [224, 16] [(.rsp, .ptr 0 16)]).withAlias (.reg .rbx) 0 64).withAlias (.reg .r13) 1 0
def SG : SState := (init [224] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- The vector's next slot and last element, as the binary forms them. -/
def slotS : Sym := .bin .add .W64 (.load 1 8 8)
  (.bin .mul .W64 (.bin .add .W64 (.load 1 16 8) (.bin .mul .W64 (.load 1 16 8) (.lit 4))) (.lit 8))
def lastS : Sym := .bin .add .W64 slotS (.lit 18446744073709551576)
/-- Back from the term's `try_map`, a nonempty vector: the header (region 1), the last element (region 2). -/
def SP : SState := ((((init [224, 24, 40] [(.rsp, .ptr 0 16)]).withAlias (.reg .r15) 0 64).withAlias (.reg .rbx) 1
  0).withAlias lastS 2 0).withAlias slotS 2 40
/-- An empty vector. -/
def SPz : SState := (((init [224, 24] [(.rsp, .ptr 0 16)]).withAlias (.reg .r15) 0 64).withAlias (.reg .rbx) 1
  0).withKnownBytes 1 16 8 (.lit 0)
/-- The merge: the last element (region 1). -/
def SM : SState := (init [224, 40] [(.rsp, .ptr 0 16)]).withAlias (.reg .rcx) 1 0
def SN : SState := (init [224, 24] [(.rsp, .ptr 0 16)]).withAlias (.reg .rbx) 1 0
/-- The store: the slot (region 2). -/
def SS : SState := ((init [224, 24, 40] [(.rsp, .ptr 0 16)]).withAlias (.reg .rbx) 1 0).withAlias
  (.bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .r13) (.lit 8))) 2 0
def SL : SState := init [224] [(.rsp, .ptr 0 16)]

sym_walk wE0 := run code ((14, jtDir 0) :: jumps) [] 0 (SE 0)
sym_walk wE1 := run code ((14, jtDir 1) :: jumps) [] 0 (SE 1)
sym_walk wE2 := run code ((14, jtDir 2) :: jumps) [] 0 (SE 2)
sym_walk wE3 := run code ((14, jtDir 3) :: jumps) [] 0 (SE 3)
sym_walk wE4 := run code ((14, jtDir 4) :: jumps) [] 0 (SE 4)
sym_walk wE5 := run code ((14, jtDir 5) :: jumps) [] 0 (SE 5)
sym_walk wE6 := run code ((14, jtDir 6) :: jumps) [164] 0 (SE 6)
sym_walk wK := run code jumps [] 41 SK
sym_walk wG := run code jumps [] 80 SG
sym_walk wP := run code jumps [126, 129] 105 SP
sym_walk wPz := run code jumps [126, 129] 105 SPz
sym_walk wM := run code jumps [] 126 SM
sym_walk wN := run code jumps [135] 129 SN
sym_walk wA := run code jumps [135] 134 SN
sym_walk wS := run code jumps [] 135 SS
sym_walk wL := run code jumps [164] 164 SL
sym_walk wC := run code jumps [164] 175 SL

/-- The pushes. -/
def pushes : List (Reg64 × Nat) := [(.rbx, 168), (.r12, 176), (.r13, 184), (.r14, 192), (.r15, 200), (.rbp, 208)]

def pushOk (S : SState) : Bool :=
  (pushes.all fun q => loadSym S.mem 0 q.2 8 == .reg q.1) && loadSym S.mem 0 216 8 == .load 0 216 8

def keepL (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- `vpclmulqdq $0` of a limb and the low word of a pair, lane `k` of the 128-bit product. -/
def clS (a b b' : Sym) (k : Nat) : Sym :=
  .vlane (.un .low .W128 (.bin (.clmul 0) .W128 (.lanes4 a (.lit 0) (.lit 0) (.lit 0))
    (.lanes4 b b' (.lit 0) (.lit 0)))) k

/-- `try_map`'s input at frame offset `o`: both limbs' products by `(b, b')`'s low word. -/
def prodsAt (S : SState) (o : Nat) (lo hi b b' : Sym) : Bool :=
  loadSym S.mem 0 o 8 == clS lo b b' 0 && loadSym S.mem 0 (o + 8) 8 == clS lo b b' 1 &&
    loadSym S.mem 0 (o + 16) 8 == clS hi b b' 0 && loadSym S.mem 0 (o + 24) 8 == clS hi b b' 1

/-- At `try_map`'s call: output at frame 64, input at `o`, the return slot written. -/
def tmOk (S : SState) (o : Nat) : Bool :=
  S.reg .rdi == some (.ptr 0 64) && S.reg .rsi == some (.ptr 0 o) && S.reg .rsp == some (.ptr 0 8)

/-- `Const`: the call to `try_map` (`S0`), the loop's spurious exit (`S1`). -/
theorem wE0_ok : (tmOk wE0.S0 96 && prodsAt wE0.S0 96 (.reg .rsi) (.reg .rdx) (.load 1 8 8) (.load 1 16 8) &&
    wE0.S0.reg .rbx == some (.ptr 0 64) && wE0.S0.reg .r13 == some (.reg .r9) && pushOk wE0.S0 &&
    writesWithin wE0.S0 [(0, 8, 216)] && wE0.S0.regions == [224, 32, 56]) = true := by decide +kernel

/-- A term arm at its call to `g_pow`: the exponent, the term's words (`i` in R14, the merge flag at 24, the kind at
32), the arguments kept. -/
def kOk (S : SState) (e i : Sym) (flag kind : Nat) : Bool :=
  S.reg .rdi == some e && S.reg .r14 == some i && S.reg .r12 == some (.reg .rsi) && S.reg .r15 == some (.reg .rdx) &&
    S.reg .r13 == some (.reg .r9) && S.reg .rbx == some (.reg .r8) && S.reg .rsp == some (.ptr 0 8) &&
    loadSym S.mem 0 24 8 == .lit flag && loadSym S.mem 0 32 8 == .lit kind && pushOk S &&
    writesWithin S [(0, 8, 216)] && S.regions == [224, 32, 56]

theorem wE1_ok : kOk wE1.S0 (.lit 0) (.load 1 8 8) 0 0 = true := by decide +kernel
theorem wE2_ok : kOk wE2.S0 (.load 1 4 4) (.load 1 8 8) 0 0 = true := by decide +kernel
theorem wE3_ok : (kOk wE3.S0 (.load 1 4 4) (.load 1 8 8) 1 1 && loadSym wE3.S0.mem 0 40 8 == .load 1 16 8) = true := by
  decide +kernel
theorem wE4_ok : kOk wE4.S0 (.lit 0) (.reg .rcx) 0 2 = true := by decide +kernel
theorem wE5_ok : kOk wE5.S0 (.lit 0) (.bin .add .W64 (.load 1 8 8) (.reg .rcx)) 0 0 = true := by decide +kernel

/-- `Sum`: the empty sum's return (`S0`), the loop's head (`S1`). -/
theorem wE6_ok : (wE6.S0.reg .rsp == some (.ptr 0 224) && csOk wE6.S0 &&
    writesWithin wE6.S0 [(0, 168, 216)] && wE6.S0.regions == [224, 32, 56] &&
    wE6.S1.reg .rbp == some (.bin .shl .W64 (.load 1 24 8) (.lit 5)) && wE6.S1.reg .rdi == some (.load 1 16 8) &&
    wE6.S1.reg .rax == some (.reg .rdx) && wE6.S1.reg .rcx == some (.reg .rsi) && wE6.S1.reg .r9 == some (.reg .r9) &&
    wE6.S1.reg .r15 == some (.reg .rcx) && wE6.S1.reg .rbx == some (.reg .r8) && wE6.S1.reg .rsp == some (.ptr 0 16) &&
    pushOk wE6.S1 && writesWithin wE6.S1 [(0, 168, 216)] && wE6.S1.regions == [224, 32, 56]) = true := by
  decide +kernel

/-- Back from `Const`'s `try_map`: the constant gains the product, the return. -/
theorem wK_ok : (wK.S0.reg .rsp == some (.ptr 0 224) && popsOk wK.S0 0 pushes &&
    loadSym wK.S0.mem 1 0 8 == .bin .xor .W64 (.load 1 0 8) (.load 0 64 8) &&
    loadSym wK.S0.mem 1 8 8 == .bin .xor .W64 (.load 1 8 8) (.load 0 72 8) &&
    writesWithin wK.S0 [(1, 0, 16)] && wK.S0.regions == [224, 16]) = true := by decide +kernel

/-- Back from `g_pow`: the call to `try_map` (`S0`; `S1` the spurious exit). -/
theorem wG_ok : (tmOk wG.S0 128 && prodsAt wG.S0 128 (.reg .r12) (.reg .r15) (.reg .rax) (.lit 0) &&
    keepL wG.S0 [.rbx, .rbp, .r12, .r13, .r14] && wG.S0.reg .r15 == some (.ptr 0 64) &&
    loadSym wG.S0.mem 0 24 8 == .load 0 24 8 && loadSym wG.S0.mem 0 32 8 == .load 0 32 8 &&
    loadSym wG.S0.mem 0 40 8 == .load 0 40 8 && writesWithin wG.S0 [(0, 8, 160)] &&
    wG.S0.regions == [224]) = true := by decide +kernel

/-- `5 len`, as the binary forms it. -/
def len5S : Sym := .bin .add .W64 (.load 1 16 8) (.bin .mul .W64 (.load 1 16 8) (.lit 4))
/-- RCX at the merge: the last element's address, or the length when it is zero. -/
def rcxS : Sym := .ite (.cmp .eq .W64 (.bin .and .W64 (.load 1 16 8) (.load 1 16 8)) (.lit 0)) (.load 1 16 8) lastS

/-- At the capacity test: the length in RBP, `5 len` in R13, the weight's limbs in R12 and R15, the block in RAX. -/
def pOk (S : SState) (len len5 : Sym) : Bool :=
  S.reg .rbp == some len && S.reg .r13 == some len5 && S.reg .r12 == some (.load 0 64 8) &&
    S.reg .r15 == some (.load 0 72 8) && S.reg .rax == some (.load 1 8 8) && keepL S [.rbx, .r14] &&
    S.reg .rsp == some (.ptr 0 16) && S.mem == []

/-- The merge test, a nonempty vector: four ways to the capacity test, the merge at 126 (`S3`). -/
theorem wP_ok : (([wP.S0, wP.S1, wP.S2, wP.S3].all fun S => pOk S (.load 1 16 8) len5S &&
    S.regions == [224, 24, 40]) && wP.S3.reg .rcx == some rcxS) = true := by decide +kernel

theorem wPz_ok : (pOk wPz.S0 (.lit 0) (.lit 0) && wPz.S0.regions == [224, 24]) = true := by decide +kernel

/-- The merge: the last element gains the weight, the return. -/
theorem wM_ok : (wM.S0.reg .rsp == some (.ptr 0 224) && popsOk wM.S0 0 pushes &&
    loadSym wM.S0.mem 1 24 8 == .bin .xor .W64 (.load 1 24 8) (.reg .r12) &&
    loadSym wM.S0.mem 1 32 8 == .bin .xor .W64 (.load 1 32 8) (.reg .r15) &&
    writesWithin wM.S0 [(1, 24, 40)] && wM.S0.regions == [224, 40]) = true := by decide +kernel

/-- The capacity test: room (`S0`), the call to `grow_one` (`S1`). -/
theorem wN_ok : (keepL wN.S0 [.rax, .rbx, .rbp, .r12, .r13, .r14, .r15] && wN.S0.reg .rsp == some (.ptr 0 16) &&
    wN.S0.mem == [] && wN.S1.reg .rdi == some (.reg .rbx) && wN.S1.reg .rsp == some (.ptr 0 8) &&
    keepL wN.S1 [.rbx, .rbp, .r12, .r13, .r14, .r15] && writesWithin wN.S1 [(0, 8, 16)] &&
    wN.S1.regions == [224, 24]) = true := by decide +kernel

theorem wA_ok : (wA.S0.reg .rax == some (.load 1 8 8) && keepL wA.S0 [.rbx, .rbp, .r12, .r13, .r14, .r15] &&
    wA.S0.reg .rsp == some (.ptr 0 16) && wA.S0.mem == []) = true := by decide +kernel

/-- The store: the slot's words, the length plus one, the return. -/
theorem wS_ok : (wS.S0.reg .rsp == some (.ptr 0 224) && popsOk wS.S0 0 pushes &&
    loadSym wS.S0.mem 1 16 8 == .bin .add .W64 (.reg .rbp) (.lit 1) && loadSym wS.S0.mem 2 0 8 == .load 0 32 8 &&
    loadSym wS.S0.mem 2 8 8 == .reg .r14 && loadSym wS.S0.mem 2 16 8 == .load 0 40 8 &&
    loadSym wS.S0.mem 2 24 8 == .reg .r12 && loadSym wS.S0.mem 2 32 8 == .reg .r15 &&
    writesWithin wS.S0 [(1, 16, 24), (2, 0, 40)] && wS.S0.regions == [224, 24, 40]) = true := by decide +kernel

/-- `Sum`'s turn: the recursive call on the element at RDI, the next one's address saved at 24. -/
theorem wL_ok : (wL.S0.reg .rdi == some (.reg .rdi) && wL.S0.reg .rsi == some (.reg .rcx) &&
    wL.S0.reg .rdx == some (.reg .rax) && wL.S0.reg .rcx == some (.reg .r15) && wL.S0.reg .r8 == some (.reg .rbx) &&
    wL.S0.reg .r9 == some (.reg .r9) && wL.S0.reg .r12 == some (.reg .rax) && wL.S0.reg .r13 == some (.reg .rcx) &&
    wL.S0.reg .r14 == some (.reg .r9) && wL.S0.reg .rsp == some (.ptr 0 8) && keepL wL.S0 [.rbx, .rbp, .r15] &&
    loadSym wL.S0.mem 0 24 8 == .bin .add .W64 (.reg .rdi) (.lit 32) && writesWithin wL.S0 [(0, 8, 16), (0, 24, 32)] &&
    wL.S0.regions == [224]) = true := by decide +kernel

/-- Back from the recursive call: the next head (`S0`), the return (`S1`). -/
theorem wC_ok : (wC.S0.reg .rdi == some (.load 0 24 8) && wC.S0.reg .rcx == some (.reg .r13) &&
    wC.S0.reg .r9 == some (.reg .r14) && wC.S0.reg .rax == some (.reg .r12) &&
    wC.S0.reg .rbp == some (.bin .add .W64 (.lit 18446744073709551584) (.reg .rbp)) &&
    keepL wC.S0 [.rbx, .r12, .r13, .r14, .r15] && wC.S0.reg .rsp == some (.ptr 0 16) && wC.S0.mem == [] &&
    wC.S1.reg .rsp == some (.ptr 0 224) && popsOk wC.S1 0 pushes && wC.S1.mem == [] &&
    wC.S1.regions == [224]) = true := by decide +kernel

end

end X86.Pilot.FmAdd
