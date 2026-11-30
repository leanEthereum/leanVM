module

public import X86.Spec.Kit
public import X86.Code.F.New_call_50580ca7
public meta import X86.Code.F.New_call_50580ca7
public meta import X86.Sym

/-!
# The walks of `constraints::expand`'s pool task (`New_call_23`)

`map_collect(rows.div_ceil(8) * width, |v| ...)` (`crates/stable_prover/lean_vm_core/src/constraints.rs`, `expand`):
item `v` is block `b = v / width`, column `c = v % width`; odd `c` loads `groups[c / 2].0` as eight `F128`s, even `c`
is the reduced dot of a `Lin` (`lin` at `c = 0`, else `groups[c / 2 - 1].1`) with the block's columns. Region 0 is the
frame from `G - 896` (`G` the frame's 32-aligned base, RSP at offset 96, frame offset = RSP offset + 96); the pushes and
the return address are a 56-byte region below the entry RSP (`SE`, `SX`). Frame words: 96 `v`, 104 `&form`, 112
`&rows`, 120 `cols.len`, 128 `e`, 136 `out`, 144 `&width`, 152 `7 + 8 b`; 160..416 `mul_base_unreduced`'s output (the
accumulators' spill before `reduce`), 416..544 the broadcast weight (`reduce`'s output), 544..800 the accumulators' spill.
-/

namespace X86.Pilot.ExpandWalks

open X86.Sym X86.Code.F.New_call_50580ca7

@[expose] public section

def partL : Label :=
  "_RINvNtCsfbRHrTo4UN0_17stable_primitives11multilinear7partialNtNtNtB4_5field6gf2_643F64ECs6aX68PUoJQI_19stable_lean_vm_core"
def mbuL : Label := "_RNvMs_NtNtNtCsfbRHrTo4UN0_17stable_primitives5field5lanes3x86NtB4_6F128x818mul_base_unreduced"
def redL : Label := "_RNvMs0_NtNtNtCsfbRHrTo4UN0_17stable_primitives5field5lanes3x86NtB5_4Acc86reduce"

/-- Accumulator `r` (YMM `r + 1`) at the term head: four environment variables. -/
def vz (r : Nat) : VSym := .lanes4 (.var (4 * r)) (.var (4 * r + 1)) (.var (4 * r + 2)) (.var (4 * r + 3))
def ymms : List RegMm := [.mm1, .mm2, .mm3, .mm4, .mm5, .mm6, .mm7, .mm8]
def withAcc (S : SState) : SState := (List.range 8).foldl (fun S r => S.setVReg (ymms.getD r .mm1) (some (vz r))) S

/-- A term's column header, `cols[col]`. -/
def colA : Sym := .bin .add .W64 (.reg .rbx) (.bin .shl .W64 (.load 1 0 8) (.lit 4))
/-- The block's eight words of a column, `col[8 b ..]`. -/
def datA : Sym := .bin .add .W64 (.reg .rsi) (.bin .mul .W64 (.reg .r13) (.lit 8))
/-- `out[v]`, after `reduce` (the out pointer reloaded from the frame). -/
def outA : Sym := .bin .add .W64 (.load 0 136 8) (.bin .shl .W64 (.load 0 96 8) (.lit 7))
/-- `out[v]` on the odd path (the out pointer still in R15). -/
def outR : Sym := .bin .add .W64 (.reg .r15) (.bin .shl .W64 (.load 0 96 8) (.lit 7))
/-- `groups[c / 2].0` on the odd path. -/
def grA : Sym := .bin .add .W64 (.load 1 32 8) (.bin .shl .W64 (.bin .shr .W64 (.reg .rdx) (.lit 1)) (.lit 5))
/-- The odd path's column header. -/
def colB : Sym := .bin .add .W64 (.reg .rbx) (.bin .shl .W64 (.load 2 0 8) (.lit 4))

/-- Entry: the pushes and the return address. -/
def SE : SState := init [56] [(.rsp, .ptr 0 48)]
/-- The prologue: the frame, the closure (48 bytes at RDI). -/
def SP : SState := (init [896, 48] [(.rsp, .ptr 0 96), (.rdi, .ptr 1 0)]).withAlign 0 5
/-- The item head: the frame, `width` (at frame word 144). -/
def SH : SState := ((init [896, 8] [(.rsp, .ptr 0 96)]).withAlign 0 5).withAlias (.load 0 144 8) 1 0
/-- Past the division: the frame, `form`'s header (48 bytes at frame word 104). -/
def SD : SState := ((init [896, 48] [(.rsp, .ptr 0 96)]).withAlign 0 5).withAlias (.load 0 104 8) 1 0
/-- The `Lin` chosen: its header (24 bytes at RAX). -/
def SJ : SState := ((init [896, 24] [(.rsp, .ptr 0 96)]).withAlign 0 5).withAlias (.reg .rax) 1 0
/-- The term head: the term (24 bytes, R12 16 past it), its column's header, `rows`, the accumulators. -/
def ST : SState := withAcc (((((init [896, 24, 16, 8] [(.rsp, .ptr 0 96)]).withAlign 0 5).withAlias (.reg .r12) 1 16).withAlias
  colA 2 0).withAlias (.load 0 112 8) 3 0)
/-- The block's words loaded (the term's column has eight from `8 b`). -/
def SV : SState := ((init [896, 64] [(.rsp, .ptr 0 96)]).withAlign 0 5).withAlias datA 1 0
/-- Back from `partial` in the term loop. -/
def SQ : SState := (init [896] [(.rsp, .ptr 0 96), (.r14, .ptr 0 160)]).withAlign 0 5
/-- Back from `mul_base_unreduced`. -/
def SM : SState := (init [896] [(.rsp, .ptr 0 96)]).withAlign 0 5
/-- Back from `reduce`: the frame, `out[v]`. -/
def SR : SState := (((init [896, 128] [(.rsp, .ptr 0 96)]).withAlign 0 5).withAlias outA 1 0).withAlign 1 5
/-- The odd path: `form`'s header, `groups[c / 2]`'s column, its header, `rows`. -/
def SO : SState := ((((init [896, 48, 8, 16, 8] [(.rsp, .ptr 0 96)]).withAlign 0 5).withAlias (.load 0 104 8) 1 0).withAlias
  grA 2 0 |>.withAlias colB 3 0).withAlias (.load 0 112 8) 4 0
/-- The odd path's block loaded, then stored to `out[v]`. -/
def SO2 : SState := ((((init [896, 64, 128] [(.rsp, .ptr 0 96)]).withAlign 0 5).withAlias datA 1 0).withAlias outR 2 0).withAlign 2 5
/-- The odd path back from `partial`. -/
def SO3 : SState := (((init [896, 128] [(.rsp, .ptr 0 96)]).withAlign 0 5).withAlias outR 1 0).withAlign 1 5
/-- The exit: the pushes and the return address, through RBP. -/
def SX : SState := init [56] [(.rbp, .ptr 0 40)]

sym_walk wE := run code jumps [10] 0 SE
sym_walk wP := run code jumps [25, 224] 10 SP
sym_walk wH := run code jumps [33] 25 SH
sym_walk wD := run code jumps [138, 49] 34 SD
sym_walk wJ := run code jumps [66] 49 SJ
sym_walk wT := run code jumps [94] 66 ST
sym_walk wV := run code jumps [] 94 SV
sym_walk wQ := run code jumps [] 103 SQ
sym_walk wM := run code jumps [66] 109 SM
sym_walk wR := run code jumps [25, 224] 208 SR
sym_walk wO := run code jumps [160] 138 SO
sym_walk wO2 := run code jumps [25, 224] 160 SO2
sym_walk wO3 := run code jumps [25, 224] 170 SO3
sym_walk wX := run code jumps [] 224 SX

def keptB : List Reg64 := [.rbx, .r12, .r13, .r14, .r15, .rbp]

theorem wE_ok : (wE.S0.reg .rbp == some (.ptr 0 40) && wE.S0.reg .rdi == some (.reg .rdi) &&
    wE.S0.reg .rsi == some (.reg .rsi) && wE.S0.reg .rdx == some (.reg .rdx) &&
    loadSym wE.S0.mem 0 0 8 == .reg .rbx && loadSym wE.S0.mem 0 8 8 == .reg .r12 &&
    loadSym wE.S0.mem 0 16 8 == .reg .r13 && loadSym wE.S0.mem 0 24 8 == .reg .r14 &&
    loadSym wE.S0.mem 0 32 8 == .reg .r15 && loadSym wE.S0.mem 0 40 8 == .reg .rbp &&
    writesWithin wE.S0 [(0, 0, 48)] && wE.S0.regions == [56]) = true := by decide +kernel

theorem wP_ok : (wP.S1.reg .rbx == some (.load 1 8 8) && wP.S1.reg .r12 == some (.reg .rdx) &&
    wP.S1.reg .r15 == some (.load 1 40 8) && wP.S1.reg .rsi == some (.reg .rsi) && wP.S1.reg .rsp == some (.ptr 0 96) &&
    loadSym wP.S1.mem 0 144 8 == .load 1 0 8 && loadSym wP.S1.mem 0 120 8 == .load 1 16 8 &&
    loadSym wP.S1.mem 0 112 8 == .load 1 24 8 && loadSym wP.S1.mem 0 104 8 == .load 1 32 8 &&
    loadSym wP.S1.mem 0 128 8 == .reg .rdx && loadSym wP.S1.mem 0 136 8 == .load 1 40 8 &&
    writesWithin wP.S1 [(0, 104, 144 + 8)] && wP.S1.regions == [896, 48] &&
    wP.S0.reg .rsp == some (.ptr 0 96) && wP.S0.mem == [] && wP.S0.regions == [896, 48]) = true := by decide +kernel

theorem wH_ok : (wH.S1.reg .rax == some (.reg .rsi) && wH.S1.reg .rcx == some (.load 1 0 8) &&
    wH.S1.getR (.low .rdx .W64) == some (.lit 0) && wH.S1.reg .rsp == some (.ptr 0 96) &&
    loadSym wH.S1.mem 0 96 8 == .reg .rsi && writesWithin wH.S1 [(0, 96, 104)] && wH.S1.regions == [896, 8]) = true := by
  decide +kernel

theorem wR_ok : ([wR.S0].all fun S => S.reg .rsi == some (.bin .add .W64 (.load 0 96 8) (.lit 1)) &&
    S.reg .r15 == some (.load 0 136 8) && S.reg .rsp == some (.ptr 0 96) &&
    (List.range 16).all (fun w => loadSym S.mem 1 (8 * w) 8 == .load 0 (416 + 8 * w) 8) &&
    writesWithin S [(1, 0, 128)] && S.regions == [896, 128]) = true := by decide +kernel

theorem wX_ok : (wX.S0.reg .rsp == some (.ptr 0 56) && wX.S0.reg .rbx == some (.load 0 0 8) &&
    wX.S0.reg .r12 == some (.load 0 8 8) && wX.S0.reg .r13 == some (.load 0 16 8) &&
    wX.S0.reg .r14 == some (.load 0 24 8) && wX.S0.reg .r15 == some (.load 0 32 8) &&
    wX.S0.reg .rbp == some (.load 0 40 8) && wX.S0.mem == []) = true := by decide +kernel

/-- A zero vector: four literal zero lanes, or a register XORed with itself. -/
def zV : VSym → Bool
  | .lanes4 (.lit 0) (.lit 0) (.lit 0) (.lit 0) => true
  | .bin .xor _ (.reg r) (.reg r') => r == r'
  | _ => false

/-- A zero word: the literal, or a lane of a zero vector. -/
def zW : Sym → Bool
  | .lit 0 => true
  | .vlane (.un .low _ v) _ => zV v
  | .vlane v _ => zV v
  | _ => false

/-- The registers a leaf leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- `lanes4` of the four words at `o`. -/
def ld4 (r o : Nat) : VSym := .lanes4 (.load r o 8) (.load r (o + 8) 8) (.load r (o + 16) 8) (.load r (o + 24) 8)

/-- The weight broadcast's word `k`. -/
def bcW (k : Nat) : Sym :=
  .vlane (.un .low .W256 (.un .broadcast128 .W256 (.lanes4 (.load 1 8 8) (.load 1 16 8) (.lit 0) (.lit 0)))) k

/-- The broadcast weight at frame 416..544 and the accumulators' spill at 544..800 (slot `q` holds YMM `8 - q`). -/
def spillOk (S : SState) : Bool :=
  (List.range 16).all (fun j => loadSym S.mem 0 (416 + 8 * j) 8 == bcW (j % 4)) &&
  (List.range 8).all fun q => (List.range 4).all fun l =>
    loadSym S.mem 0 (544 + 32 * q + 8 * l) 8 == .var (4 * (7 - q) + l)

/-- Accumulator `r` (YMM `r + 1`) back in the loop: its spill XOR `mul_base_unreduced`'s output. -/
def accM (r : Nat) : VSym :=
  .lanes4 (.bin .xor .W64 (.load 0 (544 + 32 * (7 - r)) 8) (.load 0 (160 + 32 * (7 - r)) 8))
    (.bin .xor .W64 (.load 0 (552 + 32 * (7 - r)) 8) (.load 0 (168 + 32 * (7 - r)) 8))
    (.bin .xor .W64 (.load 0 (560 + 32 * (7 - r)) 8) (.load 0 (176 + 32 * (7 - r)) 8))
    (.bin .xor .W64 (.load 0 (568 + 32 * (7 - r)) 8) (.load 0 (184 + 32 * (7 - r)) 8))

/-- The `Lin` of a group: `groups[c / 2 - 1]`'s, 8 past it. -/
def gaS : Sym := .bin .add .W64 (.lit 8) (.bin .add .W64 (.bin .shl .W64 (.bin .sub .W64
  (.bin .shr .W64 (.reg .rdx) (.lit 1)) (.lit 1)) (.lit 5)) (.load 1 32 8))

theorem wD_ok : ((wD.S0.reg .r13 == some (.reg .rax) && wD.S0.reg .rsp == some (.ptr 0 96) &&
    keeps wD.S0 [.rbx, .r12, .r14, .r15, .rbp, .rdx] && wD.S0.mem == []) &&
    (wD.S1.reg .rax == some (.load 0 104 8) && wD.S1.reg .r13 == some (.reg .rax) &&
    wD.S1.reg .rsp == some (.ptr 0 96) && keeps wD.S1 [.rbx, .r12, .r14, .r15, .rbp] && wD.S1.mem == []) &&
    (wD.S3.reg .rax == some gaS && wD.S3.reg .r13 == some (.reg .rax) && wD.S3.reg .rsp == some (.ptr 0 96) &&
    keeps wD.S3 [.rbx, .r12, .r14, .r15, .rbp] && wD.S3.mem == [])) = true := by decide +kernel

theorem wJ_ok : ((wJ.S0.reg .rsi == some (.ptr 0 160) && wJ.S0.reg .rdi == some (.ptr 0 416) &&
    wJ.S0.reg .rsp == some (.ptr 0 88) && wJ.S0.reg .r15 == some (.load 1 16 8) &&
    keeps wJ.S0 [.rbx, .r12, .r13, .r14, .rbp] &&
    loadSym wJ.S0.mem 0 88 8 == .retAddr &&
    (List.range 32).all (fun w => zW (loadSym wJ.S0.mem 0 (160 + 8 * w) 8)) &&
    writesWithin wJ.S0 [(0, 88, 96), (0, 160, 416)] && wJ.S0.regions == [896, 24]) &&
    (wJ.S1.reg .r12 == some (.bin .add .W64 (.lit 16) (.load 1 8 8)) &&
    wJ.S1.reg .r13 == some (.bin .shl .W64 (.reg .r13) (.lit 3)) && wJ.S1.reg .r15 == some (.load 1 16 8) &&
    wJ.S1.reg .rsp == some (.ptr 0 96) && keeps wJ.S1 [.rbx, .r14, .rbp] &&
    loadSym wJ.S1.mem 0 152 8 == .bin .add .W64 (.bin .mul .W64 (.reg .r13) (.lit 8)) (.lit 7) &&
    (List.range 8).all (fun r => (wJ.S1.vreg (ymms.getD r .mm1)).all zV) &&
    (List.range 8).all (fun r => (wJ.S1.vreg (ymms.getD r .mm1)).isSome) &&
    writesWithin wJ.S1 [(0, 152, 160)] && wJ.S1.regions == [896, 24])) = true := by decide +kernel

theorem wT_ok : ((wT.S1.reg .rdi == some (.ptr 0 160) && wT.S1.reg .r14 == some (.ptr 0 160) &&
    wT.S1.reg .rsi == some (.load 2 0 8) && wT.S1.reg .rdx == some (.load 2 8 8) &&
    wT.S1.reg .rcx == some (.reg .r13) && wT.S1.reg .r8 == some (.bin .sub .W64 (.load 3 0 8) (.reg .r13)) &&
    wT.S1.reg .rsp == some (.ptr 0 88) && keeps wT.S1 [.rbx, .r12, .r13, .r15, .rbp] &&
    loadSym wT.S1.mem 0 88 8 == .retAddr && spillOk wT.S1 &&
    writesWithin wT.S1 [(0, 88, 96), (0, 416, 800)] && wT.S1.regions == [896, 24, 16, 8]) &&
    (wT.S2.reg .rsi == some (.load 2 0 8) && wT.S2.reg .rdx == some (.load 2 8 8) &&
    wT.S2.reg .rdi == some (.ptr 0 160) && wT.S2.reg .rsp == some (.ptr 0 96) &&
    keeps wT.S2 [.rbx, .r12, .r13, .r14, .r15, .rbp] && spillOk wT.S2 &&
    writesWithin wT.S2 [(0, 416, 800)] && wT.S2.regions == [896, 24, 16, 8])) = true := by decide +kernel

theorem wV_ok : (wV.S0.reg .rsi == some (.ptr 0 416) && wV.S0.reg .rsp == some (.ptr 0 88) &&
    keeps wV.S0 [.rdi, .rbx, .r12, .r13, .r14, .r15, .rbp] && loadSym wV.S0.mem 0 88 8 == .retAddr &&
    wV.S0.vreg .mm0 == some (ld4 1 0) && wV.S0.vreg .mm1 == some (ld4 1 32) &&
    writesWithin wV.S0 [(0, 88, 96)] && wV.S0.regions == [896, 64]) = true := by decide +kernel

theorem wQ_ok : (wQ.S0.reg .rsi == some (.ptr 0 416) && wQ.S0.reg .rdi == some (.ptr 0 160) &&
    wQ.S0.reg .rsp == some (.ptr 0 88) && keeps wQ.S0 [.rbx, .r12, .r13, .r15, .rbp] &&
    loadSym wQ.S0.mem 0 88 8 == .retAddr &&
    wQ.S0.vreg .mm0 == some (ld4 0 160) && wQ.S0.vreg .mm1 == some (ld4 0 192) &&
    writesWithin wQ.S0 [(0, 88, 96)] && wQ.S0.regions == [896]) = true := by decide +kernel

theorem wM_ok : ((wM.S0.reg .r12 == some (.bin .add .W64 (.lit 24) (.reg .r12)) &&
    wM.S0.reg .r15 == some (.bin .sub .W64 (.reg .r15) (.lit 1)) && wM.S0.reg .rsp == some (.ptr 0 96) &&
    keeps wM.S0 [.rbx, .r13, .r14, .rbp] && wM.S0.mem == [] &&
    (List.range 8).all (fun r => wM.S0.vreg (ymms.getD r .mm1) == some (accM r))) &&
    (wM.S1.reg .rsi == some (.ptr 0 160) && wM.S1.reg .rdi == some (.ptr 0 416) &&
    wM.S1.reg .rsp == some (.ptr 0 88) && wM.S1.reg .r12 == some (.load 0 128 8) &&
    keeps wM.S1 [.rbx, .r13, .r14, .rbp] && loadSym wM.S1.mem 0 88 8 == .retAddr &&
    (List.range 32).all (fun w => loadSym wM.S1.mem 0 (160 + 8 * w) 8 ==
      .bin .xor .W64 (.load 0 (544 + 8 * w) 8) (.load 0 (160 + 8 * w) 8)) &&
    writesWithin wM.S1 [(0, 88, 96), (0, 160, 416)] && wM.S1.regions == [896])) = true := by decide +kernel

theorem wO_ok : ((wO.S2.reg .rdi == some (.ptr 0 160) && wO.S2.reg .rsi == some (.load 3 0 8) &&
    wO.S2.reg .rdx == some (.load 3 8 8) && wO.S2.reg .rcx == some (.bin .shl .W64 (.reg .r13) (.lit 3)) &&
    wO.S2.reg .r8 == some (.bin .sub .W64 (.load 4 0 8) (.bin .shl .W64 (.reg .r13) (.lit 3))) &&
    wO.S2.reg .r13 == some (.bin .shl .W64 (.reg .r13) (.lit 3)) && wO.S2.reg .rsp == some (.ptr 0 88) &&
    keeps wO.S2 [.rbx, .r12, .r14, .r15, .rbp] && loadSym wO.S2.mem 0 88 8 == .retAddr &&
    writesWithin wO.S2 [(0, 88, 96)] && wO.S2.regions == [896, 48, 8, 16, 8]) &&
    (wO.S3.reg .rsi == some (.load 3 0 8) && wO.S3.reg .rdx == some (.load 3 8 8) &&
    wO.S3.reg .r13 == some (.bin .shl .W64 (.reg .r13) (.lit 3)) && wO.S3.reg .rsp == some (.ptr 0 96) &&
    keeps wO.S3 [.rbx, .r12, .r14, .r15, .rbp] && wO.S3.mem == [] &&
    wO.S3.regions == [896, 48, 8, 16, 8])) = true := by decide +kernel

theorem wO2_ok : (wO2.S0.reg .rsi == some (.bin .add .W64 (.load 0 96 8) (.lit 1)) &&
    wO2.S0.reg .rsp == some (.ptr 0 96) && keeps wO2.S0 [.rbx, .r12, .r15, .rbp] &&
    (List.range 8).all (fun j => loadSym wO2.S0.mem 2 (16 * j) 8 == .load 1 (8 * j) 8 &&
      zW (loadSym wO2.S0.mem 2 (16 * j + 8) 8)) &&
    writesWithin wO2.S0 [(2, 0, 128), (0, 160, 864)] && wO2.S0.regions == [896, 64, 128]) = true := by
  decide +kernel

theorem wO3_ok : (wO3.S0.reg .rsi == some (.bin .add .W64 (.load 0 96 8) (.lit 1)) &&
    wO3.S0.reg .rsp == some (.ptr 0 96) && keeps wO3.S0 [.rbx, .r12, .r15, .rbp] &&
    (List.range 8).all (fun j => loadSym wO3.S0.mem 1 (16 * j) 8 == .load 0 (160 + 8 * j) 8 &&
      zW (loadSym wO3.S0.mem 1 (16 * j + 8) 8)) &&
    writesWithin wO3.S0 [(1, 0, 128), (0, 160, 864)] && wO3.S0.regions == [896, 128]) = true := by
  decide +kernel

end

end X86.Pilot.ExpandWalks
