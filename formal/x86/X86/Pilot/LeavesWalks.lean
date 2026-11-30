module

public import X86.Spec.Kit
public import X86.Code.F.Leaves_4f5325c5
public meta import X86.Code.F.Leaves_4f5325c5
public meta import X86.Sym
public meta import X86.Sym.Facts

/-!
# The walks of `leaf::Formula::leaves`

`Formula::leaves(&self, cols, z) -> [F128; 8]` (`crates/stable_prover/lean_vm_core/src/leaf.rs`): LTO passes the
result's address in RDI, `self` in RSI, `cols` in RDX:RCX, `z` in R8. Region 0 is the frame from `G - 1024` (`G` the
32-aligned base under the pushes, RSP at offset 128, frame offset = RSP offset + 128); the pushes and the return address
are a 56-byte region below the entry RSP (`SE`, `SX`). Frame words: 144 `z`, 152 `cols.len`, 160 `z + 8`, 168
`terms.len`, 176 `n = rows - z`, 184 `cols`, 192 a product's high half, 208 `self`, 216 the result, 224 a weight's low
half, 232 `terms`, 240 and 248 the weight (`Term::Index`); 256..512 `mul_base_unreduced`'s output (`partial`'s, the
accumulators before `reduce`), 544..672 the broadcast weight (`reduce`'s output), 672..736 a product's first block,
736..992 the accumulators' spill (YMM `r` at `960 - 32 r`).

The term head (41) runs as one of four walks by the term's kind and `n`: `Term::Index` (`wI`), `Col` and `Prod` with
`n < 8` (`wQc`, `wQp`, column `i`'s header a region), `Col`/`Prod` with `n ≥ 8` (`wF`, also its eight words from `z`).
Each is cut at the calls of the paths it does not take, so that its one environment holds its call's return address.
-/

namespace X86.Pilot.LeavesWalks

open X86.Sym X86.Code.F.Leaves_4f5325c5

@[expose] public section

def partL : Label :=
  "_RINvNtCsfbRHrTo4UN0_17stable_primitives11multilinear7partialNtNtNtB4_5field6gf2_643F64ECs6aX68PUoJQI_19stable_lean_vm_core"
def mbuL : Label := "_RNvMs_NtNtNtCsfbRHrTo4UN0_17stable_primitives5field5lanes3x86NtB4_6F128x818mul_base_unreduced"
def redL : Label := "_RNvMs0_NtNtNtCsfbRHrTo4UN0_17stable_primitives5field5lanes3x86NtB5_4Acc86reduce"
def gpowL : Label := "_RNvNtCsfbRHrTo4UN0_17stable_primitives5field5g_pow"
def tmapL : Label :=
  "_RINvMsm_NtCseszRub6T7n2_4core5arrayAoj2_7try_mapINtNtNtB8_3ops9try_trait17NeverShortCircuityENCINvMBN_BK_10wrap_mut_1oNvNtNtCsfbRHrTo4UN0_17stable_primitives5field6gf2_646reduceE0ECs7AEUeLLfiuW_10stable_pcs"
def onesL : Label := ".Lanon.2c27a4913ece"
def gL : Label := ".LCPI.Leaves_4f5325c5.5"
def p3L : Label := ".LCPI.Leaves_4f5325c5.3"
def p4L : Label := ".LCPI.Leaves_4f5325c5.4"

def G0 : Nat := 7815787534036572928
def G1 : Nat := 14112292170975327407

/-- Accumulator `r` (YMM `r`) at the term head: four environment variables. -/
def vz (r : Nat) : VSym := .lanes4 (.var (4 * r)) (.var (4 * r + 1)) (.var (4 * r + 2)) (.var (4 * r + 3))
def ymms : List RegMm := [.mm0, .mm1, .mm2, .mm3, .mm4, .mm5, .mm6, .mm7]
def withAcc (S : SState) : SState := (List.range 8).foldl (fun S r => S.setVReg (ymms.getD r .mm0) (some (vz r))) S
/-- Four environment variables from `b`. -/
def v4 (b : Nat) : VSym := .lanes4 (.var b) (.var (b + 1)) (.var (b + 2)) (.var (b + 3))

/-- Term `t`, `terms + 40 t` (R13 = `t`). -/
def termA : Sym := .bin .add .W64 (.load 0 232 8) (.bin .mul .W64 (.bin .add .W64 (.reg .r13)
  (.bin .mul .W64 (.reg .r13) (.lit 4))) (.lit 8))
/-- Column `i`'s header, `cols[i]`. -/
def colI : Sym := .bin .add .W64 (.load 0 184 8) (.bin .shl .W64 (.load 1 8 8) (.lit 4))
/-- Column `i`'s words from `z`. -/
def datI : Sym := .bin .add .W64 (.load 2 0 8) (.bin .mul .W64 (.load 0 144 8) (.lit 8))

/-- Entry: the pushes and the return address. -/
def SE : SState := init [56] [(.rsp, .ptr 0 48)]
/-- The prologue: the frame, `self` (64 bytes), the result, `ONES`. -/
def SP : SState := ((init [1024, 64, 128, 128] [(.rsp, .ptr 0 128), (.rsi, .ptr 1 0), (.rdi, .ptr 2 0)]
  [(onesL, 3)]).withAlign 0 5).withKnownList ((List.range 16).map fun j => ⟨3, 8 * j, 8, .lit
      (if j % 2 = 0 then 1 else 0)⟩)
/-- The term head: the frame, the term, the accumulators. -/
def SH : SState := withAcc (((init [1024, 40] [(.rsp, .ptr 0 128), (.rbx,
    .ptr 0 192)]).withAlign 0 5).withAlias termA 1 0)
/-- The term head with column `i`'s header. -/
def SHq : SState := withAcc ((((init [1024, 40, 16] [(.rsp, .ptr 0 128), (.rbx, .ptr 0 192)]).withAlign 0 5).withAlias
  termA 1 0).withAlias colI 2 0)
/-- The term head with column `i`'s header and its words. -/
def SHf : SState := withAcc (((((init [1024, 40, 16, 64] [(.rsp, .ptr 0 128), (.rbx,
    .ptr 0 192)]).withAlign 0 5).withAlias
  termA 1 0).withAlias colI 2 0).withAlias datI 3 0)
/-- A product's checks: column `j`'s header, column `i`'s words. -/
def SA2 : SState := (((init [1024, 16, 64] [(.rsp, .ptr 0 128)]).withAlign 0 5).withAlias
  (.bin .add .W64 (.reg .rdi) (.bin .shl .W64 (.reg .r12) (.lit 4))) 1 0).withAlias
  (.bin .add .W64 (.reg .rsi) (.bin .mul .W64 (.load 0 144 8) (.lit 8))) 2 0
/-- A product: column `j`'s header and words, `G_SPILL`, column `i`'s words in YMM3 and YMM6. -/
def SB : SState := (((((init [1024, 16, 64, 16] [(.rsp, .ptr 0 128)] [(gL, 3)]).withAlign 0 5).withAlias
  (.bin .add .W64 (.reg .rdi) (.reg .r12)) 1 0).withAlias
  (.bin .add .W64 (.load 1 0 8) (.bin .mul .W64 (.reg .rcx) (.lit 8))) 2 0).setVReg .mm3 (some (v4 0)) |>.setVReg .mm6
    (some (v4 4))).withKnownList [⟨3, 0, 8, .lit G0⟩, ⟨3, 8, 8, .lit G1⟩]
/-- Back from `partial` on a column. -/
def SQ : SState := (init [1024] [(.rsp, .ptr 0 128)]).withAlign 0 5
/-- Back from `partial` on a product's first column: column `j`'s header. -/
def SP1 : SState := ((init [1024, 16] [(.rsp, .ptr 0 128)]).withAlign 0 5).withAlias
  (.bin .add .W64 (.load 0 184 8) (.bin .shl .W64 (.reg .r12) (.lit 4))) 1 0
/-- Back from `partial` on a product's second column: `G_SPILL`. -/
def SP2 : SState := ((init [1024, 16] [(.rsp, .ptr 0 128)] [(gL, 1)]).withAlign 0 5).withKnownList
  [⟨1, 0, 8, .lit G0⟩, ⟨1, 8, 8, .lit G1⟩]
/-- Back from `g_pow`. -/
def SI2 : SState := (init [1024] [(.rsp, .ptr 0 128), (.rbx, .ptr 0 192)]).withAlign 0 5
/-- Back from `try_map`: `G_POWERS`' two halves. -/
def SI3 : SState := (((init [1024, 4, 4] [(.rsp, .ptr 0 128)] [(p3L, 1), (p4L, 2)]).withAlign 0 5).withKnownList
  [⟨1, 0, 4, .lit 0x80402010⟩]).withKnownList [⟨2, 0, 4, .lit 0x08040201⟩]
/-- Back from `mul_base_unreduced`. -/
def SM : SState := (init [1024] [(.rsp, .ptr 0 128)]).withAlign 0 5
/-- Back from `reduce`: `self`. -/
def SR : SState := ((init [1024, 64] [(.rsp, .ptr 0 128), (.rbx, .ptr 0 544)]).withAlign 0 5).withAlias
  (.reg .r15) 1 0
/-- Back from `memcpy`: the result. -/
def SC : SState := ((init [1024, 128] [(.rsp, .ptr 0 128), (.rbx, .ptr 0 544)]).withAlign 0 5).withAlias (.reg .r14) 1 0
/-- The exit: the pushes and the return address, through RBP. -/
def SX : SState := init [56] [(.rbp, .ptr 0 40)]

sym_walk wE := run code jumps [10] 0 SE
sym_walk wP := run code jumps [41, 320] 10 SP
sym_walk wI := run code jumps [] 41 SH
sym_walk wQc := run code jumps [118, 160] 41 SHq
sym_walk wQp := run code jumps [118, 215] 41 SHq
sym_walk wF := run code jumps [78, 118, 160, 215] 41 SHf
sym_walk wA2 := run code jumps [85] 78 SA2
sym_walk wB := run code jumps [] 85 SB
sym_walk wCQ := run code jumps [] 216 SQ
sym_walk wP1 := run code jumps [] 161 SP1
sym_walk wP2 := run code jumps [] 176 SP2
sym_walk wI2 := run code jumps [] 119 SI2
sym_walk wI3 := run code jumps [] 148 SI3
sym_walk wM := run code jumps [41] 235 SM
sym_walk wR := run code jumps [] 291 SR
sym_walk wC := run code jumps [320] 312 SC
sym_walk wX := run code jumps [] 320 SX

end

end X86.Pilot.LeavesWalks
