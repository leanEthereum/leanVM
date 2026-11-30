module

public import X86.Cfg.SimAt
public import X86.Pilot.Gf2Affine
public import X86.Sym.Div
public import X86.Code.F.Kernels_map_sums_ea3dd269
public meta import X86.Code.F.Kernels_map_sums_ea3dd269
public meta import X86.Sym
public meta import X86.Cfg.SimAt

/-!
# `kernels::map_sums`'s cuts and walks

Region 0 is the frame, 6472 bytes below the entry RSP and the return address (`transpose_bytes`' stack included,
16-byte aligned), RSP at 4320 after the prologue: the sums from 4320, `transpose_bytes`' columns from 5376. Region 1
is the output.
Cuts: the entry (`cE`), back from `memset` (`cM`), after the `DIV` (`c23`), the inner loop's head for each quarter `o`
of the sums (`cI o`, the run's eight words region 2, the four matrices region 3), back from `transpose_bytes` (`cT`).
Ghosts: 18 the quotient, 20 RDI, 21 RBP, 22 R8, 23 R9, 24 and 25 the turn's regions' bases. The walks: `wE` (to
`memset`), `wM` (to the `DIV` or, with no maps, to `transpose_bytes`), `w23` (to the head), `wI o` (a turn: two traps,
the next turn, the next quarter or `transpose_bytes`), `wT` (the copy to the output, unrolled, and the return). An
accumulator's bits after a turn are `accForm`s (`acc_form`), each store one of its lanes (`storesOk`).
-/

namespace X86.Pilot.MapSumsWalks

open X86.Sym X86.Cfg X86.Code.F.Kernels_map_sums_ea3dd269 X86.Pilot.Gf2Affine

@[expose] public section

/-- The pushes and the return address. -/
def ws : List Write := [⟨0, 6424, 8, .var 1⟩, ⟨0, 6432, 8, .var 12⟩, ⟨0, 6440, 8, .var 13⟩, ⟨0, 6448, 8, .var 14⟩,
  ⟨0, 6456, 8, .var 15⟩, ⟨0, 6464, 8, .var 7⟩, ⟨0, 6472, 8, .var 16⟩]

def cE : Cut := Cut.entry 6472 [(9, 1024)] 18

/-- Back from `memset`. -/
def cM : Cut where
  i := 18
  rs := [(17, 6480), (9, 1024)]
  regs := [(.rsp, .ptr 0 4320), (.rbx, .ptr 1 0), (.r14, .var 8), (.r15, .var 2), (.r12, .var 3), (.r13, .var 4),
    (.rbp, .var 5)]
  words := ws
  ret := 96

/-- After the `DIV`: the quotient in RAX. -/
def c23 : Cut where
  i := 23
  rs := [(17, 6480), (9, 1024)]
  regs := [(.rsp, .ptr 0 4320), (.rbx, .ptr 1 0), (.r14, .var 8), (.r15, .var 2), (.r12, .var 3), (.r13, .var 4),
    (.rbp, .var 5), (.rax, .var 18)]
  words := ws

/-- The inner loop's head in quarter `o`. -/
def cI (o : Nat) : Cut where
  i := 46
  rs := [(17, 6480), (9, 1024), (24, 64), (25, 32)]
  regs := [(.rsp, .ptr 0 4320), (.rbx, .ptr 1 0), (.r14, .var 8),
    (.r15, .bin .add .W64 (.var 8) (.var 2)), (.r12, .bin .add .W64 (.lit 32) (.var 3)),
    (.r13, .bin .shl .W64 (.var 4) (.lit 7)), (.rax, .bin .add .W64 (.lit 256) (.bin .shl .W64 (.var 18) (.lit 7))),
    (.rdx, .bin .mul .W64 (.var 8) (.lit 8)), (.rcx, .lit (256 * o)), (.rsi, .lit (256 * o + 256)),
    (.rdi, .var 20), (.rbp, .var 21), (.r8, .var 22), (.r9, .var 23)]
  words := ws
  aliases := [(.var 23, 2, 32), (.bin .add .W64 (.var 21) (.var 22), 3, 24)]
  ret := 96

/-- Back from `transpose_bytes`. -/
def cT : Cut where
  i := 96
  rs := [(17, 6480), (9, 1024)]
  regs := [(.rsp, .ptr 0 4320), (.rbx, .ptr 1 0)]
  words := ws

sym_walk wE := run code jumps [22, 46] 0 cE.S
sym_walk wM := run code jumps [22, 46] 18 cM.S
sym_walk w23 := run code jumps [22, 46] 23 c23.S
sym_walk wI0 := run code jumps [22, 46] 46 (cI 0).S
sym_walk wI1 := run code jumps [22, 46] 46 (cI 1).S
sym_walk wI2 := run code jumps [22, 46] 46 (cI 2).S
sym_walk wI3 := run code jumps [22, 46] 46 (cI 3).S
sym_walk wT := run code jumps [22, 46] 96 (cT.S.withAlign 0 4)

/-! ## Edges -/

theorem okM : callOk [] [] cE cM 2 wE.S0 [(0, 4312, 4320), (0, 6424, 6472)] [(0, 4272, 4312), (0, 4320, 5344)] =
    true := by decide +kernel

/-- `transpose_bytes`' writes: its stack below the return address, the columns. -/
def climT : List (Nat × Nat × Nat) := [(0, 8, 4312), (0, 5376, 6400)]

theorem okM0 : callOk [] [] cM cT 2 wM.S0 [(0, 4312, 4320)] climT = true := by decide +kernel

/-- The state after the `DIV`. -/
noncomputable def SD : SState := (divState .W32 .r14 wM.S1).getD wM.S1
def σD : List (Nat × Sym) := [(18, .bin .udiv .W32 (.un .trunc .W32 (.var 2)) (.var 8))]

theorem divSD : divState .W32 .r14 wM.S1 = some SD := by decide +kernel
theorem okD : edgeOk σD cM c23 2 SD [] = true := by decide +kernel

def σ0 : List (Nat × Sym) := [(20, .bin .add .W64 (.var 8) (.var 2)), (21, .bin .add .W64 (.lit 24) (.var 5)),
  (22, .lit 0), (23, .bin .add .W64 (.lit 32) (.var 3)), (24, .var 3), (25, .var 5)]

theorem ok0 : edgeOk σ0 c23 (cI 0) 2 w23.S0 [] = true := by decide +kernel

/-- The next turn. -/
def σC : List (Nat × Sym) := [(20, .bin .sub .W64 (.var 20) (.var 8)), (22, .bin .add .W64 (.var 22) (.lit 128)),
  (23, .bin .add .W64 (.bin .mul .W64 (.var 8) (.lit 8)) (.var 23)),
  (24, .bin .add .W64 (.var 24) (.bin .mul .W64 (.var 8) (.lit 8))), (25, .bin .add .W64 (.var 25) (.lit 128))]

/-- The next quarter. -/
def σX : List (Nat × Sym) := [(20, .bin .add .W64 (.var 8) (.var 2)), (21, .bin .add .W64 (.lit 32) (.var 21)),
  (22, .lit 0), (23, .bin .add .W64 (.lit 32) (.var 3)), (24, .var 3), (25, .bin .add .W64 (.var 21) (.lit 8))]

theorem okC0 : edgeOk σC (cI 0) (cI 0) 2 wI0.S2 [] = true := by decide +kernel
theorem okC1 : edgeOk σC (cI 1) (cI 1) 2 wI1.S2 [] = true := by decide +kernel
theorem okC2 : edgeOk σC (cI 2) (cI 2) 2 wI2.S2 [] = true := by decide +kernel
theorem okC3 : edgeOk σC (cI 3) (cI 3) 2 wI3.S2 [] = true := by decide +kernel
theorem okX0 : edgeOk σX (cI 0) (cI 1) 2 wI0.S3 [(0, 4320, 4576)] = true := by decide +kernel
theorem okX1 : edgeOk σX (cI 1) (cI 2) 2 wI1.S3 [(0, 4576, 4832)] = true := by decide +kernel
theorem okX2 : edgeOk σX (cI 2) (cI 3) 2 wI2.S3 [(0, 4832, 5088)] = true := by decide +kernel
theorem okX3 : callOk [] [] (cI 3) cT 2 wI3.S3 [(0, 4312, 4320), (0, 5088, 5344)] climT = true := by decide +kernel


/-! ## The leaves' registers -/

theorem wE_regs : (wE.S0.reg .rdi == some (.ptr 0 4320) && wE.S0.reg .rsp == some (.ptr 0 4312) &&
    wE.S0.reg .rdx == some (.lit 1024) && wE.S0.reg .rsi == some (.lit 0)) = true := by decide +kernel

/-- At a call to `transpose_bytes`: the rows, the columns, RSP; the frame and the output the only regions. -/
def tbOk (S : SState) : Bool :=
  S.reg .rsi == some (.ptr 0 4320) && S.reg .rdi == some (.ptr 0 5376) && S.reg .rsp == some (.ptr 0 4312)

theorem wM_regs : (tbOk wM.S0 && wM.S1.getR (.low .rdx .W32) == some (.lit 0) &&
    wM.S1.getR (.low .r14 .W32) == some (.var 8)) = true := by decide +kernel
theorem wI3_regs : (tbOk wI3.S3 && wI3.S3.regions == [6480, 1024, 64, 32]) = true := by decide +kernel
theorem wI_mem : (wI0.S2.mem == [] && wI1.S2.mem == [] && wI2.S2.mem == [] && wI3.S2.mem == [] &&
    wI0.S3.regions == [6480, 1024, 64, 32] && wI1.S3.regions == [6480, 1024, 64, 32] &&
    wI2.S3.regions == [6480, 1024, 64, 32] && wT.S0.regions == [6480, 1024]) = true := by decide +kernel

theorem okT : exitOk 6472 cT wT.S0 (.var 16) [(0, 6400, 6416), (1, 0, 1024)] = true := by decide +kernel

/-! ## The bytes -/

/-- The columns moved to the output. -/
theorem movedT : (List.range 1024).all (fun j => (List.range 8).all fun t =>
    VecBytes.symBitF 8 (loadSym wT.S0.mem 1 j 1) t == some ⟨false, [.bit 0 (5376 + j) t]⟩) = true := by decide +kernel


/-- The accumulator of row `f` of a quarter, half `h` of the run. -/
def accReg (f h : Nat) : RegMm :=
  [RegMm.mm7, .mm6, .mm3, .mm0, .mm4, .mm1, .mm5, .mm2].getD (2 * f + h) .mm7

/-- Half `h` of the run's words; matrix `f` in every lane. -/
def xV (h : Nat) : VSym := .lanes4 (.load 2 (32 * h) 8) (.load 2 (32 * h + 8) 8) (.load 2 (32 * h + 16) 8)
  (.load 2 (32 * h + 24) 8)
def mV (f : Nat) : VSym := .lanes4 (.load 3 (8 * f) 8) (.load 3 (8 * f) 8) (.load 3 (8 * f) 8) (.load 3 (8 * f) 8)

/-- An accumulator after a turn. -/
def accV (f h : Nat) : VSym := .bin .xor .W256 (.bin (.gf2p8affine 0) .W256 (xV h) (mV f)) (.reg (accReg f h))

/-- **An accumulator's bits after a turn**: the accumulator's, XOR the image of the run's byte by the row's matrix. -/
theorem acc_form : (List.range 4).all (fun f => (List.range 2).all fun h => (List.range 256).all fun p =>
    vecBitG 12 (accV f h) p == some (accForm 3 (8 * f) 2 (32 * h) (accReg f h) p)) = true := by decide +kernel

/-- The accumulators at the next turn's head. -/
def vregsOk (S : SState) : Bool :=
  (List.range 4).all fun f => (List.range 2).all fun h => S.vreg (accReg f h) == some (accV f h)

/-- The stores of quarter `o`'s accumulators, and zero accumulators at the next quarter's head. -/
def storesOk (S : SState) (o : Nat) : Bool :=
  (List.range 4).all (fun f => (List.range 2).all fun h => (List.range 4).all fun k =>
    loadSym S.mem 0 (4320 + 256 * o + 64 * f + 32 * h + 8 * k) 8 == .vlane (.un .low .W256 (accV f h)) k)

def zerosOk (S : SState) : Bool :=
  (List.range 4).all fun f => (List.range 2).all fun h =>
    S.vreg (accReg f h) == some (.lanes4 (.lit 0) (.lit 0) (.lit 0) (.lit 0))

theorem vregs0 : vregsOk wI0.S2 = true := by decide +kernel
theorem vregs1 : vregsOk wI1.S2 = true := by decide +kernel
theorem vregs2 : vregsOk wI2.S2 = true := by decide +kernel
theorem vregs3 : vregsOk wI3.S2 = true := by decide +kernel
theorem stores0 : storesOk wI0.S3 0 && zerosOk wI0.S3 = true := by decide +kernel
theorem stores1 : storesOk wI1.S3 1 && zerosOk wI1.S3 = true := by decide +kernel
theorem stores2 : storesOk wI2.S3 2 && zerosOk wI2.S3 = true := by decide +kernel
theorem stores3 : storesOk wI3.S3 3 = true := by decide +kernel
theorem zeros23 : zerosOk w23.S0 = true := by decide +kernel

end

end X86.Pilot.MapSumsWalks
