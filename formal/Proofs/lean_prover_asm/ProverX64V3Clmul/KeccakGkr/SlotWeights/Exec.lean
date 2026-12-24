module

public import ProverX64V3Clmul.Field.Powers.Exec
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenSlotWeights
public import Elf.X64.Sym.Div
public import Spec.Keccak
public meta import ProverX64V3Clmul.Field.Powers.Exec
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenSlotWeights
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy

/-!
# `slot_weights`' walks (x86-64)

`OpenSlotWeights.code`, `slot_weights(out, n_log, depth, claim, first, count)` (RDI, RSI, RDX, RCX,
R8, R9): six pushes and `72` bytes of locals (a frame of `128` bytes with the callees' return
slot), then

- `eq_table(&point[pack_vars..])` into the frame at `40` (its `Vec`: capacity, pointer, length),
  after the slice check (`slice_index_fail`);
- `slot_log`: `0` for `depth > 24`, else `64 - lzcnt(25 (24 / depth) - 1)`, the division by
  `divb` (directive `30`, which the symbolic executor does not run: lane A's `step_divb`);
- `malloc(1536 << slot_log)` through its GOT slot (`handle_error` when it fails);
- the zeroing of the `64 << slot_log` entries, eight a turn (`zC`), the last sixteen by the
  loop's last turn and the unrolled tail;
- for each segment below `count` (`oC`, the bound check on `eq`), for each `j < 1600` (`iC`, the
  bound checks on the weights and on the output; `cC` past them, where `weights[j]` and the
  output's entry are regions), the product `eq[segment] · weights[j]` (`F192`'s
  product inlined, cut at its two `vpshufb`s, `aC` and `bC`) stored at entry `1600 (first +
  segment) + j`;
- the `Vec` `(64 << slot_log, buf, 64 << slot_log)` at `out` (`xC`), then `eq`'s buffer freed by a
  tail jump to `free`.

Ghosts: `0` to `17` fixed; `18`, `19`, `20` the GOT slots of `malloc` and `free` and the reduction
table; `21`, `22`, `23` `eq`'s `Vec`; `24` `slot_log`; `25` the buffer; `26`, `27` the zeroing's
cursor and count; `28` the segment; `29` `1600 (first + segment)`; `30` the output's cursor; `31`,
`32` the weights' pointer and length; `33`, `36`, `37` the elements' bases (`eq`, weights, output);
`34` `j`, `35` `24 j`; `38` to `43` the factors' limbs; `44` to `49` the unreduced product's
qwords; `50` to `54` the reduction's; `55` RAX before the division.
-/

namespace ProverX64V3Clmul.KeccakGkr.SlotWeights

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.KeccakGkr.OpenSlotWeights
open ProverX64V3Clmul.Field.Powers (gSpillLo gSpillHi)

set_option Elab.async false

@[expose] public section

/-- The reduction table's label. -/
def spillLabel : Label := ".LCPI223_0"

def labs : List (Label × Nat) := gotLabs ["malloc", "free"] ++ [(spillLabel, 16)]

def labWords : List Write :=
  gotWords 2 ["malloc", "free"] ++ [⟨5, 0, 8, .lit gSpillLo⟩, ⟨5, 8, 8, .lit gSpillHi⟩]

/-- The entry: the frame, `out` (24 bytes), the claim (its point's and weights' `Vec`s). -/
def entryC : Cut2 :=
  Cut2.entry 128 [(Reg64.rdi.idx, 24), (Reg64.rcx.idx, 48)] labs labWords 23 [2, 3, 4, 5]

/-- The slice check's failure (directive `216`): the frame alone, the walk from it reaching
`slice_index_fail`, which returns (never) to `222`. -/
def sC : Cut2 where
  i := 216
  ret := 222
  rs := [(17, 136)]
  regs := [(.rsp, .ptr 0 8)]
  words := []
  dirty := [(0, 0, 128)]

def baseRs : List (Nat × Nat) := [(17, 136), (5, 24), (2, 48), (18, 8), (19, 8), (20, 16)]

/-- The return address and the pushed registers. -/
def frameWords : List Write :=
  [⟨0, 128, 8, .var 16⟩, ⟨0, 80, 8, .var 1⟩, ⟨0, 88, 8, .var 12⟩, ⟨0, 96, 8, .var 13⟩,
    ⟨0, 104, 8, .var 14⟩, ⟨0, 112, 8, .var 15⟩, ⟨0, 120, 8, .var 7⟩]

/-- `count` and `out`. -/
def argWords : List Write := [⟨0, 32, 8, .var 9⟩, ⟨0, 64, 8, .ptr 1 0⟩]

/-- `eq`'s `Vec`. -/
def eqWords : List Write := [⟨0, 40, 8, .var 21⟩, ⟨0, 48, 8, .var 22⟩, ⟨0, 56, 8, .var 23⟩]

def labels : List (Label × Nat) := [(gotLabel "malloc", 3), (gotLabel "free", 4), (spillLabel, 5)]

def ro0 : List Nat := [2, 3, 4, 5]

/-- The output's length, `64 << slot_log`. -/
def lenS : Sym := .bin .shl .W64 (.lit 64) (.var 24)

/-- After `eq_table`. -/
def eC : Cut2 where
  i := 23
  ret := 43
  rs := baseRs
  regs := [(.rsp, .ptr 0 8), (.r12, .var 8), (.r13, .ptr 2 0), (.r15, .var 3)]
  words := argWords ++ eqWords ++ frameWords ++ labWords
  dirty := [(0, 0, 128)]
  labels := labels
  ro := ro0

/-- Before the division: AX `24` (ghost 55). -/
def d0C : Cut2 :=
  { eC with i := 30, regs := eC.regs ++ [(.rax, .var 55)] }

/-- After the division. -/
def d1C : Cut2 := { eC with i := 31 }

/-- After `malloc`: the buffer (ghost 25), `slot_log` (24). -/
def mC : Cut2 where
  i := 43
  ret := 230
  rs := baseRs
  regs := [(.rsp, .ptr 0 8), (.rax, .var 25), (.r12, .var 8), (.r13, .ptr 2 0), (.r14, .var 24)]
  words := argWords ++ eqWords ++ frameWords ++ labWords
  dirty := [(0, 0, 128)]
  labels := labels
  ro := ro0

def tableV : List Sym := [.lit gSpillLo, .lit gSpillHi]

/-- The buffer, `count`, `out`, `eq`'s `Vec`, the frame and the labels. -/
def bufWords : List Write := [⟨0, 16, 8, .var 25⟩] ++ argWords ++ eqWords ++ frameWords ++ labWords

/-- The zeroing's head: the next `384` bytes at the cursor (region 6). -/
def zC : Cut2 where
  i := 51
  rs := baseRs ++ [(26, 384)]
  born := [6]
  regs := [(.rsp, .ptr 0 8), (.rax, .ptr 6 0), (.rcx, .var 27), (.rsi, lenS), (.r12, .var 8),
    (.r13, .ptr 2 0)]
  vregs := [(.mm0, [])]
  bounds := [alignFact 5 16]
  words := bufWords
  dirty := [(0, 0, 128)]
  labels := labels
  ro := ro0

def loopWords : List Write :=
  [⟨0, 16, 8, .var 25⟩, ⟨0, 24, 8, .var 23⟩, ⟨0, 72, 8, .var 22⟩] ++ argWords ++ eqWords ++
    frameWords ++ labWords

/-- The segments' head. -/
def oC : Cut2 where
  i := 104
  ret := 215
  rs := baseRs
  regs := [(.rsp, .ptr 0 8), (.r13, .var 28), (.r10, .var 29), (.r11, .var 30), (.r9, .var 31),
    (.r8, .var 32), (.rsi, lenS)]
  vregs := [(.mm0, tableV)]
  bounds := [alignFact 5 16]
  words := loopWords
  dirty := [(0, 0, 128)]
  labels := labels
  ro := ro0

def iRegs (r14 : Sym) : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbp, .ptr 6 0), (.r13, .var 28), (.r10, .var 29), (.r11, .var 30),
    (.r9, .var 31), (.r8, .var 32), (.rsi, lenS), (.r12, .var 35), (.r14, r14)]

/-- The weights' head, before the bound checks on the weights and the output: `eq[segment]`
(region 6). -/
def iC : Cut2 where
  i := 115
  ret := 215
  rs := baseRs ++ [(33, 24)]
  born := [6]
  regs := iRegs (.var 34)
  vregs := [(.mm0, tableV)]
  bounds := [alignFact 5 16]
  words := loopWords
  dirty := [(0, 0, 128)]
  labels := labels
  ro := [2, 3, 4, 5, 6]

/-- Past the bound checks (directive `121`): `eq[segment]` (region 6), `weights[j]` (7), the
output's entry (8). -/
def cC : Cut2 where
  i := 121
  ret := 215
  rs := baseRs ++ [(33, 24), (36, 24), (37, 24)]
  born := [6, 8]
  regs := iRegs (.var 34)
  vregs := [(.mm0, tableV)]
  bounds := [alignFact 5 16]
  words := loopWords
  aliases := [(.bin .add .W64 (.var 31) (.var 35), 7, 0), (.bin .add .W64 (.var 30) (.var 35), 8, 16)]
  dirty := [(0, 0, 128)]
  labels := labels
  ro := [2, 3, 4, 5, 6, 7]

def zS (h : Sym) : Sym := .bin .xor .W64 (.bin .add .W64 h h) h

/-- Before the first `vpshufb`: the factors' limbs (38 to 43), `p_0 x_0` (44, 45), `p_1 x_1` (46,
47), `d_2` (48, 49). -/
def aC : Cut2 :=
  { cC with
    i := 139
    regs := iRegs (.bin .add .W64 (.var 34) (.lit 1)) ++ [(.rdi, .var 40), (.r15, .var 43)]
    vregs := [(.mm8, [.var 56, .var 56]),
      (.mm6, [.var 48, .var 49]), (.mm7, [.var 46, .var 47]), (.mm1, [.var 44, .var 45]),
      (.mm5, [.bin .xor .W64 (.var 43) (.var 41), .bin .xor .W64 (.var 43) (.var 42)]),
      (.mm4, [.bin .xor .W64 (.var 40) (.var 38), .bin .xor .W64 (.var 40) (.var 39)]),
      (.mm3, [.var 41, .var 42]), (.mm2, [.var 38, .var 39]), (.mm0, tableV)] }

/-- Before the second `vpshufb`: `c_2` (50), `d_0`, `d_1`'s qwords (51 to 54). -/
def bC : Cut2 :=
  { cC with
    i := 167
    regs := iRegs (.bin .add .W64 (.var 34) (.lit 1)) ++ [(.rcx, .var 50)]
    vregs := [(.mm1, [.bin .shr .W64 (.var 53) (.lit 60), .bin .shr .W64 (.var 54) (.lit 60)]),
      (.mm2, [.var 51, .var 52]), (.mm3, [zS (.var 53), zS (.var 54)]),
      (.mm4, [.bin .shl .W64 (zS (.var 53)) (.lit 3), .bin .shl .W64 (zS (.var 54)) (.lit 3)]),
      (.mm0, tableV)] }

/-- The end: the `Vec` at `out`. -/
def xC : Cut2 where
  i := 180
  rs := baseRs
  regs := [(.rsp, .ptr 0 8), (.rsi, lenS)]
  words := bufWords
  dirty := [(0, 0, 128)]
  labels := labels
  ro := ro0

end

sym_walk wEntry := run code (jumpTable code) [216] entryC.i entryC.S
sym_walk wS := run code (jumpTable code) [] sC.i sC.S
sym_walk wE := run code (jumpTable code) [30] eC.i eC.S
sym_walk wD := run code (jumpTable code) [] d1C.i d1C.S
sym_walk wM := run code (jumpTable code) [51] mC.i mC.S
sym_walk wZ := run code (jumpTable code) [51, 104, 180] zC.i zC.S
sym_walk wO := run code (jumpTable code) [115] oC.i oC.S
sym_walk wI := run code (jumpTable code) [121] iC.i iC.S
sym_walk wC := run code (jumpTable code) [139] cC.i cC.S
sym_walk wA := run code (jumpTable code) [167] aC.i aC.S
sym_walk wB := run code (jumpTable code) [115, 104, 180] bC.i bC.S
sym_walk wX := run code (jumpTable code) [] xC.i xC.S

@[expose] public section

/-- A register of a leaf state, `0` if unknown. -/
def regOf (S : SState) (r : Reg64) : Sym := (S.reg r).getD (.lit 0)

/-- Lane `j` of a vector register of a leaf state, `0` if unknown. -/
def laneOf (S : SState) (r : RegMm) (j : Nat) : Sym := ((vlookup r S.vregs).bind (·[j]?)).getD (.lit 0)

/-- The value a logical right shift shifts. -/
def shrArg : Sym → Sym
  | .bin .shr .W64 x _ => x
  | x => x

def lim0 : List (Nat × Nat × Nat) := [(0, 0, 128)]

/-- `eq_table`'s results: its `Vec` in the frame at `40`. -/
def eqRes : List (Nat × Nat × Nat) := [(0, 40, 21), (0, 48, 22), (0, 56, 23)]

/-- `pack_vars`, `n_log - 4` wrapping. -/
def pvS : Sym := .bin .add .W64 (.lit 18446744073709551612) (.var 4)

/-- `eq_table`'s point: `&point[pack_vars]`. -/
def rsiS : Sym :=
  .bin .add .W64 (.load 2 8 8) (.bin .shl .W64 (.bin .add .W64 pvS (.bin .mul .W64 pvS (.lit 2))) (.lit 3))

/-- `eq_table`'s point's length. -/
def rdxS : Sym := .bin .sub .W64 (.load 2 16 8) pvS

/-- The division's quotient, AL zero-extended. -/
def qS : Sym := .un (.zext .W8) .W32 (.reg .rax)

/-- `5 q`. -/
def q5S : Sym := .bin .add .W64 qS (.bin .mul .W64 qS (.lit 4))

/-- `slot_log`: `64 - lzcnt(25 q - 1)`. -/
def slotS : Sym :=
  .bin .sub .W64 (.lit 64) (.un .clz .W64 (.bin .sub .W64 (.bin .add .W64 q5S (.bin .mul .W64 q5S (.lit 4)))
    (.lit 1)))

/-- `slotS`'s value at `q`. -/
def slotF (q : BitVec 64) : BitVec 64 :=
  let q5 := BinOp.apply .add .W64 q (BinOp.apply .mul .W64 q 4)
  BinOp.apply .sub .W64 64 (UnOp.apply .clz .W64
    (BinOp.apply .sub .W64 (BinOp.apply .add .W64 q5 (BinOp.apply .mul .W64 q5 4)) 1))

/-- Before the division: AX. -/
def σD : List (Nat × Sym) := [(55, regOf wE.S0 .rax)]

/-- `slot_log`, from the division's quotient. -/
def σS : List (Nat × Sym) := [(24, regOf wD.S0 .r14)]

/-- `slot_log` for `depth > 24`. -/
def σS0 : List (Nat × Sym) := [(24, regOf wE.S1 .r14)]

/-- The zeroing's start. -/
def σZ0 : List (Nat × Sym) := [(26, .var 25), (27, .lit 8)]

/-- The zeroing's next turn. -/
def σZ : List (Nat × Sym) := [(26, regOf wZ.S0 .rax), (27, regOf wZ.S0 .rcx)]

/-- The segments' start. -/
def σO0 : List (Nat × Sym) :=
  [(28, .lit 0), (29, regOf wZ.S2 .r10), (30, regOf wZ.S2 .r11), (31, regOf wZ.S2 .r9),
    (32, regOf wZ.S2 .r8)]

/-- A segment's start. -/
def σI0 : List (Nat × Sym) :=
  [(28, regOf wO.S1 .r13), (33, regOf wO.S1 .rbp), (34, .lit 0), (35, .lit 0),
    (36, .bin .add .W64 (.var 31) (.lit 0)), (37, .bin .add .W64 (.var 30) (.lit (2 ^ 64 - 16)))]

/-- Before the first `vpshufb`. -/
def σA : List (Nat × Sym) :=
  [(38, .load 6 0 8), (39, .load 6 8 8), (40, .load 6 16 8), (41, .load 7 0 8), (42, .load 7 8 8),
    (43, .load 7 16 8), (44, laneOf wC.S0 .mm1 0), (45, laneOf wC.S0 .mm1 1),
    (46, laneOf wC.S0 .mm7 0), (47, laneOf wC.S0 .mm7 1), (48, laneOf wC.S0 .mm6 0),
    (49, laneOf wC.S0 .mm6 1), (56, laneOf wC.S0 .mm8 0)]

/-- Before the second `vpshufb`. -/
def σB : List (Nat × Sym) :=
  [(50, regOf wA.S0 .rcx), (51, laneOf wA.S0 .mm2 0), (52, laneOf wA.S0 .mm2 1),
    (53, shrArg (laneOf wA.S0 .mm1 0)), (54, shrArg (laneOf wA.S0 .mm1 1))]

/-- The next weight. -/
def σI : List (Nat × Sym) :=
  [(34, .bin .add .W64 (.var 34) (.lit 1)), (35, regOf wB.S0 .r12),
    (36, .bin .add .W64 (.var 31) (regOf wB.S0 .r12)),
    (37, .bin .add .W64 (.var 30) (.bin .add .W64 (regOf wB.S0 .r12) (.lit (2 ^ 64 - 16))))]

/-- The next segment. -/
def σO : List (Nat × Sym) := [(29, regOf wB.S1 .r10), (30, regOf wB.S1 .r11)]

end

public section

theorem ok_entry : callOk2 [] [] eqRes entryC eC 6 wEntry.S1 lim0 [(0, 40, 64)] [] = true ∧
    writesWithin wEntry.S1 lim0 = true ∧
    (entryC.dirty ++ lim0 ++ [(0, 40, 64)]).all (covered [] (exOf [] eqRes) entryC eC) = true ∧
    wEntry.S1.reg .rsi = some rsiS ∧ wEntry.S1.reg .rdx = some rdxS ∧
    wEntry.S1.reg .rdi = some (.ptr 0 40) ∧ wEntry.S1.reg .rsp = some (.ptr 0 0) := by decide +kernel

theorem ok_entry_fail : edgeOkF 18 [] entryC sC 1 wEntry.S0 lim0 = true ∧
    (entryC.dirty ++ lim0).all (covered [] [] entryC sC) = true := by decide +kernel

theorem ok_wE_div : edgeOkF 18 σD eC d0C 6 wE.S0 lim0 = true ∧
    (eC.dirty ++ lim0).all (covered σD [] eC d0C) = true ∧
    regOf wE.S0 .rax = .un (.zext .W8) .W32 (.bin .merge .W8 (.reg .rax) (.lit 24)) := by
  decide +kernel

theorem ok_wE_malloc : callOk2 σS0 [(.rax, 25)] [] eC mC 6 wE.S1 lim0 [] [] = true ∧
    (eC.dirty ++ lim0 ++ []).all (covered σS0 (exOf [(.rax, 25)] []) eC mC) = true ∧
    writesWithin wE.S1 lim0 = true ∧ regOf wE.S1 .r14 = .lit 0 := by decide +kernel

theorem ok_wD : callOk2 σS [(.rax, 25)] [] d1C mC 6 wD.S0 lim0 [] [] = true ∧
    (d1C.dirty ++ lim0 ++ []).all (covered σS (exOf [(.rax, 25)] []) d1C mC) = true ∧
    writesWithin wD.S0 lim0 = true ∧ regOf wD.S0 .r14 = slotS ∧
    wD.S0.reg .rdi = some (.bin .shl .W64 (.lit 1536) slotS) := by decide +kernel

theorem ok_div_cov : (d0C.dirty ++ lim0).all (covered [] [] d0C d1C) = true := by decide +kernel

/-- Directive `30` is `divb %r15b`. -/
theorem code_30 : OpenSlotWeights.code[30]? = some (divbDir .r15) := by decide +kernel

/-- **`slot_log` as the code computes it**: `64 - lzcnt(25 q - 1)` is `log2Ceil (25 q)` for the
quotients `q` of `24` by a depth up to `24`, and `1536 << slot_log` is `24 · 64 · 2^slot_log`. -/
theorem slotF_table : ∀ q < 25, 0 < q →
    slotF (BitVec.ofNat 64 q) = BitVec.ofNat 64 (LeanVM.log2Ceil (25 * q)) ∧
      LeanVM.log2Ceil (25 * q) ≤ 10 := by decide +kernel

/-- `64 << L` and `1536 << L` for `L ≤ 10`. -/
theorem shl_table : ∀ L ≤ 10, BinOp.apply .shl .W64 (BitVec.ofNat 64 64) (BitVec.ofNat 64 L) =
      BitVec.ofNat 64 (64 * 2 ^ L) ∧
    BinOp.apply .shl .W64 (BitVec.ofNat 64 1536) (BitVec.ofNat 64 L) =
      BitVec.ofNat 64 (24 * (64 * 2 ^ L)) := by decide +kernel

theorem ok_wM : edgeOkF 18 σZ0 mC zC 6 wM.S1 lim0 = true ∧
    (mC.dirty ++ lim0).all (covered σZ0 [] mC zC) = true := by decide +kernel

theorem ok_wZ_loop : edgeOkF 18 σZ zC zC 6 wZ.S0 (lim0 ++ [(6, 0, 192)]) = true ∧
    (zC.dirty ++ lim0).all (covered σZ [] zC zC) = true ∧
    (∀ o < 192, findWrite 6 o wZ.S0.mem = some (.lit 0, o % 8)) ∧
    regOf wZ.S0 .rax = .ptr 6 192 ∧ regOf wZ.S0 .rcx = .bin .add .W64 (.lit 8) (.var 27) := by
  decide +kernel

theorem ok_wZ_out : edgeOkF 18 [] zC xC 6 wZ.S1 (lim0 ++ [(6, 0, 384)]) = true ∧
    (zC.dirty ++ lim0).all (covered [] [] zC xC) = true ∧
    (∀ o < 384, findWrite 6 o wZ.S1.mem = some (.lit 0, o % 8)) := by decide +kernel

theorem ok_wZ_seg : edgeOkF 18 σO0 zC oC 6 wZ.S2 (lim0 ++ [(6, 0, 384)]) = true ∧
    (zC.dirty ++ lim0).all (covered σO0 [] zC oC) = true ∧
    (∀ o < 384, findWrite 6 o wZ.S2.mem = some (.lit 0, o % 8)) ∧
    regOf wZ.S2 .r10 = .bin .mul .W64 (.var 8) (.lit 1600) ∧
    regOf wZ.S2 .r11 = .bin .add .W64 (.lit 16)
      (.bin .add .W64 (.bin .mul .W64 (.var 8) (.lit 38400)) (.var 25)) ∧
    regOf wZ.S2 .r9 = .load 2 32 8 ∧ regOf wZ.S2 .r8 = .load 2 40 8 := by decide +kernel

theorem ok_wO : edgeOkF 18 σI0 oC iC 6 wO.S1 lim0 = true ∧
    (oC.dirty ++ lim0).all (covered σI0 [] oC iC) = true := by decide +kernel

theorem ok_wI : edgeOkF 18 [] iC cC 7 wI.S2 lim0 = true ∧
    (iC.dirty ++ lim0).all (covered [] [] iC cC) = true := by decide +kernel

theorem ok_wC : edgeOkF 18 σA cC aC 9 wC.S0 lim0 = true ∧
    (cC.dirty ++ lim0).all (covered σA [] cC aC) = true := by decide +kernel

/-- The segment's increment and `eq[segment]`'s address. -/
theorem ok_wO_regs : regOf wO.S1 .r13 = .bin .add .W64 (.var 28) (.lit 1) ∧
    regOf wO.S1 .rbp = .bin .add .W64 (.var 22)
      (.bin .mul .W64 (.bin .add .W64 (.var 28) (.bin .mul .W64 (.var 28) (.lit 2))) (.lit 8)) := by
  decide +kernel

/-- The weight's and the segment's next offsets. -/
theorem ok_wB_regs : regOf wB.S0 .r12 = .bin .add .W64 (.lit 24) (.var 35) ∧
    regOf wB.S1 .r10 = .bin .add .W64 (.lit 1600) (.var 29) ∧
    regOf wB.S1 .r11 = .bin .add .W64 (.lit 38400) (.var 30) := by decide +kernel

theorem ok_wA : edgeOkF 18 σB aC bC 9 wA.S0 lim0 = true ∧
    (aC.dirty ++ lim0).all (covered σB [] aC bC) = true := by decide +kernel

theorem ok_wB_next : edgeOkF 18 σI bC iC 7 wB.S0 (lim0 ++ [(8, 0, 24)]) = true ∧
    (bC.dirty ++ lim0).all (covered σI [] bC iC) = true := by decide +kernel

theorem ok_wB_seg : edgeOkF 18 σO bC oC 6 wB.S1 (lim0 ++ [(8, 0, 24)]) = true ∧
    (bC.dirty ++ lim0).all (covered σO [] bC oC) = true := by decide +kernel

theorem ok_wB_out : edgeOkF 18 [] bC xC 6 wB.S1 (lim0 ++ [(8, 0, 24)]) = true ∧
    (bC.dirty ++ lim0).all (covered [] [] bC xC) = true := by decide +kernel

theorem ok_wX_ret : exitOk 128 xC.toCut wX.S0 (.var 16) (lim0 ++ [(1, 0, 24)]) = true := by decide +kernel

/-- The division as one step: the cut before it, RAX and the flags forgotten, is the cut after it. -/
theorem ok_div : edgeOkF 18 [] d0C d1C 6 ((d0C.S.setReg .rax none).setFlags unknownFlags) lim0 = true := by
  decide +kernel

/-- The calls' arguments: `eq_table`'s `Vec` in the frame, `malloc`'s size. -/
theorem ok_args : wE.S1.reg .rdi = some (.lit 1536) ∧ wE.S1.reg .rsp = some (.ptr 0 0) ∧
    wD.S0.reg .rsp = some (.ptr 0 0) := by decide +kernel

/-- The tail jump to `free`: RSP at the return address, the callee-saved registers the caller's,
RDI `eq`'s buffer, the `Vec` at `out`. -/
theorem ok_wX_free : wX.S1.reg .rsp = some (.ptr 0 128) ∧ wX.S1.reg .rdi = some (.var 22) ∧
    [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15].all (fun q ↦ wX.S1.reg q == some (.var q.idx)) = true ∧
    writesWithin wX.S1 (lim0 ++ [(1, 0, 24)]) = true ∧
    wX.S1.mem = [⟨1, 16, 8, lenS⟩, ⟨1, 8, 8, .var 25⟩, ⟨1, 0, 8, lenS⟩] := by decide +kernel

end

end ProverX64V3Clmul.KeccakGkr.SlotWeights
