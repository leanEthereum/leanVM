module

public import ProverX64V3Clmul.Mle.FoldLadder.Site
public import ProverX64V3Clmul.Pool.Basic
public import ProverX64V3Clmul.Pool.GPowers.Exec
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Heavy
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Pool.GPowers.Exec
public meta import ProverX64V3Clmul.Mle.FoldLadder.Site
public import Bridge.ProverX64V3Clmul.Code.Field.MultilinearFoldLadder
public meta import Bridge.ProverX64V3Clmul.Code.Field.MultilinearFoldLadder

/-!
# `fold_ladder`'s walks (x86-64)

`MultilinearFoldLadder.code`, 157 directives. Region 0 of the walks that read the stack is the
frame: the 80 bytes below the entry's RSP and the return address, so that a body offset `x` (from
RSP after the prologue, 72 below the entry's) is frame offset `x + 8`; offset 0 is a callee's return
address. The frame's words: the vector's address at 16, the result's at 24, the six pushed
registers at 32 to 72 (`savedAt`).

- `wEntry` from the entry (directive 0): the prologue, then the coordinates' head (30) or, with no
  coordinate, the end (102); region 1 the vector, region 2 `G_SPILL_256`'s first 16 bytes.
- `wHead` from the coordinates' head (`.LBB761_3`, 30): `len /= 2`; `0` goes on to the next
  coordinate (26), else the coordinate `p` (region 0, at RAX) into XMM1, XMM2 and XMM3 and the
  pairs' head (44).
- `wNext` from the next coordinate (`.LBB761_2`, 26): the head (30), or the end (102) after the
  last.
- `wInner` from the pairs' head (`.LBB761_5`, 44): the bounds checks (to the panics at 132 and 135,
  which never run), the pair (region 0, at `R9 + 2 R12`) loaded, to the product (56).
- `ladderProg` (directives 56 to 94): the interpolation, on Kraken's semantics (`Site`).
- `wStore` from 95: the result stored (region 0, at `R9 + R12`), on to the next pair (44) or, after
  the last, the next coordinate (26).
- `wTest` from the end (`.LBB761_7`, 102): an empty vector calls `panic_bounds_check` (a stop
  entry); else on to 105.
- `wTail` from 105: the vector (region 1), its first element (region 2), the result (region 3),
  `free`'s GOT slot (region 4): the element copied to the result, then `free` of the buffer by a
  tail call, or the return if the vector's capacity is zero.
-/

namespace ProverX64V3Clmul.Mle.FoldLadder

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Field.MultilinearFoldLadder

@[expose] public section

/-- `G_SPILL_256`'s first 16 bytes, which `vmovdqa` loads. -/
def spillConst : Label := ".LCPI761_0"

/-- The vector registers `rs` their atoms, so that a walk that does not write them keeps them. -/
def seed (rs : List RegMm) (S : SState) : SState :=
  rs.foldl (fun S r ↦ S.setVReg r (mkLanes 8 (Sym.vreg r))) S

/-- At the entry: region 0 the frame (RSP at 80), region 1 the vector (RSI), region 2 the
constant, 16-aligned. -/
def entryS : SState :=
  { init [88, 24, 16] [(.rsp, .ptr 0 80), (.rsi, .ptr 1 0)] [(spillConst, 2)] [alignFact 2 16]
    with roRegions := [1, 2] }

/-- At the coordinates' head: region 0 the coordinate, at RAX. -/
def headS : SState := seed [.mm0] { init [24] [] [] [] [(.reg .rax, 0, 0)] with roRegions := [0] }

/-- At the next coordinate: no region. -/
def nextS : SState := seed [.mm0] (init [])

/-- The pair's address, `R9 + 2 R12`. -/
def pairAddr : Sym := mkAdd64 (mkAdd64 (.reg .r9) (mkBin .mul .W64 (.reg .r12) (.lit 2))) (.lit 0)

/-- The result's address, `R9 + R12`. -/
def outAddr : Sym := mkAdd64 (mkAdd64 (.reg .r9) (mkBin .mul .W64 (.reg .r12) (.lit 1))) (.lit 0)

/-- At the pairs' head: region 0 the pair, the coordinate's operands in XMM1 to XMM3. -/
def innerS : SState :=
  seed [.mm0, .mm1, .mm2, .mm3] { init [48] [] [] [] [(pairAddr, 0, 0)] with roRegions := [0] }

/-- After the product: region 0 the pair's result, its limbs in XMM4 and R13. -/
def storeS : SState := seed [.mm0, .mm1, .mm2, .mm3, .mm4] (init [24] [] [] [] [(outAddr, 0, 0)])

/-- At the end: region 0 the frame, RSP 8 into it. -/
def testS : SState := init [88] [(.rsp, .ptr 0 8)]

/-- At the copy of the result: region 0 the frame, region 1 the vector (the frame's word at 16),
region 2 its first element (the vector's buffer), region 3 the result (the frame's word at 24),
region 4 `free`'s GOT slot. -/
def tailS : SState :=
  (init [88, 24, 24, 24, 8] [(.rsp, .ptr 0 8)] [] []
      [(.load 0 16 8, 1, 0), (.load 1 8 8, 2, 0), (.load 0 24 8, 3, 0), (.label "free@GOTPCREL", 4, 0)]).withKnownBytes
    4 0 8 (.label "free")

end

set_option Elab.async false

sym_walk wEntry := run code (jumpTable code) [30, 102] 0 entryS
sym_walk wHead := run code (jumpTable code) [26, 44] 30 headS
sym_walk wNext := run code (jumpTable code) [30, 102] 26 nextS
sym_walk wInner := run code (jumpTable code) [56, 132, 135] 44 innerS
sym_walk wStore := run code (jumpTable code) [44, 26] 95 storeS
sym_walk wTest := run code (jumpTable code) [105] 102 testS
sym_walk wTail := run code (jumpTable code) [] 105 tailS

@[expose] public section

open ProverX64V3Clmul.Pool
open ProverX64V3Clmul.Pool.GPowers (keepsAll)

/-- Lane `j` of vector register `r` is known to be `v`. -/
def laneIs (S : SState) (r : RegMm) (j : Nat) (v : Sym) : Bool :=
  match S.vreg r with
  | some ls => vlaneAt ls j == v
  | none => false

/-- The low two lanes of vector register `r` are kept. -/
def lanesKept (S : SState) (rs : List RegMm) : Bool :=
  rs.all fun r ↦ laneIs S r 0 (.vreg r 0) && laneIs S r 1 (.vreg r 1)

/-- The pushed registers and their frame offsets. -/
abbrev savedAt : List (Reg64 × Nat) :=
  [(.rbx, 32), (.r12, 40), (.r13, 48), (.r14, 56), (.r15, 64), (.rbp, 72)]

/-- The entry's stores: the vector's address at frame offset 16, the result's at 24, the pushes. -/
abbrev EntryOk (S : SState) : Prop :=
  (∀ q ∈ savedAt, ∀ j < 8, findWrite 0 (q.2 + j) S.mem = some (.reg q.1, j)) ∧
    (∀ j < 8, findWrite 0 (16 + j) S.mem = some (.ptr 1 0, j)) ∧
    (∀ j < 8, findWrite 0 (24 + j) S.mem = some (.reg .rdi, j)) ∧
    (∀ w ∈ S.mem, w.r = 0 ∧ 16 ≤ w.off ∧ w.off + w.n ≤ 80) ∧
    S.reg .rsp = some (.ptr 0 8) ∧ S.reg .rsi = some (.load 1 16 8)

/-- RDI after the entry: the end of `point`, `RDX + 24 RCX`. -/
def rdiS : Sym :=
  .bin .add .W64 (.reg .rdx)
    (.bin .mul .W64 (.bin .add .W64 (.reg .rcx) (.bin .mul .W64 (.reg .rcx) (.lit 2))) (.lit 8))

/-- R10 and R11 after the entry: `(len + 1) & !1` and `len & !1`. -/
def r10S : Sym := .bin .and .W64 (.bin .add .W64 (.load 1 16 8) (.lit 1)) (.lit 18446744073709551614)
def r11S : Sym := .bin .and .W64 (.load 1 16 8) (.lit 18446744073709551614)

/-- `len >> 1`. -/
def shrS : Sym := .bin .shr .W64 (.reg .r14) (.lit 1)

/-- The registers the coordinates' loop keeps. -/
def outerKept : List Reg64 := [.rsp, .rax, .rsi, .rdi, .r9, .r10, .r11]

/-- The registers the pairs' loop keeps. -/
def innerKept : List Reg64 := [.rsp, .rax, .rcx, .rsi, .rdi, .r9, .r10, .r11, .r12, .r14, .r15]

/-- The store of a pair's result: `[xmm4, r13]` at region 0. -/
def storeWrites : List Write :=
  [⟨0, 16, 8, .reg .r13⟩, ⟨0, 8, 8, .vreg .mm4 1⟩, ⟨0, 0, 8, .vreg .mm4 0⟩]

/-- Limb `j` of region 2's element, as the tail copies it. -/
def copyLimb (j : Nat) : Sym := .load 2 (8 * j) 8

theorem entry_ok : EntryOk wEntry.S0 ∧ EntryOk wEntry.S1 := by heavy_decide

theorem entry30 : wEntry.S1.reg .rax = some (.reg .rdx) ∧ wEntry.S1.reg .rdi = some rdiS ∧
    wEntry.S1.reg .r9 = some (.load 1 8 8) ∧ wEntry.S1.reg .r10 = some r10S ∧
    wEntry.S1.reg .r11 = some r11S ∧ wEntry.S1.reg .r14 = some (.load 1 16 8) ∧
    laneIs wEntry.S1 .mm0 0 (.load 2 0 8) = true ∧ laneIs wEntry.S1 .mm0 1 (.load 2 8 8) = true := by
  heavy_decide

theorem head26 : wHead.S0.reg .r14 = some shrS ∧ keepsAll wHead.S0 outerKept = true ∧
    lanesKept wHead.S0 [.mm0] = true ∧ wHead.S0.mem = [] := by heavy_decide

theorem head44 : wHead.S1.reg .rcx = some (.lit 0) ∧ wHead.S1.reg .r12 = some (.lit 0) ∧
    wHead.S1.reg .r14 = some shrS ∧ wHead.S1.reg .r15 = some (.bin .add .W64 shrS shrS) ∧
    keepsAll wHead.S1 outerKept = true ∧ lanesKept wHead.S1 [.mm0] = true ∧ wHead.S1.mem = [] ∧
    laneIs wHead.S1 .mm1 0 (.load 0 0 8) = true ∧ laneIs wHead.S1 .mm1 1 (.load 0 8 8) = true ∧
    laneIs wHead.S1 .mm2 0 (.load 0 16 8) = true ∧
    laneIs wHead.S1 .mm2 1 (.bin .xor .W64 (.load 0 8 8) (.load 0 0 8)) = true ∧
    laneIs wHead.S1 .mm3 0 (.bin .xor .W64 (.load 0 16 8) (.load 0 0 8)) = true ∧
    laneIs wHead.S1 .mm3 1 (.bin .xor .W64 (.load 0 16 8) (.load 0 8 8)) = true := by heavy_decide

theorem next_ok : ∀ S ∈ [wNext.S0], S.reg .rax = some (.bin .add .W64 (.lit 24) (.reg .rax)) ∧
    keepsAll S [.rsp, .rsi, .rdi, .r9, .r10, .r11, .r14] = true ∧ lanesKept S [.mm0] = true ∧
    S.mem = [] := by heavy_decide

theorem inner56 : wInner.S2.reg .rbx = some (.load 0 16 8) ∧
    wInner.S2.reg .rbp = some (.bin .xor .W64 (.load 0 40 8) (.load 0 16 8)) ∧
    laneIs wInner.S2 .mm4 0 (.load 0 0 8) = true ∧ laneIs wInner.S2 .mm4 1 (.load 0 8 8) = true ∧
    laneIs wInner.S2 .mm5 0 (.bin .xor .W64 (.load 0 40 8) (.load 0 16 8)) = true ∧
    laneIs wInner.S2 .mm5 1 (.bin .xor .W64 (.load 0 40 8) (.load 0 16 8)) = true ∧
    laneIs wInner.S2 .mm6 0 (.bin .xor .W64 (.load 0 0 8) (.load 0 24 8)) = true ∧
    laneIs wInner.S2 .mm6 1 (.bin .xor .W64 (.load 0 8 8) (.load 0 32 8)) = true ∧
    keepsAll wInner.S2 innerKept = true ∧ lanesKept wInner.S2 [.mm0, .mm1, .mm2, .mm3] = true ∧
    wInner.S2.mem = [] := by heavy_decide

theorem store_ok : ∀ S ∈ [wStore.S0], S.mem = storeWrites ∧
    S.reg .rcx = some (.bin .add .W64 (.lit 2) (.reg .rcx)) ∧
    S.reg .r12 = some (.bin .add .W64 (.lit 24) (.reg .r12)) ∧
    keepsAll S [.rsp, .rax, .rsi, .rdi, .r9, .r10, .r11, .r14, .r15] = true ∧
    lanesKept S [.mm0, .mm1, .mm2, .mm3] = true := by heavy_decide

theorem store_within : ∀ w ∈ storeWrites, w.r = 0 ∧ w.off + w.n ≤ 24 := by heavy_decide

theorem store_find : ∀ j < 3, ∀ t < 8, findWrite 0 (8 * j + t) storeWrites =
    some ((if j = 0 then .vreg .mm4 0 else if j = 1 then .vreg .mm4 1 else .reg .r13), t) := by
  heavy_decide

theorem test105 : wTest.S1.reg .rsp = some (.ptr 0 8) ∧ wTest.S1.mem = [] := by heavy_decide

theorem tail_free : (∀ j < 3, ∀ t < 8, findWrite 3 (8 * j + t) wTail.S1.mem = some (copyLimb j, t)) ∧
    (∀ w ∈ wTail.S1.mem, w.r = 3 ∧ w.off + w.n ≤ 24) ∧
    wTail.S1.reg .rsp = some (.ptr 0 80) ∧ wTail.S1.reg .rdi = some (.load 1 8 8) ∧
    ∀ q ∈ savedAt, wTail.S1.reg q.1 = some (.load 0 q.2 8) := by heavy_decide

theorem pairAddr_eq : pairAddr = .bin .add .W64 (.reg .r9) (.bin .mul .W64 (.reg .r12) (.lit 2)) := by
  heavy_decide

theorem outAddr_eq : outAddr = .bin .add .W64 (.reg .r9) (.reg .r12) := by heavy_decide

theorem ladderProg_eq : slice code 56 39 = ladderProg := by heavy_decide

theorem code_len : code.length = 157 := by heavy_decide

theorem ladderProg_length : ladderProg.length = 39 := by heavy_decide

end

end ProverX64V3Clmul.Mle.FoldLadder
