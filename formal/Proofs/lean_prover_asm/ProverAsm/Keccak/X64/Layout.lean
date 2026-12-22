module

public import ProverAsm.Keccak.X64.Norm
public import Bridge.ProverX64V3Clmul.Code.Keccak.LanesHashManyFromStateUninit

/-!
# The loop of the `x86v3clmul` tier's 4-way Keccak-f, as the symbolic executor sees it

`keccak256_x86v3clmul::lanes::hash_many_from_state_uninit` permutes four Keccak states at once, a
YMM register or a 32-byte stack slot holding one lane of each (`ProverAsm.Model.Keccak.avx2Ops`).
Its loop (`loopBlk`, at `loopLabel`) runs two rounds an iteration, 11 iterations
(`ProverAsm.Model.Keccak.permuteFirstRow`'s pairs): `RoundA` the first round of an iteration,
`RoundB` the second. The block after it (`postBlk`, `RoundC`) runs the last two rounds and stores
the first four lanes of each state. The ingested code's block names and rustc's labels are named
here once.

`base k` is the state the rounds start from in iteration `k` (`k = 11` after the loop): region 0
the stack frame from the aligned RSP, region 1 the round constants at RDX with RCX at
`8 + 16 * k`, regions 2 and 3 the byte masks `vpshufb` rotates with, regions 4 and 5 the last two
round constants, region 6 the 128 bytes of output, its address at `outPtrOff` in the frame.
`startA k` is the loop's head in iteration `k`, `startB k` the second round's start, the
registers that also hold a stored lane holding its slot's lanes. `inLoc` is where the lanes are at
the loop's head (and at its end), `outLoc` where the first round
leaves them; `parReg` holds the column parities at the loop's head. `lanes_of_nf`: a lane whose
normal form is the model's round has the value of the round on words.
-/

namespace ProverAsm.Keccak.X64

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Model.Keccak
open LeanVM.Parameters LeanVM.Semantics LeanVM.Fast.Keccak

@[expose] public section

open ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit in
/-- The loop: the ingested code's block at `loopLabel`. -/
abbrev loopBlk : List Directive := b51

open ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit in
/-- Where the loop starts in the code. -/
abbrev loopOff : Nat := b51Offset

open ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit in
/-- The block after the loop. -/
abbrev postBlk : List Directive := b52

open ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit in
/-- Where the block after the loop starts in the code. -/
abbrev postOff : Nat := b52Offset

open ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit in
theorem loopBlk_in_code : loopBlk.IsInfixAt code loopOff := b51_in_code

open ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit in
theorem loopBlk_length : loopBlk.length = 442 := b51_length

open ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit in
theorem postBlk_in_code : postBlk.IsInfixAt code postOff := b52_in_code

/-- The loop's label. -/
def loopLabel : Label := ".LLanesHashManyFromStateUninit_66"

/-- The label of the byte mask of `vpshufb`'s rotation by 8. -/
def maskLabel0 : Label := ".LCPI203_0"
/-- The label of the byte mask of `vpshufb`'s rotation by 56. -/
def maskLabel1 : Label := ".LCPI203_1"
/-- The label of round constant 22, which the block after the loop broadcasts. -/
def rcLabel22 : Label := ".LCPI203_3"
/-- The label of round constant 23. -/
def rcLabel23 : Label := ".LCPI203_4"

/-- The frame's size. -/
def frameSize : Nat := 3136
/-- Where in the frame the output's address is. -/
def outPtrOff : Nat := 424

/-- The general-purpose registers the loop and its rounds keep: all but RSP, RCX (its counter) and
RDX (the round constants' table). -/
def keepRegs : List Reg64 :=
  [.rax, .rbx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

/-- The ranges of the frame a run of the loop writes: its spill slots. -/
def loopLim : List (Nat × Nat × Nat) :=
  [(0, 0, 96), (0, 128, 416), (0, 448, 608), (0, 768, 1056), (0, 1248, 1280), (0, 1440, 1472)]

/-- The ranges the loop and the block after it write: the loop's, the block's in the frame (the
spill slots, the next group's slots and lanes) and the output. -/
def postLim : List (Nat × Nat × Nat) :=
  loopLim ++ [(0, 0, 96), (0, 128, 416), (0, 424, 432), (0, 448, 512), (0, 576, 608), (0, 672, 704),
    (0, 736, 760), (0, 768, 800), (0, 832, 928), (0, 960, 1056), (0, 1248, 1280), (0, 1440, 1536),
    (0, 1568, 1632), (0, 1664, 1728), (0, 1760, 1792), (0, 2080, 2144), (6, 0, 128)]

/-- A vector register whose lanes are its atoms. -/
def vin (r : RegMm) (S : SState) : SState := S.setVReg r (mkLanes 8 (Sym.vreg r))

/-- The four lanes of the 32-byte stack slot at `o`. -/
def slotL (o : Nat) : List Sym := (List.range 4).map fun j => .load 0 (o + 8 * j) 8

/-- Iteration `k`'s state before either round. -/
def base (k : Nat) : SState :=
  initRo [1, 2, 3, 4, 5] [frameSize, 192, 32, 32, 8, 8, 128]
      [(.rsp, .ptr 0 0), (.rcx, .lit (8 + 16 * k)), (.rdx, .ptr 1 0)]
      (labels := [(maskLabel0, 2), (maskLabel1, 3), (rcLabel22, 4), (rcLabel23, 5)])
    |>.withBound (alignFact 0 32).1 (alignFact 0 32).2
    |>.withBound (alignFact 2 32).1 (alignFact 2 32).2
    |>.withBound (alignFact 3 32).1 (alignFact 3 32).2
    |>.withKnownBytes 2 0 8 (.lit 0x0605040302010007) |>.withKnownBytes 2 8 8 (.lit 0x0e0d0c0b0a09080f)
    |>.withKnownBytes 2 16 8 (.lit 0x1615141312111017) |>.withKnownBytes 2 24 8 (.lit 0x1e1d1c1b1a19181f)
    |>.withKnownBytes 3 0 8 (.lit 0x0007060504030201) |>.withKnownBytes 3 8 8 (.lit 0x080f0e0d0c0b0a09)
    |>.withKnownBytes 3 16 8 (.lit 0x1017161514131211) |>.withKnownBytes 3 24 8 (.lit 0x181f1e1d1c1b1a19)
    |>.withKnownBytes 4 0 8 (.lit (keccakRC.getD 22 0).toNat)
    |>.withKnownBytes 5 0 8 (.lit (keccakRC.getD 23 0).toNat)
    |>.withKnownBytes 0 outPtrOff 8 (.ptr 6 0)

/-- The loop's head in iteration `k`. -/
def startA (k : Nat) : SState :=
  base k |> vin .mm3 |> vin .mm10 |> vin .mm2 |> vin .mm13 |> vin .mm4 |> vin .mm15 |> vin .mm7
    |> vin .mm8 |> vin .mm9 |> vin .mm6 |> vin .mm12

/-- The second round's start in iteration `k`. -/
def startB (k : Nat) : SState :=
  base k |> vin .mm0 |> vin .mm1 |> vin .mm2 |> vin .mm3 |> vin .mm4 |> vin .mm5 |> vin .mm6
    |> vin .mm7 |> vin .mm8 |> vin .mm9 |> vin .mm10 |> vin .mm11 |> vin .mm12 |> vin .mm13
    |> vin .mm14 |> vin .mm15
    |>.setVReg .mm4 (slotL 800) |>.setVReg .mm6 (slotL 320) |>.setVReg .mm15 (slotL 448)
    |>.setVReg .mm9 (slotL 352) |>.setVReg .mm3 (slotL 544) |>.setVReg .mm7 (slotL 480)
    |>.setVReg .mm11 (slotL 0) |>.setVReg .mm5 (slotL 512)

/-- Where a lane of the four states is: a vector register or a 32-byte stack slot. -/
inductive Loc where
  | reg (r : RegMm)
  | slot (off : Nat)

/-- Where lane `i` is at the loop's head and end. -/
def inLoc : Vector Loc 25 :=
  #v[.reg .mm15, .slot 384, .slot 32, .reg .mm9, .slot 64, .slot 320, .slot 160, .slot 352, .slot 0,
    .slot 128, .slot 192, .slot 448, .slot 288, .slot 832, .slot 544, .slot 480, .slot 224,
    .slot 928, .reg .mm7, .slot 256, .reg .mm12, .slot 512, .reg .mm6, .slot 800, .reg .mm8]

/-- Where lane `i` is after the first round. -/
def outLoc : Vector Loc 25 :=
  #v[.slot 768, .slot 1024, .slot 864, .slot 160, .slot 288, .slot 224, .slot 896, .slot 192,
    .slot 576, .slot 128, .slot 352, .slot 960, .slot 384, .slot 256, .slot 992, .slot 800,
    .slot 320, .slot 448, .slot 64, .reg .mm12, .slot 544, .slot 480, .slot 0, .slot 512, .reg .mm8]

/-- The registers of the column parities at the loop's head and end. -/
def parReg : Vector RegMm 5 := #v[.mm3, .mm10, .mm2, .mm13, .mm4]

/-- Lane `j` of a location, as an atom. -/
def inSym (j : Nat) : Loc → Sym
  | .reg r => .vreg r j
  | .slot o => .load 0 (o + 8 * j) 8

/-- Lane `j` of a location in `S`. -/
def outSym (S : SState) (j : Nat) : Loc → Sym
  | .reg r => vlaneAt ((S.vreg r).getD []) j
  | .slot o => loadSym S.mem 0 (o + 8 * j) 8

/-- The lanes at `L` in the normal form, state `j`. -/
def lanesN (L : Vector Loc 25) (j : Nat) : Vector NF 25 := Vector.ofFn fun i => .atom (inSym j L[i])

/-- The parities in the registers `P` in the normal form, state `j`. -/
def parN (P : Vector RegMm 5) (j : Nat) : Vector NF 5 := Vector.ofFn fun x => .atom (.vreg P[x] j)

/-- The round constant at offset `o` of the table. -/
def rcN (o : Nat) : NF := .atom (.load 1 o 8)

section

variable [Kraken.Labels] (env : Env)

/-- The four states' lanes at `L`, lane `i` of state `j` at `L[i]`. -/
def lanesV (L : Vector Loc 25) : Vector (Vector UInt64 4) 25 :=
  Vector.ofFn fun i => Vector.ofFn fun j => UInt64.ofBitVec ((inSym j L[i]).eval env)

/-- The four states' parities in the registers `P`. -/
def parV (P : Vector RegMm 5) : Vector (Vector UInt64 4) 5 :=
  Vector.ofFn fun x => Vector.ofFn fun j => UInt64.ofBitVec ((Sym.vreg P[x] j).eval env)

omit [Kraken.Labels] in
theorem round_nfOps_rc (r : NF) (a out : Vector NF 25) (c : Vector NF 5) (rc : UInt64) :
    round (nfOps r) 5 a out c rc = round (nfOps r) 5 a out c 0 := rfl

omit [Kraken.Labels] in
/-- Lane `j` of the 4-way round is the round of state `j` (`round_proj_fst`). -/
theorem round_avx2_lane (A : Vector (Vector UInt64 4) 25) (C : Vector (Vector UInt64 4) 5)
    (rc : UInt64) (j : Fin 4) (i : Nat) (h : i < 25) :
    (round avx2Ops 5 A A C rc).1[i][j] = (round u64Ops 5 (proj j A) (proj j A) (proj j C) rc).1[i] := by
  rw [← round_proj_fst, proj_getElem]

theorem rel_lanes (L : Vector Loc 25) (j : Fin 4) :
    ∀ i (h : i < 25), Rel env (lanesN L j)[i] (proj j (lanesV env L))[i] := by
  intro i h
  simp [Rel, lanesN, lanesV, proj, NF.eval]

theorem rel_parities {a : Vector NF 25} {a' : KeccakState} (ha : ∀ i (h : i < 25), Rel env a[i] a'[i])
    (r : NF) : ∀ x (h : x < 5), Rel env (parities (nfOps r) a)[x] (parities u64Ops a')[x] := by
  intro x h
  simp only [parities, xor5, Vector.getElem_ofFn, nfOps_xor, u64Ops_xor]
  exact rel_xor env (rel_xor env (rel_xor env (rel_xor env (ha _ _) (ha _ _)) (ha _ _)) (ha _ _))
    (ha _ _)

/-- **A lane whose normal form is the model's round has the round's value.** -/
theorem lanes_of_nf {s : Sym} {o : Nat} {rc : UInt64} (hrc : env.load 1 o 8 = rc.toBitVec)
    {L : Vector Loc 25} {c : Nat → Vector NF 5} {C : Vector (Vector UInt64 4) 5} (j : Fin 4)
    (hc : ∀ x (h : x < 5), Rel env (c j)[x] (proj j C)[x]) {i : Nat} (h : i < 25)
    (hnf : toNF s = (round (nfOps (rcN o)) 5 (lanesN L j) (lanesN L j) (c j) 0).1[i]) :
    s.eval env = ((round avx2Ops 5 (lanesV env L) (lanesV env L) C rc).1[i][j]).toBitVec := by
  rw [← eval_toNF, hnf, ← round_nfOps_rc (rcN o) _ _ _ rc, round_avx2_lane]
  exact round_rel (show Rel env (rcN o) rc from hrc) (rel_lanes env L j) hc i h

end

end

end ProverAsm.Keccak.X64
