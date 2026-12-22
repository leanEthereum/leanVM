module

public import ProverAsm.Keccak.X64.Norm

/-!
# The loop of the `x86v3clmul` tier's 4-way Keccak-f, as the symbolic executor sees it

`keccak256_x86v3clmul::lanes::hash_many_from_state_uninit` permutes four Keccak states at once, a
YMM register or a 32-byte stack slot holding one lane of each (`ProverAsm.Model.Keccak.avx2Ops`).
Its loop `.LBB169_66` (block `b51` of the ingested code) runs two rounds an iteration, 11
iterations (`ProverAsm.Model.Keccak.permuteFirstRow`'s pairs, the last two rounds after the loop):
`RoundA` the first round of an iteration, `RoundB` the second.

`base k` is the state both rounds start from in iteration `k`: region 0 the stack frame from the
aligned RSP, region 1 the round constants at RDX with RCX at `8 + 16 * k`, regions 2 and 3 the byte
masks `vpshufb` rotates with (`.LCPI169_0`, `.LCPI169_1`). `inLoc` is where the lanes are at the
loop's head (and at its end), `outLoc` where the first round leaves them; `parReg` holds the column
parities at the loop's head. `lanes_of_nf`: a lane whose normal form is the model's round has the
value of the round on words.
-/

namespace ProverAsm.Keccak.X64

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Model.Keccak
open LeanVM.Parameters LeanVM.Semantics LeanVM.Fast.Keccak

@[expose] public section

/-- A vector register whose lanes are its atoms. -/
def vin (r : RegMm) (S : SState) : SState := S.setVReg r (mkLanes 8 (Sym.vreg r))

/-- The four lanes of the 32-byte stack slot at `o`. -/
def slotL (o : Nat) : List Sym := (List.range 4).map fun j => .load 0 (o + 8 * j) 8

/-- Iteration `k`'s state before either round. -/
def base (k : Nat) : SState :=
  initRo [1, 2, 3] [1472, 192, 32, 32] [(.rsp, .ptr 0 0), (.rcx, .lit (8 + 16 * k)), (.rdx, .ptr 1 0)]
      (labels := [(".LCPI169_0", 2), (".LCPI169_1", 3)])
    |>.withBound (alignFact 0 32).1 (alignFact 0 32).2
    |>.withBound (alignFact 2 32).1 (alignFact 2 32).2
    |>.withBound (alignFact 3 32).1 (alignFact 3 32).2
    |>.withKnownBytes 2 0 8 (.lit 0x0605040302010007) |>.withKnownBytes 2 8 8 (.lit 0x0e0d0c0b0a09080f)
    |>.withKnownBytes 2 16 8 (.lit 0x0605040302010007) |>.withKnownBytes 2 24 8 (.lit 0x0e0d0c0b0a09080f)
    |>.withKnownBytes 3 0 8 (.lit 0x0007060504030201) |>.withKnownBytes 3 8 8 (.lit 0x080f0e0d0c0b0a09)
    |>.withKnownBytes 3 16 8 (.lit 0x0007060504030201) |>.withKnownBytes 3 24 8 (.lit 0x080f0e0d0c0b0a09)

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

/-- The parities in `parReg` in the normal form, state `j`. -/
def parN (j : Nat) : Vector NF 5 := Vector.ofFn fun x => .atom (.vreg parReg[x] j)

/-- The round constant at offset `o` of the table. -/
def rcN (o : Nat) : NF := .atom (.load 1 o 8)

section

variable [Kraken.Labels] (env : Env)

/-- The four states' lanes at `L`, lane `i` of state `j` at `L[i]`. -/
def lanesV (L : Vector Loc 25) : Vector (Vector UInt64 4) 25 :=
  Vector.ofFn fun i => Vector.ofFn fun j => UInt64.ofBitVec ((inSym j L[i]).eval env)

/-- The four states' parities in `parReg`. -/
def parV : Vector (Vector UInt64 4) 5 :=
  Vector.ofFn fun x => Vector.ofFn fun j => UInt64.ofBitVec ((Sym.vreg parReg[x] j).eval env)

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
