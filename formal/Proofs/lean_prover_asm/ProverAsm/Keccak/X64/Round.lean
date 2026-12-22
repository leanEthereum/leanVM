module

public import ProverAsm.Heavy
public import ProverAsm.Keccak.X64.Norm
public meta import ProverAsm.Keccak.X64.Norm
public import Bridge.ProverX64V3Clmul.Code.Keccak.LanesHashManyFromStateUninit
public meta import Bridge.ProverX64V3Clmul.Code.Keccak.LanesHashManyFromStateUninit

/-!
# A round of the `x86v3clmul` tier's 4-way Keccak-f, through the symbolic executor

`keccak256_x86v3clmul::lanes::hash_many_from_state_uninit` permutes four Keccak states at once, a
YMM register or a 32-byte stack slot holding one lane of each (`ProverAsm.Model.Keccak.avx2Ops`).
Its round loop `.LBB203_66` (block `b51` of the ingested code) runs two rounds an iteration. Its
first 191 instructions (`roundBlk`) are the first of them: θ from the column parities it keeps in
registers, ρ and π, χ and ι, the round constant broadcast from rustc's table.

`startS` is the loop's head as the executor sees it: region 0 the stack frame from the aligned RSP,
region 1 the round constants at RDX with RCX at 8 (the first round's), regions 2 and 3 the byte
masks `vpshufb` rotates with (`.LCPI203_0`, `.LCPI203_1`), the input lanes and parities in the
registers the loop reads them from. `inSym` names where input lane `i` is (`inLoc`), `outSym` where
the round leaves output lane `i` (`outLoc`).

- `round_nf`: each output lane's normal form (`toNF`) is the model's round over `nfOps`, a closed
  computation;
- `round_lanes`: each output lane's value is lane `i` of `round avx2Ops 5` on the input lanes and
  parities, with the round constant at RDX, and `round_lanes_spec` the specification's round
  `roundLanes` of each of the four states when the parities are the input's;
- `round_spec`: the machine runs the block from any state `startS` describes to a state the
  executor's result describes.
-/

namespace ProverAsm.Keccak.X64

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Model.Keccak
open ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit
open LeanVM.Parameters LeanVM.Semantics LeanVM.Fast.Keccak

@[expose] public section

/-- The loop's first round: the first 191 instructions of `.LBB203_66`. -/
def roundBlk : List Directive := b51.take 191

/-- A vector register whose lanes are its atoms. -/
def vin (r : RegMm) (S : SState) : SState := S.setVReg r (mkLanes 8 (Sym.vreg r))

/-- The loop's head. -/
def startS : SState :=
  (((initRo [1, 2, 3] [1056, 192, 32, 32] [(.rsp, .ptr 0 0), (.rcx, .lit 8), (.rdx, .ptr 1 0)]
      (labels := [(".LCPI203_0", 2), (".LCPI203_1", 3)])).withBound (alignFact 0 32).1
      (alignFact 0 32).2 |>.withBound (alignFact 2 32).1 (alignFact 2 32).2
      |>.withBound (alignFact 3 32).1 (alignFact 3 32).2
      |>.withKnownBytes 2 0 8 (.lit 0x0605040302010007) |>.withKnownBytes 2 8 8 (.lit 0x0e0d0c0b0a09080f)
      |>.withKnownBytes 2 16 8 (.lit 0x0605040302010007)
      |>.withKnownBytes 2 24 8 (.lit 0x0e0d0c0b0a09080f)
      |>.withKnownBytes 3 0 8 (.lit 0x0007060504030201) |>.withKnownBytes 3 8 8 (.lit 0x080f0e0d0c0b0a09)
      |>.withKnownBytes 3 16 8 (.lit 0x0007060504030201)
      |>.withKnownBytes 3 24 8 (.lit 0x080f0e0d0c0b0a09))
    |> vin .mm3 |> vin .mm10 |> vin .mm2 |> vin .mm13 |> vin .mm4 |> vin .mm15 |> vin .mm7
    |> vin .mm8 |> vin .mm9 |> vin .mm6 |> vin .mm12)

end

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

sym_part rnd := exec roundBlk startS

@[expose] public section

/-- Where a lane of the four states is: a vector register or a 32-byte stack slot. -/
inductive Loc where
  | reg (r : RegMm)
  | slot (off : Nat)

/-- Where input lane `i` is at the loop's head. -/
def inLoc : Vector Loc 25 :=
  #v[.reg .mm15, .slot 384, .slot 32, .reg .mm9, .slot 64, .slot 320, .slot 160, .slot 352, .slot 0,
    .slot 128, .slot 192, .slot 448, .slot 288, .slot 832, .slot 544, .slot 480, .slot 224,
    .slot 928, .reg .mm7, .slot 256, .reg .mm12, .slot 512, .reg .mm6, .slot 800, .reg .mm8]

/-- Where output lane `i` is after the round. -/
def outLoc : Vector Loc 25 :=
  #v[.slot 768, .slot 1024, .slot 864, .slot 160, .slot 288, .slot 224, .slot 896, .slot 192,
    .slot 576, .slot 128, .slot 352, .slot 960, .slot 384, .slot 256, .slot 992, .slot 800,
    .slot 320, .slot 448, .slot 64, .reg .mm12, .slot 544, .slot 480, .slot 0, .slot 512, .reg .mm8]

/-- The registers of the column parities at the loop's head. -/
def parReg : Vector RegMm 5 := #v[.mm3, .mm10, .mm2, .mm13, .mm4]

/-- Lane `j` of an input location. -/
def inSym (j : Nat) : Loc → Sym
  | .reg r => .vreg r j
  | .slot o => .load 0 (o + 8 * j) 8

/-- Lane `j` of an output location in `S`. -/
def outSym (S : SState) (j : Nat) : Loc → Sym
  | .reg r => vlaneAt ((S.vreg r).getD []) j
  | .slot o => loadSym S.mem 0 (o + 8 * j) 8

/-- The input lanes in the normal form, state `j`. -/
def aN (j : Nat) : Vector NF 25 := Vector.ofFn fun i => .atom (inSym j inLoc[i])

/-- The input parities in the normal form, state `j`. -/
def cN (j : Nat) : Vector NF 5 := Vector.ofFn fun x => .atom (.vreg parReg[x] j)

/-- The round constant, the qword at RDX. -/
def rcN : NF := .atom (.load 1 0 8)

end

theorem round_nf_beq : ∀ j < 4, ∀ i (h : i < 25),
    NF.beq (toNF (outSym rnd.out j outLoc[i])) (round (nfOps rcN) 5 (aN j) (aN j) (cN j) 0).1[i] :=
  by heavy_decide

/-- **Each output lane's normal form is the model's round.** -/
public theorem round_nf (j : Nat) (hj : j < 4) (i : Nat) (h : i < 25) :
    toNF (outSym rnd.out j outLoc[i]) = (round (nfOps rcN) 5 (aN j) (aN j) (cN j) 0).1[i] :=
  NF.eq_of_beq (round_nf_beq j hj i h)

section

variable [Kraken.Labels] (env : Env)

/-- The four states' input lanes, lane `i` of state `j` at `inLoc i`. -/
@[expose] public def inA : Vector (Vector UInt64 4) 25 :=
  Vector.ofFn fun i => Vector.ofFn fun j => UInt64.ofBitVec ((inSym j inLoc[i]).eval env)

/-- The four states' input parities. -/
@[expose] public def inC : Vector (Vector UInt64 4) 5 :=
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

/-- **Each output lane is the 4-way model's round** of the input lanes and parities, with the
round constant at RDX. -/
public theorem round_lanes {rc : UInt64} (hrc : env.load 1 0 8 = rc.toBitVec) (j : Fin 4) (i : Nat)
    (h : i < 25) :
    (outSym rnd.out j outLoc[i]).eval env = ((round avx2Ops 5 (inA env) (inA env) (inC env)
      rc).1[i][j]).toBitVec := by
  rw [← eval_toNF, round_nf j j.isLt i h, ← round_nfOps_rc rcN _ _ _ rc, round_avx2_lane]
  refine round_rel (show Rel env rcN rc from hrc) (fun i' h' => ?_) (fun x h' => ?_) i h
  · simp [Rel, aN, inA, proj, NF.eval]
  · simp [Rel, cN, inC, proj, NF.eval]

/-- **When the parities are the input's, each output lane is the specification's round**
(`roundLanes`) of each of the four states. -/
public theorem round_lanes_spec {rc : UInt64} (hrc : env.load 1 0 8 = rc.toBitVec)
    (hc : inC env = parities avx2Ops (inA env)) (j : Fin 4) (i : Nat) (h : i < 25) :
    (outSym rnd.out j outLoc[i]).eval env = ((roundLanes (proj j (inA env)) rc)[i]).toBitVec := by
  rw [round_lanes env hrc j i h, round_avx2_lane, hc, parities_proj, round_u64_fst]

end

/-- **The machine runs the round** from any state `startS` describes, placed as the ingested
code places it, to a state the executor's result describes, at the block's end. -/
public theorem round_spec [Host] {k : Nat} (hp : Placed code k) {env : Env} (hwf : env.WFRo)
    {m : MachineData} (hm : Match env startS m) :
    Eventually (step1 Host.exe) (fun st => Match env rnd.out st.data ∧
      st.pc = Host.addrOf (k + b51Offset + roundBlk.length)) ⟨m, Host.addrOf (k + b51Offset)⟩ := by
  have hb : roundBlk.IsInfixAt code b51Offset := by
    have := b51_in_code
    rw [← List.take_append_drop 191 b51] at this
    exact this.append.1
  have hk := hb.trans hp.1 (by decide)
  exact NativeRustcX64.Eventually.mono (exec_sound_ro hk rnd.run hwf (fun _ h => nomatch h) hm)
    fun st ⟨hm', hpc⟩ => ⟨hm', hpc⟩

end ProverAsm.Keccak.X64
