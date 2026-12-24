module

public import ProverAsm.Heavy
public import ProverAsm.Keccak.X64.RoundA
public meta import ProverAsm.Keccak.X64.RoundA

/-!
# The last two rounds of the 4-way Keccak-f, after the loop, through the symbolic executor

The block after the loop (`postBlk`) starts where the loop's head would in iteration 11
(`startA 11`): the lanes at `inLoc`, the column parities in `parReg`. It runs round 22 whole and
round 23 on its first row, the round constants broadcast from `rcLabel22` and `rcLabel23`, and
stores the first four lanes of each state, the 32 bytes of state `j` from `32 * j` of the output
(region 6, whose address the frame holds at `outPtrOff`). It then goes on with the next group of
states (`exitC`).

- `nfC`: each stored lane's normal form is the model's two rounds over `nfOps`, a closed
  computation;
- `lanesC`: each stored lane's value is lane `i` of state `j` of the two rounds of the 4-way model
  on the input lanes and parities (`roundCV`);
- `specC`: the machine runs the block from any state `startA 11` describes to the state the
  executor computed.
-/

namespace ProverAsm.Keccak.X64

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Model.Keccak
open ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit
open LeanVM.Parameters LeanVM.Semantics LeanVM.Fast.Keccak

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

sym_part c := exec postBlk (startA 11)

@[expose] public section

/-- The state after the block. -/
abbrev outC : SState := c.out

/-- How the block ends: on to the next group of states, or out of the function's loop. -/
abbrev exitC : Exit := c.exit

/-- Round constant `i`, a literal lane. -/
def rcLit (i : Nat) : NF := .atom (.lit (keccakRC.getD i 0).toNat)

/-- Round 22 of the model in the normal form, state `j`, from the parities in `parReg` (`nfOps`
ignores the round constant's word). -/
def model22 (j : Nat) : Vector NF 25 :=
  (round (nfOps (rcLit 22)) 5 (lanesN inLoc j) (lanesN inLoc j) (parN parReg j) (keccakRC.getD 22 0)).1

/-- The model's last two rounds in the normal form, state `j`: round 23 from round 22's output's
parities. -/
def modelC (j : Nat) : Vector NF 25 :=
  (round (nfOps (rcLit 23)) 5 (model22 j) (model22 j) (parities (nfOps .zero) (model22 j))
    (keccakRC.getD 23 0)).1

end

/-- **The executor's run of the block after the loop.** -/
public theorem runC : exec postBlk (startA 11) = some (outC, exitC) := c.run

theorem nfC_beq : ∀ j < 4, ∀ i (h : i < 4),
    NF.beq (toNF (loadSym outC.mem 6 (32 * j + 8 * i) 8)) ((modelC j)[i]'(by omega)) :=
  by heavy_decide

/-- **Each stored lane's normal form is the model's two rounds.** -/
public theorem nfC {j : Nat} (hj : j < 4) {i : Nat} (hi : i < 4) :
    toNF (loadSym outC.mem 6 (32 * j + 8 * i) 8) = (modelC j)[i] :=
  NF.eq_of_beq (nfC_beq j hj i hi)

/-- The block writes only `postLim`: its slots of the frame and the output. -/
public theorem writesC : writesWithin outC postLim = true := by heavy_decide

/-- **How the block hands over to the next group**: the stack pointer at the frame, RBP, RDI, R8,
RSI, RBX and R14 kept, R11 advanced by RBX, the output's address at `outPtrOff` RAX, the next
group's input pointers (672 to 696, 736 to 752) advanced by RBX; then on to the next group
(`.LLanesHashManyFromStateUninit_4`) while R14 is not zero. -/
public theorem outC_next : outC.reg .rsp = some (.ptr 0 0) ∧
    outC.reg .r11 = some (.bin .add .W64 (.reg .rbx) (.reg .r11)) ∧
    (∀ r ∈ [Reg64.rbp, .rdi, .r8, .rsi, .rbx, .r14], outC.reg r = some (.reg r)) ∧
    loadSym outC.mem 0 outPtrOff 8 = .reg .rax ∧
    (∀ o ∈ [672, 680, 688, 696, 736, 744, 752],
      loadSym outC.mem 0 o 8 = .bin .add .W64 (.reg .rbx) (.load 0 o 8)) ∧
    exitC = .cond (.not (.cmp .eq .W64 (.bin .and .W64 (.reg .r14) (.reg .r14)) (.lit 0)))
      ".LLanesHashManyFromStateUninit_4" := by
  heavy_decide

section

variable [Kraken.Labels] (env : Env)

/-- The last two rounds' value: round 22 of the 4-way model from the lanes and parities, round 23
from its output's parities. -/
@[expose] public def roundCV : Vector (Vector UInt64 4) 25 :=
  let r := (round avx2Ops 5 (lanesV env inLoc) (lanesV env inLoc) (parV env parReg) (keccakRC.getD 22 0)).1
  (round avx2Ops 5 r r (parities avx2Ops r) (keccakRC.getD 23 0)).1

theorem rel_rcLit (i : Nat) : Rel env (rcLit i) (keccakRC.getD i 0) := by
  unfold Rel rcLit
  generalize keccakRC.getD i 0 = x
  show BitVec.ofNat 64 x.toNat = x.toBitVec
  simp

/-- **Each stored lane is the 4-way model's last two rounds**, lane `i` of state `j`. -/
public theorem lanesC (j : Fin 4) {i : Nat} (hi : i < 4) :
    (loadSym outC.mem 6 (32 * j + 8 * i) 8).eval env = ((roundCV env)[i][j]).toBitVec := by
  have h1 : ∀ i (h : i < 25),
      Rel env (model22 j)[i]
        (proj j (round avx2Ops 5 (lanesV env inLoc) (lanesV env inLoc) (parV env parReg)
          (keccakRC.getD 22 0)).1)[i] := by
    intro i h
    rw [proj_getElem, round_avx2_lane]
    exact round_rel (rel_rcLit env 22) (rel_lanes env inLoc j)
      (fun x _ => by simp [Rel, parN, parV, proj, NF.eval]) i h
  rw [← eval_toNF, nfC j.isLt hi]
  rw [roundCV, round_avx2_lane, modelC]
  refine round_rel (rel_rcLit env 23) h1 (fun x h => ?_) i (by omega)
  rw [parities_proj]
  exact rel_parities env h1 _ x h

end

/-- **The machine runs the block after the loop** from any state `startA 11` describes to the
state the executor computed, and goes on as `exitC`. -/
public theorem specC [Host] {p : Nat} (hp : Placed code p) {env : Env} (hwf : env.WFRo)
    {m : MachineData} (hm : Match env (startA 11) m) :
    Eventually (step1Env env Host.exe) (fun st => Match env outC st.data ∧
      PcOk env exitC (Host.addrOf (p + postOff + postBlk.length)) st)
      ⟨m, Host.addrOf (p + postOff)⟩ :=
  exec_soundE (postBlk_in_code.trans hp.1 (by decide)) runC hwf (fun _ h => nomatch h) hm

end ProverAsm.Keccak.X64
