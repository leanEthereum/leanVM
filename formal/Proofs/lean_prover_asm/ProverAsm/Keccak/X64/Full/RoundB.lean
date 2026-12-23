module

public import ProverAsm.Heavy
public import ProverAsm.Keccak.X64.Full.Layout
public meta import ProverAsm.Keccak.X64.Full.Layout
public import ProverAsm.Keccak.X64.Rebase
public meta import ProverAsm.Keccak.X64.Rebase
public import Bridge.ProverX64V3Clmul.Code.Keccak.LanesHashManyFromStateUninit
public meta import Bridge.ProverX64V3Clmul.Code.Keccak.LanesHashManyFromStateUninit

/-!
# The second round of an iteration of the whole-block 4-way Keccak-f loop, through the symbolic executor

The loop's last 245 instructions (`blkB`): the column parities of the first round's output, θ, ρ
and π, χ and ι with the round constant at offset `16 * k + 8`, the parities of its own output into
`parReg` for the next iteration, then `RDI += 16` and the loop's branch. `startB k` has the lanes
where the first round leaves them (`outLoc`).

- `chainB`: the next iteration's head describes this round's end (`rebase`);
- `nfB`, `nfParB`, `lanesB`, `parsB`: each output lane (at `inLoc`) is the model's round from the
  input's parities, each parity register the parities of the output;
- `specB`: the machine runs the block, and branches back to the loop's head unless `k = 11`.
-/

namespace ProverAsm.Keccak.X64.Full

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Model.Keccak
open ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit
open LeanVM.Parameters LeanVM.Semantics LeanVM.Fast.Keccak

@[expose] public section

/-- The loop's second round: its instructions after the first 194. -/
def blkB : List Directive := fullBlk.drop 194

/-- The loop's branch after iteration `k`: back to its head unless `k = 11`. -/
def exitB (k : Nat) : Exit := .cond (.lit (k != 11)) fullLabel

end

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

sym_part b0 := exec blkB (startB 0)
sym_part b1 := exec blkB (startB 1)
sym_part b2 := exec blkB (startB 2)
sym_part b3 := exec blkB (startB 3)
sym_part b4 := exec blkB (startB 4)
sym_part b5 := exec blkB (startB 5)
sym_part b6 := exec blkB (startB 6)
sym_part b7 := exec blkB (startB 7)
sym_part b8 := exec blkB (startB 8)
sym_part b9 := exec blkB (startB 9)
sym_part b10 := exec blkB (startB 10)
sym_part b11 := exec blkB (startB 11)

@[expose] public section

/-- The second round's result in iteration `k`. -/
def outB : Nat → SState
  | 0 => b0.out
  | 1 => b1.out
  | 2 => b2.out
  | 3 => b3.out
  | 4 => b4.out
  | 5 => b5.out
  | 6 => b6.out
  | 7 => b7.out
  | 8 => b8.out
  | 9 => b9.out
  | 10 => b10.out
  | 11 => b11.out
  | _ => base 0

/-- The second round's input lanes in the normal form, state `j`. -/
def lanesBN (j : Nat) : Vector NF 25 := lanesN outLoc j

/-- The model's second round in the normal form, state `j`. -/
def modelB (k j : Nat) : Vector NF 25 × Vector NF 5 :=
  round (nfOps (rcN (16 * k + 8))) 5 (lanesBN j) (lanesBN j) (parities (nfOps .zero) (lanesBN j)) 0

end

/-- **The executor's run of the second round** in each iteration. -/
public theorem runB : ∀ k < 12, exec blkB (startB k) = some (outB k, exitB k) := by
  intro k hk
  match k, hk with
  | 0, _ => exact b0.run
  | 1, _ => exact b1.run
  | 2, _ => exact b2.run
  | 3, _ => exact b3.run
  | 4, _ => exact b4.run
  | 5, _ => exact b5.run
  | 6, _ => exact b6.run
  | 7, _ => exact b7.run
  | 8, _ => exact b8.run
  | 9, _ => exact b9.run
  | 10, _ => exact b10.run
  | 11, _ => exact b11.run

/-- **The next iteration's head (after the loop at `k = 11`) describes the second round's end**
over the machine's atoms (`rebase`), the output lanes, parities and round constants there, and the
run writes only `fullLim` of the frame and keeps the registers of `keepRegs`. -/
public theorem chainB : ∀ k < 12,
    rebaseOk (outB k) (startA (k + 1)) = true ∧ (∀ i (h : i < 25), locOk (outB k) inLoc[i] = true) ∧
    (∀ x (h : x < 5), ((outB k).vreg parReg[x]).isSome = true) ∧
    (outB k).regions[1]? = some 192 ∧
    (∀ i < 24, loadSym (outB k).mem 1 (8 * i) 8 = .load 1 (8 * i) 8) ∧
    writesWithin (outB k) fullLim = true ∧ keepRegs.all (fun r => (outB k).reg r == some (.reg r)) :=
  by heavy_decide

theorem nfB_beq : ∀ k < 12, ∀ j < 4,
    (∀ i (h : i < 25), NF.beq (toNF (outSym (outB k) j inLoc[i])) (modelB k j).1[i]) ∧
    ∀ x (h : x < 5), NF.beq (toNF (vlaneAt (((outB k).vreg parReg[x]).getD []) j))
      (parities (nfOps .zero) (modelB k j).1)[x] :=
  by heavy_decide

/-- **Each output lane's normal form is the model's round.** -/
public theorem nfB (k : Nat) (hk : k < 12) (j : Nat) (hj : j < 4) (i : Nat) (h : i < 25) :
    toNF (outSym (outB k) j inLoc[i]) = (modelB k j).1[i] :=
  NF.eq_of_beq ((nfB_beq k hk j hj).1 i h)

/-- **Each parity register's normal form is the parities of the output.** -/
public theorem nfParB (k : Nat) (hk : k < 12) (j : Nat) (hj : j < 4) (x : Nat) (h : x < 5) :
    toNF (vlaneAt (((outB k).vreg parReg[x]).getD []) j) = (parities (nfOps .zero) (modelB k j).1)[x] :=
  NF.eq_of_beq ((nfB_beq k hk j hj).2 x h)

section

variable [Kraken.Labels] (env : Env)

/-- The second round's value: the 4-way model's round of the first round's lanes, from their
parities. -/
public abbrev roundBV (rc : UInt64) : Vector (Vector UInt64 4) 25 × Vector (Vector UInt64 4) 5 :=
  round avx2Ops 5 (lanesV env outLoc) (lanesV env outLoc) (parities avx2Ops (lanesV env outLoc)) rc

theorem rel_parB (j : Fin 4) : ∀ x (h : x < 5),
    Rel env (parities (nfOps .zero) (lanesBN j))[x] (proj j (parities avx2Ops (lanesV env outLoc)))[x] := by
  intro x h
  rw [parities_proj]
  exact rel_parities env (rel_lanes env outLoc j) _ x h

/-- **Each output lane is the 4-way model's round** of the first round's lanes. -/
public theorem lanesB {k : Nat} (hk : k < 12) {rc : UInt64}
    (hrc : env.load 1 (16 * k + 8) 8 = rc.toBitVec) (j : Fin 4) (i : Nat) (h : i < 25) :
    (outSym (outB k) j inLoc[i]).eval env = ((roundBV env rc).1[i][j]).toBitVec :=
  lanes_of_nf env hrc j (c := fun j => parities (nfOps .zero) (lanesBN j)) (rel_parB env j) h
    (nfB k hk j j.isLt i h)

/-- **Each parity register holds the parities of the output.** -/
public theorem parsB {k : Nat} (hk : k < 12) {rc : UInt64}
    (hrc : env.load 1 (16 * k + 8) 8 = rc.toBitVec) (j : Fin 4) (x : Nat) (h : x < 5) :
    (vlaneAt (((outB k).vreg parReg[x]).getD []) j).eval env =
      ((parities avx2Ops (roundBV env rc).1)[x][j]).toBitVec := by
  rw [← eval_toNF, nfParB k hk j j.isLt x h, ← proj_getElem, parities_proj]
  refine rel_parities env (fun i hi => ?_) _ x h
  rw [proj_getElem, roundBV, round_avx2_lane, modelB, ← round_nfOps_rc _ _ _ _ rc]
  exact round_rel (show Rel env (rcN (16 * k + 8)) rc from hrc) (rel_lanes env outLoc j)
    (rel_parB env j) i hi

end

/-- **The machine runs the second round** from any state `startB k` describes to the state the
executor computed, and branches as `exitB k`. -/
public theorem specB [Host] {p : Nat} (hp : Placed code p) {k : Nat} (hk : k < 12) {env : Env}
    (hwf : env.WFRo) {m : MachineData} (hm : Match env (startB k) m) :
    Eventually (step1Env env Host.exe) (fun st => Match env (outB k) st.data ∧
      PcOk env (exitB k) (Host.addrOf (p + fullOff + 194 + blkB.length)) st)
      ⟨m, Host.addrOf (p + fullOff + 194)⟩ := by
  have hb : blkB.IsInfixAt code (fullOff + 194) := by
    have := fullBlk_in_code
    rw [← List.take_append_drop 194 fullBlk] at this
    have h2 := this.append.2
    rwa [List.length_take, Nat.min_eq_left (by rw [fullBlk_length]; decide)] at h2
  have hne : blkB ≠ [] := by
    intro h
    have h' := congrArg List.length h
    rw [blkB, List.length_drop, fullBlk_length] at h'
    exact absurd h' (by decide)
  have := exec_soundE (hb.trans hp.1 hne) (runB k hk) hwf (fun _ h => nomatch h) hm
  simpa only [Nat.add_assoc] using this

end ProverAsm.Keccak.X64.Full
