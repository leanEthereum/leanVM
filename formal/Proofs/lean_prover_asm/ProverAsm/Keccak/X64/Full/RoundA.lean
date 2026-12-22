module

public import ProverAsm.Heavy
public import ProverAsm.Keccak.X64.Full.Layout
public meta import ProverAsm.Keccak.X64.Full.Layout
public import ProverAsm.Keccak.X64.Rebase
public meta import ProverAsm.Keccak.X64.Rebase
public import Bridge.ProverX64V3Clmul.Code.Keccak.LanesHashManyFromStateUninit
public meta import Bridge.ProverX64V3Clmul.Code.Keccak.LanesHashManyFromStateUninit

/-!
# The first round of an iteration of the whole-block 4-way Keccak-f loop, through the symbolic executor

The loop's first 194 instructions (`blkA`): θ from the column parities in `parReg`, ρ and π, χ and
ι, the round constant broadcast from offset `16 * k` of rustc's table. `startA k` is the loop's
head in iteration `k < 12`, the lanes at `inLoc`.

- `chainA`: the second round's start describes this round's end (`rebase`), the round writes only
  `fullLim` of the frame and keeps the registers of `keepRegs`;
- `nfA`, `lanesA`: each output lane (at `outLoc`) is the model's round, in the normal form and in
  value;
- `specA`: the machine runs the block from any state `startA k` describes.
-/

namespace ProverAsm.Keccak.X64.Full

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Model.Keccak
open ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit
open LeanVM.Parameters LeanVM.Semantics LeanVM.Fast.Keccak

@[expose] public section

/-- The loop's first round: its first 194 instructions. -/
def blkA : List Directive := fullBlk.take 194

end

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

sym_part a0 := exec blkA (startA 0)
sym_part a1 := exec blkA (startA 1)
sym_part a2 := exec blkA (startA 2)
sym_part a3 := exec blkA (startA 3)
sym_part a4 := exec blkA (startA 4)
sym_part a5 := exec blkA (startA 5)
sym_part a6 := exec blkA (startA 6)
sym_part a7 := exec blkA (startA 7)
sym_part a8 := exec blkA (startA 8)
sym_part a9 := exec blkA (startA 9)
sym_part a10 := exec blkA (startA 10)
sym_part a11 := exec blkA (startA 11)

@[expose] public section

/-- The first round's result in iteration `k`. -/
def outA : Nat → SState
  | 0 => a0.out
  | 1 => a1.out
  | 2 => a2.out
  | 3 => a3.out
  | 4 => a4.out
  | 5 => a5.out
  | 6 => a6.out
  | 7 => a7.out
  | 8 => a8.out
  | 9 => a9.out
  | 10 => a10.out
  | 11 => a11.out
  | _ => base 0

end

/-- **The executor's run of the first round** in each iteration. -/
public theorem runA : ∀ k < 12, exec blkA (startA k) = some (outA k, .fall) := by
  intro k hk
  match k, hk with
  | 0, _ => exact a0.run
  | 1, _ => exact a1.run
  | 2, _ => exact a2.run
  | 3, _ => exact a3.run
  | 4, _ => exact a4.run
  | 5, _ => exact a5.run
  | 6, _ => exact a6.run
  | 7, _ => exact a7.run
  | 8, _ => exact a8.run
  | 9, _ => exact a9.run
  | 10, _ => exact a10.run
  | 11, _ => exact a11.run

/-- **The second round's start describes the first round's end** over the machine's atoms
(`rebase`), the output lanes and round constants there; the run writes only `fullLim` of the frame and
keeps the registers of `keepRegs`. -/
public theorem chainA : ∀ k < 12,
    rebaseOk (outA k) (startB k) = true ∧ (∀ i (h : i < 25), locOk (outA k) outLoc[i] = true) ∧
    (outA k).regions[1]? = some 192 ∧
    (∀ i < 24, loadSym (outA k).mem 1 (8 * i) 8 = .load 1 (8 * i) 8) ∧
    writesWithin (outA k) fullLim = true ∧ keepRegs.all (fun r => (outA k).reg r == some (.reg r)) :=
  by heavy_decide

theorem nfA_beq : ∀ k < 12, ∀ j < 4, ∀ i (h : i < 25),
    NF.beq (toNF (outSym (outA k) j outLoc[i]))
      (round (nfOps (rcN (16 * k))) 5 (lanesN inLoc j) (lanesN inLoc j) (parN parReg j) 0).1[i] :=
  by heavy_decide

/-- **Each output lane's normal form is the model's round.** -/
public theorem nfA (k : Nat) (hk : k < 12) (j : Nat) (hj : j < 4) (i : Nat) (h : i < 25) :
    toNF (outSym (outA k) j outLoc[i]) =
      (round (nfOps (rcN (16 * k))) 5 (lanesN inLoc j) (lanesN inLoc j) (parN parReg j) 0).1[i] :=
  NF.eq_of_beq (nfA_beq k hk j hj i h)

/-- **Each output lane is the 4-way model's round** of the input lanes and parities, with the
round constant at offset `16 * k`. -/
public theorem lanesA [Kraken.Labels] (env : Env) {k : Nat} (hk : k < 12) {rc : UInt64}
    (hrc : env.load 1 (16 * k) 8 = rc.toBitVec) (j : Fin 4) (i : Nat) (h : i < 25) :
    (outSym (outA k) j outLoc[i]).eval env =
      ((round avx2Ops 5 (lanesV env inLoc) (lanesV env inLoc) (parV env parReg) rc).1[i][j]).toBitVec :=
  lanes_of_nf env hrc j (c := parN parReg) (fun x _ => by simp [Rel, parN, parV, proj, NF.eval]) h
    (nfA k hk j j.isLt i h)

/-- **The machine runs the first round** from any state `startA k` describes to the state the
executor computed, at the block's end. -/
public theorem specA [Host] {p : Nat} (hp : Placed code p) {k : Nat} (hk : k < 12) {env : Env}
    (hwf : env.WFRo) {m : MachineData} (hm : Match env (startA k) m) :
    Eventually (step1 Host.exe) (fun st => Match env (outA k) st.data ∧
      st.pc = Host.addrOf (p + fullOff + blkA.length)) ⟨m, Host.addrOf (p + fullOff)⟩ := by
  have hb : blkA.IsInfixAt code fullOff := by
    have := fullBlk_in_code
    rw [← List.take_append_drop 194 fullBlk] at this
    exact this.append.1
  exact NativeRustcX64.Eventually.mono
    (exec_sound_ro (hb.trans hp.1 (by decide)) (runA k hk) hwf (fun _ h => nomatch h) hm)
    fun st ⟨hm', hpc⟩ => ⟨hm', hpc⟩

end ProverAsm.Keccak.X64.Full
