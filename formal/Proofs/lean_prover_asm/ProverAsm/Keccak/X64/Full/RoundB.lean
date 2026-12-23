module

public import ProverAsm.Heavy
public import ProverAsm.Keccak.X64.Full.Layout
public meta import ProverAsm.Keccak.X64.Full.Layout
public import ProverAsm.Keccak.X64.Loop24
public meta import ProverAsm.Keccak.X64.Loop24
public import Bridge.ProverX64V3Clmul.Code.Keccak.LanesHashManyFromStateUninit
public meta import Bridge.ProverX64V3Clmul.Code.Keccak.LanesHashManyFromStateUninit

/-!
# The second round of an iteration of the whole-block 4-way Keccak-f loop, through the symbolic executor

The loop's last 245 instructions (`blkB`): the column parities of the first round's output, θ, ρ
and π, χ and ι with the round constant at offset `16 * k + 8`, the parities of its own output into
`parReg` for the next iteration, then `RDI += 16` and the loop's branch. `startB k` has the lanes
where the first round leaves them (`outLoc`).

- `chainB`: the next iteration's head describes this round's end (`rebase`);
- `nfB_beq`: each output lane (at `inLoc`) is the model's round from the input's parities (`Loop24.modelB`), each
  parity register the parities of the output, in the normal form.

`Keccak.X64.Loop24` runs the round on the machine from these (`specB`, `lanesB`, `parsB`).
-/

namespace ProverAsm.Keccak.X64.Full

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Model.Keccak
open ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit
open LeanVM.Parameters LeanVM.Semantics LeanVM.Fast.Keccak

@[expose] public section

/-- The loop's second round: its instructions after the first 194. -/
def blkB : List Directive := fullBlk.drop 194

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

end

/-- **The executor's run of the second round** in each iteration. -/
public theorem runB : ∀ k < 12, exec blkB (startB k) = some (outB k, .cond (.lit (k != 11)) fullLabel) := by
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

/-- **Each output lane's and parity register's normal form is the model's round.** -/
public theorem nfB_beq : ∀ k < 12, ∀ j < 4,
    (∀ i (h : i < 25), NF.beq (toNF (outSym (outB k) j inLoc[i])) (Loop24.modelB outLoc k j).1[i]) ∧
    ∀ x (h : x < 5), NF.beq (toNF (vlaneAt (((outB k).vreg parReg[x]).getD []) j))
      (parities (nfOps .zero) (Loop24.modelB outLoc k j).1)[x] :=
  by heavy_decide

end ProverAsm.Keccak.X64.Full
