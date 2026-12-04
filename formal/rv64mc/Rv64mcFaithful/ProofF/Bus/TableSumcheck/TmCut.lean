/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.TmCut

  **`table_sumcheck`'s terminal loop, its cut** (`campaign/faithful/maps/table_sumcheck.md`, "Cut predicates and
  invariants", `TM k`): the loop's fixed data `Tf` (the zip `X` of tables, rows, bus forms and weights, the frame's
  pointers), the terminal's fold `tacc` and the top `ttau`, the loop's own writes `YT` (its stack, the heap outside
  the blocks in use, the allocator's static, the spills and the result scratch), the reads `TRd` that hold at every
  memory agreeing with the loop's entry outside `YT`, and the cut `TM` at label 1235.

  ## Main definitions

  * `Tf`, `tacc`, `tcost`, `ttau`, `YT`, `Kt`, `TRd`, `TmH`, `TM`

  ## Main results

  * `tacc_succ`, `ttau_succ`, `YT.mono`, `Kt.trans`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.TmHead
import Rv64mcFaithful.ProofF.Bus.TableSumcheck.FpDot
import Rv64mcFaithful.ProofF.Bus.TableSumcheck.TmFree
import Rv64mcFaithful.ProofF.Bus.TableSumcheck.FmAlloc
import Rv64mcFaithful.ProofF.Bus.TableSumcheck.EvLoop
import Rv64mcFaithful.ProofF.Bus.TableSumcheck.TermMul
import Rv64mcFaithful.ProofF.Bus.TableSumcheck.TermRed
import Rv64mcFaithful.ProofF.Bus.TableSumcheck.ModelL
import Rv64mcFaithful.ProofF.Bus.TableSumcheck.RowCut

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Shared.Contracts (ESliceH)

/-- **The terminal loop's fixed data**: the zip `X` of tables, rows, bus forms and weights, the constraint and form
powers; the frame's pointers (tables `TP`, `N_CONSTRAINTS` `NP`, the constraint powers' length `CL` and pointer
`CP`, weights `WP`, rows `RP`, bus forms `FP`, form powers `PP`, `PN`, the word `A30` at the frame's `0x30`); table
`k`'s evaluations' buffer `cp k`, its forms' buffer `fP k` and form `j`'s blocks `bss k j`; the blocks in use `lv0`,
the top `τ0` and the memory `M0` at the loop's entry. -/
structure Tf where
  X : List (((Model.TableRust × (List E × List E)) × List Form) × E)
  cps : List E
  fps : List E
  TP : Word
  NP : Word
  CL : Word
  CP : Word
  WP : Word
  RP : Word
  FP : Word
  PP : Word
  PN : Word
  A30 : Word
  cp : Nat → Word
  fP : Nat → Word
  bss : Nat → Nat → List Hole
  lv0 : List Hole
  τ0 : Nat
  M0 : MachineState

/-- The terminal and the constraint powers' cursor after `k` tables. -/
def tacc (c : Tf) (k : Nat) : E × Nat := (c.X.take k).foldl (termStep c.cps c.fps) (0, 0)

theorem tacc_succ (c : Tf) {k : Nat} (hk : k < c.X.length) :
    tacc c (k + 1) = termStep c.cps c.fps (tacc c k) c.X[k] := by
  unfold tacc
  rw [List.take_succ_eq_append_getElem hk, List.foldl_append]
  rfl

/-- A table's cost: `JUMP`'s constraints' buffer and the forms' values' buffer (`tableSumcheckP`'s summand). -/
def tcost (x : ((Model.TableRust × (List E × List E)) × List Form) × E) : Nat :=
  (if x.1.1.1.opcode = 4 then alignSize 32 else 0) + allocP (GenF.Layouts.E.byteSize * x.1.2.length)

/-- The top after `k` tables. -/
def ttau (c : Tf) (k : Nat) : Nat := c.τ0 + ((c.X.take k).map tcost).sum

theorem ttau_succ (c : Tf) {k : Nat} (hk : k < c.X.length) : ttau c (k + 1) = ttau c k + tcost c.X[k] := by
  unfold ttau
  rw [List.take_succ_eq_append_getElem hk, List.map_append, List.sum_append]
  simp [Nat.add_assoc]

/-- **What the loop writes**, with `lv` in use: the heap outside `lv`, the allocator's static and the stack below
`sp` (`StepW`), the spills at the frame's `0x180` to `0x190` and the result scratch at `0x198` to `0x1b0`. -/
def YT (env : EnvH) (top : Word) (lv : List Hole) (y : Word) : Prop :=
  StepW env lv (top + 18446744073709551040#64) y ∨ (top.toNat - 192 ≤ y.toNat ∧ y.toNat < top.toNat - 144)

theorem YT.mono {env : EnvH} {top : Word} {lv lv' : List Hole} {y : Word} (h : YT env top lv' y)
    (hl : ∀ b ∈ lv, b ∈ lv') : YT env top lv y := by
  rcases h with h | h
  · exact .inl (stepW_lv h hl)
  · exact .inr h

/-- **The entry memory kept** outside the loop's writes (the loop writes nothing of `Out`, so `Out` is not
excepted: the inputs it reads may share bytes with the output slot, which only the exits write). -/
def Kt (env : EnvH) (top : Word) (_Out : Word → Prop) (c : Tf) (M : MachineState) : Prop :=
  ∀ y, ¬ (YT env top c.lv0 y ∨ False) → M.getMem y = c.M0.getMem y

/-- `Kt` after a run writing inside the loop's writes. -/
theorem Kt.trans {env : EnvH} {top : Word} {Out : Word → Prop} {c : Tf} {M M' : MachineState}
    (h : Kt env top Out c M) (h' : ∀ y, ¬ (YT env top c.lv0 y ∨ False) → M'.getMem y = M.getMem y) :
    Kt env top Out c M' := fun y hy => (h' y hy).trans (h y hy)

/-- **The loop's reads at `M`**: the frame's pointers and the zip's length, the form powers' slice, and per table
`k` its opcode (below 6) and `N_CONSTRAINTS[opcode]`, the constraint powers' range from the cursor, the weight, the
row's evaluations, and the bus forms. -/
structure TRd (env : EnvH) (top : Word) (c : Tf) (M : MachineState) : Prop where
  mTP : M.getMem (top + 18446744073709551176#64) = c.TP
  mNP : M.getMem (top + 18446744073709551408#64) = c.NP
  mCL : M.getMem (top + 18446744073709551152#64) = c.CL
  mCP : M.getMem (top + 18446744073709551144#64) = c.CP
  mWP : M.getMem (top + 18446744073709551096#64) = c.WP
  mRP : M.getMem (top + 18446744073709551400#64) = c.RP
  mFP : M.getMem (top + 18446744073709551136#64) = c.FP
  mPP : M.getMem (top + 18446744073709551120#64) = c.PP
  mPN : M.getMem (top + 18446744073709551128#64) = c.PN
  mZ : M.getMem (top + 18446744073709551392#64) = BitVec.ofNat 64 c.X.length
  mA : M.getMem (top + 18446744073709551088#64) = c.A30
  fps : ESliceH env (top + 18446744073709551040#64) c.PP c.PN c.fps M
  op : ∀ k (hk : k < c.X.length),
    M.getMem (c.TP + BitVec.ofNat 64 (80 * k) + 72#64) = BitVec.ofNat 64 c.X[k].1.1.1.opcode ∧
    c.X[k].1.1.1.opcode < 6 ∧ inWindow (c.TP + BitVec.ofNat 64 (80 * k) + 72#64) 8 = true ∧
    (c.TP + BitVec.ofNat 64 (80 * k) + 72#64).toNat % 8 = 0 ∧
    ReadAtH c.lv0 (top + 18446744073709551040#64)
      (c.TP + BitVec.ofNat 64 (80 * k) + BitVec.ofNat 64 GenF.Layouts.Table.opcode) 8
  nk : ∀ k (hk : k < c.X.length),
    M.getMem (c.NP + BitVec.ofNat 64 c.X[k].1.1.1.opcode <<< 3) = BitVec.ofNat 64 c.X[k].1.1.1.nConstraints ∧
    inWindow (c.NP + BitVec.ofNat 64 c.X[k].1.1.1.opcode <<< 3) 8 = true ∧
    (c.NP + BitVec.ofNat 64 c.X[k].1.1.1.opcode <<< 3).toNat % 8 = 0
  cur : ∀ k (hk : k < c.X.length), c.X[k].1.1.1.nConstraints + (tacc c k).2 ≤ c.CL.toNat ∧
    ESliceH env (top + 18446744073709551040#64) (c.CP + BitVec.ofNat 64 (tacc c k).2 <<< 4)
      (BitVec.ofNat 64 c.X[k].1.1.1.nConstraints) ((c.cps.drop (tacc c k).2).take c.X[k].1.1.1.nConstraints) M
  w : ∀ k (hk : k < c.X.length), EAtH M (c.WP + BitVec.ofNat 64 (16 * k)) (Model.limbs c.X[k].2) ∧
    inWindow (c.WP + BitVec.ofNat 64 (16 * k)) 8 = true ∧ (c.WP + BitVec.ofNat 64 (16 * k)).toNat % 8 = 0 ∧
    inWindow (c.WP + BitVec.ofNat 64 (16 * k) + 8#64) 8 = true ∧
    (c.WP + BitVec.ofNat 64 (16 * k) + 8#64).toNat % 8 = 0
  row : ∀ k (hk : k < c.X.length),
    inWindow (c.RP + BitVec.ofNat 64 (48 * k) + 32#64) 8 = true ∧
    (c.RP + BitVec.ofNat 64 (48 * k) + 32#64).toNat % 8 = 0 ∧
    inWindow (c.RP + BitVec.ofNat 64 (48 * k) + 40#64) 8 = true ∧
    (c.RP + BitVec.ofNat 64 (48 * k) + 40#64).toNat % 8 = 0 ∧
    M.getMem (c.RP + BitVec.ofNat 64 (48 * k) + 32#64) = c.cp k ∧
    M.getMem (c.RP + BitVec.ofNat 64 (48 * k) + 40#64) = BitVec.ofNat 64 c.X[k].1.1.2.2.length ∧
    c.X[k].1.1.2.2.length < 2 ^ 64 ∧
    (c.X[k].1.1.2.2 = [] ∨ ReadAtH c.lv0 (top + 18446744073709551040#64) (c.cp k) (16 * c.X[k].1.1.2.2.length)) ∧
    (c.X[k].1.1.2.2 = [] ∨
      Layout.FormEval.RdH env (top + 18446744073709551040#64) (c.cp k) (16 * c.X[k].1.1.2.2.length)) ∧
    ∀ j (hj : j < c.X[k].1.1.2.2.length),
      EAtH M (c.cp k + BitVec.ofNat 64 (16 * j)) (Model.limbs c.X[k].1.1.2.2[j])
  fm : ∀ k (hk : k < c.X.length),
    (c.FP + BitVec.ofNat 64 (24 * k)).toNat % 8 = 0 ∧
    inWindow (c.FP + BitVec.ofNat 64 (24 * k) + 8#64) 8 = true ∧
    inWindow (c.FP + BitVec.ofNat 64 (24 * k) + 16#64) 8 = true ∧
    M.getMem (c.FP + BitVec.ofNat 64 (24 * k) + 16#64) = BitVec.ofNat 64 c.X[k].1.2.length ∧
    c.X[k].1.2.length ≤ 0x0555555555555555 ∧
    M.getMem (c.FP + BitVec.ofNat 64 (24 * k) + 8#64) = c.fP k ∧
    (c.fP k).toNat + 24 * c.X[k].1.2.length < 2 ^ 64 ∧
    ∀ j (hj : j < c.X[k].1.2.length),
      Layout.FormEval.RdH env (top + 18446744073709551040#64) (c.fP k + BitVec.ofNat 64 (24 * j)) 24 ∧
      Layout.FormEval.FormAtH M (c.fP k + BitVec.ofNat 64 (24 * j)) c.X[k].1.2[j] (c.bss k j) ∧
      ∀ b ∈ c.bss k j, env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ env.alloc.top ∧ b.addr % 8 = 0

/-- **The terminal loop's fixed facts**: the frame's alignment and room, the caller's blocks in use, `Out` off the
saves, the allocator's static and the free heap, and off the stack; the zip short; the reads at every memory kept
outside the loop's writes. -/
structure TmH (env : EnvH) (top : Word) (Out : Word → Prop) (live : List Hole) (c : Tf) : Prop where
  h16 : top.toNat % 16 = 0
  room : env.stackLimit.toNat + 0x240 ≤ top.toNat
  hl0 : ∀ b ∈ live, b ∈ c.lv0
  hOs : ∀ y, Out y → ¬ (top.toNat - 104 ≤ y.toNat ∧ y.toNat < top.toNat) ∧
    ¬ (env.alloc.heap ≤ y.toNat ∧ y.toNat < env.alloc.heap + env.alloc.statSize) ∧
    (¬ (env.alloc.bottom ≤ y.toNat ∧ y.toNat < env.alloc.top) ∨ ∃ b ∈ live, b.Mem y.toNat)
  hOf : ∀ y, Out y → ¬ (env.stackLimit.toNat ≤ y.toNat ∧ y.toNat < top.toNat)
  z58 : c.X.length < 2 ^ 58
  rd : ∀ M, Kt env top Out c M → env.Static M → TRd env top c M

/-- **The cut `TM k`** (label 1235): the table's index in `s8`, the cursor in `a0`, the terminal's limbs in `a6`,
`a5`, `Mx` with the entry's blocks in use and the top `ttau c k`, the entry memory kept. -/
def TM (env : EnvH) (Out : Word → Prop) (live : List Hole) (top ret : Word) (regs : Reg → Word) (m : MachineState)
    (c : Tf) (k : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  r .x2 = top + 18446744073709551040#64 ∧ r .x24 = BitVec.ofNat 64 k ∧ r .x10 = BitVec.ofNat 64 (tacc c k).2 ∧
    r .x16 = (Model.limbs (tacc c k).1).1 ∧ r .x15 = (Model.limbs (tacc c k).1).2 ∧
    Mx env Out live c.lv0 (ttau c k) top ret regs m M ∧ Kt env top Out c M

end Rv64mc.ProofF.Bus.TableSumcheck
