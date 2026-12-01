/-
  Rv64mc.Proof.Bus.TableSumcheckB.Defs

  What `table_sumcheck`'s no-abort proof (`TableSumcheckB`) shares: its contract, its budget, its callees' second
  contracts with their heap use, and the join invariants between its parts.

  The function never aborts when its arguments have the image's shape (`Shape`), no ground challenge waits, the
  proof's stream is `Placed` and the heap holds `tsBudget` (`PreB`). `Shape` refutes every abort the total proof
  (`TableSumcheckT`) stops at, reading the tables and the heights from below the entry's `NEXT`, where nothing
  `table_sumcheck` writes reaches them:

  * the heights at most the equality point's length (its `equality_point[variable]`, `variable` below the
    maximum height), and no more heights than tables (`weights[index]`);
  * every table's opcode below `6` (`table.width()`, `n_constraints`);
  * the constraint powers at least the zipped tables' `n_constraints` in sum (`constraint_powers[cursor..]`);
  * each zipped table's forms a `Vec<Form>` of the form powers' length (`dot(form_powers, form_values)`), reading
    only the table's first `TABLE_WIDTHS[opcode]` columns (`Form::evaluate`, against the row's values of that
    length from `next_scalars(width)`).

  The budget is linear in the equality point's length `e` and in the tables `t` beside the products `t * pR e`
  and `t * pT f` (`f` the form powers), below `2^30` at the image's `e < 64`, `t ≤ 6`, `f ≤ 3` (`ts_lt`).

  ## Main definitions

  * `nT`, `nH`, `nB`, `nF`, `eqN`, `opN`, `hN`, `wOf`, `ncOf`, `ncSum`, `zN`, `Shape`
  * `bSc`, `nsW`, `c1` .. `c6`, `pR`, `pT`, `cR`, `ts`, `tsBudget`
  * `PreB`, `PostX`, `PostB`, `specB`, `CtxB`
  * `FoW`, `ScW`, `AlW`, `RsW`, `FeW`, `MuW`, `CpW`, `NsW`, `NcW`, `CsW`, `DtW`, `FvW`
  * `TX`, `NX`, `RowsX`, `E29B`, `S65B`, `S142B`, `S203B`, `S312B`, `S481B`, `L6B`, `S349B`, `S427B`, `SFB`,
    `MidOk`, `PostKB`

  ## Main results

  * `ts_vals`, `ts_lt`, `ncSum_mono`, `fit_le`, `sp_at`, `tag_keep`, `ret_okB`
-/

import Rv64mc.Proof.Bus.TableSumcheckT
import Rv64mc.Proof.Transcript.SumcheckB
import Rv64mc.Proof.Transcript.NextScalarsEB
import Rv64mc.Proof.Runtime.FromElemOptB
import Rv64mc.Proof.Runtime.FromElemB
import Rv64mc.Proof.Runtime.ReserveB
import Rv64mc.Proof.Runtime.AllocB
import Rv64mc.Proof.Layout.TableB
import Rv64mc.Proof.Layout.ConstraintsBL
import Rv64mc.Proof.Multilinear.DotSafeT
import Rv64mc.Proof.Layout.FormIdxGlue
import Rv64mc.Proof.Transcript.SumcheckRoundPolyB.Parts

namespace Rv64mc.Proof.Bus.TableSumcheckB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground StreamPlaced)
open Rv64mc.Proof.Layout.LayoutOkB (FormIdxOk)
open Rv64mc.Spec.Bus (FormsAt)
open Rv64mc.Proof.Bus.TableSumcheckT (Ctx PreT PostT Out tr BaseM PostK E29 S65 S142 S203 S312 S481 L6 S349 S427
  SF)
open Rv64mc.Gen.Verifier.Bus.TableSumcheck (Link tmpl)

/-! ### The arguments' shape -/

/-- The tables' count (`a2`). -/
abbrev nT (regs : Reg → Word) : Nat := (regs .x12).toNat
/-- The heights' count (`a4`). -/
abbrev nH (regs : Reg → Word) : Nat := (regs .x14).toNat
/-- `bus_forms`' count (`a6`). -/
abbrev nB (regs : Reg → Word) : Nat := (regs .x16).toNat
/-- The form powers' count (`t5`). -/
abbrev nF (regs : Reg → Word) : Nat := (regs .x30).toNat
/-- The equality point's length (the stack word at the entry's `sp`). -/
abbrev eqN (regs : Reg → Word) (m : MachineState) : Nat := (m.getMem (regs .x2)).toNat
/-- The `k`-th table's opcode (`Table::opcode`, at `+ 72` of its 80 bytes). -/
abbrev opN (regs : Reg → Word) (m : MachineState) (k : Nat) : Nat :=
  (m.getMem (regs .x11 + BitVec.ofNat 64 (80 * k + 72))).toNat
/-- The `k`-th height. -/
abbrev hN (regs : Reg → Word) (m : MachineState) (k : Nat) : Nat :=
  (m.getMem (regs .x13 + BitVec.ofNat 64 (8 * k))).toNat
/-- `TABLE_WIDTHS[op]`. -/
abbrev wOf (op : Nat) : Nat := Model.tableWidthsRust.getD op 0
/-- `N_CONSTRAINTS[op]`. -/
abbrev ncOf (op : Nat) : Nat := Model.nConstraintsRust.getD op 0

/-- The first `t` tables' `n_constraints` in sum: the terminal loop's cursor after `t` passes. -/
def ncSum (regs : Reg → Word) (m : MachineState) : Nat → Nat
  | 0 => 0
  | t + 1 => ncSum regs m t + ncOf (opN regs m t)

/-- The terminal loop's length: the tables zipped with the rows (`min(tables, heights)`), `bus_forms` and the
    weights (`tables`). -/
abbrev zN (regs : Reg → Word) : Nat := min (min (nT regs) (nH regs)) (nB regs)

/-- **The arguments' shape**: what refutes `table_sumcheck`'s aborts (the module's docstring), and the equality
    point `Placed` (for `HoldsT.within`, which lowers the heap's end). -/
structure Shape (env : Env) (regs : Reg → Word) (m : MachineState) : Prop where
  tabLow : nT regs = 0 ∨ (regs .x11).toNat + 80 * nT regs ≤ (env.next m).toNat
  hLow : nH regs = 0 ∨ (regs .x13).toNat + 8 * nH regs ≤ (env.next m).toNat
  hT : nH regs ≤ nT regs
  hEq : ∀ k, k < nH regs → hN regs m k ≤ eqN regs m
  op : ∀ k, k < nH regs → opN regs m k < 6
  nc : ncSum regs m (zN regs) ≤ (regs .x28).toNat
  forms : ∀ k, k < zN regs → ∃ fs, FormsAt env m (regs .x15 + BitVec.ofNat 64 (24 * k)) fs ∧
    fs.length = nF regs ∧ ∀ f ∈ fs, FormIdxOk (wOf (opN regs m k)) f
  eqP : eqN regs m = 0 ∨ Placed env m (regs .x31) (16 * eqN regs m)

/-! ### The budget -/

/-- `sumcheck` of at most `e` rounds of count `4` (`srpS 4 = 2602`). -/
def bSc (e : Nat) : Nat := 16 * e + 7 + e * 2602
/-- `next_scalars(width)`, the width at most `92`. -/
def nsW : Nat := 420235

/-- After `vec![None; n_rounds]`. -/
def c1 (e : Nat) : Nat := 96 * e + 224
/-- After `sumcheck` (`S65B`). -/
def c2 (e : Nat) : Nat := c1 e + bSc e
/-- After the point's `alloc(16 n)`. -/
def c3 (e : Nat) : Nat := c2 e + (16 * e + 7)
/-- After the point's `reserve(n)` (`S142B`). -/
def c4 (e : Nat) : Nat := c3 e + (48 * e + 135)
/-- After the weights' `vec![ONE; tables]` (`S203B`). -/
def c5 (e t : Nat) : Nat := c4 e + (64 * t + 160)
/-- After the rows' `alloc(48 tables)`. -/
def c6 (e t : Nat) : Nat := c5 e t + (48 * t + 7)
/-- One row: `point[..h].to_vec()` and `next_scalars(width)`. -/
def pR (e : Nat) : Nat := 16 * e + 7 + nsW
/-- One terminal pass: `constraints` (`39`), the forms' values' `alloc(16 f)` and `reserve(f)`. -/
def pT (f : Nat) : Nat := 39 + (16 * f + 7) + (48 * f + 135)
/-- After the rows (at most `t`). -/
def cR (e t : Nat) : Nat := c6 e t + t * pR e
/-- **`table_sumcheck`'s budget**: after the terminal loop (at most `t` passes). -/
def ts (e t f : Nat) : Nat := cR e t + t * pT f

/-- `ts` at the entry (`HoldsT.within`'s form). -/
def tsBudget (regs : Reg → Word) (m : MachineState) : Nat := ts (eqN regs m) (nT regs) (nF regs)

/-- The running bounds in closed form, for `omega`. -/
theorem ts_vals (e t f : Nat) : c1 e = 96 * e + 224 ∧ c2 e = 2714 * e + 231 ∧ c3 e = 2730 * e + 238 ∧
    c4 e = 2778 * e + 373 ∧ c5 e t = 2778 * e + 64 * t + 533 ∧ c6 e t = 2778 * e + 112 * t + 540 ∧
    pR e = 16 * e + 420242 ∧ pT f = 64 * f + 181 := by
  unfold c6 c5 c4 c3 c2 c1 bSc pR pT nsW
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- **The budget is satisfiable**: at the image's shape (an equality point below `64`, at most six tables, at most
    three form powers) it is below `2^30`, so a heap of that size holds it. -/
theorem ts_lt {e t f : Nat} (he : e < 64) (ht : t ≤ 6) (hf : f ≤ 3) : ts e t f < 2 ^ 30 := by
  obtain ⟨-, -, -, -, -, h6, hR, hT⟩ := ts_vals e t f
  have hR' : pR e ≤ 421250 := by rw [hR]; omega
  have hT' : pT f ≤ 373 := by rw [hT]; omega
  have h1 : t * pR e ≤ 6 * 421250 := Nat.mul_le_mul ht hR'
  have h2 : t * pT f ≤ 6 * 373 := Nat.mul_le_mul ht hT'
  have h3 : ts e t f = c6 e t + t * pR e + t * pT f := rfl
  have h4 : (2 : Nat) ^ 30 = 1073741824 := by norm_num
  rw [h3, h4, h6]
  omega

/-- `ncSum` grows with the passes. -/
theorem ncSum_mono {regs : Reg → Word} {m : MachineState} {a b : Nat} (h : a ≤ b) :
    ncSum regs m a ≤ ncSum regs m b := by
  induction b with
  | zero => rw [Nat.le_zero.1 h]
  | succ b ih =>
    rcases Nat.lt_or_ge a (b + 1) with h' | h'
    · have := ih (by omega); simp only [ncSum]; omega
    · rw [Nat.le_antisymm h h']

/-- **The room for one more step** of a loop charging `P` per step, `t + 1` of at most `T` done. -/
theorem fit_le {N0 c t T P hE : Nat} (h : N0 + c + T * P ≤ hE) (ht : t + 1 ≤ T) : N0 + c + t * P + P ≤ hE := by
  have : t * P + P ≤ T * P := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right P ht
  omega

/-! ### The contract -/

/-- **The precondition with no abort**: `TableSumcheckT.PreT`, the arguments' `Shape`, no ground challenge waiting,
    the stream `Placed`, the heap holding `tsBudget`. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ Shape env regs m ∧ Ground m (tr m (regs .x2)) false ∧ StreamPlaced env m (tr m (regs .x2)) ∧
    Fits env tsBudget regs m

/-- **The postcondition's addition**: unless `sret` holds `Err`, no ground challenge waiting. -/
def PostX (regs : Reg → Word) (m : MachineState) (m' : MachineState) : Prop :=
  m'.getMem (regs .x10) ≠ 18446744073709551615#64 → Ground m' (tr m (regs .x2)) false

/-- The postcondition with no abort: `TableSumcheckT.PostT` and `PostX`. -/
def PostB (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostT env regs m r' m' ∧ PostX regs m m'

/-- **`table_sumcheck` with no abort**: `PreB` to `PostB`, writing at most `TableSumcheckT.Out`. -/
def specB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostB env) Out

/-- The entry's facts with no abort, at the stack top `top` (the entry's `sp`). -/
structure CtxB (env : Env) (top : Word) (regs : Reg → Word) (m : MachineState) : Prop where
  shape : Shape env regs m
  gr : Ground m (tr m top) false
  sp : StreamPlaced env m (tr m top)
  fit : (env.next m).toNat + ts (m.getMem top).toNat (nT regs) (nF regs) ≤ env.heapEnd.toNat

/-! ### The callees' second contracts with their heap use (the `Table` theorems' forms) -/

/-- `vec![None; n]` with no abort (`BoolB1a3.fromElemOptionEW`). -/
def FoW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (Runtime.FromElemOptB.FromElemOptPreB env)
    (fun regs m r' m' => Runtime.CloneT.ClonePostT env 24 regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + Runtime.FromElemOptB.feoBudget regs m) SretVecOut

/-- `sumcheck` with no abort (`BoolB1c4.sumcheckW`). -/
def ScW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (Transcript.SumcheckB.PreB env)
    (fun r m r' m' => Transcript.SumcheckB.PostB env r m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + Transcript.SumcheckB.scBudget r m)
    Transcript.SumcheckT.Out

/-- `alloc` under `Fits` with its heap use (`BoolB1a.allocW`). -/
def AlW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (fun regs m => AllocPre regs m ∧ Fits env Runtime.AllocB.allocBudget regs m)
    (fun regs m r' m' => AllocPost env regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + Runtime.AllocB.allocBudget regs m)

/-- `reserve` of a `Vec<E>` with no abort and its heap use (`BoolB1a.reserveEW`). -/
abbrev RsW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  Runtime.ReserveB.ReserveSpecBW env 8 16 p i need

/-- `vec![ONE; n]` with no abort (`BoolB1a3.fromElemEW`). -/
def FeW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (Runtime.FromElemB.FromElemPreB env)
    (fun regs m r' m' => Runtime.CloneT.ClonePostT env 16 regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + Runtime.FromElemB.feBudget regs m) SretVecOut

/-- `E::mul` with its heap use `0` (`BoolB1c4.eMulW`). -/
abbrev MuW := Transcript.SumcheckRoundPolyB.MulW

/-- `memcpy` with no abort (`BoolB0.memcpyW`). -/
def CpW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need
    (fun regs m => CopyPreT false env regs m ∧ ((regs .x12).toNat = 0 ∨ Placed env m (regs .x10) (regs .x12).toNat))
    (fun regs m r' m' => CopyPostT env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) CopyOut

/-- `next_scalars` with no abort and its length the count (`BoolB2b2.nextScalarsWE`). -/
def NsW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (Transcript.NextScalarsB.PreB env)
    (fun r m r' m' => Transcript.NextScalarsEB.PostE env r m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + Transcript.NextScalarsB.nsBudget r m)
    (NextScalar.Out Layouts.ResultVecE.byteSize)

/-- `Table::n_constraints` with no abort (`BoolB1e.nConstraintsW`). -/
def NcW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need Layout.TableB.OpPre (fun r m r' m' => Spec.Layout.Table.NConstraintsPost r m r' m' ∧
    (env.next m').toNat ≤ (env.next m).toNat + 0)

/-- `Table::constraints` with no abort and its length (`BoolB2c4.constraintsWL`). -/
def CsW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (Layout.ConstraintsB.PreB env)
    (fun regs m r' m' => (Layout.ConstraintsOwnT.PostT env regs m r' m' ∧ Layout.ConstraintsBL.LenNc regs m') ∧
      (env.next m').toNat ≤ (env.next m).toNat + Layout.JumpConstraintsB.jcBudget regs m)
    SretVecOut

/-- `dot` of two slices of one length with no abort (`BoolB1b.dotSafeW`). -/
def DtW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (Multilinear.DotSafeT.PreS env)
    (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)

/-- `Form::evaluate` with no abort and no ghost (`BoolB2c2F.formEvaluateGW`). -/
def FvW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (Layout.FormEvaluateBG.PreG env)
    (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)

/-! ### The join invariants -/

/-- **What every part carries** besides the total proof's invariants: no ground challenge waiting, `NEXT` within
    `c` of the entry's. -/
def TX (env : Env) (top : Word) (m : MachineState) (c : Nat) (M : MachineState) : Prop :=
  Ground M (tr m top) false ∧ (env.next M).toNat ≤ (env.next m).toNat + c

/-- **The point's length `N`** (the challenges'): every height at most `N`, `N` at most the equality point's
    length. -/
def NX (regs : Reg → Word) (m : MachineState) (N : Nat) : Prop :=
  (∀ k, k < nH regs → hN regs m k ≤ N) ∧ N ≤ eqN regs m

/-- **The first `n` rows' values** (the vector at `+ 24` of each 48-byte row at `RP`): `TABLE_WIDTHS[opcode]` of
    them, their buffer `Placed`. -/
def RowsX (env : Env) (regs : Reg → Word) (m M : MachineState) (RP : Word) (n : Nat) : Prop :=
  ∀ j, j < n →
    (vecLen M (RP + BitVec.ofNat 64 (48 * j) + 24#64)).toNat = wOf (opN regs m j) ∧
      Placed env M (vecPtr M (RP + BitVec.ofNat 64 (48 * j) + 24#64)) (16 * wOf (opN regs m j))

/-- **After the prologue** (instruction 29): `E29`, nothing allocated. -/
def E29B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  E29 env ret top regs m R M ∧ TX env top m 0 M

/-- **After `sumcheck`** (instruction 65): `S65`, `TX` within `c2`, the challenges' length (`x21`) `NX`. -/
def S65B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  S65 env ret top regs m R M ∧ TX env top m (c2 (eqN regs m)) M ∧ NX regs m (R .x21).toNat

/-- **The point collected** (instruction 142): `S142`, `TX` within `c4`, the point's length `NX`. -/
def S142B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (P N : Word) (R : Reg → Word)
    (M : MachineState) : Prop :=
  S142 env ret top regs m P N R M ∧ TX env top m (c4 (eqN regs m)) M ∧ NX regs m N.toNat

/-- **The weights computed** (instruction 203): `S203`, `TX` within `c5`, the point's length `NX`. -/
def S203B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (P N W : Word) (R : Reg → Word)
    (M : MachineState) : Prop :=
  S203 env ret top regs m P N W R M ∧ TX env top m (c5 (eqN regs m) (nT regs)) M ∧ NX regs m N.toNat

/-- **The rows collected, none** (instruction 312): `S312`, `TX` within `c6 + n pR`, the rows' values `RowsX`,
    `n` the zip's length. -/
def S312B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (P N W RP : Word) (n : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  S312 env ret top regs m P N W RP n R M ∧ TX env top m (c6 (eqN regs m) (nT regs) + n * pR (eqN regs m)) M ∧
    RowsX env regs m M RP n ∧ n = min (nT regs) (nH regs)

/-- **The rows collected** (instruction 481): `S481` and as `S312B`. -/
def S481B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (P N W RP : Word) (n : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  S481 env ret top regs m P N W RP n R M ∧ TX env top m (c6 (eqN regs m) (nT regs) + n * pR (eqN regs m)) M ∧
    RowsX env regs m M RP n ∧ n = min (nT regs) (nH regs)

/-- **The terminal loop's head** (instruction 330), pass `t`: `L6`, `TX` within `cR + t pT`, the rows' values, the
    zip's length `zN`, the cursor (`x20`) the first `t` tables' `n_constraints`. -/
def L6B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (W RP : Word) (n Z t : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  L6 env ret top regs m W RP n Z t R M ∧
    TX env top m (cR (eqN regs m) (nT regs) + t * pT (nF regs)) M ∧ RowsX env regs m M RP n ∧
    n = min (nT regs) (nH regs) ∧ Z = zN regs ∧ (R .x20).toNat = ncSum regs m t

/-- **A pass's constraint powers' range checked** (instruction 349): `S349`, as `L6B`, the table's
    `n_constraints` in `x21` and its opcode in `x25` (`Table::constraints`' argument). -/
def S349B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (W RP : Word) (n Z t : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  S349 env ret top regs m W RP n Z t R M ∧
    TX env top m (cR (eqN regs m) (nT regs) + t * pT (nF regs)) M ∧ RowsX env regs m M RP n ∧
    n = min (nT regs) (nH regs) ∧ Z = zN regs ∧ (R .x20).toNat = ncSum regs m t ∧
    (R .x21).toNat = ncOf (opN regs m t) ∧ (R .x25).toNat = opN regs m t

/-- **A pass's forms' values** (instruction 427): `S427`, `TX` within `cR + (t + 1) pT`, the rows' values, the
    zip's length, the next cursor (`x18`), the forms' count the form powers'. -/
def S427B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (W RP : Word) (n Z t : Nat) (B : Word)
    (c : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  S427 env ret top regs m W RP n Z t B c R M ∧
    TX env top m (cR (eqN regs m) (nT regs) + t * pT (nF regs) + pT (nF regs)) M ∧ RowsX env regs m M RP n ∧
    n = min (nT regs) (nH regs) ∧ Z = zN regs ∧ (R .x18).toNat = ncSum regs m (t + 1) ∧ c = nF regs

/-- **The terminal check** (instruction 455): `SF`, no ground challenge waiting. -/
def SFB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (RP : Word) (n : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  SF env ret top regs m RP n R M ∧ Ground M (tr m top) false

/-- **A pass's middle** (instructions 349 to 426, `TB`, `TC`, `TD`): from `S349B` to `S427B`. -/
def MidOk (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (ret top : Word)
    (rest : List Frame) (regs : Reg → Word) (m : MachineState) (W RP : Word) (n Z t : Nat) : Prop :=
  (∀ B c R M, S427B env ret top regs m W RP n Z t B c R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 854, ret, top⟩ :: rest, R, M⟩) →
    ∀ R M, S349B env ret top regs m W RP n Z t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 698, ret, top⟩ :: rest, R, M⟩

/-! ### Lemmas the parts share -/

/-- What the run gives with no abort: `PostK` and, unless `Err`, no ground challenge waiting. -/
def PostKB (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostK env regs m r' m' ∧ PostX regs m m'

/-- **The stream `Placed` at every part's memory**, from the entry's through `BaseM`'s frame: the function writes
    only `sret`, the sponge, the stream offset and what is above the entry's `NEXT` or in its frame. -/
theorem sp_at {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} (hCB : CtxB env top regs m)
    (hC : Ctx env top regs m) (hB : BaseM env ret top regs m M) (hlim : env.stackLimit.toNat + 336 ≤ top.toNat)
    (hx2 : regs .x2 = top) : StreamPlaced env M (tr m top) := by
  have hlay := env.layout
  have hnx := le_trans hB.1.1.1 hB.1.1.2.1
  obtain ⟨⟨hO1, hO2⟩, ⟨hP1, hP2⟩⟩ := id hC.tO
  have hA := hC.tT.2.2.1
  have hS := hC.apST
  have hSP := hC.apSP
  have ha := hC.tT.2.1.lt
  have hq := hC.tT.2.2.2.2.1.lt
  have hlt := hC.lts (by omega)
  have hTt := hC.hT
  have hSt := hC.hS
  unfold Apart at hA hS hSP
  simp only [Layouts.Transcript.byteSize, Layouts.Proof.byteSize] at hA hS hSP hO1 hO2 hP1 hP2 ha hq
  have h336 : (tr m top + BitVec.ofNat 64 Layouts.Transcript.stream_offset).toNat = (tr m top).toNat + 336 :=
    toNat_add_ofNat (by simp only [Layouts.Transcript.stream_offset]; omega)
  refine Transcript.TranscriptOkB.StreamPlaced.frame hCB.sp hC.tO hB.1.1 hnx (by omega) ?_ fun k hk => ?_
  · simp only [Out, InRange, Layouts.Sponge.byteSize, not_or, hx2]
    rw [toNat_add_ofNat (by omega)]
    refine ⟨by omega, by omega, fun h => ?_⟩
    have := congrArg BitVec.toNat h
    rw [h336, toNat_add_ofNat (by omega)] at this
    omega
  · simp only [Out, InRange, Layouts.Sponge.byteSize, not_or, hx2]
    rw [toNat_add_ofNat (by omega)]
    refine ⟨by omega, by omega, fun h => ?_⟩
    have := congrArg BitVec.toNat h
    rw [h336, toNat_add_ofNat (by omega)] at this
    omega

/-- **The tag kept by a call writing nothing of the transcript** (`TableSumcheckT.base_callF`'s `out'`): at most
    the frame's words below the slots and words allocated since the entry. -/
theorem tag_keep {env : Env} {top : Word} {regs : Reg → Word} {m M X : MachineState} {out' : Word → Prop}
    (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 336 ≤ top.toNat)
    (hnX : (env.next X).toNat ≤ env.heapEnd.toNat)
    (hout : ∀ a, out' a → (top.toNat - 336 ≤ a.toNat ∧ a.toNat + 112 ≤ top.toNat) ∨
      ((env.next m).toNat ≤ a.toNat ∧ a.toNat < (env.next X).toNat))
    (hk : ∀ a : Word, top.toNat - 336 ≤ a.toNat → ¬ out' a → X.getMem a = M.getMem a) :
    X.getMem (tr m top) = M.getMem (tr m top) := by
  have hl := env.layout
  have := hC.hT
  refine hk _ (by omega) fun h => ?_
  rcases hout _ h with h | h <;> omega

set_option rv_sym.heap true in
/-- **The epilogue with no abort** (instruction 76): `TableSumcheckT.ret_ok` with the ground tag. -/
theorem ret_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostKB env) Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 336 ≤ need) (h16 : top.toNat % 16 = 0)
    (hW : Windows env top m)
    (hx2 : regs .x2 = top) :
    ∀ R M, R .x2 = top + 18446744073709551280#64 ∧ BaseM env ret top regs m M ∧
      (M.getMem (regs .x10) ≠ 18446744073709551615#64 → TableSumcheckT.RowsT env m M (regs .x10)) ∧
      (M.getMem (regs .x10) ≠ 18446744073709551615#64 → Ground M (tr m top) false) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 152, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hB, hRows, hG⟩
  have hM := hB.1
  have hT := hB.2.1
  have hP := hB.2.2
  have hc0 := hM.2.1
  have hn0 := hM.1.1
  rv_introT hR
  rv_introT hM
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  rv_symT hp with [hlim]
  refine ⟨?_, hM_1, hM_3, ⟨by rw [hx2]; exact hT, by rw [hx2]; exact hP, hRows⟩, fun h => by rw [hx2]; exact hG h⟩
  rv_closeT

end Rv64mc.Proof.Bus.TableSumcheckB
