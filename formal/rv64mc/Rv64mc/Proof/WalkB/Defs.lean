/-
  Rv64mc.Proof.WalkB.Defs

  What `walk`'s (index 42) no-abort proof shares: its contract, its budget and the join invariants between its
  parts, fixed before the parts are proved. The parts are `WalkT`'s (`WalkT/Cuts.lean`), each cut extended.

  **The contract.** `walk` never aborts when, besides `WalkT.PreT`, the proof's stream is `Placed` (decoded by `main`
  before `walk`), the bytecode at `a1` is a Model bytecode (`Spec.Walk.BytecodeAt`, for `build_layout`'s functional
  post) whose blocks' positions are `Bytecode::evaluate`'s `PosW` (for `verify_bus_balance`), and the heap holds `wB`
  (`CtxB`). Its postcondition is `WalkT.PostT` (`True`), with no stopping set (`specB`).

  **The budget** is one closed constant, the sum of the parts' allowances (`cS1` to `cP66`, each at least its
  callees' budgets at the shapes `walk` checks before the call), with the prefix sums `k1` to `k9` the joins carry:
  `wB = 973907216 < 2^30` (`wB_lt`, headroom `99834608`), and `wB` at most the heap from `HEAP_START`
  (`wB_heap`). The allowances are constants because every size a callee is charged at is bounded by a check before
  the call (`log_memory`, `stack_log`, `log_steps`, the depth, the claims' count), so nothing compounds.

  **The joins** (`...B`): from `Transcript::new` on, `TB`: no ground challenge waiting, the transcript's stream
  `Placed`, `NEXT` within the allowance so far; until `verify_bus_balance`, the bytecode's facts (`BcB`); from
  `build_layout` on, the `Layout` in the frame a Model layout `LayoutOkI`, `RowsOk` (`LayM`) and the shape facts each
  later call's precondition reads, stated at the memory words the parts read: the out-of-domain point of `stack_log`
  elements (`OodW`), `verify_bus_balance`'s result (`BusX`: the forms `FormsOut`, the point of the push layout's
  depth, three totals, at most four claims each fitting the layout), the claims fitting the layout (`ClaimsFit`),
  `table_sumcheck`'s rows (`RowsW`: six, row `j`'s point `heights[j]` and values `TABLE_WIDTHS[j]` long), and the
  stack claims fitting a point of `stack_log` variables (`StackClaimsOk`). The exits keep `WalkT`'s invariants: the
  drops neither allocate nor abort, and the exits' `NEXT` is bounded by `HoldsT.within`, not by the parts.

  The parts (`PartB`, `WalkT.Part` with no abort accepted and `CtxB` at the entry), in program order:

  * `S0B`: `I14B` (pc 28) to `I23B` (46); `S1B`: to `I73B` (146), `X201`; `P45B` (`build_layout`): to `I85B` (170),
    `X201`; `S2B`: to `I129B` (258), `X236`;
  * `P48B` (`verify_bus_balance`): to `I138B` (276), `X236`; `S3B`: to `I252B` (504), `X192`; `S4B`
    (`table_sumcheck`): to `I285B` (570), `X192`;
  * `S5B`: to `I524B` (1048), `X192`; `S6B` (`verify_keccak`): to `I541B` (1082), `X192`; `S7B`: to `I661B` (1322),
    `X192`;
  * `S8B` (`extend_desugared`): to `I665B` (1330), `X192`; `S9B`: to `I691B` (1382), `X192`; `P66B`
    (`verify_stacked_opening`): to `I702` (1404), `X712`; `S10B`: to `X712` (1424);
  * the exits `E712B`, `E192B`, `E236B`, as `WalkT`'s with no abort accepted.

  ## Main definitions

  * `cS1`..`cP66`, `k1`..`k9`, `wB`, `CtxB`, `PreB`, `specB`
  * `TB`, `BcB`, `LayM`, `pDepth`, `OodW`, `FormsQ`, `ClaimsFit`, `BusX`, `RowsW`, `ItFit`
  * the cuts `I14B`, `I23B`, `I73B`, `I85B`, `I129B`, `I138B`, `I252B`, `I285B`, `I524B`, `I541B`, `I661B`, `I665B`,
    `I691B`; the parts `PartB`, `S0B`..`S10B`, `P45B`, `P48B`, `P66B`, `E712B`, `E192B`, `E236B`

  ## Main results

  * `k_vals`, `wB_lt`, `wB_room`, `wB_heap`, the allowances' bounds `cS1_ok`, `cP45_ok`, `cS2_ok`, `cS3_ok`,
    `cS4_ok`, `cS6_ok`, `cS8_ok`, `cS9_ok`, `cP66_ok`
-/

import Rv64mc.Proof.WalkT.Cuts
import Rv64mc.Proof.Bus.BusBalB.Defs
import Rv64mc.Proof.Bus.BusBalB.PCRows
import Rv64mc.Proof.Bus.TableSumcheckB.Defs
import Rv64mc.Proof.Keccak.VerifyKeccakB.Fit
import Rv64mc.Proof.Runtime.ExtendDesugaredB.Defs
import Rv64mc.Proof.Whir.VerifyStackedOpeningB
import Rv64mc.Proof.Layout.BuildLayoutBudB
import Rv64mc.Spec.Layout.BuildLayout

namespace Rv64mc.Proof.WalkB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground StreamPlaced)
open Rv64mc.Proof.Layout.LayoutOkB (FormIdxOk LayoutOkI)
open Rv64mc.Proof.Whir.StackClaimsOkB (StackClaimsOk)
open Rv64mc.Proof.Runtime.ExtendDesugaredB (ClaimOk)
open Rv64mc.Proof.WalkT (Inv Goes Ctx PreT PostT Out tr I14 I23 I73 I85 I129 I138 I252 I285 I524 I541 I661 I665
  I691 I702 X201 X236 X192 X712)

/-! ## The budget -/

/-- `Transcript::new` to `build_layout`: `next_scalars(8)` and the rows' `alloc(48)`. -/
def cS1 : Nat := 10000
/-- `build_layout` (`blBud 6`). -/
def cP45 : Nat := 60000000
/-- `next_scalars(2)` and `read_ood` (`stack_log ≤ 30`). -/
def cS2 : Nat := 10000
/-- `powers` (`n_constraints + 3` elements). -/
def cS3 : Nat := 10000
/-- `table_sumcheck` (`ts e 6 3`, `e < 64`). -/
def cS4 : Nat := 3000000
/-- The column claims' loop (clones, reserves, pushes), the public point, two `multilinear_eval::<K>`. -/
def cS5 : Nat := 2000000
/-- `verify_keccak` (`vkB (log_steps - 3) 12`, `log_steps ≤ 30`). -/
def cS6 : Nat := 21000000
/-- The outputs' claim's push, `ring_switch`, the ring claim's box. -/
def cS7 : Nat := 1000000
/-- `extend_desugared` (`edBudget`, at most `160` claims). -/
def cS8 : Nat := 20000000
/-- The out-of-domain claim's `grow_one`. -/
def cS9 : Nat := 100000
/-- `verify_stacked_opening` (`svBudget`, at most `512` claims). -/
def cP66 : Nat := 2 ^ 24

/-- The allowance at `I73`. -/
def k1 : Nat := cS1
/-- At `I85`. -/
def k45 : Nat := k1 + cP45
/-- At `I129`. -/
def k2 : Nat := k45 + cS2
/-- At `I138`. -/
def k48 : Nat := k2 + Bus.BusBalB.bbB
/-- At `I252`. -/
def k3 : Nat := k48 + cS3
/-- At `I285`. -/
def k4 : Nat := k3 + cS4
/-- At `I524`. -/
def k5 : Nat := k4 + cS5
/-- At `I541`. -/
def k6 : Nat := k5 + cS6
/-- At `I661`. -/
def k7 : Nat := k6 + cS7
/-- At `I665`. -/
def k8 : Nat := k7 + cS8
/-- At `I691`. -/
def k9 : Nat := k8 + cS9
/-- **`walk`'s budget**: every part's allowance. -/
def wB : Nat := k9 + cP66

theorem k_vals : k1 = 10000 ∧ k45 = 60010000 ∧ k2 = 60020000 ∧ k48 = 910020000 ∧ k3 = 910030000 ∧
    k4 = 913030000 ∧ k5 = 915030000 ∧ k6 = 936030000 ∧ k7 = 937030000 ∧ k8 = 957030000 ∧ k9 = 957130000 ∧
    wB = 973907216 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The budget is satisfiable**: below `2^30`. -/
theorem wB_lt : wB < 2 ^ 30 := by
  rw [k_vals.2.2.2.2.2.2.2.2.2.2.2]; norm_num

/-- Its headroom below `2^30`. -/
theorem wB_room : 2 ^ 30 - wB = 99834608 := by
  rw [k_vals.2.2.2.2.2.2.2.2.2.2.2]; norm_num

/-- **At most the heap from `HEAP_START`** (`0x20000000`, where `NEXT` starts) to `HEAP_END` (`0x78000000`). -/
theorem wB_heap : wB ≤ 0x78000000 - 0x20000000 := by
  rw [k_vals.2.2.2.2.2.2.2.2.2.2.2]; norm_num

/-! ### Each allowance holds its callees' budgets -/

/-- `next_scalars(8)` (`nsBudget`) and `alloc(48)`. -/
theorem cS1_ok : 71 + (48 * 8 + 151) * 8 + (48 + 7) ≤ cS1 := by norm_num [cS1]

/-- `build_layout`'s `blBud 6`. -/
theorem cP45_ok : Layout.BuildLayoutBudB.blBud 6 ≤ cP45 := by
  show Layout.BuildLayoutBudB.blBud 6 ≤ 60000000
  decide +kernel

/-- `next_scalars(2)` and `read_ood` at `stack_log ≤ 30` (`roBudget`). -/
theorem cS2_ok {n : Nat} (hn : n ≤ 30) : 71 + (48 * 2 + 151) * 2 + (64 * n + 160) ≤ cS2 := by
  unfold cS2; omega

/-- `powers` of `n_constraints + 3` elements (`powBudget`, `16 n + 7`). -/
theorem cS3_ok : 16 * (Model.nConstraintsRust.sum + 3) + 7 ≤ cS3 := by decide

/-- `table_sumcheck` at a point of `e < 64` elements, six tables, three forms. -/
theorem cS4_ok {e : Nat} (he : e < 64) : Bus.TableSumcheckB.ts e 6 3 ≤ cS4 := by
  have := Bus.TableSumcheckB.ts_lt he (le_refl 6) (le_refl 3)
  simp only [Bus.TableSumcheckB.ts, Bus.TableSumcheckB.cR, Bus.TableSumcheckB.c6, Bus.TableSumcheckB.c5,
    Bus.TableSumcheckB.c4, Bus.TableSumcheckB.c3, Bus.TableSumcheckB.c2, Bus.TableSumcheckB.c1,
    Bus.TableSumcheckB.bSc, Bus.TableSumcheckB.pR, Bus.TableSumcheckB.pT, Bus.TableSumcheckB.nsW, cS4] at this ⊢
  omega

/-- `verify_keccak` at `log_steps ≤ 30` and depth at most `12`. -/
theorem cS6_ok {n d : Nat} (hn : n ≤ 27) (hd : d ≤ 12) : Keccak.VerifyKeccakB.vkB n d ≤ cS6 :=
  (Keccak.VerifyKeccakB.vkB_le hn hd).trans (by norm_num [cS6])

/-- `extend_desugared` with at most `160` claims, one stack claim at the entry, `stack_log ≤ 30`. -/
theorem cS8_ok {K L n : Nat} (hK : K ≤ 160) (hL : L ≤ 1) (hn : n ≤ 30) :
    K * Runtime.ExtendDesugaredB.osMax n + Runtime.ExtendDesugaredB.gSum (2 * (L + K) + 8) ≤ cS8 := by
  have h1 : K * Runtime.ExtendDesugaredB.osMax n ≤ 160 * Runtime.ExtendDesugaredB.osMax 30 :=
    Nat.mul_le_mul hK (by unfold Runtime.ExtendDesugaredB.osMax; omega)
  have h2 := Runtime.ExtendDesugaredB.gSum_mono (show 2 * (L + K) + 8 ≤ 330 by omega)
  have e1 : 160 * Runtime.ExtendDesugaredB.osMax 30 = 2288000 := by unfold Runtime.ExtendDesugaredB.osMax; rfl
  have e2 : Runtime.ExtendDesugaredB.gSum 330 = 13268310 := by unfold Runtime.ExtendDesugaredB.gSum; rfl
  rw [e1] at h1
  rw [e2] at h2
  exact (Nat.add_le_add h1 h2).trans (by norm_num [cS8])

/-- `grow_one<StackClaim>` at a capacity of at most `161`. -/
theorem cS9_ok {c : Nat} (hc : c ≤ 161) : (3 * c + 9) * 80 + 7 ≤ cS9 := by unfold cS9; omega

/-- `verify_stacked_opening` with at most `512` claims. -/
theorem cP66_ok {regs : Reg → Word} {m : MachineState} (hn : (regs .x15).toNat ≤ 512) :
    Whir.VerifyStackedOpeningB.svBudget regs m ≤ cP66 :=
  (Whir.VerifyStackedOpeningB.svBudget_lt hn).le

/-! ## The contract -/

/-- **The entry's facts with no abort**, at the stack top `top`: the proof's (`a3`) stream empty or `Placed`; the
    bytecode (`a1`) a Model bytecode, its blocks' positions `PosW` below `min(len, 2^14)`; the heap holding `wB`. -/
structure CtxB (env : Env) (top : Word) (regs : Reg → Word) (m : MachineState) : Prop where
  st : (m.getMem (regs .x13 + 0x10#64)).toNat = 0 ∨
    Placed env m (m.getMem (regs .x13 + 8#64)) (16 * (m.getMem (regs .x13 + 0x10#64)).toNat)
  bc : ∃ bc, Spec.Walk.BytecodeAt env m (regs .x11) bc
  pos : Field.ESumBlocksB.PosW env m top (vecPtr m (regs .x11)) 0 (vecLen m (regs .x11)).toNat
    (min (m.getMem (regs .x11 + 24#64)).toNat (2 ^ 14))
  fit : (env.next m).toNat + wB ≤ env.heapEnd.toNat

/-- **The precondition with no abort**: `WalkT.PreT` and `CtxB` at the entry's stack pointer. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ CtxB env (regs .x2) regs m

/-- **`walk` with no abort**: `PreB` to `WalkT.PostT`, writing at most `WalkT.Out`. -/
def specB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostT env) Out

/-! ## What the joins carry -/

/-- **From `Transcript::new` on**: no ground challenge waiting, the stream `Placed`, `NEXT` within `c` of the
    entry's. -/
def TB (env : Env) (top : Word) (m : MachineState) (c : Nat) (M : MachineState) : Prop :=
  Ground M (tr top) false ∧ StreamPlaced env M (tr top) ∧ (env.next M).toNat ≤ (env.next m).toNat + c

/-- **The bytecode's facts** in `M`, until `verify_bus_balance`: a Model bytecode, `PosW` at the stack top `top`. -/
def BcB (env : Env) (top : Word) (regs : Reg → Word) (M : MachineState) : Prop :=
  (∃ bc, Spec.Walk.BytecodeAt env M (regs .x11) bc) ∧
    Field.ESumBlocksB.PosW env M top (vecPtr M (regs .x11)) 0 (vecLen M (regs .x11)).toNat
      (min (M.getMem (regs .x11 + 24#64)).toNat (2 ^ 14))

/-- **The `Layout` at `a` is a Model layout** `l` (`build_layout`'s, `LayoutOkI`, `RowsOk`) with `P l`. -/
def LayM (env : Env) (M : MachineState) (a : Word) (P : Model.LayoutRust → Prop) : Prop :=
  ∃ l bc, Spec.Layout.BuildLayout.BuiltLayoutAt env M a l bc ∧ LayoutOkI l ∧ Bus.BusBalB.RowsOk l ∧ P l

/-- The push layout's depth: the length of `verify_bus_balance`'s point. -/
abbrev pDepth (l : Model.LayoutRust) : Nat := (Model.busLayoutRust [0, l.logMemory, l.logBytecode] l.push).depth

/-- The `Layout`'s address in the frame from `S2` on: `sp + 0x200`. -/
abbrev lay (top : Word) : Word := top + 18446744073709550864#64

/-- The callees' result slot: `sp + 0x2c0`. -/
abbrev slot (top : Word) : Word := top + 18446744073709551056#64

/-- The stack claims' header: `sp + 0x458`. -/
abbrev scl (top : Word) : Word := top + 18446744073709551464#64

/-- **The out-of-domain point's length word** (`sp + 0x60`, `W3`'s) is `stack_log`. -/
def OodW (top : Word) (M : MachineState) (l : Model.LayoutRust) : Prop :=
  (M.getMem (top + 18446744073709550448#64)).toNat = l.stackLog

/-- **The forms, `n` `Vec<Form>` headers at `q`** (`BusBalB.FormsOut` over a pointer and a count): six tables, each
    three Model forms reading only the table's first `TABLE_WIDTHS[o]` columns. -/
def FormsQ (env : Env) (M : MachineState) (q : Word) (n : Nat) : Prop :=
  n = 6 ∧ ∀ o, o < 6 → ∃ fs, Spec.Bus.FormsAt env M (q + BitVec.ofNat 64 (24 * o)) fs ∧ fs.length = 3 ∧
    ∀ f ∈ fs, FormIdxOk (Bus.BusBalB.wOf o) f

/-- **`n` column claims at `q` fit the `Layout` at `la`** (`extend_desugared`'s `ClaimOk`), and number at most
    `K`. -/
def ClaimsFit (q la : Word) (n K : Nat) (M : MachineState) : Prop :=
  n ≤ K ∧ ∀ j, j < n → ClaimOk (q + BitVec.ofNat 64 (48 * j)) la M

/-- **`verify_bus_balance`'s result at `a`, past its `Ok`**: the forms (`+ 72`) `FormsOut`; the point (`+ 48`) of the
    push layout's depth; three totals (`+ 96`); at most four claims (`+ 0`), each fitting the `Layout` at
    `la`. -/
def BusX (env : Env) (M : MachineState) (a la : Word) (l : Model.LayoutRust) : Prop :=
  Bus.BusBalB.FormsOut env M (a + 72#64) ∧ (vecLen M (a + 48#64)).toNat = pDepth l ∧
    (vecLen M (a + 96#64)).toNat = 3 ∧
    ClaimsFit (vecPtr M a) la (vecLen M a).toNat 4 M

/-- **`table_sumcheck`'s rows at `q`** (`n` of them): six, row `j`'s point (`+ 0`) `heights[j]` long and its values
    (`+ 24`) `TABLE_WIDTHS[j]` long and `Placed`. -/
def RowsW (env : Env) (M : MachineState) (q : Word) (n : Nat) (l : Model.LayoutRust) : Prop :=
  n = 6 ∧ ∀ j, j < 6 →
    (vecLen M (q + BitVec.ofNat 64 (48 * j))).toNat = l.tableLogHeights.getD j 0 ∧
    (vecLen M (q + BitVec.ofNat 64 (48 * j + 24))).toNat = Bus.BusBalB.wOf j ∧
    Placed env M (vecPtr M (q + BitVec.ofNat 64 (48 * j + 24))) (16 * Bus.BusBalB.wOf j)

/-- **The column claims' iterator at `sp + 0x2c0`** (`extend_desugared`'s `ClaimsOk` at its `a1`): every claim from
    the cursor to the end fits the iterator's `Layout`, at most `160` of them. -/
def ItFit (top : Word) (M : MachineState) : Prop :=
  ((M.getMem (slot top + 8#64)).toNat - (M.getMem (slot top)).toNat) / 48 ≤ 160 ∧
    ∀ j : Nat, 48 * j + 48 ≤ (M.getMem (slot top + 8#64)).toNat - (M.getMem (slot top)).toNat →
      ClaimOk (M.getMem (slot top) + BitVec.ofNat 64 (48 * j)) (M.getMem (slot top + 16#64)) M

/-! ## The cuts -/

/-- **Step 14**, the prologue done: `I14`, `NEXT` the entry's, the bytecode's facts and the proof's stream as at the
    entry. -/
def I14B : Inv := fun env ret top regs m R M =>
  I14 env ret top regs m R M ∧ env.next M = env.next m ∧ BcB env top regs M ∧
    ((M.getMem (regs .x13 + 0x10#64)).toNat = 0 ∨
      Placed env M (M.getMem (regs .x13 + 8#64)) (16 * (M.getMem (regs .x13 + 0x10#64)).toNat))

/-- **Step 23**, after `Transcript::new`: `I23`, `TB` within `0`, `BcB`. -/
def I23B : Inv := fun env ret top regs m R M =>
  I23 env ret top regs m R M ∧ TB env top m 0 M ∧ BcB env top regs M

/-- **Step 73**, before `build_layout`: `I73`, `TB` within `k1`, `BcB`, the rows' buffer (`s1`) allocated. -/
def I73B : Inv := fun env ret top regs m R M =>
  I73 env ret top regs m R M ∧ TB env top m k1 M ∧ BcB env top regs M ∧ env.Live M (R .x9) 48

/-- **Step 85**, `build_layout` returned `Ok`: `I85`, `TB` within `k45`, `BcB`, the `Layout` at the slot `LayM`. -/
def I85B : Inv := fun env ret top regs m R M =>
  I85 env ret top regs m R M ∧ TB env top m k45 M ∧ BcB env top regs M ∧ LayM env M (slot top) fun _ => True

/-- **Step 129**, before `verify_bus_balance`: `I129`, `TB` within `k2`, `BcB`, the `Layout` at `sp + 0x200`
    `LayM`, the out-of-domain point (length `s4`) of `stack_log` elements. -/
def I129B : Inv := fun env ret top regs m R M =>
  I129 env ret top regs m R M ∧ TB env top m k2 M ∧ BcB env top regs M ∧
    LayM env M (lay top) fun l => (R .x20).toNat = l.stackLog

/-- **Step 138**, `verify_bus_balance` returned `Ok`: `I138`, `TB` within `k48`, `LayM` with the out-of-domain
    point's length and the result `BusX`. -/
def I138B : Inv := fun env ret top regs m R M =>
  I138 env ret top regs m R M ∧ TB env top m k48 M ∧
    LayM env M (lay top) fun l => (R .x20).toNat = l.stackLog ∧ BusX env M (slot top) (lay top) l

/-- **Step 252**, after `powers`: `I252`, `TB` within `k3`, `LayM` with `OodW`; the claims (pointer `sp + 0x90`,
    length `sp + 0x70`) fitting the `Layout`, at most four; the bus point (`s2`, length `sp + 0x88`) of the push
    layout's depth; the forms (`sp + 0x78`, `sp + 0x80`) `FormsQ`; three totals (`s10`); `n_constraints`
    (`s8`) the Model's. -/
def I252B : Inv := fun env ret top regs m R M =>
  I252 env ret top regs m R M ∧ TB env top m k3 M ∧
    LayM env M (lay top) fun l => OodW top M l ∧
      ClaimsFit (M.getMem (top + 18446744073709550496#64)) (lay top)
        (M.getMem (top + 18446744073709550464#64)).toNat 4 M ∧
      (M.getMem (top + 18446744073709550488#64)).toNat = pDepth l ∧
      FormsQ env M (M.getMem (top + 18446744073709550472#64)) (M.getMem (top + 18446744073709550480#64)).toNat ∧
      (R .x26).toNat = 3 ∧ (R .x24).toNat = Model.nConstraintsRust.sum

/-- **Step 285**, `table_sumcheck` returned: `I285`, `NEXT` within `k4`, the stream `Placed`, `LayM` with `OodW` and
    the claims fitting the `Layout`, and unless `Err` no ground challenge waiting and the rows `RowsW`. -/
def I285B : Inv := fun env ret top regs m R M =>
  I285 env ret top regs m R M ∧ StreamPlaced env M (tr top) ∧ (env.next M).toNat ≤ (env.next m).toNat + k4 ∧
    LayM env M (lay top) fun l => OodW top M l ∧
      ClaimsFit (M.getMem (top + 18446744073709550496#64)) (lay top)
        (M.getMem (top + 18446744073709550464#64)).toNat 4 M ∧
      (M.getMem (slot top) ≠ 18446744073709551615#64 →
        Ground M (tr top) false ∧ RowsW env M (vecPtr M (slot top)) (vecLen M (slot top)).toNat l)

/-- **Step 524**, before `verify_keccak`: `I524`, `TB` within `k5`, `LayM` with `OodW`, the column claims (header
    `sp + 0x3c8`) fitting the `Layout`, at most `159`, and the rows (pointer `sp + 0x30`, count `sp + 0x28`)
    `RowsW`. -/
def I524B : Inv := fun env ret top regs m R M =>
  I524 env ret top regs m R M ∧ TB env top m k5 M ∧
    LayM env M (lay top) fun l => OodW top M l ∧
      ClaimsFit (M.getMem (top + 18446744073709551328#64)) (lay top)
        (M.getMem (top + 18446744073709551336#64)).toNat 159 M ∧
      RowsW env M (M.getMem (top + 18446744073709550400#64)) (M.getMem (top + 18446744073709550392#64)).toNat l

/-- **Step 541**, `verify_keccak` returned: `I541`, `NEXT` within `k6`, the stream `Placed`, `LayM` with `OodW` and
    the column claims fitting the `Layout`, at most `159`, and unless `Err` no ground challenge waiting and its
    result's shape (`VerifyKeccakB.PostXL` at `log_steps`): the inputs' point (`+ 16`) `log_steps + 6` long, `64`
    slices (`+ 40`), unless `None` the outputs' point (`+ 64`) `log_steps + 6` long. -/
def I541B : Inv := fun env ret top regs m R M =>
  I541 env ret top regs m R M ∧ StreamPlaced env M (tr top) ∧ (env.next M).toNat ≤ (env.next m).toNat + k6 ∧
    LayM env M (lay top) fun l => OodW top M l ∧
      ClaimsFit (M.getMem (top + 18446744073709551328#64)) (lay top)
        (M.getMem (top + 18446744073709551336#64)).toNat 159 M ∧
      (M.getMem (slot top) ≠ 18446744073709551615#64 →
        Ground M (tr top) false ∧ (M.getMem (slot top + 16#64)).toNat = l.keccak.logSteps + 6 ∧
          (M.getMem (slot top + 40#64)).toNat = 64 ∧
          (M.getMem (slot top + 48#64) ≠ 18446744073709551615#64 →
            (M.getMem (slot top + 64#64)).toNat = l.keccak.logSteps + 6))

/-- **Step 661**, before `extend_desugared`: `I661`, `TB` within `k7`, `LayM` with `OodW`, the iterator's claims
    fitting its `Layout` (`ItFit`), the stack claims (one, the ring claim) fitting a point of `stack_log`
    variables, the placements `Away` from them. -/
def I661B : Inv := fun env ret top regs m R M =>
  I661 env ret top regs m R M ∧ TB env top m k7 M ∧
    LayM env M (lay top) fun l => OodW top M l ∧ ItFit top M ∧
      Runtime.ExtendDesugaredB.SC l.stackLog (scl top) M ∧
      Runtime.ExtendDesugaredT.Away M (scl top) (M.getMem (lay top + 104#64))
        (24 * (M.getMem (lay top + 112#64)).toNat)

/-- **Step 665**, `extend_desugared` returned: `I665`, `TB` within `k8`, `LayM` with `OodW`, the stack claims fitting
    a point of `stack_log` variables, at most `161`. -/
def I665B : Inv := fun env ret top regs m R M =>
  I665 env ret top regs m R M ∧ TB env top m k8 M ∧
    LayM env M (lay top) fun l => OodW top M l ∧ Runtime.ExtendDesugaredB.SC l.stackLog (scl top) M ∧
      (vecLen M (scl top)).toNat ≤ 161

/-- **Step 691**, before `verify_stacked_opening`: `I691`, `TB` within `k9`, `LayM` with the stack claims' slice
    (pointer `s5`, count `s6`, at most `162`) fitting a point of `stack_log` variables, empty or `Placed`. -/
def I691B : Inv := fun env ret top regs m R M =>
  I691 env ret top regs m R M ∧ TB env top m k9 M ∧
    LayM env M (lay top) fun l => (R .x22).toNat ≤ 162 ∧ StackClaimsOk l.stackLog (R .x21) (R .x22).toNat M ∧
      ((R .x22).toNat = 0 ∨ Placed env M (R .x21) (80 * (R .x22).toNat))

/-! ## The parts -/

/-- **A part of `walk` with no abort**: `WalkT.Part` with no abort accepted and `CtxB` at the entry. -/
def PartB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) (pc : Nat) (I : Inv) (outs : List (Nat × Inv)) :
    Prop :=
  ∀ {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState},
    env.stackLimit.toNat + need ≤ top.toNat → top.toNat % 16 = 0 → Windows env top m → regs .x2 = top →
    Ctx env top regs m → CtxB env top regs m → (∀ o ∈ outs, Goes env p i Q ret top rest regs m o.1 o.2) →
    Goes env p i Q ret top rest regs m pc I

/-- `S0B`: through `Transcript::new`. -/
def S0B (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  PartB env p i need 28 I14B [(46, I23B)]

/-- `S1B`: the announced words, their checks, the rows' copy. -/
def S1B (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  PartB env p i need 46 I23B [(146, I73B), (402, X201)]

/-- `P45B`: around `build_layout` (45). -/
def P45B (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  PartB env p i need 146 I73B [(170, I85B), (402, X201)]

/-- `S2B`: the `Layout` moved, `stack_log`'s check, the root, `read_ood`. -/
def S2B (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  PartB env p i need 170 I85B [(258, I129B), (472, X236)]

/-- `P48B`: around `verify_bus_balance` (48). -/
def P48B (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  PartB env p i need 258 I129B [(276, I138B), (472, X236)]

/-- `S3B`: `n_constraints`, the grind, `xi`, `powers`. -/
def S3B (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  PartB env p i need 276 I138B [(504, I252B), (384, X192)]

/-- `S4B`: the powers' split, `dot`, `table_sumcheck` (54). -/
def S4B (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  PartB env p i need 504 I252B [(570, I285B), (384, X192)]

/-- `S5B`: the column claims' loop, the public input's claims. -/
def S5B (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  PartB env p i need 570 I285B [(1048, I524B), (384, X192)]

/-- `S6B`: `verify_keccak` (60). -/
def S6B (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  PartB env p i need 1048 I524B [(1082, I541B), (384, X192)]

/-- `S7B`: the outputs' claim, `ring_switch` (61), the ring claim boxed, the iterator. -/
def S7B (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  PartB env p i need 1082 I541B [(1322, I661B), (384, X192)]

/-- `S8B`: `extend_desugared` (64). -/
def S8B (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  PartB env p i need 1322 I661B [(1330, I665B), (384, X192)]

/-- `S9B`: the out-of-domain claim pushed. -/
def S9B (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  PartB env p i need 1330 I665B [(1382, I691B), (384, X192)]

/-- `P66B`: around `verify_stacked_opening` (66). -/
def P66B (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  PartB env p i need 1382 I691B [(1404, I702), (1424, X712)]

/-- `S10B`: `finish`, the `Summary` stored or an error. -/
def S10B (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  PartB env p i need 1404 I702 [(1424, X712)]

/-- `E712B`: the stack claims dropped. -/
def E712B (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop := PartB env p i need 1424 X712 [(384, X192)]

/-- `E192B`: the bus forms dropped. -/
def E192B (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop := PartB env p i need 384 X192 [(472, X236)]

/-- `E236B`: the `Layout` dropped. -/
def E236B (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop := PartB env p i need 472 X236 [(402, X201)]

end Rv64mc.Proof.WalkB

/-- info: 'Rv64mc.Proof.WalkB.wB_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkB.wB_lt

/-- info: 'Rv64mc.Proof.WalkB.cP45_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkB.cP45_ok
