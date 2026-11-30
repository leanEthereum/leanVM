/-
  Rv64mc.Proof.Layout.BuildLayoutF.Inv

  The functional contract of `build_layout` (function 45) and the join invariants its parts share, each a total
  proof's (`BuildLayoutT`) with the values added.

  The contract (`SpecF`): from `BuildLayoutT.PreT` and the specification's `PreR` (the bytecode `bc` and the rows
  `rows` at their arguments, the result's slot in the caller's frame), `BuildLayoutT.PostT` and the specification's
  `Post`: the result is `Model.buildLayoutRust bc.len log_memory rows` (`ResultLayoutAt`).

  The values after `tables`' call (`XF`, beside `SF` with the same witnesses: `tables`' return `MT`, the tables'
  buffer `B`, the heights' pointer `hp` and length `hl`): the guard the entry checked, `hl` the Model's number of
  heights, the heights' values and the tables' values (`TVF`) frozen at `MT` (read later through `SF`'s `Kb`),
  `log_bytecode` in the frame at `sp + 0x20`, and the three vectors of `BusBlock`s holding the Model's blocks so far
  (`V3F`: each block's coordinates `CoordsIn` a region allocated since `MT`, off the three buffers, and its three
  words).

  The joins: `OIF k` at the outer loop's head (pc 424, `OIn`'s), `TBF k` after table `k`'s push and pull blocks
  (pc 514, `TB`'s), `MSF` past the loop (pc 630, `MS`'s), `ErrSF` at the placements' error (pc 864, `ErrS`'s, the
  Model refusing), `OkSF` at the `Layout`'s stores (pc 914, `OkS`'s, the placements and the stack's and Keccak's
  words). The statements the groups of parts prove: `B1Stmt` (`OIF k` to `TBF k`), `B2Stmt` (`TBF k` to
  `OIF (k + 1)` or `MSF`), `OuterF` (the loop, `outerF_of`), `TailF` (`MSF` to the two tails).

  ## Main definitions

  * `PreF`, `PostF`, `SpecF`, `specW`
  * `HV`, `TabV`, `TVF`, `BlkR`, `VF`, `V3F`, `XF`
  * `OIF`, `TBF`, `MSF`, `ErrSF`, `OkSF`
  * `B1Stmt`, `B2Stmt`, `OuterF`, `TailF`

  ## Main results

  * `ofF`, `outerF_of`
-/

import Rv64mc.Proof.Layout.BuildLayoutF.Model
import Rv64mc.Proof.Layout.BuildLayoutT.Total
import Rv64mc.Proof.Layout.TablesCopyF
import Rv64mc.Proof.Layout.ExtendTrustedF
import Rv64mc.Spec.Layout.BuildLayoutR

namespace Rv64mc.Proof.Layout.BuildLayoutF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Model
open Rv64mc.Spec.Layout (ElemsAt OptPlacementAt UsizesAt)
open Rv64mc.Spec.Transcript (ArrayAt)
open Rv64mc.Proof.Layout.BuildLayoutT (OIn TB MS ErrS OkS SF Off3 hP hQ hC)
open Rv64mc.Proof.Layout.PairW (FlushesIn)
open Rv64mc.Proof.Layout.FormInKeep (CoordsIn)
open LeanVM.Protocol.Verifier (BusBlock)

/-! ## The contract -/

/-- **The functional precondition**: the total one and the specification's, its slot in the caller's frame. -/
def PreF (env : Env) (bc : BytecodeRust) (rows : List (BitVec 64)) (regs : Reg → Word) (m : MachineState) : Prop :=
  BuildLayoutT.PreT env regs m ∧ Spec.Layout.BuildLayout.PreR env bc rows regs m

/-- **The functional postcondition**: the total one and the specification's, `Model.buildLayoutRust`'s result. -/
def PostF (env : Env) (bc : BytecodeRust) (rows : List (BitVec 64)) (regs : Reg → Word) (m : MachineState)
    (r' : Reg → Word) (m' : MachineState) : Prop :=
  BuildLayoutT.PostT env regs m r' m' ∧ Spec.Layout.BuildLayout.Post env bc rows regs m r' m'

/-- **The functional total contract of `build_layout`.** -/
def SpecF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ bc rows, HoldsT env p i need (PreF env bc rows) (PostF env bc rows) BuildLayoutT.OutT AbortStop

/-- **The windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ bc rows, HoldsW env p i need (PreF env bc rows) (PostF env bc rows) BuildLayoutT.OutT

theorem ofF {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecF env p i need) : specW env p i need :=
  fun bc rows => (h bc rows).holds_abort_code

/-! ## The values after `tables`' call -/

/-- **The heights' values** at `hp`. -/
def HV (M : MachineState) (hp : Word) (rows : List (BitVec 64)) : Prop := UsizesAt M hp (hsOf rows)

/-- **Table `i`'s values** in the buffer at `B`: its padding and its flushes, `Model.tablesRust`'s. -/
def TabV (env : Env) (M : MachineState) (B : Word) (i : Nat) : Prop :=
  (vecLen M (B + BitVec.ofNat 64 (80 * i))).toNat = (tablesRust.getD i default).padding.length ∧
    EListAt M (vecPtr M (B + BitVec.ofNat 64 (80 * i))) ((tablesRust.getD i default).padding.map limbs) ∧
    FlushesIn env M (B + BitVec.ofNat 64 (80 * i + 24)) (tablesRust.getD i default).flushes

/-- **The six tables' values** at `B`. -/
def TVF (env : Env) (M : MachineState) (B : Word) : Prop := ∀ i, i < 6 → TabV env M B i

/-- **The `BusBlock` at `a` holds `b`**: its coordinates in a region allocated since `N`, below `NEXT`, off the
    three vectors' buffers, and its `log_rows`, `rows` and `owner` words. -/
def BlkR (env : Env) (N : Nat) (M : MachineState) (P Q C a : Word) (b : BusBlock) : Prop :=
  (∃ lo hi : Word, N ≤ lo.toNat ∧ hi.toNat ≤ (env.next M).toNat ∧ CoordsIn lo hi M a b.coordinates ∧
      ∀ x : Word, lo.toNat ≤ x.toNat → x.toNat < hi.toNat → Off3 M P Q C x) ∧
    M.getMem (a + 24#64) = BitVec.ofNat 64 b.logRows ∧ M.getMem (a + 32#64) = BitVec.ofNat 64 b.rows ∧
    M.getMem (a + 40#64) = BitVec.ofNat 64 b.owner

/-- **The vector of `BusBlock`s at `h` holds `bs`**: its length, and each block `BlkR`. -/
def VF (env : Env) (N : Nat) (M : MachineState) (P Q C h : Word) (bs : List BusBlock) : Prop :=
  (vecLen M h).toNat = bs.length ∧
    ∀ j (hj : j < bs.length), BlkR env N M P Q C (vecPtr M h + BitVec.ofNat 64 (48 * j)) bs[j]

/-- **`push`, `pull` and `count` hold `bp`.** -/
def V3F (env : Env) (N : Nat) (M : MachineState) (P Q C : Word)
    (bp : List BusBlock × List BusBlock × List BusBlock) : Prop :=
  VF env N M P Q C P bp.1 ∧ VF env N M P Q C Q bp.2.1 ∧ VF env N M P Q C C bp.2.2

/-- **The values after `tables`' call**, with `SF`'s witnesses: the guard, the heights' number, the heights' and
    the tables' values at `tables`' return `MT` (the heights' buffer below `NEXT` there), `log_bytecode` at
    `sp + 0x20`, the three vectors holding `bp`. -/
def XF (env : Env) (top : Word) (regs : Reg → Word) (bc : BytecodeRust) (rows : List (BitVec 64))
    (MT : MachineState) (B hp hl : Word) (M : MachineState) (bp : List BusBlock × List BusBlock × List BusBlock) :
    Prop :=
  Guard bc.len (regs .x12) rows ∧ hl.toNat = (hsOf rows).length ∧ HV MT hp rows ∧
    (hl.toNat = 0 ∨ hp.toNat + 8 * hl.toNat ≤ (env.next MT).toNat) ∧ TVF env MT B ∧
    M.getMem (top + 18446744073709551104#64) = BitVec.ofNat 64 (lbOf bc.len) ∧
    V3F env (env.next MT).toNat M (hP top) (hQ top) (hC top) bp

/-! ## The joins -/

/-- **The outer loop's head** (pc 424) before table `k`: `OIn`, and `XF` with the blocks of the first `k` tables. -/
def OIF (env : Env) (top ret : Word) (regs : Reg → Word) (m : MachineState) (bc : BytecodeRust)
    (rows : List (BitVec 64)) (k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  ∃ MT B hc hp hl, R .x2 = top + 18446744073709551072#64 ∧ R .x27 = BitVec.ofNat 64 k ∧ R .x21 = hl ∧
    R .x19 = hp ∧ R .x20 = regs .x13 ∧ k < hl.toNat ∧ SF env top ret regs m MT B hc hp hl M ∧
    (env.next m).toNat ≤ (env.next MT).toNat ∧ XF env top regs bc rows MT B hp hl M (bpOf rows k)

/-- **After table `k`'s push and pull blocks** (pc 514): `TB`, and `XF` with `midOf rows k`. -/
def TBF (env : Env) (top ret : Word) (regs : Reg → Word) (m : MachineState) (bc : BytecodeRust)
    (rows : List (BitVec 64)) (k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  ∃ MT B hc hp hl, R .x2 = top + 18446744073709551072#64 ∧ R .x27 = BitVec.ofNat 64 k ∧ R .x21 = hl ∧
    R .x9 = hp ∧ R .x20 = regs .x13 ∧ R .x22 = B + BitVec.ofNat 64 (80 * k) ∧ k < hl.toNat ∧
    SF env top ret regs m MT B hc hp hl M ∧ (env.next m).toNat ≤ (env.next MT).toNat ∧
    XF env top regs bc rows MT B hp hl M (midOf rows k)

/-- **Past the outer loop** (pc 630): `MS`, and `XF` with every table's blocks. -/
def MSF (env : Env) (top ret : Word) (regs : Reg → Word) (m : MachineState) (bc : BytecodeRust)
    (rows : List (BitVec 64)) (R : Reg → Word) (M : MachineState) : Prop :=
  ∃ MT B hc hp hl, R .x2 = top + 18446744073709551072#64 ∧ R .x19 = hp ∧ SF env top ret regs m MT B hc hp hl M ∧
    XF env top regs bc rows MT B hp hl M (busBlocksRust tablesRust (hsOf rows) rows)

/-- **At the placements' error** (pc 864): `ErrS`, the Model refusing. -/
def ErrSF (env : Env) (top ret : Word) (regs : Reg → Word) (m : MachineState) (bc : BytecodeRust)
    (rows : List (BitVec 64)) (R : Reg → Word) (M : MachineState) : Prop :=
  ErrS env top ret regs m R M ∧ buildLayoutRust bc.len (regs .x12) rows = none

/-- **At the `Layout`'s stores** (pc 914): `OkS`, `XF` at the outer loop's exit `M0`, the placements `ps` the
    Model's (`mapM`) in the buffer at `x8`, `ps.length` in `x21`, `log_bytecode`, `stack_log` and Keccak's
    `log_steps` in `x18`, `x23`, `x20`. -/
def OkSF (env : Env) (top ret : Word) (regs : Reg → Word) (m : MachineState) (bc : BytecodeRust)
    (rows : List (BitVec 64)) (R : Reg → Word) (M : MachineState) : Prop :=
  ∃ M0 MT B hc hp hl, R .x2 = top + 18446744073709551072#64 ∧ R .x22 = regs .x10 ∧ R .x19 = hp ∧ R .x24 = hl ∧
    SF env top ret regs m MT B hc hp hl M0 ∧ BuildLayoutT.Fr env ret top regs m M0 M ∧
    Runtime.VecReprT.BufT env M (R .x9) (R .x8) 24 ∧ (R .x21).toNat ≤ (R .x9).toNat ∧
    (R .x9).toNat * 24 < 2 ^ 63 ∧
    XF env top regs bc rows MT B hp hl M0 (busBlocksRust tablesRust (hsOf rows) rows) ∧
    ∃ ps, (ksOf bc.len (regs .x12) rows).zipIdx.mapM (placementRust (stackRust (ksOf bc.len (regs .x12) rows)).1) =
        some ps ∧ (R .x21).toNat = ps.length ∧ ArrayAt 24 OptPlacementAt M (R .x8) ps ∧
      R .x18 = BitVec.ofNat 64 (lbOf bc.len) ∧
      R .x23 = BitVec.ofNat 64 (stackRust (ksOf bc.len (regs .x12) rows)).2 ∧
      R .x20 = BitVec.ofNat 64 (keccakShapeOf (hsOf rows)).logSteps

/-! ## The groups' statements -/

/-- What every group's statement assumes of the run and the entry. -/
abbrev Ctx (env : Env) (p : Lprog (Op Reg) Reg) (need : Nat) (bc : BytecodeRust) (rows : List (BitVec 64))
    (Q : State rvIsa → Prop) (top : Word) (regs : Reg → Word) (m : MachineState) : Prop :=
  (∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩) ∧
    env.stackLimit.toNat + need ≤ top.toNat ∧ Windows env top m ∧ top.toNat % 16 = 0 ∧ regs .x2 = top ∧
    PreF env bc rows regs m

/-- **Table `k`'s push and pull blocks** (`OIF k` to `TBF k`). -/
def B1Stmt (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) (bc : BytecodeRust) (rows : List (BitVec 64)) :
    Prop :=
  ∀ (Q : State rvIsa → Prop) (ret top : Word) (rest : List Frame) (regs : Reg → Word) (m : MachineState),
    Ctx env p need bc rows Q top regs m → ∀ k,
    (∀ R M, TBF env top ret regs m bc rows k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 514, ret, top⟩ :: rest, R, M⟩) →
    ∀ R M, OIF env top ret regs m bc rows k R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 424, ret, top⟩ :: rest, R, M⟩

/-- **Table `k`'s count blocks and the loop's step** (`TBF k` to `OIF (k + 1)` or `MSF`). -/
def B2Stmt (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) (bc : BytecodeRust) (rows : List (BitVec 64)) :
    Prop :=
  ∀ (Q : State rvIsa → Prop) (ret top : Word) (rest : List Frame) (regs : Reg → Word) (m : MachineState),
    Ctx env p need bc rows Q top regs m → ∀ k,
    (∀ R M, OIF env top ret regs m bc rows (k + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 424, ret, top⟩ :: rest, R, M⟩) →
    (∀ R M, MSF env top ret regs m bc rows R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 630, ret, top⟩ :: rest, R, M⟩) →
    ∀ R M, TBF env top ret regs m bc rows k R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 514, ret, top⟩ :: rest, R, M⟩

/-- **The outer loop** (`OIF 0` to `MSF`). -/
def OuterF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) (bc : BytecodeRust) (rows : List (BitVec 64)) :
    Prop :=
  ∀ (Q : State rvIsa → Prop) (ret top : Word) (rest : List Frame) (regs : Reg → Word) (m : MachineState),
    Ctx env p need bc rows Q top regs m →
    (∀ R M, MSF env top ret regs m bc rows R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 630, ret, top⟩ :: rest, R, M⟩) →
    ∀ R M, OIF env top ret regs m bc rows 0 R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 424, ret, top⟩ :: rest, R, M⟩

/-- **From the loop's exit to the two tails** (`MSF` to `ErrSF` or `OkSF`). -/
def TailF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) (bc : BytecodeRust) (rows : List (BitVec 64)) :
    Prop :=
  ∀ (Q : State rvIsa → Prop) (ret top : Word) (rest : List Frame) (regs : Reg → Word) (m : MachineState),
    Ctx env p need bc rows Q top regs m →
    (∀ R M, ErrSF env top ret regs m bc rows R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 864, ret, top⟩ :: rest, R, M⟩) →
    (∀ R M, OkSF env top ret regs m bc rows R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 914, ret, top⟩ :: rest, R, M⟩) →
    ∀ R M, MSF env top ret regs m bc rows R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 630, ret, top⟩ :: rest, R, M⟩

/-- **The outer loop from its two halves**, by induction on the tables left. -/
theorem outerF_of {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} {bc : BytecodeRust}
    {rows : List (BitVec 64)} (h1 : B1Stmt env p i need bc rows) (h2 : B2Stmt env p i need bc rows) :
    OuterF env p i need bc rows := by
  intro Q ret top rest regs m hc h630
  have key : ∀ d k, 6 - k = d → ∀ R M, OIF env top ret regs m bc rows k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 424, ret, top⟩ :: rest, R, M⟩ := by
    intro d
    induction d with
    | zero =>
      intro k hk R M hI
      obtain ⟨_, _, _, _, hl, _, _, _, _, _, hkl, hS, _⟩ := hI
      have := hS.2.2.2.1.2.1
      omega
    | succ d ih =>
      intro k hk
      exact h1 Q ret top rest regs m hc k (h2 Q ret top rest regs m hc k (ih (k + 1) (by omega)) h630)
  exact key _ 0 rfl

end Rv64mc.Proof.Layout.BuildLayoutF

namespace Rv64mc.Proof.Layout.BuildLayoutF

open RiscvZkvm.Rv64 Rv64mc.Spec.Runtime
open Rv64mc.Proof.Layout.BuildLayoutT (Off3)
open Rv64mc.Proof.Layout.FormInKeep (coordsIn_move)
open LeanVM.Protocol.Verifier (BusBlock)

variable {env : Env}

/-! ## Moving and keeping the blocks' values -/

/-- **A block's values moved**: its six words copied to `a'`, every word below `NEXT` kept, `NEXT` no lower, and
    `Off3` kept below `NEXT`. -/
theorem BlkR.move {N : Nat} {M M' : MachineState} {P Q C a a' : Word} {b : BusBlock}
    (h : BlkR env N M P Q C a b)
    (hw : ∀ o, o < 6 → M'.getMem (a' + BitVec.ofNat 64 (8 * o)) = M.getMem (a + BitVec.ofNat 64 (8 * o)))
    (hk : ∀ x : Word, x.toNat < (env.next M).toNat → M'.getMem x = M.getMem x)
    (hn : (env.next M).toNat ≤ (env.next M').toNat)
    (hoff : ∀ x : Word, x.toNat < (env.next M).toNat → Off3 M P Q C x → Off3 M' P Q C x) :
    BlkR env N M' P Q C a' b := by
  obtain ⟨⟨lo, hi, h1, h2, hc, ho⟩, w24, w32, w40⟩ := h
  refine ⟨⟨lo, hi, h1, by omega, coordsIn_move hc (fun j hj => hw j (by omega)) fun x _ hx => hk x (by omega),
    fun x hx1 hx2 => hoff x (by omega) (ho x hx1 hx2)⟩, ?_, ?_, ?_⟩
  · exact (hw 3 (by omega)).trans w24
  · exact (hw 4 (by omega)).trans w32
  · exact (hw 5 (by omega)).trans w40

/-- **A vector's values kept** by a memory agreeing below `NEXT` and on its header's pointer and length, `NEXT` no
    lower, `Off3` kept below `NEXT`. -/
theorem VF.keep {N : Nat} {M M' : MachineState} {P Q C h : Word} {bs : List BusBlock}
    (hv : VF env N M P Q C h bs) (hb : ∀ j, j < bs.length → (vecPtr M h).toNat + 48 * j + 48 ≤ (env.next M).toNat)
    (hk : ∀ x : Word, x.toNat < (env.next M).toNat → M'.getMem x = M.getMem x)
    (hn : (env.next M).toNat ≤ (env.next M').toNat) (hp : vecPtr M' h = vecPtr M h) (hl : vecLen M' h = vecLen M h)
    (hoff : ∀ x : Word, x.toNat < (env.next M).toNat → Off3 M P Q C x → Off3 M' P Q C x) :
    VF env N M' P Q C h bs := by
  obtain ⟨hlen, hB⟩ := hv
  refine ⟨by rw [hl]; exact hlen, fun j hj => ?_⟩
  have hbj := hb j hj
  have hlt := (env.next M).isLt
  rw [hp]
  refine (hB j hj).move (fun o ho => hk _ ?_) hk hn hoff
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have e1 : (48 * j) % 2 ^ 64 = 48 * j := Nat.mod_eq_of_lt (by omega)
  have e2 : (8 * o) % 2 ^ 64 = 8 * o := Nat.mod_eq_of_lt (by omega)
  rw [e1, e2, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

end Rv64mc.Proof.Layout.BuildLayoutF
