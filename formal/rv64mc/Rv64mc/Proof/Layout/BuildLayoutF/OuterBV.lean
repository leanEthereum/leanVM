/-
  Rv64mc.Proof.Layout.BuildLayoutF.OuterBV

  What group B2 (table `k`'s count blocks, `TBF k` to `OIF (k + 1)` or `MSF`) carries of the values. `cbOf rows k l`:
  table `k`'s count block over column `l`, `busBlocksRust`'s. `SW`: the frame words `sp + 0x1a0` and `sp + 0x148`,
  the height and the row of table `k` (labels 223, 224), which the count blocks' stores read back (labels 282, 283).
  `TBF2`: `TBF` with `SW`, which `TBF` lacks; `B2Stmt2`: `B2Stmt` from `TBF2`. `XS`: `XF`'s facts frozen at `tables`'
  return. `VB`: the blocks of a vector of `BusBlock`s, without its length word (`count`'s, behind in the inner loop).
  `P208F`, `IIF`: `P208` and `II` with the values.

  The keep lemmas: a block's values moved to new words with its region kept off the three buffers (`BlkR.move'`),
  for a list (`VB.move`), and kept by a memory agreeing below `NEXT` with the headers kept (`VB.keepK`, `VF.keepK`).

  ## Main definitions

  * `cbOf`, `SW`, `TBF2`, `B2Stmt2`, `XS`, `VB`, `P208F`, `IIF`

  ## Main results

  * `xf_iff`, `opcode_eq`, `cols_lt`, `b2_of`
  * `off3_congr`, `BlkR.move'`, `VB.move`, `VI.word_lt`, `VB.keepK`, `VF.keepK`
-/

import Rv64mc.Proof.Layout.BuildLayoutF.Inv
import Rv64mc.Proof.Layout.BuildLayoutT.OuterE

namespace Rv64mc.Proof.Layout.BuildLayoutF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Model
open Rv64mc.Proof.Layout.BuildLayoutT (Off3 InB VI hP hQ hC Kb)
open Rv64mc.Proof.Layout.FormInKeep (CoordsIn coordsIn_move)
open LeanVM.Protocol.Verifier (BusBlock)

/-- **Table `k`'s count block over column `l`**, as `busBlocksRust` builds it. -/
def cbOf (rows : List (BitVec 64)) (k l : Nat) : BusBlock :=
  blkOf (tablesRust.getD k default) ((hsOf rows).getD k 0) (rows.getD k 0#64) [colRust l 0]

/-- **Table `k`'s height and row in the frame** at `sp + 0x1a0` and `sp + 0x148`. -/
def SW (top : Word) (rows : List (BitVec 64)) (k : Nat) (M : MachineState) : Prop :=
  M.getMem (top + 18446744073709551488#64) = BitVec.ofNat 64 ((hsOf rows).getD k 0) ∧
    M.getMem (top + 18446744073709551400#64) = rows.getD k 0#64

/-- **`TBF` with the height and the row in the frame.** -/
def TBF2 (env : Env) (top ret : Word) (regs : Reg → Word) (m : MachineState) (bc : BytecodeRust)
    (rows : List (BitVec 64)) (k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  TBF env top ret regs m bc rows k R M ∧ SW top rows k M

/-- **`B2Stmt` from `TBF2`.** -/
def B2Stmt2 (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) (bc : BytecodeRust) (rows : List (BitVec 64)) :
    Prop :=
  ∀ (Q : State rvIsa → Prop) (ret top : Word) (rest : List Frame) (regs : Reg → Word) (m : MachineState),
    Ctx env p need bc rows Q top regs m → ∀ k,
    (∀ R M, OIF env top ret regs m bc rows (k + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 424, ret, top⟩ :: rest, R, M⟩) →
    (∀ R M, MSF env top ret regs m bc rows R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 630, ret, top⟩ :: rest, R, M⟩) →
    ∀ R M, TBF2 env top ret regs m bc rows k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 514, ret, top⟩ :: rest, R, M⟩

/-- `B2Stmt` from `B2Stmt2` where `TBF` gives the frame's two words. -/
theorem b2_of {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} {bc : BytecodeRust} {rows : List (BitVec 64)}
    (h : B2Stmt2 env p i need bc rows)
    (hsw : ∀ top ret regs m k R M, TBF env top ret regs m bc rows k R M → SW top rows k M) :
    B2Stmt env p i need bc rows :=
  fun Q ret top rest regs m hc k h424 h630 R M hT =>
    h Q ret top rest regs m hc k h424 h630 R M ⟨hT, hsw _ _ _ _ _ _ _ hT⟩

/-- **`XF`'s facts frozen at `tables`' return** `MT`. -/
def XS (env : Env) (regs : Reg → Word) (bc : BytecodeRust) (rows : List (BitVec 64)) (MT : MachineState)
    (B hp hl : Word) : Prop :=
  Guard bc.len (regs .x12) rows ∧ hl.toNat = (hsOf rows).length ∧ HV MT hp rows ∧
    (hl.toNat = 0 ∨ hp.toNat + 8 * hl.toNat ≤ (env.next MT).toNat) ∧ TVF env MT B

theorem xf_iff {env : Env} {top : Word} {regs : Reg → Word} {bc : BytecodeRust} {rows : List (BitVec 64)}
    {MT : MachineState} {B hp hl : Word} {M : MachineState} {bp : List BusBlock × List BusBlock × List BusBlock} :
    XF env top regs bc rows MT B hp hl M bp ↔ XS env regs bc rows MT B hp hl ∧
      M.getMem (top + 18446744073709551104#64) = BitVec.ofNat 64 (lbOf bc.len) ∧
      V3F env (env.next MT).toNat M (hP top) (hQ top) (hC top) bp :=
  ⟨fun ⟨a, b, c, d, e, f, g⟩ => ⟨⟨a, b, c, d, e⟩, f, g⟩, fun ⟨⟨a, b, c, d, e⟩, f, g⟩ => ⟨a, b, c, d, e, f, g⟩⟩

/-- **The blocks `bs` of the vector at `h`**, its length word aside. -/
def VB (env : Env) (N : Nat) (M : MachineState) (P Q C h : Word) (bs : List BusBlock) : Prop :=
  ∀ j (hj : j < bs.length), BlkR env N M P Q C (vecPtr M h + BitVec.ofNat 64 (48 * j)) bs[j]

open Rv64mc.Proof.Layout.BuildLayoutT (SFc) in
/-- **At label 208** after table `k`'s blocks (`P208`): `count` holding `nC` blocks, its length word behind, and the
    values: `XS`, `log_bytecode`, the blocks of the first `k + 1` tables. -/
def P208F (env : Env) (top ret : Word) (regs : Reg → Word) (m : MachineState) (bc : BytecodeRust)
    (rows : List (BitVec 64)) (k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  ∃ MT B hc hp hl nC, R .x2 = top + 18446744073709551072#64 ∧ R .x27 = BitVec.ofNat 64 k ∧ R .x21 = hl ∧
    R .x9 = hp ∧ R .x20 = regs .x13 ∧ k < hl.toNat ∧ (env.next m).toNat ≤ (env.next MT).toNat ∧
    R .x18 = BitVec.ofNat 64 nC ∧ (vecLen M (hC top)).toNat ≤ nC ∧ nC ≤ (vecCap M (hC top)).toNat ∧
    SFc env top ret regs m MT B hc hp hl nC M ∧ XS env regs bc rows MT B hp hl ∧
    M.getMem (top + 18446744073709551104#64) = BitVec.ofNat 64 (lbOf bc.len) ∧
    VF env (env.next MT).toNat M (hP top) (hQ top) (hC top) (hP top) (bpOf rows (k + 1)).1 ∧
    VF env (env.next MT).toNat M (hP top) (hQ top) (hC top) (hQ top) (bpOf rows (k + 1)).2.1 ∧
    VB env (env.next MT).toNat M (hP top) (hQ top) (hC top) (hC top) (bpOf rows (k + 1)).2.2 ∧
    nC = (bpOf rows (k + 1)).2.2.length

open Rv64mc.Proof.Layout.BuildLayoutT (SFc) in
/-- **The inner loop's head** (label 272, `II`) with the values: `XS`, `log_bytecode`, `push` and `pull` holding
    `midOf rows k`'s, `count` the first `j` of table `k`'s count blocks past `midOf rows k`'s, the count columns `n` of
    them at `cols` (wherever the static data hold), the height and the row in the frame. -/
def IIF (env : Env) (top ret : Word) (regs : Reg → Word) (m : MachineState) (bc : BytecodeRust)
    (rows : List (BitVec 64)) (k n j : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  ∃ MT B hc hp hl cols L0, R .x2 = top + 18446744073709551072#64 ∧ R .x27 = BitVec.ofNat 64 k ∧ R .x21 = hl ∧
    R .x9 = hp ∧ R .x20 = regs .x13 ∧ R .x22 = B + BitVec.ofNat 64 (80 * k) ∧ k < hl.toNat ∧
    (env.next m).toNat ≤ (env.next MT).toNat ∧ SFc env top ret regs m MT B hc hp hl (L0 + j) M ∧
    (vecLen M (hC top)).toNat = L0 ∧ L0 + n ≤ (vecCap M (hC top)).toNat ∧ j < n ∧
    R .x18 = BitVec.ofNat 64 (L0 + j) ∧ R .x8 = vecPtr M (hC top) + BitVec.ofNat 64 (48 * (L0 + j)) ∧
    R .x24 = BitVec.ofNat 64 (n - j) ∧ R .x23 = cols + BitVec.ofNat 64 (8 * j) ∧
    (∀ i, i < n → inWindow (cols + BitVec.ofNat 64 (8 * i)) 8 = true ∧
      (cols + BitVec.ofNat 64 (8 * i)).toNat % 8 = 0) ∧
    XS env regs bc rows MT B hp hl ∧ M.getMem (top + 18446744073709551104#64) = BitVec.ofNat 64 (lbOf bc.len) ∧
    VF env (env.next MT).toNat M (hP top) (hQ top) (hC top) (hP top) (midOf rows k).1 ∧
    VF env (env.next MT).toNat M (hP top) (hQ top) (hC top) (hQ top) (midOf rows k).2.1 ∧
    VB env (env.next MT).toNat M (hP top) (hQ top) (hC top) (hC top)
      ((midOf rows k).2.2 ++ ((tablesRust.getD k default).countColumns.take j).map (cbOf rows k)) ∧
    L0 = (midOf rows k).2.2.length ∧ n = (tablesRust.getD k default).countColumns.length ∧
    (∀ M', env.Static M' → WordsAt M' cols ((tablesRust.getD k default).countColumns.map (BitVec.ofNat 64))) ∧
    SW top rows k M

theorem opcode_eq : ∀ k, k < 6 → (tablesRust.getD k default).opcode = k := by decide

theorem cols_lt : ∀ k, k < 6 → ∀ l ∈ (tablesRust.getD k default).countColumns, l < 2 ^ 64 := by decide

variable {env : Env}

/-- `Off3` depends only on the three headers' capacities and pointers. -/
theorem off3_congr {M M' : MachineState} {P Q C x : Word} (cP : vecCap M' P = vecCap M P)
    (pP : vecPtr M' P = vecPtr M P) (cQ : vecCap M' Q = vecCap M Q) (pQ : vecPtr M' Q = vecPtr M Q)
    (cC : vecCap M' C = vecCap M C) (pC : vecPtr M' C = vecPtr M C) : Off3 M' P Q C x ↔ Off3 M P Q C x := by
  unfold Off3; rw [InB.congr cP pP, InB.congr cQ pQ, InB.congr cC pC]

/-- **A block's values at new words**: its six words copied to `a'`, its region's words kept wherever off the
    three buffers below `NEXT`, `NEXT` no lower, `Off3` kept below `NEXT`. -/
theorem BlkR.move' {N : Nat} {M M' : MachineState} {P Q C a a' : Word} {b : BusBlock}
    (h : BlkR env N M P Q C a b)
    (hw : ∀ o, o < 6 → M'.getMem (a' + BitVec.ofNat 64 (8 * o)) = M.getMem (a + BitVec.ofNat 64 (8 * o)))
    (hk : ∀ x : Word, x.toNat < (env.next M).toNat → Off3 M P Q C x → M'.getMem x = M.getMem x)
    (hn : (env.next M).toNat ≤ (env.next M').toNat)
    (hoff : ∀ x : Word, x.toNat < (env.next M).toNat → Off3 M P Q C x → Off3 M' P Q C x) :
    BlkR env N M' P Q C a' b := by
  obtain ⟨⟨lo, hi, h1, h2, hc, ho⟩, w24, w32, w40⟩ := h
  refine ⟨⟨lo, hi, h1, by omega, coordsIn_move hc (fun j hj => hw j (by omega))
    fun x hx1 hx2 => hk x (by omega) (ho x hx1 hx2), fun x hx1 hx2 => hoff x (by omega) (ho x hx1 hx2)⟩, ?_, ?_, ?_⟩
  · exact (hw 3 (by omega)).trans w24
  · exact (hw 4 (by omega)).trans w32
  · exact (hw 5 (by omega)).trans w40

/-- **Blocks moved**: each block's six words copied, `BlkR.move'`'s other conditions. -/
theorem VB.move {N : Nat} {M M' : MachineState} {P Q C h : Word} {bs : List BusBlock}
    (hv : VB env N M P Q C h bs)
    (hw : ∀ j, j < bs.length → ∀ o, o < 6 →
      M'.getMem (vecPtr M' h + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 (8 * o)) =
        M.getMem (vecPtr M h + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 (8 * o)))
    (hk : ∀ x : Word, x.toNat < (env.next M).toNat → Off3 M P Q C x → M'.getMem x = M.getMem x)
    (hn : (env.next M).toNat ≤ (env.next M').toNat)
    (hoff : ∀ x : Word, x.toNat < (env.next M).toNat → Off3 M P Q C x → Off3 M' P Q C x) :
    VB env N M' P Q C h bs :=
  fun j hj => (hv j hj).move' (hw j hj) hk hn hoff

/-- A block's word below `NEXT`, from `VI`. -/
theorem VI.word_lt {N : Nat} {M : MachineState} {P Q C h : Word} {n j o : Nat} (hv : VI env N M P Q C h n)
    (hj : j < n) (ho : o < 6) :
    (vecPtr M h + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 (8 * o)).toNat = (vecPtr M h).toNat + 48 * j + 8 * o ∧
      (vecPtr M h).toNat + 48 * j + 8 * o < (env.next M).toNat := by
  obtain ⟨e, hlt, hnx⟩ := BuildLayoutT.VI.blk_lt hv hj
  have := (env.next M).isLt
  exact ⟨by rw [toNat_add_ofNat (by omega), e], by omega⟩

/-- **Blocks kept** by a memory agreeing below `NEXT`, the vector's pointer and the three headers' capacities and
    pointers kept, `NEXT` no lower. -/
theorem VB.keepK {N N' : Nat} {M M' : MachineState} {P Q C h : Word} {bs : List BusBlock} {n : Nat}
    (hv : VB env N M P Q C h bs) (hvi : VI env N' M P Q C h n) (hln : bs.length ≤ n)
    (hk : Kb (env.next M).toNat M M') (hn : (env.next M).toNat ≤ (env.next M').toNat)
    (cP : vecCap M' P = vecCap M P) (pP : vecPtr M' P = vecPtr M P) (cQ : vecCap M' Q = vecCap M Q)
    (pQ : vecPtr M' Q = vecPtr M Q) (cC : vecCap M' C = vecCap M C) (pC : vecPtr M' C = vecPtr M C)
    (ph : vecPtr M' h = vecPtr M h) : VB env N M' P Q C h bs := by
  refine hv.move (fun j hj o ho => ?_) (fun x hx _ => hk x hx) hn
    fun x _ h => (off3_congr cP pP cQ pQ cC pC).2 h
  rw [ph]
  obtain ⟨e, hlt⟩ := VI.word_lt (j := j) hvi (by omega) ho
  exact hk _ (by rw [e]; exact hlt)

/-- **The three vectors' values kept** by a memory agreeing below `NEXT`, the three headers kept, `NEXT` no lower;
    `count` holding `cs` past its length word, `V3`'s count `nC` covering it. -/
theorem VF.keepK {N N' : Nat} {M M' : MachineState} {P Q C h : Word} {bs : List BusBlock}
    (hv : VF env N M P Q C h bs) (hvi : VI env N' M P Q C h (vecLen M h).toNat)
    (hk : Kb (env.next M).toNat M M') (hn : (env.next M).toNat ≤ (env.next M').toNat)
    (cP : vecCap M' P = vecCap M P) (pP : vecPtr M' P = vecPtr M P) (cQ : vecCap M' Q = vecCap M Q)
    (pQ : vecPtr M' Q = vecPtr M Q) (cC : vecCap M' C = vecCap M C) (pC : vecPtr M' C = vecPtr M C)
    (ph : vecPtr M' h = vecPtr M h) (lh : vecLen M' h = vecLen M h) : VF env N M' P Q C h bs :=
  ⟨by rw [lh]; exact hv.1, VB.keepK (n := (vecLen M h).toNat) hv.2 hvi (by rw [hv.1]) hk hn cP pP cQ pQ cC pC ph⟩

end Rv64mc.Proof.Layout.BuildLayoutF
