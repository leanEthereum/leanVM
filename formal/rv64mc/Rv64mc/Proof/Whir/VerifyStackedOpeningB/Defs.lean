/-
  Rv64mc.Proof.Whir.VerifyStackedOpeningB.Defs

  The no-abort contract of `verify_stacked_opening` (`lib.rs`, function 66) and its parts' invariants. Beyond the
  total one (`VerifyStackedOpeningT.PreT`) it asks: the proof's stream `Placed` (what `verify_whir` (74) and its
  transcript calls ask), every stacked claim's weight fitting a point of `log_n` (`a2`) variables when there are at
  most `512` claims (74's `evaluate_basis`, through `CtxB.sc`; past `512` the function returns `Err` before), and the
  heap holding `svBudget`: the values' block (`alloc(16 n)`), `reserve(n)` on it (no growth, bounded by
  `reserveBudget`'s `(2 n + n + 8) 16 + 7`), and with at most `512` claims `powers(gamma, n)` and 74's `vwN` at
  `log_n`, `n` claims and `whir_queries(log_n, log_inv_rate)`. `sample` needs no ground tag (it takes a waiting
  challenge) and leaves none, which 74's `CtxB.gr` needs.

  ## Main definitions

  * `rest66`, `svBudget`, `PreB`, `specB`, `LInvB`, `MInvB`, `PInvB`

  ## Main results

  * `sp_base66`, `sc_base66`
-/

import Rv64mc.Proof.Whir.VerifyStackedOpeningT
import Rv64mc.Proof.Whir.VerifyWhirB.Lower

namespace Rv64mc.Proof.Whir.VerifyStackedOpeningB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground StreamPlaced)
open Rv64mc.Proof.Whir.StackClaimsOkB (StackClaimsOk WeightOk)
open Rv64mc.Proof.Whir.VerifyStackedOpeningT (BaseM LInv MInv PInv)
open Rv64mc.Proof.Whir.VerifyWhirB (vwN qsOf pwN)

/-- With at most `512` claims, `powers` and `verify_whir`'s heap; else none. -/
def rest66 (regs : Reg → Word) : Nat :=
  if (regs .x15).toNat ≤ 512 then
    pwN (regs .x15).toNat + vwN (regs .x12).toNat (regs .x15).toNat (qsOf (regs .x12).toNat (regs .x13).toNat)
  else 0

/-- **`verify_stacked_opening`'s heap**: the values' block, `reserve(n)`, and `rest66`. -/
def svBudget (regs : Reg → Word) (_m : MachineState) : Nat :=
  (16 * (regs .x15).toNat + 7) + ((3 * (regs .x15).toNat + 8) * 16 + 7) + rest66 regs

/-- **The precondition with no abort**: `PreT`, the stream `Placed`, with at most `512` claims their weights fitting
    a point of `log_n`, the heap holding `svBudget`, the claims `Placed` (for `HoldsT.within`). -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  VerifyStackedOpeningT.PreT env regs m ∧ StreamPlaced env m (regs .x10) ∧
    ((regs .x15).toNat ≤ 512 → StackClaimsOk (regs .x12).toNat (regs .x14) (regs .x15).toNat m) ∧
    Fits env svBudget regs m ∧ ((regs .x15).toNat = 0 ∨ Placed env m (regs .x14) (80 * (regs .x15).toNat))

/-- **`verify_stacked_opening` with no abort**: `PreB` to the total postcondition. -/
def specB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (VerifyStackedOpeningT.PostT env) VerifyStackedOpeningT.Out

/-- **The copy loop's head with no abort**: `LInv`, the heap holding `rest66`. -/
def LInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (q : Word) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  LInv env ret top regs m q k R M ∧ (env.next M).toNat + rest66 regs ≤ env.heapEnd.toNat

/-- **Before `sample` with no abort**: `MInv` (at most `512` claims), the heap holding `powers`' and 74's. -/
def MInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (q : Word) (R : Reg → Word)
    (M : MachineState) : Prop :=
  MInv env ret top regs m q R M ∧ (env.next M).toNat + rest66 regs ≤ env.heapEnd.toNat

/-- **After `powers` with no abort**: `PInv`, no ground challenge waiting, at most `512` claims, the heap holding
    74's. -/
def PInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (q : Word) (R : Reg → Word)
    (M : MachineState) : Prop :=
  PInv env ret top regs m q R M ∧ Ground M (regs .x10) false ∧ (regs .x15).toNat ≤ 512 ∧
    (env.next M).toNat + vwN (regs .x12).toNat (regs .x15).toNat (qsOf (regs .x12).toNat (regs .x13).toNat) ≤
      env.heapEnd.toNat

/-- **The stream `Placed` at any later memory**, from the entry's. -/
theorem sp_base66 {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}
    (hB : BaseM env ret top regs m M) (hpre : VerifyStackedOpeningT.PreT env regs m) (hre : regs .x2 = top)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hlim : env.stackLimit.toNat ≤ top.toNat)
    (hsp : StreamPlaced env m (regs .x10)) : StreamPlaced env M (regs .x10) := by
  obtain ⟨hTr, hO, htr, -, hrw, -, hro, hrT, hrP, -⟩ := hpre
  rw [hre] at hO htr hro
  have hF := hB.1.1
  have hlay := env.layout
  obtain ⟨⟨-, -⟩, ⟨hP1, hP2⟩⟩ := id hO
  have hq := hTr.2.2.2.2.1.lt
  unfold Apart at hrP
  simp only [Layouts.Proof.byteSize] at hP1 hP2 hq hrP
  have kq : ∀ c : Nat, c + 8 ≤ 48 → M.getMem (m.getMem (regs .x10 + 328#64) + BitVec.ofNat 64 c) =
      m.getMem (m.getMem (regs .x10 + 328#64) + BitVec.ofNat 64 c) := fun c hc =>
    Runtime.ReserveT.getMem_owned hF ⟨hP1, hP2⟩ hnx hlim
      ⟨by rw [toNat_add_ofNat (by omega)]; omega, by rw [toNat_add_ofNat (by omega)]; omega⟩ fun h => by
        rcases h with h | h
        · obtain ⟨⟨hO1, -⟩, -⟩ := hO
          have hA := hTr.2.2.1
          unfold Apart at hA
          unfold InRange at h
          simp only [Layouts.Transcript.byteSize, Layouts.Proof.byteSize] at h hA
          rw [toNat_add_ofNat (by omega)] at h; omega
        · unfold InRange at h; rw [toNat_add_ofNat (by omega)] at h; omega
  have k8 : M.getMem (m.getMem (regs .x10 + 328#64) + 8#64) = m.getMem (m.getMem (regs .x10 + 328#64) + 8#64) :=
    kq 8 (by omega)
  have k16 : M.getMem (m.getMem (regs .x10 + 328#64) + 0x10#64) =
      m.getMem (m.getMem (regs .x10 + 328#64) + 0x10#64) := kq 16 (by omega)
  have hn := hF.1
  unfold StreamPlaced Placed at hsp ⊢
  rw [hB.2.2.2, k8, k16]
  exact hsp.imp id fun h => h.imp (fun h => by omega) id

/-- **The claims' weights' words kept** at any later memory: each claim's first 64 bytes are owned and apart from the
    transcript and the root. -/
theorem sc_base66 {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} {L : Nat}
    (hB : BaseM env ret top regs m M) (hpre : VerifyStackedOpeningT.PreT env regs m) (hre : regs .x2 = top)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hlim : env.stackLimit.toNat ≤ top.toNat)
    (hsc : StackClaimsOk L (regs .x14) (regs .x15).toNat m) : StackClaimsOk L (regs .x14) (regs .x15).toNat M := by
  have hF := hB.1.1
  intro j hj
  obtain ⟨hwj, hxj, hyj⟩ := hpre.2.2.2.2.2.2.2.2.2.2 j hj
  rw [hre] at hwj
  have hok := hsc j hj
  simp only [Layouts.StackClaim.byteSize] at hok ⊢
  generalize regs .x14 + BitVec.ofNat 64 (80 * j) = w at hwj hxj hyj hok ⊢
  obtain ⟨-, -, hwo, -⟩ := hwj
  have hwl := hwo.2
  have kw : ∀ c : Nat, c ≤ 56 → M.getMem (w + BitVec.ofNat 64 c) = m.getMem (w + BitVec.ofNat 64 c) := fun c hc =>
    Runtime.ReserveT.getMem_owned hF hwo hnx hlim
      ⟨by rw [toNat_add_ofNat (by omega)]; omega, by rw [toNat_add_ofNat (by omega)]; omega⟩
      fun ho => ho.elim (VerifyWhirT.not_in_of_apart hxj ⟨by rw [toNat_add_ofNat (by omega)]; omega,
        by rw [toNat_add_ofNat (by omega)]; omega⟩)
        (VerifyWhirT.not_in_of_apart hyj ⟨by rw [toNat_add_ofNat (by omega)]; omega,
          by rw [toNat_add_ofNat (by omega)]; omega⟩)
  have hwz : w + BitVec.ofNat 64 0 = w := by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  have w0 := kw 0 (by omega)
  rw [hwz] at w0
  unfold WeightOk at hok ⊢
  rw [w0, show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, show (24#64 : Word) = BitVec.ofNat 64 24 from rfl,
    show (48#64 : Word) = BitVec.ofNat 64 48 from rfl, kw 16 (by omega), kw 24 (by omega), kw 48 (by omega)]
  exact hok

end Rv64mc.Proof.Whir.VerifyStackedOpeningB
