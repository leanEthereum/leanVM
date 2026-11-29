/-
  Rv64mc.Proof.Whir.InducedWeightB.Parts

  The inner loop of `induced_weight`'s no-abort proof (`inner_aB`, `inner_bB`, `innerB`): `InducedWeightT`'s
  `inner_a`, `inner_b` and `inner` with one more conjunct carried, `Nx`: the heap after `NEXT` holds the queries left
  after the current one (`qBudget` each, one `Subspace::at` of `roots.len()` words), and `roots`' length word (at
  `top - 160`) is `message_log + 1`. `base_mul` and `E::mul` keep `NEXT` (`BaseMulW`, `MulW`: their total contracts
  with their heap use, budget `0`).

  ## Main definitions

  * `qBudget`, `Nx`, `BaseMulW`

  ## Main results

  * `nx_keep`, `inner_aB`, `inner_bB`, `innerB`
-/

import Rv64mc.Proof.Whir.InducedWeightT
import Rv64mc.Proof.Whir.RingCoefficientsB.Parts

namespace Rv64mc.Proof.Whir.InducedWeightB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Whir
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Whir.InducedWeightT
open Rv64mc.Proof.Whir.RingCoefficientsB (MulW)
open Rv64mc.Gen.Verifier.Whir.InducedWeight (Link tmpl)

/-- One query's heap: `Subspace::at`'s block of `roots.len() = message_log + 1` words (`a1` at the entry). -/
def qBudget (regs : Reg → Word) : Nat := 8 * ((regs .x11).toNat + 1) + 7

/-- The heap after `NEXT` holds `d` queries, and `roots`' length word (at `top - 160`) is `message_log + 1`. -/
def Nx (env : Env) (top : Word) (regs : Reg → Word) (d : Nat) (M : MachineState) : Prop :=
  (env.next M).toNat + d * qBudget regs ≤ env.heapEnd.toNat ∧
    (M.getMem (top + 18446744073709551456#64)).toNat = (regs .x11).toNat + 1

/-- `base_mul` with its heap use (`NEXT` kept). -/
def BaseMulW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (fun _ _ => True)
    (fun regs m r' m' => Rv64mc.Spec.Field.BaseMul.Post regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)

/-- **`Nx` kept** by a memory agreeing on `roots`' length word, `NEXT` not raised. -/
theorem nx_keep {env : Env} {top : Word} {regs : Reg → Word} {d : Nat} {M X : MachineState}
    (h : Nx env top regs d M) (hn : (env.next X).toNat ≤ (env.next M).toNat)
    (hl : X.getMem (top + 18446744073709551456#64) = M.getMem (top + 18446744073709551456#64)) :
    Nx env top regs d X :=
  ⟨by have := h.1; omega, by rw [hl]; exact h.2⟩

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option rv_sym.heap true in
/-- **The inner loop's first half with no abort**: `inner_a` with `Nx` carried. -/
theorem inner_aB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needB : Nat} (hnB : 224 + needB ≤ need) (hbm : BaseMulW env p L.baseMul.idx needB)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hsp : SliceN env (regs .x16) (regs .x17) 16)
    {c d n : Nat} {W : Word} {e : Nat}
    (hnext : ∀ R M, IInv env ret top regs m c d n W e R M ∧ Nx env top regs (d - 1) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 154, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, IInv env ret top regs m c d n W e R M ∧ Nx env top regs (d - 1) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hI, hX⟩
  obtain ⟨-, -, h9, h18, h20, h19, he1, hen, hnp, hwW, hWa, hd1, hdc, hcq, hcw, hM, hF⟩ := id hI
  obtain ⟨hwp, hpa⟩ := hsp.resolve_left (by omega)
  have hlay := env.layout
  have hc0 := hM.2.1
  have hn0 := hM.1.1
  have hs0 := hM.2.2.1
  have hnM := hM.1.2.1
  have hlim : env.stackLimit.toNat + 224 ≤ top.toNat := by omega
  have hwl := hwW.lt
  have hpl := hwp.lt
  obtain ⟨dW, dWa⟩ := hwW.dword hW hWa (x := R .x18) (o := 8 * (n - e)) (by omega) (by omega) (by omega)
  obtain ⟨dP0, dP0a⟩ := hwp.dword hW hpa (x := R .x19 + 18446744073709551608#64) (o := 16 * (n - e))
    (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (by omega) (by omega)
  obtain ⟨dP8, dP8a⟩ := hwp.dword hW hpa (x := R .x19) (o := 16 * (n - e) + 8) (by omega) (by omega) (by omega)
  have e160 : (top + 18446744073709551456#64).toNat = top.toNat - 160 := by tn
  have hR : R .x2 = top + 18446744073709551392#64 ∧ R .x8 = BitVec.ofNat 64 (c - d) := ⟨hI.1, hI.2.1⟩
  have hX' := PLift.up (And.intro hI (And.intro hM (And.intro hF hX)))
  clear hM hF hwW hwp hI hX
  rv_introT hR
  rv_symT hp stop [154] with [hL, hlim] using [hbm]
  · exact dW
  obtain ⟨hI, hM, hF, hX⟩ := hX'.down
  obtain ⟨hM1, hF1, rd1⟩ := keep_call hM hF hlim hret1_14 (fun _ h => h.elim) (fun a h _ => keep1_1 a h) hret1_18
    hret1_15
  obtain ⟨hM2, hF2, rd2⟩ := keep_call hM1 hF1 hlim hret2_14 (fun _ h => h.elim) (fun a h _ => keep2_1 a h) hret2_18
    hret2_15
  refine hnext _ _ ⟨⟨rfl, rfl, ?_, ?_, ?_, ?_, he1, hen, hnp, hI.2.2.2.2.2.2.2.2.2.1, hWa, hd1, hdc, hcq, hcw, hM2,
    hF2⟩, nx_keep hX (by have := hret1_17; have := hret2_17; omega)
      (by rw [rd2 _ (by omega) id, rd1 _ (by omega) id])⟩
  all_goals simp only [Tactic.rf]
  · exact h9
  · exact h18
  · exact h20
  · exact h19

set_option rv_sym.heap true in
/-- **The inner loop's second half with no abort**: `inner_b` with `Nx` carried; on to the next query with `d - 1`
    left. -/
theorem inner_bB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needU : Nat} (hnU : 224 + needU ≤ need) (hmul : MulW env p L.mul.idx needU)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hsp : SliceN env (regs .x16) (regs .x17) 16) {c d n : Nat} {W : Word} {e : Nat}
    (ih : ∀ e', e' < e → ∀ R M, IInv env ret top regs m c d n W e' R M ∧ Nx env top regs (d - 1) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩)
    (hfin : ∀ R M, FinInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 192, ret, top⟩ :: rest, R, M⟩)
    (hnext : ∀ R M, 2 ≤ d → OInv env ret top regs m c (d - 1) R M ∧ Nx env top regs (d - 1) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 84, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, IInv env ret top regs m c d n W e R M ∧ Nx env top regs (d - 1) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 154, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hI, hX⟩
  obtain ⟨-, -, h9, h18, h20, h19, he1, hen, hnp, hwW, hWa, hd1, hdc, hcq, hcw, hM, hF⟩ := id hI
  obtain ⟨hwp, -⟩ := hsp.resolve_left (by omega)
  have hlay := env.layout
  have hc0 := hM.2.1
  have hn0 := hM.1.1
  have hs0 := hM.2.2.1
  have hnM := hM.1.2.1
  have hlim : env.stackLimit.toNat + 224 ≤ top.toNat := by omega
  have hwl := hwW.lt
  have hpl := hwp.lt
  have e160 : (top + 18446744073709551456#64).toNat = top.toNat - 160 := by tn
  have hR : R .x2 = top + 18446744073709551392#64 ∧ R .x8 = BitVec.ofNat 64 (c - d) := ⟨hI.1, hI.2.1⟩
  have hX' := PLift.up (And.intro hI (And.intro hM (And.intro hF hX)))
  clear hM hF hwW hI hwp hsp hX
  rv_introT hR
  rv_symT hp stop [130, 84, 192] through [72] with [hL, hlim] using [hmul]
  all_goals
    obtain ⟨hI, hM, hF, hX⟩ := hX'.down
    obtain ⟨hM1, hF1, rd1⟩ := keep_call hM hF hlim hret1_14 (fun _ h => h.elim) (fun a h _ => keep1_1 a h) hret1_19
      hret1_15
    have hX1 : Nx env top regs (d - 1) m1 := nx_keep hX (by have := hret1_18; omega) (rd1 _ (by omega) id)
    have hc9 : (R .x9).toNat < 2 ^ 64 := (R .x9).isLt
  -- back to the head
  · have e8 : (R .x18 + 8#64).toNat = (R .x18).toNat + 8 := toNat_add_ofNat (by omega)
    have hn20 : 2 ≤ e := Nat.le_of_not_lt fun h => hc (BitVec.eq_of_toNat_eq (by rw [e8]; omega))
    refine ih (e - 1) (by omega) _ _ ⟨⟨rfl, rfl, ?_, ?_, ?_, ?_, by omega, by omega, hnp, hI.2.2.2.2.2.2.2.2.2.1,
      hWa, hd1, hdc, hcq, hcw, hM1, hF1⟩, hX1⟩
    all_goals simp only [Tactic.rf]
    · exact h9
    · rw [e8]; omega
    · exact h20
    · rw [toNat_add_ofNat (by omega)]; omega
  -- the last query: the exit
  · exact hfin _ _ ⟨rfl, hM1, hF1.1⟩
  -- the next query
  · have hd2 : 2 ≤ d := Nat.le_of_not_lt fun h => hc (BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h9]; omega))
    refine hnext _ _ hd2 ⟨⟨rfl, ?_, ?_, ?_, by omega, by omega, hcq, hcw, hM1, hF1⟩, hX1⟩
    all_goals simp only [Tactic.rf]
    · apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    · exact h9
    · exact hF.2.2.1

/-- **The inner loop with no abort**: `inner_aB` then `inner_bB`, one pair fewer left each pass. -/
theorem innerB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needB needU : Nat} (hnB : 224 + needB ≤ need) (hnU : 224 + needU ≤ need)
    (hbm : BaseMulW env p L.baseMul.idx needB) (hmul : MulW env p L.mul.idx needU)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hsp : SliceN env (regs .x16) (regs .x17) 16)
    {c d n : Nat} {W : Word}
    (hfin : ∀ R M, FinInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 192, ret, top⟩ :: rest, R, M⟩)
    (hnext : ∀ R M, 2 ≤ d → OInv env ret top regs m c (d - 1) R M ∧ Nx env top regs (d - 1) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 84, ret, top⟩ :: rest, R, M⟩) :
    ∀ e R M, IInv env ret top regs m c d n W e R M ∧ Nx env top regs (d - 1) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩ :=
  Total.loop (I := rvIsa) (fun e R M => IInv env ret top regs m c d n W e R M ∧ Nx env top regs (d - 1) M)
    fun _ R M hI ih => inner_aB env p i L hp hL hnB hbm hstk hal hW hsp
      (inner_bB env p i L hp hL hnU hmul hstk hal hW hsp (fun e' h R' M' hI' => ih e' R' M' h hI') hfin hnext) R M hI

end Rv64mc.Proof.Whir.InducedWeightB
