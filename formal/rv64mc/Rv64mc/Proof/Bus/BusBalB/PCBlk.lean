/-
  Rv64mc.Proof.Bus.BusBalB.PCBlk

  What the side loop's block loop with no abort carries beside `BusBalT`'s invariants (`BXJ`), and its keep lemma
  across every step that writes nothing below `NEXT` but fresh memory (`bxj_keep`): `TXB` within a running budget,
  `ValLenW`, `DepthW`, `PtLenW`, `LayM` with the bus layouts' placements below `NEXT` (`PL3`, so that a memory
  agreeing below `NEXT` keeps their values, `blm_keep`), `SideX`, the forms' count and the forms `FormsM` below some
  `W`. Across `add_scaled` into one of the forms the forms move by `PCForms.formsM_add` instead, and the placements'
  values need them apart from what that call writes, which `LInvB0` does not give (the report's fourth finding).

  ## Main definitions

  * `PlOne`, `PL3`, `BXJ`

  ## Main results

  * `plW_keep`, `blOne_keep`, `blm_keep`, `bxj_keep`
-/

import Rv64mc.Proof.Bus.BusBalB.PCLay

namespace Rv64mc.Proof.Bus.BusBalB.PC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalT (FR BKeep LInv)
open Rv64mc.Proof.Bus.BusLayoutW (PlW)
open LeanVM.Protocol.Verifier (BusBlock)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

/-- Placements' values kept by a memory agreeing below `W`, their buffer below it. -/
theorem plW_keep {M M' : MachineState} {Q : Word} {ps : List Model.PlacementRust} {W : Nat} (h : PlW M Q ps)
    (hq : ps.length = 0 ∨ Q.toNat + 16 * ps.length ≤ W)
    (hk : ∀ b : Word, b.toNat < W → M'.getMem b = M.getMem b) : PlW M' Q ps := by
  refine ⟨h.1, fun j hj => ?_⟩
  have hq := hq.resolve_left (by omega)
  have h1 := h.1
  have := Nat.mul_le_mul_left 16 (show j + 1 ≤ ps.length by omega)
  rw [hk _ (by rw [toNat_add_ofNat (by omega)]; omega), hk _ (by rw [toNat_add_ofNat (by omega)]; omega)]
  exact h.2 j hj

/-- **One bus layout kept**: its header words and depth word kept, its placements below `W`. -/
theorem blOne_keep {M M' : MachineState} {S : Word} {fw : List Nat} {bs : List BusBlock} {W : Nat}
    (h : BLOne M S fw bs) (hp : PlOneW M S fw bs W) (k8 : M'.getMem (S + 8#64) = M.getMem (S + 8#64))
    (k32 : M'.getMem (S + 24#64 + 8#64) = M.getMem (S + 24#64 + 8#64))
    (k48 : M'.getMem (S + 48#64) = M.getMem (S + 48#64))
    (hk : ∀ b : Word, b.toNat < W → M'.getMem b = M.getMem b) : BLOne M' S fw bs ∧ PlOneW M' S fw bs W := by
  have e1 : vecPtr M' S = vecPtr M S := k8
  have e2 : vecPtr M' (S + 24#64) = vecPtr M (S + 24#64) := k32
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨p1, p2⟩ := hp
  refine ⟨⟨?_, ?_, by rw [k48]; exact h3⟩, ?_, ?_⟩
  · rw [e1]; exact plW_keep h1 p1 hk
  · rw [e2]; exact plW_keep h2 p2 hk
  · rw [e1]; exact p1
  · rw [e2]; exact p2

/-- **The three bus layouts kept** by `BKeep` and a memory agreeing below `W`. -/
theorem blm_keep {top : Word} {l : Model.LayoutRust} {M M' : MachineState} {W : Nat} (h : BLM top l M)
    (hp : PLW top l M W) (hK : BKeep top M M') (hk : ∀ b : Word, b.toNat < W → M'.getMem b = M.getMem b)
    (hlim : 1152 ≤ top.toNat) : BLM top l M' ∧ PLW top l M' W := by
  have k := hK.2.2.1
  have a1 := blOne_keep h.1 hp.1 (k _ (by tn) (by tn)) (k _ (by tn) (by tn)) (k _ (by tn) (by tn)) hk
  have a2 := blOne_keep h.2.1 hp.2.1 (k _ (by tn) (by tn)) (k _ (by tn) (by tn)) (k _ (by tn) (by tn)) hk
  have a3 := blOne_keep h.2.2 hp.2.2 (k _ (by tn) (by tn)) (k _ (by tn) (by tn)) (k _ (by tn) (by tn)) hk
  exact ⟨⟨a1.1, a2.1, a3.1⟩, a1.2, a2.2, a3.2⟩

/-- **The layout's Model facts the loop carries**, side `k` (`k` totals pushed): `LayM0`'s, the forms' pieces and the
    totals `Pieces` at or above the `W` the placements end below. -/
def LayW (env : Env) (top : Word) (regs : Reg → Word) (m M : MachineState) (k : Nat) : Prop :=
  ∃ l bc W, Spec.Bus.LayoutAt env m (regs .x11) l bc ∧ Layout.LayoutOkB.LayoutOkI l ∧ RowsOk l ∧ BLM top l M ∧
    PLW top l M W.toNat ∧ W.toNat ≤ (env.next M).toNat ∧
    BusBalT.Pieces env top W M (vecPtr M (FHt top)) (vecLen M (FHt top)).toNat k

/-- **`LayW` kept** by `BKeep`, a memory agreeing below `NEXT`, on the totals' header and pointer copy. -/
theorem layW_keep {top : Word} {regs : Reg → Word} {m M M' : MachineState} {k : Nat}
    (h : LayW env top regs m M k) (hK : BKeep top M M')
    (hk : ∀ b : Word, b.toNat < (env.next M).toNat → M'.getMem b = M.getMem b)
    (hn : (env.next M).toNat ≤ (env.next M').toNat)
    (hh : ∀ c : Word, (top + 18446744073709551104#64).toNat ≤ c.toNat →
      c.toNat < (top + 18446744073709551104#64).toNat + 24 → M'.getMem c = M.getMem c)
    (h68 : M'.getMem (top + 18446744073709550568#64) = M.getMem (top + 18446744073709550568#64))
    (hlim : 1152 ≤ top.toNat) : LayW env top regs m M' k := by
  obtain ⟨l, bc, W, hL, hI, hR, hB, hP, hW, hPc⟩ := h
  obtain ⟨hB', hP'⟩ := blm_keep hB hP hK (fun b hb => hk b (by omega)) hlim
  have hFp : vecPtr M' (FHt top) = vecPtr M (FHt top) := by
    rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecPtr_eq]; exact hK.2.2.2 _ (by tn) (by tn)
  have hFl : vecLen M' (FHt top) = vecLen M (FHt top) := by
    rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecLen_eq]; exact hK.2.2.2 _ (by tn) (by tn)
  refine ⟨l, bc, W, hL, hI, hR, hB', hP', by omega, ?_⟩
  rw [hFp, hFl]
  exact BusBalT.pieces_low hPc hn hk hh h68

/-- **What the block loop carries beside `BusBalT`'s invariants**, at side `k`'s block `j` within the budget `c`:
    `TXB`, `ValLenW`, `DepthW`, `PtLenW`, the entry's Model layout with its bus layouts in the frame and their
    placements below `NEXT`, `SideX`, the forms' count `6` and the forms `FormsM` at `FB k j` below some `W`. -/
def BXJ (env : Env) (top : Word) (regs : Reg → Word) (m : MachineState) (c k j : Nat) (M : MachineState) : Prop :=
  TXB env regs m c M ∧ ValLenW top M ∧ DepthW top M ∧ PtLenW top M ∧
    LayW env top regs m M k ∧ SideX top M ∧ (vecLen M (FHt top)).toNat = 6 ∧
    ∃ W : Word, W.toNat ≤ (env.next M).toNat ∧ FormsM env (env.next m) W M (vecPtr M (FHt top)) (FB k j)

/-- **`BXJ` kept** by a step agreeing below `NEXT` and on the frame words `BKeep` names and the transcript's
    ground word, `NEXT` within the budget `c'`. -/
theorem bxj_keep {top : Word} {regs : Reg → Word} {m M M' : MachineState} {c c' k j : Nat}
    (h : BXJ env top regs m c k j M) (hK : BKeep top M M')
    (hk : ∀ b : Word, b.toNat < (env.next M).toNat → M'.getMem b = M.getMem b)
    (hg : M'.getMem (regs .x12) = M.getMem (regs .x12)) (hn : (env.next M).toNat ≤ (env.next M').toNat)
    (hc : (env.next M').toNat ≤ (env.next m).toNat + c')
    (hh : ∀ c : Word, (top + 18446744073709551104#64).toNat ≤ c.toNat →
      c.toNat < (top + 18446744073709551104#64).toNat + 24 → M'.getMem c = M.getMem c)
    (h68 : M'.getMem (top + 18446744073709550568#64) = M.getMem (top + 18446744073709550568#64))
    (hlim : 1152 ≤ top.toNat) : BXJ env top regs m c' k j M' := by
  obtain ⟨⟨hG, -⟩, hV, hD, hP, hLW, hX, h6, W, hW, hF⟩ := h
  have hLW' := layW_keep hLW hK hk hn hh h68 hlim
  obtain ⟨k1, k2, k3, k4⟩ := hK
  have eF : (FHt top).toNat = top.toNat - 488 := by tn
  have hFp : vecPtr M' (FHt top) = vecPtr M (FHt top) := by
    rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecPtr_eq]; exact k4 _ (by tn) (by tn)
  have hFl : vecLen M' (FHt top) = vecLen M (FHt top) := by
    rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecLen_eq]; exact k4 _ (by tn) (by tn)
  refine ⟨⟨by unfold Transcript.TranscriptOkB.Ground at hG ⊢; rw [hg]; exact hG, hc⟩, ?_, ?_, ?_,
    hLW', fun i hi => ?_, by rw [hFl]; exact h6,
    W, by omega, ?_⟩
  · unfold ValLenW at hV ⊢; rw [k1 _ (by tn) (by tn)]; exact hV
  · unfold DepthW at hD ⊢; rw [k3 _ (by tn) (by tn)]; exact hD
  · unfold PtLenW at hP ⊢; rw [k2 _ (by tn) (by tn), k3 _ (by tn) (by tn)]; exact hP
  · obtain ⟨x1, x2⟩ := hX i hi
    have e : ∀ c, c ≤ 216 → (top + 18446744073709551192#64 + BitVec.ofNat 64 c).toNat = top.toNat - 424 + c :=
      fun c hc => by rw [toNat_add_ofNat (by tn)]; tn
    have r : ∀ c, c ≤ 216 → M'.getMem (top + 18446744073709551192#64 + BitVec.ofNat 64 c) =
        M.getMem (top + 18446744073709551192#64 + BitVec.ofNat 64 c) := fun c hc =>
      k4 _ (by rw [e c hc]; omega) (by rw [e c hc]; omega)
    have e16 : top + 18446744073709551192#64 + BitVec.ofNat 64 (80 * i) + 16#64 =
        top + 18446744073709551192#64 + BitVec.ofNat 64 (80 * i + 16) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    refine ⟨?_, by rw [r _ (by omega)]; exact x2⟩
    rw [Runtime.VecHdrT.vecLen_eq, e16, r _ (by omega), ← e16, ← Runtime.VecHdrT.vecLen_eq]; exact x1
  · rw [hFp]
    exact formsM_keepW hF (fun b hb => hk b (by omega)) (by omega)

/-- **At the side loop's head with no abort, side `k`**: `LInv k`, `TXB` within `cA + cB + k cS`, `ValLenW`,
    `DepthW`, `PtLenW`, `LayW`, `SideX`, `FormsH`. -/
def LInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  LInv env ret top regs m k R M ∧ TXB env regs m (cA + cB + k * cS) M ∧ ValLenW top M ∧ DepthW top M ∧
    PtLenW top M ∧ LayW env top regs m M k ∧ SideX top M ∧ FormsH env top m M k

/-- **`LInvB 0` from `LInvB0`.** -/
theorem linvB_zero {ret top : Word} {regs : Reg → Word} {m : MachineState} {R : Reg → Word} {M : MachineState}
    (h : LInvB0 env ret top regs m R M) : LInvB env ret top regs m 0 R M := by
  obtain ⟨hI, hT, hV, hD, hP, ⟨l, bc, W, hL, hOk, hR, hB, hPL, hFSW, hTOW⟩, ⟨hlen6, hF1⟩, hx⟩ := h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hBF, -, -, -, -, M0, s0, -, -, -, hFS, -⟩ := id hI
  have hWN : W.toNat ≤ (env.next M).toNat := by
    have h6 : (vecLen M (top + 18446744073709551128#64)).toNat = 6 := hlen6
    have := hFSW.1 (vecPtr M (top + 18446744073709551128#64)) (.inl ⟨Nat.le_refl _, by rw [h6]; omega⟩)
    omega
  have hLW : LayW env top regs m M 0 := ⟨l, bc, W, hL, hOk, hR, hB, hPL, hWN, hFSW, hBF, hTOW⟩
  rw [hlen6] at hFS hBF
  have hL3 : ∀ o, o < 6 → (vecLen M (vecPtr M (FHt top) + BitVec.ofNat 64 (24 * o))).toNat = 3 :=
    fun o ho => (hF1 o ho).1
  have hFM := formsM_init hFS hBF s0 hL3 fun o ho s hs => (hF1 o ho).2 s hs
  refine ⟨hI, by simpa using hT, hV, hD, hP, hLW, hx, hlen6, formsM_mono hFM fun o s => Nat.zero_le _⟩

end Rv64mc.Proof.Bus.BusBalB.PC

/-- info: 'Rv64mc.Proof.Bus.BusBalB.PC.bxj_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalB.PC.bxj_keep

/-- info: 'Rv64mc.Proof.Bus.BusBalB.PC.linvB_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalB.PC.linvB_zero
