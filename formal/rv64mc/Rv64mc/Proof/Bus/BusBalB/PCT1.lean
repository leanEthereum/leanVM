/-
  Rv64mc.Proof.Bus.BusBalB.PCT1

  What the side loop's tail with no abort (`BusBalT.SideE1` to `SideE6`, template labels 794 to 842) carries beside
  `BusBalT`'s invariants, and its keep lemmas, with no executor run.

  * `BXT`: `BXJ` with the layout's `Pieces` weakened to the forms' `FSep` and the totals' buffer at or above the
    placements' bound (`LayT`), what survives `grow_one` on the totals and the push; `DMem`'s `Pieces` (at its own
    snapshot) gives the rest back (`pieces_rebase`).
  * `bxt_keep`: across a step keeping every word below `NEXT`, the frame words `BKeep` names and the ground word.
  * `formsM_pieces`: the forms as Model values across a step keeping every piece of the forms, below the new `NEXT`.
  * `tail_fit`, `tail_bb`: a side's blocks and its tail within its allowance.
  * `grow_one` on the totals with no abort and its heap use, sealed (`GePreB`, `GePostB`, `ge_sealedB`).

  ## Main definitions

  * `LayT`, `BXT`, `SumW`, `GoEW`, `GePreB`, `GePostB`

  ## Main results

  * `tail_fit`, `tail_bb`, `bxt_of`, `bxt_mono`, `bxt_keep`, `formsM_pieces`, `pieces_rebase`, `ge_sealedB`
-/

import Rv64mc.Proof.Bus.BusBalB.PCB10
import Rv64mc.Proof.Bus.BusBalT.SideE6
import Rv64mc.Proof.Runtime.GrowOneB

namespace Rv64mc.Proof.Bus.BusBalB.PC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT)
open Rv64mc.Proof.Bus.BusBalT (Ctx FR BKeep FPiece FSep Pieces BusFormsT GePre GePost fsep_congr frs base_frame)
open Rv64mc.Proof.Runtime.GrowOne (rvCapAt_eq rvPtrAt_eq)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

/-! ## The budget -/

/-- **A side's blocks and its tail** within the allowance of the sides so far and this one. -/
theorem tail_fit {k j : Nat} (hj : j ≤ (shp k).length) : bud k j + tailB ≤ cA + cB + (k + 1) * cS := by
  have h1 := shp_len k
  have h2 := side_fit
  have h3 := Nat.mul_le_mul_right blkB (show j ≤ 51 by omega)
  unfold bud
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- **A side's blocks and its tail** within the whole budget. -/
theorem tail_bb {k j : Nat} (hk : k < 3) (hj : j ≤ (shp k).length) : bud k j + tailB ≤ bbB := by
  have h1 := tail_fit hj
  have h2 := Nat.mul_le_mul_right cS (show k + 1 ≤ 3 by omega)
  unfold bbB
  omega

/-! ## What the tail carries -/

/-- **The layout's facts the tail carries**: `LayW`'s, with its `Pieces` weakened to the forms' `FSep` above the
    placements' bound `W` and the totals' buffer none or at or above `W`. -/
def LayT (env : Env) (top : Word) (regs : Reg → Word) (m M : MachineState) : Prop :=
  ∃ l bc W, Spec.Bus.LayoutAt env m (regs .x11) l bc ∧ Layout.LayoutOkB.LayoutOkI l ∧ RowsOk l ∧ BLM top l M ∧
    PLW top l M W.toNat ∧ W.toNat ≤ (env.next M).toNat ∧
    FSep env W M (vecPtr M (FHt top)) (vecLen M (FHt top)).toNat ∧
    ((vecCap M (top + 18446744073709551104#64)).toNat = 0 ∨
      W.toNat ≤ (vecPtr M (top + 18446744073709551104#64)).toNat)

/-- **What the tail carries beside `BusBalT`'s invariants**, at side `k` after `j` blocks within the budget `c`:
    `BXJ` with `LayT` for `LayW`. -/
def BXT (env : Env) (top : Word) (regs : Reg → Word) (m : MachineState) (c k j : Nat) (M : MachineState) : Prop :=
  TXB env regs m c M ∧ ValLenW top M ∧ DepthW top M ∧ PtLenW top M ∧ LayT env top regs m M ∧ SideX top M ∧
    (vecLen M (FHt top)).toNat = 6 ∧
    ∃ W : Word, W.toNat ≤ (env.next M).toNat ∧ FormsM env (env.next m) W M (vecPtr M (FHt top)) (FB k j)

variable {top : Word} {regs : Reg → Word} {m : MachineState}

/-- **`BXT` from `BXJ`.** -/
theorem bxt_of {c k j : Nat} {M : MachineState} (h : BXJ env top regs m c k j M) : BXT env top regs m c k j M := by
  obtain ⟨hT, hV, hD, hP, ⟨l, bc, W, a1, a2, a3, a4, a5, a6, a7⟩, hX, h6, hF⟩ := h
  exact ⟨hT, hV, hD, hP, ⟨l, bc, W, a1, a2, a3, a4, a5, a6, a7.1, a7.2.2.2.2.2.imp_right fun h => h.1⟩, hX, h6, hF⟩

/-- `BXT` within a larger budget. -/
theorem bxt_mono {c c' k j : Nat} {M : MachineState} (h : BXT env top regs m c k j M) (hc : c ≤ c') :
    BXT env top regs m c' k j M :=
  ⟨⟨h.1.1, by have := h.1.2; omega⟩, h.2⟩

/-- **`BXT` kept** by a step agreeing below `NEXT`, on the frame words `BKeep` names and on the ground word, the
    totals' capacity and pointer kept or the pointer at or above `NEXT` before (a fresh buffer). -/
theorem bxt_keep {c c' k j : Nat} {M M' : MachineState} (h : BXT env top regs m c k j M) (hK : BKeep top M M')
    (hk : ∀ b : Word, b.toNat < (env.next M).toNat → M'.getMem b = M.getMem b)
    (hg : M'.getMem (regs .x12) = M.getMem (regs .x12)) (hn : (env.next M).toNat ≤ (env.next M').toNat)
    (hc : (env.next M').toNat ≤ (env.next m).toNat + c')
    (hBF : BusFormsT env M (vecPtr M (FHt top)) (vecLen M (FHt top)).toNat)
    (hT : (vecCap M' (top + 18446744073709551104#64) = vecCap M (top + 18446744073709551104#64) ∧
        vecPtr M' (top + 18446744073709551104#64) = vecPtr M (top + 18446744073709551104#64)) ∨
      (env.next M).toNat ≤ (vecPtr M' (top + 18446744073709551104#64)).toNat)
    (hlim : 1152 ≤ top.toNat) : BXT env top regs m c' k j M' := by
  obtain ⟨⟨hG, -⟩, hV, hD, hP, ⟨l, bc, W, hL, hI, hR, hB, hPL, hWN, hF, hTo⟩, hX, h6, Wf, hWf, hFm⟩ := h
  obtain ⟨hB', hP'⟩ := blm_keep hB hPL hK (fun b hb => hk b (by omega)) hlim
  have hF' := (fsep_congr hF hBF hn fun c hc => hk c (hF.1 c hc).2).1
  obtain ⟨k1, k2, k3, k4⟩ := hK
  have hFp : vecPtr M' (FHt top) = vecPtr M (FHt top) := by
    rw [vecPtr_eq, vecPtr_eq]; exact k4 _ (by tn) (by tn)
  have hFl : vecLen M' (FHt top) = vecLen M (FHt top) := by
    rw [vecLen_eq, vecLen_eq]; exact k4 _ (by tn) (by tn)
  refine ⟨⟨by unfold Transcript.TranscriptOkB.Ground at hG ⊢; rw [hg]; exact hG, hc⟩, ?_, ?_, ?_,
    ⟨l, bc, W, hL, hI, hR, hB', hP', by omega, by rw [hFp, hFl]; exact hF', ?_⟩, fun i hi => ?_,
    by rw [hFl]; exact h6, Wf, by omega, ?_⟩
  · unfold ValLenW at hV ⊢; rw [k1 _ (by tn) (by tn)]; exact hV
  · unfold DepthW at hD ⊢; rw [k3 _ (by tn) (by tn)]; exact hD
  · unfold PtLenW at hP ⊢; rw [k2 _ (by tn) (by tn), k3 _ (by tn) (by tn)]; exact hP
  · rcases hT with ⟨e1, e2⟩ | h
    · rw [e1, e2]; exact hTo
    · exact .inr (by omega)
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
    rw [vecLen_eq, e16, r _ (by omega), ← e16, ← vecLen_eq]; exact x1
  · rw [hFp]
    exact formsM_keepW hFm (fun b hb => hk b (by omega)) (by omega)

/-- **The forms kept by a step keeping every piece**: Model values below the new `NEXT`. -/
theorem formsM_pieces {lo W P : Word} {M M' : MachineState} {B : Nat → Nat → Nat} (h : FormsM env lo W M P B)
    (hW : W.toNat ≤ (env.next M).toNat) (hN : (env.next M).toNat ≤ (env.next M').toNat)
    (hk : ∀ c : Word, FPiece M P 6 c → M'.getMem c = M.getMem c) :
    FormsM env lo (env.next M') M' P B := by
  obtain ⟨hP, hL, hFs⟩ := h
  have hWl := W.isLt
  have kw : ∀ o, o < 6 → ∀ c, c < 24 →
      M'.getMem (P + BitVec.ofNat 64 (24 * o) + BitVec.ofNat 64 c) =
        M.getMem (P + BitVec.ofNat 64 (24 * o) + BitVec.ofNat 64 c) := fun o ho c hc =>
    hk _ (.inl (by
      unfold InRange; rw [toNat_add_ofNat (by rw [p_toNat (by omega) ho]; omega), p_toNat (by omega) ho]; omega))
  have hpe : ∀ o, o < 6 → vecPtr M' (P + BitVec.ofNat 64 (24 * o)) = vecPtr M (P + BitVec.ofNat 64 (24 * o)) :=
    fun o ho => kw o ho 8 (by omega)
  have hle : ∀ o, o < 6 → vecLen M' (P + BitVec.ofNat 64 (24 * o)) = vecLen M (P + BitVec.ofNat 64 (24 * o)) :=
    fun o ho => kw o ho 16 (by omega)
  have hfh : ∀ o, o < 6 → ∀ s, s < 3 → FH M' P o s = FH M P o s := fun o ho s hs => by
    simp only [FH]; rw [hpe o ho]
  refine ⟨by omega, fun o ho => ?_, fun o ho s hs => ?_⟩
  · rw [hle o ho, hpe o ho]; have := (hL o ho).2; exact ⟨(hL o ho).1, by omega⟩
  · rw [hfh o ho s hs]
    obtain ⟨f, h1, -, h3, h4, h5⟩ := hFs o ho s hs
    have hb := (hL o ho).2
    have hl3 := (hL o ho).1
    have e := fh_toNat (M := M) (P := P) (o := o) (by omega) hs
    have hS := selfV_congr h1 (fun j hj => hk _ (.inr (.inl ⟨o, ho, by
        have e2 : (FH M P o s + BitVec.ofNat 64 (8 * j)).toNat = (FH M P o s).toNat + 8 * j :=
          toNat_add_ofNat (by omega)
        unfold InRange; rw [e2, hl3]; omega⟩)))
      (fun c hc => hk c (.inr (.inr ⟨o, s, ho, by rw [hl3]; exact hs, hc⟩))) hN
    exact ⟨f, hS, hS.1, h3, h4, h5⟩

/-- **`Pieces` at another bound** `W`: the forms' `FSep` at `W`, the totals' buffer none or at or above it. -/
theorem pieces_rebase {W0 W P : Word} {n k : Nat} {M : MachineState} (h : Pieces env top W0 M P n k)
    (hF : FSep env W M P n)
    (hp : (vecCap M (top + 18446744073709551104#64)).toNat = 0 ∨
      W.toNat ≤ (vecPtr M (top + 18446744073709551104#64)).toNat) : Pieces env top W M P n k := by
  obtain ⟨-, hBF, hV, hl, h68, hc⟩ := h
  refine ⟨hF, hBF, hV, hl, h68, ?_⟩
  rcases hc with h0 | ⟨-, hb⟩
  · exact .inl h0
  · rcases hp with h0 | hp
    · exact .inl h0
    · exact .inr ⟨hp, hb⟩

/-! ## `grow_one` on the totals -/

/-- `E::sum` over the chain with no abort and its heap use (`BoolB2c5.sumChainAnyW`). -/
def SumW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need BusBalT.SumPreAny (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)

/-- `RawVec<E>::grow_one` with no abort and its heap use (`BoolB1a2.growOneEW`). -/
def GoEW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (Runtime.GrowOneB.GrowOnePreB env Layouts.E.byteAlign Layouts.E.byteSize)
    (fun regs m r' m' => Runtime.GrowOneB.GrowOnePostB env Layouts.E.byteSize regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + Runtime.GrowOneB.growOneBudget Layouts.E.byteSize regs m)
    GrowOut

/-- `grow_one`'s arguments on the totals with no abort, sealed: `GePre`, the capacity at most `2`, the heap holding
    `tailB`. -/
@[irreducible] def GePreB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) : Prop :=
  GePre env ret top regs m r M' ∧ (M'.getMem (top + 18446744073709551104#64)).toNat ≤ 2 ∧
    (env.next M').toNat + tailB ≤ env.heapEnd.toNat

/-- After `grow_one` on the totals with no abort, sealed: `GePost`, `NEXT` within `tailB`. -/
@[irreducible] def GePostB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  GePost env ret top regs m r M' r' m' ∧ (env.next m').toNat ≤ (env.next M').toNat + tailB

theorem go_sz {c : Nat} (hc : c ≤ 2) : (3 * c + 9) * Layouts.E.byteSize < 2 ^ 63 := by
  rw [show Layouts.E.byteSize = 16 from rfl]; omega

theorem go_fit {n h c : Nat} (hc : c ≤ 2) (hf : n + tailB ≤ h) : n + ((3 * c + 9) * Layouts.E.byteSize + 7) ≤ h := by
  rw [show Layouts.E.byteSize = 16 from rfl]; have : tailB = 247 := rfl; omega

theorem go_bud {a b c : Nat} (hc : c ≤ 2) (h : a ≤ b + ((3 * c + 9) * Layouts.E.byteSize + 7)) : a ≤ b + tailB := by
  rw [show Layouts.E.byteSize = 16 from rfl] at h; have : tailB = 247 := rfl; omega

/-- **`grow_one`'s contract on the totals with no abort**, from `GePreB` to `GePostB`. -/
theorem ge_sealedB {ret : Word} {p : Lprog (Op Reg) Reg} {j needG : Nat} (hgo : GoEW env p j needG)
    (hO : Proof.Transcript.TranscriptReprT.OwnedT env m top (regs .x12))
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) :
    HoldsT env p j needG (GePreB env ret top regs m) (GePostB env ret top regs m) GrowOut := by
  have hlay := env.layout
  have eT : (top + 18446744073709551104#64).toNat = top.toNat - 512 := by tn
  refine Isa.TContract.mono hgo (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold GePreB at hcp
    obtain ⟨hgp, hk2, hfit⟩ := hcp
    unfold GePre at hgp
    obtain ⟨e2, e10, hV, hB⟩ := hgp
    obtain ⟨-, hoS, -, -⟩ := frs hO hB hlim htop (a := r .x10) (n := 16) (by rw [e10]; omega)
      (by rw [e10]; omega)
    obtain ⟨-, hR, -⟩ := hV
    rw [← e10] at hR hk2
    rw [← rvCapAt_eq (r .x10)] at hk2
    unfold Runtime.GrowOneB.GrowOnePreB Fits Runtime.GrowOneB.growOneBudget
    refine ⟨?_, ?_, by decide, ?_⟩
    · unfold Runtime.GrowAmortizedT.GrowPreT GrowPre
      rw [e2]
      exact ⟨⟨hoS, by decide, by decide, by decide, hR.2.2.1.live, hR.2.2.2⟩, hR⟩
    · exact go_sz hk2
    · exact go_fit hk2 hfit
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold GePreB at hcp
    obtain ⟨hgp, hk2, -⟩ := hcp
    unfold GePre at hgp
    obtain ⟨e2, e10, -, hB⟩ := hgp
    have e2' : top' = top + 18446744073709550464#64 := he.2.symm.trans e2
    subst e2'
    have hsp : (top + 18446744073709550464#64).toNat = top.toNat - 1152 := by tn
    have hout : ∀ a, GrowOut r M' a → (top.toNat - 1152 ≤ a.toNat ∧ a.toNat + 104 < top.toNat) := by
      intro a h
      unfold GrowOut at h
      rw [rvCapAt_eq, rvPtrAt_eq, e10] at h
      rcases h with rfl | rfl
      · omega
      · rw [toNat_add_ofNat (by omega)]; omega
    have hk : ∀ a : Word, top + 18446744073709550464#64 ≤ a → ¬ GrowOut r M' a → m'.getMem a = M'.getMem a :=
      fun a ha ho => hf.getMem_above (by omega) (BitVec.le_def.1 ha) ho
    obtain ⟨hB', kk⟩ := base_frame hO hB hlim hf hc hst (fun a h => .inl (hout a h)) hk
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold GePostB GePost
    obtain ⟨⟨⟨hG, hR⟩, -⟩, hbud⟩ := hP
    unfold GrowOnePost at hG
    unfold Runtime.GrowOneB.growOneBudget at hbud
    rw [e10, rvCapAt_eq] at hG hbud
    rw [e10] at hR
    refine ⟨⟨hB', hf.1, fun a h1 h2 h3 => kk a h1 fun h => ?_, hG, hR⟩, ?_⟩
    · unfold GrowOut at h
      rw [rvCapAt_eq, rvPtrAt_eq, e10] at h
      rcases h with h | h
      · exact h2 h
      · exact h3 (h.trans (by rw [BitVec.add_assoc]; rfl))
    · exact go_bud hk2 hbud

end Rv64mc.Proof.Bus.BusBalB.PC

/-- info: 'Rv64mc.Proof.Bus.BusBalB.PC.bxt_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalB.PC.bxt_keep

/-- info: 'Rv64mc.Proof.Bus.BusBalB.PC.ge_sealedB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalB.PC.ge_sealedB
