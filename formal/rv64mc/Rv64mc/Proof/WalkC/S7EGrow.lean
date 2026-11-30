/-
  Rv64mc.Proof.WalkC.S7EGrow

  `grow_one`'s contract at `walk`'s call (label 566) for the combined part `S7E`: `WalkB.goSealedX`'s with the column
  claims' words moved into the new buffer (`GrownW`, from `grow_one`'s `Grown` bytes by `WalkB.grown_word`).

  ## Main definitions

  * `GrownW`, `GoPostE`

  ## Main results

  * `goSealedE`
-/

import Rv64mc.Proof.WalkC.S7EP

namespace Rv64mc.Proof.WalkC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open Rv64mc.Proof.WalkT (Ctx sp GoPre GoPost base_call_k layS_keep_b w3_keep_b)
open Rv64mc.Proof.WalkB (GoPreX GoPostX grow_fit claimsM_grown lay_toNat)
open Rv64mc.Proof.Runtime.GrowOneB (GrowOnePreB GrowOnePostB growOneBudget)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT RawVecT)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **The claims' words moved** by `grow_one` (the header at `sp + 0x3c8`, `n` claims): the capacity grew past `n`,
    and every word of the first `n` claims reads at the new pointer in `m'` as at the old one in `M'`. -/
def GrownW (top : Word) (n : Word) (M' m' : MachineState) : Prop :=
  n.toNat < (m'.getMem (top + 18446744073709551320#64)).toNat ∧
    ∀ j, j < n.toNat → ∀ o, o + 8 ≤ 48 → o % 8 = 0 →
      m'.getMem (m'.getMem (top + 18446744073709551328#64) + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 o) =
        M'.getMem (M'.getMem (top + 18446744073709551328#64) + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 o)

/-- After `grow_one`, sealed: `GoPostX` and `GrownW` of the claims' count `s6`. -/
@[irreducible] def GoPostE (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  GoPostX env ret top regs m r M' r' m' ∧ GrownW top (r .x22) M' m'

/-- **`grow_one`'s contract at its call** (label 566), from `GoPreX` to `GoPostE`: `goSealedX`'s run with the
    claims' words moved. -/
theorem goSealedE {p : Lprog (Op Reg) Reg} {j needG : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState}
    (hgo : HoldsT env p j needG (GrowOnePreB env Layouts.ColumnClaim.byteAlign Layouts.ColumnClaim.byteSize)
      (fun regs m r' m' => GrowOnePostB env Layouts.ColumnClaim.byteSize regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + growOneBudget Layouts.ColumnClaim.byteSize regs m)
      Spec.Runtime.GrowOut)
    (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000)
    (hal : top.toNat % 16 = 0) :
    HoldsT env p j needG (GoPreX env ret top regs m) (GoPostE env ret top regs m) Spec.Runtime.GrowOut := by
  have hl := env.layout
  have hsp : (sp top).toNat = top.toNat - 1264 := by tn
  have eh : (top + 18446744073709551320#64).toNat = top.toNat - 296 := by tn
  have eh8 : (top + 18446744073709551328#64).toNat = top.toNat - 288 := by tn
  have e8 : top + 18446744073709551320#64 + 8#64 = top + 18446744073709551328#64 := by
    rw [BitVec.add_assoc]; rfl
  refine Isa.TContract.mono hgo (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold GoPreX at hcp
    obtain ⟨hcp, h159, hfit⟩ := hcp
    unfold GoPre at hcp
    obtain ⟨e2, e10, hB, -, ⟨-, -, hb, hle, hc48, -⟩, e22⟩ := hcp
    have hnM : (env.next M').toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
    unfold GrowOnePreB Runtime.GrowAmortizedT.GrowPreT GrowPre RawVecT Fits growOneBudget
    rw [e10]
    simp only [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, e8, Layouts.RawVecInner.byteSize,
      Layouts.ColumnClaim.byteAlign, Layouts.ColumnClaim.byteSize]
    have h159' : (M'.getMem (top + 18446744073709551320#64)).toNat ≤ 159 := by rw [← e22]; exact h159
    have := grow_fit h159'
    exact ⟨⟨⟨⟨.inr (by rw [e2, eh, hsp]; omega), by omega⟩, by omega, by omega, by omega, hb.live, hc48⟩,
      .inr ⟨by omega, by omega⟩, by omega, hb, hc48⟩, by omega, by omega, by omega⟩
  · have he2 := hpre.1.1.2
    have hcp := hpre.1.2.2.2.2.1
    unfold GoPreX at hcp
    obtain ⟨hcp, h159, -⟩ := hcp
    unfold GoPre at hcp
    obtain ⟨e2, e10, hB, hO, ⟨hL, h3, hCl⟩, e22⟩ := hcp
    have e2' : top' = sp top := he2.symm.trans e2
    subst e2'
    obtain ⟨⟨⟨hG, hR⟩, -⟩, hnb⟩ := hP
    unfold GrowOnePost at hG
    rw [e10] at hG hR
    simp only [Runtime.GrowOne.rvCapAt_eq] at hG
    have hout : ∀ a, GrowOut r M' a → top.toNat - 1264 ≤ a.toNat ∧ a.toNat + 104 < top.toNat := fun a h => by
      unfold GrowOut at h; simp only [e10, Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, e8] at h
      rcases h with h | h <;> rw [h] <;> omega
    have hnt : ∀ a, GrowOut r M' a → a.toNat + 8 ≤ top.toNat - 1112 ∨ top.toNat - 752 ≤ a.toNat := fun a h => by
      have := hout a h; unfold GrowOut at h
      simp only [e10, Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, e8] at h
      rcases h with h | h <;> rw [h] <;> omega
    obtain ⟨hB', hO', rd, hb⟩ := base_call_k hB hO hC hlim hf hc hst hout hnt
    have nG : ∀ a : Word, a ≠ top + 18446744073709551320#64 → a ≠ top + 18446744073709551328#64 →
        ¬ GrowOut r M' a := fun a h1 h2 h => by
      unfold GrowOut at h; simp only [e10, Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, e8] at h
      rcases h with h | h
      · exact h1 h
      · exact h2 h
    have hnx' : (env.next m').toNat ≤ env.heapEnd.toNat := hf.2.1
    obtain ⟨hCl', hcap⟩ := WalkT.claimsV_grown e8 hCl hG hR hf.1 hnx' (Nat.le_refl _)
    have kw : ∀ b : Word, (top.toNat - 1184 ≤ b.toNat ∧ b.toNat < top.toNat - 1128) ∨
        (top.toNat - 752 ≤ b.toNat ∧ b.toNat < top.toNat - 560) → m'.getMem b = M'.getMem b := fun b hb' =>
      rd b (by omega) (nG b (Tactic.ne_of_toNat (by rw [eh]; omega)) (Tactic.ne_of_toNat (by rw [eh8]; omega)))
    have hL' := layS_keep_b hL hlim hf.1 hb fun b h1 h2 => kw b (.inr ⟨h1, h2⟩)
    have h3' := w3_keep_b h3 hlim hf.1 hb fun b h1 h2 => kw b (.inl ⟨h1, h2⟩)
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold GoPostE
    refine ⟨?_, ?_⟩
    swap
    · -- the claims' words moved
      have hG0 := hG
      obtain ⟨hcap, -, hby⟩ := hG0
      simp only [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, e8] at hcap hby
      obtain ⟨-, -, hb', -⟩ := id hR
      simp only [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, e8] at hb'
      refine ⟨by rw [e22]; omega, fun j hj o ho ho8 => WalkB.grown_word hCl.1 hb' (by omega) hby ?_ ho ho8⟩
      rw [← e22]; exact hj
    unfold GoPostX GoPost
    have hfr := hG.2.1.1
    simp only [Runtime.GrowOne.rvPtrAt_eq, e8] at hfr
    refine ⟨⟨hB', hO', ⟨hL', h3', hCl'⟩, by rw [e22]; omega, hf.1, hfr, hb, fun a h1 h2 h3 => rd a h1 (nG a h2 h3)⟩,
      ?_, fun l hm => ?_⟩
    · unfold growOneBudget at hnb
      rw [e10, Runtime.GrowOne.rvCapAt_eq, ← e22] at hnb
      have := grow_fit h159
      simp only [Layouts.ColumnClaim.byteSize] at hnb
      omega
    · rw [← e8] at hm ⊢
      refine claimsM_grown (h := top + 18446744073709551320#64) (by rw [e8, ← e22] at *; exact hCl) hG ?_ hnx'
        (Nat.le_refl _) hm
      simpa only [Runtime.GrowOne.rvCapAt_eq] using hR


end Rv64mc.Proof.WalkC

/-- info: 'Rv64mc.Proof.WalkC.goSealedE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkC.goSealedE
