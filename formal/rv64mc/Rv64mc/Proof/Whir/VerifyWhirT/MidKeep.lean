/-
  Rv64mc.Proof.Whir.VerifyWhirT.MidKeep

  `verify_whir::<verify_stacked_opening::{closure#1}>`, part 6 (the non-final level, from template step 260): what
  memory keeps through it. `LvM` read through fewer frame words than `lvm_keep` asks (`lvm_keep_m`: the level's
  words at `sp + 0x88` to `sp + 0xa8`, `0xb0` and `0xe8`, which part 6 overwrites, are not among those `LvM`
  reads), and `NM`, `LvM` with the subspace's two vectors (`sp + 0x140`, `sp + 0x158`), kept by every write part 6
  makes outside the words `NX` names.

  ## Main definitions

  * `NX`, `NM`

  ## Main results

  * `lvm_keep_m`, `nm_keep_m`, `rdw_keep_m`, `fr_hi_m`, `glued_st_m`
-/

import Rv64mc.Proof.Whir.VerifyWhirT.After

namespace Rv64mc.Proof.Whir.VerifyWhirT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Transcript.TranscriptReprT

/-- **`LvM` kept** by a memory with `BaseM`, `NEXT` no lower, agreeing on the frame words `top + c`,
    `c ∈ [2^64 - 600, 2^64 - 248)`, outside the round loop's scratch (`sp + 0x108` to `sp + 0x180`), `sp + 0x88` to
    `sp + 0xa8`, `sp + 0xb0` and `sp + 0xe8`, and on `glued`'s buffer. -/
theorem lvm_keep_m {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState} {lv : Nat}
    (hL : LvM env ret top regs m lv M) (hB : BaseM env ret top regs m X)
    (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hk : ∀ c : Word, 18446744073709551016 ≤ c.toNat → c.toNat < 18446744073709551368 →
      ¬ (18446744073709551176 ≤ c.toNat ∧ c.toNat < 18446744073709551296) →
      ¬ (18446744073709551048 ≤ c.toNat ∧ c.toNat < 18446744073709551080) → c.toNat ≠ 18446744073709551088 →
      c.toNat ≠ 18446744073709551144 → X.getMem (top + c) = M.getMem (top + c))
    (hg : ∀ b : Word, (vecPtr M (top + 18446744073709551320#64)).toNat ≤ b.toNat →
      b.toNat < (vecPtr M (top + 18446744073709551320#64)).toNat +
        80 * (vecCap M (top + 18446744073709551320#64)).toNat → X.getMem b = M.getMem b) :
    LvM env ret top regs m lv X := by
  have hd : ∀ c : Word, 18446744073709551296 ≤ c.toNat → c.toNat + 16 < 18446744073709551368 →
      vecCap X (top + c) = vecCap M (top + c) ∧ vecPtr X (top + c) = vecPtr M (top + c) ∧
        vecLen X (top + c) = vecLen M (top + c) ∧ X.getMem (top + c) = M.getMem (top + c) ∧
        X.getMem (top + (c + 8#64)) = M.getMem (top + (c + 8#64)) ∧
        X.getMem (top + (c + 16#64)) = M.getMem (top + (c + 16#64)) := fun c h1 h2 => by
    obtain ⟨-, -, cM, pM, lM⟩ := Runtime.SavedT.hdr_at top c M
    obtain ⟨-, -, cX, pX, lX⟩ := Runtime.SavedT.hdr_at top c X
    have e8 : (c + 8#64).toNat = c.toNat + 8 := by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    have e16 : (c + 16#64).toNat = c.toNat + 16 := by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    have k0 := hk c (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have k8 := hk (c + 8#64) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have k16 := hk (c + 16#64) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [cX, cM, pX, pM, lX, lM]
    exact ⟨k0, k8, k16, k0, k8, k16⟩
  obtain ⟨cA, pA, lA, a0, a8, a16⟩ := hd 18446744073709551296#64 (by decide) (by decide)
  obtain ⟨cG, pG, -, g0, g8, g16⟩ := hd 18446744073709551320#64 (by decide) (by decide)
  obtain ⟨cR, pR, -, r0, r8, r16⟩ := hd 18446744073709551344#64 (by decide) (by decide)
  obtain ⟨-, w, aV, aP, aF, g, gF, ag, rV, rF, rg⟩ := hL
  refine ⟨hB, ?_, vecT_of3 aV hn a0 a8 a16, ?_, ?_, gluedT_keep g hn g0 g8 g16 hg, ?_, ?_,
    vecT_of3 rV hn r0 r8 r16, ?_, ?_⟩
  · unfold LvW at w ⊢
    rw [hk 18446744073709551152#64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hk 18446744073709551016#64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hk 18446744073709551112#64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hk 18446744073709551040#64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hk 18446744073709551024#64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hk 18446744073709551104#64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hk 18446744073709551120#64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hk 18446744073709551096#64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hk 18446744073709551032#64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hk 18446744073709551160#64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hk 18446744073709551080#64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact w
  · rw [hk 18446744073709551168#64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), pA]
    exact aP
  · unfold FreshV at aF ⊢; rw [cA, pA]; exact aF
  · unfold FreshV at gF ⊢; rw [cG, pG]; exact gF
  · unfold ApartV at ag ⊢; rw [cA, pA, cG, pG]; exact ag
  · unfold FreshV at rF ⊢; rw [cR, pR]; exact rF
  · unfold ApartV at rg ⊢; rw [cR, pR, cG, pG]; exact rg

/-- The frame words (as offsets `c` of `top + c`) part 6 may overwrite while `NM` holds: the round loop's scratch
    below the subspace (`sp + 0x108` to `sp + 0x140`) and above it (`0x170`, `0x178`), `sp + 0x88` to `sp + 0xa8`,
    `sp + 0xb0`, `sp + 0xe8`. -/
def NX (k : Nat) : Prop :=
  (18446744073709551176 ≤ k ∧ k < 18446744073709551232) ∨ (18446744073709551280 ≤ k ∧ k < 18446744073709551296) ∨
    (18446744073709551048 ≤ k ∧ k < 18446744073709551080) ∨ k = 18446744073709551088 ∨ k = 18446744073709551144

instance (k : Nat) : Decidable (NX k) := by unfold NX; infer_instance

/-- **Part 6's memory**: `LvM`, and the subspace's roots and inverses (`sp + 0x140`, `sp + 0x158`) vectors of
    words. -/
structure NM (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (lv : Nat) (X : MachineState) :
    Prop where
  lv : LvM env ret top regs m lv X
  s1 : VecT env X (top + 18446744073709551232#64) 8
  s2 : VecT env X (top + 18446744073709551256#64) 8

/-- **`NM` kept** by a memory with `BaseM`, `NEXT` no lower, agreeing on the frame words of
    `[2^64 - 600, 2^64 - 248)` outside `NX` and on `glued`'s buffer. -/
theorem nm_keep_m {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState} {lv : Nat}
    (h : NM env ret top regs m lv M) (hB : BaseM env ret top regs m X)
    (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hk : ∀ c : Word, 18446744073709551016 ≤ c.toNat → c.toNat < 18446744073709551368 → ¬ NX c.toNat →
      X.getMem (top + c) = M.getMem (top + c))
    (hg : ∀ b : Word, (vecPtr M (top + 18446744073709551320#64)).toNat ≤ b.toNat →
      b.toNat < (vecPtr M (top + 18446744073709551320#64)).toNat +
        80 * (vecCap M (top + 18446744073709551320#64)).toNat → X.getMem b = M.getMem b) :
    NM env ret top regs m lv X := by
  have kk : ∀ c : Word, 18446744073709551016 ≤ c.toNat → c.toNat < 18446744073709551368 → ¬ NX c.toNat →
      X.getMem (top + c) = M.getMem (top + c) := hk
  refine ⟨lvm_keep_m h.lv hB hn (fun c h1 h2 h3 h4 h5 h6 => hk c h1 h2 (by unfold NX; omega)) hg,
    vecT_of3 h.s1 hn (kk _ (by decide) (by decide) (by decide)) (kk _ (by decide) (by decide) (by decide))
      (kk _ (by decide) (by decide) (by decide)),
    vecT_of3 h.s2 hn (kk _ (by decide) (by decide) (by decide)) (kk _ (by decide) (by decide) (by decide))
      (kk _ (by decide) (by decide) (by decide))⟩

/-- **`RdW` kept** by a memory agreeing on `sp + 0x90`, `sp + 0xe8` and the rounds' capacity word. -/
theorem rdw_keep_m {top : Word} {lv : Nat} {M X : MachineState} (h : RdW top lv M)
    (k90 : X.getMem (top + 18446744073709551056#64) = M.getMem (top + 18446744073709551056#64))
    (ke8 : X.getMem (top + 18446744073709551144#64) = M.getMem (top + 18446744073709551144#64))
    (kc : X.getMem (top + 18446744073709551344#64) = M.getMem (top + 18446744073709551344#64)) : RdW top lv X := by
  obtain ⟨-, -, cX, -, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551344#64 X
  obtain ⟨-, -, cM, -, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551344#64 M
  exact ⟨k90.trans h.1, by rw [cX, ke8, kc, ← cM]; exact h.2⟩

/-- A frame word `top + c` (`c ≥ 2^64 - 704`) as a number. -/
theorem fr_toNat {top c : Word} (hc : 18446744073709550912 ≤ c.toNat) (ht : 704 ≤ top.toNat) :
    (top + c).toNat + 18446744073709551616 = top.toNat + c.toNat := by
  rw [BitVec.toNat_add]; have := c.isLt; omega

/-- **The frame words below `top - 248` kept** by a call from `sp` whose `out` lies at or above `top - 248` or in
    the transcript (at or above `top`), given `base_call`'s second output. -/
theorem fr_hi_m {top : Word} {M X : MachineState} {out' : Word → Prop}
    (ht : 704 ≤ top.toNat)
    (rd : ∀ a : Word, top.toNat - 704 ≤ a.toNat → ¬ out' a → X.getMem a = M.getMem a)
    (hout : ∀ a, out' a → top.toNat ≤ a.toNat + 248) :
    ∀ c : Word, 18446744073709550912 ≤ c.toNat → c.toNat < 18446744073709551368 →
      X.getMem (top + c) = M.getMem (top + c) := fun c h1 h2 => by
  have e := fr_toNat h1 ht
  exact rd _ (by omega) fun ho => by have := hout _ ho; omega

/-- **`glued`'s buffer kept** by a store into the stack. -/
theorem glued_st_m {env : Env} {ret top a v : Word} {regs : Reg → Word} {m M : MachineState} {lv : Nat}
    (hLv : LvM env ret top regs m lv M) (ha : env.stackLimit.toNat ≤ a.toNat) :
    ∀ b : Word, (vecPtr M (top + 18446744073709551320#64)).toNat ≤ b.toNat →
      b.toNat < (vecPtr M (top + 18446744073709551320#64)).toNat +
        80 * (vecCap M (top + 18446744073709551320#64)).toNat → (M.setMem a v).getMem b = M.getMem b := by
  intro b h1 h2
  have hlay := env.layout
  have hnM := hLv.base.1.1.2.1
  obtain ⟨-, ⟨-, -, hb, -⟩, -⟩ := hLv.g.1
  rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at hb
  rcases hb with hb | ⟨-, hb, -⟩
  · omega
  · unfold Env.Live at hb
    exact MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))

end Rv64mc.Proof.Whir.VerifyWhirT
