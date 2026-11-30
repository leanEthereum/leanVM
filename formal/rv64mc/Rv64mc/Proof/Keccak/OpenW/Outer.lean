/-
  Rv64mc.Proof.Keccak.OpenW.Outer

  `open`'s two outer loops with values (`Proof/Keccak/OpenW`), composed as `OpenT.middle` and `OpenT.outer`: the loop
  over the claim's lanes (`middleW`, `Total.loop` on the weights left, invariant `MInvW`) and over the segments
  (`outerW`, on the segments left, invariant `OInvW`), from `Loop`'s and `Inner`'s parts.

  ## Main results

  * `middleW`, `outerW`
-/

import Rv64mc.Proof.Keccak.OpenW.Loop
import Rv64mc.Proof.Keccak.OpenW.Inner

namespace Rv64mc.Proof.Keccak.OpenW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Keccak.OpenT
open Rv64mc.Gen.Verifier.Keccak.Open (Link tmpl)

set_option rv_sym.heap true in
/-- **The loop over the claim's lanes with values** for segment `s` (`Total.loop` on the weights left). -/
theorem middleW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM needP : Nat} (hnM : 1296 + needM ≤ need) (hnP : 1296 + needP ≤ need)
    (hmul : Field.EMulT.specT env p L.mul.idx needM) (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {S Z W slot : List E} {v' : E} {t' : Model.TState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hT : top.toNat ≤ (regs .x11).toNat)
    (hfc : (regs .x15).toNat + (regs .x16).toNat < 2 ^ 32) {s : Word}
    (hnext : ∀ R M, OInvW env ret top regs m S Z W slot v' t' (s + 1#64) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 210, ret, top⟩ :: rest, R, M⟩)
    (hfin : ∀ R M, F326V env ret top regs m S Z W slot v' t' R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 326, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, (∃ r j, MInvW env ret top regs m S Z W slot v' t' s r j R M ∧ r.toNat = k) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 238, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 1296 ≤ top.toNat := by omega
  refine Total.loop (I := rvIsa)
    (fun k R M => ∃ r j, MInvW env ret top regs m S Z W slot v' t' s r j R M ∧ r.toNat = k)
    fun k R M ⟨r, j, hI, hk⟩ ih => ?_
  exact p238W env p i L hp hL hnP hpb hstop hstk hal hW (p250W env p i L hp hW hfc (p262W env p i L hp hL hnM hmul
    hstk hal hW hC (fun R' M' h => innerW env p i L hp hL hnM hmul hstk hal hW hC hT
      (p314W env p i L hp hlim hal hW (fun R'' M'' h' => ih _ R'' M'' (by rw [← hk]; exact h'.2)
        ⟨_, _, h'.1, rfl⟩) hnext hfin) _ R' M' ⟨0, h, rfl⟩))) R M hI

set_option rv_sym.heap true in
/-- **The loop over the segments with values** (`Total.loop` on the segments left). -/
theorem outerW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM needP : Nat} (hnM : 1296 + needM ≤ need) (hnP : 1296 + needP ≤ need)
    (hmul : Field.EMulT.specT env p L.mul.idx needM) (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {S Z W slot : List E} {v' : E} {t' : Model.TState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hT : top.toNat ≤ (regs .x11).toNat)
    (hfc : (regs .x15).toNat + (regs .x16).toNat < 2 ^ 32)
    (hfin : ∀ R M, F326V env ret top regs m S Z W slot v' t' R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 326, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, (∃ s, OInvW env ret top regs m S Z W slot v' t' s R M ∧ (regs .x16).toNat - s.toNat = k) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 210, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa)
    (fun k R M => ∃ s, OInvW env ret top regs m S Z W slot v' t' s R M ∧ (regs .x16).toNat - s.toNat = k)
    fun k R M ⟨s, hI, hk⟩ ih => ?_
  have hsc := hI.1.2.2.1
  exact p210W env p i L hp hL hnP hpb hstop hstk hal hW hC (fun R' M' h => middleW env p i L hp hL hnM hnP hmul hpb
    hstop hstk hal hW hC hT hfc (fun R'' M'' h' => ih _ R'' M'' (by
      have h1 := h'.1.2.2.1
      have e1 : (s + 1#64).toNat = s.toNat + 1 := by
        have := (regs .x16).isLt
        rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
      omega) ⟨_, h', rfl⟩) hfin _ R' M' ⟨_, _, h, rfl⟩) R M hI

end Rv64mc.Proof.Keccak.OpenW

/-- info: 'Rv64mc.Proof.Keccak.OpenW.middleW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.middleW

/-- info: 'Rv64mc.Proof.Keccak.OpenW.outerW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.outerW
