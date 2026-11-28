/-
  Rv64mc.Proof.Whir.RingCoefficientsW.Fin

  `RingCoefficientsT.fin_ok` with values: the exit copies the coefficients' header into the slot, and the buffer it
  points to, allocated since the entry and so apart from the slot, holds `Model.ringCoefficientsRust f g`, the
  partial contract's `FreshVecE` (`post_of`).

  ## Main results

  * `post_of`, `fin_okW`
-/

import Rv64mc.Proof.Whir.RingCoefficientsW.Inv
import Rv64mc.Spec.Whir.RingSwitch

namespace Rv64mc.Proof.Whir.RingCoefficientsW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Whir LeanVM.Parameters
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Whir.VecWordT (vecT_stores)
open Rv64mc.Proof.Whir.RingCoefficientsT (FinInv PostT)
open Rv64mc.Gen.Verifier.RingSwitch.RingCoefficients (Link tmpl)

/-- **The `Vec<E>` the exit writes**: the header `(c, q, l)` stored into the slot, the buffer holding `xs`, fresh
    unless it has no capacity. -/
theorem post_of {env : Env} {m M : MachineState} {top a c q l : Word} {xs : List E}
    (hw : InWin env a 24) (ho : env.Owned m top a 24)
    (hlim : env.stackLimit.toNat ≤ top.toNat) (hb : BufT env M c q 16) (hc : c.toNat * 16 < 2 ^ 63)
    (hn : l.toNat ≤ c.toNat) (hfr : c = 0#64 ∨ (env.next m).toNat ≤ q.toNat)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat)
    (he : EListAt M q (xs.map Model.limbs)) (hl : xs.length = l.toNat) :
    Spec.Multilinear.FreshVecE env m (((M.setMem a c).setMem (a + 8#64) q).setMem (a + 16#64) l) a xs := by
  have hlt := hw.lt
  have hlay := env.layout
  have e8 : (a + 8#64).toNat = a.toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (a + 16#64).toNat = a.toNat + 16 := toNat_add_ofNat (by omega)
  have n1 : a ≠ a + 16#64 := Tactic.ne_of_toNat (by rw [e16]; omega)
  have n2 : a ≠ a + 8#64 := Tactic.ne_of_toNat (by rw [e8]; omega)
  have n3 : a + 8#64 ≠ a + 16#64 := Tactic.ne_of_toNat (by rw [e8, e16]; omega)
  have hna : ∀ x : Word, x.toNat = a.toNat ∨ x.toNat = a.toNat + 8 ∨ x.toNat = a.toNat + 16 → x ≠ env.nextAddr :=
    fun x hx => hw.ne_next (by omega) (by omega)
  have hnn : env.next (((M.setMem a c).setMem (a + 8#64) q).setMem (a + 16#64) l) = env.next M := by
    rw [Tactic.next_setMem (hna _ (by omega)), Tactic.next_setMem (hna _ (by omega)),
      Tactic.next_setMem (hna _ (by omega))]
  have hk : ∀ (x v : Word) (N : MachineState), x.toNat = a.toNat ∨ x.toNat = a.toNat + 8 ∨ x.toNat = a.toNat + 16 →
      Keeps N (N.setMem x v) q (Layouts.E.byteSize * (xs.map Model.limbs).length) := by
    intro x v N hx
    refine Keeps.setMem fun hr => ?_
    unfold InRange at hr
    simp only [List.length_map, hl, Layouts.E.byteSize] at hr
    rcases hfr with h0 | h0
    · have := congrArg BitVec.toNat h0; simp only [BitVec.toNat_ofNat] at this; omega
    · rcases hb with hb | ⟨-, hb, -⟩
      · omega
      · unfold Env.Live at hb; rcases ho.1 with h1 | h1 <;> omega
  refine ⟨q, c.toNat, ⟨?_, ?_, ?_, by simpa [hl] using hn, by omega,
    ((he.keep (hk _ _ _ (by omega))).keep (hk _ _ _ (by omega))).keep (hk _ _ _ (by omega))⟩, ?_⟩
  · simp only [vecPtr, Layouts.Vec.ptr]
    rw [show BitVec.ofNat 64 8 = 8#64 from rfl, MachineState.getMem_setMem_ne n3, MachineState.getMem_setMem_eq]
  · simp only [vecCap, Layouts.Vec.cap]
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, MachineState.getMem_setMem_ne n1,
      MachineState.getMem_setMem_ne n2, MachineState.getMem_setMem_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · simp only [vecLen, Layouts.Vec.len, List.length_map, hl]
    rw [show BitVec.ofNat 64 16 = 16#64 from rfl, MachineState.getMem_setMem_eq, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  · by_cases h0 : c.toNat = 0
    · exact .inl h0
    · obtain ⟨-, hb, -⟩ := hb.resolve_left h0
      refine .inr ⟨hfr.resolve_left fun e => h0 (by rw [e]; rfl), ?_⟩
      rw [hnn]; unfold Env.Live at hb; simp only [Layouts.E.byteSize]; omega

set_option rv_sym.heap true in
/-- **The exit with values**: the coefficients' header copied into the slot, the epilogue, the return. -/
theorem fin_okW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} (hn : 144 ≤ need) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {regs : Reg → Word} {m : MachineState} {f g : List E}
    (hk : ∀ r' m', HoldsT.post env (fun regs m r' m' => PostT env regs m r' m' ∧
        RingSwitch.CoefficientsPost env f g regs m r' m') (SretOut Layouts.Vec.byteSize) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m) (hwS : InWin env (regs .x10) 24) (haS : (regs .x10).toNat % 8 = 0)
    (hoS : env.Owned m top (regs .x10) 24) (hfl : f.length = 8) (hgn : g.length = (regs .x13).toNat) :
    ∀ R M, FinInvW env ret top regs m f g R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 172, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hinv, hco⟩
  obtain ⟨-, -, hlen, ⟨hF, -, -, -⟩, hb1, hb2, hb3, hb4, hb5, hb6⟩ := id hinv
  have hlS := hwS.lt
  have hB : BufT env M (M.getMem (top + 18446744073709551488#64)) (M.getMem (top + 18446744073709551496#64)) 16 :=
    .inr ⟨hb4, by unfold Env.Live; omega, hb6⟩
  have hxl : (Model.ringCoefficientsRust f g).length = (M.getMem (top + 18446744073709551504#64)).toNat := by
    rw [coeffs_eq g hfl, length_cacc1 f g 8 (by omega), hgn, hlen, Nat.mul_comm]
  have hpost := post_of hwS hoS (by have := hW.top_le; omega) hB hb2 hb1 (.inr hb3) hF.2.1 hco hxl
  have hX : True → _ := fun _ => hpost
  clear hpost hco
  rv_introT hinv
  rv_symT hp with [(by omega : env.stackLimit.toNat + 144 ≤ top.toNat)]
  all_goals rw [hinv_2]
  · have o : ∀ k : Nat, k < 24 → SretOut Layouts.Vec.byteSize regs m (regs .x10 + BitVec.ofNat 64 k) := fun k hk =>
      ⟨by rw [toNat_add_ofNat (by omega)]; omega,
        by rw [toNat_add_ofNat (by omega)]; simp only [Layouts.Vec.byteSize]; omega⟩
    exact Tactic.frame_out (Tactic.frame_out (Tactic.frame_out hF (by simpa using o 0 (by omega))
      (hwS.ne_next (Nat.le_refl _) (by omega))) (o 8 (by omega)) (hwS.ne_next_add (o := 8) (by omega)))
      (o 16 (by omega)) (hwS.ne_next_add (o := 16) (by omega))
  · exact (vecT_stores hwS haS hB hb2 hb1).1.2.1.2.2.1
  · exact (vecT_stores hwS haS hB hb2 hb1).1.2.1.2.2.2
  · rw [MachineState.getMem_setMem_eq, MachineState.getMem_setMem_eq]; exact hb1
  · rw [(vecT_stores hwS haS hB hb2 hb1).2]; exact hlen
  · exact .inr (by rw [MachineState.getMem_setMem_eq]; exact hb3)
  · exact hX trivial

end Rv64mc.Proof.Whir.RingCoefficientsW
