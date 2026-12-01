/-
  Rv64mc.Proof.Whir.SubspaceAtW.Fin

  `Subspace::at`'s exit with values (`fin_okW`): `SubspaceAtT.fin_ok`'s steps, the result's buffer, holding every
  element's words, kept by the header's three stores into the slot (the buffer is fresh, the slot the caller's).

  ## Main definitions

  * `PostF`

  ## Main results

  * `fin_okW`
-/

import Rv64mc.Proof.Whir.SubspaceAtW.Loop

namespace Rv64mc.Proof.Whir.SubspaceAtW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Whir LeanVM.Parameters
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Whir.SubspaceAtT (PostT FinInv)
open Rv64mc.Proof.Whir.VecWordT (vecT_stores)
open Rv64mc.Gen.Verifier.Whir.Subspace.At (Link tmpl)

/-- The functional total postcondition: `PostT`, and the vector's buffer holding the words of `s.at x`. -/
def PostF (env : Env) (s : Model.SubspaceRust) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  PostT env regs m r' m' ∧ WordsAt m' (vecPtr m' (regs .x10)) (kWords (s.at (BF64.ofBitVec (regs .x12))))

set_option rv_sym.heap true in
/-- **The exit with values**: the vector's header copied into the slot, the epilogue, the return. -/
theorem fin_okW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (s : Model.SubspaceRust)
    (hk : ∀ r' m', HoldsT.post env (PostF env s) (SretOut Layouts.Vec.byteSize) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 128 ≤ need) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m) (hwS : InWin env (regs .x10) 24) (haS : (regs .x10).toNat % 8 = 0)
    (hoS : env.Owned m top (regs .x10) 24)
    {n' : Nat} (hmin : min (m.getMem (regs .x11 + 16#64)).toNat (m.getMem (regs .x11 + 40#64)).toNat = n')
    (hlen : (Model.subspaceAtLoop s.roots s.inverses (BF64.ofBitVec (regs .x12))).length = n') :
    ∀ R M, FinInvW env ret top regs m n' s.roots s.inverses (BF64.ofBitVec (regs .x12)) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 152, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hinv, hWs⟩
  obtain ⟨-, -, -, hn64, hF, -, -, -, hb, hcap, hncap, hfr, hl⟩ := id hinv
  have hlS := hwS.lt
  have hlc : (M.getMem (top + 18446744073709551512#64)).toNat ≤ (M.getMem (top + 18446744073709551496#64)).toNat := by
    rw [hl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]; exact hncap
  have hX : True → _ := fun _ => hWs
  clear hWs
  rv_introT hinv
  rv_symT hp stop [158] with [(by omega : env.stackLimit.toNat + 128 ≤ top.toNat)]
  clear hinv_20 hinv_23
  rv_symT hp with [(by omega : env.stackLimit.toNat + 128 ≤ top.toNat)]
  · have o : ∀ k : Nat, k < 24 → SretOut Layouts.Vec.byteSize regs m (regs .x10 + BitVec.ofNat 64 k) := fun k hk =>
      ⟨by rw [toNat_add_ofNat (by omega)]; omega,
        by rw [toNat_add_ofNat (by omega)]; simp only [Layouts.Vec.byteSize]; omega⟩
    exact Tactic.frame_out (Tactic.frame_out (Tactic.frame_out hF (by simpa using o 0 (by omega))
      (hwS.ne_next (Nat.le_refl _) (by omega))) (o 8 (by omega)) (hwS.ne_next_add (o := 8) (by omega)))
      (o 16 (by omega)) (hwS.ne_next_add (o := 16) (by omega))
  · exact (vecT_stores hwS haS hb hcap hlc).1.2.1.2.2.1
  · exact (vecT_stores hwS haS hb hcap hlc).1.2.1.2.2.2
  · rw [hl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]; exact hmin.symm
  · have hlay := env.layout
    have hnx := hF.2.1
    have hs8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
    have hs16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
    refine (hX trivial).keep fun c hc => ?_
    unfold InRange at hc
    simp only [kWords, List.length_map, hlen] at hc
    have hc0 : (M.getMem (top + 18446744073709551496#64)).toNat ≠ 0 := by omega
    obtain ⟨-, hpl, -⟩ := hb.resolve_left hc0
    unfold Env.Live at hpl
    have hfr' := hfr.resolve_left fun h0 => hc0 (by rw [h0]; rfl)
    have ho := hoS.1
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]

end Rv64mc.Proof.Whir.SubspaceAtW
