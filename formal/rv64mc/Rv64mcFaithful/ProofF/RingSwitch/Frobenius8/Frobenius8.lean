/-
  Rv64mcFaithful.ProofF.RingSwitch.Frobenius8.Frobenius8

  **`frobenius_8` meets `Frobenius8C`** (wave T4), over any program holding its template, from the mask `0xaaaa…` in
  `env.data`. The loop (`Total.loop` on the squarings left) squares at its head: the code stops once the four
  spreads and the first limb's high word are in registers, names them by `EPowBlocks.sprU` (`total_upd`), and the
  rest of the pass gives `Model.eSquare`'s limbs (`eSquare_fst`, `eSquare_snd`).

  ## Main results

  * `loop`, `total`
-/

import Rv64mcFaithful.ProofF.RingSwitch.Frobenius8.Defs
import Rv64mcFaithful.ProofF.Shared.Lemmas.Exec
import Rv64mcFaithful.ProofF.Field.EPowBlocks
import Rv64mc.GenF.Tmpl.Verifier.RingSwitch.Frobenius8
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.RingSwitch.Frobenius8

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.ProofF.Shared LeanVM.Parameters
open Rv64mc.ProofF.Field.EPowBlocks
open Rv64mc.GenF.Verifier.RingSwitch.Frobenius8 (Link tmpl)

/-- **The loop**, from its head with `k + 1` squarings left: one square, then the head again or the return. -/
theorem loop {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) {v : E}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsTH.post env
      (fun regs _ r' _ => r' .x10 = (Model.limbs (Model.frobenius8Rust v (regs .x12).toNat)).1 ∧
        r' .x11 = (Model.limbs (Model.frobenius8Rust v (regs .x12).toNat)).2)
      (fun regs _ a => StackW env (regs .x2) (fun _ => False) a) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hst : env.1 m) (h8 : 8 * (regs .x12).toNat < 2 ^ 64) :
    ∀ k R M, LoopInv m top ret regs v k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 52, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (LoopInv m top ret regs v) fun k R M hI ih => ?_
  obtain ⟨j, hj, hI⟩ := hI
  rv_introT hI
  rv_symTH hp stop [184]
  have eH : (sprU ((Model.limbs (sq v j)).2 >>> 32 &&& 0xffffffff#64) ^^^
      sprU ((Model.limbs (sq v j)).1 >>> 32 &&& 0xffffffff#64)) &&& 0x5555555555555555#64 =
      (sprU ((Model.limbs (sq v j)).1 >>> 32 &&& 0xffffffff#64) ^^^
      sprU ((Model.limbs (sq v j)).2 >>> 32 &&& 0xffffffff#64)) &&& 0x5555555555555555#64 := by ac_rfl
  refine total_upd .x7 (v := (sprU ((Model.limbs (sq v j)).1 >>> 32 &&& 0xffffffff#64) ^^^
      sprU ((Model.limbs (sq v j)).2 >>> 32 &&& 0xffffffff#64)) &&& 0x5555555555555555#64)
    (by rv_mem; rw [← eH]; rfl) ?_
  refine total_upd .x30 (v := ((sprU ((Model.limbs (sq v j)).1 >>> 32 &&& 0xffffffff#64) ^^^
      sprU ((Model.limbs (sq v j)).2 >>> 32 &&& 0xffffffff#64)) &&& 0x5555555555555555#64) >>> 61)
    (by rv_mem; rw [← eH]; rfl) ?_
  refine total_upd .x31 (v := ((sprU ((Model.limbs (sq v j)).1 >>> 32 &&& 0xffffffff#64) ^^^
      sprU ((Model.limbs (sq v j)).2 >>> 32 &&& 0xffffffff#64)) &&& 0x5555555555555555#64) >>> 60)
    (by rv_mem; rw [← eH]; rfl) ?_
  refine total_upd .x10 (v := sprU ((Model.limbs (sq v j)).1 &&& 0xffffffff#64)) (by rv_mem; rfl) ?_
  refine total_upd .x11 (v := sprU ((Model.limbs (sq v j)).2 &&& 0xffffffff#64)) (by rv_mem; rfl) ?_
  refine total_upd .x28 (v := sprU ((Model.limbs (sq v j)).2 >>> 32 &&& 0xffffffff#64)) (by rv_mem; rfl) ?_
  rv_symTH hp
  -- the head again
  · rcases k with _ | k
    · exact absurd ((count_zero h8 (by omega)).2 (by omega)) hc
    refine ih k _ _ (by omega) ⟨j + 1, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, hI_25⟩
    all_goals rv_mem
    iterate 9 rfl
    · exact count_step h8 (by omega)
    · rw [limbs_sq_succ, eSquare_fst]
      simp only
      ac_rfl
    · rw [limbs_sq_succ, eSquare_snd]
      simp only
      ac_rfl
    all_goals rfl
  -- the return
  · exact fun a _ => by rw [hI_25]
  · exact hI_25 ▸ hst
  · rw [show Model.frobenius8Rust v (regs .x12).toNat = sq v (j + 1) by
      rw [show j + 1 = 8 * (regs .x12).toNat from (count_zero h8 (by omega)).1 hc]; rfl, limbs_sq_succ, eSquare_fst]
    simp only
    ac_rfl
  · rw [show Model.frobenius8Rust v (regs .x12).toNat = sq v (j + 1) by
      rw [show j + 1 = 8 * (regs .x12).toNat from (count_zero h8 (by omega)).1 hc]; rfl, limbs_sq_succ, eSquare_snd]
    simp only
    ac_rfl
  · rw [hI_25]

/-- **`frobenius_8` meets `Frobenius8C`**, from the mask `0xaaaa…` in `env.data`. -/
theorem total {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hd : (L.d_c8_6893a08c.addr, 0xaaaaaaaaaaaaaaaa#64) ∈ env.data) {need : Nat} :
    Frobenius8C env p i need := by
  intro v
  rw [← hL.d_c8_6893a08c] at hd
  rv_autoTH hp with [hL]
  -- `p = 0`: the value
  · exact fun a _ => rfl
  · rw [hc]; rfl
  · rw [hc]; rfl
  -- the mask's word
  · exact (hpre_9.data_ok _ hd).1
  · exact (hpre_9.data_ok _ hd).2
  refine total_upd .x16 (v := 0xaaaaaaaaaaaaaaaa#64) ?_ ?_
  · rv_mem
    rw [getMem_data hd]
    rv_staticTH
  refine loop hp hk hpre_4 hpre_7 (8 * (regs .x12).toNat - 1) _ _ ⟨0, ?_, ?_⟩
  · have : (regs .x12).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  all_goals rv_mem
  iterate 9 rfl
  · exact count_start hpre_7
  all_goals rfl

end Rv64mc.ProofF.RingSwitch.Frobenius8

/-- info: 'Rv64mc.ProofF.RingSwitch.Frobenius8.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.RingSwitch.Frobenius8.total
