/-
  Rv64mc.Proof.Whir.RingPsiOwn

  `ring_psi`'s second partial contract (`specOwn`), beside `RingPsi.spec`: the same postcondition (`RingPsi.Post`),
  from `g` none or owned by the caller (`RingPsiOwnT.PreT`: `OwnSliceT.OwnSlice`) where `RingPsi.Pre` asks it
  allocated before (`Env.Live`). It is the total contract's precondition (`RingPsiOwnT.specT`), so a caller's total
  proof discharges both at once.

  The proof is `RingPsi.ok`'s: the elements read by `RingPsiOwnT.body_psi` (through `OwnSlice.load`) in place of
  `RingPsi.body_psi`, and the slice's bound from its arguments (`SliceArgs`) in place of `live_bound`.

  ## Main definitions

  * `specOwn`

  ## Main results

  * `loop`, `ok`
-/

import Rv64mc.Proof.Whir.RingPsi
import Rv64mc.Proof.Whir.RingPsiOwnT

namespace Rv64mc.Proof.Whir.RingPsiOwn

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Whir.RingPsi Rv64mc.Proof.Whir
open Rv64mc.Proof.Whir.RingPsi (acc acc_succ ringPsiRust_acc power_limbs Inv)
open Rv64mc.Proof.Whir.RingPsiOwnT (PreT)
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)
open Rv64mc.Gen.Verifier.RingSwitch.RingPsi (Link tmpl)

/-- **`ring_psi`'s contract over an owned `g`**, function `i` of `p` with `need` bytes of stack. -/
def specOwn (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ v gs, Holds env p i need (PreT env v gs) (Post v gs)

/-- **The loop**, from its head with `k + 1` elements to go. -/
theorem loop (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (v : E) (gs : List E)
    (hp : p[i]? = some (tmpl L)) (hL : L.WF p) {need needM needS : Nat} (hnM : 64 + needM ≤ need)
    (hnS : 64 + needS ≤ need) (hmul : Spec.Field.EMul.spec env p L.mul.idx needM)
    (hsq : Spec.Field.ESquare.spec env p L.square.idx needS)
    {G : State rvIsa → Prop} {n : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', Holds.post env (Post v gs) (fun _ _ _ => False) ret top regs m r' m' →
      rvIsa.SafeN p sp1Ctx G n Q ⟨rest, r', m'⟩) (hal : top.toNat % 16 = 0)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hst : env.Static m)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hg : EListAt m (regs .x12) (gs.map Model.limbs))
    (ho : OwnSlice env m top (regs .x12) gs.length)
    (hq : (regs .x12).toNat + 16 * (List.map Model.limbs gs).length < 2 ^ 64) :
    ∀ k j R M, j + k + 1 = gs.length → Inv env v gs ret top regs m j R M →
      rvIsa.SafeN p sp1Ctx G n Q ⟨⟨i, 32, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat ≤ top.toNat := by omega
  intro k
  induction k with
  | zero =>
    intro j R M hj hinv
    rv_intro hinv
    rv_sym hp with [hL] using [hmul, hsq]
    · exact absurd ((end_iff hq (by simp; omega)).2 (by simp; omega)) hc
    all_goals rw [ringPsiRust_acc, show gs.length = j + 1 by omega,
      ← RingPsiOwnT.body_psi hinv_14 hnx hlim hg ho (by omega)]
  | succ k ih =>
    intro j R M hj hinv
    rv_intro hinv
    rv_sym hp with [hL] using [hmul, hsq]
    · apply ih (j + 1) _ _ (by omega)
      rv_close
      · exact ptr_step _ _
      · rw [← RingPsiOwnT.body_psi hinv_14 hnx hlim hg ho (by omega)]
      · rw [← RingPsiOwnT.body_psi hinv_14 hnx hlim hg ho (by omega)]
      · rw [acc_succ (by omega), RingPsi.step, power_limbs]
      · rw [acc_succ (by omega), RingPsi.step, power_limbs]
    all_goals exact absurd ((end_iff hq (by simp; omega)).1 hc) (by simp; omega)

/-- **`ring_psi` keeps its contract over an owned slice.** -/
theorem ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needM needS : Nat} (hnM : 64 + needM ≤ need) (hnS : 64 + needS ≤ need)
    (hmul : Spec.Field.EMul.spec env p L.mul.idx needM)
    (hsq : Spec.Field.ESquare.spec env p L.square.idx needS) : specOwn env p i need := by
  intro v gs
  rv_auto hp with [hL] using [hmul, hsq]
  all_goals have hb := hpre_9.1
  all_goals simp only [Layouts.E.byteSize, List.length_map] at hb
  iterate 2
    have h0 : gs.length = 0 := by simpa using (len_zero (by simp; omega)).1 hc
    rw [List.length_eq_zero_iff.1 h0]; rfl
  have h0 : gs.length ≠ 0 := fun h => hc ((len_zero (by simp; omega)).2 (by simpa using h))
  refine loop env p i L v gs hp hL hnM hnS hmul hsq hk (by assumption) hpre_3 hpre_4 hpre_5 hpre_9
    (hpre_2 ▸ hpre_10) (by simpa using hb) (gs.length - 1) 0 _ _ (by omega) ?_
  rv_close
  · exact ptr_start _
  all_goals rfl

end Rv64mc.Proof.Whir.RingPsiOwn

/-- info: 'Rv64mc.Proof.Whir.RingPsiOwn.ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Whir.RingPsiOwn.ok
