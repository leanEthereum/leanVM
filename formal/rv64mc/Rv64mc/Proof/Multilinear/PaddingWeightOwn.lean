/-
  Rv64mc.Proof.Multilinear.PaddingWeightOwn

  `padding_weight`'s second partial contract (`specOwn`), beside `PaddingWeight.spec`: the same postcondition
  (`PaddingWeight.Post`), from a slice none or owned by the caller (`PaddingWeightOwnT.PreT`:
  `OwnSliceT.OwnSlice`) where `PaddingWeight.Pre` asks it allocated before (`Env.Live`). It is the total contract's
  precondition (`PaddingWeightOwnT.specT`), so a caller's total proof discharges both at once.

  The proof is `PaddingWeight.ok`'s: the coordinates read by `OwnSlice.load` in place of `EListAt.load`, and the
  slice's bound from its arguments (`SliceArgs`) in place of `live_bound`.

  ## Main definitions

  * `specOwn`

  ## Main results

  * `loop`, `ok`
-/

import Rv64mc.Proof.Multilinear.PaddingWeight
import Rv64mc.Proof.Multilinear.PaddingWeightOwnT

namespace Rv64mc.Proof.Multilinear.PaddingWeightOwn

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Multilinear.PaddingWeight
open Rv64mc.Proof.Multilinear
open Rv64mc.Proof.Multilinear.PaddingWeight (low low_succ body_val cnt_step cnt_iff Inv post_val)
open Rv64mc.Proof.Multilinear.PaddingWeightOwnT (PreT)
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)
open Rv64mc.Gen.Verifier.Multilinear.PaddingWeight (Link tmpl)

/-- **`padding_weight`'s contract over an owned slice**, function `i` of `p` with `need` bytes of stack. -/
def specOwn (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ xs, Holds env p i need (PreT env xs) (Post xs)

/-- **The loop**, from its head with `k + 1` coordinates to go. -/
theorem loop (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (xs : List E)
    (hp : p[i]? = some (tmpl L)) (hL : L.WF p) {need needM : Nat} (hnM : 96 + needM ≤ need)
    (hmul : Spec.Field.EMul.spec env p L.mul.idx needM)
    {G : State rvIsa → Prop} {n : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', Holds.post env (Post xs) (fun _ _ _ => False) ret top regs m r' m' →
      rvIsa.SafeN p sp1Ctx G n Q ⟨rest, r', m'⟩) (hal : top.toNat % 16 = 0)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hst : env.Static m)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hx : EListAt m (regs .x10) (xs.map Model.limbs)) (ho : OwnSlice env m top (regs .x10) xs.length)
    (hq : (regs .x10).toNat + 16 * xs.length < 2 ^ 64) :
    ∀ k j R M, j + k + 1 = xs.length → Inv env xs ret top regs m j R M →
      rvIsa.SafeN p sp1Ctx G n Q ⟨⟨i, 40, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat ≤ top.toNat := by omega
  intro k
  induction k with
  | zero =>
    intro j R M hj hinv
    rv_intro hinv
    have ex := OwnSlice.load (j := j) (by simpa using ho) hinv_9 hnx hlim hx (by simp; omega)
    simp only [List.getElem_map] at ex
    rv_sym hp with [hL] using [hmul]
    · exact absurd ((cnt_iff (by simp; omega) (by simp; omega)).2 (by simp; omega)) hc
    · rw [(body_val ex.1 ex.2).1, (body_val ex.1 ex.2).2, ← low_succ (by omega), show j + 1 = xs.length by omega,
        post_val]
    · rw [(body_val ex.1 ex.2).1, (body_val ex.1 ex.2).2, ← low_succ (by omega), show j + 1 = xs.length by omega,
        post_val]
  | succ k ih =>
    intro j R M hj hinv
    rv_intro hinv
    have ex := OwnSlice.load (j := j) (by simpa using ho) hinv_9 hnx hlim hx (by simp; omega)
    simp only [List.getElem_map] at ex
    rv_sym hp with [hL] using [hmul]
    · apply ih (j + 1) _ _ (by omega)
      rv_close
      · exact cnt_step j
      · exact step_ptr _ _
      · rw [(body_val ex.1 ex.2).1, ← low_succ (by omega)]
      · rw [(body_val ex.1 ex.2).2, ← low_succ (by omega)]
    all_goals exact absurd ((cnt_iff (by simp; omega) (by simp; omega)).1 hc) (by simp; omega)

/-- **`padding_weight` keeps its contract over an owned slice.** -/
theorem ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needM : Nat} (hnM : 96 + needM ≤ need) (hmul : Spec.Field.EMul.spec env p L.mul.idx needM) :
    specOwn env p i need := by
  intro xs
  rv_auto hp with [hL] using [hmul]
  all_goals have hlx := hpre_7.1
  all_goals simp only [Layouts.E.byteSize, List.length_map] at hlx
  iterate 2
    have h0 : xs.length = 0 := by simpa using (len_zero (by simp; omega)).1 hc
    rw [← post_val, h0]; rfl
  have h0 : xs.length ≠ 0 := fun h => hc ((len_zero (by simp; omega)).2 (by simpa using h))
  refine loop env p i L xs hp hL hnM hmul hk (by assumption) hpre_3 hpre_4 hpre_5 hpre_7 (hpre_2 ▸ hpre_8) hlx
    (xs.length - 1) 0 _ _ (by omega) ?_
  rv_close
  · exact start_ptr _
  · rw [show low xs (regs .x12) 0 = 1 from rfl, Model.limbs_one]; rfl
  · rw [show low xs (regs .x12) 0 = 1 from rfl, Model.limbs_one]; rfl

end Rv64mc.Proof.Multilinear.PaddingWeightOwn

/-- info: 'Rv64mc.Proof.Multilinear.PaddingWeightOwn.ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Multilinear.PaddingWeightOwn.ok
