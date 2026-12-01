/-
  Rv64mc.Proof.Multilinear.IndexMleOwn

  `index_mle`'s second partial contract (`specOwn`), beside `IndexMle.spec`: the same postcondition
  (`IndexMle.Post`), from a slice none or owned by the caller (`IndexMleOwnT.PreT`: `OwnSliceT.OwnSlice`) where
  `IndexMle.Pre` asks it allocated before (`Env.Live`). It is the total contract's precondition
  (`IndexMleOwnT.specT`), so a caller's total proof discharges both at once.

  The proof is `IndexMle.ok`'s: the coordinates read by `OwnSlice.load` in place of `EListAt.load`, and the slice's
  bound from its arguments (`SliceArgs`) in place of `live_bound`.

  ## Main definitions

  * `specOwn`

  ## Main results

  * `loop`, `ok`
-/

import Rv64mc.Proof.Multilinear.IndexMle
import Rv64mc.Proof.Multilinear.IndexMleOwnT

namespace Rv64mc.Proof.Multilinear.IndexMleOwn

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Multilinear.IndexMle Rv64mc.Proof.Multilinear
open Rv64mc.Proof.Multilinear.IndexMle (st st_succ indexMleRust_st body_res body_g Inv)
open Rv64mc.Proof.Multilinear.IndexMleOwnT (PreT)
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)
open Rv64mc.Gen.Verifier.Multilinear.IndexMle (Link tmpl)

/-- **`index_mle`'s contract over an owned slice**, function `i` of `p` with `need` bytes of stack. -/
def specOwn (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ xs, Holds env p i need (PreT env xs) (Post xs)

/-- **The loop**, from its head with `k + 1` coordinates to go. -/
theorem loop (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (xs : List E)
    (hp : p[i]? = some (tmpl L)) (hL : L.WF p) {need needM needS : Nat} (hnM : 64 + needM ≤ need)
    (hnS : 64 + needS ≤ need) (hmul : Spec.Field.EMul.spec env p L.mul.idx needM)
    (hsq : Spec.Field.ESquare.spec env p L.square.idx needS)
    {G : State rvIsa → Prop} {n : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', Holds.post env (Post xs) (fun _ _ _ => False) ret top regs m r' m' →
      rvIsa.SafeN p sp1Ctx G n Q ⟨rest, r', m'⟩) (hal : top.toNat % 16 = 0)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hst : env.Static m)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hx : EListAt m (regs .x10) (xs.map Model.limbs)) (ho : OwnSlice env m top (regs .x10) xs.length)
    (hq : (regs .x10).toNat + 16 * (List.map Model.limbs xs).length < 2 ^ 64) :
    ∀ k j R M, j + k + 1 = xs.length → Inv env xs ret top regs m j R M →
      rvIsa.SafeN p sp1Ctx G n Q ⟨⟨i, 32, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat ≤ top.toNat := by omega
  intro k
  induction k with
  | zero =>
    intro j R M hj hinv
    have hjl : j < xs.length := by omega
    rv_intro hinv
    rv_sym hp with [hL] using [hmul, hsq]
    · exact absurd ((end_iff0 hq (by simp; omega)).2 (by simp; omega)) hc
    all_goals have ex := OwnSlice.load (j := j) (by simpa using ho) hinv_14 hnx hlim hx (by simpa using hjl)
    all_goals simp only [List.getElem_map] at ex
    all_goals have hs := st_succ (xs := xs) (j := j) (by omega)
    all_goals rw [show j + 1 = xs.length by omega] at hs
    · rw [body_res _ ex.1 ex.2, indexMleRust_st, hs]
    · rw [body_res _ ex.1 ex.2, indexMleRust_st, hs]
  | succ k ih =>
    intro j R M hj hinv
    rv_intro hinv
    rv_sym hp with [hL] using [hmul, hsq]
    · have ex := OwnSlice.load (j := j) (by simpa using ho) hinv_14 hnx hlim hx
        (by simpa using (by omega : j < xs.length))
      simp only [List.getElem_map] at ex
      apply ih (j + 1) _ _ (by omega)
      rv_close
      · exact step_ptr0 _ _
      · rw [body_res _ ex.1 ex.2, st_succ (by omega)]
      · rw [body_res _ ex.1 ex.2, st_succ (by omega)]
      · rw [body_g _ xs[j], st_succ (by omega)]
      · rw [body_g _ xs[j], st_succ (by omega)]
    all_goals exact absurd ((end_iff0 hq (by simp; omega)).1 hc) (by simp; omega)

/-- **`index_mle` keeps its contract over an owned slice.** -/
theorem ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needM needS : Nat} (hnM : 64 + needM ≤ need) (hnS : 64 + needS ≤ need)
    (hmul : Spec.Field.EMul.spec env p L.mul.idx needM) (hsq : Spec.Field.ESquare.spec env p L.square.idx needS) :
    specOwn env p i need := by
  intro xs
  rv_auto hp with [hL] using [hmul, hsq]
  all_goals have hlx := hpre_7.1
  all_goals simp only [Layouts.E.byteSize, List.length_map] at hlx
  iterate 2
    have h0 : xs.length = 0 := by simpa using (len_zero (by simp; omega)).1 hc
    rw [List.length_eq_zero_iff.1 h0]; rfl
  have h0 : xs.length ≠ 0 := fun h => hc ((len_zero (by simp; omega)).2 (by simpa using h))
  refine loop env p i L xs hp hL hnM hnS hmul hsq hk (by assumption) hpre_3 hpre_4 hpre_5 hpre_7 (hpre_2 ▸ hpre_8)
    (by simpa using hlx) (xs.length - 1) 0 _ _ (by omega) ?_
  rv_close
  · exact start_ptr0 _
  · rw [show st xs 0 = (1, LeanVM.Protocol.Verifier.gen) from rfl, Model.limbs_one]; rfl
  · rw [show st xs 0 = (1, LeanVM.Protocol.Verifier.gen) from rfl, Model.limbs_one]; rfl
  · rw [show st xs 0 = (1, LeanVM.Protocol.Verifier.gen) from rfl, Model.limbs_gen]; rfl
  · rw [show st xs 0 = (1, LeanVM.Protocol.Verifier.gen) from rfl, Model.limbs_gen]; rfl

end Rv64mc.Proof.Multilinear.IndexMleOwn

/-- info: 'Rv64mc.Proof.Multilinear.IndexMleOwn.ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Multilinear.IndexMleOwn.ok
