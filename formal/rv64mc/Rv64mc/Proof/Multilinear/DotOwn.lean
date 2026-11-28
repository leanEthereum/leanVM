/-
  Rv64mc.Proof.Multilinear.DotOwn

  `dot`'s second partial contract (`specOwn`), beside `Dot.spec`: the same postcondition (`Dot.Post`), from slices
  each none or owned by the caller (`PreOwn`, by `OwnSliceT.OwnSlice`: `Env.Owned`, below `NEXT` or at or above the
  stack pointer, in a window and 8-byte aligned) where `Dot.Pre` asks them allocated before (`Env.Live`). Callers
  pass slices in their frames (`verify_bus_balance::{closure#2}` steps 47, 80, 99, `verify_keccak` step 578), where
  `Dot.Pre` cannot hold, and possibly empty vectors whose pointer their callees' contracts do not state. The total
  contract's precondition `DotOwnT.PreT` implies `PreOwn` (`preOwn_of_preT`), so a caller's total proof discharges
  both. `Dot.Pre` does not imply it (`Live` says nothing of alignment).

  The proof is `Dot.ok`'s: the elements read by `OwnSlice.load` in place of `EListAt.load`, the end pointer's bound
  from the window (`OwnSlice.end_lt`) in place of `live_bound`.

  ## Main definitions

  * `PreOwn`, `specOwn`

  ## Main results

  * `preOwn_of_preT`, `body_val`, `loop`, `ok`
-/

import Rv64mc.Proof.Multilinear.Dot
import Rv64mc.Proof.Multilinear.OwnSliceT

namespace Rv64mc.Proof.Multilinear.DotOwn

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Multilinear.Dot Rv64mc.Proof.Multilinear
open Rv64mc.Proof.Multilinear.Dot (acc acc_succ dotRust_acc step_limbs Inv)
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)
open Rv64mc.Gen.Verifier.Multilinear.Dot (Link tmpl)

/-- The precondition: the slices' elements, each slice none or owned by the caller, in a window and aligned. -/
def PreOwn (env : Env) (xs ys : List E) (regs : Reg → Word) (m : MachineState) : Prop :=
  SliceArgs EListAt m (regs .x10) (regs .x11) (xs.map Model.limbs) ∧
    SliceArgs EListAt m (regs .x12) (regs .x13) (ys.map Model.limbs) ∧
    OwnSlice env m (regs .x2) (regs .x10) xs.length ∧ OwnSlice env m (regs .x2) (regs .x12) ys.length

/-- **`dot`'s contract over owned slices**, function `i` of `p` with `need` bytes of stack. -/
def specOwn (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ xs ys, Holds env p i need (PreOwn env xs ys) (Post xs ys)

/-- The total contract's precondition gives `PreOwn`. -/
theorem preOwn_of_preT {env : Env} {xs ys : List E} {regs : Reg → Word} {m : MachineState}
    (h : DotOwnT.PreT env xs ys regs m) : PreOwn env xs ys regs m :=
  ⟨h.1, h.2.1, h.2.2.2.2.1.imp_right fun hw => ⟨by simpa using h.2.2.1, hw⟩,
    h.2.2.2.2.2.imp_right fun hw => ⟨by simpa using h.2.2.2.1, hw⟩⟩

/-- What one pass computes, from the elements the loop loads through the frame, the slices `OwnSlice`. -/
theorem body_val {env : Env} {top : Word} {m M : MachineState} {xs ys : List E} {regs : Reg → Word} {j : Nat}
    (hf : env.Frame top Tactic.F m M) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hlim : env.stackLimit.toNat ≤ top.toNat)
    (hx : EListAt m (regs .x10) (xs.map Model.limbs)) (hy : EListAt m (regs .x12) (ys.map Model.limbs))
    (hox : OwnSlice env m top (regs .x10) xs.length) (hoy : OwnSlice env m top (regs .x12) ys.length)
    (hjx : j < xs.length) (hjy : j < ys.length) :
    ((Model.eMul (M.getMem (regs .x10 + BitVec.ofNat 64 (16 * j)),
          M.getMem (regs .x10 + BitVec.ofNat 64 (16 * j) + 8#64))
        (M.getMem (regs .x12 + BitVec.ofNat 64 (16 * j)), M.getMem (regs .x12 + BitVec.ofNat 64 (16 * j) + 8#64))).1 ^^^
        (Model.limbs (acc xs ys j)).1,
      (Model.eMul (M.getMem (regs .x10 + BitVec.ofNat 64 (16 * j)),
          M.getMem (regs .x10 + BitVec.ofNat 64 (16 * j) + 8#64))
        (M.getMem (regs .x12 + BitVec.ofNat 64 (16 * j)), M.getMem (regs .x12 + BitVec.ofNat 64 (16 * j) + 8#64))).2 ^^^
        (Model.limbs (acc xs ys j)).2) =
      Model.limbs (acc xs ys (j + 1)) := by
  have ex := OwnSlice.load (j := j) (by simpa using hox) hf hnx hlim hx (by simpa using hjx)
  have ey := OwnSlice.load (j := j) (by simpa using hoy) hf hnx hlim hy (by simpa using hjy)
  simp only [List.getElem_map] at ex ey
  rw [ex.1, ex.2, ey.1, ey.2, acc_succ hjx hjy, step_limbs]

/-- **The loop**, from its head with `k + 1` elements to go. -/
theorem loop (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (xs ys : List E)
    (hp : p[i]? = some (tmpl L)) (hL : L.WF p) {need needM : Nat} (hnM : 64 + needM ≤ need)
    (hmul : Spec.Field.EMul.spec env p L.mul.idx needM)
    {G : State rvIsa → Prop} {n : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', Holds.post env (Post xs ys) (fun _ _ _ => False) ret top regs m r' m' →
      rvIsa.SafeN p sp1Ctx G n Q ⟨rest, r', m'⟩) (hal : top.toNat % 16 = 0)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hst : env.Static m)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hx : EListAt m (regs .x10) (xs.map Model.limbs)) (hy : EListAt m (regs .x12) (ys.map Model.limbs))
    (hox : OwnSlice env m top (regs .x10) xs.length) (hoy : OwnSlice env m top (regs .x12) ys.length)
    (hq : (regs .x12).toNat + 16 * (List.map Model.limbs xs).length + 8 < 2 ^ 64) (hlen : xs.length = ys.length) :
    ∀ k j R M, j + k + 1 = xs.length → Inv env xs ys ret top regs m j R M →
      rvIsa.SafeN p sp1Ctx G n Q ⟨⟨i, 30, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat ≤ top.toNat := by omega
  intro k
  induction k with
  | zero =>
    intro j R M hj hinv
    rv_intro hinv
    rv_sym hp with [hL] using [hmul]
    · exact absurd ((end_iff hq (by simp; omega)).2 (by simp; omega)) hc
    intro v hv
    rw [dotRust_acc hlen, Option.some.injEq] at hv
    subst hv
    rw [show xs.length = j + 1 by omega,
      ← body_val hinv_14 hnx hlim hx hy hox hoy (by omega) (by omega)]
    exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro j R M hj hinv
    rv_intro hinv
    rv_sym hp with [hL] using [hmul]
    · apply ih (j + 1) _ _ (by omega)
      rv_close
      · exact step_ptr _ _
      · exact step_ptr _ _
      · rw [← body_val hinv_14 hnx hlim hx hy hox hoy (by omega) (by omega)]
      · rw [← body_val hinv_14 hnx hlim hx hy hox hoy (by omega) (by omega)]
    exact absurd ((end_iff hq (by simp; omega)).1 hc) (by simp; omega)

/-- **`dot` keeps its contract over owned slices.** -/
theorem ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needM needF : Nat} (hnM : 64 + needM ≤ need) (hnF : 64 + needF ≤ need)
    (hmul : Spec.Field.EMul.spec env p L.mul.idx needM)
    (hfail : Spec.Runtime.NoReturn env p L.assertFailedUsizeUsize.idx needF) : specOwn env p i need := by
  intro xs ys
  rv_auto hp with [hL] using [hmul, hfail]
  all_goals have hlx : (regs .x10).toNat + 16 * xs.length < 2 ^ 64 := by simpa using hpre_7.1
  all_goals have hly : (regs .x12).toNat + 16 * ys.length < 2 ^ 64 := by simpa using hpre_9.1
  all_goals have hlen : xs.length = ys.length := by simpa using len_eq (by simp; omega) (by simp; omega) hc_1
  · intro v hv
    rw [dotRust_acc hlen, Option.some.injEq] at hv
    subst hv
    have h0 : xs.length = 0 := by simpa using (len_zero (by simp; omega)).1 hc
    simp [acc, h0, Model.limbs_zero, Model.eZero]
  have h0 : xs.length ≠ 0 := fun h => hc ((len_zero (by simp; omega)).2 (by simpa using h))
  have hq := OwnSlice.end_lt hpre_11 (by omega)
  refine loop env p i L xs ys hp hL hnM hmul hk (by assumption) hpre_3 hpre_4 hpre_5 hpre_7 hpre_9
    (hpre_2 ▸ hpre_10) (hpre_2 ▸ hpre_11) (by simpa [hlen] using hq) hlen (xs.length - 1) 0 _ _ (by omega) ?_
  rv_close
  all_goals first
    | exact start_ptr _
    | (rw [show acc xs ys 0 = 0 from rfl, Model.limbs_zero]; rfl)

end Rv64mc.Proof.Multilinear.DotOwn
