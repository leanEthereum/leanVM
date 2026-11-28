/-
  Rv64mc.Proof.Multilinear.DotOwn

  `dot`'s second partial contract (`specOwn`), beside `Dot.spec`: the same postcondition (`Dot.Post`), from slices
  each owned by the caller (`DotOwnT.PreT`: `Env.Owned`, below `NEXT` or at or above the stack pointer, and a
  nonempty one in a window and 8-byte aligned) where `Dot.Pre` asks them allocated before (`Env.Live`). Callers
  pass slices in their frames (`verify_bus_balance::{closure#2}` steps 47, 80, 99, `verify_keccak` step 578), where
  `Dot.Pre` cannot hold. It is the total contract's precondition (`DotOwnT.specT`), so a caller's total proof
  discharges both at once; `Dot.Pre` does not imply it (`Live` says nothing of alignment).

  The proof is `Dot.ok`'s: the elements read by `DotOwnT.body_val` (through `EListAt.load_owned`) in place of
  `Dot.body_val`, and the end pointer's bound from the window (`own_bound`) in place of `live_bound`.

  ## Main definitions

  * `specOwn`

  ## Main results

  * `own_bound`, `loop`, `ok`
-/

import Rv64mc.Proof.Multilinear.Dot
import Rv64mc.Proof.Multilinear.DotOwnT

namespace Rv64mc.Proof.Multilinear.DotOwn

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Multilinear.Dot Rv64mc.Proof.Multilinear
open Rv64mc.Proof.Multilinear.Dot (acc acc_succ dotRust_acc step_limbs Inv)
open Rv64mc.Proof.Multilinear.DotOwnT (PreT)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Gen.Verifier.Multilinear.Dot (Link tmpl)

/-- **`dot`'s contract over owned slices**, function `i` of `p` with `need` bytes of stack. -/
def specOwn (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ xs ys, Holds env p i need (PreT env xs ys) (Post xs ys)

/-- A nonempty slice in a window ends below the stack window's end, with room for the end pointer. -/
theorem own_bound {env : Env} {q : Word} {n : Nat} (hn : n ≠ 0)
    (hw : n = 0 ∨ (InWin env q (16 * n) ∧ q.toNat % 8 = 0)) : q.toNat + 16 * n + 8 < 2 ^ 64 := by
  have := env.layout; have := env.heapEnd.isLt
  rcases hw with h | ⟨h | h, _⟩ <;> omega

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
    (hox : env.Owned m top (regs .x10) (Layouts.E.byteSize * xs.length))
    (hoy : env.Owned m top (regs .x12) (Layouts.E.byteSize * ys.length))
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
      ← DotOwnT.body_val hinv_14 hnx hlim hx hy hox hoy (by omega) (by omega)]
    exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro j R M hj hinv
    rv_intro hinv
    rv_sym hp with [hL] using [hmul]
    · apply ih (j + 1) _ _ (by omega)
      rv_close
      · exact step_ptr _ _
      · exact step_ptr _ _
      · rw [← DotOwnT.body_val hinv_14 hnx hlim hx hy hox hoy (by omega) (by omega)]
      · rw [← DotOwnT.body_val hinv_14 hnx hlim hx hy hox hoy (by omega) (by omega)]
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
  have hq := own_bound (by omega) hpre_15
  refine loop env p i L xs ys hp hL hnM hmul hk (by assumption) hpre_3 hpre_4 hpre_5 hpre_7 hpre_9
    (by rw [← hpre_2]; exact ⟨hpre_10, hpre_11⟩) (by rw [← hpre_2]; exact ⟨hpre_12, hpre_13⟩)
    (by simpa [hlen] using hq) hlen (xs.length - 1) 0 _ _ (by omega) ?_
  rv_close
  all_goals first
    | exact start_ptr _
    | (rw [show acc xs ys 0 = 0 from rfl, Model.limbs_zero]; rfl)

end Rv64mc.Proof.Multilinear.DotOwn
