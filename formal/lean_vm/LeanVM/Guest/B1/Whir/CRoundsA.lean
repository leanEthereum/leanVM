/-
  LeanVM.Guest.B1.Whir.CRoundsA

  The inline grind and the fold rounds as blocks at fixed values.
-/

module

import LeanVM.Guest.B1.Whir.CAtoms
public import LeanVM.Guest.B1.Whir.CLow
public import LeanVM.Guest.B1.Whir.CTail
import LeanVM.Guest.B1.Bits.GrindWin
public import LeanVM.Guest.B1.Whir.CBlk
public import Mathlib.Tactic.Continuity
import LeanVM.Guest.B1.Bits.GrindRc
import LeanVM.Guest.B1.Bits.GrindData
import LeanVM.Guest.B1.Common.Vc
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The inline grind and the fold rounds at fixed values

`gc_blk`: an inline `grind_check` whose word passes, on memories holding the window table and
agreeing with `rd0` below `2^11` (`LowAgree`), at its honest values (`gcVals` on `rd0`); its loads
read the window table on every memory holding it (`gc_loadsHold`), its windows exact (`gcInline_exact_of_vals`).

`osRounds_completeA`: the fold rounds, `plain_round` calls with `α` stored in `fold_challenges`, are
the closing rounds' template (`osRounds_eq`), so `osTailRounds_completeA` places them.
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Guest.Value LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {M : Reader → Prop} {H : CallRel → Reader → Prop} {c : OsCfg}

theorem ldT_rename (r : V → V) (s : Stmt) :
    ldT (s.rename r) = (ldT s).map (fun q ↦ (r q.1, r q.2.1, q.2.2)) := by
  cases s with
  | atom a => cases a <;> simp [Stmt.rename, Atom.rename, ldT]
  | _ => simp [Stmt.rename, ldT]

theorem renameList_ldT (r : V → V) : ∀ ss : List Stmt,
    (Stmt.renameList r ss).filterMap ldT = (ss.filterMap ldT).map (fun q ↦ (r q.1, r q.2.1, q.2.2))
  | [] => by simp [Stmt.renameList]
  | s :: ss => by
    rw [Stmt.renameList, List.filterMap_cons, List.filterMap_cons, ldT_rename, renameList_ldT r ss]
    cases ldT s <;> simp

theorem loadsHold_rename {rd : Reader} {σ : Val} (r : V → V) (ss : List Stmt) :
    LoadsHold rd σ (Stmt.renameList r ss) ↔ LoadsHold rd (σ ∘ r) ss := by
  unfold LoadsHold
  rw [renameList_ldT]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Function.comp]

theorem loadsHold_flatten {rd : Reader} {σ : Val} :
    ∀ L : List (List Stmt), LoadsHold rd σ L.flatten ↔ ∀ l ∈ L, LoadsHold rd σ l
  | [] => by simp [LoadsHold]
  | l :: L => by
    rw [List.flatten_cons, loadsHold_append, loadsHold_flatten L]
    simp

/-- **An inline `grind_check`'s loads** read the window table, at its honest values on any memory. -/
theorem gc_loadsHold {rd rd0 : Reader} {b o : ℕ} (hb : b ∈ grindBitsDeployed) {w tabs : V} {σ : Val}
    (ht : WinTabs rd (σ tabs))
    (hσ : ∀ k, 2 ≤ k → k < gcLen b → σ (.n (o + k - 2)) = gcVals rd0 b (σ w) (σ tabs) k) :
    LoadsHold rd σ (gcInlineT b o w tabs) := by
  obtain ⟨-, hT, hsum⟩ := gc_shape b hb
  have hτ : ∀ k, 2 ≤ k → k < gcLen b → (σ ∘ gcRen o w tabs) (.n k) = gcVals rd0 b (σ w) (σ tabs) k :=
    fun k h2 hk ↦ by rw [Function.comp, gcRen_own o w tabs h2]; exact hσ k h2 hk
  have hV0 : gcV b (σ w) 0 < 2 ^ 11 :=
    lt_of_lt_of_le (gcV_zero_lt hsum _) (Nat.pow_le_pow_right (by decide) hT)
  have e1 : (σ ∘ gcRen o w tabs) (.n 1) = σ tabs := rfl
  rw [gcInlineT, loadsHold_rename, gcPre, loadsHold_append, loadsHold_append, loadsHold_flatten]
  refine ⟨⟨?_, fun l hl ↦ ?_⟩, ?_⟩
  · have e : (gcHead b).filterMap ldT = [(.n (gcW b + 8), .n (gcW b + 7), 0)] := rfl
    intro q hq
    rw [e, List.mem_singleton] at hq
    subst hq
    show LoadHolds rd ((σ ∘ gcRen o w tabs) (.n (gcW b + 7))) 0 ((σ ∘ gcRen o w tabs) (.n (gcW b + 8)))
    have e7 : gcVals rd0 b (σ w) (σ tabs) (gcW b + 7) = σ tabs * gen ^ gcV b (σ w) 0 := gv_top_ptr
    have e8 : gcVals rd0 b (σ w) (σ tabs) (gcW b + 8) = eOfNat (gcV b (σ w) 0) := by
      rw [show gcW b + 8 = gcW b + 9 * 0 + 8 by ring]; exact gv_acc (i := 0) (by omega)
    rw [hτ _ (by omega) (by unfold gcLen; omega), hτ _ (by omega) (by unfold gcLen; omega), e7, e8]
    exact winTab_load ht hV0
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
    have hi' := List.mem_range.mp hi
    have e : (gcIterAt (gcW b) (i + 1)).filterMap ldT =
        [(.n (gcW b + 9 * (i + 1) + 7), .n (gcW b + 9 * (i + 1) + 6), 0)] := rfl
    intro q hq
    rw [e, List.mem_singleton] at hq
    subst hq
    show LoadHolds rd ((σ ∘ gcRen o w tabs) (.n (gcW b + 9 * (i + 1) + 6))) 0
      ((σ ∘ gcRen o w tabs) (.n (gcW b + 9 * (i + 1) + 7)))
    rw [hτ _ (by omega) (by unfold gcLen; omega), hτ _ (by omega) (by unfold gcLen; omega),
      gv_iter (by omega) (by omega) (by omega), gv_iter (by omega) (by omega) (by omega)]
    exact winTab_load ht (Nat.mod_lt _ (by positivity))
  · have e : (gcTailPre b).filterMap ldT = [] := rfl
    intro q hq
    rw [e] at hq
    exact absurd hq List.not_mem_nil

/-- **An inline `grind_check`**, its word at `wi` passing, at its honest values on `rd0`, its loads
in the window table. -/
theorem gc_blk {σ : Val} {b o wi ti : ℕ} (rd0 : Reader) (hl0 : LowDef 11 rd0)
    (hb : b ∈ grindBitsDeployed) (hwo : wi < o) (hto : ti < o)
    (hwk : IsInK (σ (.n wi))) (hlow : ((σ (.n wi)).limb 0).lane.toNat % 2 ^ b = 0)
    (hag0 : ∀ C rd, H C rd → LowAgree rd rd0)
    (htM : ∀ C rd, HM M H C rd → WinTabs rd (σ (.n ti))) :
    BlkA M H σ o (o + (gcLen b - 2)) (gcInlineT b o (.n wi) (.n ti)) (fun _ ↦ True) := by
  refine BlkA.mk (fun i ↦ gcVals rd0 b (σ (.n wi)) (σ (.n ti)) (i + 2 - o))
    (fun C rd hH' σ' ha hr ↦ ⟨?_, trivial⟩) (fun C rd hH' σ' ha hr rd' hm ↦ ?_) fun σ' ha hr ↦ ?_
  · have ht := htM C rd (.inl hH')
    have hag := hag0 C rd hH'
    have ew : σ' (.n wi) = σ (.n wi) := ha _ hwo
    have et : σ' (.n ti) = σ (.n ti) := ha _ hto
    have hh := gcInline_complete_of (C := C) (rd := rd) (gcRc_of_lowDef (le_refl 11) (hag.lowDef hl0)) hb
      (o := o) (w := .n wi) (tabs := .n ti) (σ := σ') (by rw [et]; exact ht) (by rw [ew]; exact hwk) (by rw [ew]; exact hlow)
      (fun k hk2 hk ↦ by
        rw [hr _ (by omega) (by omega), ew, et, gcVals_agree hag hb]
        dsimp only
        rw [show o + k - 2 + 2 - o = k by omega])
      trivial (kret := fun _ ↦ True)
    exact ((holdsList_flat _ (gcInlineT_flat b o _ _) True (fun _ ↦ True)).mp hh).1
  · have ew : σ' (.n wi) = σ (.n wi) := ha _ hwo
    have et : σ' (.n ti) = σ (.n ti) := ha _ hto
    exact gc_loadsHold (rd0 := rd0) hb (by rw [et]; exact htM _ rd' (.inr ⟨hm, rfl, C, rd, hH'⟩))
      fun k hk2 hk ↦ by
        rw [hr _ (by omega) (by omega), ew, et]
        dsimp only
        rw [show o + k - 2 + 2 - o = k by omega]
  · have ew : σ' (.n wi) = σ (.n wi) := ha _ hwo
    have et : σ' (.n ti) = σ (.n ti) := ha _ hto
    intro s hs
    obtain ⟨a, rfl, hx⟩ := gcInline_exact_of_vals (rd0 := rd0) (σ := σ') hb (fun k hk2 hk ↦ by
      rw [hr _ (by omega) (by omega), ew, et]
      dsimp only
      rw [show o + k - 2 + 2 - o = k by omega]) s hs
    exact fun _ ↦ hx

/-! ## The fold rounds -/

theorem osRounds_k (i n : ℕ) (st : OsSt) : st.k ≤ (osRounds c i n st).2.k := by
  rw [osRounds_eq]; exact osTailRounds_k _ _ _ _

theorem osRounds_sf (i n : ℕ) (st : OsSt) (h : st.Sf c) : (osRounds c i n st).2.Sf c := by
  rw [osRounds_eq]; exact osTailRounds_sf _ _ _ _ h

/-- **The fold rounds, honestly**: the closing rounds' template into `fold_challenges` (`osRounds_eq`),
from the sponge holding the state `S`, its pointer value `a0`, the rounds' output runs at `ts`. -/
theorem osRounds_completeA (pairs : List (E × E)) (i : ℕ) (st : OsSt) (σ : Val) (S : KeccakState) (a0 : E)
    (ts : List E) (hsf : st.Sf c) (hok : ∀ C rd, HM M H C rd → st.Ok c σ)
    (hS : ∀ C rd, HM M H C rd → st.run = true → RunOf σ (osRun st.sp 13) S)
    (ha0 : ∀ C rd, HM M H C rd → if st.run then RunHeld rd a0 S else a0 = σ (.n st.sp))
    (hT : ∀ C rd, HM M H C rd → TailC C rd (σ (.n (osFch c))) i pairs S a0 (σ (.n st.claim)) (st.cur σ) ts) :
    BlkA M H σ st.k (osRounds c i pairs.length st).2.k (osRounds c i pairs.length st).1
      (fun σ' ↦ OsStep c σ σ' st (osRounds c i pairs.length st).2 ∧
        σ' (.n (osRounds c i pairs.length st).2.claim) = (tailRun pairs S (σ (.n st.claim))).2.1 ∧
        (osRounds c i pairs.length st).2.cur σ' = st.cur σ * gen ^ (2 * pairs.length) ∧
        cvOf (osRounds c i pairs.length st).1 σ' = tailCV pairs S a0 (σ (.n st.claim)) (st.cur σ) ts ∧
        (pairs ≠ [] → σ' (.n (osRounds c i pairs.length st).2.sp) = ts.getD (pairs.length - 1) 0 ∧
          (osRounds c i pairs.length st).2.run = false)) := by
  rw [osRounds_eq]
  exact osTailRounds_completeA pairs i st σ S a0 ts hsf hok (by have := hsf.kB; show osB c + 16 < st.k; omega)
    hS ha0 hT

end
end LeanVM.Guest.B1.Whir
