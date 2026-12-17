/-
  LeanVM.Guest.B1.Whir.LevelB

  A level's final polynomial, queries and glue (`osHsFinal`, `osQueries`, `osGlue`), soundly,
  block by block.
-/

module

public import LeanVM.Guest.B1.Whir.RateCfg
public import LeanVM.Guest.B1.Whir.Calls
import LeanVM.Guest.B1.Whir.Commit
import Mathlib.Logic.Equiv.PartialEquiv

/-!
# A level's final polynomial, queries and glue

* `osHsCoefs_val`: each coefficient read from `src` and stored at `dst` times its normalizer
  `word (sc c) 0`; `osHsFinal_sound`: the final polynomial (from `final_msg` into a fresh `hs`).
* `osQueries_sound`: the dispatch on the rate into `level_queries` on `λ` (`0` at the final
  level), the level's alphas, the final polynomial (`0` at a non-final level), the queries' cells,
  `zeros` and the window table; its returned root's cells those in `level_roots`.
* `osGlue_sound`: the claim plus `λ·y0`, `λ` into `ood_scalars`, `λ²·λ^n` into `level_scales`,
  `1/(λ + is_zero(λ))` into `level_lam_invs`.
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Guest.Value LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val} {c : OsCfg}

/-! ## The final polynomial -/

/-- **The scaled coefficients** (`osHsCoefs`): coefficient `c` read from `src·g^c` and stored at
`dst·g^c` times its normalizer `word (sc c) 0`. -/
theorem osHsCoefs_val (src dst : ℕ) (sc : ℕ → ℕ) :
    ∀ (n i k : ℕ), AllOk C rd σ (osHsCoefs src dst sc n i k).1 →
      ∀ c, i ≤ c → c < i + n → ∃ v, LoadHolds rd (σ (.n src)) c v ∧
        LoadHolds rd (σ (.n dst)) c (v * word (sc c) 0)
  | 0, _, _, _, c, h1, h2 => absurd h2 (by omega)
  | n + 1, i, k, hok, c, h1, h2 => by
    simp only [osHsCoefs, allOk_append] at hok
    rcases Nat.eq_or_lt_of_le h1 with e | hlt
    · subst e
      have h0 := hok.1
      unfold osHsCoef at h0
      by_cases h : sc i = 1
      · simp only [h, ↓reduceIte, allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_load,
          osLd] at h0
        exact ⟨_, h0.1, by rw [h, word_one, mul_one]; exact h0.2⟩
      · simp only [h, ↓reduceIte, allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_load,
          holds_const, holds_mul, osLd, osCst, osMul] at h0
        obtain ⟨l, cs, m, st⟩ := h0
        exact ⟨_, l, by rw [m, cs] at st; exact st⟩
    · exact osHsCoefs_val src dst sc n (i + 1) _ hok.2 c (by omega) (by omega)

/-- **The final polynomial, normalized**: coefficient `c` read from `final_msg`, stored in a fresh
`hs` times its normalizer. -/
theorem osHsFinal_sound {c : OsCfg} {lv : OsLv} {st : OsSt}
    (hok : AllOk C rd σ (osHsFinal c lv st).1) :
    (∀ i < c.yrLen, ∃ v, LoadHolds rd (σ (.n (osFmsg c))) i v ∧
      LoadHolds rd (σ (.n (osHsFinal c lv st).2.hs)) i
        (v * word (hsScale lv.vanish c.yrLog i 1) 0)) ∧
      (osHsFinal c lv st).2 = { st with
        k := (osHsFinal c lv st).2.k
        hs := (osHsFinal c lv st).2.hs } := by
  unfold osHsFinal at hok ⊢
  simp only [allOk_append] at hok
  exact ⟨fun i hi ↦ osHsCoefs_val _ _ _ _ _ _ hok.2 i (Nat.zero_le _) (by omega), rfl⟩

/-! ## The glue -/

/-- **A non-final level's claim glued**: the out-of-domain claim's share; the batch's scale and
`1/(λ + is_zero(λ))` stored for the residual pass. -/
theorem osGlue_sound {lvl : ℕ} {st : OsSt} (hok : AllOk C rd σ (osGlue c lvl st).1) :
    σ (.n (osGlue c lvl st).2.claim) = σ (.n st.claim) + σ (.n st.lam) * σ (.n (st.ys.getD 0 0)) ∧
      LoadHolds rd (σ (.n (osOodSc c))) (lvl + 1) (σ (.n st.lam)) ∧
      LoadHolds rd (σ (.n (osBetas c))) lvl (σ (.n st.lam) ^ 2 * σ (.n st.lamPow)) ∧
      LoadHolds rd (σ (.n (osMus c))) lvl (σ (.n st.lamInv)) ∧
      (osGlue c lvl st).2 = { st with
        k := (osGlue c lvl st).2.k
        claim := (osGlue c lvl st).2.claim } := by
  unfold osGlue at hok ⊢
  simp only [allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_load, holds_mul, holds_add, osLd,
    osMul, osAdd] at hok
  obtain ⟨l0, m0, a1, m2, m3, l6, l7⟩ := hok
  refine ⟨?_, l0, ?_, l7, rfl⟩
  · rw [a1, m0]
  · rw [m3, m2, ← sq] at l6; exact l6

/-! ## The queries -/

/-- The `level_queries` call's arguments: `λ` (`0` at the final level), the level's alphas, the
final polynomial normalized (`0` at a non-final level), the level's queries' cells, `zeros`, the
window table. -/
def osQArgs (σ : Val) (c : OsCfg) (lvl : ℕ) (lv : OsLv) (st : OsSt) : List E :=
  [if lvl = c.yrLevel then 0 else σ (.n st.lam), σ (.n (osFch c)) * gen ^ lv.foldsOff,
    if lvl = c.yrLevel then σ (.n st.hs) else 0,
    σ (.n (osQpos c)) * gen ^ lv.posOff, σ (.n (osZeros c)), σ (.n osTabs)]

/-- **The level's queries**: the dispatch on the rate into `level_queries` on its arguments,
the root it returns that in `level_roots`. -/
theorem osQueries_sound {c : OsCfg} {lvl : ℕ} {lv : OsLv} {st : OsSt} (hr : LvRate σ c lvl lv)
    (hm : MatsOk σ st.mats) (hf : lv.foldsOff < u128Bound) (hlp : σ (.n st.lp) = σ (.n (osQpos c)) * gen ^ lv.posOff)
    (hok : AllOk C rd σ (osQueries c lvl lv st).1) :
    (osQCallOf c lvl lv st).1.map σ = osQArgs σ c lvl lv st ∧
      C (osQueriesName c lvl lv) (osQArgs σ c lvl lv st) ((osQCallOf c lvl lv st).2.map σ) ∧
      (∃ r0 r1 : E, (osQCallOf c lvl lv st).2.map σ =
          [r0, r1, σ (.n (osQueries c lvl lv st).2.lamPow)] ∧
        LoadHolds rd (σ (.n (osRoots c))) (2 * lvl) r0 ∧ LoadHolds rd (σ (.n (osRoots c))) (2 * lvl + 1) r1) ∧
      MatsOk σ (osQueries c lvl lv st).2.mats ∧
      (osQueries c lvl lv st).2 = { st with
        k := (osQueries c lvl lv st).2.k
        mats := (osQueries c lvl lv st).2.mats
        lamPow := (osQueries c lvl lv st).2.lamPow } := by
  unfold osQueries at hok ⊢
  unfold osQCallOf
  simp only [allOk_append] at hok
  obtain ⟨hli, hcf, hhp, hrest⟩ := hok
  simp only [allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_load, osLd] at hrest
  obtain ⟨hd, l0, l1⟩ := hrest
  have hC := dispatch_rate hr (osQueriesName c lvl) hd
  by_cases hfin : lvl = c.yrLevel
  · subst hfin
    simp only [↓reduceIte] at hcf hhp hli hC l0 l1 ⊢
    simp only [allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_const, osCst] at hli
    obtain ⟨ecf, hm3⟩ := osMatS_val' hcf hm hf
    refine (fun ha ↦ ⟨ha, ha ▸ hC, ⟨_, _, ?_, l0, l1⟩, hm3, rfl⟩) ?_
    · simp only [List.map_cons, List.map_nil, osQArgs, ↓reduceIte]
      rw [hli, ecf, hlp, word_zero]
    · simp [osRun, List.range_succ]
  · simp only [hfin, ↓reduceIte] at hcf hhp hli hC l0 l1 ⊢
    simp only [allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_const, osCst] at hhp
    obtain ⟨ecf, hm3⟩ := osMatS_val' hcf hm hf
    refine (fun ha ↦ ⟨ha, ha ▸ hC, ⟨_, _, ?_, l0, l1⟩, hm3, rfl⟩) ?_
    · simp only [List.map_cons, List.map_nil, osQArgs, hfin, ↓reduceIte]
      rw [ecf, hhp, hlp, word_zero]
    · simp [osRun, List.range_succ]

end
end LeanVM.Guest.B1.Whir
