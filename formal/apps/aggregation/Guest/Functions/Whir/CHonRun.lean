/-
  Guest.Functions.Whir.CHonRun

  The honest run's levels, indexed: their configuration's facts and their words in the stream.
-/

module

public import Guest.Functions.Whir.CHonLv
public import Guest.Functions.Whir.Facts

/-!
# The run's levels, indexed (continued)

`levelsB_at`: a candidate's checked facts at each level of the run (`MidOk`, `FinOk`).
`lvsAt_suffix`: each level's words end the stream.
-/

namespace LeanVM.Guest.Functions.Whir

open LeanVM.Guest.Functions LeanVM.Parameters Common.Parameters Pcs.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest
  LeanVM.Guest.Functions Common.Parameters
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  Pcs.Verifier Common Common.Transcript

@[expose] public section

/-- **A candidate's checked facts at each level.** -/
theorem levelsB_at {c : OsCfg} {logN : ℕ} :
    ∀ (lvl : ℕ) (lvs : List OsLv) (cfg : List Whir.Level), levelsB c logN lvl lvs cfg = true →
      lvs.length = cfg.length ∧
      (∀ i, i + 1 < lvs.length → ∀ level next, cfg[i]? = some level → cfg[i + 1]? = some next →
        MidOk c logN (lvl + i) (lvs.getD i default) level next (lvs.getD (i + 1) default)) ∧
      (∀ level, cfg[lvs.length - 1]? = some level →
        FinOkF c logN (lvl + (lvs.length - 1)) (lvs.getD (lvs.length - 1) default) level)
  | lvl, [lv], [level], hb => by
    simp only [levelsB, decide_eq_true_eq] at hb
    refine ⟨rfl, fun i hi ↦ absurd hi (by simp), fun l' hl' ↦ ?_⟩
    simp only [List.length_cons, List.length_nil, Nat.sub_self, List.getElem?_cons_zero,
      Option.some.injEq] at hl'
    subst hl'
    simpa using hb
  | lvl, lv :: lv' :: lvs, level :: next :: cfg, hb => by
    simp only [levelsB, Bool.and_eq_true, decide_eq_true_eq] at hb
    obtain ⟨e, hm, hf⟩ := levelsB_at (lvl + 1) (lv' :: lvs) (next :: cfg) hb.2
    refine ⟨by simp at e ⊢; omega, fun i hi l1 l2 h1 h2 ↦ ?_, fun l' hl' ↦ ?_⟩
    · rcases i with _ | i
      · simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at h1 h2
        subst h1 h2
        simpa using hb.1
      · have := hm i (by simp at hi ⊢; omega) l1 l2 (by simpa using h1) (by simpa using h2)
        rw [show lvl + (i + 1) = lvl + 1 + i by ring]
        simpa using this
    · have hl : (lv :: lv' :: lvs).length - 1 = (lv' :: lvs).length - 1 + 1 := by simp
      rw [hl, List.getElem?_cons_succ] at hl'
      have := hf l' hl'
      rw [hl, List.getD_cons_succ, show lvl + ((lv' :: lvs).length - 1 + 1) =
        lvl + 1 + ((lv' :: lvs).length - 1) by ring]
      exact this
  | _, [], _, hb => by simp [levelsB] at hb
  | _, [_], [], hb => by simp [levelsB] at hb
  | _, [_], _ :: _ :: _, hb => by simp [levelsB] at hb
  | _, _ :: _ :: _, [], hb => by simp [levelsB] at hb
  | _, _ :: _ :: _, [_], hb => by simp [levelsB] at hb

/-- **Each level's words end the stream.** -/
theorem lvsAt_suffix {logN lane index : ℕ} {levels : List Whir.Level} {s : WhirState} {S : KeccakState}
    {R : List (Digest256 × ℕ × ℕ × ℕ)} {xs : List E} {os : List (List Opening)} {w : WhirEnd}
    {L : List LvAt} (h : LvsAtRun logN lane index levels s S R xs os w L) :
    ∀ i < L.length, ∃ p, xs = p ++ (L.getD i default).xs
  | 0, hi => ⟨[], by rw [(h.start hi).2.2.2.1]; rfl⟩
  | i + 1, hi => by
    obtain ⟨p, hp⟩ := lvsAt_suffix h i (by omega)
    obtain ⟨rw, W, -, -, -, hx, -⟩ := h.next i hi
    exact ⟨p ++ (rw ++ W.words), by rw [hp, hx]; simp⟩

end
end LeanVM.Guest.Functions.Whir
