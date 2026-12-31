/-
  LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.RowSound

  A residual accepted at the exponents of a valuation's listed values holds there (`evalRes_sound`),
  so a residual of a rows family holds where the listed values are at one of its rows
  (`rowFam_sound`).
-/

module

public import LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.RowDefs
public import LeanVM.Guest.CoreMode.HeapCSig
import LeanVM.Guest.CoreMode.HeapCRun
import Mathlib.Tactic.Ring

namespace LeanVM.Guest.CoreMode.Own.lean_pcs_shape

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core

public section

/-- **The listed values are the powers of `g` that `env` says**: value `p.1`'s word is `g^p.2`. -/
@[expose] def EnvOk (w : ℕ → E) (env : List (ℕ × ℕ)) :
    Prop := ∀ p ∈ env, w p.1 = ofK (addressOfIndex p.2)

variable {w : ℕ → E} {env : List (ℕ × ℕ)}

theorem gpow_pow (x e : ℕ) : ofK (addressOfIndex x) ^ e = ofK (addressOfIndex (x * e)) := by
  induction e with
  | zero => rw [pow_zero, Nat.mul_zero, gpow_zero]
  | succ e ih => rw [pow_succ, ih, Nat.mul_succ, gpow_add]

theorem lt_capE {x : ℕ} (h : Nat.blt x cap = true) : x < capE := by
  have h' : x < cap := by simpa only [Nat.blt_eq] using h
  exact h'

theorem envGet_ok : ∀ {env : List (ℕ × ℕ)}, EnvOk w env → ∀ {v x : ℕ}, envGet env v = some x →
    w v = ofK (addressOfIndex x)
  | [], _, _, _, hx => by cases hx
  | p :: env, h, v, x, hx => by
    rw [envGet] at hx
    cases hb : Nat.beq p.1 v with
    | true =>
      rw [hb, Bool.cond_true] at hx
      obtain rfl := Option.some.inj hx
      rw [← Nat.eq_of_beq_eq_true hb]
      exact h p List.mem_cons_self
    | false =>
      rw [hb, Bool.cond_false] at hx
      exact envGet_ok (fun q hq ↦ h q (List.mem_cons_of_mem _ hq)) hx

/-- A monomial's product: the unlisted bases' times `g` to the listed ones' exponent. -/
theorem splitB_ok (h : EnvOk w env) : ∀ l : List (ℕ × ℕ),
    prodW w l = prodW w (splitB env l).2 * ofK (addressOfIndex (splitB env l).1)
  | [] => by
    show (1 : E) = 1 * ofK (addressOfIndex 0)
    rw [gpow_zero, mul_one]
  | (b, e) :: l => by
    have ih := splitB_ok h l
    cases hg : envGet env b with
    | some x =>
      have e1 : splitB env ((b, e) :: l) = (x * e + (splitB env l).1, (splitB env l).2) := by
        rw [splitB]
        simp only [hg]
        rfl
      rw [e1]
      show w b ^ e * prodW w l = prodW w (splitB env l).2 *
          ofK (addressOfIndex (x * e + (splitB env l).1))
      rw [ih, envGet_ok h hg, gpow_pow, gpow_add]
      ring
    | none =>
      have e1 : splitB env ((b, e) :: l) = ((splitB env l).1, (b, e) :: (splitB env l).2) := by
        rw [splitB]
        simp only [hg]
      rw [e1]
      show w b ^ e * prodW w l = w b ^ e * prodW w (splitB env l).2 *
          ofK (addressOfIndex (splitB env l).1)
      rw [ih]
      ring

/-- A cell's word: its unlisted bases' product times `g` to its listed part's exponent. -/
theorem valW_split (h : EnvOk w env) (c : CCell) :
    c.valW w = prodW w (restC env c) * ofK (addressOfIndex (expC env c)) := by
  show prodW w c.bases * ofK (addressOfIndex c.off) =
    prodW w (splitB env c.bases).2 * ofK (addressOfIndex ((splitB env c.bases).1 + c.off))
  rw [gpow_add, splitB_ok h c.bases]
  ring

/-- An index whose exponent `env` gives is that power of `g`. -/
theorem expI_ok (h : EnvOk w env) : ∀ {i : CIdx} {y : ℕ}, expI env i = some y →
    (idxC i).valW w = ofK (addressOfIndex y)
  | .num n, y, hy => by
    obtain rfl : n = y := Option.some.inj hy
    exact valW_const n
  | .val v, y, hy => by
    rw [idxC, valW_baseC]
    exact envGet_ok h hy
  | .mono c, y, hy => by
    simp only [expI] at hy
    cases hr : (restC env c).isEmpty with
    | false => rw [hr, Bool.cond_false] at hy; cases hy
    | true =>
      rw [hr, Bool.cond_true] at hy
      obtain rfl := Option.some.inj hy
      rw [idxC, valW_split h c, List.isEmpty_iff.mp hr]
      show (1 : E) * _ = _
      rw [one_mul]

/-- An index whose exponent `env` gives below the bound has it as its exponent. -/
theorem rep_expI (h : EnvOk w env) {i : CIdx} {y : ℕ} (hi : expI env i = some y) (hy : y < capE) :
    rep ((idxC i).valW w) = some y := by
  rw [expI_ok h hi]
  exact rep_of hy

theorem stepOf_ok (h : EnvOk w env) {c b : CCell} {S j : ℕ} (hs : stepOf env c b S = some j) :
    c.valW w = b.valW w * ofK (addressOfIndex (S * j)) := by
  unfold stepOf at hs
  cases hc :
      (basesEqK (restC env c) (restC env b) && Nat.ble (expC env b) (expC env c) && Nat.blt 0 S &&
      Nat.beq (Nat.mod (Nat.sub (expC env c) (expC env b)) S) 0) with
  | false => rw [hc, Bool.cond_false] at hs; cases hs
  | true =>
    rw [hc, Bool.cond_true] at hs
    obtain rfl := Option.some.inj hs
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨⟨hb, hle⟩, -⟩, hm⟩ := hc
    have hb' := basesEqK_iff.mp hb
    have hle' : expC env b ≤ expC env c := Nat.le_of_ble_eq_true hle
    have hm' : (expC env c - expC env b) % S = 0 := Nat.eq_of_beq_eq_true hm
    have e : expC env c = expC env b + S * ((expC env c - expC env b) / S) := by
      have := Nat.div_add_mod (expC env c - expC env b) S
      omega
    rw [valW_split h c, valW_split h b, hb', mul_assoc, ← gpow_add]
    exact congrArg (fun t ↦ prodW w (restC env b) * ofK (addressOfIndex t)) e

theorem ltB_ok (h : EnvOk w env) {a b : CIdx} (hl : ltB env a b = true) :
    LtF w (idxC a) (idxC b) := by
  unfold ltB at hl
  split at hl
  · rename_i x y ha hb
    simp only [Bool.and_eq_true] at hl
    have hxy : x < y := by simpa only [Nat.blt_eq] using hl.1
    have hy := lt_capE hl.2
    exact ⟨x, y, rep_expI h ha (by omega), rep_expI h hb hy, hxy⟩
  · cases hl

theorem subB_ok (h : EnvOk w env) {c : CCell} {r : CRun} (hs : subB env c r = true) :
    r.Set w (c.addrW w) := by
  unfold subB at hs
  split at hs
  · rename_i j lo hi hj hlo hhi
    simp only [Bool.and_eq_true] at hs
    obtain ⟨⟨h1, h2⟩, h3⟩ := hs
    have h1' : lo ≤ j := Nat.le_of_ble_eq_true h1
    have h2' : j < hi := by simpa only [Nat.blt_eq] using h2
    have h3' := lt_capE h3
    exact ⟨lo, hi, j, rep_expI h hlo (by omega), rep_expI h hhi h3', h1', h2', by
      rw [CCell.addrW, stepOf_ok h hj]⟩
  · cases hs

theorem subRB_ok (h : EnvOk w env) {q r : CRun} (hs : subRB env q r = true) :
    ∀ x, q.Set w x → r.Set w x := by
  unfold subRB at hs
  rw [Bool.and_eq_true] at hs
  obtain ⟨hst, hs⟩ := hs
  have hmod : q.stride % r.stride = 0 := Nat.eq_of_beq_eq_true hst
  have hS : q.stride = r.stride * (q.stride / r.stride) := by
    have := Nat.div_add_mod q.stride r.stride
    omega
  split at hs
  · rename_i t ql qh rl rh ht hql hqh hrl hrh
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hs
    obtain ⟨⟨⟨⟨h3, h4⟩, h5⟩, h6⟩, hb⟩ := hs
    rintro x ⟨ylo, yhi, j, e1, e2, hlo, hhi, rfl⟩
    rw [rep_expI h hql (lt_capE h3)] at e1
    rw [rep_expI h hqh (lt_capE h4)] at e2
    obtain rfl := Option.some.inj e1
    obtain rfl := Option.some.inj e2
    rcases hb with hb | ⟨h1, h2⟩
    · have : qh ≤ ql := Nat.le_of_ble_eq_true hb
      omega
    · have h1' : rl ≤ t + q.stride / r.stride * ql := Nat.le_of_ble_eq_true h1
      have h2' : t + q.stride / r.stride * (qh - 1) < rh := Eq.mp Nat.blt_eq h2
      have hj1 : q.stride / r.stride * ql ≤ q.stride / r.stride * j := Nat.mul_le_mul_left _ hlo
      have hj2 : q.stride / r.stride * j ≤ q.stride / r.stride * (qh - 1) :=
        Nat.mul_le_mul_left _ (by omega)
      refine ⟨rl, rh, t + q.stride / r.stride * j, rep_expI h hrl (lt_capE h5),
          rep_expI h hrh (lt_capE h6),
        by omega, by omega, ?_⟩
      have e : r.stride * (t + q.stride / r.stride * j) = r.stride * t + q.stride * j := by
        rw [Nat.mul_add, ← Nat.mul_assoc, ← hS]
      rw [stepOf_ok h ht, mul_assoc, ← gpow_add, e]
  · cases hs

theorem eqB_ok (h : EnvOk w env) {c c' : CCell} (hs : eqB env c c' = true) :
    c.addrW w = c'.addrW w := by
  unfold eqB at hs
  rw [Bool.and_eq_true] at hs
  rw [CCell.addrW, CCell.addrW, valW_split h c, valW_split h c', basesEqK_iff.mp hs.1,
    Nat.eq_of_beq_eq_true hs.2]

/-- A branch condition that fails at `env` does not hold. -/
theorem condNo_ok {σ : Val} (h : EnvOk (vw σ) env) {c : CCond} (hc : condNo env c = true) :
    ¬ c.Holds σ := by
  cases c with
  | arm x j =>
    simp only [condNo] at hc
    cases hg : envGet env x with
    | none => rw [hg] at hc; cases hc
    | some e =>
      rw [hg] at hc
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      obtain ⟨⟨hne, he⟩, hj⟩ := hc
      intro hh
      have h1 : ofK (addressOfIndex e) = ofK (addressOfIndex j) := (envGet_ok h hg).symm.trans hh
      have he' := lt_capE he
      have hj' := lt_capE hj
      rw [capE_eq] at he' hj'
      have := gpow_inj_lt (by omega) (by omega) h1
      subst this
      rw [Nat.beq_refl] at hne
      cases hne
  | zero c => cases hc
  | nonzero c => cases hc

/-- **A residual accepted at `env` holds** at a valuation whose listed values are `env`'s powers of
`g`. -/
theorem evalRes_sound {σ : Val} (h : EnvOk (vw σ) env) :
    ∀ r : CRes, evalRes env r = true → r.Holds σ
  | .lt a b, hr => ltB_ok h hr
  | .nz _, hr => by cases hr
  | .sub c r, hr => subB_ok h hr
  | .subR q r, hr => subRB_ok h hr
  | .under g r, hr => by
    intro hg
    rcases Bool.or_eq_true_iff.mp hr with hn | hr
    · obtain ⟨c, hc, hno⟩ := List.any_eq_true.mp hn
      exact absurd (hg c hc) (condNo_ok h hno)
    · exact evalRes_sound h r hr
  | .subP c cs, hr => by
    obtain ⟨c', hc', he⟩ := List.any_eq_true.mp hr
    exact ⟨c', hc', eqB_ok h he⟩

/-- **A residual of a rows family holds** at a valuation whose listed values are at one of the
family's rows. -/
theorem rowFam_sound {kind : ℕ} {vals : List (ℕ × ℕ)} {fn : Fn} {r : CRes} {σ : Val}
    (h : ∃ p ∈ rowsOf kind, ∀ vc ∈ vals, σ (.n vc.1) = ofK (addressOfIndex (field p.1 p.2 vc.2)))
    (hr : rowFam kind vals fn r = true) : r.Holds σ := by
  obtain ⟨p, hp, hv⟩ := h
  refine evalRes_sound (env := envAt vals p) ?_ r (List.all_eq_true.mp hr p hp)
  intro q hq
  obtain ⟨vc, hvc, rfl⟩ := List.mem_map.mp hq
  exact hv vc hvc

end

end LeanVM.Guest.CoreMode.Own.lean_pcs_shape
