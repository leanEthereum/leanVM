/-
  LeanVM.Guest.CoreMode.Fn.pcs_shape.CursorSound

  A residual with its cursor values replaced holds where the original does (`substRes_holds`), so a
  residual of a cursor family holds where the listed counts are at a row and the cursor values at
  the row's offsets past the stream's word (`curFam_sound`).
-/

module

public import LeanVM.Guest.CoreMode.Fn.pcs_shape.CursorDefs
public import LeanVM.Guest.CoreMode.Fn.pcs_shape.RowSound
import LeanVM.Guest.CoreMode.HeapCRun
import Mathlib.Tactic.Ring

namespace LeanVM.Guest.CoreMode.Own.pcs_shape

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core

public section

/-- **The cursor values are the offsets `al` past the word of the slot `u`**: value `p.1`'s word is
`u`'s times `g^p.2`. -/
@[expose] def AlOk (w : ℕ → E) (u : ℕ) (al : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ al, w p.1 = w u * ofK (addressOfIndex p.2)

variable {w : ℕ → E} {u : ℕ} {al : List (ℕ × ℕ)}

theorem alGet_ok : ∀ {al : List (ℕ × ℕ)}, AlOk w u al → ∀ {v x : ℕ}, envGet al v = some x →
    w v = w u * ofK (addressOfIndex x)
  | [], _, _, _, hx => by cases hx
  | p :: al, h, v, x, hx => by
    rw [envGet] at hx
    cases hb : Nat.beq p.1 v with
    | true =>
      rw [hb, Bool.cond_true] at hx
      obtain rfl := Option.some.inj hx
      rw [← Nat.eq_of_beq_eq_true hb]
      exact h p List.mem_cons_self
    | false =>
      rw [hb, Bool.cond_false] at hx
      exact alGet_ok (fun q hq ↦ h q (List.mem_cons_of_mem _ hq)) hx

theorem prodW_snoc (l : List (ℕ × ℕ)) (b e : ℕ) :
    prodW w (l ++ [(b, e)]) = prodW w l * w b ^ e := by
  induction l with
  | nil =>
    show w b ^ e * 1 = 1 * w b ^ e
    ring
  | cons p l ih =>
    obtain ⟨b', e'⟩ := p
    show w b' ^ e' * prodW w (l ++ [(b, e)]) = w b' ^ e' * prodW w l * w b ^ e
    rw [ih]
    ring

/-- A monomial's product: the other bases' times the stream's word to the cursor values' exponents
times `g` to their offsets. -/
theorem splitA_ok (h : AlOk w u al) : ∀ l : List (ℕ × ℕ),
    prodW w l = prodW w (splitA al l).2.2 * w u ^ (splitA al l).1 *
        ofK (addressOfIndex (splitA al l).2.1)
  | [] => by
    show (1 : E) = 1 * w u ^ 0 * ofK (addressOfIndex 0)
    rw [gpow_zero, pow_zero, mul_one, mul_one]
  | (b, e) :: l => by
    have ih := splitA_ok h l
    cases hg : envGet al b with
    | some x =>
      have e1 : splitA al ((b, e) :: l) =
          (e + (splitA al l).1, x * e + (splitA al l).2.1, (splitA al l).2.2) := by
        rw [splitA]
        simp only [hg]
        rfl
      rw [e1]
      show w b ^ e * prodW w l = prodW w (splitA al l).2.2 * w u ^ (e + (splitA al l).1) *
        ofK (addressOfIndex (x * e + (splitA al l).2.1))
      rw [ih, alGet_ok h hg, gpow_add, ← gpow_pow, pow_add]
      ring
    | none =>
      have e1 : splitA al ((b, e) :: l) =
          ((splitA al l).1, (splitA al l).2.1, (b, e) :: (splitA al l).2.2) := by
        rw [splitA]
        simp only [hg]
      rw [e1]
      show w b ^ e * prodW w l = w b ^ e * prodW w (splitA al l).2.2 * w u ^ (splitA al l).1 *
        ofK (addressOfIndex (splitA al l).2.1)
      rw [ih]
      ring

/-- **A cell with its cursor values replaced names the same word.** -/
theorem substC_valW (h : AlOk w u al) (c : CCell) : (substC u al c).valW w = c.valW w := by
  have hs := splitA_ok h c.bases
  show prodW w (bif Nat.beq (splitA al c.bases).1 0 then (splitA al c.bases).2.2
      else (splitA al c.bases).2.2 ++ [(u, (splitA al c.bases).1)]) *
    ofK (addressOfIndex ((splitA al c.bases).2.1 + c.off)) = prodW w c.bases *
        ofK (addressOfIndex c.off)
  rw [hs, gpow_add]
  cases hb : Nat.beq (splitA al c.bases).1 0 with
  | true =>
    rw [Bool.cond_true, Nat.eq_of_beq_eq_true hb, pow_zero]
    ring
  | false =>
    rw [Bool.cond_false, prodW_snoc]
    ring

theorem substC_addrW (h : AlOk w u al) (c : CCell) : (substC u al c).addrW w = c.addrW w := by
  rw [CCell.addrW, CCell.addrW, substC_valW h]

/-- An index with its cursor values replaced names the same word. -/
theorem substI_valW (h : AlOk w u al) : ∀ i : CIdx, (idxC (substI u al i)).valW w = (idxC i).valW w
  | .num _ => rfl
  | .val v => by
    cases hg : envGet al v with
    | none =>
      have e : substI u al (.val v) = .val v := by
        rw [substI]
        simp only [hg]
      rw [e]
    | some x =>
      have e : substI u al (.val v) = .mono ⟨[(u, 1)], x⟩ := by
        rw [substI]
        simp only [hg]
      rw [e]
      show w u ^ 1 * 1 * ofK (addressOfIndex x) = (baseC v).valW w
      rw [valW_baseC, alGet_ok h hg]
      ring
  | .mono c => substC_valW h c

/-- A run with its cursor values replaced has the same cells. -/
theorem substR_set (h : AlOk w u al) (r : CRun) (x : K) : (substR u al r).Set w x ↔ r.Set w x :=
  runSet_congr (substC_valW h r.base) (substI_valW h r.lo) (substI_valW h r.hi)

/-- **A residual with its cursor values replaced holds exactly where the residual does**, at a
valuation whose cursor values are the stream's word times `g` to their offsets. -/
theorem substRes_holds {σ : Val} (h : AlOk (vw σ) u al) :
    ∀ r : CRes, (substRes u al r).Holds σ ↔ r.Holds σ
  | .lt a b => by
    show LtF _ _ _ ↔ LtF _ _ _
    unfold LtF
    rw [substI_valW h a, substI_valW h b]
  | .nz _ => Iff.rfl
  | .sub c r => by
    show (substR u al r).Set (vw σ) ((substC u al c).addrW (vw σ)) ↔ r.Set (vw σ) (c.addrW (vw σ))
    rw [substC_addrW h]
    exact substR_set h r _
  | .subR q r => by
    show (∀ x, (substR u al q).Set (vw σ) x → (substR u al r).Set (vw σ) x) ↔
      (∀ x, q.Set (vw σ) x → r.Set (vw σ) x)
    exact forall_congr' fun x ↦ imp_congr (substR_set h q x) (substR_set h r x)
  | .under g r => by
    show ((∀ c ∈ g, c.Holds σ) → (substRes u al r).Holds σ) ↔ ((∀ c ∈ g, c.Holds σ) → r.Holds σ)
    rw [substRes_holds h r]
  | .subP c cs => by
    show (∃ c' ∈ cs.map (substC u al), (substC u al c).addrW (vw σ) = c'.addrW (vw σ)) ↔
      (∃ c' ∈ cs, c.addrW (vw σ) = c'.addrW (vw σ))
    rw [substC_addrW h]
    constructor
    · rintro ⟨c', hc', he⟩
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc'
      exact ⟨d, hd, by rw [he, substC_addrW h]⟩
    · rintro ⟨d, hd, he⟩
      exact ⟨substC u al d, List.mem_map_of_mem hd, by rw [he, substC_addrW h]⟩

/-! ## Strides that divide -/

variable {env : List (ℕ × ℕ)}

theorem subRmB_ok (h : EnvOk w env) {q r : CRun} (hs : subRmB env q r = true) :
    ∀ x, q.Set w x → r.Set w x := by
  unfold subRmB at hs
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

/-- **A residual accepted at `env` holds** at a valuation whose listed values are `env`'s powers of
`g`. -/
theorem evalC_sound {σ : Val} (h : EnvOk (vw σ) env) : ∀ r : CRes, evalC env r = true → r.Holds σ
  | .subR q r, hr => by
    rcases Bool.or_eq_true_iff.mp hr with hr | hr
    · exact subRB_ok h hr
    · exact subRmB_ok h hr
  | .under g r, hr => by
    intro hg
    rcases Bool.or_eq_true_iff.mp hr with hn | hr
    · obtain ⟨c, hc, hno⟩ := List.any_eq_true.mp hn
      exact absurd (hg c hc) (condNo_ok h hno)
    · exact evalC_sound h r hr
  | .lt a b, hr => evalRes_sound h _ hr
  | .nz v, hr => evalRes_sound h _ hr
  | .sub c r, hr => evalRes_sound h _ hr
  | .subP c cs, hr => evalRes_sound h _ hr

/-- **A residual of a cursor family holds** at a valuation whose listed counts are at one of the
family's rows and whose cursor values are the stream's word, the slot `u`'s, times `g` to the row's
offsets. -/
theorem curFam_sound {kind : ℕ} {vals curs : List (ℕ × ℕ)} {fn : Fn} {r : CRes} {σ : Val}
    (h : ∃ p ∈ rowsOf kind, (∀ vc ∈ vals, σ (.n vc.1) = ofK (addressOfIndex (field p.1 p.2 vc.2))) ∧
      ∀ vc ∈ curs, σ (.n vc.1) = σ (.n u) * ofK (addressOfIndex (curField p.1 p.2 vc.2)))
    (hr : curFam u kind vals curs fn r = true) : r.Holds σ := by
  obtain ⟨p, hp, hv, hc⟩ := h
  have hal : AlOk (vw σ) u (curAt curs p) := by
    intro q hq
    obtain ⟨vc, hvc, rfl⟩ := List.mem_map.mp hq
    exact hc vc hvc
  refine (substRes_holds hal r).mp
      (evalC_sound (env := envAt vals p) ?_ _ (List.all_eq_true.mp hr p hp))
  intro q hq
  obtain ⟨vc, hvc, rfl⟩ := List.mem_map.mp hq
  exact hv vc hvc

end

end LeanVM.Guest.CoreMode.Own.pcs_shape
