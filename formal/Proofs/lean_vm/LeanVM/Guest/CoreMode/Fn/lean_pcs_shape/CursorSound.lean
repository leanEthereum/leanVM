/-
  LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.CursorSound

  A residual with its cursor values replaced holds where the original does (`substRes_holds`), so a
  residual of a cursor family holds where the listed counts are at a row and the cursor values at
  the row's offsets past the stream's word (`curFam_sound`).
-/

module

public import LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.CursorDefs
public import LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.RowSound
import LeanVM.Guest.CoreMode.HeapCRun
import Mathlib.Tactic.Ring

namespace LeanVM.Guest.CoreMode.Own.lean_pcs_shape

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core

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
      (evalRes_sound (env := envAt vals p) ?_ _ (List.all_eq_true.mp hr p hp))
  intro q hq
  obtain ⟨vc, hvc, rfl⟩ := List.mem_map.mp hq
  exact hv vc hvc

end

end LeanVM.Guest.CoreMode.Own.lean_pcs_shape
