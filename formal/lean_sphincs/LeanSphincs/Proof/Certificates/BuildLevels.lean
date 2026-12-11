module

public import LeanSphincs.Proof.Checkers.Levels
public import LeanSphincs.Proof.Certificates.Build

@[expose] public section

/-! Covers checked option by option, at a digest of `D` bits: `checkOptBD` on one option, `chainQD` on the
thresholds and the bounds of all. -/

set_option exponentiation.threshold 512

section

namespace leanSphincs.Security.H0

open leanSphincs.Base.H0

/-! ### Covers option by option -/

/-- The check of one option, with its threshold and its bound `p = (cthr, B)`. -/
def checkOptBD (D H b k a : ℕ) (t : PoisT) (o : Opt) (p : ℚ × ℚ) : Bool :=
  checkOptD D H b k a t o && decide (o.cthr = p.1) && decide (o.B = p.2)

/-- `checkEntryFD` on the thresholds and the bounds of the options. -/
def checkEntryQD (D K N : ℕ) (ps : List (ℚ × ℚ)) (e : EntryF) : Bool :=
  match ps[e.2.2]? with
  | none => false
  | some p =>
      decide (2 * e.2.1 ≤ 2 ^ D) && decide (p.1 ≤ ForsPotential.betaWQD D e.2.1) &&
        decide ((e.2.1 : ℚ) * p.2 + ((e.2.1 : ℚ) + K + N) / 2 ^ slackOf D ≤
          ((e.1 : ℚ) / 2 ^ D) ^ 2 + (K : ℚ) / 2 ^ (D - 1))

def chainQD (D K N qtop : ℕ) (ps : List (ℚ × ℚ)) : ℕ → List EntryF → Bool
  | last, [] => decide (qtop < last)
  | last, e :: rest =>
      decide (e.1 ≤ last) && checkEntryQD D K N ps e && chainQD D K N qtop ps (e.2.1 + 1) rest

theorem checkEntryQD_map (D K N : ℕ) (opts : List Opt) (e : EntryF) :
    checkEntryQD D K N (opts.map fun o => (o.cthr, o.B)) e = checkEntryFD D K N opts e := by
  unfold checkEntryQD checkEntryFD
  rw [List.getElem?_map]
  cases opts[e.2.2]? <;> rfl

theorem chainQD_map (D K N qtop : ℕ) (opts : List Opt) : ∀ (es : List EntryF) (last : ℕ),
    chainQD D K N qtop (opts.map fun o => (o.cthr, o.B)) last es = chainFD D K N qtop opts last es
  | [], _ => rfl
  | e :: rest, last => by
      simp only [chainQD, chainFD, checkEntryQD_map, chainQD_map D K N qtop opts rest]

theorem checkOptBD_all {D H b k a : ℕ} {t : PoisT} : ∀ {opts : List Opt} {ps : List (ℚ × ℚ)},
    List.Forall₂ (fun o p => checkOptBD D H b k a t o p = true) opts ps →
      opts.all (checkOptD D H b k a t) = true ∧ (opts.map fun o => (o.cthr, o.B)) = ps
  | _, _, .nil => ⟨rfl, rfl⟩
  | _, _, .cons (a := o) (b := p) h hs => by
      obtain ⟨h1, h2⟩ := checkOptBD_all hs
      simp only [checkOptBD, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨ho, hc⟩, hB⟩ := h
      refine ⟨by simp only [List.all_cons, ho, h1, Bool.and_self], ?_⟩
      simp only [List.map_cons, h2, hc, hB]

/-- A heavy cover from its options and its table checked separately. -/
theorem checkCoverHD_of_pt {D H b k a K N qstart : ℕ} {c : CoverW} (ps : List (ℚ × ℚ))
    (ho : List.Forall₂ (fun o p => checkOptBD D H b k a c.tab o p = true) c.opts ps) (hpt : checkPT c.tab = true)
    (h : (checkRateHD D H b N c.qtop c.tab && chainQD D K N c.qtop ps qstart c.entries) = true) :
    checkCoverHD D H b k a K N qstart c = true := by
  obtain ⟨h1, h2⟩ := checkOptBD_all ho
  simp only [Bool.and_eq_true] at h
  simp only [checkCoverHD, Bool.and_eq_true]
  exact ⟨⟨⟨h.1, hpt⟩, h1⟩, by rw [← chainQD_map, h2]; exact h.2⟩

end leanSphincs.Security.H0

end
