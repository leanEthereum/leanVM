/-
  LeanVM.Guest.B2C.Cplc.SoundRec

  An atom record that encodes a fact holding on the memory holds: the bridge from the path's
  facts (`LHolds`, `locC_holds`) to `InForce`'s atoms.
-/

module

public import LeanVM.Guest.B2C.Cplc.Sound
public import LeanVM.Guest.B2C.CplJust

/-!
# Atom records and the facts they encode

`RecIs D x la`: the atom record `x` (`Local.AtomRec`, with the certificate's constants `cst` and
`KECCAK` input cells `wide`) encodes the fact `la` on cells, as `guest-cert` writes it: its kind,
its cells in order, a load's offset, a constant's limbs `k0 + 2^64·k1`, a `KECCAK`'s outputs
consecutive from its cell `0` (their number its cell `2`, the odd flags its cell `1`) and its
thirteen inputs, a frame address's first cell. Then a fact that holds gives its record's meaning
(`atomHolds_of`); a record of kind `0` (an atom the check does not file) means nothing
(`atomHolds_zero`). With `Scope.scope_atom` (an atom in scope is an event of the path) and
`CplSem.locC_holds` (a filed atom of the path holds on its cells), this gives `InForce.atom` from
the check of the atom rows against the core IR.
-/

namespace LeanVM.Guest.B2C.Cplc

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.Check LeanVM.Guest.Packed

@[expose] public section

/-- **Atom record `x` encodes the fact `la`.** -/
def RecIs (D : CD) (x : ℕ) : LAtom → Prop
  | .const d v => kind x = 1 ∧ c0 x = d ∧ cstOf D x = limbNat v 0 + 2 ^ 64 * limbNat v 1
  | .add d a b => kind x = 2 ∧ c0 x = d ∧ c1 x = a ∧ c2 x = b
  | .mul d a b => kind x = 3 ∧ c0 x = d ∧ c1 x = a ∧ c2 x = b
  | .same a b => kind x = 4 ∧ c0 x = a ∧ c1 x = b
  | .load d p off => kind x = 5 ∧ c0 x = d ∧ c1 x = p ∧ aux x = off
  | .ne a i p => kind x = 6 ∧ c0 x = a ∧ c1 x = i ∧ c2 x = p
  | .range a b t1 t2 k => kind x = 7 ∧ c0 x = a ∧ c1 x = b ∧ c2 x = t1 ∧ c3 x = t2 ∧ c4 x = k
  | .inK a b => kind x = 8 ∧ c0 x = a ∧ c1 x = b
  | .keccak ins outs inOdd outOdd => kind x = 9 ∧ outs = (List.range (c2 x)).map (c0 x + ·) ∧
      c1 x = (bif inOdd then 1 else 0) + (bif outOdd then 2 else 0) ∧
      ∀ k < 13, bits (gv wWide D.wide (aux x)) (16 * k) 16 = ins.getD k 0
  | .addr p run => kind x = 10 ∧ c0 x = p ∧ run.head? = some (c1 x)
  | .none => kind x = 0

end

variable {κ : ℕ} {L : MemoryImage κ} {fp : ℕ} {D : CD}

/-- A record of kind `0` says nothing. -/
theorem atomHolds_zero {x : ℕ} (h : kind x = 0) : AtomHolds L fp D x := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h' <;> omega

theorem limbNat_lt (v : E) (i : Fin 2) : limbNat v i < 2 ^ 64 := (v.limb i).toBitVec.isLt

/-- **A record that encodes a fact that holds holds.** -/
theorem atomHolds_of {x : ℕ} {la : LAtom} (hr : RecIs D x la) (hl : LHolds L fp la) : AtomHolds L fp D x := by
  cases la with
  | const d v =>
    obtain ⟨hk, h0, hc⟩ := hr
    refine ⟨fun _ ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try (intro h'; omega)
    rw [h0, hc, wordOf_eq (limbNat_lt v 0), ← eq_imm_of_limbs rfl rfl]
    exact hl
  | add d a b =>
    obtain ⟨hk, h0, h1, h2⟩ := hr
    refine ⟨?_, fun _ ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try (intro h'; omega)
    rw [h0, h1, h2]; exact hl
  | mul d a b =>
    obtain ⟨hk, h0, h1, h2⟩ := hr
    refine ⟨?_, ?_, fun _ ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try (intro h'; omega)
    rw [h0, h1, h2]; exact hl
  | same a b =>
    obtain ⟨hk, h0, h1⟩ := hr
    refine ⟨?_, ?_, ?_, fun _ ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try (intro h'; omega)
    rw [h0, h1]; exact hl
  | load d p off =>
    obtain ⟨hk, h0, h1, h2⟩ := hr
    refine ⟨?_, ?_, ?_, ?_, fun _ ↦ ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try (intro h'; omega)
    obtain ⟨pv, vd, e1, k1, e2, e3⟩ := hl
    rw [h0, h1, h2]; exact ⟨pv, vd, e1, k1, e2, e3⟩
  | ne a i p =>
    obtain ⟨hk, h0, h1, h2⟩ := hr
    refine ⟨?_, ?_, ?_, ?_, ?_, fun _ ↦ ?_, ?_, ?_, ?_, ?_⟩ <;> try (intro h'; omega)
    rw [h0, h1, h2]; exact hl
  | range a b t1 t2 k =>
    obtain ⟨hk, h0, h1, h2, h3, h4⟩ := hr
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ ↦ ?_, ?_, ?_, ?_⟩ <;> try (intro h'; omega)
    rw [h0, h1, h2, h3, h4]; exact hl
  | inK a b =>
    obtain ⟨hk, h0, h1⟩ := hr
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ ↦ ?_, ?_, ?_⟩ <;> try (intro h'; omega)
    obtain ⟨va, vb, e1, k1, e2, k2⟩ := hl
    rw [h0, h1]; exact ⟨⟨va, e1, k1⟩, ⟨vb, e2, k2⟩⟩
  | keccak ins outs inOdd outOdd =>
    obtain ⟨hk, ho, h1, hi⟩ := hr
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ ↦ ?_, ?_⟩ <;> try (intro h'; omega)
    obtain ⟨oc, hlen, input, output, hin, hout, hrel⟩ := hl
    have hc2 : oc.cellCount = c2 x := by rw [← hlen, ho, List.length_map, List.length_range]
    refine ⟨inOdd, outOdd, h1, oc, hc2, input, output, fun c ↦ ?_, fun c hc ↦ ?_, hrel⟩
    · rw [hi c.val c.isLt]; exact hin c
    · have := hout c hc
      rw [ho, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)] at this
      exact this
  | addr p run =>
    obtain ⟨hk, h0, h1⟩ := hr
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ ↦ ?_⟩ <;> try (intro h'; omega)
    obtain ⟨c, rest, rfl, e⟩ := hl
    simp only [List.head?_cons, Option.some.injEq] at h1
    rw [h0, ← h1]; exact e
  | none => exact atomHolds_zero hr

end LeanVM.Guest.B2C.Cplc
