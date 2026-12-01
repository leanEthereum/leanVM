module

public import LeanVM.Ram.Price.Decoder.LinkLanes

/-!
# The decoder compiled: the step and the self test

On a dictionary whose lane values are words (`LanesSmall`):

* the unchecked step (`stepRC_le`): `5349`;
* **a function's self test** (`selfRC_le`): its self cell off the table, `g^c` off the tables and
  the word compared.
-/

namespace LeanVM.Ram.Price.Dec

open LeanVM.Ram LeanVM.Ram.Price LeanVM.Ram.Price.Ext LeanVM.Ram.Decoder LeanVM.Ram.Auto
open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.DecodeR LeanVM.Guest.Located

@[expose] public section

variable {d : Dict} {κ : ℕ}

/-- **The unchecked step**: the fetch, a `JUMP`'s three reads. -/
theorem stepRC_le (hd : LanesSmall d) (hκ : κ < 64) (L : MemoryImage κ) (prog : LeanIsaProgram)
    (hℓ : prog.logSize < 64) (r : Registers K) :
    stepRC.price d prog L r ≤ 5349 := by
  have hf := fetchRC_le hd prog hℓ r.pc
  rw [stepRC.price_eq]
  generalize fetchRC.price d prog r.pc = u at hf ⊢
  rcases fetchR d prog r.pc with _ | i
  · simp only []; bound_ops; dl_omega
  · cases i
    case jump oc od of =>
      simp only []
      have h1 := rdR_c0_le hd hκ L (r.fp * oc)
      have h2 := rdR_c0_le hd hκ L (r.fp * od)
      have h3 := rdR_c0_le hd hκ L (r.fp * of)
      generalize LeanVM.Guest.DecodeR.rdR.c0.price d L (r.fp * oc) = p1 at *
      generalize LeanVM.Guest.DecodeR.rdR.c0.price d L (r.fp * od) = p2 at *
      generalize LeanVM.Guest.DecodeR.rdR.c0.price d L (r.fp * of) = p3 at *
      bound_ops
      rcases rdR d L (r.fp * oc) <;> rcases rdR d L (r.fp * od) <;>
        rcases rdR d L (r.fp * of) <;> simp only [] <;> dl_omega
    all_goals (simp only []; bound_ops; dl_omega)

/-- **A function's self test**: the self cell off the table, `g^c` off the tables, the word
compared. -/
theorem selfRC_le (hd : LanesSmall d) (hκ : κ < 64) (L : MemoryImage κ) (fp : K) {j : ℕ}
    (hj : j < LeanVM.Guest.nFns) : selfRC.price d L fp j ≤ 2600 := by
  have hc := Guest.DecoderTables.selfCell_lt j
  have h1 := cellPow_le_small (c := Guest.DecoderTables.guestSelfCells.getD j 0) (by omega)
  have h2 := wordRC_le hd hκ L (fp * addressOfIndex (Guest.DecoderTables.guestSelfCells.getD j 0))
  have hn := nFns_lt
  rw [selfRC.price_eq]
  generalize Guest.DecoderTables.guestSelfCells.getD j 0 = c at *
  bound_ops; dl_omega

end

end LeanVM.Ram.Price.Dec
