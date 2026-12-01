module

public import X86.Pilot.PairValuesDefs

/-!
# `keccak_gkr::table::pair_values` (`Table_pair_values`): the contract from its steps

`spec` from the steps between the cuts (`PairValuesDefs`): `Table`'s turns (`tloop`), a written round's chunks
(`kloop`), a round (`round`), the rounds (`rloop`).
-/

namespace X86.Pilot.PairValuesTask

open X86.Sym X86.Pilot.PairValuesModel X86.Pilot.PairValuesDefs

@[expose] public section

variable [XHostV]

/-- The steps, together. -/
structure Steps (k : Nat) : Prop where
  s0 : S0 k
  s155 : S155 k
  s258 : S258 k
  s60 : S60 k
  s67 : S67 k
  s93 : S93 k
  s135 : S135 k
  s176 : S176 k
  s200 : S200 k
  s203 : S203 k
  s261 : S261 k

variable {k : Nat} (hs : Steps k) {m : MachineData} (hpre : Pre m)
include hs hpre

/-- **`Table`'s turns**: from turn `i` of chunk `r` to the tail. -/
theorem tloop {r i : Nat} (st : MachineState) (h : C176 k m r i st) : Eventually (stepX) (C261 k m) st :=
  Sym.loop (fun n st => ∃ r i, n = 200 * nch m - (200 * r + i) ∧ C176 k m r i st)
    (fun _ st ⟨r, i, hn, h⟩ =>
      Eventually.bind (hs.s176 m hpre r i st h) fun st1 h1 =>
        Eventually.bind (hs.s200 m hpre r i st1 h1) fun st2 h2 =>
          Eventually.mono (hs.s203 m hpre r i st2 h2) fun st3 h3 => by
            have hr := h.tb.rlt
            have hi := h.tb.ilt
            rcases h3 with h3 | h3 | h3
            · exact .inr ⟨_, by have := h3.tb.ilt; omega, r, i + 1, rfl, h3⟩
            · exact .inr ⟨_, by have := h3.tb.rlt; omega, r + 1, 0, rfl, h3⟩
            · exact .inl h3)
    ⟨r, i, rfl, h⟩

/-- **A round's chunks**: from chunk `kq`'s `transpose_bytes` to the first `map_sums`. -/
theorem kloop {jj kq : Nat} (st : MachineState) (h : B93 k m jj kq st) :
    Eventually (stepX) (B135 k m jj 0) st :=
  Sym.loop (fun n st => ∃ kq, n = 4 - kq ∧ B93 k m jj kq st)
    (fun _ st ⟨kq, hn, h⟩ => Eventually.mono (hs.s93 m hpre jj kq st h) fun st' h' =>
      h'.elim (fun h' => .inr ⟨_, by have := h.klt; have := h'.klt; omega, kq + 1, rfl, h'⟩) .inl)
    ⟨kq, rfl, h⟩

/-- **A round**: from its head to the next round's head or the tail. -/
theorem round {jj : Nat} (st : MachineState) (h : C67 k m jj st) :
    Eventually (stepX) (fun st' => C67 k m (jj + 1) st' ∨ C261 k m st') st :=
  Eventually.bind (hs.s67 m hpre jj st h) fun st1 h1 =>
    Eventually.bind (kloop hs hpre st1 h1) fun st2 h2 =>
      Eventually.bind (hs.s135 m hpre jj 0 st2 h2) fun st3 h3 => by
        rcases h3 with ⟨-, h3⟩ | h3 | h3
        · refine Eventually.mono (hs.s135 m hpre jj 1 st3 h3) fun st4 h4 => ?_
          rcases h4 with ⟨h4, -⟩ | h4 | h4
          · exact absurd h4 (by decide)
          · exact .inl h4
          · exact .inr h4
        · exact .done _ (.inl h3)
        · exact .done _ (.inr h3)

/-- **The rounds**: from round `jj`'s head to the tail. -/
theorem rloop {jj : Nat} (st : MachineState) (h : C67 k m jj st) : Eventually (stepX) (C261 k m) st :=
  Sym.loop (fun n st => ∃ jj, n = 25 - jj ∧ C67 k m jj st)
    (fun _ st ⟨jj, hn, h⟩ => Eventually.mono (round hs hpre st h) fun st' h' =>
      h'.elim (fun h' => .inr ⟨_, by have := h.wr.lt; have := h'.wr.lt; omega, jj + 1, rfl, h'⟩) .inl)
    ⟨jj, rfl, h⟩

omit hpre in
/-- **The contract**, from the steps. -/
theorem spec : Spec (Host.addrOf k) Pre Post := fun m hpre =>
  Eventually.bind (hs.s0 m hpre) fun st1 h1 => by
    have ht : Eventually (stepX) (C261 k m) st1 := by
      rcases h1 with h1 | h1 | h1 | h1 | h1
      · exact .done _ h1
      · exact hs.s155 m hpre st1 h1
      · exact hs.s258 m hpre st1 h1
      · exact Eventually.bind (hs.s60 m hpre st1 h1) fun st2 h2 => rloop hs hpre st2 h2
      · exact tloop hs hpre st1 h1
    exact Eventually.bind ht fun st2 h2 => hs.s261 m hpre st2 h2

end

end X86.Pilot.PairValuesTask
