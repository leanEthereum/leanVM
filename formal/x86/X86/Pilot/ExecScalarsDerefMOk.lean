module

public import X86.Pilot.ExecScalarsDerefMPow

/-!
# `cpu::execute::execute_scalars`: the `DEREF` mode's write

`derefModeOk`: `DerefModeOk` from `m0` (the dispatch), `p1`/`p2` (`Pc`), `f1`/`f2` (`Fp`), `mq` (to `DQ`), and the
`Cell` mode as `DerefCellOk`, under `put`'s and `note`'s contracts and the laws `NoteLaw`, `PowLaw`.
-/

namespace X86.Pilot.ExecScalarsDerefM

open X86 X86.Cfg X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts
open X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDerefDefs X86.Code.F.Execute_execute_scalars

@[expose] public section

theorem map_ok {ε α β : Type} {f : α → β} {x : Except ε α} {y : β} (h : f <$> x = .ok y) :
    ∃ a, x = .ok a ∧ f a = y := by
  cases x with
  | error e => exact absurd h (by simp [Functor.map, Except.map])
  | ok a => exact ⟨a, rfl, by simpa [Functor.map, Except.map] using h⟩

variable [AllocModel] [XHost]

/-- **The mode's write**, the `Cell` mode given. -/
theorem derefModeOk {S : Sem} (GR : GRep S) {k : Nat} (hp : Placed code k) (hput : PutSpec) (hnote : NoteSpec GR)
    (hnl : NoteLaw GR) (hpl : PowLaw GR) (hcell : DerefCellOk GR k) : DerefModeOk GR k := by
  intro m s st a1 a2 o3 md m1 g1 mq gq hX h3 hd
  refine m0 GR hp hX h3 (fun h1 st1 hP => ?_) (fun h2 st1 hF => ?_) (fun h1 h2 st1 hC => ?_)
  · subst h1
    simp only [derefMode, show (1 : Nat) ≠ 2 by decide, ↓reduceIte] at hd
    obtain ⟨mq', hpt, he⟩ := map_ok hd
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact (p1 GR hp hnote hP).bind fun _ hPn => (p2 GR hp hput hnl hpl hPn hpt).bind fun _ hQ => mq GR hp hQ
  · subst h2
    simp only [derefMode, ↓reduceIte] at hd
    obtain ⟨mq', hpt, he⟩ := map_ok hd
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact (f1 GR hp hnote hF).bind fun _ hFn => (f2 GR hp hput hnl hpl hFn hpt).bind fun _ hQ => mq GR hp hQ
  · refine hcell m s st1 a1 a2 (s.fp + o3) m1 g1 mq gq hC ?_
    rw [← hd]
    unfold derefMode
    simp only [h1, h2, show (0 : Nat) ≠ 2 by decide, show (0 : Nat) ≠ 1 by decide, ↓reduceIte]

end

end X86.Pilot.ExecScalarsDerefM
