module

public import X86.Pilot.TransposeDispatch

/-!
# `Folded::transpose`'s dispatch family, bounded

`DispatchKit.Pre.disj` asks every two ranges `s1..e1`, `s2..e2` with `e1 ≤ s2` to have disjoint outputs, for every
`e2`. `TransposeDispatch.fam`'s outputs of a range past `n_tasks` wrap around the address space and meet the first
chunks, so its `Pre` cannot hold. `famB` is the same family with each range's outputs empty past `n_tasks`: on the
ranges a dispatch runs (`e ≤ n_tasks`) its entries, returns and join are `fam`'s (`taskIn_of`, `taskOut_to`,
`joined_of`), so `TransposeDispatch.tasks` and `rows` carry over (`tasksB`, `rowsB`).
-/

namespace X86.Pilot.TransposeDispatch

open X86 X86.Sym X86.Pilot.DispatchKit

@[expose] public section

/-- **The family, bounded by `n_tasks`.** -/
def famB : Family where
  S := 320
  ro := inp
  out := fun m s e p ↦ e ≤ nOf m ∧ InRange (rowA m s) (128 * (e - s)) p
  post := fam.post

section
variable {m m1 m1' : MachineData} {s e : Nat}

theorem taskIn_of (he : e ≤ nOf m) (h : TaskIn famB m s e m1) : TaskIn fam m s e m1 :=
  ⟨h.data, h.start, h.stop, h.stack, h.align, h.df,
    fun p hp ↦ h.shared p (hp.elim .inl fun hp ↦ .inr ⟨he, hp⟩),
    fun p hk hp ↦ h.apart p hk (hp.elim .inl fun hp ↦ .inr ⟨he, hp⟩)⟩

theorem taskOut_to (he : e ≤ nOf m) (h : TaskOut fam m s e m1 m1') : TaskOut famB m s e m1 m1' :=
  ⟨h.1, h.2.1.mono fun _ hp ↦ hp.elim (fun hp ↦ .inl ⟨he, hp⟩) .inr, h.2.2⟩

theorem taskOut_of (h : TaskOut famB m s e m1 m1') : TaskOut fam m s e m1 m1' :=
  ⟨h.1, h.2.1.mono fun _ hp ↦ hp.elim (fun hp ↦ .inl hp.2) .inr, h.2.2⟩

end

section
variable [XHostV]

/-- **`Tasks` of the bounded family** from `New_call_32`'s contract. -/
theorem tasksB {m : MachineData} {a : Int64} (h32 : Spec a NC32.Pre NC32.Post) (hc : callOf m = a) (hA : At m) :
    Tasks famB m := fun s e hs he m1 hm1 ↦
  Eventually.mono (tasks h32 hc hA s e hs he m1 (taskIn_of he hm1)) fun _ ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, taskOut_to he h3⟩

end

/-- The bounded family's join is `fam`'s. -/
theorem joined_of {m m' : MachineData} (h : Joined famB m m') : Joined fam m m' := by
  obtain ⟨ts, hts, hall⟩ := h
  refine ⟨ts, hts, fun t ht ↦ ?_⟩
  have he := (hts.1 t ht).2
  obtain ⟨m1, m1', hin, hout, hag⟩ := hall t ht
  exact ⟨m1, m1', taskIn_of he hin, taskOut_of hout, fun p hp ↦ hag p ⟨he, hp⟩⟩

/-- **Every chunk below `chunks`** on the bounded family's join. -/
theorem rowsB {m m' : MachineData} (hA : At m) (hj : Joined famB m m') : ∀ i, i < nOf m → RowAt m m'.dmem i :=
  rows hA (joined_of hj)

end

end X86.Pilot.TransposeDispatch
