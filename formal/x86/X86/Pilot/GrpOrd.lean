module

public import X86.Pilot.GrpOrdEnd4

/-!
# Pilot: `child::group_order`, each run of one group in the stacking order as `count(group)`

`group_order(members)` (`crates/aggregation/src/child.rs`): `order` allocated (`GrpOrdEntry`), filled by the insertion
sort (`GrpOrdOuter`, `GrpOrdTurn`, `GrpOrdAdv`; the model `srt`), `runs` allocated (`GrpOrdAlloc4`), one
`count(group)` per run (`GrpOrdRuns7`; the model `runs`), `order` freed and `runs` returned (`GrpOrdEnd4`). The
precondition holds the final `assert_eq` (`Pre.runsOk`); the pushes never grow their vectors.
-/

namespace X86.Pilot.GrpOrd

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Child_group_order_2b94b1a9

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- **The insertion**: from its head at `j` to 88. -/
theorem insertion {k : Nat} (hp : Placed code k) {m : MachineData} (h : Pre m) {ob : BitVec 64} {i j : Nat}
    {st : MachineState} (hA : At64 k m ob i j st) : Eventually (stepX) (At88 k m ob i) st :=
  Sym.loop (Q := At88 k m ob i) (fun c st => ∃ j, c = j ∧ At64 k m ob i j st)
    (fun _ st ⟨j, hc, hA⟩ => Eventually.mono (inner hp h hA) fun st' h' =>
      h'.elim (fun h' => .inr ⟨j - 1, by have := hA.j1; omega, j - 1, rfl, h'⟩) .inl) ⟨j, rfl, hA⟩

/-- **A member sorted**: from the sort's head at `i` to the head at `i + 1` or 103. -/
theorem sortTurn {k : Nat} (hp : Placed code k) {m : MachineData} (h : Pre m) {ob : BitVec 64} {i : Nat}
    {st : MachineState} (hA : At33 k m ob i st) :
    Eventually (stepX) (fun st' => At33 k m ob (i + 1) st' ∨ At103 k m ob st') st :=
  Eventually.bind (outer hp h hA) fun st1 h1 => by
    rcases h1 with h88 | h64
    · exact adv hp h h88
    · exact Eventually.bind (insertion hp h h64) fun _ h88 => adv hp h h88

/-- **The sort**: from its head at `i` to 103. -/
theorem sorted {k : Nat} (hp : Placed code k) {m : MachineData} (h : Pre m) {ob : BitVec 64} {i : Nat}
    {st : MachineState} (hA : At33 k m ob i st) : Eventually (stepX) (At103 k m ob) st :=
  Sym.loop (Q := At103 k m ob) (fun c st => ∃ i, c = nOf m - i ∧ At33 k m ob i st)
    (fun _ st ⟨i, hc, hA⟩ => Eventually.mono (sortTurn hp h hA) fun st' h' =>
      h'.elim (fun h' => .inr ⟨nOf m - (i + 1), by have := hA.lt; omega, i + 1, rfl, h'⟩) .inl) ⟨i, rfl, hA⟩

/-- **The runs**: from their head at `i` to 180. -/
theorem runsDone {k : Nat} (hp : Placed code k) (hgp : Spec (Labels.label gpL) GPow.Pre GPow.Post) {m : MachineData}
    (h : Pre m) {ob rb : BitVec 64} {i : Nat} {st : MachineState} (hA : At146 k m ob rb i st) :
    Eventually (stepX) (At180 k m ob rb) st :=
  Sym.loop (Q := At180 k m ob rb) (fun c st => ∃ i, c = nOf m - i ∧ At146 k m ob rb i st)
    (fun _ st ⟨i, hc, hA⟩ => Eventually.mono (runsTurn hp hgp h hA) fun st' h' =>
      h'.elim (fun h' => .inr ⟨nOf m - (i + 1), by have := hA.lt; omega, i + 1, rfl, h'⟩) .inl) ⟨i, rfl, hA⟩

/-- **The contract**: placed anywhere, given `__rust_alloc`'s (nonnull), `g_pow`'s and `free`'s contracts. -/
theorem spec {k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post))
    (hgp : Spec (Labels.label gpL) GPow.Pre GPow.Post)
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) : Spec (Host.addrOf k) Pre Post := by
  intro m h
  have toEnd : ∀ ob st, At103 k m ob st → Eventually (stepX) (Ret m) st := fun ob st h103 =>
    Eventually.bind (alloc hp hra h h103) fun st1 h1 => by
      rcases h1 with ⟨rb, h146⟩ | ⟨rb, h180⟩
      · exact Eventually.bind (runsDone hp hgp h h146) fun _ h180 => fin hp hfree h h180
      · exact fin hp hfree h h180
  refine Eventually.bind (entry hp hra h) fun st1 h1 => ?_
  rcases h1 with ⟨ob, h103⟩ | ⟨ob, h33⟩
  · exact toEnd ob st1 h103
  · exact Eventually.bind (sorted hp h h33) fun st2 h103 => toEnd ob st2 h103

end

end

end X86.Pilot.GrpOrd
