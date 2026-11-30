module

public import X86.Pilot.DlogEntry
public import X86.Pilot.DlogBabyStep
public import X86.Pilot.DlogFill
public import X86.Pilot.DlogTailStep

/-!
# Pilot: `cpu::hints::GPow::dlog`

`dlog(&mut self, x, nbits)`, baby-step giant-step (`DlogDefs`, model `DlogModel`). The entry (`entry`); without a box
the baby steps, a loop over `j < 2^17` (`goiStep`: `get_or_insert(g^j, j)`, `bStep`), then `F64::inv` (in `bStep`),
`malloc(40)` (`mallocStep`) and the box (`fillStep`); then the giant steps, a loop over `a < 2^shOf nbits` (`preStep`,
`getStep`: `get(y)`, `tailStep`), each a cut by `Sym.loop` with the remaining count as measure.
-/

namespace X86.Pilot.Dlog

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.GetOrInsert X86.Pilot.GPowX X86.Cfg X86.Code.F.Dlog
  X86.Pilot.MallocKit

@[expose] public section

section
variable [AllocModel] [Host]

/-- **The baby steps**: from the head at turn `j`, the box's head. -/
theorem babyLoop {k : Nat} (hp : Placed code k)
    (hgoi : Spec (Labels.label goiL) GetOrInsert.Pre GetOrInsert.PostNz)
    (hinv : Spec (Labels.label invL) F64Inv.Pre F64Inv.Post)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (NonNull Alloc.MallocPost)) {m : MachineData}
    (hpre : Pre m) {j : Nat} {st : MachineState} (h : At22 k m j st) : Eventually (step1 Host.exe) (At46 k m) st :=
  Sym.loop (fun n st => ∃ j, n = nBaby - j ∧ At22 k m j st) (fun _ st ⟨j, hn, h⟩ =>
    Eventually.bind (goiStep hp hgoi hpre h) fun st1 h1 =>
      Eventually.bind (bStep hp hinv hpre h1) fun st2 h2 => by
        rcases h2 with h22 | h36
        · have := h22.lt
          exact .done _ (.inr ⟨nBaby - (j + 1), by omega, j + 1, rfl, h22⟩)
        · exact Eventually.mono (Eventually.bind (mallocStep hp hmal hpre h36) fun st3 h3 => fillStep hp hpre h3)
            fun _ h => .inl h) ⟨j, rfl, h⟩

/-- **The giant steps**: from the head at step `a`, the return. -/
theorem giantLoop {k : Nat} (hp : Placed code k) (hget : Spec (Labels.label getL) WordMapGet.Pre WordMapGet.Post)
    {m : MachineData} (hpre : Pre m) {B : BitVec 64} {a : Nat} {y : BitVec 64} {st : MachineState}
    (h : At54 k m B a y st) : Eventually (step1 Host.exe) (Ret m) st :=
  Sym.loop (fun n st => ∃ a y, n = 2 ^ shOf (nbOf m) - a ∧ At54 k m B a y st) (fun _ st ⟨a, y, hn, h⟩ =>
    Eventually.bind (getStep hp hget hpre h) fun st1 h1 =>
      Eventually.mono (tailStep hp hpre h1) fun _ h2 => h2.imp id fun h54 => by
        have := h54.lt
        exact ⟨2 ^ shOf (nbOf m) - (a + 1), by omega, a + 1, _, rfl, h54⟩) ⟨a, y, rfl, h⟩

/-- **The contract**: placed anywhere, `dlog` returns the model's result (`dlogM`) with a box, given
`get_or_insert`'s (nonnull table), `F64::inv`'s, `malloc`'s (nonnull) and `get`'s contracts. -/
theorem spec {k : Nat} (hp : Placed code k)
    (hgoi : Spec (Labels.label goiL) GetOrInsert.Pre GetOrInsert.PostNz)
    (hinv : Spec (Labels.label invL) F64Inv.Pre F64Inv.Post)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (NonNull Alloc.MallocPost))
    (hget : Spec (Labels.label getL) WordMapGet.Pre WordMapGet.Post) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  refine Eventually.bind (entry hp hpre) fun st h => ?_
  have h46 : Eventually (step1 Host.exe) (At46 k m) st := by
    rcases h with h22 | h46
    · exact babyLoop hp hgoi hinv hmal hpre h22
    · exact .done _ h46
  exact Eventually.bind h46 fun st2 h2 =>
    Eventually.bind (preStep hp hpre h2) fun st3 h3 => giantLoop hp hget hpre h3

end

end

end X86.Pilot.Dlog
