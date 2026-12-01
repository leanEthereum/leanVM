module

public import X86.Pilot.LogBelowExit
public import X86.Pilot.LogBelowTurn
public import X86.Pilot.LogBelowJoin

/-!
# Pilot: `cpu::hints::GPow::log_below`

`log_below(&mut self, x, bound)` (`LogBelowDefs`): the entry and `index.get(x)` (`entry`), the lookup's outcome
(`look`); the resolve loop over turns `j < 64` (`step30`: `coarse.get(y)`, `step35`), a cut by `Sym.loop` with the
remaining turns as measure; `dlog` (`dlogCall`, `step59`); the join (`step67`: `note(K)`, `step73`); the exit (`exit`).
-/

namespace X86.Pilot.LogBelow

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.GPowX X86.Pilot.ExtKit X86.Cfg X86.Code.F.Log_below_bcb8c248

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- From the join, the return. -/
theorem fromJoin {k : Nat} (hp : Placed code k) (hnote : Spec (Labels.label noteL) GPowN.Pre GPowN.Post)
    {m : MachineData} (hpre : Pre m) {K : Nat} {st : MachineState} (h : At67 k m K st) :
    Eventually (stepX) (Ret m) st :=
  Eventually.bind (step67 hp hnote hpre h) fun _ h1 => h1.elim (exit hp hpre) fun h73 =>
    Eventually.bind (step73 hp hpre h73) fun _ => exit hp hpre

/-- From `dlog`'s return, the return. -/
theorem fromDlog {k : Nat} (hp : Placed code k) (hnote : Spec (Labels.label noteL) GPowN.Pre GPowN.Post)
    {m : MachineData} (hpre : Pre m) {st : MachineState} (h : At59 k m st) : Eventually (stepX) (Ret m) st :=
  Eventually.bind (step59 hp hpre h) fun _ h1 => h1.elim (exit hp hpre) fun ⟨_, h67⟩ => fromJoin hp hnote hpre h67

/-- **The resolve loop**: from the head at turn `j`, the return. -/
theorem loop30 {k : Nat} (hp : Placed code k) (hget : Spec (Labels.label getL) WordMapGet.Pre WordMapGet.Post)
    (hdlog : Spec (Labels.label dlogL) Dlog.Pre Dlog.Post) (hnote : Spec (Labels.label noteL) GPowN.Pre GPowN.Post)
    {m : MachineData} (hpre : Pre m) {j : Nat} {y : BitVec 64} {st : MachineState} (h : At30 k m j y st) :
    Eventually (stepX) (Ret m) st :=
  Sym.loop (fun n st => ∃ j y, n = 64 - j ∧ At30 k m j y st) (fun _ st ⟨j, y, hn, h⟩ =>
    Eventually.bind (step30 hp hget hpre h) fun st1 h1 =>
      Eventually.bind (step35 hp hdlog hpre h1) fun st2 h2 => by
        rcases h2 with ⟨K, h67⟩ | h30 | h59
        · exact Eventually.mono (fromJoin hp hnote hpre h67) fun _ h => .inl h
        · have := h30.lt
          exact .done _ (.inr ⟨64 - (j + 1), by omega, j + 1, _, rfl, h30⟩)
        · exact Eventually.mono (fromDlog hp hnote hpre h59) fun _ h => .inl h) ⟨j, y, rfl, h⟩

/-- **The contract**: placed anywhere, `log_below` returns the model's result (`resM`), the `GPow` as after
`note(notedM)` (`MemPost`), given `WordMap::get`'s, `dlog`'s and `note`'s contracts. -/
theorem spec {k : Nat} (hp : Placed code k) (hget : Spec (Labels.label getL) WordMapGet.Pre WordMapGet.Post)
    (hdlog : Spec (Labels.label dlogL) Dlog.Pre Dlog.Post) (hnote : Spec (Labels.label noteL) GPowN.Pre GPowN.Post) :
    Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  refine Eventually.bind (entry hp hget hpre) fun st h => ?_
  refine Eventually.bind (look hp hpre h) fun st1 h1 => ?_
  rcases h1 with h77 | h30
  · exact exit hp hpre h77
  · exact loop30 hp hget hdlog hnote hpre h30

end

end

end X86.Pilot.LogBelow
