module

public import X86.Pilot.ConstraintsProveCuts
public import X86.Pilot.StackOpenSpec

/-!
# `constraints::prove`: the steps and their composition

One `Prop` per step, from a cut to the next ones (each step's walks and calls listed), and the contract from them
(`spec`): every loop by `StackOpenSpec.loop_up` over its counter (the airs, the tables, a message's blocks, the `eq`
table's rows, the rounds). The callees' contracts are `Calls` (`ConstraintsProveCallees`' `eq_sums` not yet proved).
-/

namespace X86.Pilot.ConstraintsProveSteps

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveCallees
open X86.Pilot.ConstraintsProveDefs X86.Pilot.ConstraintsProveCuts
open X86.Pilot.StackOpenSpec (loop_up)
open X86.Code.F.Constraints_prove_cc680035 (code)

@[expose] public section

section
variable [XHostV] [AllocModel]

variable (k K Kc D : Nat)

/-- **The entry** (0 to 36, 44 or 71; walks `w0`, `w10`): the prologue, the arguments stored; two airs or more to
`n`'s loop, one to 44, none to 71 with the dangling tables `8`. -/
def EntryOk : Prop := Placed code k → Calls Kc D → ∀ m, Pre K Kc D m →
  Eventually stepX (fun st => C36 k K m 0 st ∨ C44 k K m st ∨ (nA m = 0 ∧ C71 k K m 8#64 st)) ⟨m, Host.addrOf k⟩

/-- **`n`'s loop** (36 to 36 or 44; `w36`). -/
def MaxOk : Prop := Placed code k → Calls Kc D → ∀ m, Pre K Kc D m → ∀ i st, C36 k K m i st →
  Eventually stepX (fun st' => C36 k K m (i + 1) st' ∨ C44 k K m st') st

/-- **The tables' block** (44 to 54; `w44`, `__rust_alloc`, `w50`). -/
def AllocOk : Prop := Placed code k → Calls Kc D → ∀ m, Pre K Kc D m → ∀ st, C44 k K m st →
  Eventually stepX (fun st' => ∃ tp, C54 k K m tp 0 st') st

/-- **A table built** (54 to 54 or 71; `w54`). -/
def InitOk : Prop := Placed code k → Calls Kc D → ∀ m, Pre K Kc D m → ∀ tp i st, C54 k K m tp i st →
  Eventually stepX (fun st' => C54 k K m tp (i + 1) st' ∨ C71 k K m tp st') st

/-- **The setup** (71 to 102, 766 or the return; `w71`, `eq_table`, `w83`, `from_elem`, `w86`, and without airs the
exit: `w812`, `free`, `w833`, `w834`): the `eq` table, `chi`, then the rounds, the evaluations (`n = 0`), or the
return (no airs). -/
def SetupOk : Prop := Placed code k → Calls Kc D → ∀ m, Pre K Kc D m → ∀ tp st, C71 k K m tp st →
  Eventually stepX (fun st' => C102 k K m tp 0 (rs0 (airsOf m) (zetaOf m)) st' ∨
    C766 k K m tp (rs0 (airsOf m) (zetaOf m)) 0 [] st' ∨ Done K m st') st

/-- **A round's head** (102 to 159; `w102`, `w156`): the round's shapes. -/
def RoundHeadOk : Prop := Placed code k → Calls Kc D → ∀ m, Pre K Kc D m → ∀ tp j s st, C102 k K m tp j s st →
  Eventually stepX (C159 k K m tp j s 0) st

/-- **A table's message, or the messages' end** (159 to 159, 366, 406, 512 or 520; `w159`, then for a joined table
`posix_memalign`, `w208`, `dispatch` of `expand`, `w236`, `unpack`, `w245`, `free`, `w251`, `__rust_alloc`, `w330`,
`dispatch` of `message_joined`, `w353`): a table that waits is skipped; a joined one expanded on its first round,
its sums by the pool; past the last table, `shrink_eq_high`. -/
def TableOk : Prop := Placed code k → Calls Kc D → ∀ m, Pre K Kc D m → ∀ tp j s t st, C159 k K m tp j s t st →
  Eventually stepX (fun st' => C159 k K m tp j s (t + 1) st' ∨ (∃ buf, C366 k K m tp j s t buf 0 st') ∨
    C406 k K m tp j s t st' ∨ (t = nA m ∧ (C512 k K m tp j s 0 st' ∨ C520 k K m tp j s st'))) st

/-- **A block's sums combined** (366 to 366 or 406; `w366`). -/
def CombineOk : Prop := Placed code k → Calls Kc D → ∀ m, Pre K Kc D m → ∀ tp j s t buf b st,
  C366 k K m tp j s t buf b st →
  Eventually stepX (fun st' => C366 k K m tp j s t buf (b + 1) st' ∨ C406 k K m tp j s t st') st

/-- **A message accumulated** (406 to 159; `w406`, `free`, `w413`, two `field::mul`s for `u` on the first round,
`w444`, `w451`, two for `p`, `w477`, `w486`, `w156`). -/
def AccumOk : Prop := Placed code k → Calls Kc D → ∀ m, Pre K Kc D m → ∀ tp j s t st, C406 k K m tp j s t st →
  Eventually stepX (C159 k K m tp j s (t + 1)) st

/-- **A row of `shrink_eq_high`** (512 to 512 or 520; `w512`). -/
def ShrinkOk : Prop := Placed code k → Calls Kc D → ∀ m, Pre K Kc D m → ∀ tp j s i st, C512 k K m tp j s i st →
  Eventually stepX (fun st' => C512 k K m tp j s (i + 1) st' ∨ C520 k K m tp j s st') st

/-- **The round polynomial and the challenge** (520 to 656; `w520`, `field::mul`, `F128::inv`, `field::mul`s, `w591`,
`add_round_poly`, `sample`, `poly_eval`, `field::mul` for `u`, `w634`): `h` sent, `r` sampled, the claim, `u` and
`chi[m]` written. -/
def PolyOk : Prop := Placed code k → Calls Kc D → ∀ m, Pre K Kc D m → ∀ tp j s st, C520 k K m tp j s st →
  Eventually stepX (fun st' => ∃ r, C656 k K m tp j s r 0 st') st

/-- **A table bound** (656 to 656, 102 or 766; `w656`, for a joined table the `div`, `w687`, `dispatch` of
`fold_state`, `w702`, at `m = 3` `unpack`, `w718`, `free`, `w722`; the weight's `field::mul`, `w735`; after the
last round `w86`'s tail). -/
def BindOk : Prop := Placed code k → Calls Kc D → ∀ m, Pre K Kc D m → ∀ tp j s r t st, C656 k K m tp j s r t st →
  Eventually stepX (fun st' => C656 k K m tp j s r (t + 1) st' ∨ C102 k K m tp (j + 1) (nextOf m j s r) st' ∨
    (j + 1 = nOf m ∧ C766 k K m tp (nextOf m j s r) 0 [] st')) st

/-- **A table's evaluations** (766 to 766 or 819; `w766`, `eq_sums`, `w775`, `add_scalars`, `w781`, `spec_extend`,
`w787`, `free`, `w791`; after the last table the result written and the `eq` table freed, `w812`). -/
def EvalOk : Prop := Placed code k → Calls Kc D → ∀ m, Pre K Kc D m → ∀ tp s t acc st, C766 k K m tp s t acc st →
  Eventually stepX (fun st' => (∃ acc', C766 k K m tp s (t + 1) acc' st') ∨ C819 k K m tp 0 st') st

/-- **A state freed** (819 to 819 or the return; `w819`, `free`, `w824`, then `free` of the tables, `w833`,
`w834`). -/
def FreeOk : Prop := Placed code k → Calls Kc D → ∀ m, Pre K Kc D m → ∀ tp t st, C819 k K m tp t st →
  Eventually stepX (fun st' => C819 k K m tp (t + 1) st' ∨ Done K m st') st

/-- **The steps**, together. -/
structure Steps : Prop where
  entry : EntryOk k K Kc D
  max : MaxOk k K Kc D
  alloc : AllocOk k K Kc D
  init : InitOk k K Kc D
  setup : SetupOk k K Kc D
  roundHead : RoundHeadOk k K Kc D
  table : TableOk k K Kc D
  combine : CombineOk k K Kc D
  accum : AccumOk k K Kc D
  shrink : ShrinkOk k K Kc D
  poly : PolyOk k K Kc D
  bind : BindOk k K Kc D
  eval : EvalOk k K Kc D
  free : FreeOk k K Kc D

/-! ## The composition -/

variable {k K Kc D}

section
variable (hs : Steps k K Kc D) (hp : Placed code k) (hc : Calls Kc D) {m : MachineData} (hpre : Pre K Kc D m)
include hs hp hc hpre

theorem maxLoop {i : Nat} {st : MachineState} (h : C36 k K m i st) : Eventually stepX (C44 k K m) st :=
  loop_up (N := nA m) (fun _ _ h => by have := h.lt; omega) (fun i st h => hs.max hp hc m hpre i st h) i st h

theorem initLoop {tp : BitVec 64} {i : Nat} {st : MachineState} (h : C54 k K m tp i st) :
    Eventually stepX (C71 k K m tp) st :=
  loop_up (N := nA m) (fun _ _ h => h.lt) (fun i st h => hs.init hp hc m hpre tp i st h) i st h

/-- From the entry to the tables built. -/
theorem toBuilt : Eventually stepX (fun st => ∃ tp, C71 k K m tp st) ⟨m, Host.addrOf k⟩ := by
  have hb : ∀ st, C44 k K m st → Eventually stepX (fun st => ∃ tp, C71 k K m tp st) st := fun st h =>
    Eventually.bind (hs.alloc hp hc m hpre st h) fun st' ⟨tp, h'⟩ =>
      Eventually.mono (initLoop hs hp hc hpre h') fun _ h'' => ⟨tp, h''⟩
  refine Eventually.bind (hs.entry hp hc m hpre) fun st h => ?_
  rcases h with h | h | ⟨_, h⟩
  · exact Eventually.bind (maxLoop hs hp hc hpre h) hb
  · exact hb st h
  · exact .done _ ⟨_, h⟩

theorem combineLoop {tp : BitVec 64} {j : Nat} {s : RS} {t : Nat} {buf : BitVec 64} {b : Nat} {st : MachineState}
    (h : C366 k K m tp j s t buf b st) : Eventually stepX (C406 k K m tp j s t) st :=
  loop_up (I := fun b st => C366 k K m tp j s t buf b st) (N := blocksOf (mOf m j)) (fun _ _ h => h.bl)
    (fun b st h => hs.combine hp hc m hpre tp j s t buf b st h) b st h

/-- A table, or the messages' end. -/
theorem tableStep {tp : BitVec 64} {j : Nat} {s : RS} {t : Nat} {st : MachineState} (h : C159 k K m tp j s t st) :
    Eventually stepX (fun st' => C159 k K m tp j s (t + 1) st' ∨
      (C512 k K m tp j s 0 st' ∨ C520 k K m tp j s st')) st := by
  have hacc : ∀ st, C406 k K m tp j s t st →
      Eventually stepX (fun st' => C159 k K m tp j s (t + 1) st' ∨ (C512 k K m tp j s 0 st' ∨
        C520 k K m tp j s st')) st :=
    fun st h => Eventually.mono (hs.accum hp hc m hpre tp j s t st h) fun _ h' => .inl h'
  refine Eventually.bind (hs.table hp hc m hpre tp j s t st h) fun st' h' => ?_
  rcases h' with h' | ⟨buf, h'⟩ | h' | ⟨_, h'⟩
  · exact .done _ (.inl h')
  · exact Eventually.bind (combineLoop hs hp hc hpre h') hacc
  · exact hacc st' h'
  · exact .done _ (.inr h')

theorem tableLoop {tp : BitVec 64} {j : Nat} {s : RS} {t : Nat} {st : MachineState} (h : C159 k K m tp j s t st) :
    Eventually stepX (fun st' => C512 k K m tp j s 0 st' ∨ C520 k K m tp j s st') st :=
  loop_up (I := fun t st => C159 k K m tp j s t st) (N := nA m + 1) (fun _ _ h => by have := h.le; omega)
    (fun t st h => tableStep hs hp hc hpre h) t st h

theorem shrinkLoop {tp : BitVec 64} {j : Nat} {s : RS} {i : Nat} {st : MachineState} (h : C512 k K m tp j s i st) :
    Eventually stepX (C520 k K m tp j s) st :=
  loop_up (I := fun i st => C512 k K m tp j s i st) (N := s.eqr.length / 2) (fun _ _ h => h.il)
    (fun i st h => hs.shrink hp hc m hpre tp j s i st h) i st h

theorem bindLoop {tp : BitVec 64} {j : Nat} {s : RS} {r : V} {t : Nat} {st : MachineState}
    (h : C656 k K m tp j s r t st) :
    Eventually stepX (fun st' => C102 k K m tp (j + 1) (nextOf m j s r) st' ∨
      (j + 1 = nOf m ∧ C766 k K m tp (nextOf m j s r) 0 [] st')) st :=
  loop_up (I := fun t st => C656 k K m tp j s r t st) (N := nA m) (fun _ _ h => h.tl)
    (fun t st h => Eventually.mono (hs.bind hp hc m hpre tp j s r t st h) fun _ h' =>
      h'.elim .inl fun h'' => .inr h'') t st h

/-- **A round**: from its head to the next one's, or after the last to the evaluations. -/
theorem roundStep {tp : BitVec 64} {j : Nat} {s : RS} {st : MachineState} (h : C102 k K m tp j s st) :
    Eventually stepX (fun st' => (∃ s', C102 k K m tp (j + 1) s' st') ∨ ∃ s', C766 k K m tp s' 0 [] st') st := by
  refine Eventually.bind (hs.roundHead hp hc m hpre tp j s st h) fun st1 h1 => ?_
  refine Eventually.bind (tableLoop hs hp hc hpre h1) fun st2 h2 => ?_
  have h3 : Eventually stepX (C520 k K m tp j s) st2 := h2.elim (shrinkLoop hs hp hc hpre) fun h => .done _ h
  refine Eventually.bind h3 fun st3 h3 => Eventually.bind (hs.poly hp hc m hpre tp j s st3 h3) fun st4 ⟨r, h4⟩ => ?_
  exact Eventually.mono (bindLoop hs hp hc hpre h4) fun _ h' =>
    h'.elim (fun h => .inl ⟨_, h⟩) fun h => .inr ⟨_, h.2⟩

theorem roundLoop {tp : BitVec 64} {j : Nat} {s : RS} {st : MachineState} (h : C102 k K m tp j s st) :
    Eventually stepX (fun st' => ∃ s', C766 k K m tp s' 0 [] st') st :=
  loop_up (I := fun j st => ∃ s, C102 k K m tp j s st) (N := nOf m) (fun _ _ ⟨_, h⟩ => h.lt)
    (fun _ _ ⟨_, h⟩ => roundStep hs hp hc hpre h) j st ⟨s, h⟩

theorem evalLoop {tp : BitVec 64} {s : RS} {t : Nat} {acc : List V} {st : MachineState}
    (h : C766 k K m tp s t acc st) : Eventually stepX (C819 k K m tp 0) st :=
  loop_up (I := fun t st => ∃ acc, C766 k K m tp s t acc st) (N := nA m) (fun _ _ ⟨_, h⟩ => h.tl)
    (fun t st ⟨acc, h⟩ => hs.eval hp hc m hpre tp s t acc st h) t st ⟨acc, h⟩

theorem freeLoop {tp : BitVec 64} {t : Nat} {st : MachineState} (h : C819 k K m tp t st) :
    Eventually stepX (Done K m) st :=
  loop_up (I := fun t st => C819 k K m tp t st) (N := nA m) (fun _ _ h => h.tl)
    (fun t st h => hs.free hp hc m hpre tp t st h) t st h

/-- From the evaluations to the return. -/
theorem fromEvals {tp : BitVec 64} {s : RS} {st : MachineState} (h : C766 k K m tp s 0 [] st) :
    Eventually stepX (Done K m) st :=
  Eventually.bind (evalLoop hs hp hc hpre h) fun _ h' => freeLoop hs hp hc hpre h'

end

/-- **The contract from the steps.** -/
theorem spec (hp : Placed code k) (hc : Calls Kc D) (hs : Steps k K Kc D) :
    Spec (Host.addrOf k) (Pre K Kc D) (Post K) := by
  intro m hpre
  have hdone : ∀ st, Done K m st → st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post K m st.data :=
    fun _ h => h
  refine Eventually.mono ?_ hdone
  refine Eventually.bind (toBuilt hs hp hc hpre) fun st1 ⟨tp, h1⟩ => ?_
  refine Eventually.bind (hs.setup hp hc m hpre tp st1 h1) fun st2 h2 => ?_
  rcases h2 with h2 | h2 | h2
  · exact Eventually.bind (roundLoop hs hp hc hpre h2) fun _ ⟨_, h3⟩ => fromEvals hs hp hc hpre h3
  · exact fromEvals hs hp hc hpre h2
  · exact .done _ h2

end

end

end X86.Pilot.ConstraintsProveSteps
