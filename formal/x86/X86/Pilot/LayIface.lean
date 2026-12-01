module

public import X86.Pilot.LayP55

/-!
# `AdditiveNttF64::layers`: the steps and their composition

One `Prop` per step between cuts (`EntryOk`, `S72Ok`, `S133Ok`, `S146Ok`, `FinOk`; 55 to 72 is `l55`), and the
contract from them by the loops (`spec_of`): the pairs' candidates (`2^g - j`), the layers (`g - i`), a chunk's pairs
(`|P| - p`), the chunks (`nc - c`).
-/

namespace X86.Pilot.Lay

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Code.F.Layers_5895b2a7

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- From the entry: layer 0's head, or (`g = 0`) the first chunk or the end. -/
def EntryOk (k : Nat) (m : MachineData) : Prop :=
  Eventually (stepX) (fun st => (∃ pb, At55 k m pb 0 st) ∨ (∃ pb, At133 k m pb 0 st) ∨ ∃ pb, At183 k m pb st)
    ⟨m, Host.addrOf k⟩

/-- A candidate: the next, the next layer, or past the last layer the first chunk or the end. -/
def S72Ok (k : Nat) (m : MachineData) : Prop :=
  ∀ pb i j st, At72 k m pb i j st → Eventually (stepX) (fun st' => At72 k m pb i (j + 1) st' ∨
    At55 k m pb (i + 1) st' ∨ At133 k m pb 0 st' ∨ At183 k m pb st') st

/-- A chunk's head: its first pair, or (no pair) the next chunk or the end. -/
def S133Ok (k : Nat) (m : MachineData) : Prop :=
  ∀ pb c st, At133 k m pb c st → Eventually (stepX) (fun st' => At146 k m pb c 0 st' ∨ At133 k m pb (c + 1) st' ∨
    At183 k m pb st') st

/-- A pair's butterfly over a chunk: the next pair, the next chunk or the end. -/
def S146Ok (k : Nat) (m : MachineData) : Prop :=
  ∀ pb c p st, At146 k m pb c p st → Eventually (stepX) (fun st' => At146 k m pb c (p + 1) st' ∨
    At133 k m pb (c + 1) st' ∨ At183 k m pb st') st

/-- The end: `pairs` freed, the return. -/
def FinOk (k : Nat) (m : MachineData) : Prop := ∀ pb st, At183 k m pb st → Eventually (stepX) (Ret m) st

/-- **A layer's candidates**: from 72 to the next layer's head, the first chunk or the end. -/
theorem layer72 {k : Nat} {m : MachineData} (h72 : S72Ok k m) {pb : BitVec 64} {i j : Nat} {st : MachineState}
    (hA : At72 k m pb i j st) :
    Eventually (stepX) (fun st' => At55 k m pb (i + 1) st' ∨ At133 k m pb 0 st' ∨ At183 k m pb st') st :=
  Sym.loop (fun c st => ∃ j, c = 2 ^ gOf m - j ∧ At72 k m pb i j st)
    (fun _ st ⟨j, hc, hA⟩ => Eventually.mono (h72 pb i j st hA) fun st' h' => by
      rcases h' with h' | h'
      · have := h'.jle
        exact .inr ⟨2 ^ gOf m - (j + 1), by omega, j + 1, rfl, h'⟩
      · exact .inl h') ⟨j, rfl, hA⟩

/-- **The pairs**: from layer `i`'s head to the first chunk or the end. -/
theorem layers55 {k : Nat} (hp : Placed code k) {m : MachineData} (h : Pre m) (h72 : S72Ok k m) {pb : BitVec 64}
    {i : Nat} {st : MachineState} (hA : At55 k m pb i st) :
    Eventually (stepX) (fun st' => At133 k m pb 0 st' ∨ At183 k m pb st') st :=
  Sym.loop (fun c st => ∃ i, c = gOf m - i ∧ At55 k m pb i st)
    (fun _ st ⟨i, hc, hA⟩ => Eventually.mono (Eventually.bind (l55 hp h hA) fun _ h' => layer72 h72 h')
      fun st' h' => by
        rcases h' with h' | h'
        · have := h'.lt
          have := hA.lt
          exact .inr ⟨gOf m - (i + 1), by omega, i + 1, rfl, h'⟩
        · exact .inl h') ⟨i, rfl, hA⟩

/-- **A chunk's pairs**: from pair `p` to the next chunk or the end. -/
theorem chunk146 {k : Nat} {m : MachineData} (h146 : S146Ok k m) {pb : BitVec 64} {c p : Nat} {st : MachineState}
    (hA : At146 k m pb c p st) : Eventually (stepX) (fun st' => At133 k m pb (c + 1) st' ∨ At183 k m pb st') st :=
  Sym.loop (fun n st => ∃ p, n = (P m).length - p ∧ At146 k m pb c p st)
    (fun _ st ⟨p, hc, hA⟩ => Eventually.mono (h146 pb c p st hA) fun st' h' => by
      rcases h' with h' | h'
      · have := h'.plt
        exact .inr ⟨(P m).length - (p + 1), by omega, p + 1, rfl, h'⟩
      · exact .inl h') ⟨p, rfl, hA⟩

/-- **The chunks**: from chunk `c`'s head to the end. -/
theorem chunks133 {k : Nat} {m : MachineData} (h133 : S133Ok k m) (h146 : S146Ok k m) {pb : BitVec 64} {c : Nat}
    {st : MachineState} (hA : At133 k m pb c st) : Eventually (stepX) (At183 k m pb) st :=
  Sym.loop (Q := At183 k m pb) (fun n st => ∃ c, n = ncOf m - c ∧ At133 k m pb c st)
    (fun _ st ⟨c, hc, hA⟩ => by
      have hlt := hA.lt
      have next : ∀ st', (At133 k m pb (c + 1) st' ∨ At183 k m pb st') →
          (At183 k m pb st' ∨ ∃ n', n' < ncOf m - c ∧ ∃ c', n' = ncOf m - c' ∧ At133 k m pb c' st') := fun st' h' =>
        h'.elim (fun h' => .inr ⟨ncOf m - (c + 1), by have := h'.lt; omega, c + 1, rfl, h'⟩) .inl
      subst hc
      refine Eventually.bind (h133 pb c st hA) fun st1 h1 => ?_
      rcases h1 with h1 | h1
      · exact Eventually.mono (chunk146 h146 h1) next
      · exact .done _ (next _ h1)) ⟨c, rfl, hA⟩

/-- **The contract from the steps.** -/
theorem spec_of {k : Nat} (hp : Placed code k)
    (hs : ∀ m, Pre m → EntryOk k m ∧ S72Ok k m ∧ S133Ok k m ∧ S146Ok k m ∧ FinOk k m) :
    Spec (Host.addrOf k) Pre Post := by
  intro m h
  obtain ⟨he, h72, h133, h146, hfin⟩ := hs m h
  have toEnd : ∀ pb st, At133 k m pb 0 st ∨ At183 k m pb st → Eventually (stepX) (Ret m) st := fun pb st h1 =>
    h1.elim (fun h1 => Eventually.bind (chunks133 h133 h146 h1) fun st2 h2 => hfin pb st2 h2) (hfin pb st)
  refine Eventually.bind he fun st1 h1 => ?_
  rcases h1 with ⟨pb, h1⟩ | ⟨pb, h1⟩ | ⟨pb, h1⟩
  · exact Eventually.bind (layers55 hp h h72 h1) fun st2 h2 => toEnd pb st2 h2
  · exact toEnd pb st1 (.inl h1)
  · exact toEnd pb st1 (.inr h1)

end

end

end X86.Pilot.Lay
