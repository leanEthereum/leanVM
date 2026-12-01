module

public import X86.Pilot.PSumCuts

/-!
# `sumcheck::product_sumcheck`: the contract from the steps

The loops: the elements' (`At64`, measure `width - j`) inside the chunks' (`At62`, measure the chunks left) inside the
rounds' (`At32`, measure the fuel); every other step runs once a round.
-/

namespace X86.Pilot.PSumSpec

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PSumDefs X86.Pilot.PSumCuts

@[expose] public section

variable [AllocModel] [XHostV] {k : Nat}

/-- **A chunk's elements**, from its first to the next chunk or the sums' end. -/
theorem elems (hs : Steps k) {m : MachineData} (hpre : Pre m) {g : G} {c : Nat} :
    ∀ {st : MachineState}, At64 k m g c 0 st →
      Eventually stepX (fun st' => At62 k m g (c + 1) st' ∨ At142 k m g st') st := by
  intro st h
  refine Sym.loop (fun n st => ∃ j, wOf m - j = n ∧ At64 k m g c j st) (fun n st ⟨j, hn, hA⟩ => ?_) ⟨0, rfl, h⟩
  refine Eventually.mono (hs.elem m g c j st hpre hA) fun st' h' => ?_
  rcases h' with h' | h' | h'
  · have := hA.jlt
    exact .inr ⟨wOf m - (j + 1), by omega, j + 1, rfl, h'⟩
  · exact .inl (.inl h')
  · exact .inl (.inr h')

/-- **The sums**, from the chunks' first head to their end. -/
theorem chunks (hs : Steps k) {m : MachineData} (hpre : Pre m) {g : G} :
    ∀ {st : MachineState}, At62 k m g 0 st → Eventually stepX (At142 k m g) st := by
  intro st h
  refine Sym.loop (fun n st => ∃ c, nch m g - c = n ∧ At62 k m g c st) (fun n st ⟨c, hn, hA⟩ => ?_) ⟨0, rfl, h⟩
  refine Eventually.bind (hs.chunk m g c st hpre hA) fun st1 h1 => Eventually.mono (elems hs hpre h1) fun st' h' => ?_
  rcases h' with h' | h'
  · have := hA.lt
    exact .inr ⟨nch m g - (c + 1), by omega, c + 1, rfl, h'⟩
  · exact .inl h'

/-- **A round**: from its head to the next round's head or the return. -/
theorem round (hs : Steps k) {m : MachineData} (hpre : Pre m) {g : G} {st : MachineState} (h : At32 k m g st) :
    Eventually stepX (fun st' => (∃ c, At32 k m (nx m g c) st') ∨ Done m st') st := by
  refine Eventually.bind (hs.head m g st hpre h) fun st1 h1 => ?_
  have h142 : Eventually stepX (At142 k m g) st1 := by
    rcases h1 with h1 | h1
    · exact chunks hs hpre h1
    · exact .done _ h1
  refine Eventually.bind h142 fun st2 h2 => ?_
  refine Eventually.bind (hs.mul1 m g st2 hpre h2) fun st3 h3 => ?_
  refine Eventually.bind (hs.mul2 m g st3 hpre h3) fun st4 h4 => ?_
  refine Eventually.bind (hs.arp m g st4 hpre h4) fun st5 h5 => ?_
  refine Eventually.bind (hs.smp m g st5 hpre h5) fun st6 ⟨c, h6⟩ => ?_
  refine Eventually.bind (hs.push m g c st6 hpre h6) fun st7 h7 => ?_
  refine Eventually.bind (hs.foldA m g c st7 hpre h7) fun st8 h8 => ?_
  refine Eventually.bind (hs.freeA m g c st8 hpre h8) fun st9 h9 => ?_
  refine Eventually.bind (hs.foldB m g c st9 hpre h9) fun st10 h10 => ?_
  refine Eventually.bind (hs.freeB m g c st10 hpre h10) fun st11 h11 => ?_
  refine Eventually.mono (hs.tail m g c st11 hpre h11) fun st' h' => ?_
  rcases h' with h' | h'
  · exact .inl ⟨c, h'⟩
  · exact .inr h'

omit [AllocModel] [XHostV] in
/-- A round's fuel is positive. -/
theorem fuel_pos {m : MachineData} {g : G} (h : GOk m g) : 0 < g.f := by
  have := h.gt
  have := h.alen
  omega

/-- **The contract from the steps.** -/
theorem spec_of (hs : Steps k) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  refine Eventually.bind (hs.entry m hpre) fun st h => ?_
  rcases h with h | h
  · refine Eventually.mono (Sym.loop (Q := Done m) (fun n st => ∃ g, g.f = n ∧ At32 k m g st)
      (fun n st ⟨g, hn, hA⟩ => Eventually.mono (round hs hpre hA) fun st' h' => ?_) ⟨g0 m, rfl, h⟩)
      fun st' h' => h'
    rcases h' with ⟨c, h'⟩ | h'
    · have := fuel_pos hA.rd.gk
      exact .inr ⟨g.f - 1, by omega, nx m g c, rfl, h'⟩
    · exact .inl h'
  · exact .done _ h

end

end X86.Pilot.PSumSpec
