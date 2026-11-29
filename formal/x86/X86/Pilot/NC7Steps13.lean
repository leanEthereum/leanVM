module

public import X86.Pilot.NC7Steps10
public import X86.Pilot.NC7Steps12

/-!
# `New_call_7`: the committed inputs' loops

The row turns (`kturns`, over `64 - i`), a block (`kblock`), the blocks (`kblocks`, over `8 - w`) and the lanes
(`klanes`, over `25 - l`): from the lane head 111 to the inputs' end 238.
-/

namespace X86.Pilot.NC7Steps13

open X86.Sym X86.Code.F.New_call_7 X86.Pilot.NC7Inv1 X86.Pilot.NC7Steps4 X86.Pilot.NC7Steps8 X86.Pilot.NC7Steps9
  X86.Pilot.NC7Steps10 X86.Pilot.NC7Steps11 X86.Pilot.NC7Steps12

@[expose] public section

variable [Host] [AllocModel]

/-- **The row turns**: from row `i`, to 145. -/
theorem kturns {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreA m) {g : Nat} {sP uP : BitVec 64}
    {l w i : Nat} (st : MachineState) (hK : K137 k m g sP uP l w i st) :
    Eventually (step1 Host.exe) (K145 k m g sP uP l w) st :=
  Sym.loop (Q := K145 k m g sP uP l w) (fun n st => ∃ i, K137 k m g sP uP l w i st ∧ n = 64 - i)
    (fun _ st ⟨i, hK, hn⟩ => Eventually.mono (k137 hp hpre st hK) fun _ h => h.elim
      (fun h' => .inr ⟨64 - (i + 1), by have := h'.i64; omega, i + 1, h', rfl⟩) .inl) ⟨i, hK, rfl⟩

/-- **A committed block**: its rows read and transposed into the state; the next block, lane or the end. -/
theorem kblock {k : Nat} (hp : Placed code k) (htr : Spec (Labels.label trL) Transpose64.Pre Transpose64.Post)
    {m : MachineData} (hpre : PreA m) {g : Nat} {sP uP : BitVec 64} {l w : Nat} (st : MachineState)
    (hK : K121 k m g sP uP l w st) :
    Eventually (step1 Host.exe) (fun st' => K121 k m g sP uP l (w + 1) st' ∨ K111 k m g sP uP (l + 1) st' ∨
      A238 k m g sP uP st') st :=
  Eventually.bind (k121 hp hpre st hK) fun s1 h1 =>
  Eventually.bind (kturns hp hpre s1 h1) fun s2 h2 =>
  Eventually.bind (k145 hp htr hpre s2 h2) fun s3 h3 =>
  k150 hp hpre s3 h3

/-- **The blocks of a lane**: from block `w`, to the next lane or the end. -/
theorem kblocks {k : Nat} (hp : Placed code k) (htr : Spec (Labels.label trL) Transpose64.Pre Transpose64.Post)
    {m : MachineData} (hpre : PreA m) {g : Nat} {sP uP : BitVec 64} {l w : Nat} (st : MachineState)
    (hK : K121 k m g sP uP l w st) :
    Eventually (step1 Host.exe) (fun st' => K111 k m g sP uP (l + 1) st' ∨ A238 k m g sP uP st') st :=
  Sym.loop (Q := fun st' => K111 k m g sP uP (l + 1) st' ∨ A238 k m g sP uP st')
    (fun n st => ∃ w, K121 k m g sP uP l w st ∧ n = 8 - w)
    (fun _ st ⟨w, hK, hn⟩ => Eventually.mono (kblock hp htr hpre st hK) fun _ h => h.elim
      (fun h' => .inr ⟨8 - (w + 1), by have := h'.w8; omega, w + 1, h', rfl⟩) .inl) ⟨w, hK, rfl⟩

/-- **The committed lanes**: from lane `l`'s head, to the inputs' end. -/
theorem klanes {k : Nat} (hp : Placed code k) (htr : Spec (Labels.label trL) Transpose64.Pre Transpose64.Post)
    {m : MachineData} (hpre : PreA m) {g : Nat} {sP uP : BitVec 64} {l : Nat} (st : MachineState)
    (hK : K111 k m g sP uP l st) : Eventually (step1 Host.exe) (A238 k m g sP uP) st :=
  Sym.loop (Q := A238 k m g sP uP) (fun n st => ∃ l, K111 k m g sP uP l st ∧ n = 25 - l)
    (fun _ st ⟨l, hK, hn⟩ => Eventually.bind (k111 hp hpre st hK) fun s1 h1 =>
      Eventually.mono (kblocks hp htr hpre s1 h1) fun _ h => h.elim
        (fun h' => .inr ⟨25 - (l + 1), by have := h'.l25; omega, l + 1, h', rfl⟩) .inl) ⟨l, hK, rfl⟩

end

end X86.Pilot.NC7Steps13
