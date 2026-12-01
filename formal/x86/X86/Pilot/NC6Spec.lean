module

public import X86.Pilot.NC6Entry
public import X86.Pilot.NC6Block
public import X86.Pilot.NC6After
public import X86.Pilot.NC6Slot
public import X86.Pilot.NC6Call
public import X86.Pilot.NC6Back

/-!
# `New_call_6`, the pool task of `table::write_pairs`: its contract

The blocks loop (`H51`, over `e - b`), each block's pairs loop (`I77`, over the block's end less `i`), joined by the
steps: the entry, `block`'s range, back from it, each pair's `pair_values` and back, the slot store.
-/

namespace X86.Pilot.NC6Model

open X86.Sym X86.Code.F.New_call_2f8a699f

@[expose] public section

variable [XHostV] {P : PV}

/-- **The pairs loop**: from pair `i`'s head, every pair of the block, to the slot store. -/
theorem pairs {k : Nat} (hp : Placed code k)
    (hpv : Spec (Labels.label pvL) PairValuesModel.Pre PairValuesModel.Post) {m : MachineData} (hpre : Pre P m)
    {b i : Nat} (st : MachineState) (hI : I77 k P m b i st) : Eventually (stepX) (H35 k P m b) st :=
  Sym.loop (Q := H35 k P m b) (fun n st => ∃ i, I77 k P m b i st ∧ n = lo m (b + 1) - i)
    (fun _ st ⟨i, hI, hn⟩ => Eventually.bind (callStep hp hpv hpre st hI) fun st1 hA =>
      Eventually.mono (backStep hp hpre st1 hA) fun _ h => h.elim
        (fun hI' => .inr ⟨lo m (b + 1) - (i + 1), by have := hI.i2; omega, i + 1, hI', rfl⟩) .inl) ⟨i, hI, rfl⟩

/-- **The contract**: placed anywhere, `block`'s and `pair_values`' contracts taken, the task writes each block's
XOR of its pairs' values to its slot and each pair's rows. -/
theorem spec {k : Nat} (hp : Placed code k) (hbl : Spec (Labels.label blockL) Block.Pre Block.Post)
    (hpv : Spec (Labels.label pvL) PairValuesModel.Pre PairValuesModel.Post) :
    Spec (Host.addrOf k) (Pre P) (Post P) := by
  intro m hpre
  refine Eventually.bind (entry hp hpre) fun st h => h.elim (fun hH => ?_) fun hR => .done _ hR
  refine Sym.loop (Q := Ret P m) (fun n st => ∃ b, H51 k P m b st ∧ n = eOf m - b) (fun n st hI => ?_)
    ⟨_, hH, rfl⟩
  obtain ⟨b, hH, hn⟩ := hI
  have hlt := hH.lt
  exact Eventually.bind (blockStep hp hbl hpre st hH) fun st1 hA =>
    Eventually.bind (afterBlock hp hpre st1 hA) fun st2 h =>
      Eventually.bind (h.elim (fun h35 => .done _ h35) (pairs hp hpv hpre st2)) fun st3 h35 =>
        Eventually.mono (slotStep hp hpre st3 h35) fun _ h => h.elim
          (fun hH' => .inr ⟨eOf m - (b + 1), by omega, b + 1, hH', rfl⟩) .inl

end

end X86.Pilot.NC6Model
