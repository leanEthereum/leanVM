module

public import X86.Pilot.NC15Steps12

/-!
# `combine_rows`' fold block task: its contract

The blocks loop (`H25`, over `e - b`), each block's rows loop (`I48`, over `hi - i`), each row's slots loop (`T74`,
over `nT - t`), joined by the steps of `NC15Steps*` and the callees' contracts: `from_elem` and `block`.
-/

namespace X86.Pilot.NC15Spec

open X86.Sym X86.Code.F.New_call_15 X86.Pilot.NC15Walks X86.Pilot.NC15Model X86.Pilot.NC15Steps3
open X86.Pilot.NC15Steps4 X86.Pilot.NC15Steps5 X86.Pilot.NC15Steps6 X86.Pilot.NC15Steps7 X86.Pilot.NC15Steps9
open X86.Pilot.NC15Steps10 X86.Pilot.NC15Steps12

@[expose] public section

variable [AllocModel] [Host]

/-- **The slots loop**: from slot `t`'s turn, every slot the row updates, past the row. -/
theorem slots {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {b i t : Nat} {p : BitVec 64}
    (st : MachineState) (hT : T74 k m b i t p st) : Eventually (step1 Host.exe) (C103 k m b i p) st :=
  Sym.loop (Q := C103 k m b i p) (fun n st => ∃ t, T74 k m b i t p st ∧ n = nT m - t)
    (fun _ st ⟨t, hT, hn⟩ => Eventually.mono (tstep hp hpre st hT) fun _ h => h.elim
      (fun hT' => .inr ⟨nT m - (t + 1), by have := hT.t2; omega, t + 1, hT', rfl⟩) .inl) ⟨t, hT, rfl⟩

/-- **The rows loop**: from row `i`'s head, every row of the block folded, to the store. -/
theorem rows {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {b i : Nat} {p : BitVec 64}
    (st : MachineState) (hI : I48 k m b i p st) : Eventually (step1 Host.exe) (O107 k m b p) st :=
  Sym.loop (Q := O107 k m b p) (fun n st => ∃ i, I48 k m b i p st ∧ n = hiT m b - i)
    (fun _ st ⟨i, hI, hn⟩ => Eventually.bind (istep hp hpre st hI) fun st1 h =>
      Eventually.bind (h.elim (slots hp hpre st1) fun hC => .done _ hC) fun st2 hC =>
        Eventually.mono (cstep hp hpre st2 hC) fun _ h => h.elim
          (fun hI' => .inr ⟨hiT m b - (i + 1), by have := hI.i2; omega, i + 1, hI', rfl⟩) .inl) ⟨i, hI, rfl⟩

/-- **The contract**: placed anywhere, the task writes each block's vector to its output slot, `from_elem` and
`block` taken by their contracts. -/
theorem spec {k : Nat} (hp : Placed code k) (hfe : Spec (Labels.label feL) FromElemZ.Pre FromElemZ.Post)
    (hbl : Spec (Labels.label blockL) Block.Pre Block.Post) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  refine Eventually.bind (entry hp hpre) fun st h => h.elim (fun hH => ?_) fun hR => .done _ hR
  refine Sym.loop (Q := Ret m) (fun n st => ∃ b, H25 k m b st ∧ n = eOf m - b) (fun n st hI => ?_) ⟨_, hH, rfl⟩
  obtain ⟨b, hH, hn⟩ := hI
  have hlt := hH.lt
  exact Eventually.bind (hstep hp hfe hpre st hH) fun st1 ⟨p, hA⟩ =>
    Eventually.bind (astep hp hbl hpre st1 hA) fun st2 hA2 =>
      Eventually.bind (bstep hp hpre st2 hA2) fun st3 h =>
        Eventually.bind (h.elim (rows hp hpre st3) fun hO => .done _ hO) fun st4 hO =>
          Eventually.mono (ostep hp hpre st4 hO) fun _ h => h.elim
            (fun hH' => .inr ⟨eOf m - (b + 1), by omega, b + 1, hH', rfl⟩) .inl

end

end X86.Pilot.NC15Spec
