module

public import X86.Pilot.PWAEntry
public import X86.Pilot.PWASearch
public import X86.Pilot.PWAMatch
public import X86.Pilot.PWAPut

/-!
# Pilot: `cpu::execute::put_witness` (the verification-stabilized code)

`put_witness(m, advice, name, base, len)` (`crates/stable_prover/lean_vm_core/src/cpu/execute.rs`): the entry, the
search (the outer loop over the streams at `H20` measured by the streams left, the name comparison at `H25` by the
bytes left), the match (`step38`: the counter bumped), then the `put` loop at `H60` (measured by the values left).
`spec`: the kept contract `PWit.Pre`/`PWit.Post`, given `Mem::put`'s (`ExecScalarsMemSpec.PutSpec`).
-/

namespace X86.Pilot.PWit.PWA

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecPages
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.PutModel X86.Pilot.ExecScalarsMemCall
  X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsCuts X86.Pilot.Put X86.Pilot.PBits X86.Pilot.PWit
  X86.Code.F.Execute_put_witness_80a08d3f

@[expose] public section

variable [AllocModel] [XHostV]

/-- **The `put` loop**: from its head, a return. -/
theorem putLoop {k : Nat} (hp : Placed code k) (hput : PutSpec) {m : MachineData} (hpre : Pre m) {i : Nat}
    (hfi : Fits m i) : ∀ {μ : Nat} {st : MachineState}, (∃ j, μ = lOf m - j ∧ H60 k m i st j) →
      Eventually (stepX) (Ret m) st :=
  Sym.loop (fun μ st => ∃ j, μ = lOf m - j ∧ H60 k m i st j) fun μ st ⟨j, hμ, hH⟩ => by
    have hle := hH.le
    rcases Nat.lt_or_ge j (lOf m) with hj | hj
    · exact (step60b hp hput hpre hfi hH hj).bind fun s1 hA =>
        (step69 hp hpre hA).mono fun s h => .inr ⟨lOf m - (j + 1), by omega, j + 1, rfl, h⟩
    · exact (step60e hp hpre hfi hH (by omega)).mono fun s h => .inl h

/-- **The name comparison**: from its head, the next stream or the match. -/
theorem cmpLoop {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (hfi : Fits m i)
    {i' : Nat} : ∀ {μ : Nat} {st : MachineState}, (∃ j, μ = (nL m).toNat - j ∧ H25 k m i st i' j) →
      Eventually (stepX) (fun s => H20 k m i s (i' + 1) ∨ H38 k m i s) st :=
  Sym.loop (fun μ st => ∃ j, μ = (nL m).toNat - j ∧ H25 k m i st i' j) fun μ st ⟨j, hμ, hH⟩ => by
    have hle := hH.jle
    rcases Nat.lt_or_ge j (nL m).toNat with hj | hj
    · exact (step25b hp hpre hfi hH hj).mono fun s h => by
        rcases h with h | h
        · exact .inr ⟨(nL m).toNat - (j + 1), by omega, j + 1, rfl, h⟩
        · exact .inl (.inl h)
    · exact (step25e hp hpre hfi hH (by omega)).mono fun s h => .inl (.inr h)

/-- **The search**: from the outer loop's head, the match. -/
theorem search {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (hfi : Fits m i) :
    ∀ {μ : Nat} {st : MachineState}, (∃ i', μ = (wL m).toNat - i' ∧ H20 k m i st i') →
      Eventually (stepX) (H38 k m i) st :=
  Sym.loop (fun μ st => ∃ i', μ = (wL m).toNat - i' ∧ H20 k m i st i') fun μ st ⟨i', hμ, hH⟩ => by
    have hle := hH.le
    have hlt := hfi.found.1
    refine (step20 hp hpre hfi hH).bind fun s1 h => ?_
    rcases h with h | h
    · exact .done _ (.inr ⟨(wL m).toNat - (i' + 1), by omega, i' + 1, rfl, h⟩)
    · exact (cmpLoop hp hpre hfi ⟨_, rfl, h⟩).mono fun s h' => by
        rcases h' with h' | h'
        · exact .inr ⟨(wL m).toNat - (i' + 1), by omega, i' + 1, rfl, h'⟩
        · exact .inl h'

/-- **`put_witness`' contract**, given `Mem::put`'s. -/
theorem spec {k : Nat} (hp : Placed code k) (hput : PutSpec) : Spec (Host.addrOf k) Pre Post := fun _ hpre => by
  obtain ⟨i, hfi⟩ := hpre.fits
  exact (entry hp hpre hfi).bind fun _ hH => (search hp hpre hfi ⟨0, rfl, hH⟩).bind fun _ h38 =>
    (step38 hp hpre hfi h38).bind fun _ h60 => putLoop hp hput hpre hfi ⟨0, rfl, h60⟩

end

end X86.Pilot.PWit.PWA
