module

public import X86.Cfg.ConcState

/-!
# Views, the frame property, and contracts that confine every step's writes

The multithreaded proof runs each thread's code on its **view**: the shared memory restricted to what the thread owns
(`Restrict`). Kraken faults on a byte that is not data memory, so a run on a view reads and writes nothing outside it.
Two facts connect such runs to the machine's:

* **The frame property of Kraken's step** (`KrakenFrame`): a step that succeeds on a memory succeeds on any disjoint
  extension of it, with the same effect, the extension untouched. It is a theorem about Kraken's definitions, not a
  change to them (`MachineData.load`, `store`, `loadAvx` and `storeAvx` are the semantics' only reads and writes of
  data memory), to be proved instruction by instruction. Stated here, not proved.
* **Write confinement**: a thread whose view includes bytes another thread reads at the same time (a pool task's
  inputs, which every task reads) must not write them at any step, not only leave them unchanged at its return.
  `Spec` cannot say that: it constrains the final state. `SpecG` does, by checking every step's writes against a set
  fixed at the entry (`stepW`); it implies `Spec` (`SpecG.spec`). For code proved by walks, every store already lands in
  a region the walk names, and `writesWithin` checks which; making the executor's soundness yield `stepW` is the way
  to get `SpecG` for the contracts already proved.

External functions in a view: `Oracle1` is the single-thread oracle a thread's view sees (the C library's contracts
over the thread's registers and view), `xstep` Kraken's step or that oracle's.
-/

namespace X86.Conc

@[expose] public section

/-- `d` and `F` have no byte in common. -/
def Disjoint (d F : DataMem) : Prop := ∀ p, (d.get? p).isSome → F.get? p = none

/-- `D` is `d` and `F`, disjoint. -/
def Combines (d F D : DataMem) : Prop := Disjoint d F ∧ ∀ p, D.get? p = (d.get? p).or (F.get? p)

/-- `d` is `D` restricted to the addresses `R` holds. -/
def Restrict (D : DataMem) (R : BitVec 64 → Prop) (d : DataMem) : Prop :=
  ∀ p, (R p → d.get? p = D.get? p) ∧ (¬ R p → d.get? p = none)

/-- **The frame property of Kraken's step** (an obligation about Kraken's definitions): if a step from `s` succeeds
with every outcome in `P`, then from `s` with its memory extended by a disjoint `F` it succeeds, and each outcome is a
`P`-outcome with `F` added back. -/
def KrakenFrame [Host] : Prop :=
  ∀ (s : MachineState) (F D : DataMem) (P : MachineState → Prop), Combines s.data.dmem F D → step1 Host.exe s P →
    step1 Host.exe ⟨{ s.data with dmem := D }, s.pc⟩ fun s' ↦
      ∃ s0, P s0 ∧ s0.pc = s'.pc ∧ { s'.data with dmem := s0.data.dmem } = s0.data ∧
        Combines s0.data.dmem F s'.data.dmem

/-- **The external functions as a thread's view sees them**: `isExt a` at an external function's entry, `call a m m'`
the returns of a call in state `m` (with the return address at RSP) to `m'`. -/
structure Oracle1 where
  isExt : Int64 → Prop
  call : Int64 → MachineData → MachineData → Prop

variable [Host]

/-- A thread's step on its view: the oracle's returns at an external entry (at least one), else Kraken's step. -/
def xstep (O : Oracle1) (s : MachineState) (P : MachineState → Prop) : Prop :=
  (O.isExt s.pc → (∃ d', O.call s.pc s.data d') ∧ ∀ d', O.call s.pc s.data d' → P ⟨d', retOf s.data⟩) ∧
    (¬ O.isExt s.pc → step1 Host.exe s P)

/-- A step whose writes lie in `W`: every outcome agrees with the state before it outside `W`. -/
def stepW (O : Oracle1) (W : BitVec 64 → Prop) (s : MachineState) (P : MachineState → Prop) : Prop :=
  xstep O s fun s' ↦ SameOutside s.data.dmem s'.data.dmem W ∧ P s'

/-- **A contract that confines every step's writes**: as `Spec` (over `xstep`), every step writing only in `W m`
(`m` the entry state) or in bytes that were not data memory at the entry, which only the thread's own allocations can
make data memory. -/
def SpecG (O : Oracle1) (entry : Int64) (P : MachineData → Prop) (W : MachineData → BitVec 64 → Prop)
    (Q : MachineData → MachineData → Prop) : Prop :=
  ∀ m, P m → Eventually (stepW O (fun p ↦ W m p ∨ m.dmem.get? p = none))
    (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ⟨m, entry⟩

/-- `Spec` over `xstep`: the single-thread contract with the oracle's external functions. -/
def SpecX (O : Oracle1) (entry : Int64) (P : MachineData → Prop) (Q : MachineData → MachineData → Prop) : Prop :=
  ∀ m, P m → Eventually (xstep O) (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ⟨m, entry⟩

theorem xstep_imp {O : Oracle1} {s : MachineState} {P Q : MachineState → Prop} (h : xstep O s P)
    (k : ∀ s, P s → Q s) : xstep O s Q :=
  ⟨fun he ↦ ⟨(h.1 he).1, fun d' hd ↦ k _ ((h.1 he).2 d' hd)⟩, fun hn ↦ step1_imp (h.2 hn) k⟩

/-- A run whose steps confine their writes is a run. -/
theorem eventually_of_stepW {O : Oracle1} {W : BitVec 64 → Prop} {post : MachineState → Prop} {s : MachineState}
    (h : Eventually (stepW O W) post s) : Eventually (xstep O) post s := by
  induction h with
  | done s hp => exact .done s hp
  | step s mid hstep _ ih => exact .step s mid (xstep_imp hstep fun _ h ↦ h.2) ih

/-- **A contract that confines its steps' writes is a contract.** -/
theorem SpecG.spec {O : Oracle1} {entry : Int64} {P : MachineData → Prop} {W : MachineData → BitVec 64 → Prop}
    {Q : MachineData → MachineData → Prop} (h : SpecG O entry P W Q) : SpecX O entry P Q :=
  fun m hm ↦ eventually_of_stepW (h m hm)

/-- Each step confined to `W`, the whole run is: it ends equal to its start outside `W`. -/
theorem sameOutside_of_stepW {O : Oracle1} {W : BitVec 64 → Prop} {post : MachineState → Prop} {s : MachineState}
    (h : Eventually (stepW O W) post s) :
    Eventually (stepW O W) (fun st ↦ post st ∧ SameOutside s.data.dmem st.data.dmem W) s := by
  induction h with
  | done s hp => exact .done s ⟨hp, fun _ _ ↦ rfl⟩
  | step s mid hstep _ ih =>
    refine .step s (fun s' ↦ SameOutside s.data.dmem s'.data.dmem W ∧ mid s') (xstep_imp hstep fun _ h ↦ ⟨h.1, h⟩) ?_
    rintro s' ⟨hw, hm⟩
    refine eventually_trans _ _ _ _ (ih s' hm) fun st ⟨hp, hs⟩ ↦ .done st ⟨hp, fun p hp' ↦ ?_⟩
    rw [hs p hp', hw p hp']

end

end X86.Conc
