module

public import X86.Pilot.StackOpenBasis362
public import X86.Pilot.StackOpenBasis385
public import X86.Pilot.Program
public import X86.Code.F.Stack_open_open

/-!
# The patterns' loop's steps proved so far, in the program

At `Stack_open_open`'s address: `stackOpenH362` (the length check and `memcpy` of `pi`), `stackOpenH373` (into the
search), `stackOpenH380`/`stackOpenH385` (a pattern, an element) and `stackOpenSearch` (the search to a match or none).
-/

namespace X86.Pilot

@[expose] public section

theorem stackOpenH362 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) {C : StackOpenModel.Callees} {K : Nat} :
    StackOpenBasis.H362 C K X86.Code.F.Stack_open_open.offset :=
  StackOpenBasis.h362 (X86.Code.F.Stack_open_open.placed h) (memcpy h)

theorem stackOpenH373 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) {C : StackOpenModel.Callees} {K : Nat} :
    StackOpenBasis.H373 C K X86.Code.F.Stack_open_open.offset :=
  StackOpenBasis.h373 (X86.Code.F.Stack_open_open.placed h)

theorem stackOpenH380 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) {C : StackOpenModel.Callees} {K : Nat} :
    StackOpenBasis.H380 C K X86.Code.F.Stack_open_open.offset :=
  StackOpenBasis.h380 (X86.Code.F.Stack_open_open.placed h)

theorem stackOpenH385 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) {C : StackOpenModel.Callees} {K : Nat} :
    StackOpenBasis.H385 C K X86.Code.F.Stack_open_open.offset :=
  StackOpenBasis.h385 (X86.Code.F.Stack_open_open.placed h)

/-- **The search** (cut 380 to 400 or 415) in the program. -/
theorem stackOpenSearch [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) {C : StackOpenModel.Callees} {K : Nat}
    {m : MachineData} (hpre : StackOpenDefs.Pre C K m) {lam : X86.Model.V} {phi : List X86.Model.V}
    {c : Nat} {st : MachineState}
    (a : StackOpenBasis.At380 C K X86.Code.F.Stack_open_open.offset m lam phi c 0 st) :
    Eventually stepX (fun st' =>
      (∃ j, StackOpenBasis.At400 C K X86.Code.F.Stack_open_open.offset m lam phi c j st') ∨
      StackOpenBasis.At415 C K X86.Code.F.Stack_open_open.offset m lam phi c st') st :=
  StackOpenBasis.search (stackOpenH380 h) (stackOpenH385 h) hpre a

end

end X86.Pilot
