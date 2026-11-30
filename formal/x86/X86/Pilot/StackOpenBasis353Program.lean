module

public import X86.Pilot.StackOpenBasis362
public import X86.Pilot.StackOpenBasis385
public import X86.Pilot.StackOpenBasis369
public import X86.Pilot.StackOpenBasis460
public import X86.Pilot.BasisEqRgProgram
public import X86.Pilot.StackOpenBasis400
public import X86.Pilot.StackOpenBasis427
public import X86.Pilot.GrowNNProgram
public import X86.Pilot.Program
public import X86.Code.F.Stack_open_open

/-!
# The patterns' loop's steps proved so far, in the program

At `Stack_open_open`'s address: `stackOpenH362` (the length check and `memcpy` of `pi`), `stackOpenH373` (into the
search), `stackOpenH380`/`stackOpenH385` (a pattern, an element) and `stackOpenSearch` (the search to a match or none),
`stackOpenH400` (a match: the claim pushed on its pattern's claims), `stackOpenH415` (no match: a new pattern), and
`stackOpenB353` (a claim's pattern, cut 353 to the next claim or the rows' loop).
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

/-- **Claim `c`'s `eq_part(point, offset, 0..6)`** (cut 353 to 362) in the program. -/
theorem stackOpenH353 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    {C : StackOpenModel.Callees} {K : Nat} (hK : 368 ≤ K) :
    StackOpenBasis.H353 C K X86.Code.F.Stack_open_open.offset :=
  StackOpenBasis.h353 (X86.Code.F.Stack_open_open.placed h) hK
    (Spec.at_entry (X86.Code.F.Basis_eq_part.placed h) X86.Code.F.Basis_eq_part.entry_at (basisEqPartRg h hlibc))

/-- **`free(gamma.ptr)`** (cut 369 to 373) in the program. -/
theorem stackOpenH369 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    {C : StackOpenModel.Callees} {K : Nat} : StackOpenBasis.H369 C K X86.Code.F.Stack_open_open.offset :=
  StackOpenBasis.h369 (X86.Code.F.Stack_open_open.placed h) hlibc.free

/-- **The next claim, or `A`'s `from_elem` and the rows' loop's frame words** (cut 442 to 353 or 479) in the
program. -/
theorem stackOpenH442 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    {C : StackOpenModel.Callees} {K : Nat} (hK : 368 ≤ K) :
    StackOpenBasis.H442 C K X86.Code.F.Stack_open_open.offset :=
  StackOpenBasis.h442 (X86.Code.F.Stack_open_open.placed h) hK (fromElemF128Rg h hlibc)

/-- **A match: `c` pushed on pattern `j`'s claims** (cut 400 to 442) in the program. -/
theorem stackOpenH400 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    {C : StackOpenModel.Callees} {K : Nat} (hK : 368 ≤ K) :
    StackOpenBasis.H400 C K X86.Code.F.Stack_open_open.offset :=
  StackOpenBasis.h400 (X86.Code.F.Stack_open_open.placed h) hK
    (Spec.at_entry (X86.Code.F.Grow_one_23.placed h) X86.Code.F.Grow_one_23.entry_at (GrowNN.growOne_24 h hlibc))

/-- **No match: a new pattern `⟨pi, [c]⟩`** (cut 415 to 442) in the program. -/
theorem stackOpenH415 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    {C : StackOpenModel.Callees} {K : Nat} (hK : 368 ≤ K) :
    StackOpenBasis.H415 C K X86.Code.F.Stack_open_open.offset :=
  StackOpenBasis.h415 (StackOpenBasis.h415a (X86.Code.F.Stack_open_open.placed h) hK hlibc.mallocOk)
    (StackOpenBasis.h419 (X86.Code.F.Stack_open_open.placed h) hK
      (Spec.at_entry (X86.Code.F.Grow_one_20.placed h) X86.Code.F.Grow_one_20.entry_at (GrowNN.growOne_20 h hlibc)))
    (StackOpenBasis.h427 (X86.Code.F.Stack_open_open.placed h) hK (memcpy h))

/-- **A claim's pattern** (cut 353 to the next claim's, or after the last to the rows' loop) in the program. -/
theorem stackOpenB353 [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    {C : StackOpenModel.Callees} {K : Nat} (hK : 368 ≤ K) :
    StackOpenBasis.B353 C K X86.Code.F.Stack_open_open.offset :=
  StackOpenBasis.b353 (stackOpenH353 h hlibc hK) (stackOpenH362 h) (stackOpenH369 h hlibc) (stackOpenH373 h)
    (stackOpenH380 h) (stackOpenH385 h) (stackOpenH400 h hlibc hK) (stackOpenH415 h hlibc hK) (stackOpenH442 h hlibc hK)

end

end X86.Pilot
