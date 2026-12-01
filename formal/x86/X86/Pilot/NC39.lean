module

public import X86.Pilot.NC39AEntry
public import X86.Pilot.NC39AH22
public import X86.Pilot.NC39AA40
public import X86.Pilot.NC39AA60
public import X86.Pilot.NC39BA68
public import X86.Pilot.NC39BI83
public import X86.Pilot.NC39BE79
public import X86.Pilot.NC39BO254
public import X86.Pilot.NC39CH109
public import X86.Pilot.NC39CT132
public import X86.Pilot.NC39CA244
public import X86.Pilot.NC39DStep
public import X86.Pilot.NC39E

/-!
# Pilot: `eq_sums`' fold block task (`New_call_39`)

The steps of `NC39A*` to `NC39E*` composed by `NC39Iface.spec_of`: the blocks, fold indices, rows, columns and terms
loops, with `malloc`, `memset`, `block` and `field::mul` taken by their contracts. `specR` adds the registry's effect
(`NC39Iface.specR_of`).
-/

namespace X86.Pilot.NC39

open X86.Sym X86.Code.F.New_call_08289a04 X86.Pilot.NC39Walks X86.Pilot.NC39Model

@[expose] public section

variable [AllocModel] [XHostV]

/-- **The steps**, placed anywhere, the callees taken by their contracts. -/
theorem steps {k : Nat} (hp : Placed code k)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hms : Spec (Labels.label "memset") Memset.Pre Memset.Post)
    (hbl : Spec (Labels.label blockL) Block.Pre Block.Post)
    (hmul : Spec (Labels.label mulL) FieldMul.Pre FieldMul.Post) : NC39Iface.Steps k :=
  { entry := NC39A.entryOk hp
    h22 := NC39A.h22Ok hp hmal
    a40 := NC39A.a40Ok hp hms
    a60 := NC39A.a60Ok hp hbl
    a68 := NC39BA68.a68Ok hp
    i83 := NC39BI83.i83Ok hp
    e79 := NC39BE79.e79Ok hp
    h109 := NC39CH109.h109Ok hp
    t132 := NC39CT132.t132Ok hp
    t135 := NC39DStep.t135Ok hp hmul
    t160 := NC39E.t160Ok hp hmul
    a244 := NC39CA244.a244Ok hp
    o254 := NC39BO254.o254Ok hp }

/-- **The contract**: placed anywhere, the task writes each block's vector of `eq_sums`' partial sums to its output
slot, its callees taken by their contracts. -/
theorem spec {k : Nat} (hp : Placed code k)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hms : Spec (Labels.label "memset") Memset.Pre Memset.Post)
    (hbl : Spec (Labels.label blockL) Block.Pre Block.Post)
    (hmul : Spec (Labels.label mulL) FieldMul.Pre FieldMul.Post) : Spec (Host.addrOf k) Pre Post :=
  NC39Iface.spec_of (steps hp hmal hms hbl hmul)

/-- **The contract with the registry's effect**: `spec`'s, and at every address that was data memory at the entry,
the registry as at the entry. -/
theorem specR {k : Nat} (hp : Placed code k)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hms : Spec (Labels.label "memset") Memset.Pre Memset.Post)
    (hbl : Spec (Labels.label blockL) Block.Pre Block.Post)
    (hmul : Spec (Labels.label mulL) FieldMul.Pre FieldMul.Post) : Spec (Host.addrOf k) Pre NC39Iface.PostR :=
  NC39Iface.specR_of (steps hp hmal hms hbl hmul)

end

end X86.Pilot.NC39
