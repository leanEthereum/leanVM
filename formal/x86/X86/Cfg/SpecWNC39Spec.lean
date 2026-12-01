module

public import X86.Cfg.SpecWNC39H22
public import X86.Cfg.SpecWNC39A
public import X86.Cfg.SpecWNC39B
public import X86.Cfg.SpecWNC39C
public import X86.Cfg.SpecWNC39D
public import X86.Cfg.SpecWNC39E

/-!
# `eq_sums`' fold block task (`New_call_39`), every step's writes confined, `malloc` included

`NC39.spec` over the machine's step with the allocator: the confined steps composed by `NC39Iface.spec_ofW`.
-/

namespace X86.Pilot.NC39

open X86.Sym X86.Code.F.New_call_08289a04 X86.Pilot.NC39Walks X86.Pilot.NC39Model

@[expose] public section

variable [AllocModel] [XHostV]

/-- **The contract, every step's writes confined** to the outputs of the range, the stack, the registry and the
bytes not data memory at the entry, its callees taken by their confined contracts (`malloc` libc's). -/
theorem specWX {k : Nat} (hp : Placed code k)
    (hmal : SpecWX Alloc.Reg (Labels.label "malloc") Alloc.MallocPre Alloc.Win (MallocKit.NonNull Alloc.MallocPost))
    (hms : SpecWX Alloc.Reg (Labels.label "memset") Memset.Pre Memset.Wt Memset.Post)
    (hbl : SpecWX Alloc.Reg (Labels.label blockL) Block.Pre Block.Wt Block.Post)
    (hmul : SpecWX Alloc.Reg (Labels.label mulL) FieldMul.Pre FieldMul.Wt FieldMul.Post) :
    SpecWX Alloc.Reg (Host.addrOf k) Pre NC39Iface.Wt Post :=
  NC39Iface.spec_ofW
    { entry := NC39A.entryOkW hp
      h22 := NC39A.h22OkW hp hmal
      a40 := NC39A.a40OkW hp hms
      a60 := NC39A.a60OkW hp hbl
      a68 := NC39BA68.a68OkW hp
      i83 := NC39BI83.i83OkW hp
      e79 := NC39BE79.e79OkW hp
      h109 := NC39CH109.h109OkW hp
      t132 := NC39CT132.t132OkW hp
      t135 := NC39DStep.t135OkW hp hmul
      t160 := NC39E.t160OkW hp hmul
      a244 := NC39CA244.a244OkW hp
      o254 := NC39BO254.o254OkW hp }

end

end X86.Pilot.NC39
