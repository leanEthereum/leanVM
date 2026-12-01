module

public import X86.Pilot.WitPChalKit
public import X86.Pilot.WitPWalks01
public import X86.Cfg.Tac2
public meta import X86.Code.F.Prove_a5ef7a26
public meta import X86.Sym

/-!
# `Witness::prove`'s challenges: the prologue (walk `w0`, to cut 10)

The six pushes, RBP the frame pointer, RSP aligned down to 32 less 32 (`At10`: the caller's words at `PB`, the
argument registers as at the entry).
-/

namespace X86.Pilot.WitPChal

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts X86.Pilot.WitPWalks X86.Pilot.WitPWalksKit
  X86.Code.F.Prove_a5ef7a26
open X86.Pilot.StackOpenDefs (at')

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- **Cut 10**, after the prologue: RSP 32 below the aligned frame top (`G m + 87904`), RBP the frame pointer, the
caller's words at `PB`, only the pushes written, the argument registers as at the entry. -/
structure At10 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 10)
  rsp : rspOf st.data = G m + BitVec.ofNat 64 87904
  cf : CallFrame m (PB m) (svWs m) st.data
  fr : SameOutside m.dmem st.data.dmem (InRange (PB m) 48)
  kr : ∀ q ∈ [Reg64.rdi, .rsi, .rdx, .rcx, .r8, .r9], reg st.data q = reg m q
  rbp : reg st.data .rbp = at' (PB m) 40

end

end

end X86.Pilot.WitPChal
