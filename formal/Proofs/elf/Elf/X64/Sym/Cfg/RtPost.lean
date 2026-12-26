module

public import Bridge.ProverAsm.Statement.Runtime.Basic

/-!
# The clauses of `RtPost` and `RtPostRel`, by name

A proof takes a clause of `RtPost` with these lemmas, not by its position, so that a clause that the statement adds
changes this file and not the proofs. The module needs no symbolic executor. `RtPostRel` is the return of a call that
may also release bytes that it is given; its lemmas have the same names.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

public section

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {G Gr : BitVec 64 → Prop} {m m' : MachineData}

/-- The callee-saved registers across a call. -/
theorem RtPostRel.regs (h : RtPostRel rt S σ σ' G Gr m m') :
    ∀ r, calleeSaved r = true → m'.regs.get64 r = m.regs.get64 r := h.1.1

theorem RtPostRel.inv (h : RtPostRel rt S σ σ' G Gr m m') : rt.Inv σ' m'.dmem := h.2.1

theorem RtPostRel.apart (h : RtPostRel rt S σ σ' G Gr m m') : LiveApart σ' m'.dmem := h.2.2.1

theorem RtPostRel.frame (h : RtPostRel rt S σ σ' G Gr m m') :
    SameOutside m.dmem m'.dmem (fun p => σ.own p ∨ scratch m S p ∨ G p ∨ (m.dmem.get? p).isNone) :=
  h.2.2.2.1

theorem RtPostRel.owns (h : RtPostRel rt S σ σ' G Gr m m') :
    ∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone ∨ G p := h.2.2.2.2.1

theorem RtPostRel.got (h : RtPostRel rt S σ σ' G Gr m m') : GotSlots σ' m'.dmem :=
  h.2.2.2.2.2.1

/-- The threads' blocks and records that a call keeps. -/
theorem RtPostRel.threads (h : RtPostRel rt S σ σ' G Gr m m') : SameThreads σ σ' := h.2.2.2.2.2.2

/-- The runtime after the call. -/
theorem RtPostRel.rtAt (h : RtPostRel rt S σ σ' G Gr m m') : RtAt rt σ' m'.dmem := ⟨h.inv, h.apart, h.got⟩

/-- The callee-saved registers across a call. -/
theorem RtPost.regs (h : RtPost rt S σ σ' G m m') :
    ∀ r, calleeSaved r = true → m'.regs.get64 r = m.regs.get64 r := RtPostRel.regs h

theorem RtPost.inv (h : RtPost rt S σ σ' G m m') : rt.Inv σ' m'.dmem := RtPostRel.inv h

theorem RtPost.apart (h : RtPost rt S σ σ' G m m') : LiveApart σ' m'.dmem := RtPostRel.apart h

theorem RtPost.frame (h : RtPost rt S σ σ' G m m') :
    SameOutside m.dmem m'.dmem (fun p => σ.own p ∨ scratch m S p ∨ G p ∨ (m.dmem.get? p).isNone) :=
  RtPostRel.frame h

theorem RtPost.owns (h : RtPost rt S σ σ' G m m') :
    ∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone ∨ G p := RtPostRel.owns h

theorem RtPost.got (h : RtPost rt S σ σ' G m m') : GotSlots σ' m'.dmem := RtPostRel.got h

/-- The threads' blocks and records that a call keeps. -/
theorem RtPost.threads (h : RtPost rt S σ σ' G m m') : SameThreads σ σ' := RtPostRel.threads h

/-- The runtime after the call. -/
theorem RtPost.rtAt (h : RtPost rt S σ σ' G m m') : RtAt rt σ' m'.dmem := RtPostRel.rtAt h

end

end ProverAsm.Runtime
