module

public import ProverAsm.Witness.X64.Tramp.Fc.Prologue

/-!
# `from_committed`'s trampoline: the bytes of its regions

Every byte of a region of the cuts from the head on is `FixedByte`: a byte of the claim's stack above
the outer stack (the pushes, the frame), of an environment word (the data word, the closure, `n`,
`depth`, the slots' `Vec`, the task's slot), or of a runtime GOT slot. Such a byte is data memory
at the entry, not the runtime's, not outer memory (`Ok.fixed_off`), and not on a callee's stack
below the frame (`Ok.fixed_callee`). The calls of `calloc`, `free`, `memcpy` and the `lanes` closure
need these of the regions.
-/

namespace ProverAsm.Witness.X64.Tramp.Fc

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

@[expose] public section

section
variable [Kraken.Labels]

/-- **A fixed byte**: on the claim's stack above the outer stack, a byte of an environment word, or
a byte of a runtime GOT slot. -/
def FixedByte (x : Ctx) (p : BitVec 64) : Prop :=
  (scratchRet x.m0 x.S p ∧ ¬ InRange x.lo (x.fr - 8#64 - x.lo).toNat p) ∨
    (∃ q ∈ x.ws, ∃ i < 8, p = q.1 + BitVec.ofNat 64 i) ∨
    (∃ l ∈ runtimeSyms, ∃ i < 8, p = gotAddr l + BitVec.ofNat 64 i)

end

section
variable [Host] {k : Nat} {x : Ctx}

/-- **A fixed byte is off the runtime and the outer memory**, and data memory at the entry. -/
theorem Ok.fixed_off (hx : Ok x) {p : BitVec 64} (hp : FixedByte x p) :
    ¬ x.σ0.own p ∧ ¬ Unm x.m0 p ∧ ¬ x.Out p ∧ (x.m0.dmem.get? p).isSome := by
  have mapped : (x.m0.dmem.get? p).isSome → ¬ Unm x.m0 p := fun h hu ↦ by
    unfold Unm at hu
    rw [Option.isNone_iff_eq_none.mp hu] at h; cases h
  rcases hp with ⟨hs, hlo⟩ | ⟨q, hq, i, hi, rfl⟩ | ⟨l, hl, i, hi, rfl⟩
  · have hm := hx.stackMapped hs
    exact ⟨(hx.stackOff hs).1, mapped hm, fun h ↦ h.elim hlo (hx.stackOff hs).1, hm⟩
  · have hw := hx.wordByte hq hi
    exact ⟨hw.2.2.1.1, mapped hw.1, hw.2.2.2, hw.1⟩
  · have hg := hx.rtAt.2.2.1 l hl
    have hm : (x.m0.dmem.get? (gotAddr l + BitVec.ofNat 64 i)).isSome := hg.1.1 i hi
    refine ⟨hg.2.2 i hi, mapped hm, ?_, hm⟩
    rintro (h | h)
    · exact hx.gotOffStack hl hi (hx.outLow h) rfl
    · exact hg.2.2 i hi h

/-- **A callee's stack below the frame region is outer memory** (a call from the frame, RSP at the
frame region's base). -/
theorem Ok.callee_out (hx : Ok x) {m : MachineData} (hrsp : rspOf m = x.fr - 8#64) {p : BitVec 64}
    (hp : scratch m x.S' p) :
    scratchRet x.m0 x.S p ∧ InRange x.lo (x.fr - 8#64 - x.lo).toNat p := by
  have hfr := hx.fr_toNat
  have hlo := hx.lo_toNat
  have hst := hx.stack
  unfold StackOk at hst
  have hb := hx.big
  have e : (x.fr - 8#64 - x.lo).toNat = x.fr.toNat - 8 - x.lo.toNat := by
    simp only [Ctx.lo, Ctx.rsp0] at *; bv_omega
  simp only [scratch, InRange, hrsp] at hp
  simp only [scratchRet, InRange, e]
  simp only [Ctx.lo, Ctx.rsp0] at *
  constructor <;> bv_omega

/-- **A fixed byte is not on a callee's stack** below the frame region. -/
theorem Ok.fixed_callee (hx : Ok x) {p : BitVec 64} (hp : FixedByte x p) {m : MachineData}
    (hrsp : rspOf m = x.fr - 8#64) : ¬ scratch m x.S' p := fun h ↦ by
  obtain ⟨hs, ho⟩ := hx.callee_out hrsp h
  rcases hp with ⟨-, hlo⟩ | ⟨q, hq, i, hi, rfl⟩ | ⟨l, hl, i, hi, rfl⟩
  · exact hlo ho
  · exact hx.wordsOff q hq i hi hs
  · exact hx.gotOffStack hl hi hs rfl

end

end

end ProverAsm.Witness.X64.Tramp.Fc
