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

/-- A byte of the pushes and the return address is fixed. -/
theorem Ok.pushFixed (hx : Ok x) {i : Nat} (hi : i < 56) :
    FixedByte x (x.rsp0 - 48#64 + BitVec.ofNat 64 i) := by
  refine .inl ⟨(hx.pushByte hi).2, ?_⟩
  rw [(hx.pushByte hi).1]
  have hfr := hx.fr_toNat
  have hlo := hx.lo_toNat
  have hst := hx.stack
  unfold StackOk at hst
  have hb := hx.big
  intro h
  simp only [InRange] at h
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat] at h
  have : (x.fr - 8#64 - x.lo).toNat = x.fr.toNat - 8 - x.lo.toNat := by
    simp only [Ctx.lo, Ctx.rsp0] at *; bv_omega
  simp only [Ctx.rsp0] at *
  omega

/-- The base ghosts of the entry's regions at a cut: the pushes', the data word's and the GOT
slots'. -/
theorem base_ghosts {k : Nat} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hx : Ok x) (hA : At2 k x.m0 48 x.Out H c P g st (rtRel x.σ0.own)) (hc : c.rs.take 4 = rs6.take 4)
    (hl : c.labels = labs) :
    g 17 = x.rsp0 - 48#64 ∧ g 5 = x.data ∧ g 18 = gotAddr "calloc" ∧ g 19 = gotAddr "free" := by
  have b2 : (c.envAt k g st.data).base 2 = g 18 := Env.base_eq (b := g 18) (n := 8) (by
    show (c.regions g)[2]? = _
    rw [Cut.regions_get, ← List.getElem?_take_of_lt (j := 4) (by decide), hc]; rfl)
  have b3 : (c.envAt k g st.data).base 3 = g 19 := Env.base_eq (b := g 19) (n := 8) (by
    show (c.regions g)[3]? = _
    rw [Cut.regions_get, ← List.getElem?_take_of_lt (j := 4) (by decide), hc]; rfl)
  refine ⟨?_, (hA.fixed.regs .rdi).trans hx.rdi, ?_, ?_⟩
  · have := hA.fixed.base
    simp only [Ctx.rsp0] at *
    rw [← this]; exact (BitVec.add_sub_cancel _ _).symm
  · rw [← b2]; exact hA.m.labels "calloc@GOTPCREL" 2 (by simp only [Cut2.S, init, hl, labs]; decide)
  · rw [← b3]; exact hA.m.labels "free@GOTPCREL" 3 (by simp only [Cut2.S, init, hl, labs]; decide)

/-- **Every byte of a region from the head on is fixed**, at a cut with the head's regions and
labels and the base ghosts' meanings. -/
theorem regions_fixed {k : Nat} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hx : Ok x) (hA : At2 k x.m0 48 x.Out H c P g st (rtRel x.σ0.own)) (hc : c.rs = rs9) (hl : c.labels = labs)
    (hb : BaseG x g) {r : Nat} {b : BitVec 64} {n : Nat} (hr : (c.regions g)[r]? = some (b, n))
    {i : Nat} (hi : i < n) : FixedByte x (b + BitVec.ofNat 64 i) := by
  obtain ⟨g17, g5, g18, g19⟩ := base_ghosts hx hA (by rw [hc]; rfl) hl
  obtain ⟨⟨g20, g21⟩, -, g22, g23, g24, -⟩ := hb
  have word : ∀ q ∈ x.ws, ∀ i < 8, FixedByte x (q.1 + BitVec.ofNat 64 i) :=
    fun q hq i hi ↦ .inr (.inl ⟨q, hq, i, hi, rfl⟩)
  rcases regions_rs9 hc hr with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ |
      ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
  · rw [g17]; exact hx.pushFixed hi
  · rw [g5]; exact word _ data_mem i hi
  · rw [g18]; exact .inr (.inr ⟨_, calloc_mem, i, hi, rfl⟩)
  · rw [g19]; exact .inr (.inr ⟨_, free_mem, i, hi, rfl⟩)
  · rw [g20]; exact .inl ⟨(hx.frameByte hi).2.1, (hx.frameByte hi).2.2⟩
  · rw [g21]
    obtain ⟨q, hq, j, hj, e⟩ := closureByte (x := x) hi
    rw [e]; exact word q hq j hj
  · rw [g22]; exact word _ np_mem i hi
  · rw [g23]; exact word _ dp_mem i hi
  · rw [g24]
    obtain ⟨q, hq, j, hj, e⟩ := slByte (x := x) hi
    rw [e]; exact word q hq j hj

end

end

end ProverAsm.Witness.X64.Tramp.Fc
