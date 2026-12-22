module

public import Elf.X64.Sym.Cfg.At2

/-!
# Changing a cut's registers in place

`At2.retarget`: at cut `A`, the machine is at a cut `B` that differs from `A` only in its registers'
values, given those values. A loop that the executor indexes by a register (`1472(%rsp,%r13)`) needs
that register a literal in the template; the cut before it names it by a ghost, and the proof picks
the literal from the ghost's fact.
-/

namespace ProverAsm.Keccak.X64.HashMany

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

public section

variable [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A B : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- **The same cut with other register values**: `B` is `A` but for its registers, whose values
the machine has. -/
theorem At2.retarget (hA : At2 k m0 fsz Out H A P g st)
    (hB : B = { A with regs := B.regs })
    (hr : ∀ q ∈ B.regs, st.data.regs.get64 q.1 = q.2.eval (A.envAt k g st.data)) :
    At2 k m0 fsz Out H B P g st := by
  have he : B.envAt k g st.data = A.envAt k g st.data := by rw [hB]; rfl
  have hreg : B.regions g = A.regions g := by rw [hB]; rfl
  have hm := hA.m
  refine ⟨by rw [hB]; exact hA.pc, hA.fixed, he ▸ hA.wf, ?_, hA.kept, ?_, ?_, ?_, hA.p⟩
  · rw [he]
    have hrB : ∀ r v, B.S.reg r = some v → st.data.regs.get64 r = v.eval (A.envAt k g st.data) := by
      intro r v h
      have h' : (init (B.rs.map (·.2)) B.regs B.labels B.bounds B.aliases).reg r = some v := h
      unfold SState.reg init at h'
      rw [allRegs_map_getElem?] at h'
      cases hl : B.regs.lookup r with
      | none =>
        rw [hl] at h'
        cases h'
        rfl
      | some u =>
        rw [hl] at h'
        cases h'
        exact lookup_of_allOf (P := fun r u => st.data.regs.get64 r = u.eval (A.envAt k g st.data))
          (fun _ _ => Reg64.eq_of_beq) (allOf_of_forall fun q hq => hr q hq) hl
    rw [hB] at hrB ⊢
    exact { hm with regs := hrB }
  · rw [he, show B.dirty = A.dirty by rw [hB]]; exact hA.frame
  · intro r b n h; rw [hreg] at h; rw [show B.born = A.born by rw [hB]]; exact hA.outer r b n h
  · intro r hr b n h; rw [hreg] at h; rw [show B.born = A.born by rw [hB]] at hr; exact hA.born r hr b n h

end

end ProverAsm.Keccak.X64.HashMany
