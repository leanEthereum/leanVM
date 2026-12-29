module

public import ProverX64V3Clmul.Pool.GPowers.Exec
public import ProverAsm.Runtime.RegsIn
public import Elf.X64.Sym.StripAcc

/-!
# Accesses of a confined walk

`run_noneAcc`: a block without memory accesses, within any `Rd` and `Wr`. `words2`, `words3`: the bytes of words in a row.
-/

namespace ProverX64V3Clmul.Pool.GPowers

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime (EnvIn exec_atIn)

public section

section
variable {P : BitVec 64 → Prop}

theorem add8 {a : BitVec 64} {i : Nat} (h : 8 ≤ i) : a + 8#64 + BitVec.ofNat 64 (i - 8) = a + BitVec.ofNat 64 i := by
  rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add, Nat.add_sub_cancel' h]

/-- Two words in a row. -/
theorem words2 {a : BitVec 64} (h0 : ∀ i < 8, P (a + BitVec.ofNat 64 i)) (h1 : ∀ i < 8, P (a + 8#64 + BitVec.ofNat 64 i)) :
    ∀ i < 16, P (a + BitVec.ofNat 64 i) := fun i hi ↦ by
  rcases Nat.lt_or_ge i 8 with h | h
  · exact h0 i h
  · rw [← add8 h]; exact h1 _ (by omega)

/-- Three words in a row. -/
theorem words3 {a : BitVec 64} (h0 : ∀ i < 8, P (a + BitVec.ofNat 64 i)) (h1 : ∀ i < 8, P (a + 8#64 + BitVec.ofNat 64 i))
    (h2 : ∀ i < 8, P (a + 16#64 + BitVec.ofNat 64 i)) : ∀ i < 24, P (a + BitVec.ofNat 64 i) := fun i hi ↦ by
  rcases Nat.lt_or_ge i 8 with h | h
  · exact h0 i h
  · rw [← add8 h]
    refine words2 h1 (fun j hj ↦ ?_) (i - 8) (by omega)
    rw [show a + 8#64 + 8#64 = a + 16#64 by rw [BitVec.add_assoc]; rfl]
    exact h2 j hj

/-- A part of a chunk within `Rd` and `Wr`. -/
theorem chunk_in {Rd Wr : BitVec 64 → Prop} {p : BitVec 64} {N a n : Nat}
    (hW : ∀ i < N, Rd (p + BitVec.ofNat 64 i) ∧ Wr (p + BitVec.ofNat 64 i)) (hn : a + n ≤ N) :
    ∀ i < n, Rd (p + BitVec.ofNat 64 a + BitVec.ofNat 64 i) ∧ Wr (p + BitVec.ofNat 64 a + BitVec.ofNat 64 i) := fun i hi ↦ by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hW (a + i) (by omega)

end

variable [Host] {Rd Wr : BitVec 64 → Prop}

/-- A block without memory accesses, from any state, in the environment without regions: within any `Rd` and `Wr`. -/
theorem run_noneAcc {ds : List Directive} {K : Nat} {S' : SState} {x : Exit}
    (hk : ds.IsInfixAt Host.prog K) (hx : exec ds noneS = some (S', x))
    (hnc : ∀ l, x ≠ .call l) (hmem : S'.mem = []) {st : MachineState}
    (hpc : st.pc = Host.addrOf K) {R : MachineState → Prop}
    (cont : ∀ st', (∀ r v, S'.reg r = some v → reg st'.data r = v.eval (Env.ofMachine st.data [])) →
      st'.data.dmem = st.data.dmem →
      PcOk (Env.ofMachine st.data []) x (Host.addrOf (K + ds.length)) st' →
      Eventually (step1Acc Rd Wr Host.exe) R st') :
    Eventually (step1Acc Rd Wr Host.exe) R st :=
  exec_atIn hk hx (Env.wf_nil st.data).toWFRo (EnvIn.of trivial) (fun l h ↦ absurd h (hnc l)) hpc (match_nil st.data)
    fun st' hm hp ↦ cont st' (fun r v h ↦ hm.regs r v h) (hm.dmem_eq (Env.wf_nil st.data) hmem) hp

end

end ProverX64V3Clmul.Pool.GPowers
