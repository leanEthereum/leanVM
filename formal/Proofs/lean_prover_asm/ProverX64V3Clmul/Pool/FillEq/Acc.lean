module

public import ProverX64V3Clmul.Pool.FillEq.Exec
public import ProverX64V3Clmul.Pool.GPowers.Fill
public import ProverAsm.Runtime.Sites.FillEqTableModel
public import ProverAsm.Runtime.RegsIn
public import Elf.X64.Sym.StripAcc

/-! # What `fill_eq_table`'s trampoline accesses

`FillR`: the bytes it reads but its output and its stack. `run_noneAcc`: a block without memory accesses, within any
`Rd` and `Wr`. -/

namespace ProverX64V3Clmul.Pool.FillEq

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime (EnvIn exec_atIn FillLayout addrOf fillConst)

@[expose] public section

/-- The bytes the trampoline reads: the tables `high` and `low`, the environment's words and the constant. -/
def FillR [Kraken.Labels] (y : FillLayout) (p : BitVec 64) : Prop :=
  y.Reads p ∨ (∃ w ∈ y.words, InRange w.1 8 p) ∨ InRange (addrOf fillConst) 32 p

end

public section

variable {P : BitVec 64 → Prop}

/-- A word of the environment. -/
theorem word_in [Kraken.Labels] {y : FillLayout} (hR : ∀ q, FillR y q → P q) {a : BitVec 64} {x : Nat}
    (hm : (a, x) ∈ y.words) : ∀ i < 8, P (a + BitVec.ofNat 64 i) :=
  fun _ hi ↦ hR _ (.inr (.inl ⟨_, hm, ProverAsm.Runtime.inRange_ofNat hi (by decide)⟩))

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

variable [Host] {Rd Wr : BitVec 64 → Prop}

/-- `GPowers.run_none` within `Rd` and `Wr`. -/
theorem run_noneAcc {ds : List Directive} {K : Nat} {S' : SState} {x : Exit}
    (hk : ds.IsInfixAt Host.prog K) (hx : exec ds GPowers.noneS = some (S', x))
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

end ProverX64V3Clmul.Pool.FillEq
