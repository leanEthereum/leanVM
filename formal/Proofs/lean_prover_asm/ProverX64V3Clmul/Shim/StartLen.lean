module

public import ProverX64V3Clmul.Shim.Contracts
public import ProverAsm.Model.Shim.StackLen
import ProverAsm.Heavy

/-!
# The length of a program that `start` returns

`start` ends with `Program::new`, whose length check (`Bytecode::new`) accepts only a power of two of at most `2^30`
instructions (`programNew_ok_len`). `StartProgram.len` says so of each program that `cpu::prove` is called on, and
`StartPost.len` of the one `start` leaves in its slot. `StartProgram.log2_len` is the bound that
the `layout_of` fragment asks of the program (`Contract.Layout.LayoutOfFragPre`).
-/

namespace ProverX64V3Clmul.Shim

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.End ProverAsm.Statement

public section

/-- **The length check on a program**: a power of two of at most `2^30` instructions, the stacked bytecode
`2^BUS_BITS` words for each. -/
@[expose] def LenOk (p : ProverAsm.Model.Shim.Program) : Prop :=
  p.decoded.prog.length.isPowerOfTwo ∧ p.decoded.prog.length ≤ 2 ^ 30 ∧
    p.stacked.size = p.decoded.prog.length <<< ProverAsm.Model.Shim.busBits

/-- **The model's `start` succeeds only on a program that passes the length check.** -/
theorem start_ok_len {hd : ProverAsm.Model.Shim.Header} {c : ProverAsm.Model.Shim.Contents} {o o' : List Bool}
    {p : ProverAsm.Model.Shim.Program} (h : (ProverAsm.Model.Shim.start hd c).run o = .ok (p, o')) : LenOk p := by
  unfold ProverAsm.Model.Shim.start at h
  simp only [StateT.run_bind] at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i r hr
  cases h
  exact ProverAsm.Model.Shim.programNew_ok_len hr

/-- The order of the hint map's entries does not matter to the length check. -/
theorem LenOk.perm {p p' : ProverAsm.Model.Shim.Program} (h : LenOk p) (hp : HintPerm p p') : LenOk p' := by
  obtain ⟨hs, -, rfl⟩ := hp
  exact h

/-- **Each program that `cpu::prove` is called on passes the length check.** -/
theorem StartProgram.len {x : Input} {p : ProverAsm.Model.Shim.Program} (h : StartProgram x p) : LenOk p := by
  obtain ⟨A, pI, pH, pA, pNB, pNL, pS, pE, pV, o, -, -, -, q, hq, hp⟩ := h
  refine LenOk.perm ?_ hp
  unfold startRun at hq
  rw [StateT.run'_eq] at hq
  cases hr : (ProverAsm.Model.Shim.start (ProverAsm.Model.Shim.Header.ofInput x A pI pH pA pNB pNL pS pE pV)
      (ProverAsm.Model.Shim.Contents.ofAreas A)).run o with
  | error e => rw [hr] at hq; cases hq
  | ok r => rw [hr] at hq; cases hq; exact start_ok_len hr

/-- **The log-size of each program that `cpu::prove` is called on is at most `30`**, so below the `32` at which
`layout_of`'s 32-bit shift wraps around. -/
theorem StartProgram.log2_len {x : Input} {p : ProverAsm.Model.Shim.Program} (h : StartProgram x p) :
    p.decoded.prog.length.log2 ≤ 30 := by
  by_cases h0 : p.decoded.prog.length = 0
  · rw [h0]; decide
  · exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).1 ((Nat.log2_self_le h0).trans h.len.2.1)

/-- **The program that `start` leaves in its slot passes the length check.** -/
theorem _root_.ProverAsm.Model.End.StartPost.len {PR : ProgramRepr} {x : Input} {outp res : BitVec 64} {σ σ' : RtState}
    {m : MachineData} {d' : DataMem} (h : StartPost PR x outp res σ m σ' d') (h0 : fieldOf d' res 0 ≠ 2 ^ 64 - 1) :
    ∃ p bl, PR.programAt d' res p bl ∧ LenOk p := by
  obtain ⟨A, pI, pH, pA, pNB, pNL, pS, pE, pV, o, -, -, -, -, -, -, -, -, -, -, h⟩ := h
  split at h
  · exact absurd h.1 h0
  · rename_i p o' hs
    obtain ⟨-, p', bl, hp, hat, -⟩ := h
    exact ⟨p', bl, hat, (start_ok_len hs).perm hp⟩

end

#guard_axioms StartProgram.log2_len

end ProverX64V3Clmul.Shim
