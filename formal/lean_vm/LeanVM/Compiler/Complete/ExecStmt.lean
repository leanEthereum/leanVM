/-
  LeanVM.Compiler.Complete.ExecStmt

  One placed statement's instructions and fired hints as tracked segments of the reference run
  (`ExecWalk.lean`'s statements): one instruction, a `JUMP`, a plain instruction with its hints
  (`op_tracked`), a control statement's head (`head_tracked`).
-/

module

public import LeanVM.Compiler.Complete.ExecWalk

/-!
# One statement, tracked

The reference run's step at an instruction of the function is the instruction's meaning on the
honest memory (`Holds`, `JumpAt`, from `cplS`); the executor's instruction there is the labelled
one (`IW.Ok.ops`) and its hints the hoisted code's (`IW.Ok.hints`). What the executor needs of the
track comes from the modedness check's state (`MInv`, `opIn_sound`, `lhintIn_sound`) and, for an
instruction the check ties to a core atom or a hint reading heap bits, from (a) through the
invariant that every address the steps so far wrote is on the track.
-/

namespace LeanVM.Compiler.Complete

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Prover.Exec

@[expose] public section

namespace IW

variable {X : IW}

/-! ## The memory and the code -/

theorem Ok.log28 (hX : X.Ok) : logMem (X.T.total X.W.fsB) ≤ 28 := by
  have h := hX.U28
  unfold maxCells at h
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h

theorem Ok.fp_lt (hX : X.Ok) : X.fp < maxCells := by
  have := hX.nextFrame
  omega

/-- A read of the honest memory at `g^c` is the reference's word, within the memory. -/
theorem Ok.read (hX : X.Ok) {c : ℕ} {v : E} (hc : c < 2 ^ 62) (h : X.L.read (g ^ c) = some v) :
    c < X.U ∧ X.M c = v := by
  have hr := refRd_img hX.log28 X.L c v hc h
  exact ⟨img_lt hX.log28 hr.1 h, hr.2⟩

/-- A read through the frame at an offset below `2^28`. -/
theorem Ok.readF (hX : X.Ok) {o : ℕ} {v : E} (ho : o < 2 ^ 28)
    (h : X.L.read (addressOfIndex X.fp * addressOfIndex o) = some v) :
    X.fp + o < X.U ∧ X.M (X.fp + o) = v := by
  have hf := hX.fp_lt
  unfold maxCells at hf
  rw [show addressOfIndex X.fp * addressOfIndex o = g ^ (X.fp + o) by rw [pow_add]] at h
  exact hX.read (by omega) h

/-- The instruction at `pos` of the placed body is the hoisted code's, loaded. -/
theorem Ok.code (hX : X.Ok) {pos : ℕ} {o : LOp} (ho : (blockOps X.pf.fn.body 0)[pos]? = some o) :
    ∃ hp : pos < X.l.code.size, X.l.code[pos].op = o ∧
      X.prog.fetch (addressOfIndex (X.pc0 + pos)) = some (X.Γ.R o).toLeanIsaInstruction ∧
      X.pc0 + pos < 2 ^ X.prog.logSize - 1 := by
  rw [← hX.codeOps] at ho
  have hl := hX.loaded.at ho
  rw [List.getElem?_map, Array.getElem?_toList] at ho
  obtain ⟨i, hi, he⟩ := Option.map_eq_some_iff.mp ho
  obtain ⟨hp, rfl⟩ := Array.getElem?_eq_some_iff.mp hi
  exact ⟨hp, he, hl⟩

/-- The executor's instruction at `pos`, the labelled one, its offsets small. -/
theorem Ok.op (hX : X.Ok) {pos : ℕ} {o : LOp} (ho : (blockOps X.pf.fn.body 0)[pos]? = some o) :
    ∃ op, X.C.ops[X.pc0 + pos]? = some op ∧ LeanVM.Compiler.OpOf o op ∧ OpSmall op := by
  obtain ⟨hp, he, -⟩ := hX.code ho
  obtain ⟨op, h1, h2, h3⟩ := hX.ops pos hp
  exact ⟨op, h1, he ▸ h2, h3⟩

/-- The next instruction is in the table. -/
theorem Ok.next_lt (hX : X.Ok) {pos : ℕ} {o : LOp} (ho : (blockOps X.pf.fn.body 0)[pos]? = some o) :
    X.pc0 + pos + 1 < X.C.ops.size := by
  obtain ⟨-, -, -, h⟩ := hX.code ho
  rw [hX.opsSize]
  omega

/-! ## One instruction -/

theorem instr_tracked : InstrTrackedStmt := by
  intro X hX pos o ho hj hh a a1 a2 hH hO
  obtain ⟨-, -, hf, -⟩ := hX.code ho
  obtain ⟨op, hop, hof, -⟩ := hX.op ho
  refine TSeg.single hop hH (hO op hof) ?_ (hX.next_lt ho) hX.fp_lt
  have hs : step X.prog X.L ⟨addressOfIndex (X.pc0 + pos), addressOfIndex X.fp⟩ =
      some ⟨addressOfIndex (X.pc0 + pos + 1), addressOfIndex X.fp⟩ := by
    rw [step_of_fetch_eq_some hf]
    exact (execute_iff_holds (by rw [Site.R_isJump]; exact hj)).mpr ⟨hh, rfl⟩
  exact hs

theorem jump_tracked : JumpTrackedStmt := by
  intro X hX pos oc od of ho fall taken hJ htgt a a1 hH hc hd hfw
  obtain ⟨-, -, hf, -⟩ := hX.code ho
  obtain ⟨op, hop, hof, hsm⟩ := hX.op ho
  cases hof
  obtain ⟨c, d, fv, hrc, hrd, hrf, hcK, hdK, hfK, hfall, htaken⟩ := hJ
  simp only [OpSmall] at hsm
  have ec := (hX.readF hsm.1 hrc).2
  have hstep : step X.prog X.L ⟨addressOfIndex (X.pc0 + pos), addressOfIndex X.fp⟩ =
      some (if c = 0 then ⟨addressOfIndex (X.pc0 + pos + 1), addressOfIndex X.fp⟩
        else ⟨d.limb 0, fv.limb 0⟩) := by
    rw [step_of_fetch_eq_some hf]
    exact execute_jump_iff.mpr ⟨c, d, fv, hrc, hrd, hrf, hcK, hdK, hfK, rfl⟩
  by_cases h0 : c = 0
  · simp only [h0, ↓reduceIte] at hstep
    refine Or.inl ⟨hfall h0, TSeg.single hop hH ⟨hc, hd, hfw, fun hne => absurd (ec.trans h0) hne, rfl⟩
      hstep (hX.next_lt ho) hX.fp_lt⟩
  · simp only [h0, ↓reduceIte] at hstep
    obtain ⟨pc', fp', hpc, hfp, hpcl, hfpl⟩ := htgt d fv (htaken h0)
    have ef : (X.M (X.fp + of)).limb 0 = g ^ fp' := by rw [(hX.readF hsm.2.2 hrf).2, hfp]
    refine Or.inr ⟨d, fv, pc', fp', htaken h0, hpc, hfp, TSeg.single hop hH
      ⟨hc, hd, hfw, fun _ => ⟨fp', hfpl, ef⟩, rfl⟩ ?_ hpcl hfpl⟩
    rw [hpc, hfp]
    exact hstep

end IW

end
end LeanVM.Compiler.Complete

/-- info: 'LeanVM.Compiler.Complete.IW.jump_tracked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.Complete.IW.jump_tracked
