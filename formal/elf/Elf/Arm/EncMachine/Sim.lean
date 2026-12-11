module

public import Elf.Arm.EncMachine
public import Elf.Arm.Encoding.Sound
public import Elf.Arm.Encoding.Det
public import Elf.Arm.ByteMachine.Loaded

/-!
# The machine that decodes by the A64 encoding runs as the byte machine does

A step of the byte machine (`ByteMachine.step1`) decodes with `decodeArmWord`. The instruction it
decodes is one the word encodes (`decodeArmWord_sound`), and the word encodes no other
(`Encodes.det`), so the step is a step of `EncMachine` (`step1_of_step1`), and whatever every run
of the byte machine reaches, every run of `EncMachine` reaches (`run_of_run`). `run_of_loaded` is
`ByteMachine.run_of_loaded` for `EncMachine`, and `encodes_of_match` gives, for bytes that
`matchArmProgram` accepts, the instruction each word encodes.
-/

namespace NativeRustcArm.EncMachine

open NativeRustc.Binary.Arm NativeRustc.Binary.Elf64 NativeRustcArm.Encoding
open NativeRustcArm.ByteMachine
open NativeRustcArm.BinaryBridge

/-- A step of the byte machine is a step of the machine that decodes by `Encodes`. -/
public theorem step1_of_step1 {s : State} {post : @Post State} (h : ByteMachine.step1 s post) :
    step1 s post := by
  unfold ByteMachine.step1 ByteMachine.step at h
  cases hw : fetch s.code (pcAddr s.cpu.pc) with
  | none => rw [hw] at h; exact h.elim
  | some w =>
    simp only [hw] at h
    cases hd : decodeArmWord (pcAddr s.cpu.pc) w with
    | error e => simp only [hd] at h; exact h.elim
    | ok i =>
      simp only [hd] at h
      have henc := decodeArmWord_sound _ _ _ hd
      refine ⟨w, hw, ⟨i, henc⟩, fun j hj => ?_⟩
      cases Encodes.det henc hj
      exact h

/-- Whatever every run of the byte machine reaches, every run of the machine that decodes by
`Encodes` reaches. -/
public theorem run_of_run {post : @Post State} {s : State} (h : ByteMachine.Run post s) :
    Run post s := by
  induction h with
  | done s hp => exact .done _ hp
  | step s mid hstep _ ih => exact .step _ mid (step1_of_step1 hstep) ih

/-- **`run_of_loaded` for the machine that decodes by `Encodes`.** Let `lay` be a layout that
passes the structural checks for `spec`, and let no PC-relative instruction of a function of `spec`
have a literal operand. If the code memory holds, at the address `lay` gives each function of
`spec`, bytes that `matchArmProgram` accepts for it under the label table of `lay` (with no label
left unresolved and no relaxed `ADRP` pair), then whatever every run from `s` of the `Host` that
`mkArmHost` builds from `spec` and `lay` reaches, every run from `s` over that code memory of the
machine that decodes by the A64 encoding reaches, with the code unchanged. -/
public theorem run_of_loaded (spec : ArmElfSpec) (lay : ArmElfLayout)
    (hst : lay.structuralOk spec = true)
    (hsym : ∀ fn ∈ spec.codeFns, symbolicTargets fn.2 = true) {code : CodeMem}
    (hload : Loaded code (tableLookup (lay.labelTable spec)) (lay.placedFns spec))
    {post : @Post MachineState} {s : MachineState}
    (h : Eventually (@_root_.step1 (mkArmHost spec lay hst).layout
      (@Host.exe (mkArmHost spec lay hst))) post s) :
    Run (fun b => b.code = code ∧ post b.cpu) ⟨code, s⟩ :=
  run_of_run (ByteMachine.run_of_loaded spec lay hst hsym hload h)

/-- Bytes that `matchArmProgram` accepts for a program hold, at the offset of each instruction of
the program, a word that encodes an instruction that `armInstrMatches` accepts for it. -/
public theorem encodes_of_match {bytes : ByteArray} {vaddr : Nat} {prog : Program}
    {lookup : Label → Option Nat} {allowExt : Label → Bool}
    (h : matchArmProgram bytes vaddr prog lookup allowExt false = .ok ()) :
    ∀ j e, prog[j]? = some (.instr e) →
      ∃ w dec, readU32LE bytes (codeOffset prog j) = some w ∧
        Encodes (vaddr + codeOffset prog j) w dec ∧
        armInstrMatches e dec (vaddr + codeOffset prog j) lookup allowExt = true := by
  intro j e hj
  obtain ⟨w, dec, hw, hd, hm⟩ := (matchArmProgram_sound h).2.2 j e hj
  exact ⟨w, dec, hw, decodeArmWord_sound _ _ _ hd, hm⟩

end NativeRustcArm.EncMachine
