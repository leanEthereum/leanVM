/-
  LeanVM.Guest.B2C.CountT

  Traced counted runs: a counted run whose states all satisfy a predicate and that visits a state
  of each of a set of demands.
-/

module

public import LeanVM.Guest.B2C.Count
public import Mathlib.Data.List.Forall2
import LeanVM.Semantics.Lemmas

/-!
# Traced counted runs

`RunT prog L free P D s t c`: a counted run from `s` to `t` (`RunC`) whose states before `t` all
satisfy `P`, and whose `KECCAK` steps (`keccakSteps`), in order, meet the demands `D` one to one. Traced
runs compose (`RunT.trans`, the demands appended), weaken (`RunT.mono`, `RunT.imp`) and are built one
instruction at a time (`runT_step`): a step demands its state if it is a `KECCAK`, nothing else.
-/

namespace LeanVM.Guest.B2C

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Exec

@[expose] public section

/-- The registers of the `KECCAK` steps in `n` steps from `r`, in run order, stepping as `run`
does; the list stops at a step that fails. -/
noncomputable def keccakSteps {κ : ℕ} (prog : LeanIsaProgram) (L : MemoryImage κ) (free : Registers K → Vector UInt8 18) :
    ℕ → Registers K → List (Registers K)
  | 0, _ => []
  | n + 1, r =>
    match prog.fetch r.pc, step prog L free r with
    | some ins, some r' => (if ins.opcode = .keccak then [r] else []) ++ keccakSteps prog L free n r'
    | _, _ => []

/-- **A traced counted run**: a counted run from `s` to `t` whose states before `t` satisfy `P`, its
`KECCAK` steps in order meeting the demands `D`. -/
def RunT {κ : ℕ} (prog : LeanIsaProgram) (L : MemoryImage κ) (free : Registers K → Vector UInt8 18) (P : Registers K → Prop)
    (D : List (Registers K → Prop)) (s t : Registers K) (c : Opcode → ℕ) : Prop :=
  ∃ n, run prog L free n s = some t ∧ (∀ op, opcodeCountInRun prog L free op n s = c op) ∧
    (∀ k < n, ∀ r, run prog L free k s = some r → P r) ∧
    List.Forall₂ (fun d r ↦ d r) D (keccakSteps prog L free n s)

section

variable {κ : ℕ} {prog : LeanIsaProgram} {L : MemoryImage κ} {free : Registers K → Vector UInt8 18} {P P' : Registers K → Prop}
  {D D' D₁ D₂ : List (Registers K → Prop)} {s t u : Registers K} {c c₁ c₂ : Opcode → ℕ}

theorem keccakSteps_add {m n : ℕ} {s r : Registers K} (h : run prog L free m s = some r) :
    keccakSteps prog L free (m + n) s = keccakSteps prog L free m s ++ keccakSteps prog L free n r := by
  induction m generalizing s with
  | zero => simp at h; subst h; simp [keccakSteps]
  | succ m ih =>
    have hne := ne_final_of_run_succ h
    rw [run_succ_of_ne_final hne, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨s', hs', hrest⟩ := h
    obtain ⟨ins, hins⟩ : ∃ ins, prog.fetch s.pc = some ins := by
      cases hf : prog.fetch s.pc with
      | none => rw [step_eq_none_of_fetch_eq_none hf] at hs'; exact absurd hs' (by simp)
      | some ins => exact ⟨ins, rfl⟩
    rw [show m + 1 + n = (m + n) + 1 by omega]
    simp only [keccakSteps, hins, hs', ih hrest, List.append_assoc]

theorem RunT.runC (h : RunT prog L free P D s t c) : RunC prog L free s t c :=
  let ⟨n, h1, h2, _⟩ := h
  ⟨n, h1, h2⟩

theorem RunT.refl (s : Registers K) : RunT prog L free P [] s s 0 :=
  ⟨0, rfl, fun _ ↦ rfl, fun _ hk ↦ absurd hk (Nat.not_lt_zero _), by simp [keccakSteps]⟩

theorem RunT.mono (h : RunT prog L free P D s t c) (hP : ∀ r, P r → P' r) : RunT prog L free P' D s t c := by
  obtain ⟨n, h1, h2, h3, h4⟩ := h
  exact ⟨n, h1, h2, fun k hk r hr ↦ hP r (h3 k hk r hr), h4⟩

/-- Weaker demands, one to one. -/
theorem RunT.imp (h : RunT prog L free P D s t c) (hD : List.Forall₂ (fun d d' ↦ ∀ r, d r → d' r) D D') :
    RunT prog L free P D' s t c := by
  obtain ⟨n, h1, h2, h3, h4⟩ := h
  refine ⟨n, h1, h2, h3, ?_⟩
  clear h1 h2 h3
  generalize keccakSteps prog L free n s = ks at h4 ⊢
  induction h4 generalizing D' with
  | nil => cases hD; exact .nil
  | cons ha _ ih =>
    cases hD with
    | cons hb hD' => exact .cons (hb _ ha) (ih hD')

theorem RunT.congrD (h : RunT prog L free P D s t c) (e : D = D') : RunT prog L free P D' s t c := e ▸ h

theorem RunT.trans (h₁ : RunT prog L free P D₁ s t c₁) (h₂ : RunT prog L free P D₂ t u c₂) :
    RunT prog L free P (D₁ ++ D₂) s u (c₁ + c₂) := by
  obtain ⟨m, hm, hcm, hpm, hdm⟩ := h₁
  obtain ⟨n, hn, hcn, hpn, hdn⟩ := h₂
  have shift : ∀ k, run prog L free (m + k) s = run prog L free k t := fun k ↦ by rw [run_add, hm]; rfl
  refine ⟨m + n, by rw [shift]; exact hn, fun op ↦ ?_, fun k hk r hr ↦ ?_, ?_⟩
  · rw [runCount_add_of_run hm, hcm, hcn, Pi.add_apply]
  · rcases Nat.lt_or_ge k m with h | h
    · exact hpm k h r hr
    · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le h
      rw [shift] at hr
      exact hpn k' (by omega) r hr
  · rw [keccakSteps_add hm]
    exact List.rel_append hdm hdn

/-- One step from a fetched instruction away from the last slot, counting its opcode, from a state
satisfying `P`: a `KECCAK` demands `d`, which its state meets, any other instruction nothing. -/
theorem runT_step {pc : ℕ} {fp : K} {ins : OffsetInstruction} {r : Registers K} {D : List (Registers K → Prop)}
    (hf : prog.fetch (addressOfIndex pc) = some ins.toLeanIsaInstruction) (hpc : pc < 2 ^ prog.logSize - 1)
    (h : execute L free ⟨addressOfIndex pc, fp⟩ ins.toLeanIsaInstruction = some r) (hP : P ⟨addressOfIndex pc, fp⟩)
    (hD : List.Forall₂ (fun d r ↦ d r) D
      (if ins.toLeanIsaInstruction.opcode = .keccak then [⟨addressOfIndex pc, fp⟩] else [])) :
    RunT prog L free P D ⟨addressOfIndex pc, fp⟩ r (fun op ↦ if op = ins.toLeanIsaInstruction.opcode then 1 else 0) := by
  have hf' : prog.fetch (⟨addressOfIndex pc, fp⟩ : Registers K).pc = some ins.toLeanIsaInstruction := hf
  have hs : step prog L free ⟨addressOfIndex pc, fp⟩ = some r := by rw [step_of_fetch_eq_some hf', h]
  refine ⟨1, ?_, fun op ↦ ?_, fun k hk r' hr' ↦ ?_, ?_⟩
  · rw [run_succ_of_ne (gpow_ne_pcFinal hpc), hs]
    rfl
  · simp only [opcodeCountInRun, hf', hs]
    by_cases ho : op = ins.toLeanIsaInstruction.opcode
    · simp [ho]
    · simp [ho, Ne.symm ho]
  · obtain rfl : k = 0 := by omega
    obtain rfl := Option.some.inj hr'
    exact hP
  · simp only [keccakSteps, hf', hs, List.append_nil]
    exact hD

/-- A non-`JUMP` that `Holds` falls through, counting its opcode. -/
theorem runT_fallThrough {pc : ℕ} {fp : K} {ins : OffsetInstruction} {D : List (Registers K → Prop)}
    (hf : prog.fetch (addressOfIndex pc) = some ins.toLeanIsaInstruction) (hpc : pc < 2 ^ prog.logSize - 1)
    (hj : ins.isJump = false) (h : Holds L free pc fp ins) (hP : P ⟨addressOfIndex pc, fp⟩)
    (hD : List.Forall₂ (fun d r ↦ d r) D
      (if ins.toLeanIsaInstruction.opcode = .keccak then [⟨addressOfIndex pc, fp⟩] else [])) :
    RunT prog L free P D ⟨addressOfIndex pc, fp⟩ ⟨addressOfIndex (pc + 1), fp⟩
      (fun op ↦ if op = ins.toLeanIsaInstruction.opcode then 1 else 0) :=
  runT_step hf hpc ((execute_iff_holds hj).mpr ⟨h, rfl⟩) hP hD

/-- A `JUMP` goes where it `JumpsTo`, counting one `JUMP`, demanding nothing. -/
theorem runT_jump {pc : ℕ} {fp : K} {oc od of : ℕ} {r : Registers K}
    (hf : prog.fetch (addressOfIndex pc) = some (OffsetInstruction.jump oc od of).toLeanIsaInstruction)
    (hpc : pc < 2 ^ prog.logSize - 1) (h : JumpsTo L pc fp oc od of r) (hP : P ⟨addressOfIndex pc, fp⟩) :
    RunT prog L free P [] ⟨addressOfIndex pc, fp⟩ r (fun op ↦ if op = .jump then 1 else 0) :=
  runT_step hf hpc (execute_jump_iff.mpr h) hP .nil

end

end
end LeanVM.Guest.B2C
