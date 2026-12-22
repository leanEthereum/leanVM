module

public import ProverAsm.Model.Shim.Ops

/-!
# The shim decodes the statement's hint records

`decodeHint_rec`: a hint record of the statement (`HintRec`) of a compiled shape (`Hint.Shaped`)
decodes to the Rust's hint of the same fields (`RHint.ofExec`), consuming its `AllocArm` sizes.
-/

namespace ProverAsm.Model.Shim

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Arithmetization
open ProverAsm.Model.Execute ProverAsm.Statement

@[expose] public section

/-- The Rust's hint of the statement's hint's fields. -/
def RHint.ofExec : Exec.Hint → RHint
  | .frameAddress o => .frameAddress o
  | .allocFrames ptr size stop si tail => .allocFrames ptr size stop si tail
  | .alloc ptr size => .alloc ptr size
  | .allocDyn ptr size => .allocDyn ptr size
  | .allocArm ptr sel sizes => .allocArm ptr sel sizes
  | .cellAddress ptr cell => .cellAddress ptr cell
  | .witnessStack n base len => .witnessStack n base len
  | .witnessHeap n ptr lo len => .witnessHeap n ptr lo len
  | .log2Ceil bits dst nbits floor => .log2Ceil bits dst nbits floor
  | .bitDecompose value bits nbits => .bitDecompose value bits nbits
  | .bitDecomposeExp value bits nbits => .bitDecomposeExp value bits nbits
  | .digitDecomposeExp value dst nbits ndigits digitBits start startCell =>
    .digitDecomposeExp value dst nbits ndigits digitBits start startCell
  | .windowsExp value dest pos start width count => .windowsExp value dest pos start width count
  | .fieldLimbs value base len => .fieldLimbs value base len
  | .inverse value dst => .inverse value dst

theorem RHint.toExec_ofExec (h : Exec.Hint) : (RHint.ofExec h).toExec = some h := by
  cases h <;> rfl

theorem RHint.isPrint_ofExec (h : Exec.Hint) : (RHint.ofExec h).isPrint = false := by
  cases h <;> rfl

/-- The fields of a hint with no wide field are words below `2^32`. -/
theorem fields_small {p : List Nat} {h : Exec.Hint} (hw : hintWideField h = none)
    (hsmall : ∀ j (hj : j < p.length), hintWideField h = some j ∨ p[j] < 2 ^ 32) :
    ∀ x ∈ p, x < 2 ^ 32 := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  exact (hsmall j hj).resolve_left (by simp [hw])

/-- `mapM u32_of` of words below `2^32`. -/
theorem mapM_u32Of {l : List Nat} (h : ∀ s ∈ l, s < 2 ^ 32) : (l.mapM u32Of : Dec (List Nat)) = Pure.pure l := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    rw [List.mapM_cons, u32Of_eq (h s (by simp)), ih fun s' hs' ↦ h s' (by simp [hs'])]
    simp

/-- A name by an index it has, copied. -/
theorem nameAt_eq {names : List String} {i : Nat} {n : String} (h : names[i]? = some n) :
    nameAt names i = (Shim.reserve >>= fun _ ↦ Pure.pure n) := by
  unfold nameAt; rw [h]

theorem OkOr.reserve_pure {α : Type} (v : α) : OkOr (Shim.reserve >>= fun _ ↦ Pure.pure v) v :=
  OkOr.reserve.bind (OkOr.pure v)

/-- **A hint record decodes** to the Rust's hint of its fields, its `AllocArm` sizes consumed. -/
theorem decodeHint_rec {names : List String} {rec : List Nat} {pc : Nat} {h : Exec.Hint}
    (hr : HintRec names rec pc h) (hsh : ProverAsm.Statement.Hint.Shaped h)
    (harm : ∀ s ∈ hintArmSizes h, s < 2 ^ 32) (rest : List Nat) :
    OkOr (decodeHint rec names (hintArmSizes h ++ rest)) (RHint.ofExec h, rest) := by
  obtain ⟨p, hf, -, hsmall, rfl⟩ := hr
  cases h with
  | frameAddress o =>
    subst hf
    have hall := fields_small rfl hsmall
    refine OkOr.of_eq ?_ (OkOr.pure _)
    simp_all [decodeHint, unused, u32Of, zeros, hintKind, hintArmSizes, RHint.ofExec]
  | allocFrames ptr size stop si tail =>
    subst hf
    have h0 := (hsmall 0 (by simp)).resolve_left (by simp [hintWideField])
    have h1 := (hsmall 1 (by simp)).resolve_left (by simp [hintWideField])
    have h2 := (hsmall 2 (by simp)).resolve_left (by simp [hintWideField])
    have h4 := (hsmall 4 (by simp)).resolve_left (by simp [hintWideField])
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 h4
    refine OkOr.of_eq ?_ (OkOr.pure _)
    simp_all [decodeHint, unused, u32Of, zeros, hintKind, hintArmSizes, RHint.ofExec, ProverAsm.Statement.Hint.Shaped, kOf_lane]
  | alloc ptr size =>
    subst hf
    have hall := fields_small rfl hsmall
    refine OkOr.of_eq ?_ (OkOr.pure _)
    simp_all [decodeHint, unused, u32Of, zeros, hintKind, hintArmSizes, RHint.ofExec]
  | allocDyn ptr size =>
    subst hf
    have hall := fields_small rfl hsmall
    refine OkOr.of_eq ?_ (OkOr.pure _)
    simp_all [decodeHint, unused, u32Of, zeros, hintKind, hintArmSizes, RHint.ofExec, ProverAsm.Statement.Hint.Shaped]
  | allocArm ptr sel sizes =>
    subst hf
    have hall := fields_small rfl hsmall
    have hm := mapM_u32Of harm
    refine OkOr.of_eq ?_ (OkOr.reserve_pure _)
    simp_all [decodeHint, unused, u32Of, zeros, hintKind, hintArmSizes, RHint.ofExec, ProverAsm.Statement.Hint.Shaped]
  | cellAddress ptr cell =>
    subst hf
    have hall := fields_small rfl hsmall
    refine OkOr.of_eq ?_ (OkOr.pure _)
    simp_all [decodeHint, unused, u32Of, zeros, hintKind, hintArmSizes, RHint.ofExec, ProverAsm.Statement.Hint.Shaped]
  | witnessStack n base len =>
    obtain ⟨i, hi, rfl⟩ := hf
    have hall := fields_small rfl hsmall
    refine OkOr.of_eq ?_ (OkOr.reserve_pure _)
    simp_all [decodeHint, unused, u32Of, zeros, hintKind, hintArmSizes, RHint.ofExec, nameAt_eq hi]
  | witnessHeap n ptr lo len =>
    obtain ⟨i, hi, rfl⟩ := hf
    have hall := fields_small rfl hsmall
    refine OkOr.of_eq ?_ (OkOr.reserve_pure _)
    simp_all [decodeHint, unused, u32Of, zeros, hintKind, hintArmSizes, RHint.ofExec, ProverAsm.Statement.Hint.Shaped, nameAt_eq hi]
  | log2Ceil bits dst nbits floor =>
    cases bits
    all_goals
      subst hf
      have hall := fields_small rfl hsmall
      refine OkOr.of_eq ?_ (OkOr.pure _)
      simp_all [decodeHint, unused, u32Of, zeros, hintKind, hintArmSizes, RHint.ofExec, bitsDestWords, bitsDest, ProverAsm.Statement.Hint.Shaped]
  | bitDecompose value bits nbits =>
    cases bits
    all_goals
      subst hf
      have hall := fields_small rfl hsmall
      refine OkOr.of_eq ?_ (OkOr.pure _)
      simp_all [decodeHint, unused, u32Of, zeros, hintKind, hintArmSizes, RHint.ofExec, bitsDestWords,
        bitsDest, ProverAsm.Statement.Hint.Shaped]
  | bitDecomposeExp value bits nbits =>
    cases bits
    all_goals
      subst hf
      have hall := fields_small rfl hsmall
      refine OkOr.of_eq ?_ (OkOr.pure _)
      simp_all [decodeHint, unused, u32Of, zeros, hintKind, hintArmSizes, RHint.ofExec, bitsDestWords,
        bitsDest, ProverAsm.Statement.Hint.Shaped]
  | digitDecomposeExp value dst nbits ndigits digitBits start startCell =>
    cases dst <;> cases startCell
    all_goals
      subst hf
      have hall := fields_small rfl hsmall
      refine OkOr.of_eq ?_ (OkOr.pure _)
      simp_all [decodeHint, unused, u32Of, zeros, hintKind, hintArmSizes, RHint.ofExec, bitsDestWords,
        bitsDest, ProverAsm.Statement.Hint.Shaped]
  | windowsExp value dest pos start width count =>
    cases dest
    all_goals
      subst hf
      have hall := fields_small rfl hsmall
      refine OkOr.of_eq ?_ (OkOr.pure _)
      simp_all [decodeHint, unused, u32Of, zeros, hintKind, hintArmSizes, RHint.ofExec, bitsDestWords,
        bitsDest, ProverAsm.Statement.Hint.Shaped]
  | fieldLimbs value base len =>
    subst hf
    have hall := fields_small rfl hsmall
    refine OkOr.of_eq ?_ (OkOr.pure _)
    simp_all [decodeHint, unused, u32Of, zeros, hintKind, hintArmSizes, RHint.ofExec,  ProverAsm.Statement.Hint.Shaped]
  | inverse value dst =>
    subst hf
    have hall := fields_small rfl hsmall
    refine OkOr.of_eq ?_ (OkOr.pure _)
    simp_all [decodeHint, unused, u32Of, zeros, hintKind, hintArmSizes, RHint.ofExec,  ProverAsm.Statement.Hint.Shaped]

end

end ProverAsm.Model.Shim
