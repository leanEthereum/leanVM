/-
  LeanVM.Protocol.Compile.Rom.Eager

  The random-oracle experiment of the compiled verifier with Keccak-256 fixed on the inputs of one
  length.
-/

module

public import LeanVM.Protocol.Compile.Rom.Extract
public import LeanVM.Protocol.WithHash
public import LeanVM.Protocol.ToVCVio.Rom.ProgrammedOracle

/-!
# Keccak-256 fixed on the inputs of one length

The hash inputs of `n` bytes are finitely many, so the random oracle `Bytes →ₒ Digest256` can be
drawn on them before the experiment (`LeanVM.Protocol.Rom.programmedRO`, at the sub-domain
`ofLength n`): the logged experiment of an adversary and a verifier with `KeccakCalls` is the
average, over the tables `O : {x // ofLength n x} → Digest256`, of the experiment in which a fresh
hash query of `n` bytes is answered by `O` and logged, and every other query is answered lazily
(`logExperiment_evalDistEq_ofLength`). A bound on an event of the final log that holds for every
table holds for the logged experiment (`prEvent_logExperiment_le_of_forall_ofLength`), and one on
an event of the final cache for VCVio's `romExperiment`
(`prEvent_romExperiment_le_of_forall_ofLength`).

The log of a programmed experiment has the type of the logged experiment's, and the same entries:
a programmed entry is a hash entry whose input has `n` bytes, and its answer is the table's
(`lookH_eq_of_mem_support_progExperiment`). Every outcome of a programmed experiment is an outcome
of the logged one (`LeanVM.Protocol.Rom.support_progExperiment_subset`).
-/

namespace LeanVM.Protocol.Compile.Rom

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash LeanVM.Protocol.Rom
open LeanVM (KeccakCalls)
open OracleComp OracleSpec
open scoped ENNReal

@[expose] public section

/-- The hash inputs of `n` bytes. -/
abbrev ofLength (n : ℕ) : Bytes → Prop := fun x ↦ x.length = n

/-- The hash inputs of `n` bytes are finitely many. A proof object only, as `instFintypeDigest`. -/
noncomputable instance instFintypeOfLength (n : ℕ) : Fintype {x // ofLength n x} :=
  inferInstanceAs (Fintype (List.Vector UInt8 n))

variable {α : Type} (n : ℕ)

/-- **The logged experiment with Keccak-256 fixed on the inputs of `n` bytes**: it has the
distribution of adversary's output, verdict and final log of drawing a uniform table on the hash
inputs of `n` bytes and running the experiment programmed by it. -/
theorem logExperiment_evalDistEq_ofLength (A : OracleComp KeccakCalls α)
    (V : α → OracleComp KeccakCalls Bool) :
    logExperiment A V =ᵈ
      (($ᵗ ({x // ofLength n x} → Digest256)) >>= fun O ↦ progExperiment (ofLength n) O A V) :=
  logExperiment_evalDistEq (ofLength n) A V

/-- The probability of an event of the logged experiment is the average, over the tables on the
hash inputs of `n` bytes, of its probability in the programmed experiment. -/
theorem prEvent_logExperiment_ofLength_eq_sum_div (A : OracleComp KeccakCalls α)
    (V : α → OracleComp KeccakCalls Bool) (ev : (α × Bool) → Log → Prop) :
    Pr{let z ← logExperiment A V}[ev z.1 z.2] =
      (∑ O : {x // ofLength n x} → Digest256,
        Pr{let z ← progExperiment (ofLength n) O A V}[ev z.1 z.2]) /
          Fintype.card ({x // ofLength n x} → Digest256) :=
  prEvent_logExperiment_eq_sum_div (ofLength n) A V ev

/-- A bound on an event of the adversary's output, the verdict and the final log that holds in
the experiment programmed by every table on the hash inputs of `n` bytes holds in the logged
experiment. -/
theorem prEvent_logExperiment_le_of_forall_ofLength (A : OracleComp KeccakCalls α)
    (V : α → OracleComp KeccakCalls Bool) (ev : (α × Bool) → Log → Prop) {ε : ℝ≥0∞}
    (h : ∀ O, Pr{let z ← progExperiment (ofLength n) O A V}[ev z.1 z.2] ≤ ε) :
    Pr{let z ← logExperiment A V}[ev z.1 z.2] ≤ ε :=
  prEvent_logExperiment_le_of_forall (ofLength n) A V ev h

/-- A bound on an event of the adversary's output, the verdict and the final cache that holds in
the experiment programmed by every table on the hash inputs of `n` bytes holds in VCVio's
`romExperiment`. -/
theorem prEvent_romExperiment_le_of_forall_ofLength (A : OracleComp KeccakCalls α)
    (V : α → OracleComp KeccakCalls Bool)
    (ev : (α × Bool) → KeccakCalls.QueryCache → Prop) {ε : ℝ≥0∞}
    (h : ∀ O, Pr{let z ← progExperiment (ofLength n) O A V}[ev z.1 (cacheOf z.2)] ≤ ε) :
    Pr{let z ← romExperiment A V}[ev z.1 z.2] ≤ ε :=
  prEvent_romExperiment_le_of_forall (ofLength n) A V ev h

/-- In a programmed experiment, the final log answers every hash input of `n` bytes it holds by
the table. -/
theorem lookH_eq_of_mem_support_progExperiment (O : {x // ofLength n x} → Digest256)
    (A : OracleComp KeccakCalls α) (V : α → OracleComp KeccakCalls Bool)
    {z : (α × Bool) × Log} (hz : z ∈ support (progExperiment (ofLength n) O A V))
    {x : Bytes} (hx : x.length = n) {u : Digest256} (hu : lookH z.2 x = some u) :
    u = O ⟨x, hx⟩ :=
  lookL_eq_of_mem_support_progExperiment (ofLength n) O A V hz hx hu

end
end LeanVM.Protocol.Compile.Rom
