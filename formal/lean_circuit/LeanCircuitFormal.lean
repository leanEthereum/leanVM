module

public import LeanCircuitFormal.Spec.Theorems
public import LeanCircuitFormal.Spec.Decode
public import LeanCircuitFormal.Xmss
public import LeanCircuitFormal.Da.Sem
public import LeanCircuitFormal.Sphincs.Sem
public import LeanCircuitFormal.Binding

/-!
# leanCircuit's leaves

leanCircuit proves fixed circuits, written in Clean (`crates/lean_circuit/clean`), with leanVM's
proof system and no virtual machine. Its statements are in `LeanCircuitFormal/Spec/`: the relation a
proof shows (`Spec/Circuit.lean`, `Satisfied`), a leaf statement's digest (`Spec/Statement.lean`),
the end statements (`Spec/Theorems.lean`), and the Lean reference of the circuit verifier
(`Spec/Verifier.lean`, `Spec/Decode.lean`), which `scripts/vectors.sh` checks against the Rust.

The proof of `xmssLeafSound` reads the generator's output symbolically (`Xmss/Build.lean`): the
compiler preserves each Clean row body's constraints and flushes (`Compile.lean`), structure columns
are the functions of the row they name (`Structure.lean`), the generator's words are the field's
(`Field.lean`, `g` of order `2^64 - 1`), a balanced bus is a set of lookups and the Keccak component
a function channel (`Bus.lean`). The leanXMSS circuit's wires then link its rows
(`Xmss/Lookups.lean`), its tables compute WOTS chains, the leaf sponge, Merkle paths, the claim
list and the statement (`Xmss/Sem/`), and their lanes are the bytes `LeanXmss.verifyWithKeccak` hashes
(`Hash/`). What is not proved is in `../LIMITATIONS.md`.
-/

public section

namespace LeanCircuitFormal

/-- **The circuit SNARK's knowledge soundness and completeness theorems**, assembled from
`Protocol.Soundness`, `Protocol.Completeness`, and `Protocol.KeccakRingWhir`. -/
theorem circuitIvKnowledgeSoundness_holds : CircuitIvKnowledgeSoundness :=
  fun _ hscope _ _ hA ↦ Protocol.circuitIv_knowledgeSoundnessRpm hscope hA

theorem circuitKnowledgeSoundness_holds : CircuitKnowledgeSoundness :=
  fun _ hscope _ _ hA ↦ Protocol.circuit_knowledgeSoundnessRpm hscope hA

theorem circuitIvCompleteness_holds : CircuitIvCompleteness :=
  fun _ hscope _ _ _ _ hρ hsat hpad _ hfuel ↦
    Protocol.circuitIv_completenessRpm hscope hρ hsat hpad hfuel

theorem circuitCompleteness_holds : CircuitCompleteness :=
  fun _ hscope _ _ _ hρ hsat hpad _ hfuel ↦
    Protocol.circuit_completenessRpm hscope hρ hsat hpad hfuel

theorem circuitMsgErrBound_holds : CircuitMsgErrBound :=
  fun c' ↦ ⟨Protocol.circuitMsgErr_le_124 c', fun h ↦ by
    rw [Protocol.circuitMsgErr_eq_εmsg h]; rfl⟩

/-- **The end theorems** of leanCircuit. -/
theorem theorems_hold : Theorems :=
  ⟨xmssLeafSound, xmssStatementBinds, Da.fixedDaLeafSound, fixedDaStatementBinds,
    Sphincs.sphincsLeafSound, sphincsStatementBinds,
    circuitIvKnowledgeSoundness_holds, circuitKnowledgeSoundness_holds,
    circuitIvCompleteness_holds, circuitCompleteness_holds, circuitMsgErrBound_holds⟩

/-! The build fails if an end theorem's axiom footprint ever grows beyond Lean's three standard
axioms. -/

/-- info: 'LeanCircuitFormal.theorems_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms theorems_hold

end LeanCircuitFormal

end
