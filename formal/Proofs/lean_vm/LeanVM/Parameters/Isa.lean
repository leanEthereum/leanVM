/-
  LeanVM.Parameters.Isa

  The opcode codes are distinct.
-/

module

public import Spec.LeanIsa

/-!
# Opcodes and instance caps

The opcodes, their codes and the memory, table and bytecode caps are defined in `Spec.LeanIsa`.
Transcribed at leanVM
pin `127510d14c98ade4e8a97646c44fa7f1ff5e752d`, the opcodes checked again at `4af2cddd`:

* the opcode codes `g^0, …, g^5` in the order XOR, GFMUL, SET, DEREF, JUMP,
  KECCAK: `crates/leanvm_core/src/tables.rs` at `4af2cddd` (`OP_XOR`, …, `OP_KECCAK`; the
  sixth was `OP_BLAKE2S` at `127510d1`);
* the memory bounds `1 ≤ κ_mem ≤ 30`, the floor the public input's two cells: specification §sec:vm
  (`02-vm-specification.tex`) and §sec:memchan (`04-leanvm-arithmetization.tex`) at `aca3ea6a`;
  `crates/leanvm_core/src/cpu/mod.rs`, `crates/verifier/src/layout.rs`
  (`MIN_LOG_MEMORY`);
* at most `2^30` rows per table and `2^30` bytecode instructions: specification §sec:lookup-caps, "Instance
  caps", and §sec:bytecode; `crates/verifier/src/layout.rs` (`MAX_TABLE_LOG`, `MAX_LOG_BYTECODE`);

The verifier rejects an announcement outside these caps before any reduction runs
(`crates/verifier/src/layout.rs`); they are what keeps the total read count below
`2^64 - 1`, the bound the bus argument needs (specification §sec:lookup). Each cap is a log-2 size, as
announced, so that `LeanIsaProgram.logSize_le`, `HoldsPublicInput` and `Caps` state the verifier's
checks by name. The codes are symbolic powers of `g`; the value of `g`
appears only in `LeanVM.Parameters.Generator`.
-/

namespace LeanVM.Parameters

@[expose] public section

/-- Distinct opcodes have distinct codes. -/
theorem Opcode.code_injective : Function.Injective Opcode.busCode := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide +kernel)

end
end LeanVM.Parameters
