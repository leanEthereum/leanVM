/-
  Rv64mc.Proof.Bytecode.BytecodeOkB

  The bytecode facts `MainSpecB`'s second contracts of the bytecode functions (track B1d) read, stated once.

  * `BytecodeOk ws`: what the input's bytecode words are once `decodeInput` read them (fewer than `2^16` words) and
    `Bytecode::new`'s encoding check passed (`Model.validEncodingRust`, `is_valid_encoding_of_a_leanisa_program`'s
    verdict): `16 n` words, `n` a power of two at most `2^15` (`BytecodeOk.of_valid`). `main`'s decoder invariant
    gives the length bound, `is_valid_encoding`'s partial contract the verdict.
  * `PositionsOk`, `BlocksOk`: what `Bytecode::new` leaves for `Bytecode::evaluate`: every position of every
    block's members below `bound`, which is `min(len, 2^14)`, the length of `evaluate`'s `low_weights` (`BLOCK_LOG`
    is `14`), over `ESumBlocksT.BlocksW`'s representation of the blocks.

  ## Main definitions

  * `BytecodeOk`, `PositionsOk`, `BlocksOk`

  ## Main results

  * `BytecodeOk.of_valid`, `BytecodeOk.length_le`
-/

import Rv64mc.Spec.Bytecode.IsValidEncoding
import Rv64mc.Proof.Field.ESumBlocksT

namespace Rv64mc.Proof.Bytecode.BytecodeOkB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV

/-- **The input's bytecode, decoded and accepted by the encoding check**: `16 n` words, `n` a power of two at most
    `2^15`. -/
def BytecodeOk (ws : List Word) : Prop :=
  ∃ n, ws.length = 16 * n ∧ n.isPowerOfTwo ∧ n ≤ 2 ^ 15

/-- `decodeInput`'s length bound and the encoding check's verdict give `BytecodeOk`. -/
theorem BytecodeOk.of_valid {ws : List Word} (hv : Model.validEncodingRust ws = true) (hl : ws.length < 2 ^ 16) :
    BytecodeOk ws := by
  unfold Model.validEncodingRust at hv
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, decide_eq_true_eq] at hv
  obtain ⟨⟨⟨⟨h0, hp⟩, hlen⟩, -⟩, -⟩ := hv
  refine ⟨ws.length >>> 4, ?_, Nat.ne_zero_and_sub_one_eq_zero_iff_isPowerOfTwo.1 ⟨h0, hp⟩, ?_⟩
  · rw [Nat.shiftLeft_eq] at hlen; omega
  · rw [Nat.shiftRight_eq_div_pow]; omega

theorem BytecodeOk.length_le {ws : List Word} (h : BytecodeOk ws) : ws.length ≤ 2 ^ 19 := by
  obtain ⟨n, hn, -, hb⟩ := h; omega

/-- The `n` members (`32`-byte `(K, Vec<u16>)` elements from `q`, a member's positions' pointer at `+ 16` and count
    at `+ 24`): every position below `bound`. -/
def PositionsOk (m : MachineState) (q : Word) (n bound : Nat) : Prop :=
  ∀ e, e < n → ∀ t, t < (m.getMem (q + BitVec.ofNat 64 (32 * e) + 24#64)).toNat →
    (m.getHalfword (m.getMem (q + BitVec.ofNat 64 (32 * e) + 16#64) + BitVec.ofNat 64 (2 * t))).toNat < bound

/-- **The blocks `Bytecode::new` leaves**: `n` blocks (`24`-byte `Vec` headers from `a`) in `BlocksW`'s
    representation, every position of every member below `bound`. -/
def BlocksOk (env : Env) (m : MachineState) (top a : Word) (n bound : Nat) : Prop :=
  Field.ESumBlocksT.BlocksW env m top a 0 n ∧
    ∀ j, j < n → PositionsOk m (m.getMem (a + BitVec.ofNat 64 (24 * j) + 8#64))
      (m.getMem (a + BitVec.ofNat 64 (24 * j) + 16#64)).toNat bound

end Rv64mc.Proof.Bytecode.BytecodeOkB
