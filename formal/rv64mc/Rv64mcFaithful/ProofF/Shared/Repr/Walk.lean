/-
  Rv64mcFaithful.ProofF.Shared.Repr.Walk

  **`walk`'s result in memory** (`waves.md` section 2.2, owned by track E): `Result<Summary, VerifierError>`
  (`GenF.Layouts.ResultSummary`, 80 bytes), niche-encoded in `table_rows`' capacity, so `Err` is the one first word
  `2^64 - 1`. `main`, the one caller, reads that word and frees the summary's two buffers on `Ok`.

  * `SummaryAtH M a s bs`: the `Summary` at `a` is `s` (`GenF.Layouts.Summary`): `table_rows` a `Vec<u64>` and
    `bytecode_point` a `Vec<E>`, owning `bs` (their buffers, in that order), then `log_memory`, `log_inv_rate` and the
    `keccak_scalars` range's `start` and `end`; its first word is not the `Err` niche.

  ## Main definitions

  * `SummaryAtH`
-/

import Rv64mcFaithful.ProofF.Shared.Repr.Vec
import Rv64mc.Model.Walk

namespace Rv64mc.ProofF.Shared

open RiscvZkvm.Rv64 Rv64mc.Heap.Llff

/-- **The `Summary` at `a` is `s`**, owning `bs`: the first word (`table_rows`' capacity) not the `Err` niche, the two
vectors, the three words and the range. -/
def SummaryAtH (M : MachineState) (a : Word) (s : Model.SummaryRust) (bs : List Hole) : Prop :=
  M.getMem a ≠ BitVec.ofNat 64 GenF.Layouts.ResultSummary.Err.tag ∧
    ∃ b1 b2, U64VecAtH M (a + BitVec.ofNat 64 GenF.Layouts.Summary.table_rows) s.tableRows b1 ∧
      EVecAtH M (a + BitVec.ofNat 64 GenF.Layouts.Summary.bytecode_point) (s.bytecodePoint.map Model.limbs) b2 ∧
      M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Summary.log_memory) = BitVec.ofNat 64 s.logMemory ∧
      M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Summary.log_inv_rate) = BitVec.ofNat 64 s.logInvRate ∧
      M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Summary.keccak_scalars) = BitVec.ofNat 64 s.keccakScalars.1 ∧
      M.getMem (a + BitVec.ofNat 64 (GenF.Layouts.Summary.keccak_scalars + 8)) = BitVec.ofNat 64 s.keccakScalars.2 ∧
      bs = b1 ++ b2

end Rv64mc.ProofF.Shared
