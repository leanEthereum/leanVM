/-
  Rv64mcFaithful.ProofF.Hash.KeccakF.Tables

  What `keccak_f`'s code reads of the faithful image's constant tables (`Rv64mc.GenF.Verifier.Hash.KeccakF`'s words,
  the same values as the legacy image's): the round constants are `Model.keccakRCRust` (`rc_words`), the `π` table's
  doublewords times eight are `8 Model.keccakPiRust` (`pi_word`), the `ρ` table's sign-extended 32-bit words are
  `Model.keccakRhoRust` (`rho_word`). The legacy `Proof/Hash/KeccakF/Tables.lean` states the same of the legacy
  image's words.

  ## Main results

  * `rc_words`, `pi_word`, `pi_lt`, `pi_inj`, `rho_word`, `rho_lt`
-/

import Rv64mc.Proof.Hash.KeccakF.Tables
import Rv64mc.GenF.Tmpl.Verifier.Hash.KeccakF

namespace Rv64mc.ProofF.Hash.KeccakF

open RiscvZkvm.Rv64 Lprog
open Rv64mc.GenF.Verifier.Hash.KeccakF (d_c192_f8e6964a_words d_c200_f4afdee4_words d_c100_179d68cc_words)

/-- The round constants' table is `KECCAK_RC`. -/
theorem rc_words : ∀ c < 24, d_c192_f8e6964a_words.getD c 0 = Model.keccakRCRust.getD c 0 := by decide

theorem pi_word : ∀ i < 25,
    d_c200_f4afdee4_words.getD i 0 <<< 3 = BitVec.ofNat 64 (8 * Model.keccakPiRust.getD i 0) := by
  decide

theorem pi_lt : ∀ i < 25, Model.keccakPiRust.getD i 0 < 25 := by decide

theorem pi_inj : ∀ i < 25, ∀ j < 25, i ≠ j → Model.keccakPiRust.getD i 0 ≠ Model.keccakPiRust.getD j 0 := by
  decide

theorem rho_lt : ∀ i < 25, Model.keccakRhoRust.getD i 0 < 64 := by decide

theorem rho_word : ∀ i < 25,
    (UnOp.sext .b4).eval (dwLoad .b4 (d_c100_179d68cc_words.getD (i / 2) 0) (4 * (i % 2))) =
      BitVec.ofNat 64 (Model.keccakRhoRust.getD i 0) := by
  decide

end Rv64mc.ProofF.Hash.KeccakF
