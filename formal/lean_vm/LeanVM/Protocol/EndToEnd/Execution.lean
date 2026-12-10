/-
  LeanVM.Protocol.EndToEnd.Execution

  From a stack satisfying the leanISA instance's relation to a valid execution: the adaptor's
  soundness composed with leanISA's constraint soundness.
-/

module

import LeanVM.Protocol.LeanIsa.Sound
import LeanVM.Arithmetization.Soundness.Theorem
public import LeanVM.Protocol.LeanIsa
public import LeanVM.Protocol.Extraction.Hinted

/-!
# The extracted stack has an execution

`execution_of_extracted`: a stack `q` satisfying `M3Holds` of the
leanISA instance at admissible sizes carries a witness
(`witnessOf`, the adaptor's read-back) that represents a valid execution of the program on the
input. It composes `satisfiedBy_witnessOf` (the adaptor's soundness) with `constraintSoundness`
(`Arithmetization.Soundness.Theorem`), and reads the execution's hinted values off the stack's
`KECCAK` table (`keccakRows_witnessOf`). The witness is kept, as recursion needs it.
-/

namespace LeanVM.Protocol.EndToEnd

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol.LeanIsa

@[expose] public section

/-- **The extracted stack has an execution.** On admissible sizes, a stack satisfying the leanISA
instance's relation reads back to a witness that represents a valid execution of the program on
the input, whose hinted values are the stack's `KECCAK` table's: each row's registers are the `pc`
and `fp` columns' cells, its hinted value is read off the flag word's column and the input lanes'
(`QKECCAK`'s slots). -/
theorem execution_of_extracted {prog : LeanIsaProgram} {input : PublicInput}
    {s : Sizes} {q : Column (leanIsaμ prog s)} (hs : s.Admissible prog)
    (h : M3Holds (leanIsaInstance prog s) input q) :
    ∃ t, AssignmentRepresents (witnessOf prog s q) t ∧ ValidExecution prog input t ∧
      t.keccakFree = List.ofFn fun x : Fin (s.rows 5) ↦
        let col (i : ℕ) (hi : i < 14) : K := ((leanIsaInstance prog s).column q
          ⟨opIdx 5, ⟨i, lt_of_lt_of_le (by omega) width_keccak.ge⟩⟩).values.get
            (Fin.castLE (s.rows_le 5) x)
        ((⟨col 0 (by norm_num), col 1 (by norm_num)⟩ : Registers K),
          Extraction.hintedValueOf (col 2 (by norm_num)).lane (Keccak.lane (laneState fun l ↦
            ((leanIsaInstance prog s).column q (inCol l)).values.get
              (Fin.castLE (s.rows_le 5) x)))) := by
  obtain ⟨t, hrep, hv, hk⟩ := constraintSoundness (satisfiedBy_witnessOf prog s q hs h)
  refine ⟨t, hrep, hv, hk.trans ?_⟩
  have hr := keccakRows_witnessOf prog s q (hs.rows_le_size 5)
  have := congrArg (List.map fun (y : Registers K × K × KeccakState) ↦
    (y.1, Extraction.hintedValueOf y.2.1.lane (Keccak.lane y.2.2))) hr
  rw [List.map_map, List.map_ofFn] at this
  exact this

end
end LeanVM.Protocol.EndToEnd
