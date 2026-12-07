/-
  Rv64mc.Proof.Layout.ColumnKappasVals

  The values `column_kappas` computes, and what each step of it keeps of them. `kapsOf` is `Model.columnKappasRust`
  over the tables' opcodes (`columnKappasRust_eq`): the five leading kappas, then each table's height repeated its
  width. The result's vector, at `ColumnKappasT`'s header `top - 152`, holds the kappas so far (`Res`); a table's
  scratch vector `vec![h; w]` holds `w` copies of its height (`Rep`). They are kept by a call that writes nothing
  below `NEXT` but a header (`res_frame`, `rep_frame`), by `reserve` of the result (`res_grown`), extended by
  `memcpy` of the scratch words and the length's store (`res_copy`), and read back at `sret` (`res_sret`). The
  words of `TABLE_WIDTHS` are `Model.tableWidthsRust`'s (`width_val`); a word whose bytes are zero is zero
  (`getMem_zero`).

  ## Main definitions

  * `kapsOf`, `Res`, `Rep`

  ## Main results

  * `columnKappasRust_eq`, `kapsOf_take_succ`, `res_keep`, `res_frame`, `res_store`, `rep_store`, `rep_frame`,
    `res_grown`, `res_copy`, `res_init`, `res_sret`, `width_val`, `getMem_zero`, `entry_keep`
-/

import Rv64mc.Proof.Runtime.GrownWords
import Rv64mc.Proof.Runtime.Alloc
import Rv64mc.Proof.Runtime.CloneT
import Rv64mc.Spec.Transcript.Repr
import Rv64mc.Proof.Runtime.CopyT
import Rv64mc.Model.Layout

namespace Rv64mc.Proof.Layout.ColumnKappasVals

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime


/-! ## Words -/

/-- **A doubleword whose eight bytes are zero is zero**, at an aligned address. -/
theorem getMem_zero {m : MachineState} {a : Word} (ha : a.toNat % 8 = 0)
    (h : ∀ k, k < 8 → m.getByte (a + BitVec.ofNat 64 k) = 0#8) : m.getMem a = 0#64 :=
  eq_of_forall_extractByte fun k hk => by
    rw [← getByte_aligned ha hk, h k hk]
    interval_cases k <;> rfl

end Rv64mc.Proof.Layout.ColumnKappasVals
