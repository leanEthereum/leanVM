/-
  Rv64mc.Proof.Transcript.MerkleP.Defs

  For `Transcript::merkle`'s proof: the Model's run of `merkle` when the opening offset is out of range
  (`run_none_off`), and `List.all` from one failing element or from every element passing (`all_false`,
  `all_true`).

  ## Main results

  * `run_none_off`, `all_false`, `all_true`
-/

import Rv64mc.Tactic.Sym
import Rv64mc.Proof.Runtime.Alloc
import Rv64mc.Proof.Transcript.Common
import Lprog.Contract
import Rv64mc.Proof.Runtime.MemsetBytesT
import Rv64mc.Proof.Whir.Mem
import Rv64mc.Proof.Runtime.FinishGrow
import Rv64mc.Proof.Hash.KeccakHashT
import Rv64mc.Proof.Runtime.Memcmp

namespace Rv64mc.Proof.Transcript.MerkleP

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Protocol.Compile Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime

/-! ## The Model's run -/

theorem run_none_off {root : List (BitVec 8)} {bl : Word} {qs : List Word} {lw : Nat} {t : Model.TState}
    (h : t.proof.openings.length ≤ t.openingOffset) : (Model.TM.merkle root bl qs lw).run t = none := by
  simp only [StateT.run, Model.TM.merkle, List.getElem?_eq_none h]
  split <;> rfl

/-! ## `List.all` -/

/-- A list whose element `j` fails `f` fails `all f`. -/
theorem all_false {α : Type} {l : List α} {f : α → Bool} {j : Nat} (hj : j < l.length) (h : f l[j] = false) :
    l.all f = false :=
  List.all_eq_false.2 ⟨l[j], List.getElem_mem hj, by rw [h]; decide⟩

/-- A list whose every element passes `f` passes `all f`. -/
theorem all_true {α : Type} {l : List α} {f : α → Bool} (h : ∀ j (hj : j < l.length), f l[j] = true) :
    l.all f = true :=
  List.all_eq_true.2 fun x hx => by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
    exact h j hj

end Rv64mc.Proof.Transcript.MerkleP
