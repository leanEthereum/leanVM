/-
  LeanVM.Protocol.EndToEnd.Complete.BusShare

  The honest prover's bytecode share: at the slot weights `eq(r, ·)` the program's share of a
  bytecode leaf is the stacked bytecode's value at `(z, r)`, which the deployed verifier
  evaluates itself.
-/

module

public import LeanVM.Protocol.EndToEnd.Complete.BusFramework
import LeanVM.Protocol.Keccak.Multilinear
public import LeanVM.Protocol.Whir.Complete.Tables
import LeanVM.Protocol.Verifier.EqKernel

/-!
# The bytecode's share

The bus phase reads one value of the stacked bytecode `P` (`verifyBusBalance`,
`crates/verifier/src/bus.rs`; the prover's `prove_bytecode_share`,
`crates/lean_vm_core/src/leaf.rs`): the share `S = Σ_x w_x P(z, x)` at the instructions' point
`z` and the slot weights `w = eq(r, ·)`, which is `P(z, r)`; the deployed verifier then checks
`P(z, r)` itself (`computedBytecodeValue`). The honest prover sends `bcShare prog w z`:

* `dot_slotList`: the share is the weights against the stacked bytecode's sixteen slots
  `P(z, ·)` (`slotList`);
* `bcShare_eqKernel`: at `w = eq_kernel(r)` it is the stacked bytecode's extension at `z ++ r`
  (`multilinearEval_eq_dot`, `slotList_multilinearEval`).
-/

namespace LeanVM.Protocol.EndToEnd.Complete

open LeanVM.Prover (Script)

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.LeanIsa LeanVM.Protocol.Whir.Complete LeanVM.Protocol.EndToEnd.Front Finset
open LeanVM.Protocol.KeccakGkr (multilinearEval_eq)

@[expose] public section

section Share

variable (prog : LeanIsaProgram)

/-- The stacked bytecode's sixteen slots at the instructions' point `z`, `P(z, x)`. -/
noncomputable def slotList (z : List E) : List E := (List.range 16).map (bcSlot prog · z)

theorem length_slotList (z : List E) : (slotList prog z).length = 16 := by simp [slotList]

theorem getD_slotList (z : List E) {k : ℕ} (hk : k < 16) :
    (slotList prog z).getD k 0 = bcSlot prog k z := by
  rw [slotList, List.getD_eq_getElem _ _ (by simpa using hk)]
  simp

/-- The weights' extension is the verifier's `dot(eq_kernel(r), w)`. -/
theorem multilinearEval_eq_dot (w r : List E) (hw : w.length = 16) (hr : r.length = 4) :
    multilinearEval w r = dot (eqKernel r) w := by
  have h := KeccakGkr.dot_eqKernel r w (by rw [hw, hr]; norm_num)
  rw [show (eqKernel r).take w.length = eqKernel r by
    rw [List.take_of_length_le (by rw [eqKernel_length, hw, hr]; norm_num)]] at h
  rw [h, multilinearEval_eq r w (by rw [hw, hr]; norm_num), hr, hw]
  rfl

/-- The slots' extension is the stacked bytecode's extension at `z ++ r`. -/
theorem slotList_multilinearEval (z r : List E) (hz : z.length = prog.logSize)
    (hr : r.length = 4) :
    multilinearEval (slotList prog z) r =
      multilinearEval ((bytecodeWords prog).map ofK) (z ++ r) := by
  have hlen : ((bytecodeWords prog).map ofK).length = 2 ^ (z.length + 4) := by
    rw [List.length_map, length_bytecodeWords, hz]
  rw [multilinearEval_eq_foldAll ((bytecodeWords prog).map ofK), foldAll_append,
    ← multilinearEval_eq_foldAll, multilinearEval_eq r _ (by rw [length_slotList, hr]; norm_num),
    multilinearEval_eq r _ (by rw [length_foldAll z _ 4 hlen, hr])]
  refine sum_congr rfl fun o ho ↦ ?_
  have ho' : o < 16 := by rw [hr] at ho; simpa using ho
  rw [getD_foldAll z _ 4 o hlen (by rw [hr] at ho; simpa using ho), slotList,
    List.getD_eq_getElem _ _ (by simpa using ho')]
  simp only [List.getElem_map, List.getElem_range, bcSlot, hz]
  exact congrArg _ (sum_congr rfl fun y _ ↦ mul_comm _ _)

/-- The weights against the slots are the share. -/
theorem dot_slotList (w z : List E) (hw : w.length = 16) :
    dot w (slotList prog z) = bcShare prog w z := by
  rw [KeccakGkr.dot_eq _ _ (by rw [hw, length_slotList]), hw, bcShare]
  exact sum_congr rfl fun k hk ↦ by rw [getD_slotList prog z (mem_range.mp hk)]

/-- **The share at the weights `eq_kernel(r)` is the stacked bytecode at `z ++ r`.** -/
theorem bcShare_eqKernel (z r : List E) (hz : z.length = prog.logSize) (hr : r.length = 4) :
    bcShare prog (eqKernel r) z = multilinearEval ((bytecodeWords prog).map ofK) (z ++ r) := by
  rw [← dot_slotList prog _ z (by rw [eqKernel_length, hr]; rfl),
    ← multilinearEval_eq_dot _ r (length_slotList prog z) hr,
    slotList_multilinearEval prog z r hz hr]

end Share

end
end LeanVM.Protocol.EndToEnd.Complete
