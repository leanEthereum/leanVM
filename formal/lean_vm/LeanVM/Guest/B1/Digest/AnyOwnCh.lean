/-
  LeanVM.Guest.B1.Digest.AnyOwnCh

  `child_claim_list_any`'s static facts for its token accesses and spec decoration.
-/

module

public import LeanVM.Guest.B1.Digest.AnyOwnLast
public import LeanVM.Guest.B1.Digest.ClaimOwnCh
public import LeanVM.Guest.B1.Digest.AnyBody
public import LeanVM.Guest.B1.Digest.PlacedPops
import LeanVM.Guest.ValRef
import LeanVM.KernelRfl
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.Data.ValNames.child_claim_list_any

/-!
# The walk by hinted indices' node

`any_ownOk`: `child_claim_list_any`'s branch conditions and pointers `mid`, `last` from its parameters, each run's
token accesses (`sItems`, `tokLoads`), its first frames' messages read at its witness hints and their
decorations, each run's skeleton (its hints, then its callees), its kinds. `any_copies`: each run's returned words
copied from its last claims' callee's. `any_allocs`: each run's one `HeapBuf`, the chain buffer.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.Value LeanVM.Guest.Value.Keccak

@[expose] public section

/-- The chain buffer's pointer. -/
abbrev anChain : V := .n (val% «child_claim_list_any» "chain")

/-- **`child_claim_list_any`'s static facts.** -/
theorem any_ownOk :
    (atomsIn anPre).any (isConstAt (.n 36) 1 0) = true ∧
    (atomsIn anPre).any (isAddAt anC (.n (val% «child_claim_list_any» "bigs")) (.n 36)) = true ∧
    (atomsIn anZpre).any (isConstAt (.n 38) 1 0) = true ∧
    (atomsIn anZpre).any (isAddAt anC2 (.n (val% «child_claim_list_any» "groups")) (.n 38)) = true ∧
    (monoOf (atomsIn anPre) 40 (.n (val% «child_claim_list_any» "last"))).isPerm
      (anChain :: List.replicate keccakState (.n (val% «child_claim_list_any» "bigs")) ++
        List.replicate keccakState (.n (val% «child_claim_list_any» "groups"))) = true ∧
    monoIs (atomsIn anPre) (.n (val% «child_claim_list_any» "mid")) anChain (.n (val% «child_claim_list_any» "bigs"))
      keccakState = true ∧
    anSel0.all sFlat = true ∧ anSel1.all sFlat = true ∧ anSel2.all sFlat = true ∧
    sItems (tb anyBits) [] anSel0 = [.kid] ∧
    sItems (tb anyBits) [] anSel1 = [.ld true (.n 236) anChain (keccakState + fsToken), .kid, .kid] ∧
    sItems (tb anyBits) [] anSel2 = [.ld true (.n 1771) anChain (keccakState + fsToken), .kid, .kid, .kid] ∧
    tokLoads (tb anyBits) anSel0 = [] ∧
    tokLoads (tb anyBits) anSel1 = [(.n 236, anChain, keccakState + fsToken)] ∧
    tokLoads (tb anyBits) anSel2 = [(.n 1771, anChain, keccakState + fsToken)] ∧
    noTokCopy (tb anyBits) anSel0 = true ∧ noTokCopy (tb anyBits) anSel1 = true ∧
    noTokCopy (tb anyBits) anSel2 = true ∧
    (fn% «child_claim_list_any»).params.all (fun v => !tb anyBits v) = true ∧
    [V.n (val% «child_claim_list_any» "s10#0"), .n (val% «child_claim_list_any» "s10#0[1]")].all
      (fun v => !tb anyBits v) = true ∧
    (grpSpec (fn% «child_claim_list_any»)).spOk = true ∧ (bigSpec (fn% «child_claim_list_any»)).spOk = true ∧
    (grpSpec (fn% «child_claim_list_any»)).outTok ((grpSpec (fn% «child_claim_list_any»)).nb - 1) = .n 236 ∧
    (grpSpec (fn% «child_claim_list_any»)).more ((grpSpec (fn% «child_claim_list_any»)).nb - 1) = true ∧
    (bigSpec (fn% «child_claim_list_any»)).outTok ((bigSpec (fn% «child_claim_list_any»)).nb - 1) = .n 1771 ∧
    (bigSpec (fn% «child_claim_list_any»)).more ((bigSpec (fn% «child_claim_list_any»)).nb - 1) = true ∧
    (grpSpec (fn% «child_claim_list_any»)).msg.length = claimCells * claimGroup ∧
    (List.range (claimCells * claimGroup)).all (fun i => msgCellOk (atomsIn anSel1)
      (.n (val% «child_claim_list_any» "entries_ptr")) (i % claimCells)
      ((grpSpec (fn% «child_claim_list_any»)).msg.getD i none)
      (witVar ((atomsIn anSel1).flatMap atomWit) (i / claimCells))) = true ∧
    16 * (claimCells * claimGroup) = rate * (grpSpec (fn% «child_claim_list_any»)).nb ∧
    0 < (grpSpec (fn% «child_claim_list_any»)).nb ∧
    (bigSpec (fn% «child_claim_list_any»)).msg.length = claimCells * claimBig ∧
    (List.range (claimCells * claimBig)).all (fun i => msgCellOk (atomsIn anSel2)
      (.n (val% «child_claim_list_any» "entries_ptr")) (i % claimCells)
      ((bigSpec (fn% «child_claim_list_any»)).msg.getD i none)
      (witVar ((atomsIn anSel2).flatMap atomWit) (i / claimCells))) = true ∧
    16 * (claimCells * claimBig) = rate * (bigSpec (fn% «child_claim_list_any»)).nb ∧
    0 < (bigSpec (fn% «child_claim_list_any»)).nb := by
  decide +kernel

/-- **`child_claim_list_any`'s skeletons and kinds.** -/
theorem any_ownOk2 :
    ((atomsIn anSel1).flatMap atomWit).length = claimGroup ∧ ((atomsIn anSel2).flatMap atomWit).length = claimBig ∧
    anSel0.filterMap popSD = [none] ∧
    anSel1.filterMap popSD = ((atomsIn anSel1).flatMap atomWit).map some ++ [none, none] ∧
    anSel2.filterMap popSD = ((atomsIn anSel2).flatMap atomWit).map some ++ [none, none, none] ∧
    (pathsKeep (fn% «child_claim_list_any»).body [([(anC, false)], bigSpec (fn% «child_claim_list_any»)),
      ([(anC, true), (anC2, false)], grpSpec (fn% «child_claim_list_any»))]).all
        (fun v => !tb anyBits v && !(Stmt.tmpsList (fn% «child_claim_list_any»).body).contains v) = true ∧
    (pathsToks [([(anC, false)], bigSpec (fn% «child_claim_list_any»)),
      ([(anC, true), (anC2, false)], grpSpec (fn% «child_claim_list_any»))]).all (tb anyBits) = true ∧
    (pathsK (fn% «child_claim_list_any»).body).all (fun p => p.1.all fun c =>
      !tb anyBits c.1 && !(Stmt.tmpsList (fn% «child_claim_list_any»).body).contains c.1) = true := by
  decide +kernel

/-- **Each run's returned words** are its last claims' callee's. -/
theorem any_copies :
    (atomsIn anSel0).any (isCopyAt (.n (val% «child_claim_list_any» "s10#0")) (.n 42)) = true ∧
    (atomsIn anSel0).any (isCopyAt (.n (val% «child_claim_list_any» "s10#0[1]")) (.n 43)) = true ∧
    (atomsIn anSel0).any (isCopyAt (.n 42) (.n (val% «child_claim_list_any» "d0@1"))) = true ∧
    (atomsIn anSel0).any (isCopyAt (.n 43) (.n (val% «child_claim_list_any» "d1@1"))) = true ∧
    (atomsIn anSel1).any (isCopyAt (.n (val% «child_claim_list_any» "s10#0")) (.n 42)) = true ∧
    (atomsIn anSel1).any (isCopyAt (.n (val% «child_claim_list_any» "s10#0[1]")) (.n 43)) = true ∧
    (atomsIn anSel1).any (isCopyAt (.n 42) (.n (val% «child_claim_list_any» "d0@2"))) = true ∧
    (atomsIn anSel1).any (isCopyAt (.n 43) (.n (val% «child_claim_list_any» "d1@2"))) = true ∧
    (atomsIn anSel2).any (isCopyAt (.n (val% «child_claim_list_any» "s10#0")) (.n 42)) = true ∧
    (atomsIn anSel2).any (isCopyAt (.n (val% «child_claim_list_any» "s10#0[1]")) (.n 43)) = true ∧
    (atomsIn anSel2).any (isCopyAt (.n 42) (.n (val% «child_claim_list_any» "d0@3"))) = true ∧
    (atomsIn anSel2).any (isCopyAt (.n 43) (.n (val% «child_claim_list_any» "d1@3"))) = true := by
  decide +kernel

theorem any_allocs : sAllocs anSel0 = [anChain] ∧ sAllocs anSel1 = [anChain] ∧ sAllocs anSel2 = [anChain] := by
  decide +kernel

theorem any_not_free : fn_idx% «child_claim_list_any» ∉ freeFns ∧ fn_idx% «child_claim_list_any_loop0» ∉ freeFns ∧
    fn_idx% «child_claim_list_any_loop1» ∉ freeFns ∧ fn_idx% «child_claim_list_any_loop2» ∉ freeFns := by
  decide +kernel

theorem any_find0 : coreProgram.find? fn_idx% «child_claim_list_any_loop0» = some (fn% «child_claim_list_any_loop0») :=
  coreProgram_find?_nth (j := idx% «child_claim_list_any_loop0») (f := fn% «child_claim_list_any_loop0») (by kernel_rfl)

theorem any_find1 : coreProgram.find? fn_idx% «child_claim_list_any_loop1» = some (fn% «child_claim_list_any_loop1») :=
  coreProgram_find?_nth (j := idx% «child_claim_list_any_loop1») (f := fn% «child_claim_list_any_loop1») (by kernel_rfl)

theorem any_find2 : coreProgram.find? fn_idx% «child_claim_list_any_loop2» = some (fn% «child_claim_list_any_loop2») :=
  coreProgram_find?_nth (j := idx% «child_claim_list_any_loop2») (f := fn% «child_claim_list_any_loop2») (by kernel_rfl)

end

end LeanVM.Guest.B1.Digest
