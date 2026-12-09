/-
  LeanVM.Guest.B1.Digest.ClaimOwnCh

  `claim_list_chain`'s tree owns its chain buffer: its token accesses are its records' (`recAccs`) and every heap
  giving each record the sponge after its frames decorates it.
-/

module

public import LeanVM.Guest.B1.Digest.ClaimOwnChain
import LeanVM.Guest.ValRef
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.Data.ValNames.claim_list_chain
import LeanVM.Guest.B1.Da.AtBase
import Mathlib.Tactic.Ring

/-!
# The chain's tree

`ch_ownOk`: `claim_list_chain`'s static facts: its pointers `mid`, `mid_entries`, `last` from its parameters, each
run's token accesses (`sItems`, `tokLoads`), its first frames' messages and decorations, its kinds.
`chain_own`: on a valid tree of honest shape on `n` claims `cells`, its chain buffer at `g^c0`, the accesses are
`recAccs c0 (a + b)`, and every heap giving record `r` the state `clSt cells (clCnt a r)` decorates the tree.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.Budget (NodeHonest)

@[expose] public section

/-- Iterations `j … j + n - 1` of a frame loop's accesses. -/
def recRun (c0 j n : ℕ) : List TokAcc :=
  (List.range' j n).flatMap fun i => [(false, recTok c0 i), (true, recTok c0 (i + 1))]

theorem loopAccs_eq (cb j d : ℕ) : loopAccs cb j d = recRun cb j (d + 1) := rfl

theorem recTok_shift (c0 a i : ℕ) : recTok (c0 + keccakState * a) i = recTok c0 (a + i) := by
  simp only [recTok]; ring_nf

theorem recRun_shift (c0 a j n : ℕ) : recRun (c0 + keccakState * a) j n = recRun c0 (a + j) n := by
  simp only [recRun]
  rw [← List.map_add_range']
  simp only [List.flatMap_map, recTok_shift, Nat.add_assoc]

theorem recRun_append (c0 j m n : ℕ) : recRun c0 j m ++ recRun c0 (j + m) n = recRun c0 j (m + n) := by
  simp only [recRun]
  rw [← List.flatMap_append, List.range'_append_1]

theorem recAccs_eq {c0 F : ℕ} (hF : 0 < F) :
    recAccs c0 F = (true, recTok c0 1) :: recRun c0 1 (F - 1) ++ [(false, recTok c0 F)] := by
  simp [recAccs, recRun, Nat.pos_iff_ne_zero.mp hF]

/-- A chain's first `M` message values, each loaded from `b` at its offset. -/
noncomputable def msgLoadedB (s : ChainSpec) (as : List Atom) (b : V) (M : ℕ) : Bool :=
  (List.range M).all fun i => match s.msg.getD i none with
    | some v => loadedAt as v b i
    | none => false

theorem msg_loaded {s : ChainSpec} {as : List Atom} {b : V} {M : ℕ} (h : msgLoadedB s as b M = true) :
    ∀ i < M, ∃ v, s.msg.getD i none = some v ∧ loadedAt as v b i = true := fun i hi => by
  have := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  split at this
  · exact ⟨_, by assumption, this⟩
  · exact absurd this (by simp)

/-- The chain buffer's pointer. -/
abbrev chChain : V := .n (val% «claim_list_chain» "chain")

/-- **`claim_list_chain`'s static facts.** -/
theorem ch_ownOk :
    (monoOf (atomsIn chPre) 40 (.n (val% «claim_list_chain» "last"))).isPerm
      (chChain :: List.replicate keccakState (.n (val% «claim_list_chain» "bigs")) ++
        List.replicate keccakState (.n (val% «claim_list_chain» "groups"))) = true ∧
    monoIs (atomsIn chPre) (.n (val% «claim_list_chain» "mid")) chChain (.n (val% «claim_list_chain» "bigs"))
      keccakState = true ∧
    chSel0.all sFlat = true ∧ chSel1.all sFlat = true ∧ chSel2.all sFlat = true ∧
    sItems (tb clChainBits) [] chSel0 = [.kid] ∧
    sItems (tb clChainBits) [] chSel1 = [.ld true (.n 83) chChain (keccakState + fsToken), .kid, .kid] ∧
    sItems (tb clChainBits) [] chSel2 = [.ld true (.n 396) chChain (keccakState + fsToken), .kid, .kid, .kid] ∧
    tokLoads (tb clChainBits) chSel0 = [] ∧
    tokLoads (tb clChainBits) chSel1 = [(.n 83, chChain, keccakState + fsToken)] ∧
    tokLoads (tb clChainBits) chSel2 = [(.n 396, chChain, keccakState + fsToken)] ∧
    noTokCopy (tb clChainBits) chSel0 = true ∧ noTokCopy (tb clChainBits) chSel1 = true ∧
    noTokCopy (tb clChainBits) chSel2 = true ∧
    (fn% «claim_list_chain»).params.all (fun v => !tb clChainBits v) = true ∧
    [V.n (val% «claim_list_chain» "s12#0"), .n (val% «claim_list_chain» "s12#0[1]")].all
      (fun v => !tb clChainBits v) = true ∧
    (grpSpec (fn% «claim_list_chain»)).spOk = true ∧ (bigSpec (fn% «claim_list_chain»)).spOk = true ∧
    (grpSpec (fn% «claim_list_chain»)).outTok ((grpSpec (fn% «claim_list_chain»)).nb - 1) = .n 83 ∧
    (grpSpec (fn% «claim_list_chain»)).more ((grpSpec (fn% «claim_list_chain»)).nb - 1) = true ∧
    (bigSpec (fn% «claim_list_chain»)).outTok ((bigSpec (fn% «claim_list_chain»)).nb - 1) = .n 396 ∧
    (bigSpec (fn% «claim_list_chain»)).more ((bigSpec (fn% «claim_list_chain»)).nb - 1) = true ∧
    (grpSpec (fn% «claim_list_chain»)).msg.length = claimCells * claimGroup ∧
    msgLoadedB (grpSpec (fn% «claim_list_chain»)) (atomsIn chSel1) (.n (val% «claim_list_chain» "entries_ptr"))
      (claimCells * claimGroup) = true ∧
    16 * (claimCells * claimGroup) = rate * (grpSpec (fn% «claim_list_chain»)).nb ∧
    0 < (grpSpec (fn% «claim_list_chain»)).nb ∧
    (bigSpec (fn% «claim_list_chain»)).msg.length = claimCells * claimBig ∧
    msgLoadedB (bigSpec (fn% «claim_list_chain»)) (atomsIn chSel2) (.n (val% «claim_list_chain» "entries_ptr"))
      (claimCells * claimBig) = true ∧
    16 * (claimCells * claimBig) = rate * (bigSpec (fn% «claim_list_chain»)).nb ∧
    0 < (bigSpec (fn% «claim_list_chain»)).nb ∧
    (pathsKeep (fn% «claim_list_chain»).body [([(chC, false)], bigSpec (fn% «claim_list_chain»)),
      ([(chC, true), (chC2, false)], grpSpec (fn% «claim_list_chain»))]).all
        (fun v => !tb clChainBits v && !(Stmt.tmpsList (fn% «claim_list_chain»).body).contains v) = true ∧
    (pathsToks [([(chC, false)], bigSpec (fn% «claim_list_chain»)),
      ([(chC, true), (chC2, false)], grpSpec (fn% «claim_list_chain»))]).all (tb clChainBits) = true ∧
    (pathsK (fn% «claim_list_chain»).body).all (fun p => p.1.all fun c =>
      !tb clChainBits c.1 && !(Stmt.tmpsList (fn% «claim_list_chain»).body).contains c.1) = true := by
  decide +kernel

end

end LeanVM.Guest.B1.Digest
