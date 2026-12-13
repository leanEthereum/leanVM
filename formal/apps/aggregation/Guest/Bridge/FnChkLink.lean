/-
  Guest.Bridge.FnChkLink

  Compiled function `j`'s allocation, witness and computed hints' checks over the deployed alignment, from its
  checks together.
-/

module

public import Guest.Bridge.FnChk
public import Guest.Bridge.AllocLink
public import Guest.Bridge.PairLink
public import Guest.Bridge.JumpCellsIdx

/-!
# The checks together, by index

`allocJ_of_fnChk`, `frJ_of_fnChk`, `witJ_of_fnChk` and `pairJ_of_fnChk` are `allocJ_of`, `frJ_of`, `witJ_of`
and `pairJ_of` from a function's `FnChk` (`Bridge/AllocChk/`'s `bridge_chk%`), so that a link module reads it
whole, by the same link equations. A link module states the first three at once (`bridgeJ_of_fnChk`), so that it
elaborates and checks a function's link equations against its `FnChk` once.
-/

namespace LeanVM.Guest.Bridge

open LeanVM.Guest LeanVM.Guest.Core

public section

variable {j : ℕ} {f : CompiledFunction} {cf : Core.Fn} {C : Check.Cert} {P : BytecodeLevel.Plumb} {ex : List (ℕ × ℕ)}
  {en : List (FnId × ℕ)} {d : ℕ × ℕ × List (ℕ × List Prover.Exec.Hint)} {main : Bool} {n : ℕ} {cs : List ℕ}

theorem allocJ_of_fnChk (hf : fnOf j = f) (hcf : coreOf j = cf) (hC : certOf j = C.withPows Data.powTree)
    (hP : BytecodeLevel.plumbOf j = P) (ht : (extraOf j, entsOf j, adviceOf j) = (ex, en, d)) (hm : (j == 1) = main)
    (hn : BytecodeLevel.fsN j = n)
    (h : FnChk (AlignCtx.ofData C.locs ex f.entryPc main P Data.powTree Data.jtTrie en alignHalt f.instructionCount)
      n cf P f.code d cs ex C.locs) : AllocJ j :=
  allocJ_of hf hcf hC hP ht hm hn h.shape h.body h.rest

theorem frJ_of_fnChk (hf : fnOf j = f) (hcf : coreOf j = cf) (hC : certOf j = C.withPows Data.powTree)
    (hP : BytecodeLevel.plumbOf j = P) (ht : (extraOf j, entsOf j, adviceOf j) = (ex, en, d)) (hm : (j == 1) = main)
    (hn : BytecodeLevel.fsN j = n)
    (h : FnChk (AlignCtx.ofData C.locs ex f.entryPc main P Data.powTree Data.jtTrie en alignHalt f.instructionCount)
      n cf P f.code d cs ex C.locs) : FrJ j :=
  frJ_of hf hcf hC hP ht hm hn h.fr

theorem witJ_of_fnChk (hf : fnOf j = f) (hcf : coreOf j = cf) (hC : certOf j = C.withPows Data.powTree)
    (hP : BytecodeLevel.plumbOf j = P) (ht : (extraOf j, entsOf j, adviceOf j) = (ex, en, d)) (hm : (j == 1) = main)
    (hn : BytecodeLevel.fsN j = n)
    (h : FnChk (AlignCtx.ofData C.locs ex f.entryPc main P Data.powTree Data.jtTrie en alignHalt f.instructionCount)
      n cf P f.code d cs ex C.locs) : WitJ j :=
  witJ_of hf hcf hC hP ht hm hn h.wit

theorem pairJ_of_fnChk {X : AlignCtx} {P' : BytecodeLevel.Plumb} {code : List OffsetInstruction} (hf : fnOf j = f)
    (hcf : coreOf j = cf) (hC : certOf j = C.withPows Data.powTree)
    (ht : (extraOf j, entsOf j, adviceOf j) = (ex, en, d)) (hn : BytecodeLevel.fsN j = n)
    (h : FnChk X n cf P' code d cs ex C.locs) (hj : j < nFns) (hl : d.2.1 = f.instructionCount) : PairJ j :=
  pairJ_of hf hcf hC ht hn h.pair hj hl

/-- **A function's checks by index, from its `FnChk` and its jump cells' check**: `AllocJ`, `FrJ`, `WitJ`, `PairJ`
and `jcData`, so that a link module elaborates and checks a function's link equations once. -/
theorem bridgeJ_of_fnChk (hf : fnOf j = f) (hcf : coreOf j = cf) (hC : certOf j = C.withPows Data.powTree)
    (hP : BytecodeLevel.plumbOf j = P) (ht : (extraOf j, entsOf j, adviceOf j) = (ex, en, d)) (hm : (j == 1) = main)
    (hn : BytecodeLevel.fsN j = n)
    (h : FnChk (AlignCtx.ofData C.locs ex f.entryPc main P Data.powTree Data.jtTrie en alignHalt f.instructionCount)
      n cf P f.code d cs ex C.locs)
    (hjc : jcDataD P n (C.withPows Data.powTree) ex cf f.code (j == 1) = true) (hj : j < nFns)
    (hl : d.2.1 = f.instructionCount) : AllocJ j ∧ FrJ j ∧ WitJ j ∧ PairJ j ∧ jcData j = true :=
  ⟨allocJ_of_fnChk hf hcf hC hP ht hm hn h, frJ_of_fnChk hf hcf hC hP ht hm hn h, witJ_of_fnChk hf hcf hC hP ht hm hn h,
    pairJ_of_fnChk hf hcf hC ht hn h hj hl, jcData_of hf hcf hC hP hn ht hjc⟩

end

end LeanVM.Guest.Bridge
