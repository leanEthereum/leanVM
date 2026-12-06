/-
  LeanVM.Guest.Bridge.CalRows

  The listed callees' facts the frame sizes' check reads, by index in a few steps.
-/

module

public import LeanVM.Guest.Bridge.AllocFrDefs
public import LeanVM.Guest.Bridge.Idx
import LeanVM.Guest.CoreMode.Fam.LoopIdx
public import LeanVM.Guest.CoreMode.Fam.LoopFast
public import LeanVM.Guest.Memory.GuestLoops.Data

/-!
# The listed callees' rows

`frChk` reads, of each listed callee `c`, `calRow c`: its index, frame size, loop flag, loop end and
tail. Read by index (`coreOf c`, `B2C.fsN c`, `B2C.tailN c`), each walks a list of the program's
functions from its start, at every call edge of every function. `calRowAt c` reads the same from
tries by index (`Bridge/Idx.lean`): the core IR and certificates from `idxCores` and `idxCerts`, the loop flags and
ends from `Data.loopsJ` (checked once, `loopsJ_idx`), and the
frame sizes from `idxSizes` (`fsNAt`, which the frame cells' check reads too, `Bridge/AllocCells.lean`). `calRowAt c = calRow c` (`calRowAt_eq`), and the generated checks decide `frChkT` over
`calRowsOf` (`frChk_of_rows`).
-/

namespace LeanVM.Guest.Bridge

open LeanVM.Guest.Core
open LeanVM.Guest.Check (getF)
open LeanVM.Guest.Exec (Trie)

@[expose] public section

/-- `calRow c`, read from the tries by index. -/
noncomputable def calRowAt (c : ℕ) : FnId × ℕ × Bool × Option (Option ℕ) × ℕ :=
  ((getF idxCores c).getD default |>.id, fsNAt c,
    (Data.loopsJ (c - 1)).1, (Data.loopsJ (c - 1)).2,
    min (fsNAt c) (max (((getF idxCores c).getD default).params.length + 3)
        ((((getF idxCerts c).getD default).facts.env.map (·.1 + 1)).foldr max 0)))

/-- The listed callees' rows, read from the tries. -/
noncomputable def calRowsOf (cs : List ℕ) : List (FnId × ℕ × Bool × Option (Option ℕ) × ℕ) :=
  cs.map calRowAt

end

public section

/-- Compiled function `c`'s loop facts, from its entry in `idxCores`. -/
theorem loopsJ_idx {c : ℕ} {f : Core.Fn} (h : (getF idxCores c).getD default = f)
    (hc : (Nat.ble 1 c && Nat.blt c nFns) = true) : Data.loopsJ (c - 1) = Res.loopFacts f := by
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hc
  obtain ⟨i, rfl⟩ : ∃ i, c = i + 1 := ⟨c - 1, by omega⟩
  have hl : coreProgram.length + 1 = nFns := by rw [coreProgram_length]; rfl
  have hi : i < coreProgram.length := by omega
  rw [Nat.add_sub_cancel]
  refine Res.loopsJ_of ?_
  rw [← coreOf_of_idx h]
  unfold coreOf
  rw [Nat.add_sub_cancel, listElementOrDefault_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

/-- Compiled function `c`'s loop flag, from its entry in `idxCores`. -/
theorem loop_of_idx {c : ℕ} {f : Core.Fn} (h : (getF idxCores c).getD default = f)
    (hc : (Nat.ble 1 c && Nat.blt c nFns) = true) : f.loop = (Data.loopsJ (c - 1)).1 := by
  rw [loopsJ_idx h hc]; rfl

/-- **`calRowAt` is `calRow`**, for every compiled index `c ≥ 1`. -/
theorem calRowAt_eq {c : ℕ} (h1 : 1 ≤ c) (h2 : c < nFns) : calRowAt c = calRow c := by
  have hc : (Nat.ble 1 c && Nat.blt c nFns) = true := by simp [h1, h2]
  obtain ⟨i, rfl⟩ : ∃ i, c = i + 1 := ⟨c - 1, by omega⟩
  have hf : (getF idxCores (i + 1)).getD default = coreOf (i + 1) := (coreOf_of_idx rfl).symm
  have hC : ((getF idxCerts (i + 1)).getD default).facts.env = (certOf (i + 1)).facts.env := by
    rw [certOf_of_idx rfl]
    rfl
  rw [calRowAt, loopsJ_idx hf hc, hf, fsNAt_eq, hC]
  rfl

/-- The listed callees' rows are their `calTbl`, each a compiled function `c ≥ 1`. -/
theorem calRowsOf_eq {cs : List ℕ} (h : cs.all (fun c ↦ Nat.ble 1 c && Nat.blt c nFns) = true) :
    calRowsOf cs = calTbl cs := by
  refine List.map_congr_left fun c hc ↦ ?_
  have := List.all_eq_true.mp h c hc
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at this
  exact calRowAt_eq this.1 this.2

/-- **`frChk` from its fast form over the tries.** -/
theorem frChk_of_rows {X : AlignCtx} {n : ℕ} {cs : List ℕ} {ps : List V} {body : List Stmt}
    {d : ℕ × ℕ × List (ℕ × List Prover.Exec.Hint)} (h : frChkT X n cs (calRowsOf cs) ps body d = true) :
    frChk X n cs ps body d = true := by
  refine frChk_of_tbl ?_
  by_cases hc : cs.all (fun c ↦ Nat.ble 1 c && Nat.blt c nFns) = true
  · rwa [← calRowsOf_eq hc]
  · simp only [frChkT, Exec.listSeq_eq, hc, Bool.false_and, Bool.or_false] at h ⊢
    exact h

end

end LeanVM.Guest.Bridge
