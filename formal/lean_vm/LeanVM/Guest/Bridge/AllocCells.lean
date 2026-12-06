/-
  LeanVM.Guest.Bridge.AllocCells

  The frame cells the hints write: within their function's frame, decided by the kernel over every
  compiled function.
-/

module

public import LeanVM.Guest.Bridge.ProgAlDefs
public import LeanVM.Guest.Bridge.AllocDefs
public import LeanVM.Guest.Bridge.ProgAlData
public import LeanVM.Guest.Bridge.CalRows
import all LeanVM.Guest.Data.Functions
import all Statement.Data.AdviceHints

/-!
# The frame cells the hints write

`hintCellsOk fs h`: each frame cell hint `h` writes (an allocation's or a cell address's pointer
cell, a stack run, a destination cell, a stack destination's run) is below the frame size `fs`.
`cellsChk_all`: every compiled function's hints pass it, the frame sizes read by index from a trie (`fsNAt`).
-/

namespace LeanVM.Guest.Bridge

open LeanVM.Guest

@[expose] public section

/-- A destination's run of `n` cells within the frame, when on the stack. -/
def dstCellsOk (fs : ℕ) : Prover.Exec.BitsDest → ℕ → Bool
  | .stack base, n => decide (base + n ≤ fs)
  | .heap _, _ => true

/-- **The frame cells a hint writes are below the frame size.** -/
def hintCellsOk (fs : ℕ) : Prover.Exec.Hint → Bool
  | .alloc p _ | .allocDyn p _ | .allocArm p _ _ | .cellAddress p _
  | .allocFrames p _ _ _ _ => decide (p < fs)
  | .witnessStack _ base len => decide (base + len ≤ fs)
  | .log2Ceil _ dst _ _ => decide (dst < fs)
  | .bitDecompose _ d n | .bitDecomposeExp _ d n => dstCellsOk fs d n
  | .windowsExp _ d pos _ _ count => dstCellsOk fs d (pos + count)
  | .digitDecomposeExp _ d _ ndigits _ _ _ => dstCellsOk fs d ndigits
  | .fieldLimbs _ base len => decide (base + len ≤ fs)
  | .inverse _ dst => decide (dst < fs)
  | .frameAddress _ | .witnessHeap .. => true

/-- Every hint of a function's advice writes its frame cells within `fs`. -/
noncomputable def cellsChk (F : FnAl) (fs : ℕ) : Bool := F.d.2.2.all fun p ↦ p.2.all (hintCellsOk fs)

/-- `dstCellsOk` by the recursor, on raw `Nat` tests. -/
noncomputable def dstCellsK (fs : ℕ) (d : Prover.Exec.BitsDest) (n : ℕ) : Bool :=
  Prover.Exec.BitsDest.rec (motive := fun _ ↦ Bool) (fun base ↦ Nat.ble (Nat.add base n) fs) (fun _ ↦ true) d

/-- `hintCellsOk` by the recursor, on raw `Nat` tests (`hintCellsK_eq`). -/
noncomputable def hintCellsK (fs : ℕ) (h : Prover.Exec.Hint) : Bool :=
  Prover.Exec.Hint.rec (motive := fun _ ↦ Bool) (fun _ ↦ true)
    (fun p _ _ _ _ ↦ Nat.blt p fs) (fun p _ ↦ Nat.blt p fs) (fun p _ ↦ Nat.blt p fs) (fun p _ _ ↦ Nat.blt p fs)
    (fun p _ ↦ Nat.blt p fs) (fun _ base len ↦ Nat.ble (Nat.add base len) fs) (fun _ _ _ _ ↦ true)
    (fun _ dst _ _ ↦ Nat.blt dst fs) (fun _ d n ↦ dstCellsK fs d n) (fun _ d n ↦ dstCellsK fs d n)
    (fun _ d _ ndigits _ _ _ ↦ dstCellsK fs d ndigits) (fun _ d pos _ _ count ↦ dstCellsK fs d (Nat.add pos count))
    (fun _ base len ↦ Nat.ble (Nat.add base len) fs) (fun _ dst ↦ Nat.blt dst fs) h

/-- **`cellsChk` of the `n` functions from index `j`**, by the recursors, for the kernel (`cellsFrom_spec`). -/
noncomputable def cellsFrom (n : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ ↦ ℕ → Bool) (fun _ ↦ true)
    (fun _ r j ↦ B2C.allR (fun p ↦ B2C.allR (hintCellsK (fsNAt j)) p.2) (fnAl j).d.2.2 &&
      Exec.natSeq (Nat.succ j) r) n

end

public section

private theorem dstCellsK_eq (fs : ℕ) (d : Prover.Exec.BitsDest) (n : ℕ) : dstCellsK fs d n = dstCellsOk fs d n := by
  cases d <;> rfl

private theorem hintCellsK_eq (fs : ℕ) (h : Prover.Exec.Hint) : hintCellsK fs h = hintCellsOk fs h := by
  cases h <;> first | rfl | exact dstCellsK_eq _ _ _

theorem cellsFrom_spec : ∀ (n j : ℕ), cellsFrom n j = true → ∀ i, j ≤ i → i < j + n → cellsChk (fnAl i) (fsNAt i) = true
  | 0, _, _, i, h1, h2 => absurd h2 (by omega)
  | n + 1, j, h, i, h1, h2 => by
    change (_ && Exec.natSeq (Nat.succ j) (cellsFrom n)) = true at h
    rw [Exec.natSeq_eq, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · rw [cellsChk, ← B2C.allR_eq, show hintCellsOk (fsNAt j) = hintCellsK (fsNAt j) from
        funext fun h ↦ (hintCellsK_eq _ h).symm]
      simpa only [← B2C.allR_eq] using h.1
    · exact cellsFrom_spec n (j + 1) h.2 i hlt (by omega)

/-- The functions from `0` to `nFns` pass the check, in three ranges. -/
theorem cellsChk_0 : cellsFrom 400 0 = true := by decide +kernel

theorem cellsChk_1 : cellsFrom 400 400 = true := by decide +kernel

theorem cellsChk_2 : cellsFrom (fn_count% - 800) 800 = true := by decide +kernel

theorem cellsChk_all (j : ℕ) (h : j < nFns) : cellsChk (fnAl j) (B2C.fsN j) = true := by
  rw [← fsNAt_eq]
  have : nFns = fn_count% := rfl
  rcases Nat.lt_or_ge j 400 with h0 | h0
  · exact cellsFrom_spec 400 0 cellsChk_0 j (Nat.zero_le _) h0
  rcases Nat.lt_or_ge j 800 with h1 | h1
  · exact cellsFrom_spec 400 400 cellsChk_1 j h0 h1
  · exact cellsFrom_spec _ 800 cellsChk_2 j h1 (by omega)

end

end LeanVM.Guest.Bridge
