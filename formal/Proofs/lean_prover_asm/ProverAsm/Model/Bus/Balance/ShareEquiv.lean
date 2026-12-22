module

public import ProverAsm.Model.Bus.Balance.Model
public import ProverAsm.Model.Bus.Balance.ScriptLaws
import Common.FieldLaws
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# The bytecode's share is the specification's

`shareRounds` sends what `sumcheckBy prodRound prodFold` sends (`shareRounds_eq`), and on the
framework's push blocks `proveBytecodeShare` is `bytecodeShareA` at the stacked bytecode's slots
(`proveBytecodeShare_eq`), given a bytecode of sixteen slots of `2^logBc` words whose first three
slots are zero.
-/

@[expose] public section

namespace ProverAsm.Model.Bus.Balance

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Prover

/-! ## A round -/

private theorem foldl_addCoeffs (x y z : Nat → E) : ∀ (l : List Nat) (a b c : E),
    l.foldl (fun acc i ↦ addCoeffs acc [x i, y i, z i]) [a, b, c] =
      [l.foldl (fun acc i ↦ acc + x i) a, l.foldl (fun acc i ↦ acc + y i) b,
        l.foldl (fun acc i ↦ acc + z i) c]
  | [], _, _, _ => rfl
  | i :: l, a, b, c => foldl_addCoeffs x y z l (a + x i) (b + y i) (c + z i)

/-- A sum of three-coefficient polynomials, coefficientwise. -/
theorem sumCoeffs_three (n : Nat) (x y z : Nat → E) :
    sumCoeffs 3 n (fun u ↦ [x u, y u, z u]) = [sumTo n x, sumTo n y, sumTo n z] :=
  foldl_addCoeffs x y z _ 0 0 0

/-- A round's message: the specification's product round on the wire in plain mode. -/
theorem wire_prodRound (a b : Array E) (h : a.size = b.size) :
    wire none (prodRound (a, b)) = (shareCoeffs a b).eraseIdx 1 := by
  simp only [prodRound, sumCoeffs_three, shareCoeffs, h, Nat.min_self]
  rfl

/-- `interp` is the specification's pair fold. -/
theorem foldHalves_eq (r : E) (t : Array E) : foldHalves r t = foldPairsA r t := by
  unfold foldHalves foldPairsA interp
  congr 1
  funext i
  ring

theorem size_foldHalves (r : E) (t : Array E) : (foldHalves r t).size = t.size / 2 := by
  simp [foldHalves]

/-- **The share's rounds** send what the specification's sumcheck on the product of the two
tables sends, and end in its last state. -/
theorem shareRounds_eq {β : Type} (k : Array E × Array E → Script β) :
    ∀ (n : Nat) (a b : Array E), a.size = b.size →
      (sumcheckBy prodRound prodFold (List.replicate n none) (a, b)).bind (fun r ↦ k r.2) =
        (shareRounds n a b).bind k
  | 0, _, _, _ => rfl
  | n + 1, a, b, h => by
    simp only [List.replicate_succ, sumcheckBy, shareRounds, script_bind_assoc, sampleE_bind,
      wire_prodRound a b h]
    refine congrArg _ (funext fun _ ↦ congrArg Script.sample (funext fun r ↦ ?_))
    simp only [prodFold, ← foldHalves_eq, script_bind_assoc, script_ret_bind]
    exact shareRounds_eq k n _ _ (by simp [size_foldHalves, h])

/-! ## The slots -/

private theorem foldPairsA_zero (r : E) (t : Array E) (h : ∀ i (hi : i < t.size), t[i] = 0) :
    ∀ i (hi : i < (foldPairsA r t).size), (foldPairsA r t)[i] = 0 := by
  intro i hi
  simp only [foldPairsA, Array.getElem_ofFn]
  simp only [foldPairsA, Array.size_ofFn] at hi
  rw [h _ (by omega), h _ (by omega)]
  ring

/-- The extension of a table of zeros is zero. -/
theorem mleA_zero : ∀ (point : List E) (t : Array E), (∀ i (hi : i < t.size), t[i] = 0) →
    mleA t point = 0
  | [], t, h => by
    show t.getD 0 0 = 0
    rw [Array.getD_eq_getD_getElem?]
    by_cases h0 : 0 < t.size
    · rw [Array.getElem?_eq_getElem h0, Option.getD_some, h 0 h0]
    · rw [Array.getElem?_eq_none (Nat.le_of_not_lt h0), Option.getD_none]
  | r :: point, t, h => mleA_zero point (foldPairsA r t) (foldPairsA_zero r t h)

theorem ofK_zero : ofK 0 = 0 := E.ext_c (by simp) (by simp) (by simp)

/-- The stacked bytecode's slots at `low`, the model's: `Public(s)` reads chunk `s` of the
bytecode, the first three slots zero. -/
theorem shareSlots_bytecodeBlock (bc : List K) (logBc : Nat) (low : List E)
    (hsize : bc.length = 2 ^ logBc * 2 ^ busBits)
    (hzero : ∀ i < 3 * 2 ^ logBc, bc.getD i 0 = 0) :
    shareSlots (bytecodeBlock logBc (.const 1)) (publicCols bc.toArray) low =
      bytecodeSlotsA bc.toArray logBc low := by
  have hn : bc.toArray.size >>> busBits = 2 ^ logBc := by
    simp [hsize, Nat.shiftRight_eq_div_pow]
  unfold shareSlots bytecodeSlotsA
  congr 1
  funext x
  obtain ⟨x, hx⟩ := x
  by_cases h3 : x < 3
  · have hl : mleK (bc.toArray.extract (x * 2 ^ logBc) ((x + 1) * 2 ^ logBc)) low = 0 := by
      refine mleA_zero low _ fun i hi ↦ ?_
      simp only [Array.size_map, Array.size_extract, List.size_toArray] at hi
      have hj : x * 2 ^ logBc + i < 3 * 2 ^ logBc := by
        have : i < 2 ^ logBc := by rw [Nat.succ_mul] at hi; omega
        have : x * 2 ^ logBc ≤ 2 * 2 ^ logBc := Nat.mul_le_mul_right _ (by omega)
        omega
      have hb : x * 2 ^ logBc + i < bc.length := by omega
      have := hzero _ hj
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some] at this
      simp [this, ofK_zero]
    rw [hl]
    interval_cases x <;> rfl
  · obtain ⟨s, rfl⟩ : ∃ s, x = s + 3 := ⟨x - 3, by omega⟩
    have hget : (bytecodeBlock logBc (.const 1)).coords[s + 3]? = some (.publicCol (s + 3)) := by
      simp [bytecodeBlock, Block.full, busBits] at hx ⊢
      rw [List.getElem?_range' (by omega)]
      simp [Nat.add_comm]
    simp only [hget, publicCols, hn, Nat.succ_mul]

/-! ## The share -/

private theorem foldl_zip_mul : ∀ (a b : List E) (acc : E),
    (a.zip b).foldl (fun acc ap ↦ acc + ap.1 * ap.2) acc =
      (List.zipWith (· * ·) a b).foldl (· + ·) acc
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | x :: a, y :: b, acc => foldl_zip_mul a b (acc + x * y)

theorem sumZip_eq_dot (a : List E) (b : Array E) : sumZip a.toArray b = dot a b.toList :=
  foldl_zip_mul a b.toList 0

/-- The framework's bytecode block is the first push block with a `Public` coordinate. -/
theorem find_public (logMem logBc : Nat) (T : List Block) :
    (frameworkPush logMem logBc ++ T).find? (fun blk ↦ blk.coords.any isPublic) =
      some (bytecodeBlock logBc (.const 1)) := by
  rw [List.find?_append]
  have h : (bytecodeBlock logBc (.const 1)).coords.any isPublic = true :=
    List.any_eq_true.2 ⟨.publicCol 3, by simp [bytecodeBlock, Block.full, busBits], rfl⟩
  simp [frameworkPush, Block.full, isPublic, h]

/-- **The bytecode's share** on the framework's push blocks is the specification's, for slot
weights of the length `sampleN` gives them and a bytecode of sixteen slots of `2^logBc` words,
the first three zero. -/
theorem proveBytecodeShare_eq (logMem logBc : Nat) (T : List Block) (zeta w : List E) (bc : List K)
    (hw : w.length = 2 ^ busBits) (hsize : bc.length = 2 ^ logBc * 2 ^ busBits)
    (hzero : ∀ i < 3 * 2 ^ logBc, bc.getD i 0 = 0) :
    proveBytecodeShare (frameworkPush logMem logBc ++ T) zeta w (publicCols bc.toArray) =
      bytecodeShareA w (bytecodeSlotsA bc.toArray logBc (zeta.take logBc)) := by
  have hk : (bytecodeBlock logBc (.const 1)).kappa = logBc := rfl
  unfold proveBytecodeShare bytecodeShareA
  rw [find_public]
  simp only [hk, shareSlots_bytecodeBlock bc logBc _ hsize hzero, sumZip_eq_dot]
  refine congrArg _ (funext fun _ ↦ ?_)
  exact (shareRounds_eq (fun st ↦ Script.sendE (st.2.getD 0 0)) busBits _ _
    (by simp [bytecodeSlotsA, hw])).symm

end ProverAsm.Model.Bus.Balance

end
