/-
  Rv64mc.Proof.Whir.NovelBasisW.Model

  `Model.novelBasisRust` as `novel_basis`'s loops compute it: the rest of the loop from the basis after some passes
  (`loop_stop`: the basis is long enough; `loop_step`: one value of `what` doubles it), the answer at the exit
  (`rust_eq`), the products' words one at a time (`prod_succ`), and the words of a buffer as two consecutive ones
  (`words_append`).

  ## Main results

  * `loop_stop`, `loop_step`, `rust_eq`, `rust_length`, `prod_succ`, `words_append`, `kWords_one`
-/

import Rv64mc.Model.Whir
import Rv64mc.Spec.Whir.Basic

namespace Rv64mc.Proof.Whir.NovelBasisW

open RiscvZkvm.Rv64 Rv64mc.Spec.Whir LeanVM.Parameters

/-- The basis long enough: the loop stops. -/
theorem loop_stop (c : Nat) (what bs : List K) (h : c ≤ bs.length) : Model.novelBasisLoop c what bs = bs := by
  cases what <;> simp [Model.novelBasisLoop, h]

/-- **One pass**: the basis short, `what`'s value `v` at `i` appends the products. -/
theorem loop_step (c i : Nat) (what bs : List K) (v : K) (hv : what[i]? = some v) (h : ¬ c ≤ bs.length) :
    Model.novelBasisLoop c (what.drop i) bs = Model.novelBasisLoop c (what.drop (i + 1)) (bs ++ bs.map (· * v)) := by
  obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.mp hv
  rw [List.drop_eq_getElem_cons hi, e]
  simp [Model.novelBasisLoop, h]

/-- **The answer at the exit**: the loop's basis, long enough, truncated. -/
theorem rust_eq {c : Nat} {what bs : List K} (he : Model.novelBasisLoop c what [1] = bs) (h : c ≤ bs.length) :
    Model.novelBasisRust what c = some (bs.take c) := by
  simp [Model.novelBasisRust, he, h]

/-- The answer has `c` elements. -/
theorem rust_length {c : Nat} {what b : List K} (h : Model.novelBasisRust what c = some b) : b.length = c := by
  simp only [Model.novelBasisRust] at h
  split at h
  · rename_i hc; cases h; rw [List.length_take]; omega
  · cases h

/-- The products' words, one more. -/
theorem prod_succ (bs : List K) (v : K) (t : Nat) (ht : t < bs.length) :
    kWords ((bs.take (t + 1)).map (· * v)) = kWords ((bs.take t).map (· * v)) ++ [(bs[t] * v).toBitVec] := by
  unfold kWords
  rw [List.take_add_one, List.getElem?_eq_getElem ht]
  simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil]

theorem kWords_append (xs ys : List K) : kWords (xs ++ ys) = kWords xs ++ kWords ys := by
  simp [kWords]

theorem kWords_length (xs : List K) : (kWords xs).length = xs.length := by
  simp [kWords]

theorem kWords_one : kWords [1] = [1#64] := rfl

/-- **Two consecutive buffers** read as one. -/
theorem words_append {m : MachineState} {a b : Word} {xs ys : List Word} (hx : WordsAt m a xs) (hy : WordsAt m b ys)
    (hb : b.toNat = a.toNat + 8 * xs.length) : WordsAt m a (xs ++ ys) := by
  refine ⟨by have := hy.1; simp only [List.length_append]; omega, fun k hk => ?_⟩
  simp only [List.length_append] at hk
  by_cases hkx : k < xs.length
  · rw [List.getElem_append_left hkx]; exact hx.2 k hkx
  · have hky : k - xs.length < ys.length := by omega
    rw [List.getElem_append_right (by omega), ← hy.2 _ hky]
    congr 1
    apply BitVec.eq_of_toNat_eq
    have := hy.1
    rw [toNat_add_ofNat (by omega), toNat_add_ofNat (by omega)]
    omega

end Rv64mc.Proof.Whir.NovelBasisW
