/-
  LeanVM.Guest.B1.Da.Help

  Shared lemmas of LeanDA's proofs: loops, trees in memory, words.
-/

module

public import LeanVM.Guest.B1.Da.Tree
public import LeanVM.Guest.B1.Digest.LoopsDefs
import LeanVM.Guest.B1.Da.LevelsSound
import LeanVM.Core.Value.Bits
import Mathlib.Data.List.GetD

/-!
# LeanDA's shared lemmas

* `loopShape_params`: a checked loop's parameters (`Main.loopShapeF_params`);
* `levels_root_of`: a `da_levels` run dispatched on `g^L` over `2^L` nodes of digests `g` returns
  the cells of `mRoot L g`.
-/

namespace LeanVM.Guest.B1.Da

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Digest LeanVM.Guest.B1.Main

@[expose] public section

variable {rd : Reader}

/-- A checked loop's `n` parameters are its cells `0` to `n - 1`: `Main.loopShapeF_params`. -/
theorem loopShape_params {fn : Fn} {f : FnId} (hshape : loopShapeF fn f = true)
    {n : ℕ} (hlen : fn.params.length = n) :
    fn.params = (List.range n).map V.n :=
  loopShapeF_params hshape hlen

/-- **A dispatched `da_levels` run over digests' cells returns the root's cells.** -/
theorem levels_root_of {tree c0 c1 c2 : E} {k L : ℕ} (hk : DlDepth k) (hL : L ≤ 10)
    (hkL : ofK (Parameters.addressOfIndex k) = gen ^ L)
    (hrel : coreProgram.Rel rd (daLevelsName k) [tree] [c0, c1, c2]) {g : ℕ → LeanPcs.Digest320}
    (hf : ∀ i < 2 ^ L, ReadsAt rd (tree * gen ^ (3 * i)) (digestCells1 (g i))) :
    [c0, c1, c2] = digestCells1 (mRoot L g) := by
  have hk11 : k < 11 := by unfold DlDepth at hk; omega
  have hkl : k = L := by
    rw [← gen_pow_eq_ofK] at hkL
    exact gen_pow_inj (by omega) (by omega) hkL
  subst hkl
  have h := da_levels_holds k hk rd _ _ hrel ((List.range (2 ^ k)).map g) (by simp)
    ((readsAt_treeCells _ _).mpr fun i hi => by
      rw [List.length_map, List.length_range] at hi
      simpa [List.getD_eq_getElem?_getD, hi] using hf i hi)
  rw [h, nodeRoot_mRoot]

theorem word_g128 : word 325 0 = gen ^ 128 := by
  rw [word_eOfNat, gen_pow_eq_ofK, eOfNat, ← gpowK_eq (by unfold u128Bound; omega)]
  exact congrArg ofK (by decide +kernel)

end
end LeanVM.Guest.B1.Da
