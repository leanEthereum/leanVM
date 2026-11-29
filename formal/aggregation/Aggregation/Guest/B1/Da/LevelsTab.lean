/-
  Aggregation.Guest.B1.Da.LevelsTab

  `da_levels`' specializations and their level loops, and the soundness of a checked
  specialization.
-/

module

public import Aggregation.Guest.B1.Da.Levels
public import Aggregation.Guest.B1.Common.Find
public import Aggregation.Guest.Data.NameStrings
public import Aggregation.Guest.Data.Names

/-!
# The specializations of `da_levels`

`dlTab` lists, for each depth `k` of `DlDepth`, the specialization `da_levels__L{2^k}_L{k}`, its
core function and its `k` level loops; `dlEntry k` is the entry of depth `k`. `dlEntryOk k` checks it (`dlOk`, every loop's `lvlOk`, the names);
the `LevelsChk*` modules evaluate it, and `dl_sound` turns a checked entry into
`MeaningDaLevels k`.
-/

namespace LeanVM.Guest.B1.Da

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Digest LeanVM.Guest.B1.Main

@[expose] public section

/-- The specializations, one per depth of `DlDepth`: `k`, the name, the core function, the level
loops. -/
def dlTab : List (ℕ × FnId × ℕ × List FnId) :=
  [(5, fn_idx% «da_levels__L32_L5», idx% «da_levels__L32_L5», [fn_idx% «da_levels__L32_L5_loop0»,
        fn_idx% «da_levels__L32_L5_loop1», fn_idx% «da_levels__L32_L5_loop2»,
        fn_idx% «da_levels__L32_L5_loop3», fn_idx% «da_levels__L32_L5_loop4»]),
    (7, fn_idx% «da_levels__L128_L7», idx% «da_levels__L128_L7», [fn_idx% «da_levels__L128_L7_loop0»,
        fn_idx% «da_levels__L128_L7_loop1», fn_idx% «da_levels__L128_L7_loop2»,
        fn_idx% «da_levels__L128_L7_loop3», fn_idx% «da_levels__L128_L7_loop4»,
        fn_idx% «da_levels__L128_L7_loop5», fn_idx% «da_levels__L128_L7_loop6»])]

/-- The entry of depth `k`. -/
def dlEntry (k : ℕ) : ℕ × FnId × ℕ × List FnId := (dlTab.find? (·.1 == k)).getD (0, 0, 0, [])

/-- Entry `k`'s first level loop's core function, by depth; the others follow it. -/
def dlLoop0 : List (ℕ × ℕ) :=
  [(5, idx% «da_levels__L32_L5_loop0»), (7, idx% «da_levels__L128_L7_loop0»)]

/-- Entry `k`'s level loop `lvl`'s core function. -/
def dlLoopAt (k lvl : ℕ) : ℕ := ((dlLoop0.find? (·.1 == k)).map (·.2)).getD 0 + lvl

/-- A level loop, at core function `j0`, found and checked. -/
noncomputable def loopOk (f : FnId) (j0 offA offB : ℕ) : Bool :=
  decide (f = j0 + 1) && decide (j0 < coreProgram.length) && lvlOk (coreProgram.getD j0 default) f offA offB

/-- **Entry `k` of `dlTab`, checked.** -/
noncomputable def dlEntryOk (k : ℕ) : Bool :=
  let e := dlEntry k
  decide (e.1 = k) && decide (e.2.1 = daLevelsName k) &&
  decide (e.2.1 = e.2.2.1 + 1) && decide (e.2.2.1 < coreProgram.length) &&
  dlOk (coreProgram.getD e.2.2.1 default) k e.2.2.2 &&
  (List.range k).all fun lvl =>
    loopOk (e.2.2.2.getD lvl 0) (dlLoopAt k lvl) (off k lvl) (off k (lvl + 1))

end
end LeanVM.Guest.B1.Da
