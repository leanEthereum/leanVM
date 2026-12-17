/-
  LeanVM.Guest.CoreMode.FrameFresh

  The cells a placed `KECCAK` writes that its function's frame walk does not know written.
-/

module

public import LeanVM.Guest.CoreMode.Route

/-!
# The frame walks' fresh cells

`freshOf j`: the frame cells of `j`'s placed `KECCAK`s where its walk may not know the cell written, its frame
walk's fresh cells (`FFun.fresh`, which the walk checks at each placed `KECCAK`, `freshF`). `knownW_fresh`: a placed
`KECCAK`'s output cell the walk does not know written is one of them.
-/

namespace LeanVM.Guest.CoreMode

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core

@[expose] public section

/-- **The cells of function `j`'s placed `KECCAK`s its frame walk may not know written**: its walk's fresh cells,
none off the core route. -/
noncomputable def freshOf (j : ℕ) : List ℕ := (frameOf j).elim [] fun Fn ↦ Bits.toList Fn.fresh

/-- **A placed `KECCAK`'s cell its frame walk does not know written is one of the function's fresh cells**, where
the walk accepts the code. -/
theorem knownW_fresh {j : ℕ} {Fn : FFun} (hF : frameOf j = some Fn) {code : List OffsetInstruction}
    (hacc : FrameAcc Fn code) {i m0 m1 m2 m3 tail b8 cap out x0 x1 : ℕ} {f : KeccakFlags}
    (hi : code[i]? = some (.keccak m0 m1 m2 m3 tail b8 cap out x0 x1 f)) {c : Fin 8} (hp : f.place = some c)
    {k : ℕ} (hk : k < placedCells c) (hw : KnownW Fn code i (out + k) = false) : out + k ∈ freshOf j := by
  rw [freshOf, hF]
  exact Bits.mem_toList (knownW_fresh_has hacc hi hp hk hw)

end

end LeanVM.Guest.CoreMode
