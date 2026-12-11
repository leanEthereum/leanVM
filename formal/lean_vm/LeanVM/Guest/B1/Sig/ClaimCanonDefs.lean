/-
  LeanVM.Guest.B1.Sig.ClaimCanonDefs

  The canonical claim rows' cells and constants (`canonical_claim`, `verify_lean_xmss`,
  `verify_lean_sphincs`), apart from their proofs (`ClaimCanon.lean`).
-/

module

public import LeanVM.Guest.Word
public import LeanVM.Guest.GuestConst
public import Statement.LeanVmGuest
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts

/-!
# The canonical claim rows

For a raw signature the guest hints its claim's cells `c[0..8]` and the pieces `c[8..]` the rows
of `canonical_claim` and its callers read (`lx_claim`, 21 cells; `sp_claim`, 18); the claim's cells
are `c[0], c[1], c[2] + c[15], c[3], …, c[7]` (`canonCells`), from which the check writes the claim
(`lxRaw`, `spRaw`). The rows' seventeen cells are in
`KECCAK`'s order: message cells `0` to `8`, capacity cells `9` to `12`, slot `x0` `13` and `14`,
slot `x1` `15` and `16`.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters

@[expose] public section

/-! ## The rows -/

/-- `HI32_X16`: a value read's cell 4, `(0, x^32 u)`, times it is `x^16 u`. -/
def hi32x16W : E := word (guest_const% HI32_X16 % 2 ^ 64) (guest_const% HI32_X16 / 2 ^ 64)
/-- `LX_D3_FRAME`: FRAME's bytes in a leanXMSS claim's cell 4. -/
def lxD3Frame : E := word (guest_const% LX_D3_FRAME % 2 ^ 64) (guest_const% LX_D3_FRAME / 2 ^ 64)
/-- `LX_M0_FRAME`: FRAME's bytes in a leanXMSS claim's cell 5. -/
def lxM0Frame : E := word (guest_const% LX_M0_FRAME % 2 ^ 64) (guest_const% LX_M0_FRAME / 2 ^ 64)
/-- `LX_PAD7`: a leanXMSS claim's cell 7's constant bytes. -/
def lxPad7 : E := word (guest_const% LX_PAD7 % 2 ^ 64) (guest_const% LX_PAD7 / 2 ^ 64)
/-- `SP_D3_FRAME`: FRAME's bytes in a leanSPHINCS claim's cell 4. -/
def spD3Frame : E := word (guest_const% SP_D3_FRAME % 2 ^ 64) (guest_const% SP_D3_FRAME / 2 ^ 64)
/-- `SP_PAD7`: a leanSPHINCS claim's cell 7's constant bytes. -/
def spPad7 : E := word (guest_const% SP_PAD7 % 2 ^ 64) (guest_const% SP_PAD7 / 2 ^ 64)
/-- `Y_INV`, `y⁻¹`. -/
def yInvW : E := word (guest_const% Y_INV % 2 ^ 64) (guest_const% Y_INV / 2 ^ 64)
/-- `Y_TOWER`, `y`. -/
def yTowerW : E := word (guest_const% Y_TOWER % 2 ^ 64) (guest_const% Y_TOWER / 2 ^ 64)
/-- `GEN ** 16`. -/
def x16W : E := word (2 ^ 16) 0
/-- `GEN ** 32`. -/
def x32W : E := word (2 ^ 32) 0

/-- Row V1's seventeen cells (`canonical_claim`): message cells 4 to 7 `c[8..12]`, slot `x0`
`c[14..16]`, slot `x1` `c[0..2]`. -/
def canonV1 (c : ℕ → E) : List E :=
  [word 0 0, word 0 0, word 0 0, word 0 0, c 8, c 9, c 10, c 11, word 0 0, word 0 0, word 0 0, word 0 0,
    word 0 0, c 14, c 15, c 0, c 1]

/-- Row Q1's seventeen cells: message cells 4 to 7 `c[2..6]`, in the odd layout. -/
def canonQ1 (c : ℕ → E) : List E :=
  [word 0 0, word 0 0, word 0 0, word 0 0, c 2, c 3, c 4, c 5, word 0 0, word 0 0, word 0 0, word 0 0,
    word 0 0, word 0 0, word 0 0, word 0 0, word 0 0]

/-- leanXMSS's check row A (`verify_lean_xmss`). -/
def lxCanonA (c : ℕ → E) : List E :=
  [word 0 0, word 0 0, c 20, word 0 0, c 12, c 13, c 14, c 15, word 0 0, word 0 0, word 0 0, word 0 0,
    word 0 0, c 15, c 16, c 16, c 17]

/-- leanXMSS's check row B. -/
def lxCanonB (c : ℕ → E) : List E :=
  [word 0 0, word 0 0, word 0 0, word 0 0, c 13, c 14, c 15, c 16, word 0 0, word 0 0, word 0 0, word 0 0,
    word 0 0, c 17, c 18, c 18, c 19]

/-- leanSPHINCS's check row A (`verify_lean_sphincs`). -/
def spCanonA (c : ℕ → E) : List E :=
  [word 0 0, word 0 0, word 0 0, word 0 0, c 12, c 13, c 14, c 15, word 0 0, word 0 0, word 0 0, word 0 0,
    word 0 0, c 15, c 16, c 16, c 17]

/-- The claim's cells the rows pin: `c[2] + c[15]` third. -/
def canonCells (c : ℕ → E) : List E := [c 0, c 1, c 2 + c 15, c 3, c 4, c 5, c 6, c 7]

/-- **The claim the guest writes for a leanXMSS check** (`verify_lean_xmss`) from its claim cells
`cs`: cells `2` and `3`, cell `4` less FRAME's bytes plus `y` times cell `7` less the padding's, cell
`5` less FRAME's bytes, cell `6`. -/
def lxRaw (cs : List E) : Node.Claim :=
  #v[cs.getD 2 0, cs.getD 3 0, cs.getD 4 0 + lxD3Frame + yTowerW * (cs.getD 7 0 + lxPad7),
    cs.getD 5 0 + lxM0Frame, cs.getD 6 0]

/-- **The claim the guest writes for a leanSPHINCS check** (`verify_lean_sphincs`): as `lxRaw`,
cell `5` as it is. -/
def spRaw (cs : List E) : Node.Claim :=
  #v[cs.getD 2 0, cs.getD 3 0, cs.getD 4 0 + spD3Frame + yTowerW * (cs.getD 7 0 + spPad7),
    cs.getD 5 0, cs.getD 6 0]

theorem canonCells_eq_map (c : ℕ → E) :
    canonCells c = (List.range 8).map fun i ↦ if i = 2 then c 2 + c 15 else c i := by
  simp [canonCells, List.range_succ]

end

end LeanVM.Guest.B1.Sig
