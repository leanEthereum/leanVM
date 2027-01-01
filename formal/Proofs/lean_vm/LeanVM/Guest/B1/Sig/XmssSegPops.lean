/-
  LeanVM.Guest.B1.Sig.XmssSegPops

  The values `verify_lean_xmss`'s statements name and what they pop, decided on `main_loop3`'s statements
  through the link's map.
-/

module

public import LeanVM.Guest.B1.Sig.XmssLinks
public import LeanVM.Guest.B1.Sig.TopPops
public import LeanVM.Guest.B1.Sig.Frame
-- Read by the decided facts; it also keeps `lake-build.py --dev`'s kernel on this module (`CORE_READ`).
public import LeanVM.Guest.Pack.main_loop3.Core
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main_loop3
public import LeanVM.Guest.GuestConst
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts

/-!
# `verify_lean_xmss`'s values and pops, decided

The statements `xSeg` name the claim's pointer and the values that they define, `xLo ..< xHi` (`x_frame`). They are
atoms and `match`es of atom arms that pop nothing, without a call, and pop the hints' runs (`x_chk`, `xPops_eq`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.Ref

@[expose] public section

/-- The first value `xSeg` defines, the claim's first hinted cell. -/
def xLo : ℕ := val% «main_loop3» "h[0]"

/-- The first value after it, the counter's step. -/
def xHi : ℕ := val% «main_loop3» "s5#0"

/-! ## Its values -/

/-- A value `xSeg` may name: the pointer, or one that it defines. -/
def xValOk (v : V) : Bool :=
  v.path.isEmpty && Nat.beq v.tag 0 &&
    (Nat.beq v.idx xSigner.idx || (Nat.ble xLo v.idx && Nat.blt v.idx xHi))

/-- **The values of `xSeg`**: the pointer, and those it defines. -/
theorem x_frame : (Stmt.valsList xSeg).all xValOk = true := by
  rw [← valsAllB_eq]; decide +kernel

/-! ## Its pops -/

/-- **`verify_lean_xmss`'s expected pops**: the claim's hint, the randomizer, the index, the windows, the digit groups,
the chains' starts and the key's stream, the groups' dispatches, the siblings and the `q` cells, the windows'
dispatches. -/
def xEx : List (PopExp XName) :=
  [runI "lx_claim" (guest_const% CLAIM_HINT) .h, runI "lx_rand" 2 .rnd, runI "lx_index" 4 .his,
    runI "lx_windows" 4 .win, runI "lx_digits" 20 .grp, runI "wots_chain" 80 .start,
    runI "lx_stream" (streamWords 80) .st] ++ (List.range 20).map (fun g => matN (.grp g) 256) ++
  ([runI "lx_sibs" 32 .sib, runI "lx_q" 48 .q] ++ (List.range 4).map fun w => matN (.win w) 256)

theorem x_chk : chkS xMap xLo xHi xSeg xEx = true := by decide +kernel

theorem x_mats : matsOf xEx =
    (List.range 20).map (fun g => (.v (.grp g), 256)) ++ (List.range 4).map fun w => (.v (.win w), 256) := rfl

/-- The dispatches pop nothing: the entries are the runs'. -/
theorem xPops_eq (ρ : XName → E) : expPops ρ xEx [] =
    [("lx_claim", (List.range (guest_const% CLAIM_HINT)).map fun i => ρ (.h i)),
      ("lx_rand", (List.range 2).map fun j => ρ (.rnd j)), ("lx_index", (List.range 4).map fun w => ρ (.his w)),
      ("lx_windows", (List.range 4).map fun w => ρ (.win w)), ("lx_digits", (List.range 20).map fun g => ρ (.grp g)),
      ("wots_chain", (List.range 80).map fun k => ρ (.start k)),
      ("lx_stream", (List.range (streamWords 80)).map fun k => ρ (.st k)),
      ("lx_sibs", (List.range 32).map fun k => ρ (.sib k)), ("lx_q", (List.range 48).map fun k => ρ (.q k))] := by
  rw [xEx, expPops_append_nc _ _ _ rfl, expPops_append_nc _ _ _ rfl, expPops_append_nc _ _ _ rfl, expPops_mats,
    expPops_mats]
  rfl

end
end LeanVM.Guest.B1.Sig
