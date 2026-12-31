/-
  LeanVM.Guest.B1.Da.BlobDefs

  The bodies of `da_verify_blob` and of its cell loop `da_verify_blob_loop0`.
-/

module

public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.da_verify_blob
import LeanVM.Guest.Data.ValNames.da_verify_blob_loop0
import LeanVM.Guest.B1.Da.CellLink
public import LeanVM.Guest.B1.Digest.Steps
public import LeanVM.Guest.B1.Main.FramesP
public import LeanVM.Guest.B1.Da.DualMath
public import LeanVM.Guest.B1.Da.Interface
import LeanVM.Guest.B1.Da.CellRef
public import LeanVM.Guest.GuestConst
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts

/-!
# `da_verify_cell`, sound

A valuation `σ` of `da_verify_cell`'s body gives one of its reference function's names
(`cellMap.rho σ`), the hinted values owning the symbols' names (`cell_linked`, `cell_owners`,
through `Map.pieces_fwd_at`), and on the names the commands give the weights read and the returned
words (`cellRef_sat`).
-/

namespace LeanVM.Guest.B1.Da

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.Ref
open LeanVM.Protocol.KeccakHash LeanVM.Guest.B1.Digest

/-- A checked map's forward direction, as `Map.pieces_fwd_at` in one piece. -/
private theorem check_fwd_at {X : Type} [DecidableEq X] [Coded X] {m : Map X} {f : Fn}
    {r : Func X} {pos : List (ℕ × X)} (h : m.check f r = true) (hpos : ownersAt m pos = true)
    {C : CallRel} {rd : Reader} {σ : Val} {kret : List E → Prop}
    (hb : Stmt.HoldsList C rd σ f.body False kret) :
    f.params.map σ = r.params.map (m.rho σ) ∧ (∀ p ∈ pos, m.rho σ p.2 = σ (.n p.1)) ∧
      Cmd.SatList rd (m.rho σ) r.body ∧ kret (r.rets.map (Tm.eval (m.rho σ))) :=
  Map.check_fwd_at h hpos hb

@[expose] public section

/-- The symbols `da_verify_cell` hints, read off its valuation. -/
def cellSymsOf (σ : Val) : List E := (List.range 128).map fun j => σ (.n (j + 1))

/-- **`da_verify_cell`'s body, at a valuation**: under any call relation (it calls nothing), the
meaning holds with the symbols `cellSymsOf σ` and the weights read at its argument. -/
theorem da_verify_cell_val {C : CallRel} {rd : Reader} {σ : Val} {args rets : List E}
    (hpar : (fn% «da_verify_cell»).params.map σ = args)
    (hb : Stmt.HoldsList C rd σ (Fn.body fn% «da_verify_cell») False (fun rs => rs = rets)) :
    ∃ lv, args = [lv] ∧ (cellSymsOf σ).length = LeanDa.cellSymbols ∧
      ReadsAt rd lv (memRun rd lv 128) ∧ (memRun rd lv 128).length = LeanDa.cellSymbols ∧
      (∀ c ∈ cellSymsOf σ, c.limb 2 = 0) ∧
      rets = cellRets (cellSymsOf σ) (memRun rd lv 128) := by
  obtain ⟨ep, hpos, hsat, hret⟩ := check_fwd_at cell_linked cell_owners hb
  obtain ⟨hr, ht, hd⟩ := cellRef_sat hsat
  have hlv : σ (.n 0) = cellMap.rho σ .lvals := List.head_eq_of_cons_eq ep
  have hsyms : cellSymsOf σ = symsOf (cellMap.rho σ) :=
    List.map_congr_left fun j hj => (hpos (j + 1, .sym j) (List.mem_map_of_mem hj)).symm
  have hws : memRun rd (σ (.n 0)) 128 = wsOf (cellMap.rho σ) := by
    rw [hlv, readsAt_memRun hr]
    simp [wsOf]
  refine ⟨σ (.n 0), hpar.symm, by simp [cellSymsOf, LeanDa.cellSymbols], hws ▸ hlv ▸ hr,
    by simp [LeanDa.cellSymbols], hsyms ▸ ht, ?_⟩
  rw [hsyms, hws, ← hd]
  exact hret.symm

end
end LeanVM.Guest.B1.Da

namespace LeanVM.Guest.B1.Da

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Digest

@[expose] public section

/-! ## The bodies -/

/-- `da_verify_blob_loop0(x, weights, base)`'s body: cell `log x`, `da_verify_cell` on
`weights[x]`, its sum added to the running sum (words `DA_SUM`, `DA_SUM + 1` through `base·x`), its digest's
three cells the leaf at `base·x³`; then the next cell while `x·g ≠ g^128`. -/
def cBody : List Stmt :=
  [.atom (.mul (.n (val% «da_verify_blob_loop0» "d0~3")) (.n (val% «da_verify_blob_loop0» "weights")) (.n (val% «da_verify_blob_loop0» "xb"))), .atom (.load (.n (val% «da_verify_blob_loop0» "d0~4")) (.n (val% «da_verify_blob_loop0» "d0~3")) 0),
    .call fn_idx% «da_verify_cell» [.n (val% «da_verify_blob_loop0» "d0~4")] [.n (val% «da_verify_blob_loop0» "d0"), .n (val% «da_verify_blob_loop0» "d1"), .n (val% «da_verify_blob_loop0» "d2"), .n (val% «da_verify_blob_loop0» "s")],
    .atom (.mul (.n (val% «da_verify_blob_loop0» "chain")) (.n (val% «da_verify_blob_loop0» "base")) (.n (val% «da_verify_blob_loop0» "xb"))), .atom (.load (.n (val% «da_verify_blob_loop0» "s2#0")) (.n (val% «da_verify_blob_loop0» "chain")) (guest_const% DA_SUM)),
    .atom (.add (.n (val% «da_verify_blob_loop0» "s2#1")) (.n (val% «da_verify_blob_loop0» "s2#0")) (.n (val% «da_verify_blob_loop0» "s"))), .atom (.load (.n (val% «da_verify_blob_loop0» "s2#1")) (.n (val% «da_verify_blob_loop0» "chain")) (guest_const% DA_SUM + 1)),
    .atom (.mul (.n (val% «da_verify_blob_loop0» "leaf~0")) (.n (val% «da_verify_blob_loop0» "xb")) (.n (val% «da_verify_blob_loop0» "xb"))), .atom (.mul (.n (val% «da_verify_blob_loop0» "leaf~1")) (.n (val% «da_verify_blob_loop0» "leaf~0")) (.n (val% «da_verify_blob_loop0» "xb"))),
    .atom (.mul (.n (val% «da_verify_blob_loop0» "leaf")) (.n (val% «da_verify_blob_loop0» "base")) (.n (val% «da_verify_blob_loop0» "leaf~1"))),
    .atom (.load (.n (val% «da_verify_blob_loop0» "d0")) (.n (val% «da_verify_blob_loop0» "leaf")) 0), .atom (.load (.n (val% «da_verify_blob_loop0» "d1")) (.n (val% «da_verify_blob_loop0» "leaf")) 1), .atom (.load (.n (val% «da_verify_blob_loop0» "d2")) (.n (val% «da_verify_blob_loop0» "leaf")) 2),
    .atom (.const (.n (val% «da_verify_blob_loop0» "s7#0")) (word 2 0)), .atom (.mul (.n (val% «da_verify_blob_loop0» "s7#1")) (.n (val% «da_verify_blob_loop0» "xb")) (.n (val% «da_verify_blob_loop0» "s7#0"))),
    .atom (.const (.n (val% «da_verify_blob_loop0» "s7#2")) (word 325 0)), .atom (.add (.n (val% «da_verify_blob_loop0» "s7#3")) (.n (val% «da_verify_blob_loop0» "s7#1")) (.n (val% «da_verify_blob_loop0» "s7#2"))),
    .atom (.const (.n (val% «da_verify_blob_loop0» "s7#4")) (word 2 0)), .atom (.mul (.n (val% «da_verify_blob_loop0» "s7#5")) (.n (val% «da_verify_blob_loop0» "xb")) (.n (val% «da_verify_blob_loop0» "s7#4"))),
    .callIf (.n (val% «da_verify_blob_loop0» "s7#3")) fn_idx% «da_verify_blob_loop0» [.n (val% «da_verify_blob_loop0» "s7#5"), .n (val% «da_verify_blob_loop0» "weights"), .n (val% «da_verify_blob_loop0» "base")], .ret []]

/-- `da_verify_blob_loop0`, checked. -/
def cOk (fn : Fn) : Bool := decide (fn.params = [.n (val% «da_verify_blob_loop0» "xb"), .n (val% «da_verify_blob_loop0» "weights"), .n (val% «da_verify_blob_loop0» "base")]) && stmtsEqb fn.body cBody

/-- `da_verify_blob(weights)`'s body: its region (`HeapBuf(DA_REGION)`), the running sum's first word
`0`, the cell loop from `1`, the sum's last word `0`, the root of the region's tree. -/
def blobBody : List Stmt :=
  [.atom (.hint (.alloc (.n (val% «da_verify_blob» "base")) guest_const% DA_REGION)), .atom (.const (.n (val% «da_verify_blob» "s1#0")) (word 0 0)), .atom (.load (.n (val% «da_verify_blob» "s1#0")) (.n (val% «da_verify_blob» "base")) (guest_const% DA_SUM)),
    .atom (.const (.n (val% «da_verify_blob» "s2#0")) (word 1 0)), .call fn_idx% «da_verify_blob_loop0» [.n (val% «da_verify_blob» "s2#0"), .n (val% «da_verify_blob» "weights"), .n (val% «da_verify_blob» "base")] [],
    .atom (.load (.n (val% «da_verify_blob» "s3#0")) (.n (val% «da_verify_blob» "base")) (guest_const% DA_SUM + guest_const% DA_CELLS)), .atom (.const (.n (val% «da_verify_blob» "s3#1")) (word 0 0)), .atom (.assertEq (.n (val% «da_verify_blob» "s3#0")) (.n (val% «da_verify_blob» "s3#1"))),
    .call fn_idx% «da_levels__L128_L7» [.n (val% «da_verify_blob» "base")] [.n (val% «da_verify_blob» "b0"), .n (val% «da_verify_blob» "b1"), .n (val% «da_verify_blob» "b2")], .atom (.copy (.n (val% «da_verify_blob» "s5#0")) (.n (val% «da_verify_blob» "b0"))),
    .atom (.copy (.n (val% «da_verify_blob» "s5#0[1]")) (.n (val% «da_verify_blob» "b1"))), .atom (.copy (.n (val% «da_verify_blob» "s5#0[2]")) (.n (val% «da_verify_blob» "b2"))), .ret [.n (val% «da_verify_blob» "s5#0"), .n (val% «da_verify_blob» "s5#0[1]"), .n (val% «da_verify_blob» "s5#0[2]")]]

/-- `da_verify_blob`, checked. -/
def blobOk (fn : Fn) : Bool := decide (fn.params = [.n (val% «da_verify_blob» "weights")]) && stmtsEqb fn.body blobBody

/-! ## The frames -/

/-- The valuation of `da_verify_blob`'s call on the weights at `w` returning `c0, c1, c2`, at the
frame map `Vm`. -/
def blobV (Vm : FrameMap) (w c0 c1 c2 : E) : Val := Vm fn_idx% «da_verify_blob» [w] [c0, c1, c2]

/-- The valuation of cell `h`'s iteration of that call's cell loop. -/
def blobCellV (Vm : FrameMap) (w c0 c1 c2 : E) (h : ℕ) : Val :=
  Vm fn_idx% «da_verify_blob_loop0» [gen ^ h, w, blobV Vm w c0 c1 c2 (.n (val% «da_verify_blob» "base"))] []

/-- The symbols of cell `h` of that blob: its cell check's. -/
def blobSyms (Vm : FrameMap) (w c0 c1 c2 : E) (h : ℕ) : List E :=
  cellSymsOf (Vm fn_idx% «da_verify_cell» [blobCellV Vm w c0 c1 c2 h (.n (val% «da_verify_blob_loop0» "d0~4"))]
    [blobCellV Vm w c0 c1 c2 h (.n (val% «da_verify_blob_loop0» "d0")), blobCellV Vm w c0 c1 c2 h (.n (val% «da_verify_blob_loop0» "d1")), blobCellV Vm w c0 c1 c2 h (.n (val% «da_verify_blob_loop0» "d2")),
      blobCellV Vm w c0 c1 c2 h (.n (val% «da_verify_blob_loop0» "s"))])

/-- **The weights at `w` are the dual codeword of `z`**, column by column: `weights[h]` is a
pointer to the entries `128 h + e`. -/
def WeightsAt (rd : Reader) (z w : E) : Prop :=
  ∀ h < 128, ∃ lv : E, LoadHolds rd (w * gen ^ h) 0 lv ∧
    ∀ e < 128, ∀ v, rd (lv.limb 0 * addressOfIndex e) = some v → v = dualAt z (128 * h + e)

end
end LeanVM.Guest.B1.Da
