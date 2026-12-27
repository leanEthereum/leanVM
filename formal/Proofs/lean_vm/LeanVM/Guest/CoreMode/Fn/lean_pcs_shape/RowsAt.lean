/-
  LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.RowsAt

  At an honest instance of a function that reads the shape record, its listed count values are at
  one row of the tables, so the rows family's residuals hold there.
-/

module

import LeanVM.Guest.CoreMode.Fam.RefAll
public import LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.Rows
public import LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.RowSound
public import LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.ShapeQ
public import LeanVM.Guest.EndExecCoreFn
import LeanVM.Guest.EndExecW
import LeanVM.Core.Value.Bits

/-!
# The rows at an honest instance

* `level_rows`: a function handed a level's cells `ls` (`LevelAt`), whose listed values are loaded
  from those cells at their codes' offsets (`loadsB`) or are products of such (`prodsB`): at an
  honest instance they are `g` to the fields of the level's row.
* `own_of_rows`: where the listed values of a function are at a row of its kind at every honest
  instance, its rows family holds there (`EndExec.OwnOk`, by `rowFam_sound`).
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.B1.LeanPcs LeanPcs
open LeanVM.Guest.CoreMode.Own.lean_pcs_shape (field rowsOf levelsAt rowFam rowFam_sound)
open LeanVM.Protocol.Verifier (gen)

public section

variable {r : PRef}

/-- **The top-level atoms of an honest instance's function hold** on the reference memory. -/
theorem inst_atoms (hr : r.Ok) {I : Inst} (hI : I ∈ honestInsts coreProgram r.fs r.H r.hdr r.T)
    {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree} (ht : I.t = .node f σ bufs kids)
    {fn : Fn} (hf : coreProgram.find? f = some fn) :
    ∀ a ∈ Res.topAtoms fn.body, a.Holds r.img.read σ := by
  obtain ⟨args, rets, hv⟩ := inst_valid' hr hI ht
  obtain ⟨fn', hf', -, es, vs, hw, -, hh, -⟩ := hv
  obtain rfl : fn = fn' := Option.some.inj (hf.symm.trans hf')
  exact atoms_hold hw hh

/-- **The listed values of a function handed a level's cells are at the level's row**: those loaded
from the cells at their codes' offsets, and the products of such. -/
theorem level_rows (hr : r.Ok) {I : Inst} (hI : I ∈ honestInsts coreProgram r.fs r.H r.hdr r.T)
    {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree} (ht : I.t = .node f σ bufs kids)
    {fn : Fn} (hf : coreProgram.find? f = some fn) {ls n l kind : ℕ}
    (hq : LevelAt r.img.read (σ (.n ls)) n l) (hrow : l ∈ levelsAt kind n)
    {codes loads : List (ℕ × ℕ)} {prods : List (ℕ × ℕ × ℕ × ℕ)}
    (hcodes : codes = lsCodes ∨ (codes = lsCodes ++ muCodes ∧ l + 1 < levelCount n))
    (hl : loadsB (Res.topAtoms fn.body) (.n ls) codes loads = true)
    (hp : prodsB (Res.topAtoms fn.body) kind loads prods = true) :
    (n, l) ∈ rowsOf kind ∧ ∀ vc ∈ loads ++ prods.map (fun q ↦ (q.1, q.2.1)),
      σ (.n vc.1) = ofK (addressOfIndex (field n l vc.2)) := by
  obtain ⟨h16, h32, hlv, hsh⟩ := hq.shape
  have hat := inst_atoms hr hI ht hf
  have hcells : ∀ co ∈ codes, LoadHolds r.img.read (σ (.n ls)) co.2 (gen ^ field n l co.1) := by
    rcases hcodes with rfl | ⟨rfl, hmu⟩
    · exact level_cells h16 h32 hlv hsh
    · intro co hco
      rcases List.mem_append.mp hco with h | h
      · exact level_cells h16 h32 hlv hsh co h
      · exact level_cells_mu h16 h32 hmu hsh co h
  have hrow' := mem_rowsOf h16 h32 hrow
  have e1 := loads_env hat hcells hl
  have e2 := prods_env hat hrow' e1 hp
  refine ⟨hrow', fun vc hvc ↦ ?_⟩
  rw [← Value.gen_pow_eq_ofK]
  rcases List.mem_append.mp hvc with h | h
  · exact e1 vc h
  · obtain ⟨q, hq', rfl⟩ := List.mem_map.mp h
    exact e2 q hq'

/-- **A function's rows family holds at its honest instances**, its listed values at a row of its
kind there. -/
theorem own_of_rows {f : FnId} {kind : ℕ} {vals : List (ℕ × ℕ)}
    (h : ∀ {r : PRef}, r.Ok → ∀ I ∈ honestInsts coreProgram r.fs r.H r.hdr r.T, ∀ σ bufs kids,
      I.t = .node f σ bufs kids → ∃ p ∈ rowsOf kind, ∀ vc ∈ vals,
        σ (.n vc.1) = ofK (addressOfIndex (field p.1 p.2 vc.2))) :
    OwnOk (f, rowFam kind vals) := by
  intro r hr I hI σ bufs kids ht fn _ x hx
  exact rowFam_sound (fn := fn) (h hr I hI σ bufs kids ht) hx

end

end LeanVM.Guest.EndExec
