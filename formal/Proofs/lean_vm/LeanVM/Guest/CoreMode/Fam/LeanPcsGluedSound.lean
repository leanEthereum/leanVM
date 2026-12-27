/-
  LeanVM.Guest.CoreMode.Fam.LeanPcsGluedSound

  `lean_pcs_open_loop1`'s and `lean_pcs_glued`'s semantic obligations at their honest instances.
-/

module

public import LeanVM.Guest.CoreMode.Fam.LeanPcsGluedLoop
public import LeanVM.Guest.CoreMode.Fam.LeanPcsGluedXpre
public import LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.ShapeDefs
public import LeanVM.Guest.EndExecCoreFn
import LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.ShapeQ
import LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.Sound
import LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.SemSites
import LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.RowsAt
import LeanVM.Guest.B1.LeanPcs.Shape
import LeanVM.Guest.B1.Common.Basic
import LeanVM.Guest.B1.Common.Find

/-!
# `lean_pcs_open_loop1` and `lean_pcs_glued` at their honest instances

Each statement takes the registry's facts it rests on as hypotheses (the two contracts,
`lean_pcs_glued`'s ghost words): the function's `Sound.lean` closes them from the registered rows.

* `gluedLoop_semFnOk`: the loop's obligations (`gluedLoop_semF`) at every honest instance, its
  counter and its bound from the shape record's family (`shapeQ_all`).
* `glued_semFnOk`: `lean_pcs_glued`'s obligations at every honest instance. No callee of it has a
  contract and it returns nothing (`glued_body`, the kernel's check of its body, with `semF_sites`),
  so what is left is its exempt runs (`glued_xpre`): its ghost words are the five words it loads
  (`gluedVg`), the pointers behind `lv` and the counts of the level's row behind `ls`, which the
  shape record's family gives (`shapeQ_all`, `LevelAt.shape`).
-/

namespace LeanVM.Guest.CoreMode

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core LeanVM.Core.Memory
    LeanVM.Guest.EndExec
open LeanVM.Guest.B1 LeanVM.Guest.B1.LeanPcs LeanPcs
open LeanVM.Protocol.Verifier (gen)

/-- **`lean_pcs_glued`'s body**: the five loads of `gluedVg`'s values among its top-level atoms, no call
site whose callee has a contract, no value returned, and its parameters. -/
private theorem glued_body :
    (Atom.load (.n 5) (.n 0) lvQueries ∈ Res.topAtoms (fn% «lean_pcs_glued»).body ∧
      Atom.load (.n 9) (.n 0) lvOod ∈ Res.topAtoms (fn% «lean_pcs_glued»).body ∧
      Atom.load (.n 11) (.n 1) lsMu ∈ Res.topAtoms (fn% «lean_pcs_glued»).body ∧
      Atom.load (.n 12) (.n 1) lsQb ∈ Res.topAtoms (fn% «lean_pcs_glued»).body ∧
      Atom.load (.n 13) (.n 1) lsQr ∈ Res.topAtoms (fn% «lean_pcs_glued»).body) ∧
    sitesXB (Own.lean_pcs_shape.semSiteB []) (fn% «lean_pcs_glued»).body = true ∧
    stmtsAll (retIs 0) (fn% «lean_pcs_glued»).body = true ∧
    (fn% «lean_pcs_glued»).params = [.n 0, .n 1, .n 2, .n 3, .n 4] := by
  decide +kernel

public section

/-- **`lean_pcs_open_loop1`'s obligations hold at its honest instances**, given its contract and
`lean_pcs_glued`'s in the registry, with no run exempt. -/
theorem gluedLoop_semFnOk (hsl : FnReg.semOf fn_idx% «lean_pcs_open_loop1» = some gluedLoopSem)
    (hsg : FnReg.semOf fn_idx% «lean_pcs_glued» = some gluedSem) :
    SemFnOk (fn_idx% «lean_pcs_open_loop1», (fun _ ↦ false), fun _ ↦ false) := by
  intro r hr I hI σ bufs kids hIt Cf hfind hsm hxpre hxpost _ _ _ σ' hag _ hB
  have hid : Cf.fn.id = fn_idx% «lean_pcs_open_loop1» := Program.id_of_find? hfind
  obtain ⟨f, hf, hpar, hbody⟩ := openLoop1_body
  obtain rfl : f = Cf.fn := Option.some.inj (hf.symm.trans hfind)
  obtain ⟨n, l, shape, hsz, hl1, h0, h1, -⟩ :=
    (shapeQ_all Own.lean_pcs_shape.shapeSound hr I hI).2.1 σ bufs kids hIt
  have hlev := hsz.levels
  exact gluedLoop_semF hbody hpar hid (by rw [hsm, hid]; exact hsl) (by rw [hsm]; exact hsg)
    (List.eq_nil_iff_forall_not_mem.mpr fun q hq ↦ Bool.false_ne_true (hxpre q hq))
    (List.eq_nil_iff_forall_not_mem.mpr fun q hq ↦ Bool.false_ne_true (hxpost q hq))
    hB.holds (l := l) (m := levelCount n - 1) (by rw [hag (.n 0) (by decide)]; exact h0)
    (by rw [hag (.n 1) (by decide)]; exact h1) (by omega) (by omega)

/-- **`lean_pcs_glued`'s obligations hold at its honest instances**, given its contract and its ghost
words in the registry, its exempt runs those of `gluedXpre`. -/
theorem glued_semFnOk (hsg : FnReg.semOf fn_idx% «lean_pcs_glued» = some gluedSem)
    (hvg : FnReg.vgLoops.lookup fn_idx% «lean_pcs_glued» = some gluedVg) :
    SemFnOk (fn_idx% «lean_pcs_glued», gluedXpre, fun _ ↦ false) := by
  intro r hr I hI σ bufs kids hIt Cf hfind hsm hxpre hxpost _ _ _ σ' hag hvg' _
  have hfn : Cf.fn = fn% «lean_pcs_glued» := Option.some.inj (hfind.symm.trans (find% «lean_pcs_glued»))
  have hid : Cf.fn.id = fn_idx% «lean_pcs_glued» := Program.id_of_find? hfind
  obtain ⟨⟨a5, a9, a11, a12, a13⟩, hsites0, hrets0, hpar0⟩ := glued_body
  have hsites : sitesXB (Own.lean_pcs_shape.semSiteB []) Cf.fn.body = true := by rw [hfn]; exact hsites0
  have hpar : Cf.fn.params = [.n 0, .n 1, .n 2, .n 3, .n 4] := by rw [hfn]; exact hpar0
  have hsmS : Cf.sm Cf.fn.id = some gluedSem := by rw [hsm, hid]; exact hsg
  -- the level's row
  obtain ⟨n, l, hl, hlev⟩ := (shapeQ_all Own.lean_pcs_shape.shapeSound hr I hI).2.2.2.2.1 σ bufs kids hIt
  obtain ⟨h16, h32, hlc, hQ, hQb, hQr, -, -, -, -, -, hMu⟩ := hlev.shape
  obtain ⟨-, hMu⟩ := hMu hl
  have hmu := (levelTables h16 h32 hlc).vars_bounds
  have hn32 : levelQueries n l < 2 ^ 32 := lt_trans (levelQueries_lt h16 h32 hlc) (by norm_num)
  have hmu32 : levelVars n l < 2 ^ 32 := lt_trans (hmu hl).2 (by decide)
  -- the loaded words
  have hat := inst_atoms hr hI hIt hfind
  rw [hfn] at hat
  have l5 : LoadHolds r.img.read (σ (.n 0)) lvQueries (σ (.n 5)) := hat _ a5
  have l9 : LoadHolds r.img.read (σ (.n 0)) lvOod (σ (.n 9)) := hat _ a9
  have e11 : σ (.n 11) = gen ^ levelVars n l := loadHolds_unique (hat _ a11) hMu
  have e12 : σ (.n 12) = gen ^ (levelQueries n l / leanPcsResBatch) := loadHolds_unique (hat _ a12) hQb
  have e13 : σ (.n 13) = gen ^ (levelQueries n l % leanPcsResBatch) := loadHolds_unique (hat _ a13) hQr
  -- the slots' words: the parameters', then the ghosts'
  obtain ⟨hgn, hσg⟩ := hvg' gluedVg (by rw [vgK, hid]; exact hvg)
  have hgn5 : Cf.H.sig.ghosts = 5 := hgn
  have hgw : ∀ j < 5, slotW (Cf.fn.params.map σ' ++ ownG Cf.H.sig σ') (5 + j) =
      σ' (.n (GB + j)) := fun j hj ↦ by
    rw [hpar, ownG, hgn5]
    interval_cases j <;> rfl
  have hpw : ∀ k < 5, slotW (Cf.fn.params.map σ' ++ ownG Cf.H.sig σ') k = σ (.n k) := fun k hk ↦ by
    rw [hpar, ← hag (.n k) (lt_trans hk (by decide))]
    interval_cases k <;> rfl
  have hxp : ∀ q ∈ Cf.xpre, ∀ y, q.Set (slotW (Cf.fn.params.map σ' ++ ownG Cf.H.sig σ')) y →
      SemW Cf r.img.read σ' [] y := fun q hq y hy ↦ by
    have h := glued_xpre (rd := r.img.read) (n := levelQueries n l) (mu := levelVars n l)
      ((hgw 0 (by decide)).trans (hσg 0 5 rfl)) ((hgw 1 (by decide)).trans (hσg 1 9 rfl))
      ((hgw 2 (by decide)).trans ((hσg 2 11 rfl).trans e11))
      ((hgw 3 (by decide)).trans ((hσg 3 12 rfl).trans e12))
      ((hgw 4 (by decide)).trans ((hσg 4 13 rfl).trans e13))
      (by rw [hpw 0 (by decide)]; exact l5) (by rw [hpw 0 (by decide)]; exact l9)
      (by rw [hpw 1 (by decide)]; exact hQ) (by rw [hpw 1 (by decide)]; exact hMu) hn32 hmu32
          (hxpre q hq) hy
    refine .inl ⟨gluedSem, hsmS, ?_⟩
    show gluedEntry r.img.read (Cf.fn.params.map σ') y
    rw [hpar] at h ⊢
    exact h
  -- no call of a returning path has a callee with a contract
  have hnone : ∀ {pre es : List Ev} {vs : List V} {g : FnId} {args rets : List V} {S : SemC},
      walk σ' Cf.fn.body = .ret (pre ++ Ev.call g args rets :: es) vs → Cf.sm g = some S → False :=
    fun hw hS ↦ List.not_mem_nil (Own.lean_pcs_shape.site_known hsites hw (by rw [← hsm]; exact hS))
  exact Own.lean_pcs_shape.semF_sites hsm hsites (fun k hk ↦ absurd hk List.not_mem_nil)
    (fun S hS ↦ by
      rw [hid, hsg] at hS
      obtain rfl := Option.some.inj hS
      exact ⟨by rw [hpar]; rfl, by rw [hfn]; exact hrets0⟩)
    (fun g _ pre args rets es vs S hw hS ↦ (hnone hw hS).elim)
    (fun pre args es vs S hw hS ↦ (hnone hw hS).elim)
    (fun es vs S _ hS y hy ↦ by
      rw [hsmS] at hS
      obtain rfl := Option.some.inj hS
      exact hy.elim)
    hxp (List.eq_nil_iff_forall_not_mem.mpr fun q hq ↦ Bool.false_ne_true (hxpost q hq))

end

end LeanVM.Guest.CoreMode
