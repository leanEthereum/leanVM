/-
  LeanVM.Guest.Local.Pass

  What a function's passing local check gives its soundness proof, read off the whole function's
  check or off a large function's checks by ranges.
-/

module

public import LeanVM.Guest.Local.CodeSound
public import LeanVM.Guest.Local.RecAt

/-!
# A passing local check

`LocalPass D f cf C` is what the soundness proof (`localOk_run`) reads of the local check of
function `f` (core IR `cf`, certificate `C`) against its certificate `D`: the layout, the code's
lanes (`LCert.LanesSpec`), the root block, the blocks' contexts (`ctxOk`), the header, the cells
(`Cert.locs`'), the nodes, and every position's check against its record (`LCert.Chks`).
`LocalPass.of_ok` reads it off the whole check (`LocalOk`); `LocalPass.of_ranges` off a large
function's, its code checked by ranges (`codeRange`, `lanesSpec_of_ranges`) and its body by parts
(`partOk`, `chks_of_parts`). The trees' shapes (`shapeOk`) give the code tree's completeness and
the cells' reads.
-/

namespace LeanVM.Guest.Local

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Check

@[expose] public section

/-- **What a function's passing local check gives** its soundness proof. -/
structure LocalPass (D : LCert) (f : CompiledFunction) (cf : Fn) (C : Cert) : Prop where
  lay : D.lay.ok = true
  lanes : D.LanesSpec f.code
  root : RootOk D (sizeL cf.body)
  ctx : D.ctxOk = true
  header : D.headerOk f cf C = true
  cells : ∀ v : V, D.cellAt v = C.locs.getD v.idx 0
  nodes : D.nodesOk C.facts = true
  chks : D.Chks C.facts ⟨sizeL cf.body, 0, 0⟩ 0 cf.body

end

public section

variable {D : LCert} {f : CompiledFunction} {cf : Fn} {C : Cert}

theorem rootOk_spec {n : ℕ} (h : D.rootOk n = true) : RootOk D n := by
  simp only [LCert.rootOk, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨h0, he⟩, hb⟩, ha⟩ := h
  exact ⟨h0, by simp only [Block.ctx, he, hb, ha]⟩

/-- The trees' shapes: the code tree complete, the cells read off `Cert.locs` once checked. -/
theorem shapeOk_spec (h : D.shapeOk = true) :
    (∃ d, Packed.RTree.Complete d D.code ∧ D.hc = 2 ^ d / 2) ∧
      (D.cellsOk C = true → ∀ v : V, D.cellAt v = C.locs.getD v.idx 0) := by
  simp only [LCert.shapeOk, Bool.and_eq_true] at h
  exact ⟨Packed.RTree.treeOk_complete _ _ h.1.1.1, fun hc ↦ cellsOk_spec h.1.1.2 hc⟩

/-- **The whole function's check.** -/
theorem LocalPass.of_ok (hY : D.lay.ok = true) (h : LocalOk D f cf C = true) : LocalPass D f cf C := by
  simp only [LocalOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hs, hr⟩, hx⟩, hh⟩, hc⟩, -⟩, hv⟩, hn⟩, hb⟩ := h
  obtain ⟨⟨d, hd, hhc⟩, hcells⟩ := shapeOk_spec (C := C) hs
  have hroot := rootOk_spec hr
  exact ⟨hY, codeOk_spec hY hd hhc hc, hroot, hx, hh, hcells hv, hn, chks_of_bodyOk hroot hb⟩

/-- **A large function's checks**: the whole-vector checks but the code's, the cells and the
code's length, the ranges covering the code and the parts the body, each code range and each
part. -/
theorem LocalPass.of_ranges (hY : D.lay.ok = true)
    (hw : (D.shapeOk && D.rootOk (sizeL cf.body) && D.ctxOk && D.nodesOk C.facts && D.headerOk f cf C) = true)
    (hv : (D.cellsOk C && Nat.beq f.code.length D.lay.n) = true) {codes : List (ℕ × ℕ × ℕ)}
    {parts : List (ℕ × ℕ × ℕ × ℕ × ℕ)}
    (hcov : (rangesCover 0 codes D.lay.n && codes.all (fun t ↦ Nat.blt t.2.2 D.lay.nr) &&
      partsCover 0 0 parts cf.body.length) = true)
    (hcode : ∀ t ∈ codes, (D.codeRange f t.1 t.2.1 t.2.2 && D.spineRange t.1 t.2.1) = true)
    (hpart : ∀ t ∈ parts,
      D.partOk C.facts ((cf.body.drop t.1).take (t.2.1 - t.1)) (sizeL cf.body) t.2.2.1 t.2.2.2.1 t.2.2.2.2 = true) :
    LocalPass D f cf C := by
  simp only [Bool.and_eq_true] at hw hv hcov
  obtain ⟨⟨⟨⟨hs, hr⟩, hx⟩, hn⟩, hh⟩ := hw
  obtain ⟨⟨hrc, hnr⟩, hpc⟩ := hcov
  obtain ⟨⟨d, hd, hhc⟩, hcells⟩ := shapeOk_spec (C := C) hs
  have hroot := rootOk_spec hr
  have hlen : f.code.length = D.lay.n := Nat.eq_of_beq_eq_true hv.2
  have hl := lanesSpec_of_ranges hY hd hhc hlen hrc fun t ht ↦
    ⟨Nat.blt_eq.mp (List.all_eq_true.mp hnr t ht), (Bool.and_eq_true _ _ ▸ hcode t ht).1⟩
  have hc := chks_of_parts (body := cf.body) hroot parts 0 0 hpc hpart
  rw [List.drop_zero] at hc
  exact ⟨hY, hl, hroot, hx, hh, hcells hv.1, hn, hc⟩

end

end LeanVM.Guest.Local
