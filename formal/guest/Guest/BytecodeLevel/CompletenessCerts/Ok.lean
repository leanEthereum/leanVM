/-
  Guest.BytecodeLevel.CompletenessCerts.Ok

  A function the local completeness checks accept is complete, and those checks from its pack's
  theorems.
-/

module

public import Guest.BytecodeLevel.CompletenessCerts.SkelSites
public import Guest.BytecodeLevel.CplOk

/-!
# From the checks to `CplOk`

`cplOk_of`: a function whose certificate passes the local checks (`CplcOk`) runs (`cplRun_of`),
returns only at its end (`lastOkC_of`) and has its call sites apart (`sitesApart_of`).

`cplcOk_mk` assembles `CplcOk` in the context the function's pack checks it in (`sxOf`) from the
pack's theorems and the links to the whole program (`Check.Link`, `plumbOf`, `fsN`): the generated
glue (`BytecodeLevel/CompletenessCerts/Fn*`, by `guest-cert`) applies it, the pins by `pins_of`, a large body's skeleton
and rows by pieces (`walkFrom_piece`, `rowsOn_piece`), a large function's segments and offsets by
ranges (`RangesOk.cons`, `offJust_of_cuts`).
-/

namespace LeanVM.Guest.BytecodeLevel.CompletenessCerts

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Exec LeanVM.Guest.Check LeanVM.Guest.Memory

@[expose] public section

/-- **A function the local completeness checks accept is complete.** -/
theorem cplOk_of {X : SX} {f : CompiledFunction} {j : ℕ} (h : CplcOk X f j) : BytecodeLevel.CplOk j :=
  ⟨cplRun_of h, lastOkC_of h.last, fun _ _ _ hw ↦ sitesApart_of h hw⟩

/-! ## The pins -/

section Pins

variable (C : Cert) (p : PowTree)

theorem withPows_callees : (C.withPows p).callees = C.callees := by rcases C with ⟨⟨⟩⟩; rfl
theorem withPows_nret : (C.withPows p).nret = C.nret := by rcases C with ⟨⟨⟩⟩; rfl
theorem withPows_env : (C.withPows p).facts.env = C.facts.env := by rcases C with ⟨⟨⟩⟩; rfl
theorem withPows_locs : (C.withPows p).locs = C.locs := by rcases C with ⟨⟨⟩⟩; rfl

end Pins

theorem loopS_eq (cf : Core.Fn) : loopS cf = cf.loop := rfl

/-- **The pins of a pack's context**, from the links of its code, core IR and certificate to the
program's (`Link`), its completeness data and frame size, and its next frame's cells. -/
theorem pins_of {j : ℕ} {G : Glob} {f : CompiledFunction} {cf : Core.Fn} {C : Cert} {P : BytecodeLevel.Plumb} {fs : ℕ}
    {main : Bool} {nx : List ℕ} (D : CD) (vc : List (List ℕ)) (ni np : ℕ)
    (hl : Link j G f cf (C.withPows Data.powTree)) (hP : plumbOf j = P) (hfs : fsN j = fs) (hm : (j == 1) = main)
    (hlast : lastOkC cf.body = true) (hnx : nextCells C.locs fs (tailArgsL cf) = nx) :
    Pins (sxOf D (listElementOrDefault Data.cplArms j []) main G f cf C fs P vc nx ni np) j where
  P := hP.symm
  main := hm.symm
  cs := by rw [hl.cert, withPows_callees]; rfl
  G := by
    have h := hl.view
    rw [withPows_callees] at h
    exact h.symm
  name := by rw [hl.core]; rfl
  nargs := by rw [hl.core]; rfl
  nret := by rw [hl.cert, withPows_nret]; rfl
  fs := hfs.symm
  entry := by rw [hl.code]; rfl
  nx := by rw [nxOf, hl.cert, hfs, hl.core, withPows_locs, tailArgs_of_lastOkC hlast, hnx]; rfl
  env := by rw [hl.cert, withPows_env]; rfl
  ta := by rw [hl.core, tailArgs_of_lastOkC hlast]; rfl
  acs := rfl
  pmax := by rw [hP]; rfl
  loop := by rw [hl.core]; exact loopS_eq cf

/-! ## Segments and offsets by ranges -/

theorem RangesOk.last {D : CD} {P : PowTree} {fs : ℕ} {f : CompiledFunction} {a n si acc ci lb : ℕ}
    {ev : List (ℕ × ℕ)} (h64 : a % 64 = 0) (h : segRange D P fs f a n si acc ci lb ev (segEnd D) = true) :
    RangesOk D P fs f [(a, n, si, acc, ci, lb, ev)] :=
  ⟨h64, h⟩

theorem RangesOk.cons {D : CD} {P : PowTree} {fs : ℕ} {f : CompiledFunction} {a n si acc ci lb : ℕ}
    {ev : List (ℕ × ℕ)} {a' n' si' acc' ci' lb' : ℕ} {ev' : List (ℕ × ℕ)}
    {cs : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ))} (h64 : a % 64 = 0) (he : a' = a + n)
    (hl : a' ≤ f.chunks.flatten.length)
    (h : segRange D P fs f a n si acc ci lb ev (segAt si' acc' ci' lb' ev') = true)
    (t : RangesOk D P fs f ((a', n', si', acc', ci', lb', ev') :: cs)) :
    RangesOk D P fs f ((a, n, si, acc, ci, lb, ev) :: (a', n', si', acc', ci', lb', ev') :: cs) :=
  ⟨h64, he, hl, h, t⟩

/-- **A large function's segments**, by consecutive ranges from its start. -/
theorem segFacts_of_rangesOk {D : CD} {P : PowTree} {fs : ℕ} {f : CompiledFunction} {n : ℕ}
    {cs : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ))} (hf : f.WellChunked)
    (h : RangesOk D P fs f ((0, n, 0, 0, 0, 0, []) :: cs)) : SegFacts D P fs f.chunks.flatten :=
  segFacts_of_ranges hf cs _ inv_init h

/-! ## The assembly -/

/-- **A function's local checks**, in the context its pack checks it in (`sxOf`): the pins from
the links (`pins_of`), the rest from the pack's theorems. -/
theorem cplcOk_mk {j : ℕ} {G : Glob} {f : CompiledFunction} {cf : Core.Fn} {C : Cert} {P : BytecodeLevel.Plumb} {fs : ℕ}
    {main : Bool} {nx : List ℕ} {D : CD} {vc : List (List ℕ)} {ni np n : ℕ}
    (h1 : 1 ≤ j) (hj : j < nFns) (hl : Link j G f cf (C.withPows Data.powTree)) (hP : plumbOf j = P)
    (hfs : fsN j = fs) (hm : (j == 1) = main) (hnx : nextCells C.locs fs (tailArgsL cf) = nx)
    (walk : SkelWalk (sxOf D (listElementOrDefault Data.cplArms j []) main G f cf C fs P vc nx ni np) cf.body)
    (hn : Local.sizeL cf.body = n)
    (rows : RowsOn (sxOf D (listElementOrDefault Data.cplArms j []) main G f cf C fs P vc nx ni np) cf.body 0 n)
    (layout : D.L.ok = true)
    (tabs : tabsOk (sxOf D (listElementOrDefault Data.cplArms j []) main G f cf C fs P vc nx ni np) = true)
    (hvc : vcOk vc C.locs = true) (last : lastOkS cf.body = true)
    (params : (cf.params == (List.range cf.params.length).map V.n) = true)
    (hni : f.chunks.flatten.length = ni) (hlen : ni < 2 ^ 20)
    (segs : f.WellChunked → SegFacts D Data.powTree fs f.chunks.flatten)
    (just : f.WellChunked → ∀ i < D.L.n, OffJust D Data.powTree f i) :
    CplcOk (sxOf D (listElementOrDefault Data.cplArms j []) main G f cf C fs P vc nx ni np) (fnOf j) j := by
  have pins := pins_of D vc ni np hl hP hfs hm (lastOkC_of last) hnx
  obtain ⟨hcode, hcore, hcert, -⟩ := hl
  subst hcode hcore hn
  have hw := CompiledFunction.wellChunked_of_mem (fnOf_memC hj)
  have hLn : D.L.n = ni := by
    have h := walk.pin
    simp only [pinOk, Bool.and_eq_true, Nat.beq_eq] at h
    exact h.1.2
  exact {
    j1 := h1, jn := hj, pins := pins, walk := walk
    rows := fun q t c hq ↦ rows q t c hq (Nat.zero_le _) (by have := Local.atL_range hq; omega)
    layout := layout, tabs := tabs
    vc := by rw [hcert, withPows_locs]; exact hvc
    last := last, params := params
    fetch := by
      rw [(pin_spec walk.pin).2.1]
      exact Exec.guest_fetches (fnOf_memC hj)
    segs := segs hw
    just := fun i hi ↦ just hw i (by omega)
    len := by omega }

end
end LeanVM.Guest.BytecodeLevel.CompletenessCerts
