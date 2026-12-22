/-
  LeanVM.Guest.CoreMode.CoreResG

  A heap certificate's residuals of families: the generic families' (`CoreRes.lean`), and each function's own
  (`FnReg.fams`, `FnReg.gwFams`).
-/

module

public import LeanVM.Guest.CoreMode.CoreRes
public import LeanVM.Guest.CoreMode.Gen.FnFams
public import LeanVM.Compiler.Kernel.Seq
meta import LeanVM.Guest.CoreRef
public import LeanVM.Guest.CoreMode.Gen.AnyLink
import LeanVM.Guest.CoreMode.HeapCRun

namespace LeanVM.Guest.CoreMode

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest

@[expose] public section

/-- **The function's own families**, ghost-free (`FnReg.fams` under its name): selected once a check, so a residual
tries its function's families alone. -/
noncomputable def ownFams (fn : Fn) : List (FnId × (Fn → CRes → Bool)) := FnReg.fams.filter fun p ↦ fn.id == p.1

/-- **A residual of a function's own family**, ghost-free (`ownFams`). -/
noncomputable def ownFam (fn : Fn) (r : CRes) : Bool := (ownFams fn).any fun p ↦ p.2 fn r

/-- **The function's own families over its own parameter words as ghosts** (`FnReg.gwFams` under its name). -/
noncomputable def gwFams (fn : Fn) : List (FnId × (Fn → List (CCell × ℕ) → CRes → Bool)) :=
  FnReg.gwFams.filter fun p ↦ fn.id == p.1

/-- **A residual of a function's own family over its own parameter words as ghosts** (`gwFams`), its ghost slots `gw`
some. -/
noncomputable def gwFam (fn : Fn) (gw : List (CCell × ℕ)) (r : CRes) : Bool :=
  !gw.isEmpty && (gwFams fn).any fun p ↦ p.2 fn gw r

theorem gwFam_nil (fn : Fn) (r : CRes) : gwFam fn [] r = false := rfl

/-! ## Ghost words that are values of the body

A function the registry lists (`vgK`) has ghost words that are values of its own body: ghost `j` the value `vs[j]`. A
residual of its family (`vgSub`) says a cell is in a run that, with each ghost named by its value, starts at that cell:
true whatever the valuation (`vgSub_holds`). -/

/-- The value a slot stands for: ghost `j` the body value `vs[j]`, any other slot itself. -/
def vgV (vs : List ℕ) (b : ℕ) : ℕ := bif Nat.ble GB b then vs.getD (b - GB) b else b

/-- A cell, each ghost named by the body value it is. -/
def vgC (vs : List ℕ) (c : CCell) : CCell := ⟨c.bases.map fun b ↦ (vgV vs b.1, b.2), c.off⟩

/-- **A cell in a run that starts at it**, the ghosts the body values `vs`, under the conditions `g`: the run's base
the cell with ghosts for some of its values, its bounds `0` and a positive constant, or `0` and a ghost whose value a
condition of `g` says is a positive power of `g`. -/
def vgSubOk (vs : List ℕ) (g : List CCond) (c : CCell) (r : CRun) : Bool :=
  decide (vgC vs r.base = c) && decide (r.lo = .num 0) && match r.hi with
    | .num n => Nat.blt 0 n && Nat.blt n capE
    | .val b => Nat.ble GB b && g.any fun
        | .arm x a => decide (vs[b - GB]? = some x) && Nat.blt 0 a && Nat.blt a capE
        | _ => false
    | .mono _ => false

/-- A residual of the family, at the ghosts' values `vs`. -/
def vgRes (vs : List ℕ) : CRes → Bool
  | .sub c r => vgSubOk vs [] c r
  | .under g (.sub c r) => vgSubOk vs g c r
  | _ => false

/-- **A residual of the family of ghost words that are body values** (`vgK`). -/
def vgSub (fn : Fn) (r : CRes) : Bool := (vgK fn).any fun vs ↦ vgRes vs r

theorem vgV_w {vs : List ℕ} {σ : Val} (hg : ∀ j v, vs[j]? = some v → σ (V.n (GB + j)) = σ (V.n v)) (b : ℕ) :
    vw σ (vgV vs b) = vw σ b := by
  unfold vgV
  cases hb : Nat.ble GB b
  · rfl
  · have hle : GB ≤ b := Nat.le_of_ble_eq_true hb
    rw [Bool.cond_true, List.getD_eq_getElem?_getD]
    cases hv : vs[b - GB]? with
    | none => rfl
    | some v =>
      have := hg (b - GB) v hv
      rw [show GB + (b - GB) = b by omega] at this
      exact this.symm

theorem prodW_vg {vs : List ℕ} {σ : Val} (hg : ∀ j v, vs[j]? = some v → σ (V.n (GB + j)) = σ (V.n v)) :
    ∀ bs : List (ℕ × ℕ), prodW (vw σ) (bs.map fun b ↦ (vgV vs b.1, b.2)) = prodW (vw σ) bs
  | [] => rfl
  | (b, e) :: l => by
    show vw σ (vgV vs b) ^ e * prodW (vw σ) (l.map fun b ↦ (vgV vs b.1, b.2)) = vw σ b ^ e * prodW (vw σ) l
    rw [prodW_vg hg l, vgV_w hg]

theorem vgC_valW {vs : List ℕ} {σ : Val} (hg : ∀ j v, vs[j]? = some v → σ (V.n (GB + j)) = σ (V.n v)) (c : CCell) :
    (vgC vs c).valW (vw σ) = c.valW (vw σ) := by
  simp only [CCell.valW, vgC, prodW_vg hg]

theorem vgSubOk_holds {vs : List ℕ} {σ : Val} (hg : ∀ j v, vs[j]? = some v → σ (V.n (GB + j)) = σ (V.n v))
    {g : List CCond} {c : CCell} {r : CRun} (h : vgSubOk vs g c r = true) (hc : ∀ x ∈ g, x.Holds σ) :
    r.Set (vw σ) (c.addrW (vw σ)) := by
  simp only [vgSubOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hb, hlo⟩, hhi⟩ := h
  have hval : r.base.valW (vw σ) = c.valW (vw σ) := by rw [← hb, vgC_valW hg]
  -- the upper bound's exponent, positive
  obtain ⟨yhi, hyhi, hpos⟩ : ∃ yhi, rep ((idxC r.hi).valW (vw σ)) = some yhi ∧ 0 < yhi := by
    cases hh : r.hi with
    | num n =>
      rw [hh] at hhi
      simp only [Bool.and_eq_true, Nat.blt_eq] at hhi
      exact ⟨n, rep_const hhi.2, hhi.1⟩
    | val b =>
      rw [hh] at hhi
      simp only [Bool.and_eq_true, Nat.ble_eq, List.any_eq_true] at hhi
      obtain ⟨hle, x, hx, hxa⟩ := hhi
      cases x with
      | arm x a =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.blt_eq] at hxa
        obtain ⟨⟨hv, ha0⟩, hac⟩ := hxa
        refine ⟨a, ?_, ha0⟩
        have h1 := hg (b - GB) x hv
        rw [show GB + (b - GB) = b by omega] at h1
        have h2 : σ (V.n x) = ofK (addressOfIndex a) := hc _ hx
        show rep ((baseC b).valW (vw σ)) = some a
        rw [valW_baseC, show vw σ b = σ (V.n b) from rfl, h1, h2, rep_of hac]
      | zero _ => cases hxa
      | nonzero _ => cases hxa
    | mono _ => rw [hh] at hhi; cases hhi
  refine ⟨0, yhi, 0, ?_, hyhi, le_refl _, hpos, ?_⟩
  · rw [hlo]
    exact rep_const (by decide)
  · rw [Nat.mul_zero, hval]
    simp [CCell.addrW, addressOfIndex]

/-- **A residual of the family holds** at a valuation whose ghost words are the listed body values. -/
theorem vgSub_holds {fn : Fn} {σ : Val}
    (hg : ∀ vs, vgK fn = some vs → ∀ j v, vs[j]? = some v → σ (V.n (GB + j)) = σ (V.n v)) :
    ∀ x, vgSub fn x = true → x.Holds σ := by
  intro x hx
  unfold vgSub at hx
  cases hk : vgK fn with
  | none => rw [hk] at hx; cases hx
  | some vs =>
    rw [hk, Option.any_some] at hx
    cases x with
    | sub c r => exact vgSubOk_holds (hg vs hk) hx fun _ h ↦ by cases h
    | under g r =>
      cases r with
      | sub c r => exact fun hc ↦ vgSubOk_holds (hg vs hk) hx hc
      | _ => simp [vgRes] at hx
    | _ => simp [vgRes] at hx

theorem vgSub_none {fn : Fn} (h : vgK fn = none) (x : CRes) : vgSub fn x = false := by
  simp [vgSub, h]

/-- **A residual of a family**, ghost-free (`resFam`, `resQ`, `rcPts`, `rcTab`, the function's own `ownFam`, its values
below `GB`), or of a ghost family (`ml`, `st`, `cm`, the function's own over its own parameter words `gwFam`, its
ghosts values of its body `vgSub`). -/
noncomputable def resFamG (fn : Fn) (as : List Atom) (xc : List ℕ) (gw : List (CCell × ℕ)) (r : CRes) : Bool :=
  ((resFam fn as xc r || resQ fn as r || rcPts as r || rcTab as r || ownFam fn r) && r.vals.all (Nat.blt · GB)) ||
    mlSub fn r || stSub fn r || cmSub fn r || gwFam fn gw r || vgSub fn r

/-! ## The atoms the residuals need

The families look values up among a function's top-level atoms, one scan a lookup. `slimA` keeps, in one pass, the few
atoms a chain of lookups from the residuals' values can reach. The families hold of any atoms on the path, so nothing
is asked of the choice but that they are the function's (`slimA_sub`). -/

/-- Whether bit `i` of `m` is set. -/
def hasV (m i : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight m i) 1) 1

/-- `m` with bit `i`, a ghost's left out. -/
def addV (m i : ℕ) : ℕ := bif Nat.blt i GB then Nat.lor m (Nat.shiftLeft 1 i) else m

/-- `m` with the values `l`. -/
def addVs (l : List ℕ) (m : ℕ) : ℕ := l.foldl addV m

/-- The values the residuals name. -/
noncomputable def resVals : List CRes → ℕ → ℕ
  | [], m => m
  | r :: l, m => Compiler.natSeqK (addVs r.vals m) (resVals l)

/-- What a lookup that reads an atom looks up next, if one of the values looked up reads it: values by their definition,
range check or copy (`m`), and as a pointer read or stored through (`t`). A `load`'s pointer is looked up by its
definition alone, not its other cells. -/
def atomNeeds (m t : ℕ) : Atom → Option (List ℕ × List ℕ)
  | .const d _ => bif hasV m d.idx then some ([], []) else none
  | .add d a b => bif hasV m d.idx then some ([a.idx, b.idx], []) else none
  | .mul d a b => bif hasV m d.idx then some ([a.idx, b.idx], [a.idx, b.idx]) else none
  | .copy d a => bif hasV m d.idx then some ([a.idx], []) else none
  | .rangeCheck x _ _ _ k => bif hasV m x.idx then some ([k.idx], []) else none
  | .load d p _ => bif hasV m d.idx then some ([p.idx], []) else bif hasV t p.idx then some ([d.idx], []) else none
  | .touch _ p => bif hasV t p.idx then some ([], []) else none
  | _ => none

/-- The values looked up and the atoms needed of `as`, from the last atom, given those of the atoms past them. -/
noncomputable def slimGo : List Atom → ℕ → ℕ → List Atom → (ℕ × ℕ) × List Atom
  | [], m, t, acc => ((m, t), acc)
  | a :: as, m, t, acc => match atomNeeds m t a with
    | some l => Compiler.natSeqK (addVs l.1 m) fun m' ↦ Compiler.natSeqK (addVs l.2 t) fun t' ↦
        slimGo as m' t' (a :: acc)
    | none => slimGo as m t acc

/-- **The atoms of `as` needed** for the values `m`: those a second pass keeps, the values the first one found. -/
noncomputable def slimA (m : ℕ) (as : List Atom) : List Atom :=
  match slimGo as.reverse m m [] with
  | ((m', t'), _) => Compiler.natSeqK m' fun m' ↦ Compiler.natSeqK t' fun t' ↦ (slimGo as.reverse m' t' []).2

theorem slimGo_sub : ∀ (as : List Atom) (m t : ℕ) (acc : List Atom), ∀ a ∈ (slimGo as m t acc).2, a ∈ as ∨ a ∈ acc
  | [], _, _, _, _, h => .inr h
  | b :: as, m, t, acc, a, h => by
    unfold slimGo at h
    split at h
    · simp only [Compiler.natSeqK_eq] at h
      rcases slimGo_sub as _ _ _ a h with h | h
      · exact .inl (List.mem_cons_of_mem _ h)
      · rcases List.mem_cons.mp h with rfl | h
        · exact .inl List.mem_cons_self
        · exact .inr h
    · exact (slimGo_sub as _ _ _ a h).imp_left (List.mem_cons_of_mem _)

/-- The atoms kept are atoms of `as`. -/
theorem slimA_sub {m : ℕ} {as : List Atom} {a : Atom} (h : a ∈ slimA m as) : a ∈ as := by
  unfold slimA at h
  simp only [Compiler.natSeqK_eq] at h
  exact List.mem_reverse.mp ((slimGo_sub _ _ _ _ a h).resolve_right List.not_mem_nil)

/-- **The atoms of a function its certificate's residuals need.** -/
noncomputable def resAtoms (fn : Fn) (H : HCert) : List Atom :=
  Compiler.natSeqK (resVals H.res 0) fun m ↦ slimA m (Res.topAtoms fn.body)

theorem resAtoms_sub {fn : Fn} {H : HCert} {a : Atom} (h : a ∈ resAtoms fn H) : a ∈ Res.topAtoms fn.body := by
  unfold resAtoms at h
  rw [Compiler.natSeqK_eq] at h
  exact slimA_sub h

/-- **Every residual of a heap certificate `H` of function `fn` of a family**, its cells `xc` powers of `g`. -/
noncomputable def resOkF (fn : Fn) (H : HCert) (xc : List ℕ) : Bool :=
  H.res.all (resFamG fn (resAtoms fn H) xc H.sig.gw)

/-- **Every residual of the function's heap certificate of a family.** -/
noncomputable def resOk (Cf : CFun) : Bool := resOkF Cf.fn Cf.H Cf.xc

/-- **The caller's cells of a function's ghost words**: a frame loop's (`cmK`: the entries, `limit`), a stream-cursor
loop's (`stK`: the stream), a ghost family specialization's (`mlK`: the entries table), none else. Ghost `j` of an
instance is the word at cell `ghostDs f [j]` of the frame its header names: at a call from another function its
caller's parameter `d - 2`, at a loop's tail call its own ghost `j`. -/
noncomputable def ghostDs (f : FnId) : List ℕ :=
  match FnReg.cmLoops.lookup f with
  | some p => p.2.2.2.2
  | none => match stLoops.lookup f with
    | some p => [p.1]
    | none => match FnReg.mlLoops.lookup f with
      | some _ => [2]
      | none => []

theorem ghostDs_cm {fn : Fn} {p : ℕ × ℕ × ℕ × ℕ × List ℕ} (h : cmK fn = some p) : ghostDs fn.id = p.2.2.2.2 := by
  simp only [cmK] at h
  simp [ghostDs, h]

theorem ghostDs_st {fn : Fn} {p : ℕ × ℕ × ℕ} (hc : cmK fn = none) (h : stK fn = some p) : ghostDs fn.id = [p.1] := by
  simp only [cmK, stK] at hc h
  simp [ghostDs, hc, h]

theorem ghostDs_ml {fn : Fn} {p : ℕ × ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)} (hc : cmK fn = none) (hs : stK fn = none)
    (h : mlK fn = some p) : ghostDs fn.id = [2] := by
  simp only [cmK, stK, mlK] at hc hs h
  simp [ghostDs, hc, hs, h]

theorem ghostDs_none {fn : Fn} (hc : cmK fn = none) (hs : stK fn = none) (hm : mlK fn = none) :
    ghostDs fn.id = [] := by
  simp only [cmK, stK, mlK] at hc hs hm
  simp [ghostDs, hc, hs, hm]

/-- **The ghost family's links** (`ml`): its caller's cells as its function's data says (`mlK`: the entries table
its one ghost slot, the bound its parameter `limit`); it names no ghost value. -/
noncomputable def mlGl (Cf : CFun) : Bool :=
  (mlK Cf.fn).any (fun p ↦ decide (Cf.gl = p.2.2.2.2.2)) && Nat.beq Cf.H.sig.ghosts 1 && ngB Cf.fn

/-- **A loop callee of `anyLink`'s links**: its caller's cell `2` its entries parameter, cell `5` its bound parameter
times `g` (`anyLink`'s), its caller's frame address its one ghost slot, after its parameters; it names no ghost
value. -/
noncomputable def alGl (Cf : CFun) : Bool :=
  Res.anyLink.fams.any (fun F ↦ Cf.fn.id == F.1 &&
    decide (Cf.gl = [(2, F.2.1, 0), (5, F.2.2, 1), (0, Cf.fn.params.length, 0)])) &&
    Nat.beq Cf.H.sig.ghosts 1 && ngB Cf.fn && Cf.H.sig.gw.isEmpty

/-- **Own parameter words as the ghost slots** (`HSig.gw`): ghost `j` the word at the `j`-th cell, one per ghost, over
values below `GB`, and the function naming no ghost value (`ngB`). -/
noncomputable def gwSlotsF (fn : Fn) (H : HCert) : Bool :=
  Nat.beq H.sig.ghosts H.sig.gw.length && decide (H.sig.gw.map (·.2) = List.range H.sig.gw.length) &&
    (H.sig.gw.all fun x ↦ x.1.bases.all fun b ↦ Nat.blt b.1 GB) && ngB fn

/-- `gwSlotsF` of a function's certificate. -/
noncomputable def gwSlots (Cf : CFun) : Bool := gwSlotsF Cf.fn Cf.H

/-- **An instance's ghost words, its own parameter words** (`gwSlotsF`): ghost `j` the reference's word at the `j`-th
cell's address at `σ` (`setG`), `GwR`. -/
theorem gwR_setGF {κ : ℕ} {img : MemoryImage κ} {fn : Fn} {H : HCert} {σ : Val} (h : gwSlotsF fn H = true) :
    GwR img H.sig (setG σ (H.sig.gw.map fun x ↦ (img.read (x.1.addrW (vw σ))).getD 0)) := by
  intro c j hc
  simp only [gwSlotsF, Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq, List.all_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨⟨hgh, hix⟩, hlt⟩, -⟩ := h
  obtain ⟨i, hi, hci⟩ := List.getElem_of_mem hc
  have hij : j = i := by
    have h1 := congrArg (·[i]?) hix
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi, hci, Option.map_some] at h1
    rw [List.getElem?_range hi] at h1
    exact Option.some.inj h1
  subst hij
  have haddr : c.addrW (vw (setG σ (H.sig.gw.map fun x ↦ (img.read (x.1.addrW (vw σ))).getD 0))) =
      c.addrW (vw σ) := by
    unfold CCell.addrW
    rw [valW_congr fun b hb ↦ ?_]
    exact setG_eq (show (V.n b.1).idx < GB from hlt (c, j) hc b hb)
  rw [haddr]
  have hO := ownG_setG (G := H.sig) (σ := σ)
    (gw := H.sig.gw.map fun x ↦ (img.read (x.1.addrW (vw σ))).getD 0) (by rw [List.length_map, hgh])
  have hj : j < H.sig.ghosts := by rw [hgh]; exact hi
  have h2 := congrArg (·[j]?) hO
  simp only [ownG, List.getElem?_map, List.getElem?_range hj, Option.map_some, List.getElem?_eq_getElem hi,
    hci] at h2
  exact Option.some.inj h2

/-- **An instance's ghost words, its own parameter words** (`gwSlots`), as `gwR_setGF`. -/
theorem gwR_setG {κ : ℕ} {img : MemoryImage κ} {Cf : CFun} {σ : Val} (h : gwSlots Cf = true) :
    GwR img Cf.H.sig (setG σ (Cf.H.sig.gw.map fun x ↦ (img.read (x.1.addrW (vw σ))).getD 0)) :=
  gwR_setGF h

/-- **`glOk` of a function no ghost family names** (`cmK`, `stK`, `mlK` none): no linked cell, or `anyLink`'s, with
no ghost; or its own parameter words as its ghost slots (`gwSlots`); or a loop callee of `anyLink` (`alGl`). -/
noncomputable def glTail (Cf : CFun) : Bool :=
  ((Cf.gl.isEmpty || Res.anyLink.fams.any fun F ↦ Cf.fn.id == F.1 && decide (Cf.gl = [(2, F.2.1, 0), (5, F.2.2, 1)]))
    && Nat.beq Cf.H.sig.ghosts 0 && Cf.H.sig.gw.isEmpty) || (Cf.gl.isEmpty && gwSlots Cf) || alGl Cf

/-- **The caller's cells linked** (`CFun.gl`), of a family: none, or those of a callee of `anyLink` (a read of
its caller's entries table, `Fam/LinkDefs.lean`): the caller's cell `2` its entries parameter, cell `5` its bound
parameter times `g`, with no ghost slot, or for a loop the same and its caller's frame address its one ghost slot
(`alGl`); for a ghost family specialization its function's (`mlGl`); for a stream-cursor loop its caller's
stream and frame (`stGl`); for a frame loop over its caller's table its caller's entries, bound and frame (`cmGl`); or
none, the ghost slots own parameter words (`gwSlots`). -/
noncomputable def glOk0 (Cf : CFun) : Bool :=
  bif (cmK Cf.fn).isSome then cmGl Cf && Cf.H.sig.gw.isEmpty else
  bif (stK Cf.fn).isSome then stGl Cf && Cf.H.sig.gw.isEmpty else
  bif (mlK Cf.fn).isSome then mlGl Cf && Cf.H.sig.gw.isEmpty else glTail Cf

/-- **Ghost words that are values of the body** (`vgK`): a ghost slot a listed value, each below `GB`, no linked
cell, the function naming no ghost value (`ngB`), of no other ghost family. -/
noncomputable def vgGl (Cf : CFun) : Bool :=
  (vgK Cf.fn).any (fun vs ↦ Nat.beq Cf.H.sig.ghosts vs.length && vs.all (Nat.blt · GB)) && Cf.gl.isEmpty &&
    ngB Cf.fn && (mlK Cf.fn).isNone && (stK Cf.fn).isNone && (cmK Cf.fn).isNone

/-- **The ghost slots and linked cells of a family**: those of a function whose ghost words are values of its body
(`vgGl`), else `glOk0`'s. -/
noncomputable def glOk (Cf : CFun) : Bool :=
  bif (vgK Cf.fn).isSome then vgGl Cf && Cf.H.sig.gw.isEmpty else glOk0 Cf

end

end LeanVM.Guest.CoreMode
