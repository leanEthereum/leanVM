/-
  LeanVM.Guest.CoreMode.CoreResG

  A heap certificate's residuals of families: the generic families' (`CoreRes.lean`), and each function's own
  (`FnReg.fams`, `FnReg.gwFams`).
-/

module

public import LeanVM.Guest.CoreMode.CoreRes
public import LeanVM.Guest.CoreMode.Gen.FnFams
meta import LeanVM.Guest.CoreRef
public import LeanVM.Guest.CoreMode.Gen.AnyLink
import LeanVM.Guest.CoreMode.HeapCRun

namespace LeanVM.Guest.CoreMode

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core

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
noncomputable def resFamG (fn : Fn) (xc : List ℕ) (gw : List (CCell × ℕ)) (r : CRes) : Bool :=
  ((resFam fn xc r || resQ fn r || rcPts fn r || rcTab fn r || ownFam fn r) && r.vals.all (Nat.blt · GB)) ||
    mlSub fn r || stSub fn r || cmSub fn r || gwFam fn gw r || vgSub fn r

/-- **Every residual of the function's heap certificate of a family.** -/
noncomputable def resOk (Cf : CFun) : Bool := Cf.H.res.all (resFamG Cf.fn Cf.xc Cf.H.sig.gw)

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
noncomputable def gwSlots (Cf : CFun) : Bool :=
  Nat.beq Cf.H.sig.ghosts Cf.H.sig.gw.length && decide (Cf.H.sig.gw.map (·.2) = List.range Cf.H.sig.gw.length) &&
    (Cf.H.sig.gw.all fun x ↦ x.1.bases.all fun b ↦ Nat.blt b.1 GB) && ngB Cf.fn

/-- **An instance's ghost words, its own parameter words** (`gwSlots`): ghost `j` the reference's word at the `j`-th
cell's address at `σ` (`setG`), `GwR`. -/
theorem gwR_setG {κ : ℕ} {img : MemoryImage κ} {Cf : CFun} {σ : Val} (h : gwSlots Cf = true) :
    GwR img Cf.H.sig (setG σ (Cf.H.sig.gw.map fun x ↦ (img.read (x.1.addrW (vw σ))).getD 0)) := by
  intro c j hc
  simp only [gwSlots, Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq, List.all_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨⟨hgh, hix⟩, hlt⟩, -⟩ := h
  obtain ⟨i, hi, hci⟩ := List.getElem_of_mem hc
  have hij : j = i := by
    have h1 := congrArg (·[i]?) hix
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi, hci, Option.map_some] at h1
    rw [List.getElem?_range hi] at h1
    exact Option.some.inj h1
  subst hij
  have haddr : c.addrW (vw (setG σ (Cf.H.sig.gw.map fun x ↦ (img.read (x.1.addrW (vw σ))).getD 0))) =
      c.addrW (vw σ) := by
    unfold CCell.addrW
    rw [valW_congr fun b hb ↦ ?_]
    exact setG_eq (show (V.n b.1).idx < GB from hlt (c, j) hc b hb)
  rw [haddr]
  have hO := ownG_setG (G := Cf.H.sig) (σ := σ)
    (gw := Cf.H.sig.gw.map fun x ↦ (img.read (x.1.addrW (vw σ))).getD 0) (by rw [List.length_map, hgh])
  have hj : j < Cf.H.sig.ghosts := by rw [hgh]; exact hi
  have h2 := congrArg (·[j]?) hO
  simp only [ownG, List.getElem?_map, List.getElem?_range hj, Option.map_some, List.getElem?_eq_getElem hi,
    hci] at h2
  exact Option.some.inj h2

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

/-- **Words at cells** (`HCert.ders`) only where the honest valuation sets them after the instance's (`setD`): a
function of no ghost family, no ghost slot and no own parameter word, naming no value from `DB` on (`ngBB`), its
residuals naming none. -/
noncomputable def derGl (Cf : CFun) : Bool :=
  Cf.H.ders.isEmpty || ((vgK Cf.fn).isNone && (cmK Cf.fn).isNone && (stK Cf.fn).isNone && (mlK Cf.fn).isNone &&
    Nat.beq Cf.H.sig.ghosts 0 && Cf.H.sig.gw.isEmpty && (FnReg.semFns.lookup Cf.fn.id).isNone &&
    ngBB DB Cf.fn && (Cf.H.res.all fun x ↦ x.vals.all (Nat.blt · DB)) &&
    Cf.H.ders.all fun c ↦ c.bases.all fun b ↦ Nat.blt b.1 DB)

/-- **A valuation with words at cells**: the values `V.n (DB + k)`, `k < n`, hold `w k`. -/
def setD (σ : Val) (w : ℕ → E) (n : ℕ) : Val := fun v ↦
  if v.path = [] ∧ v.tag = 0 ∧ DB ≤ v.idx ∧ v.idx < DB + n then w (v.idx - DB) else σ v

theorem setD_eq {σ : Val} {w : ℕ → E} {n : ℕ} {v : V} (h : v.idx < DB) : setD σ w n v = σ v := by
  unfold setD
  split_ifs with h'
  · omega
  · rfl

theorem setD_der {σ : Val} {w : ℕ → E} {n k : ℕ} (h : k < n) : setD σ w n (V.n (DB + k)) = w k := by
  unfold setD
  split_ifs with h'
  · exact congrArg w (Nat.add_sub_cancel_left (n := DB) (m := k))
  · exact absurd ⟨rfl, rfl, Nat.le_add_right DB k, Nat.add_lt_add_left h DB⟩ h'

/-- **An honest valuation with its words at cells** (`HonF.der`): from one with all else, the words at the cells
`HCert.ders` set after it (`setD`), where `derGl` allows them. -/
theorem honF_setD {κ : ℕ} {img : MemoryImage κ} {Cf : CFun} {fp : ℕ} {σ : Val} (hdg : derGl Cf = true)
    (hpN : Cf.fn.params = (List.range Cf.fn.params.length).map V.n) (hB : HonB img Cf fp σ)
    (hres : ExpW img Cf.xc fp → ResF Cf.H σ) (hgl : GlF img Cf.gl fp (Cf.fn.params.map σ ++ ownG Cf.H.sig σ))
    (hgw : GwR img Cf.H.sig σ) (hsem : SemF Cf img.read σ)
    (hsemN : (FnReg.semFns.lookup Cf.fn.id).isNone = true → ∀ σ', SemF Cf img.read σ') :
    ∃ σ', HonF img Cf fp σ' := by
  cases hd : Cf.H.ders with
  | nil =>
    exact ⟨σ,
      { toHonB := hB, res := hres, gl := hgl, gw := hgw, derw := fun k c hc ↦ (by rw [hd] at hc; cases hc)
        sem := hsem }⟩
  | cons c0 cs =>
    have hne : Cf.H.ders.isEmpty = false := by rw [hd]; rfl
    simp only [derGl, hne, Bool.false_or, Bool.and_eq_true, Option.isNone_iff_eq_none, Nat.beq_eq,
      List.isEmpty_iff, List.all_eq_true, Nat.blt_eq] at hdg
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, hgh⟩, hgw0⟩, hsf⟩, hng⟩, hrv⟩, hdb⟩ := hdg
    set w : ℕ → E := fun k ↦ ((Cf.H.ders[k]?).map fun c ↦ (img.read (c.addrW (vw σ))).getD 0).getD 0 with hw
    have hag : ∀ v : V, v.idx < DB → setD σ w Cf.H.ders.length v = σ v := fun v hv ↦ setD_eq hv
    have hown : ownG Cf.H.sig (setD σ w Cf.H.ders.length) = ownG Cf.H.sig σ := by simp [ownG, hgh]
    have hpar : Cf.fn.params.map (setD σ w Cf.H.ders.length) = Cf.fn.params.map σ := by
      have hl := (ngBB_spec hng).1.1
      rw [hpN, List.map_map, List.map_map]
      refine List.map_congr_left fun k hk ↦ ?_
      exact hag _ (by show k < DB; have := List.mem_range.mp hk; omega)
    refine ⟨setD σ w Cf.H.ders.length,
      { toHonB := honB_agree hB hng hag
        res := fun hx x hx' ↦ ?_
        gl := by rw [hpar, hown]; exact hgl
        gw := fun c j hc ↦ by rw [hgw0] at hc; cases hc
        derw := fun k c hc ↦ ?_
        sem := hsemN (by rw [hsf]; rfl) _ }⟩
    · exact (CRes.holds_congr fun m hm ↦ hag (V.n m) (hrv x hx' m hm)).mpr (hres hx x hx')
    · have hk : k < Cf.H.ders.length := (List.getElem?_eq_some_iff.mp hc).1
      have hc' : c ∈ Cf.H.ders := List.mem_of_getElem? hc
      have hcv : c.addrW (vw (setD σ w Cf.H.ders.length)) = c.addrW (vw σ) := by
        unfold CCell.addrW
        exact congrArg (fun x : E ↦ x.limb 0) (valW_congr (w' := vw σ) fun b hb ↦ hag (V.n b.1) (hdb c hc' b hb))
      rw [hcv]
      show setD σ w Cf.H.ders.length (V.n (DB + k)) = _
      rw [setD_der hk, hw]
      simp [hc]

/-- **The ghost slots and linked cells of a family**: those of a function whose ghost words are values of its body
(`vgGl`), else `glOk0`'s. -/
noncomputable def glOk (Cf : CFun) : Bool :=
  (bif (vgK Cf.fn).isSome then vgGl Cf && Cf.H.sig.gw.isEmpty else glOk0 Cf) && derGl Cf

end

end LeanVM.Guest.CoreMode
