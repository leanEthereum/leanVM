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
residual of its family (`vgSub`) says a cell is in a run that, with each ghost named by its value, starts at that cell,
or that a run is in the run that, with each ghost named by its value, is that run: true whatever the valuation. Or,
with each ghost named by its value, it is a ghost-free residual of the function's own family (`vgOwn`): true where that
family is (`vgSub_holds`). -/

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

/-- An index, each ghost named by the body value it is. -/
def vgI (vs : List ℕ) : CIdx → CIdx
  | .num n => .num n
  | .val b => .val (vgV vs b)
  | .mono c => .mono (vgC vs c)

/-- A run, each ghost named by the body value it is. -/
def vgR (vs : List ℕ) (r : CRun) : CRun := ⟨vgC vs r.base, r.stride, vgI vs r.lo, vgI vs r.hi⟩

/-- **A run in the same run over ghosts**, the ghosts the body values `vs`: `r`, each ghost named by its value, is
`q`. -/
def vgRunOk (vs : List ℕ) (q r : CRun) : Bool := (vgR vs r).eqK q

/-- A residual of the family, at the ghosts' values `vs`. -/
def vgRes (vs : List ℕ) : CRes → Bool
  | .sub c r => vgSubOk vs [] c r
  | .subR q r => vgRunOk vs q r
  | .under g (.sub c r) => vgSubOk vs g c r
  | .under _ (.subR q r) => vgRunOk vs q r
  | _ => false

/-- **A residual, each ghost named by the body value it is**; the conditions of an `under` are kept. -/
def vgRn (vs : List ℕ) : CRes → CRes
  | .lt a b => .lt (vgI vs a) (vgI vs b)
  | .nz v => .nz v
  | .sub c r => .sub (vgC vs c) (vgR vs r)
  | .subR q r => .subR (vgR vs q) (vgR vs r)
  | .under g r => .under g (vgRn vs r)
  | .subP c cs => .subP (vgC vs c) (cs.map (vgC vs))

/-- **A residual over ghosts that the function's own family proves of the body values** `vs`: with each ghost named
by its value, a ghost-free residual of its own family (`ownFam`). -/
noncomputable def vgOwn (fn : Fn) (vs : List ℕ) (r : CRes) : Bool :=
  ownFam fn (vgRn vs r) && (vgRn vs r).vals.all (Nat.blt · GB)

/-- **A residual of the family of ghost words that are body values** (`vgK`). -/
noncomputable def vgSub (fn : Fn) (r : CRes) : Bool := (vgK fn).any fun vs ↦ vgRes vs r || vgOwn fn vs r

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

theorem vgI_valW {vs : List ℕ} {σ : Val} (hg : ∀ j v, vs[j]? = some v → σ (V.n (GB + j)) = σ (V.n v)) :
    ∀ i : CIdx, (idxC (vgI vs i)).valW (vw σ) = (idxC i).valW (vw σ)
  | .num _ => rfl
  | .val b => by
    show (baseC (vgV vs b)).valW (vw σ) = (baseC b).valW (vw σ)
    rw [valW_baseC, valW_baseC, vgV_w hg]
  | .mono c => vgC_valW hg c

/-- A run's cells are those of the run with each ghost named by its value. -/
theorem vgR_set {vs : List ℕ} {σ : Val} (hg : ∀ j v, vs[j]? = some v → σ (V.n (GB + j)) = σ (V.n v)) (r : CRun)
    {x : K} : (vgR vs r).Set (vw σ) x ↔ r.Set (vw σ) x :=
  runSet_congr (vgC_valW hg r.base) (vgI_valW hg r.lo) (vgI_valW hg r.hi)

theorem vgRunOk_holds {vs : List ℕ} {σ : Val} (hg : ∀ j v, vs[j]? = some v → σ (V.n (GB + j)) = σ (V.n v))
    {q r : CRun} (h : vgRunOk vs q r = true) : ∀ x, q.Set (vw σ) x → r.Set (vw σ) x := by
  rw [vgRunOk, CRun.eqK_iff] at h
  subst h
  exact fun x hx ↦ (vgR_set hg r).mp hx

theorem vgRes_holds {vs : List ℕ} {σ : Val} (hg : ∀ j v, vs[j]? = some v → σ (V.n (GB + j)) = σ (V.n v)) :
    ∀ x, vgRes vs x = true → x.Holds σ := by
  intro x hx
  cases x with
  | sub c r => exact vgSubOk_holds hg hx fun _ h ↦ by cases h
  | subR q r => exact vgRunOk_holds hg hx
  | under g r =>
    cases r with
    | sub c r => exact fun hc ↦ vgSubOk_holds hg hx hc
    | subR q r => exact fun _ ↦ vgRunOk_holds hg hx
    | _ => simp [vgRes] at hx
  | _ => simp [vgRes] at hx

theorem vgC_addrW {vs : List ℕ} {σ : Val} (hg : ∀ j v, vs[j]? = some v → σ (V.n (GB + j)) = σ (V.n v)) (c : CCell) :
    (vgC vs c).addrW (vw σ) = c.addrW (vw σ) := by
  unfold CCell.addrW
  rw [vgC_valW hg]

/-- A residual holds where the residual with each ghost named by its value does. -/
theorem vgRn_holds {vs : List ℕ} {σ : Val} (hg : ∀ j v, vs[j]? = some v → σ (V.n (GB + j)) = σ (V.n v)) :
    ∀ r : CRes, (vgRn vs r).Holds σ ↔ r.Holds σ
  | .lt a b => by
    show LtF (vw σ) (idxC (vgI vs a)) (idxC (vgI vs b)) ↔ LtF (vw σ) (idxC a) (idxC b)
    unfold LtF
    rw [vgI_valW hg a, vgI_valW hg b]
  | .nz _ => Iff.rfl
  | .sub c r => by
    show (vgR vs r).Set (vw σ) ((vgC vs c).addrW (vw σ)) ↔ r.Set (vw σ) (c.addrW (vw σ))
    rw [vgC_addrW hg]
    exact vgR_set hg r
  | .subR q r => forall_congr' fun _ ↦ imp_congr (vgR_set hg q) (vgR_set hg r)
  | .under _ r => imp_congr Iff.rfl (vgRn_holds hg r)
  | .subP c cs => by
    show (∃ c' ∈ cs.map (vgC vs), (vgC vs c).addrW (vw σ) = c'.addrW (vw σ)) ↔
      ∃ c' ∈ cs, c.addrW (vw σ) = c'.addrW (vw σ)
    rw [vgC_addrW hg]
    constructor
    · rintro ⟨_, hm, h⟩
      obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hm
      exact ⟨c', hc', by rwa [vgC_addrW hg] at h⟩
    · rintro ⟨c', hc', h⟩
      exact ⟨vgC vs c', List.mem_map.mpr ⟨c', hc', rfl⟩, by rwa [vgC_addrW hg]⟩

/-- **A residual of the family holds** at a valuation `σ` whose ghost words are the listed body values, and which
agrees below `GB` with one, `σ₀`, where the function's own family holds. -/
theorem vgSub_holds {fn : Fn} {σ σ₀ : Val} (hown : ∀ x, ownFam fn x = true → x.Holds σ₀)
    (hag : ∀ m < GB, σ (V.n m) = σ₀ (V.n m))
    (hg : ∀ vs, vgK fn = some vs → ∀ j v, vs[j]? = some v → σ (V.n (GB + j)) = σ (V.n v)) :
    ∀ x, vgSub fn x = true → x.Holds σ := by
  intro x hx
  unfold vgSub at hx
  cases hk : vgK fn with
  | none => rw [hk] at hx; cases hx
  | some vs =>
    rw [hk, Option.any_some, Bool.or_eq_true] at hx
    rcases hx with hx | hx
    · exact vgRes_holds (hg vs hk) x hx
    · simp only [vgOwn, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hx
      exact (vgRn_holds (hg vs hk) x).mp
        ((CRes.holds_congr fun m hm ↦ hag m (hx.2 m hm)).mpr (hown _ hx.1))

theorem vgSub_none {fn : Fn} (h : vgK fn = none) (x : CRes) : vgSub fn x = false := by
  simp [vgSub, h]

/-- **The family of a function with a linked stream in sight**, its own or a callee's (`FnReg.lkFams` under its
name). -/
noncomputable def lkFam (fn : Fn) : Option (Fn → ℕ → CRes → Bool) := FnReg.lkFams.lookup fn.id

/-- **A residual of a linked stream's family** (`lk`), of a function with a linked stream (`lkK`), its ghost the value
`GB + n`, after its `n` own parameter words. -/
noncomputable def lkSub (fn : Fn) (n : ℕ) (r : CRes) : Bool :=
  (lkK fn).isSome && (lkFam fn).any fun p ↦ p fn (GB + n) r

theorem lkSub_none {fn : Fn} (h : lkK fn = none) (n : ℕ) (r : CRes) : lkSub fn n r = false := by
  simp [lkSub, h]

/-- **A residual of a family**, ghost-free (`resFam`, `resQ`, `rcPts`, `rcTab`, the function's own `ownFam`, its values
below `GB`), or of a ghost family (`ml`, `st`, `cm`, the function's own over its own parameter words `gwFam`, its
ghosts values of its body `vgSub`, its linked stream's `lkSub`). -/
noncomputable def resFamG (fn : Fn) (xc : List ℕ) (gw : List (CCell × ℕ)) (r : CRes) : Bool :=
  ((resFam fn xc r || resQ fn r || rcPts fn r || rcTab fn r || ownFam fn r) && r.vals.all (Nat.blt · GB)) ||
    mlSub fn r || stSub fn r || cmSub fn r || gwFam fn gw r || vgSub fn r || lkSub fn gw.length r

/-- **Every residual of the function's heap certificate of a family.** -/
noncomputable def resOk (Cf : CFun) : Bool := Cf.H.res.all (resFamG Cf.fn Cf.xc Cf.H.sig.gw)

/-- **The ghost family's links** (`ml`): its caller's cells as its function's data says (`mlK`: the entries table
its one ghost slot, the bound its parameter `limit`); it names no ghost value. -/
noncomputable def mlGl (Cf : CFun) : Bool :=
  (mlK Cf.fn).any (fun p ↦ decide (Cf.gl = p.2.2.2.2.2.2)) && Nat.beq Cf.H.sig.ghosts 1 && ngB Cf.fn

/-- **A loop callee of one of `anyLinks`' links**: its caller's cell `2` its entries parameter, cell `5` its bound
parameter times `g` (the link's), its caller's frame address its one ghost slot, after its parameters; it names no
ghost value. -/
noncomputable def alGl (Cf : CFun) : Bool :=
  Res.linkFam Res.anyLinks Cf.fn
      (fun F ↦ decide (Cf.gl = [(2, F.2.1, 0), (5, F.2.2, 1), (0, Cf.fn.params.length, 0)])) &&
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

/-- **`glOk` of a function no ghost family names** (`cmK`, `stK`, `mlK` none): no linked cell, or a link's of
`anyLinks`, with no ghost; or its own parameter words as its ghost slots (`gwSlots`); or a loop callee of one of
`anyLinks` (`alGl`). -/
noncomputable def glTail (Cf : CFun) : Bool :=
  ((Cf.gl.isEmpty ||
      Res.linkFam Res.anyLinks Cf.fn fun F ↦ decide (Cf.gl = [(2, F.2.1, 0), (5, F.2.2, 1)]))
    && Nat.beq Cf.H.sig.ghosts 0 && Cf.H.sig.gw.isEmpty) || (Cf.gl.isEmpty && gwSlots Cf) || alGl Cf

/-- **The caller's cells linked** (`CFun.gl`), of a family: none, or those of a callee of one of `anyLinks` (a read of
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

/-- **The ghost slots and linked cells of a family**, but a linked stream's: those of a function whose ghost words
are values of its body (`vgGl`), else `glOk0`'s. -/
noncomputable def glOk1 (Cf : CFun) : Bool :=
  bif (vgK Cf.fn).isSome then vgGl Cf && Cf.H.sig.gw.isEmpty else glOk0 Cf

/-- **A linked stream's ghost** (`lkK`): no linked cell; one ghost slot after the own parameter words', which are
ghost slots as `gwSlots` asks; the runs exempt at entry that may be a linked stream's (`lkB`) are its run `[0, L)`,
which the heap signature's preconditions have; its family registered (`lkFam`); the function names no ghost value
(`ngB`) and is of no other ghost family. -/
noncomputable def lkGl (Cf : CFun) : Bool :=
  (lkK Cf.fn).any (fun L ↦ Nat.blt L capE &&
      (Cf.xpre.all fun q ↦ !lkB Cf q || q.eqK (lkRun (Cf.fn.params.length + Cf.H.sig.gw.length) L)) &&
      Cf.H.sig.preR.any (lkRun (Cf.fn.params.length + Cf.H.sig.gw.length) L).eqK) &&
    Cf.gl.isEmpty && Nat.beq Cf.H.sig.ghosts (Cf.H.sig.gw.length + 1) &&
    decide (Cf.H.sig.gw.map (·.2) = List.range Cf.H.sig.gw.length) &&
    (Cf.H.sig.gw.all fun x ↦ x.1.bases.all fun b ↦ Nat.blt b.1 GB) && ngB Cf.fn && (lkFam Cf.fn).isSome &&
    (vgK Cf.fn).isNone && (cmK Cf.fn).isNone && (stK Cf.fn).isNone && (mlK Cf.fn).isNone

theorem lkGl_ngB {Cf : CFun} (h : lkGl Cf = true) : ngB Cf.fn = true := by
  simp only [lkGl, Bool.and_eq_true] at h
  exact h.1.1.1.1.1.2

/-- **The ghost slots and linked cells of a family**: a linked stream's (`lkGl`), else `glOk1`'s. -/
noncomputable def glOk (Cf : CFun) : Bool :=
  bif (lkK Cf.fn).isSome then lkGl Cf else glOk1 Cf

/-- **An instance's ghost words, its own parameter words then the words `tl`**: ghost `j` the reference's word at the
`j`-th cell's address at `σ`, `GwR` (`gwR_setG`, with more ghosts after them). -/
theorem gwR_setG_app {κ : ℕ} {img : MemoryImage κ} {Cf : CFun} {σ : Val} {tl : List E}
    (hgh : Cf.H.sig.ghosts = Cf.H.sig.gw.length + tl.length)
    (hix : Cf.H.sig.gw.map (·.2) = List.range Cf.H.sig.gw.length)
    (hlt : ∀ x ∈ Cf.H.sig.gw, ∀ b ∈ x.1.bases, b.1 < GB) :
    GwR img Cf.H.sig (setG σ ((Cf.H.sig.gw.map fun x ↦ (img.read (x.1.addrW (vw σ))).getD 0) ++ tl)) := by
  intro c j hc
  obtain ⟨i, hi, hci⟩ := List.getElem_of_mem hc
  have hij : j = i := by
    have h1 := congrArg (·[i]?) hix
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi, hci, Option.map_some] at h1
    rw [List.getElem?_range hi] at h1
    exact Option.some.inj h1
  subst hij
  have haddr : c.addrW (vw (setG σ ((Cf.H.sig.gw.map fun x ↦ (img.read (x.1.addrW (vw σ))).getD 0) ++ tl))) =
      c.addrW (vw σ) := by
    unfold CCell.addrW
    rw [valW_congr fun b hb ↦ ?_]
    exact setG_eq (show (V.n b.1).idx < GB from hlt (c, j) hc b hb)
  rw [haddr]
  have hO := ownG_setG (G := Cf.H.sig) (σ := σ)
    (gw := (Cf.H.sig.gw.map fun x ↦ (img.read (x.1.addrW (vw σ))).getD 0) ++ tl)
    (by rw [List.length_append, List.length_map, hgh])
  have hj : j < Cf.H.sig.ghosts := by rw [hgh]; omega
  have h2 := congrArg (·[j]?) hO
  simp only [ownG, List.getElem?_map, List.getElem?_range hj, Option.map_some,
    List.getElem?_append_left (show j < (Cf.H.sig.gw.map fun x ↦ (img.read (x.1.addrW (vw σ))).getD 0).length by
      rw [List.length_map]; exact hi), List.getElem?_eq_getElem hi, hci] at h2
  exact Option.some.inj h2

end

end LeanVM.Guest.CoreMode
