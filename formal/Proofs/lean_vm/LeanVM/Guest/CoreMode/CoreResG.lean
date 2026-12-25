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

/-- **The family of a function with a passed stream** (`FnReg.lkFams` under its name). -/
noncomputable def lkFam (fn : Fn) : Option (Fn → ℕ → CRes → Bool) := FnReg.lkFams.lookup fn.id

/-- **A residual of a passed stream's family** (`lk`), of a function with a passed stream (`lkK`), its ghost the value
`GB + n`, after its `n` own parameter words. -/
noncomputable def lkSub (fn : Fn) (n : ℕ) (r : CRes) : Bool :=
  (lkK fn).isSome && (lkFam fn).any fun p ↦ p fn (GB + n) r

theorem lkSub_none {fn : Fn} (h : lkK fn = none) (n : ℕ) (r : CRes) : lkSub fn n r = false := by
  simp [lkSub, h]

/-- **A residual of a family**, ghost-free (`resFam`, `resQ`, `rcPts`, `rcTab`, the function's own `ownFam`, its values
below `GB`), or of a ghost family (`ml`, `st`, `cm`, the function's own over its own parameter words `gwFam`, its
ghosts values of its body `vgSub`, its passed stream's `lkSub`). -/
noncomputable def resFamG (fn : Fn) (as : List Atom) (xc : List ℕ) (gw : List (CCell × ℕ)) (r : CRes) : Bool :=
  ((resFam fn as xc r || resQ fn as r || rcPts as r || rcTab as r || ownFam fn r) && r.vals.all (Nat.blt · GB)) ||
    mlSub fn r || stSub fn r || cmSub fn r || gwFam fn gw r || vgSub fn r || lkSub fn gw.length r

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

/-- **The residuals `[a, a + c)` of `H` of a family**: `resOkF` on a run of the residuals. A certificate of many
residuals has its check decided a run at a time (`resOkF_of_runs`), each run its own kernel evaluation, whose memory
grows with the residuals it meets. -/
noncomputable def resRunB (fn : Fn) (H : HCert) (xc : List ℕ) (a c : ℕ) : Bool :=
  ((H.res.drop a).take c).all (resFamG fn (resAtoms fn H) xc H.sig.gw)

/-- **`resOkF` from its runs** `[c * i, c * i + c)`, `i < n`, which cover the residuals. -/
theorem resOkF_of_runs {fn : Fn} {H : HCert} {xc : List ℕ} (c n : ℕ) (hn : Nat.ble H.res.length (c * n) = true)
    (h : ∀ i < n, resRunB fn H xc (c * i) c = true) : resOkF fn H xc = true := by
  unfold resOkF
  rw [List.all_eq_true]
  intro r hr
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hr
  have hle : H.res.length ≤ c * n := Nat.le_of_ble_eq_true hn
  have hc : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · rw [h0, Nat.zero_mul] at hle
      omega
    · exact h0
  have h1 : c * (j / c) ≤ j := Nat.mul_div_le j c
  have h2 : j < c * (j / c) + c := by
    have := Nat.lt_mul_div_succ j hc
    rwa [Nat.mul_succ] at this
  have hrun := h (j / c) (Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le hj hle))
  unfold resRunB at hrun
  rw [List.all_eq_true] at hrun
  apply hrun
  refine List.mem_iff_getElem.mpr ⟨j - c * (j / c), ?_, ?_⟩
  · rw [List.length_take, List.length_drop]
    omega
  · rw [List.getElem_take, List.getElem_drop]
    congr 1
    omega

/-- **The caller's cells of a function's ghost words**: a frame loop's (`cmK`: the entries, `limit`), a stream-cursor
loop's (`stK`: the stream), a ghost family specialization's (`mlK`: the entries table), none else. Ghost `j` of an
instance is the word at cell `ghostDs f [j]` of the frame its header names: at a call from another function its
caller's parameter `d - 2`, at a loop's tail call its own ghost `j`. -/
noncomputable def ghostDs (f : FnId) : List ℕ :=
  match FnReg.cmLoops.lookup f with
  | some p => p.2.2.2.2.2
  | none => match stLoops.lookup f with
    | some p => [p.1]
    | none => match FnReg.mlLoops.lookup f with
      | some _ => [2]
      | none => []

theorem ghostDs_cm {fn : Fn} {p : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ} (h : cmK fn = some p) :
    ghostDs fn.id = p.2.2.2.2.2 := by
  simp only [cmK] at h
  simp [ghostDs, h]

theorem ghostDs_st {fn : Fn} {p : ℕ × ℕ × ℕ} (hc : cmK fn = none) (h : stK fn = some p) : ghostDs fn.id = [p.1] := by
  simp only [cmK, stK] at hc h
  simp [ghostDs, hc, h]

theorem ghostDs_ml {fn : Fn} {p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)} (hc : cmK fn = none)
    (hs : stK fn = none) (h : mlK fn = some p) : ghostDs fn.id = [2] := by
  simp only [cmK, stK, mlK] at hc hs h
  simp [ghostDs, hc, hs, h]

theorem ghostDs_none {fn : Fn} (hc : cmK fn = none) (hs : stK fn = none) (hm : mlK fn = none) :
    ghostDs fn.id = [] := by
  simp only [cmK, stK, mlK] at hc hs hm
  simp [ghostDs, hc, hs, hm]

/-- **Own parameter words as the ghost slots** (`HSig.gw`): ghost `j` the word at the `j`-th cell, one per ghost, over
values below `GB`, and the function naming no ghost value (`ngB`). -/
noncomputable def gwSlotsF (fn : Fn) (H : HCert) : Bool :=
  Nat.beq H.sig.ghosts H.sig.gw.length && decide (H.sig.gw.map (·.2) = List.range H.sig.gw.length) &&
    (H.sig.gw.all fun x ↦ x.1.bases.all fun b ↦ Nat.blt b.1 GB) && ngB fn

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

/-- **A passed stream's ghost** (`lkK`): one ghost slot after the own parameter words', which are ghost slots as
`gwSlotsF` asks; its run's length below `2^62`; its family registered (`lkFam`); the function names no ghost value
(`ngB`) and is of no other ghost family. -/
noncomputable def lkSlotsF (fn : Fn) (H : HCert) : Bool :=
  (lkK fn).any (Nat.blt · capE) && Nat.beq H.sig.ghosts (H.sig.gw.length + 1) &&
    decide (H.sig.gw.map (·.2) = List.range H.sig.gw.length) &&
    (H.sig.gw.all fun x ↦ x.1.bases.all fun b ↦ Nat.blt b.1 GB) && ngB fn && (lkFam fn).isSome &&
    (cmK fn).isNone && (stK fn).isNone && (mlK fn).isNone

theorem lkSlotsF_spec {fn : Fn} {H : HCert} (h : lkSlotsF fn H = true) :
    H.sig.ghosts = H.sig.gw.length + 1 ∧ H.sig.gw.map (·.2) = List.range H.sig.gw.length ∧
      (∀ x ∈ H.sig.gw, ∀ b ∈ x.1.bases, b.1 < GB) ∧ ngB fn = true ∧ (lkFam fn).isSome = true ∧ cmK fn = none ∧
      stK fn = none ∧ mlK fn = none := by
  simp only [lkSlotsF, Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq, List.all_eq_true, Nat.blt_eq,
    Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, hgh⟩, hix⟩, hlt⟩, hng⟩, hfam⟩, hcm⟩, hst⟩, hml⟩ := h
  exact ⟨hgh, hix, hlt, hng, hfam, hcm, hst, hml⟩

/-- **An instance's ghost words, its own parameter words then the words `tl`**: ghost `j` the reference's word at the
`j`-th cell's address at `σ`, `GwR` (`gwR_setGF`, with more ghosts after them). -/
theorem gwR_setG_app {κ : ℕ} {img : MemoryImage κ} {H : HCert} {σ : Val} {tl : List E}
    (hgh : H.sig.ghosts = H.sig.gw.length + tl.length)
    (hix : H.sig.gw.map (·.2) = List.range H.sig.gw.length)
    (hlt : ∀ x ∈ H.sig.gw, ∀ b ∈ x.1.bases, b.1 < GB) :
    GwR img H.sig (setG σ ((H.sig.gw.map fun x ↦ (img.read (x.1.addrW (vw σ))).getD 0) ++ tl)) := by
  intro c j hc
  obtain ⟨i, hi, hci⟩ := List.getElem_of_mem hc
  have hij : j = i := by
    have h1 := congrArg (·[i]?) hix
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi, hci, Option.map_some] at h1
    rw [List.getElem?_range hi] at h1
    exact Option.some.inj h1
  subst hij
  have haddr : c.addrW (vw (setG σ ((H.sig.gw.map fun x ↦ (img.read (x.1.addrW (vw σ))).getD 0) ++ tl))) =
      c.addrW (vw σ) := by
    unfold CCell.addrW
    rw [valW_congr fun b hb ↦ ?_]
    exact setG_eq (show (V.n b.1).idx < GB from hlt (c, j) hc b hb)
  rw [haddr]
  have hO := ownG_setG (G := H.sig) (σ := σ)
    (gw := (H.sig.gw.map fun x ↦ (img.read (x.1.addrW (vw σ))).getD 0) ++ tl)
    (by rw [List.length_append, List.length_map, hgh])
  have hj : j < H.sig.ghosts := by rw [hgh]; omega
  have h2 := congrArg (·[j]?) hO
  simp only [ownG, List.getElem?_map, List.getElem?_range hj, Option.map_some,
    List.getElem?_append_left (show j < (H.sig.gw.map fun x ↦ (img.read (x.1.addrW (vw σ))).getD 0).length by
      rw [List.length_map]; exact hi), List.getElem?_eq_getElem hi, hci] at h2
  exact Option.some.inj h2

end

end LeanVM.Guest.CoreMode
