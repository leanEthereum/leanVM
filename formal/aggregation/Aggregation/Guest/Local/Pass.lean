/-
  Aggregation.Guest.Local.Pass

  What a function's passing local check gives its soundness proof, read off the whole function's
  check or off a large function's checks by ranges.
-/

module

public import Aggregation.Guest.Local.CodeSound
public import Aggregation.Guest.Local.RecAt

/-!
# A passing local check

`LocalPass D G f cf C` is what the soundness proof (`localOk_run`) reads of the local check of
function `f` (core IR `cf`, certificate `C`) against its certificate `D`: the layout, the code's
lanes (`LCert.LanesSpec`), the root block, the blocks' contexts (`ctxOk`: one block each, `CtxInj`), the blocks' deadlines (`extOk`), the cuts (`cutsOk`), the header, the cells
(`Cert.locs`'), the nodes, and every position's walk (`LCert.Walks`).
`LocalPass.of_ok` reads it off the whole check (`LocalOk`); `LocalPass.of_ranges` off a large
function's, its code checked by ranges (`codeRange`, `lanesSpec_of_ranges`) and its body by parts
(`partOk`, `walks_of_parts`). The trees' shapes (`shapeOk`) give the code tree's completeness and
the cells' reads.
-/

namespace LeanVM.Guest.Local

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Check

@[expose] public section

/-- Distinct blocks holding statements have distinct contexts. -/
def CtxInj (D : LCert) : Prop :=
  ∀ b b', b < D.lay.nb → b' < D.lay.nb → (D.lay.blk b).ctx = (D.lay.blk b').ctx → (D.lay.blk b).sa < (D.lay.blk b).se →
    b = b'

/-- **What a function's passing local check gives** its soundness proof. -/
structure LocalPass (D : LCert) (G : Glob) (f : CompiledFunction) (cf : Fn) (C : Cert) : Prop where
  lay : D.lay.ok = true
  lanes : D.LanesSpec f.code
  spine : ∀ o < D.lay.n, D.SpineAt o
  root : RootOk D (sizeL cf.body)
  ctx : D.ctxOk = true
  ext : D.extOk = true
  cuts : D.cutsOk C cf = true
  header : D.headerOk f cf C = true
  cells : ∀ v : V, D.cellAt v = C.locs.getD v.idx 0
  nodes : D.nodesOk C.facts = true
  sorted : D.CutsSorted
  walks : D.Walks G C cf.body ⟨sizeL cf.body, 0, 0⟩ 0 cf.body
  start : ∀ s c, AtL ⟨sizeL cf.body, 0, 0⟩ 0 cf.body 0 s c → D.EnterOk 0 ⟨sizeL cf.body, 0, 0⟩ 0 0 c

end

public section

variable {D : LCert} {G : Glob} {f : CompiledFunction} {cf : Fn} {C : Cert}

/-- What `ctxOk` checks of block `c` and the next: the next's first position after its, or `c`
holding no statement and the next's first position at or after its, the two sharing their branch,
parent and join when the next holds none either at the same position. -/
theorem ctxOk_at (h : D.ctxOk = true) {c : ℕ} (hc : c + 1 < D.lay.nb) :
    (D.lay.blk c).sa < (D.lay.blk (c + 1)).sa ∨ ((D.lay.blk c).sa = (D.lay.blk c).se ∧
      (D.lay.blk c).sa ≤ (D.lay.blk (c + 1)).sa ∧
      ((D.lay.blk c).sa = (D.lay.blk (c + 1)).sa → (D.lay.blk (c + 1)).sa = (D.lay.blk (c + 1)).se →
        (D.lay.blk c).br = (D.lay.blk (c + 1)).br ∧ (D.lay.blk c).par = (D.lay.blk (c + 1)).par ∧
          xJn (D.ext c) = xJn (D.ext (c + 1)))) := by
  have := Layout.allBelow_iff.mp h c (by omega)
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, Nat.ble_eq] at this
  rcases this with h1 | ⟨⟨h1, h2⟩, h3⟩
  · exact .inl h1
  · refine .inr ⟨h1, h2, fun e1 e2 ↦ ?_⟩
    rw [Layout.beq_t e1, Layout.beq_t e2, Bool.and_self, Bool.cond_true] at h3
    simp only [Bool.and_eq_true, Nat.beq_eq] at h3
    exact ⟨h3.1.1, h3.1.2, h3.2⟩

theorem sa_mono (h : D.ctxOk = true) : ∀ a d, a + d < D.lay.nb → (D.lay.blk a).sa ≤ (D.lay.blk (a + d)).sa
  | _, 0, _ => le_rfl
  | a, d + 1, hd => by
    have := sa_mono h a d (by omega)
    rcases ctxOk_at h (c := a + d) (by omega) with h1 | ⟨-, h1, -⟩ <;> rw [← Nat.add_assoc] <;> omega

/-- A block holding statements has its first position before every later block's. -/
theorem sa_lt (h : D.ctxOk = true) {b b' : ℕ} (hbb : b < b') (hb' : b' < D.lay.nb)
    (hs : (D.lay.blk b).sa < (D.lay.blk b).se) : (D.lay.blk b).sa < (D.lay.blk b').sa := by
  have h2 := sa_mono h (b + 1) (b' - (b + 1)) (by omega)
  rw [show b + 1 + (b' - (b + 1)) = b' by omega] at h2
  rcases ctxOk_at h (c := b) (by omega) with h1 | ⟨h1, -⟩ <;> omega

/-- **Blocks holding statements are named by their first position.** -/
theorem sa_inj (h : D.ctxOk = true) {b b' : ℕ} (hb : b < D.lay.nb) (hb' : b' < D.lay.nb)
    (he : (D.lay.blk b).sa = (D.lay.blk b').sa) (hs : (D.lay.blk b).sa < (D.lay.blk b).se)
    (hs' : (D.lay.blk b').sa < (D.lay.blk b').se) : b = b' := by
  rcases Nat.lt_trichotomy b b' with hlt | rfl | hlt
  · exact absurd he (Nat.ne_of_lt (sa_lt h hlt hb' hs))
  · rfl
  · exact absurd he.symm (Nat.ne_of_lt (sa_lt h hlt hb hs'))

theorem ctxOk_inj (h : D.ctxOk = true) : CtxInj D := by
  intro b b' hb hb' hc hs
  have ha := congrArg Ctx.a hc
  have he := congrArg Ctx.e hc
  simp only [Block.ctx] at ha he
  exact sa_inj h hb hb' ha hs (by omega)

/-- **Blocks of one first position holding no statement** share their branch, parent and join
with the next ones up to a block holding none: `ctxOk`'s neighbours, chained. -/
theorem ctx_share (h : D.ctxOk = true) : ∀ d b, b + d < D.lay.nb → (D.lay.blk b).sa = (D.lay.blk (b + d)).sa →
    (D.lay.blk (b + d)).sa = (D.lay.blk (b + d)).se →
    (D.lay.blk b).br = (D.lay.blk (b + d)).br ∧ (D.lay.blk b).par = (D.lay.blk (b + d)).par ∧
      xJn (D.ext b) = xJn (D.ext (b + d)) ∧ (D.lay.blk b).sa = (D.lay.blk b).se
  | 0, b, _, _, he => ⟨rfl, rfl, rfl, he⟩
  | d + 1, b, hd, hs, he => by
    have m1 := sa_mono h b d (by omega)
    have m2 := sa_mono h (b + d) 1 (by omega)
    rw [← Nat.add_assoc] at hs he ⊢
    rcases ctxOk_at h (c := b + d) (by omega) with h1 | ⟨h1, -, h3⟩
    · omega
    obtain ⟨e1, e2, e3⟩ := h3 (by omega) he
    obtain ⟨f1, f2, f3, f4⟩ := ctx_share h d b (by omega) (by omega) h1
    exact ⟨f1.trans e1, f2.trans e2, f3.trans e3, f4⟩

/-- **Blocks of one context** are one, or the first holds no statement and shares its parent and
join with the other. -/
theorem ctx_same (h : D.ctxOk = true) {b b' : ℕ} (hb : b < D.lay.nb) (hb' : b' < D.lay.nb)
    (hc : (D.lay.blk b).ctx = (D.lay.blk b').ctx) (hle : (D.lay.blk b).sa ≤ (D.lay.blk b).se) :
    b = b' ∨ ((D.lay.blk b).sa = (D.lay.blk b).se ∧ (D.lay.blk b).par = (D.lay.blk b').par ∧
      xJn (D.ext b) = xJn (D.ext b')) := by
  have ha := congrArg Ctx.a hc
  have he := congrArg Ctx.e hc
  simp only [Block.ctx] at ha he
  by_cases hne : (D.lay.blk b).sa < (D.lay.blk b).se
  · exact .inl (sa_inj h hb hb' ha hne (by omega))
  right
  rcases Nat.lt_or_ge b b' with hlt | hge
  · obtain ⟨-, h2, h3, -⟩ := ctx_share h (b' - b) b (by omega) (by rw [Nat.add_sub_cancel' hlt.le]; omega)
      (by rw [Nat.add_sub_cancel' hlt.le]; omega)
    rw [Nat.add_sub_cancel' hlt.le] at h2 h3
    exact ⟨by omega, h2, h3⟩
  · obtain ⟨-, h2, h3, -⟩ := ctx_share h (b - b') b' (by omega) (by rw [Nat.add_sub_cancel' hge]; omega)
      (by rw [Nat.add_sub_cancel' hge]; omega)
    rw [Nat.add_sub_cancel' hge] at h2 h3
    exact ⟨by omega, h2.symm, h3.symm⟩

theorem rootOk_spec {n : ℕ} (h : D.rootOk n = true) : RootOk D n := by
  simp only [LCert.rootOk, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨h0, he⟩, hb⟩, ha⟩ := h
  exact ⟨h0, by simp only [Block.ctx, he, hb, ha]⟩

/-- The trees' shapes: the code tree complete, the cells read off `Cert.locs` once checked. -/
theorem shapeOk_spec (h : D.shapeOk = true) :
    (∃ d, Packed.RTree.Complete d D.code ∧ D.hc = 2 ^ d / 2) ∧
      (D.cellsOk C = true → ∀ v : V, D.cellAt v = C.locs.getD v.idx 0) := by
  simp only [LCert.shapeOk, Bool.and_eq_true] at h
  exact ⟨Packed.RTree.treeOk_complete _ _ h.1.1.1.1, fun hc ↦ cellsOk_spec h.1.1.1.2 hc⟩

/-- **What `cutsFrom` accepts** from statement `k` at position `p`: a record per start, the starts
increasing, positive, from `k` on and statements of `ss`, each record at its start's position. -/
theorem cutsFrom_spec : ∀ (ss : List Stmt) (k p : ℕ) (ts : List ℕ) (ps : List (ℕ × ℕ)),
    LCert.cutsFrom ss k p ts ps = true → ps.length = ts.length ∧ ts.Pairwise (· < ·) ∧
      (∀ t ∈ ts, 0 < t ∧ k ≤ t ∧ t < k + ss.length) ∧
      ∀ j (hj : j < ps.length) (ht : j < ts.length), ps[j].1 = p + sizeL (ss.take (ts[j] - k))
  | [], k, p, ts, ps, h => by
    have h' : (ts.isEmpty && ps.isEmpty) = true := h
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h'
    obtain ⟨rfl, rfl⟩ := h'
    simp
  | s :: ss, k, p, ts, ps, h => by
    have shift : ∀ t, k + 1 ≤ t → p + size s + sizeL (ss.take (t - (k + 1))) = p + sizeL ((s :: ss).take (t - k)) := by
      intro t ht
      obtain ⟨u, hu⟩ : ∃ u, t - k = u + 1 := ⟨t - k - 1, by omega⟩
      rw [show t - (k + 1) = u by omega, hu, List.take_succ_cons, sizeL]
      omega
    have skip : LCert.cutsFrom ss (k + 1) (p + size s) ts ps = true →
        ps.length = ts.length ∧ ts.Pairwise (· < ·) ∧ (∀ t ∈ ts, 0 < t ∧ k ≤ t ∧ t < k + (s :: ss).length) ∧
          ∀ j (hj : j < ps.length) (ht : j < ts.length), ps[j].1 = p + sizeL ((s :: ss).take (ts[j] - k)) := by
      intro h'
      obtain ⟨h1, h2, h3, h4⟩ := cutsFrom_spec ss (k + 1) (p + size s) ts ps h'
      refine ⟨h1, h2, fun t ht ↦ ⟨(h3 t ht).1, by have := (h3 t ht).2.1; omega,
        by have := (h3 t ht).2.2; simp only [List.length_cons]; omega⟩, fun j hj ht ↦ ?_⟩
      rw [h4 j hj ht, shift _ (h3 _ (List.getElem_mem ht)).2.1]
    cases ts with
    | nil => exact skip h
    | cons t ts =>
      have h' : (bif Nat.beq t k then
          Nat.blt 0 k && List.rec (motive := fun _ ↦ Bool) false
            (fun r ps' _ ↦ Nat.beq r.1 p && LCert.cutsFrom ss (k + 1) (p + size s) ts ps') ps
        else LCert.cutsFrom ss (k + 1) (p + size s) (t :: ts) ps) = true := h
      by_cases htk : t = k
      · subst htk
        rw [Layout.beq_t rfl, Bool.cond_true, Bool.and_eq_true, Nat.blt_eq] at h'
        obtain ⟨h0, h'⟩ := h'
        cases ps with
        | nil => exact absurd h' Bool.false_ne_true
        | cons r ps =>
          have h'' : (Nat.beq r.1 p && LCert.cutsFrom ss (t + 1) (p + size s) ts ps) = true := h'
          rw [Bool.and_eq_true, Nat.beq_eq] at h''
          obtain ⟨hr, h''⟩ := h''
          obtain ⟨h1, h2, h3, h4⟩ := cutsFrom_spec ss (t + 1) (p + size s) ts ps h''
          refine ⟨by simp [h1], List.pairwise_cons.mpr ⟨fun u hu ↦ by have := (h3 u hu).2.1; omega, h2⟩,
            fun u hu ↦ ?_, fun j hj ht ↦ ?_⟩
          · rcases List.mem_cons.mp hu with rfl | hu
            · exact ⟨h0, le_rfl, by simp only [List.length_cons]; omega⟩
            · exact ⟨(h3 u hu).1, by have := (h3 u hu).2.1; omega,
                by have := (h3 u hu).2.2; simp only [List.length_cons]; omega⟩
          · cases j with
            | zero => simpa [sizeL] using hr
            | succ j =>
              simp only [List.getElem_cons_succ]
              rw [h4 j (by simpa using hj) (by simpa using ht),
                shift _ (h3 _ (List.getElem_mem (by simpa using ht))).2.1]
      · rw [Layout.beq_f htk, Bool.cond_false] at h'
        exact skip h'

/-- **The cuts `cutsOk` accepts**: a record per cut, their starts increasing from the body's
start (cut `0`) and statements of the body, each record at its start's position. -/
theorem cutsOk_spec {C : Cert} {cf : Fn} (h : D.cutsOk C cf = true) :
    D.cuts.length = C.cuts.length ∧ (∀ i < C.cuts.length, (C.cutAt i).start < (C.cutAt (i + 1)).start) ∧
      (∀ i < C.cuts.length, (C.cutAt (i + 1)).start < cf.body.length) ∧
      ∀ i (hi : i < D.cuts.length), D.cuts[i].1 = sizeL (cf.body.take (C.cutAt (i + 1)).start) := by
  obtain ⟨h1, h2, h3, h4⟩ := cutsFrom_spec cf.body 0 0 _ _ (Bool.and_eq_true _ _ ▸ h).1
  simp only [List.length_map] at h1
  have hat : ∀ i (hi : i < C.cuts.length), (C.cutAt (i + 1)).start = (C.cuts.map (·.start))[i]'(by simpa) := by
    intro i hi
    simp [Cert.cutAt, nth_eq hi]
  refine ⟨h1, fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rw [hat i hi]
    cases i with
    | zero => exact (h3 _ (List.getElem_mem _)).1
    | succ i =>
      rw [hat i (by omega)]
      exact List.pairwise_iff_getElem.mp h2 _ _ _ _ (by omega)
  · rw [hat i hi]
    have := (h3 _ (List.getElem_mem (by simpa using hi))).2.2
    omega
  · rw [h4 i hi (by simpa [h1] using hi), hat i (by omega)]
    simp

theorem sizeL_take_lt {l : List Stmt} {a b : ℕ} (hab : a < b) (hb : b ≤ l.length) :
    sizeL (l.take a) < sizeL (l.take b) := by
  rw [take_split l hab.le, sizeL_append]
  obtain ⟨u, us, hu⟩ : ∃ u us, (l.drop a).take (b - a) = u :: us := by
    cases h : (l.drop a).take (b - a) with
    | nil => simp only [List.take_eq_nil_iff, List.drop_eq_nil_iff] at h; omega
    | cons u us => exact ⟨u, us, rfl⟩
  rw [hu, sizeL]
  have := size_pos u
  omega

/-- **The cuts' offsets are in the code**, or `done` (a cut at a chained `match`). -/
theorem cuts_le_n {C : Cert} {cf : Fn} (h : D.cutsOk C cf = true) : ∀ r ∈ D.cuts, r.2 ≤ D.lay.n ∨ r.2 = done := by
  have := (Bool.and_eq_true _ _ ▸ h).2
  simp only [List.all_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq] at this
  exact this

/-- **The cuts' positions strictly increase.** -/
theorem cutsSorted_of {C : Cert} {cf : Fn} (h : D.cutsOk C cf = true) : D.CutsSorted := by
  obtain ⟨h1, h2, h3, h4⟩ := cutsOk_spec h
  refine List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ ?_
  rw [h4 i hi, h4 j hj]
  have mono : ∀ d, i + d < C.cuts.length → (C.cutAt (i + 1)).start + d ≤ (C.cutAt (i + 1 + d)).start := by
    intro d
    induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro hd
      have := ih (by omega)
      have := h2 (i + 1 + d) (by omega)
      rw [show i + 1 + (d + 1) = i + 1 + d + 1 by omega]
      omega
  have := mono (j - i) (by omega)
  rw [show i + 1 + (j - i) = j + 1 by omega] at this
  exact sizeL_take_lt (by omega) (h3 j (by omega)).le

/-- **The whole function's check.** -/
theorem LocalPass.of_ok (hY : D.lay.ok = true) (h : LocalOk D G f cf C = true) : LocalPass D G f cf C := by
  simp only [LocalOk, LCert.wholeOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs, hr⟩, hx⟩, he⟩, hu⟩, hh⟩, hv⟩, hn⟩, -⟩, -⟩, hc⟩, hp⟩, hb⟩ := h
  obtain ⟨⟨d, hd, hhc⟩, hcells⟩ := shapeOk_spec (C := C) hs
  have hroot := rootOk_spec (sizeLR_eq cf.body ▸ hr)
  have hs := cutsSorted_of hu
  have hsp : ∀ o < D.lay.n, D.SpineAt o := fun o ho ↦ by
    simpa using spineRange_spec hd hhc (codeOk_leaves hc) hp o ho
  exact ⟨hY, codeOk_spec hY hd hhc hc, hsp, hroot, hx, he, hu, hh, hcells hv, hn, hs, walks_of_bodyOk hs hroot hb,
    fun _ _ hat ↦ enter_first_of_bodyOk hs hroot hb hat⟩

/-- `p` of every element of a list, unfolding to a conjunction (`⟨h₀, h₁, …, trivial⟩`). -/
@[expose, reducible] def AllOf {α : Type} (p : α → Prop) (l : List α) : Prop :=
  List.rec (motive := fun _ ↦ Prop) True (fun a _ r ↦ p a ∧ r) l

theorem AllOf.mem {α : Type} {p : α → Prop} : ∀ {l : List α}, AllOf p l → ∀ a ∈ l, p a
  | _ :: _, ⟨h, _⟩, _, .head _ => h
  | _ :: _, ⟨_, hs⟩, _, .tail _ ha => AllOf.mem hs _ ha

/-- **A large function's checks**, its atoms through the gate `ok`: the whole-vector checks, the
ranges covering the code and the parts the body, each code range and each part. -/
theorem LocalPass.of_rangesA {ok : ℕ → LCert.St → Atom → Bool}
    (hA : ∀ q s c, AtL ⟨sizeL cf.body, 0, 0⟩ 0 cf.body q s c → D.AtomGate C ok q s)
    (hY : D.lay.ok = true) (hw : D.wholeOk f cf C = true) {codes : List (ℕ × ℕ × ℕ)}
    {parts : List (ℕ × ℕ × ℕ × ℕ × ℕ)}
    (hcov : (rangesCover 0 codes D.lay.n && codes.all (fun t ↦ Nat.blt t.2.2 D.lay.nr) &&
      partsCover 0 0 parts cf.body.length) = true)
    (hcode : AllOf (fun t ↦ (D.codeRange f t.1 t.2.1 t.2.2 && D.spineRange t.1 t.2.1) = true) codes)
    (hpart : AllOf (fun t ↦
      D.partOkA ok G C ((cf.body.drop t.1).take (t.2.1 - t.1)) t.2.2.1 t.2.2.2.1 t.2.2.2.2 = true) parts) :
    LocalPass D G f cf C := by
  simp only [LCert.wholeOk, Bool.and_eq_true] at hw hcov
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hs, hr⟩, hx⟩, he⟩, hu⟩, hh⟩, hv⟩, hn⟩, hlen⟩, hfull⟩ := hw
  rw [chunksLen_eq] at hlen
  obtain ⟨⟨hrc, hnr⟩, hpc⟩ := hcov
  obtain ⟨⟨d, hd, hhc⟩, hcells⟩ := shapeOk_spec (C := C) hs
  have hroot := rootOk_spec (sizeLR_eq cf.body ▸ hr)
  have hl := lanesSpec_of_ranges hY hd hhc (Nat.eq_of_beq_eq_true hlen) hfull hrc fun t ht ↦
    ⟨Nat.blt_eq.mp (List.all_eq_true.mp hnr t ht), (Bool.and_eq_true _ _ ▸ hcode.mem t ht).1⟩
  have hs := cutsSorted_of hu
  have hn' : f.code.length = D.lay.n := Nat.eq_of_beq_eq_true hlen
  have hcode' := fun t ht ↦ Bool.and_eq_true _ _ ▸ hcode.mem t ht
  have hlv : D.lay.n ≤ codeC * D.code.leaves.length := by
    rcases Nat.eq_zero_or_pos D.lay.n with h0 | h0
    · omega
    obtain ⟨t, ht, h1, h2⟩ := rangesCover_find codes 0 (D.lay.n - 1) D.lay.n hrc (Nat.zero_le _) (by omega)
    have := codeRange_leaves hn' hfull (hcode' t ht).1
    omega
  have hsp : ∀ o < D.lay.n, D.SpineAt o := fun o ho ↦ by
    obtain ⟨t, ht, h1, h2⟩ := rangesCover_find codes 0 o D.lay.n hrc (Nat.zero_le _) ho
    have := spineRange_spec hd hhc hlv (hcode' t ht).2 (o - t.1) (by omega)
    rwa [show t.1 + (o - t.1) = o by omega] at this
  have hc := walks_of_parts (body := cf.body) hs hroot hA parts 0 0 (by simp [sizeL]) hpc hpart.mem
  rw [List.drop_zero] at hc
  exact ⟨hY, hl, hsp, hroot, hx, he, hu, hh, hcells hv, hn, hs, hc,
    fun _ _ hat ↦ enter_first_of_parts hY hs hroot hat (hA _ _ _ hat) parts hpc hpart.mem⟩

/-- **A large function's checks**: the whole-vector checks, the ranges covering the code and the
parts the body, each code range and each part. -/
theorem LocalPass.of_ranges (hY : D.lay.ok = true) (hw : D.wholeOk f cf C = true) {codes : List (ℕ × ℕ × ℕ)}
    {parts : List (ℕ × ℕ × ℕ × ℕ × ℕ)}
    (hcov : (rangesCover 0 codes D.lay.n && codes.all (fun t ↦ Nat.blt t.2.2 D.lay.nr) &&
      partsCover 0 0 parts cf.body.length) = true)
    (hcode : AllOf (fun t ↦ (D.codeRange f t.1 t.2.1 t.2.2 && D.spineRange t.1 t.2.1) = true) codes)
    (hpart : AllOf (fun t ↦
      D.partOk G C ((cf.body.drop t.1).take (t.2.1 - t.1)) t.2.2.1 t.2.2.2.1 t.2.2.2.2 = true) parts) :
    LocalPass D G f cf C :=
  LocalPass.of_rangesA (ok := D.atomAt C) (fun _ _ _ _ ↦ atomGate_atomAt) hY hw hcov hcode hpart

section Congr

variable {G' : Glob} (h : G.restrict C.callees = G'.restrict C.callees)
include h

/-! The local check reads the program's view only through the function's callees. -/

theorem fxAt_congr (i : ℕ) : LCert.fxAt G C i = LCert.fxAt G' C i := by unfold LCert.fxAt; rw [h]

theorem calleeOk_congr : D.calleeOk G C = D.calleeOk G' C := by
  funext st p B ψ ne sel j e f q args nrets
  unfold LCert.calleeOk
  rw [h, fxAt_congr h]

theorem tailOk_congr : D.tailOk G C = D.tailOk G' C := by
  funext st p B ψ oc S s f args
  unfold LCert.tailOk
  rw [fxAt_congr h]

theorem jt_congr : G.jt = G'.jt := by have := congrArg Glob.jt h; exact this

theorem slotIs_congr : LCert.slotIs G = LCert.slotIs G' := by
  funext k pc
  unfold LCert.slotIs
  rw [jt_congr h]

theorem chainOk_congr : D.chainOk G C = D.chainOk G' C := by
  funext st q nx a w jn ce i
  unfold LCert.chainOk
  rw [fxAt_congr h]

theorem armsOk_congr : D.armsOk G C = D.armsOk G' C := by
  funext st q base J last nx a e p o i arms
  induction arms generalizing a e p o i with
  | nil => rfl
  | cons arm rest ih => simp only [LCert.armsOk, slotIs_congr h, chainOk_congr h, ih]

theorem dispatchOk_congr : D.dispatchOk G C = D.dispatchOk G' C := by
  funext st p B ψ base i q v args nrets e fs
  induction fs generalizing e with
  | nil => rfl
  | cons f fs ih =>
    simp only [LCert.dispatchOk, calleeOk_congr h, ih, h, jt_congr h]

theorem ctlOk_congr : D.ctlOk G C = D.ctlOk G' C := by
  funext st q y s
  cases s <;> simp only [LCert.ctlOk, calleeOk_congr h, tailOk_congr h, fxAt_congr h, armsOk_congr h,
    dispatchOk_congr h, h]

theorem stmtAt_congr : D.StmtAt G C = D.StmtAt G' C := by
  funext st q lo s
  cases s <;> simp only [LCert.StmtAt, ctlOk_congr h]

theorem pbFrom_congr : D.PbFrom G C = D.PbFrom G' C := by
  unfold LCert.PbFrom
  rw [h]

theorem walks_congr : D.Walks G C = D.Walks G' C := by
  unfold LCert.Walks LCert.Walk
  rw [stmtAt_congr h, pbFrom_congr h]

/-- **A passing local check over a view of the program** is one over any view agreeing on the
function's callees. -/
theorem LocalPass.congr (hp : LocalPass D G f cf C) : LocalPass D G' f cf C :=
  { hp with walks := walks_congr h ▸ hp.walks }

end Congr

theorem LocalPass.inj (h : LocalPass D G f cf C) : CtxInj D := ctxOk_inj h.ctx

theorem LocalPass.chks (h : LocalPass D G f cf C) : D.Chks G C ⟨sizeL cf.body, 0, 0⟩ 0 cf.body := Walks.chks h.walks

end

end LeanVM.Guest.Local
