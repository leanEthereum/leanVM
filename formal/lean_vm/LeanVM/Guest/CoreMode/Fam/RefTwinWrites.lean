/-
  LeanVM.Guest.CoreMode.Fam.RefTwinWrites

  Two re-tokenings of one tree are twins (`twin_retok`), and so are their temporaries' re-choices
  (`twin_retemp_tv`); twin trees' honest memories write at the same addresses (`writes_addr`), their
  fixed words are related (`fixedW_rel`), and their temporaries read the same chains (`tempsOn_rel`).
-/

module

public import LeanVM.Guest.CoreMode.Fam.RefTwinCells
public import LeanVM.Guest.Memory.TwinImage
import LeanVM.Guest.Memory.GuestFresh
import LeanVM.Guest.B2C.Cells

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory

@[expose] public section

section

open LeanVM.Guest.B2C

variable {tk : FnId → V → Bool} {tr : FnId → ℕ → Bool} {W1 W2 : ℕ → E} {N : ℕ}

/-- No relation of the temporaries. -/
abbrev tT : E → E → Prop := fun _ _ => True

/-! ## Twins -/

/-- **Twin valuations, the other way.** -/
theorem tv_symm (hTT : TokTyped coreProgram tk tr) {b : Bool} {f : FnId} {σ1 σ2 : Val}
    (h : TV tk W1 W2 N tT b f σ1 σ2) : TV tk W2 W1 N tT b f σ2 σ1 := by
  refine ⟨fun v hv => (h.1 v hv).symm, ?_, fun _ _ _ => trivial⟩
  have h0 := h
  obtain ⟨-, hn, -⟩ := h
  cases b with
  | false =>
    intro fn hf p hp htp
    obtain ⟨j, hj, e1, e2⟩ := hn fn hf p hp htp
    exact ⟨j, hj, e2, e1⟩
  | true =>
    obtain ⟨fn, es, vs, hf, hw, hn⟩ := hn
    refine ⟨fn, es, vs, hf, by rw [walk_tv hTT h0 hf]; exact hw, fun p htp hp => ?_⟩
    obtain ⟨j, hj, e1, e2⟩ := hn p htp hp
    exact ⟨j, hj, e2, e1⟩

theorem twin_symm (hTT : TokTyped coreProgram tk tr) {t1 t2 : Tree} (h : t1.Twin (TV tk W1 W2 N tT) t2) :
    t2.Twin (TV tk W2 W1 N tT) t1 :=
  twin_mono (fun _ _ _ _ hs => tv_symm hTT hs) (twin_flip h)

theorem instTwin_symm (hTT : TokTyped coreProgram tk tr) {I1 I2 : Inst} (h : Inst.Twin (TV tk W1 W2 N tT) I1 I2) :
    Inst.Twin (TV tk W2 W1 N tT) I2 I1 :=
  ⟨twin_symm hTT h.1, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.1.symm, h.2.2.2.2.2.symm⟩

/-- **Two re-tokenings of one tree are twins**, its creators below `N` (`NamedB`). -/
theorem twin_retok (hTT : TokTyped coreProgram tk tr) {c : CTree} (hc : c.Every (NamedB coreProgram tk N)) :
    (c.toTree tk W1).Twin (TV tk W1 W2 N tT) (c.toTree tk W2) := by
  refine twin_toTree (fun b f σ ci hQ => ?_) c hc
  refine ⟨fun v hv => by
      have : tk f v = false := by
        cases h : tk f v
        · rfl
        · exact absurd (Or.inl h) hv
      rw [tokVal_of_false this, tokVal_of_false this], ?_, fun _ _ _ => trivial⟩
  cases b with
  | false =>
    intro fn hf p hp htp
    exact ⟨ci p, hQ fn hf p hp htp, tokVal_of_true htp, tokVal_of_true htp⟩
  | true =>
    obtain ⟨fn, es, vs, hf, hw, hn⟩ := hQ
    refine ⟨fn, es, vs, hf, ?_, fun p htp hp => ⟨ci p, hn p htp hp, tokVal_of_true htp, tokVal_of_true htp⟩⟩
    rw [walk_congr_conds fn.body fun v hv => tokVal_of_false (by
      rw [← Program.id_of_find? hf]; exact hTT.conds fn (List.mem_of_find?_eq_some hf) v hv)]
    exact hw

/-- A value a node's path names is no temporary. -/
theorem not_temp_named {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn) {σ : Val} {es : List Ev}
    {vs : List V} (hw : walk σ fn.body = .ret es vs) {p : V}
    (hp : p ∈ fn.params ∨ (∃ e ∈ es, p ∈ e.uses) ∨ p ∈ vs) : p ∉ coreProgram.temps f := fun ht => by
  rw [Program.temps, hf] at ht
  have hfr := (coreProgram_fresh fn (List.mem_of_find?_eq_some hf)).2 p ht
  have hwi := walk_within (σ := σ) fn.body
  rw [hw] at hwi
  rcases hp with hp | ⟨e, he, hpe⟩ | hp
  · exact hfr.2 hp
  · exact hfr.1 (hwi.1 e he p hpe)
  · exact hfr.1 (hwi.2.2 p hp)

/-- **Twins' temporaries re-chosen are twins.** -/
theorem twin_retemp_tv {ν1 ν2 : ℕ → FnId → Val → V → E} {t1 t2 : Tree} (pos : ℕ × ℕ)
    (h : t1.Twin (TV tk W1 W2 N tT) t2) :
    (t1.retemp coreProgram fs ν1 pos).Twin (TV tk W1 W2 N tT) (t2.retemp coreProgram fs ν2 pos) := by
  refine twin_retemp (fun fp f σ1 σ2 hs => ?_) (fun _ _ _ hs => hs) t1 t2 pos h
  refine ⟨fun v hv => ?_, ?_, fun _ _ _ => trivial⟩
  · have hnt : v ∉ coreProgram.temps f := fun ht => hv (Or.inr ht)
    simp only [retempVal, hnt, ↓reduceIte]
    exact hs.1 v hv
  · obtain ⟨fn, es, vs, hf, hw, hn⟩ := hs.2.1
    refine ⟨fn, es, vs, hf, by rw [walk_retemp coreProgram_fresh hf]; exact hw, fun p htp hp => ?_⟩
    have hnt := not_temp_named hf hw hp
    simp only [retempVal, hnt, ↓reduceIte]
    exact hn p htp hp

/-! ## Instances -/

/-- **The instances of twin placed trees correspond.** -/
theorem honestInsts_twin (hTT : TokTyped coreProgram tk tr) {hdr : E × E} {T1 T2 : Tree}
    (h : T1.Twin (TV tk W1 W2 N tT) T2) :
    ∀ I1 ∈ honestInsts coreProgram fs H hdr T1, ∃ I2 ∈ honestInsts coreProgram fs H hdr T2,
      Inst.Twin (TV tk W1 W2 N tT) I1 I2 := by
  intro I1 hI1
  unfold honestInsts at hI1 ⊢
  rw [twin_block h]
  exact insts_twin (fun I I' i hII => H_tv hTT hII i) T1 T2 _ hdr h I1 hI1

/-- The events of twin node instances. -/
theorem twin_inst_node {I1 I2 : Inst} (h : Inst.Twin (TV tk W1 W2 N tT) I1 I2) {f : FnId} {σ1 : Val}
    {b : List ℕ} {ks : List Tree} (ht : I1.t = .node f σ1 b ks) :
    ∃ σ2 ks', I2.t = .node f σ2 b ks' ∧ TV tk W1 W2 N tT true f σ1 σ2 := by
  have h1 := h.1
  rw [ht] at h1
  rcases h2 : I2.t with ⟨f', σ2, b', ks'⟩ | ⟨f', σ2⟩
  · rw [h2, twin_node] at h1
    obtain ⟨rfl, rfl, hs, -⟩ := h1
    exact ⟨σ2, ks', rfl, hs⟩
  · rw [h2] at h1; exact (not_twin_np h1).elim

/-! ## Equations -/

/-- **A twin node's atom equations name the same addresses**, those of the atoms other than range checks and
touches the words of one value or of one token's two words. -/
theorem atomEqns_twin (hTT : TokTyped coreProgram tk tr) {f : FnId} {σ1 σ2 : Val}
    (hs : TV tk W1 W2 N tT true f σ1 σ2) {a : Atom}
    (ha : Ev.atom a ∈ (Memory.Tree.node f σ1 [] []).events coreProgram) :
    List.Forall₂ (fun q1 q2 => q2.1 = q1.1 ∧ (atomTmps a = [] → RW W1 W2 N q1.2 q2.2))
      (atomEqns σ1 a) (atomEqns σ2 a) := by
  obtain ⟨fn, es, vs, hf, hw, hn⟩ := hs.2.1
  have hev : (Memory.Tree.node f σ1 [] []).events coreProgram = es := events_node hf hw
  rw [hev] at ha
  obtain ⟨D, hty⟩ := events_typed (tr := tr) (f := f) (σ := σ1) (bufs := []) (kids := []) hTT _
    (by rw [hev]; exact ha)
  have hwi := walk_within (σ := σ1) fn.body
  rw [hw] at hwi
  -- a used value not a token agrees
  have hag : ∀ v ∈ atomUses a, tk f v = false → σ2 v = σ1 v := fun v hv htk => hs.1 v fun hd => hd.elim
    (fun h => by rw [htk] at h; cases h)
    (fun ht => not_temp_of_uses hf (hwi.1 _ ha v (by simpa [Ev.uses] using hv)) ht)
  have hrw : ∀ v ∈ atomUses a, RW W1 W2 N (σ1 v) (σ2 v) := fun v hv => by
    cases htk : tk f v
    · exact Or.inl (hag v hv htk).symm
    · obtain ⟨j, hj, e1, e2⟩ := hn v htk (Or.inr (Or.inl ⟨_, ha, by simpa [Ev.uses] using hv⟩))
      exact Or.inr ⟨j, hj, e1, e2⟩
  have hall : AtomTyped (tk f) D a := hty
  cases a with
  | load d p off =>
    have hp := hag p (by simp [atomUses]) hall
    simp only [atomEqns, hp]
    exact .cons ⟨rfl, fun _ => hrw d (by simp [atomUses])⟩ .nil
  | rangeCheck x y t1 t2 k =>
    have hx := hag x (by simp [atomUses]) (hall x (by simp [atomUses]))
    have hy := hag y (by simp [atomUses]) (hall y (by simp [atomUses]))
    simp only [atomEqns, hx, hy]
    exact .cons ⟨rfl, fun h => by simp [atomTmps] at h⟩ (.cons ⟨rfl, fun h => by simp [atomTmps] at h⟩ .nil)
  | touch t p =>
    have hp := hag p (by simp [atomUses]) (hall p (by simp [atomUses]))
    simp only [atomEqns, hp]
    exact .cons ⟨rfl, fun h => by simp [atomTmps] at h⟩ .nil
  | frameAddr p run =>
    have hp := hag p (by simp [atomUses]) (hall p (by simp [atomUses]))
    simp only [atomEqns, hp]
    have e : (run.mapIdx fun k v => ((σ1 p).limb 0 * addressOfIndex k, σ2 v)) =
        run.mapIdx fun k v => ((σ1 p).limb 0 * addressOfIndex k, σ1 v) := by
      refine List.ext_getElem (by simp) fun k h1 h2 => ?_
      simp only [List.getElem_mapIdx]
      rw [hag _ (by simp [atomUses]) (hall _ (by simp [atomUses]))]
    rw [e]
    exact forall₂_refl (fun q => ⟨rfl, fun _ => Or.inl rfl⟩) _
  | _ => exact .nil

/-! ## The honest writes' addresses -/

/-- **Twin trees' honest memories write at the same addresses.** -/
theorem writes_addr (hTT : TokTyped coreProgram tk tr) (hA : ArmsTok tk) {hdr : E × E} {T1 T2 : Tree}
    (h : T1.Twin (TV tk W1 W2 N tT) T2) :
    ∀ q1 ∈ honestWrites coreProgram fs H C hdr T1, ∃ q2 ∈ honestWrites coreProgram fs H C hdr T2, q2.1 = q1.1 := by
  intro q1 hq1
  rcases List.mem_append.mp hq1 with hq | hq
  · obtain ⟨I1, hI1, q, hq, hq1e⟩ := Memory.mem_frameWrites hq
    rw [hq1e]
    obtain ⟨I2, hI2, hT⟩ := honestInsts_twin hTT h I1 hI1
    have hcell : ∃ q' ∈ I2.cells C, q'.1 = q.1 := by
      simp only [Inst.cells, List.mem_cons] at hq ⊢
      rcases hq with rfl | rfl | hq
      · exact ⟨_, Or.inl rfl, rfl⟩
      · exact ⟨_, Or.inr (Or.inl rfl), rfl⟩
      · obtain ⟨f, σ1, σ2, ⟨-, -, -, -, hF⟩ | ⟨-, -, hF⟩⟩ := C_tv hTT hA hT
        · obtain ⟨q', hq', hr⟩ := forall₂_mem hF q hq
          exact ⟨q', Or.inr (Or.inr hq'), hr.1⟩
        · obtain ⟨q', hq', hr⟩ := forall₂_mem hF q hq
          exact ⟨q', Or.inr (Or.inr hq'), hr.1⟩
    obtain ⟨q', hq', he⟩ := hcell
    exact ⟨_, List.mem_append_left _ (honest_mem_frameWrites hI2 hq'), by simp only; rw [he, hT.2.1]⟩
  · obtain ⟨I1, hI1, ⟨f, σ1, b, ks, ht⟩, a, ha, hqa⟩ :=
      eqns_insts (P := coreProgram) (fs := fs) (lp := coreProgram.loop) (H := H) T1 _ hdr q1 hq
    obtain ⟨I2, hI2, hT⟩ := honestInsts_twin hTT h I1 hI1
    obtain ⟨σ2, ks', ht2, hs⟩ := twin_inst_node hT ht
    rw [ht] at ha hqa
    have hF := atomEqns_twin hTT hs (a := a) ha
    obtain ⟨q2, hq2, he, -⟩ := forall₂_mem hF q1 hqa
    refine ⟨q2, List.mem_append_right _ (eqns_of_insts T2 _ hdr I2 hI2 ⟨f, σ2, b, ks', ht2⟩ a ?_ q2
      (by rw [ht2]; exact hq2)), he⟩
    rw [ht2, events_tv hTT hs (bufs := b) (ks := ks)]
    exact ha

/-! ## The fixed words -/

theorem tmpOff_twin {I1 I2 : Inst} (h : Inst.Twin (TV tk W1 W2 N tT) I1 I2) {o : ℕ} :
    TmpOff coreProgram cert I2.t o ↔ TmpOff coreProgram cert I1.t o := by
  have h1 := h.1
  rcases hI1 : I1.t with ⟨f, σ1, b, ks⟩ | ⟨f, σ1⟩ <;> rcases hI2 : I2.t with ⟨f', σ2, b', ks'⟩ | ⟨f', σ2⟩ <;>
    rw [hI1, hI2] at h1
  · rw [twin_node] at h1
    obtain ⟨rfl, rfl, -⟩ := h1
    constructor
    · rintro ⟨g, σ, bb, kk, he, v, hv, rfl⟩
      cases he
      exact ⟨_, _, _, _, rfl, v, hv, rfl⟩
    · rintro ⟨g, σ, bb, kk, he, v, hv, rfl⟩
      cases he
      exact ⟨_, _, _, _, rfl, v, hv, rfl⟩
  · exact (not_twin_np h1).elim
  · exact (not_twin_pn h1).elim
  · constructor <;> rintro ⟨g, σ, bb, kk, he, -⟩ <;> cases he

/-- **Twin trees' fixed words are related**: each of the first has one of the second at its address, the two
words of one value or one token. -/
theorem fixedW_rel (hTT : TokTyped coreProgram tk tr) (hA : ArmsTok tk) {hdr : E × E} {T1 T2 : Tree}
    (h : T1.Twin (TV tk W1 W2 N tT) T2) {x : K} {w1 : E} (hw : FixedW coreProgram fs cert H C hdr T1 x w1) :
    ∃ w2, FixedW coreProgram fs cert H C hdr T2 x w2 ∧ RW W1 W2 N w1 w2 := by
  rcases hw with ⟨I1, hI1, q, hq, rfl, rfl, hto⟩ | ⟨I1, hI1, ⟨f, σ1, b, ks, ht⟩, a, ha, hta, hqa⟩
  · obtain ⟨I2, hI2, hT⟩ := honestInsts_twin hTT h I1 hI1
    have hcell : ∃ q' ∈ I2.cells C, q'.1 = q.1 ∧ RW W1 W2 N q.2 q'.2 := by
      simp only [Inst.cells, List.mem_cons] at hq ⊢
      rcases hq with rfl | rfl | hq
      · exact ⟨_, Or.inl rfl, rfl, by rw [hT.2.2.2.1]; exact RW.refl _⟩
      · exact ⟨_, Or.inr (Or.inl rfl), rfl, by rw [hT.2.2.2.1]; exact RW.refl _⟩
      · obtain ⟨f, σ1, σ2, ⟨bb, kk, hIt, -, hF⟩ | ⟨-, -, hF⟩⟩ := C_tv hTT hA hT
        · obtain ⟨q', hq', he, hr⟩ := forall₂_mem hF q hq
          refine ⟨q', Or.inr (Or.inr hq'), he, ?_⟩
          rcases hr with hr | ⟨v, hc, h1, h2, ⟨-, hrw⟩ | ⟨hvt, -⟩⟩
          · rw [hr]; exact RW.refl _
          · rw [h1, h2]; exact hrw
          · exact (hto ⟨f, σ1, bb, kk, hIt, v, hvt, hc⟩).elim
        · obtain ⟨q', hq', he, hr⟩ := forall₂_mem hF q hq
          refine ⟨q', Or.inr (Or.inr hq'), he, ?_⟩
          rcases hr with hr | ⟨v, hc, h1, h2, ⟨-, hrw⟩ | ⟨-, hf⟩⟩
          · rw [hr]; exact RW.refl _
          · rw [h1, h2]; exact hrw
          · exact hf.elim
    obtain ⟨q', hq', he, hr⟩ := hcell
    refine ⟨q'.2, Or.inl ⟨I2, hI2, q', hq', by rw [hT.2.1, he], rfl, ?_⟩, hr⟩
    rw [he, tmpOff_twin hT]; exact hto
  · obtain ⟨I2, hI2, hT⟩ := honestInsts_twin hTT h I1 hI1
    obtain ⟨σ2, ks', ht2, hs⟩ := twin_inst_node hT ht
    rw [ht] at ha hqa
    have hF := atomEqns_twin hTT hs (a := a) ha
    obtain ⟨q2, hq2, he, hr⟩ := forall₂_mem hF _ hqa
    refine ⟨q2.2, Or.inr ⟨I2, hI2, ⟨f, σ2, b, ks', ht2⟩, a, ?_, hta, ?_⟩, hr hta⟩
    · rw [ht2, events_tv hTT hs (bufs := b) (ks := ks)]; exact ha
    · rw [ht2]; simp only [Tree.val]; rw [show (x, q2.2) = q2 from Prod.ext he.symm rfl]; exact hq2

/-! ## Temporaries and hints -/

/-- A twin node's atoms read the same values but its token values. -/
theorem uses_agree {f : FnId} {σ1 σ2 : Val}
    (hs : TV tk W1 W2 N tT true f σ1 σ2) {e : Ev}
    (he : e ∈ (Memory.Tree.node f σ1 [] []).events coreProgram) :
    ∀ v ∈ e.uses, tk f v = false → σ2 v = σ1 v := by
  obtain ⟨fn, es, vs, hf, hw, -⟩ := hs.2.1
  have hev : (Memory.Tree.node f σ1 [] []).events coreProgram = es := events_node hf hw
  rw [hev] at he
  have hwi := walk_within (σ := σ1) fn.body
  rw [hw] at hwi
  exact fun v hv htk => hs.1 v fun hd => hd.elim (fun h => by rw [htk] at h; cases h)
    (fun ht => not_temp_of_uses hf (hwi.1 _ he v hv) ht)

/-- **A twin's temporaries read the same chains**: each temporary of the first has one of the second at the
same cell reading the same address. -/
theorem tempsOn_rel (hTT : TokTyped coreProgram tk tr) {hdr : E × E} {T1 T2 : Tree}
    (h : T1.Twin (TV tk W1 W2 N tT) T2) {τ : Inst × V × K} (hτ : TempsOn coreProgram fs H hdr T1 τ) :
    ∃ τ', TempsOn coreProgram fs H hdr T2 τ' ∧ tempCell cert τ' = tempCell cert τ ∧ τ'.2.2 = τ.2.2 := by
  obtain ⟨hI1, f, σ1, b, ks, ht, a, ha, hr⟩ := hτ
  obtain ⟨I2, hI2, hT⟩ := honestInsts_twin hTT h τ.1 hI1
  obtain ⟨σ2, ks', ht2, hs⟩ := twin_inst_node hT ht
  obtain ⟨D, hty⟩ := events_typed (tr := tr) (f := f) (σ := σ1) (bufs := []) (kids := []) hTT _ ha
  have hag := uses_agree hs ha
  have hr2 : (τ.2.1, τ.2.2) ∈ tmpReads σ2 a := by
    cases a with
    | rangeCheck x y t1 t2 k =>
      have hall : ∀ v ∈ atomUses (.rangeCheck x y t1 t2 k) ++ atomTmps (.rangeCheck x y t1 t2 k), tk f v = false :=
        hty
      simp only [tmpReads] at hr ⊢
      rw [show σ2 x = σ1 x from hag x (by simp [Ev.uses, atomUses]) (hall x (by simp [atomUses])),
        show σ2 y = σ1 y from hag y (by simp [Ev.uses, atomUses]) (hall y (by simp [atomUses]))]
      exact hr
    | touch t p =>
      have hall : ∀ v ∈ atomUses (.touch t p) ++ atomTmps (.touch t p), tk f v = false := hty
      simp only [tmpReads] at hr ⊢
      rw [show σ2 p = σ1 p from hag p (by simp [Ev.uses, atomUses]) (hall p (by simp [atomUses]))]
      exact hr
    | _ => simp [tmpReads] at hr
  refine ⟨(I2, τ.2.1, τ.2.2), ⟨hI2, f, σ2, b, ks', ht2, a, ?_, hr2⟩, ?_, rfl⟩
  · rw [events_tv hTT hs (bufs := []) (ks := []) (bufs' := []) (ks' := [])]; exact ha
  · simp only [tempCell]
    rw [ht2, ht, hT.2.1]
    rfl

theorem ptr_mem_hintUses {h : Hint} {p : V} {off len : ℕ} (he : (hintDest? h).bind destHeap? = some (p, off, len)) :
    p ∈ hintUses h := by
  cases h <;> simp only [hintDest?, Option.bind_some, Option.bind_none, reduceCtorEq] at he <;>
    (rename_i d; cases d <;> simp [destHeap?] at he; obtain ⟨rfl, -, -⟩ := he; simp [hintUses, destUses])

/-- **A twin node's hints write at the same heap words.** -/
theorem hintAddrs_twin (hTT : TokTyped coreProgram tk tr) {f : FnId} {σ1 σ2 : Val}
    (hs : TV tk W1 W2 N tT true f σ1 σ2) {e : Ev}
    (he : e ∈ (Memory.Tree.node f σ1 [] []).events coreProgram) : Ev.hintAddrs σ2 e = Ev.hintAddrs σ1 e := by
  obtain ⟨D, hty⟩ := events_typed (tr := tr) (f := f) (σ := σ1) (bufs := []) (kids := []) hTT _ he
  have hag := uses_agree hs he
  cases e with
  | atom a =>
    cases a with
    | hint h =>
      simp only [Ev.hintAddrs]
      cases hd : (hintDest? h).bind destHeap? with
      | none => rfl
      | some q =>
        obtain ⟨p, off, len⟩ := q
        have hp := ptr_mem_hintUses hd
        simp only
        rw [hag p (by simpa [Ev.uses, atomUses] using hp) (typed_hint hty p hp)]
    | _ => rfl
  | _ => rfl

theorem instHintAddrs_twin (hTT : TokTyped coreProgram tk tr) {I1 I2 : Inst} (h : Inst.Twin (TV tk W1 W2 N tT) I1 I2) :
    Inst.hintAddrs coreProgram I2 = Inst.hintAddrs coreProgram I1 := by
  rcases hI1 : I1.t with ⟨f, σ1, b, ks⟩ | ⟨f, σ1⟩
  · obtain ⟨σ2, ks', ht2, hs⟩ := twin_inst_node h hI1
    unfold Inst.hintAddrs
    rw [hI1, ht2]
    dsimp only
    rw [events_tv hTT hs (bufs := b) (ks := ks)]
    unfold heapHintAddrs
    exact List.flatMap_congr fun e he => hintAddrs_twin hTT hs (by
      rw [show (Memory.Tree.node f σ1 [] []).events coreProgram = (Memory.Tree.node f σ1 b ks).events coreProgram
        from rfl]; exact he)
  · have h1 := h.1
    rw [hI1] at h1
    rcases h2 : I2.t with ⟨f', σ2, b', ks'⟩ | ⟨f', σ2⟩
    · rw [h2] at h1; exact (not_twin_pn h1).elim
    · unfold Inst.hintAddrs; rw [hI1, h2]

/-- **Twin trees' hints write the same heap words.** -/
theorem hintWords_twin (hTT : TokTyped coreProgram tk tr) {hdr : E × E} {T1 T2 : Tree}
    (h : T1.Twin (TV tk W1 W2 N tT) T2) {a : K} (ha : a ∈ hintWords coreProgram fs H hdr T1) :
    a ∈ hintWords coreProgram fs H hdr T2 := by
  obtain ⟨I1, hI1, haI⟩ := List.mem_flatMap.mp ha
  obtain ⟨I2, hI2, hT⟩ := honestInsts_twin hTT h I1 hI1
  exact List.mem_flatMap.mpr ⟨I2, hI2, by rw [instHintAddrs_twin hTT hT]; exact haI⟩

/-- **Twin trees' hint-only cells**: the same cells, the same words, their values neither token values nor
temporaries. -/
theorem extraWrites_twin (hTT : TokTyped coreProgram tk tr) {hdr : E × E} {T1 T2 : Tree}
    (hEx : ∀ f, ∀ p ∈ refExtra f, ¬ DV tk f ⟨[], 0, p.1⟩)
    (h : T1.Twin (TV tk W1 W2 N tT) T2) {q : Write} (hq : q ∈ extraWrites coreProgram fs H hdr T1 refExtra) :
    q ∈ extraWrites coreProgram fs H hdr T2 refExtra := by
  obtain ⟨I1, hI1, f, σ1, b, ks, ht, p, hp, rfl⟩ := mem_extraWrites hq
  obtain ⟨I2, hI2, hT⟩ := honestInsts_twin hTT h I1 hI1
  obtain ⟨σ2, ks', ht2, hs⟩ := twin_inst_node hT ht
  refine List.mem_flatMap.mpr ⟨I2, hI2, ?_⟩
  unfold Inst.extraW
  rw [ht2]
  dsimp only
  rw [hT.2.1, ← hs.1 _ (hEx f p hp)]
  exact List.mem_map_of_mem (f := fun p => (addressOfIndex (I1.fp + p.2), σ2 ⟨[], 0, p.1⟩)) hp

end

end

end LeanVM.Guest.EndExec
