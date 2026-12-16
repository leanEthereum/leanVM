module

public import LeanVM.Pcs.Sound.Levels
public import LeanVM.Pcs.Sound.Extractor
public import LeanVM.Pcs.Sound.GhostCmp
public import LeanVM.Protocol.Compile.SpecRules.Cert

/-!
# The doom certificate of leanPCS's verifier

The specification of the ghost program of an opening (`pcsProgramI`), and its certificate.

* `StaticG shape h`: **the static condition** of a history. Its first events are a root history
  (`rootHistory`), and whenever they are that of a word, a commitment, a claim and two
  out-of-domain points, some member of level `0`'s list satisfies the claim and both out-of-domain
  claims: the extractor's `Static` (`LeanVM.Pcs.Sound.Extractor`).
* `pcsSpecOn`: the ghost program from the empty history. After the statement (`rootReads`, the
  last value), the doom is "`StaticG`, or level `0`'s list violates one of the three claims", which
  holds whatever the statement. The levels (`levelsSpecI`) do not return from the second, so an
  accepting return satisfies `StaticG`.
* `pcsCert : CertG (pcsProgramI shape) (StaticG shape)` and `pcsCert_bound`: every group's escape,
  after the grind before it, is at most `pcsTau = 7/2^131`.
-/

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound LeanVM.Protocol.EndToEnd VerifierProgram
  Polynomial Finset

@[expose] public section

variable (shape : Shape)

/-- Level `0` of a shape. -/
noncomputable abbrev level₀ : Level := (pcsCodes shape 0).level

/-- **The static condition of a history**: it holds a root history, and whenever its root history
is that of the word `W₀`, a commitment, a claim and the out-of-domain points `o₀`, `o₁`, some
member of the list of `W₀` at level `0` satisfies the claim and both out-of-domain claims. -/
def StaticG (h : List Ev) : Prop :=
  rootLen shape.n ≤ h.length ∧ ∀ (W₀ : Word) (commitment : Commitment) (claim : PcsClaim shape.n)
    (o₀ o₁ : List E), WellShaped shape.lanes W₀ → o₀.length = shape.n → o₁.length = shape.n →
    h.take (rootLen shape.n) = rootHistory shape (level₀ shape) W₀ claim.point.toList o₀ o₁
      claim.value commitment.oodValues.1 commitment.oodValues.2 →
    Static (level₀ shape) (pcsCodes shape 0).A (pcsCodes shape 0).D W₀ commitment claim o₀ o₁

/-- The static condition is one of the root history: later events keep it. -/
theorem staticG_append (h l : List Ev) (hs : StaticG shape h) : StaticG shape (h ++ l) :=
  ⟨by simp; have := hs.1; omega, by rw [List.take_append_of_le_length hs.1]; exact hs.2⟩

/-! ## The statement -/

/-- A scalar, the history recorded. -/
noncomputable def readTrack {εmax : ENNReal} (I : List Ev → Prop) :
    Spec readScalar I (fun x h ↦ ∃ h', I h' ∧ h = h' ++ [Ev.read x]) εmax 0 0 :=
  Spec.readE (fun h₀ _ hI ↦ ⟨h₀, hI, rfl⟩) zero_le

/-- `n` scalars, the history recorded. -/
noncomputable def readNTrack {εmax : ENNReal} (I : List Ev → Prop) :
    (n : ℕ) → Spec (readScalars n) I
      (fun xs h ↦ xs.length = n ∧ ∃ h', I h' ∧ h = h' ++ xs.map Ev.read) εmax 0 0
  | 0 => (Spec.ret (Post := fun xs h ↦ xs.length = 0 ∧ ∃ h', I h' ∧ h = h' ++ xs.map Ev.read)
      (T := 0) []).mono (fun h hI ↦ ⟨rfl, h, hI, by simp⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  | n + 1 => (readTrack I).bind' fun x ↦
      (readNTrack (fun h ↦ ∃ h', I h' ∧ h = h' ++ [Ev.read x]) n).bind' fun xs ↦
        (Spec.ret (Post := fun xs h ↦ xs.length = n + 1 ∧
            ∃ h', I h' ∧ h = h' ++ xs.map Ev.read) (T := 0) (x :: xs)).mono
          (fun h hp ↦ by
            obtain ⟨hl, h'', ⟨h', hI, rfl⟩, rfl⟩ := hp
            exact ⟨by simp [hl], h', hI, by simp⟩)
          (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-- The three claims of a statement, as `inputClaims` orders them. -/
abbrev claimsOf (r : List E × List E × List E × E × E) (value₂ : E) : List (List E × E) :=
  [(r.1, r.2.2.2.1), (r.2.1, r.2.2.2.2), (r.2.2.1, value₂)]

/-- After `rootReads`: the history is the commitment of a well-shaped word and the scalars. -/
def RootAt (r : List E × List E × List E × E × E) (h : List Ev) : Prop :=
  ∃ W₀ : Word, WellShaped shape.lanes W₀ ∧ r.1.length = shape.n ∧ r.2.1.length = shape.n ∧
    r.2.2.1.length = shape.n ∧ h = Ev.commit (level₀ shape).logDomain shape.lanes W₀ ::
      (r.1 ++ r.2.1 ++ r.2.2.1 ++ [r.2.2.2.1, r.2.2.2.2]).map Ev.read

/-- After the statement: the history is a root history. -/
def RootFull (r : List E × List E × List E × E × E) (value₂ : E) (h : List Ev) : Prop :=
  ∃ W₀ : Word, WellShaped shape.lanes W₀ ∧ r.1.length = shape.n ∧ r.2.1.length = shape.n ∧
    r.2.2.1.length = shape.n ∧
    h = rootHistory shape (level₀ shape) W₀ r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 value₂

variable {shape}

theorem levels_eq (hv : shape.Valid) :
    pcsLevels shape = level₀ shape :: (pcsLevels shape).tail := by
  have h := length_pos hv
  cases hl : pcsLevels shape with
  | nil => simp [hl] at h
  | cons a l =>
    have e : level₀ shape = a := by
      show (pcsLevels shape).getD 0 junkLevel = a
      rw [hl]
      rfl
    rw [e]
    rfl

theorem head_levels (hv : shape.Valid) : (pcsLevels shape).head? = some (level₀ shape) := by
  rw [levels_eq hv]
  rfl

theorem head_logDomain (hv : shape.Valid) :
    ((pcsLevels shape).head?.map (·.logDomain)).getD 0 = (level₀ shape).logDomain := by
  have h := congrArg List.head? (levels_eq hv)
  rw [h]
  rfl

variable (shape) in
/-- **The statement's part**: from the empty history, `rootReads` leaves the commitment of a
well-shaped word and the scalars it returns. -/
noncomputable def rootReadsSpec (hv : shape.Valid) :
    Spec (rootReads shape (pcsLevels shape)) (fun h ↦ h = []) (fun r h ↦ RootAt shape r h)
      pcsTau 0 0 :=
  (Spec.commitP (Pre := fun h ↦ h = [])
    (Post := fun _ h ↦ ∃ W₀ : Word, WellShaped shape.lanes W₀ ∧
      h = [Ev.commit (level₀ shape).logDomain shape.lanes W₀]) _ _ _
    (fun h₀ W hp hW ↦ ⟨W, hW, by rw [hp, head_logDomain hv]; rfl⟩) zero_le).bind' fun _ ↦
  (readNTrack _ shape.n).bind' fun point ↦
  (readNTrack _ shape.n).bind' fun ood₁ ↦
  (readNTrack _ shape.n).bind' fun ood₂ ↦
  (readTrack _).bind' fun value ↦
  (readTrack _).bind' fun value₁ ↦
  (Spec.ret (Post := fun r h ↦ RootAt shape r h) (T := 0) (point, ood₁, ood₂, value, value₁)).mono
    (fun h hp ↦ by
      obtain ⟨h5, ⟨h4, ⟨hl3, h3, ⟨hl2, h2, ⟨hl1, h1, ⟨W₀, hW, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hp
      exact ⟨W₀, hW, hl1, hl2, hl3, by simp⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-! ## The verifier's run -/

/-- **A claim's table against a tuple of level `0`** is the multilinear extension of the tuple's
main cells at the claim's point. -/
theorem tclaimW_claimTable {level : Level} {n : ℕ} (haux : level.auxLen = 0)
    (hvars : level.mainVars + level.fold = n) {point : List E} (hpoint : point.length = n)
    (U : (Fin level.fold → Bool) → E[X]) :
    tclaimW level.logLaneLen (claimTable level n point) U =
      multilinearEval (mainCells level U) point := by
  rw [claimTable_eq, tclaimW_weightTable,
    Complete.multilinearEval_eq_sum n _ point (by rw [length_mainCells, hvars]) hpoint, haux,
    Nat.add_zero, ← pow_add, hvars]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have ht' := Finset.mem_range.mp ht
  rw [ite_eq_left ht', Complete.getD_eqKernel point t (by rw [hpoint]; exact ht'), hpoint,
    mul_comm, mainCells, getD_map_range _ (by rw [hvars]; exact ht')]
  rfl

/-- **The list of level `0` on tuples**: a tuple that agrees with the lane oracle of commitment
`0` on at least `A` columns of the code's domain has its main cells in the list of the word. -/
theorem mainCells_mem_list0 (hv : shape.Valid) (h64 : (pcsCodes shape 0).cert.logN ≤ 64)
    (W₀ : Word) {U : (Fin (level₀ shape).fold → Bool) → E[X]}
    (hU : DegLE (pcsCodes shape 0).D U)
    (hag : (pcsCodes shape 0).A ≤ (agreeT (cdom (pcsCodes shape 0) h64) U
      (rowsOf (level₀ shape).fold (orc shape 0 (level₀ shape)
        [((level₀ shape).logDomain, shape.lanes, W₀)]))).card) :
    mainCells (level₀ shape) U ∈
      list0 (level₀ shape) (pcsCodes shape 0).A (pcsCodes shape 0).D W₀ := by
  have hN : (pcsCodes shape 0).cert.logN = (level₀ shape).logDomain :=
    (level_facts hv (length_pos hv)).2.1
  have hdom : (level₀ shape).logDomain ≤ 64 := hN ▸ h64
  have hn : (pcsCodes shape 0).n = 2 ^ (level₀ shape).logDomain := by
    rw [← hN]
    rfl
  rw [list0_eq hdom]
  refine Finset.mem_image_of_mem _ ((mem_tlist _ _ _ _ _).mpr ⟨hU, hag.trans ?_⟩)
  refine Finset.card_le_card_of_injOn (Fin.cast hn) (fun x hx ↦ ?_)
    fun x _ y _ hxy ↦ Fin.cast_injective hn hxy
  simp only [Finset.mem_coe, mem_agreeT] at hx ⊢
  intro r
  have hw : wordOf [((level₀ shape).logDomain, shape.lanes, W₀)] 0 = W₀ := wordOf_eq rfl
  have hq : wordQ (level₀ shape) W₀ r (Fin.cast hn x) =
      rowsOf (level₀ shape).fold (orc shape 0 (level₀ shape)
        [((level₀ shape).logDomain, shape.lanes, W₀)]) r x := by
    simp only [wordQ, rowsOf, orc, lanesAt, hw, ↓reduceIte, Fin.val_cast]
    rw [← ofK_zero, List.getD_map]
  rw [hq, ← hx r]
  rfl

/-- **The doom of level `0` after the statement**: unless the static condition holds, every
member of level `0`'s list violates one of the three claims. It is the extractor's `Static` read
on tuples: the members of `list0` are the main cells of the tuples of `tlist`, and the table of a
claim against a tuple is the multilinear extension of its main cells at the claim's point. -/
theorem lvlPre_of_root (hv : shape.Valid) (r : List E × List E × List E × E × E) (value₂ : E)
    {h : List Ev} (hr : RootFull shape r value₂ h) (hS : ¬ StaticG shape h)
    (h64 : (pcsCodes shape 0).cert.logN ≤ 64) :
    LvlPre shape 0 (level₀ shape) h64
      (fun j : Fin (claimsOf r value₂).length ↦
        claimTable (level₀ shape) shape.n (claimsOf r value₂)[j].1)
      (fun j ↦ (claimsOf r value₂)[j].2) (commits h) := by
  obtain ⟨W₀, hW, h1, h2, h3, rfl⟩ := hr
  have hf := (pcsLevels_facts hv).2.first (level₀ shape) (head_levels hv)
  have hlen := length_rootHistory shape (level₀ shape) W₀ r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2
    value₂ h1 h2 h3
  rw [commits_rootHistory]
  refine ⟨fun U hU hag ↦ ?_, ⟨W₀, rfl, hW⟩, rfl⟩
  by_contra hno
  rw [not_exists] at hno
  refine hS ⟨hlen.ge, fun W₀' commitment claim o₀ o₁ _ ho₀ ho₁ heq ↦ ?_⟩
  rw [List.take_of_length_le hlen.le] at heq
  obtain ⟨rfl, hp, rfl, rfl, hv0, hv1, hv2⟩ := rootHistory_inj
    (h1.trans (by simp)) (h2.trans ho₀.symm) (h3.trans ho₁.symm) heq
  have hc : ∀ {point : List E}, point.length = shape.n →
      tclaimW (level₀ shape).logLaneLen (claimTable (level₀ shape) shape.n point) U =
        multilinearEval (mainCells (level₀ shape) U) point := fun hpoint ↦
    tclaimW_claimTable hf.2.2.2.1 hf.2.2.2.2 hpoint U
  have e0 := not_not.mp (hno (⟨0, by decide⟩ : Fin 3))
  have e1 := not_not.mp (hno (⟨1, by decide⟩ : Fin 3))
  have e2 := not_not.mp (hno (⟨2, by decide⟩ : Fin 3))
  refine ⟨mainCells (level₀ shape) U, mainCells_mem_list0 hv h64 W₀ hU hag, ?_, ?_, ?_⟩
  · rw [← hp, ← hv0, ← hc h1]
    exact e0
  · rw [← hv1, ← hc h2]
    exact e1
  · rw [← hv2, ← hc h3]
    exact e2

open Classical in
variable (shape) in
/-- **The verifier's run after the statement**: it returns only where the static condition
holds. -/
noncomputable def bodySpec (hv : shape.Valid) (r : List E × List E × List E × E × E)
    (value₂ : E) :
    Spec (verifyWhirI (pcsLevels shape) (claimsOf r value₂)) (fun h ↦ RootFull shape r value₂ h)
      (fun _ h ↦ False ∨ StaticG shape h) pcsTau 0 0 :=
  if hc : ∀ claim ∈ claimsOf r value₂, claim.1.length = shape.n then
    have hl0 : (pcsLevels shape)[0]? = some (level₀ shape) := by rw [levels_eq hv]; rfl
    have hf := (pcsLevels_facts hv).2.first (level₀ shape) (by
      rw [Option.mem_def, levels_eq hv]; rfl)
    have H0 : LvlHyp shape 0 (level₀ shape)
        (fun j : Fin (claimsOf r value₂).length ↦
          claimTable (level₀ shape) shape.n (claimsOf r value₂)[j].1)
        (fun j ↦ (claimsOf r value₂)[j].2) (inputState (claimsOf r value₂)) :=
      ⟨fun ε ↦ inputState_before _ ε hc (by have := hf.2.2.2.2; omega) hf.2.2.2.1,
        fun ε r' c ↦ preTable_inputState hv hl0 _ hc ε r' c,
        fun ε ↦ claim_inputState_mul _ ε, fun _ c ↦ isMultiaffine_laneTable _ _ c,
        by simpa [eBatchW] using batch0_le hv⟩
    Spec.congr (congrArg (fun l ↦ whirLevelsI 0 l (inputState (claimsOf r value₂)))
      (levels_eq hv)).symm <|
    (orInvSpec (levelsSpecI hv (pcsLevels shape).tail 0 (level₀ shape)
        (by rw [List.drop_zero]; exact levels_eq hv) (logN_le hv (length_pos hv)) _ _ _ H0)
      (StaticG shape) (staticG_append shape)).mono
      (fun h hp ↦ by
        by_cases hS : StaticG shape h
        · exact Or.inr hS
        · exact Or.inl (lvlPre_of_root hv r value₂ hp hS _))
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hc (by
      obtain ⟨W₀, -, h1, h2, h3, -⟩ := hp
      intro claim hm
      simp only [claimsOf, List.mem_cons, List.mem_nil_iff, or_false] at hm
      rcases hm with rfl | rfl | rfl <;> assumption))
    (fun _ _ h ↦ h) le_rfl zero_le le_rfl

variable (shape) in
/-- **The specification of the ghost program on the levels of a valid shape**, from the empty
history: every group at most `τ` after its grind, and an accepting return satisfies the static
condition. -/
noncomputable def pcsSpecOn (hv : shape.Valid) :
    Spec (pcsProgramOn shape (pcsLevels shape)) (fun h ↦ h = [])
      (fun b h ↦ b = false ∨ StaticG shape h) pcsTau 0 0 :=
  (rootReadsSpec shape hv).bind fun r ↦
  (Spec.readE (Pre := RootAt shape r) (Post := fun v h ↦ RootFull shape r v h)
    (fun h₀ x hp ↦ by
      obtain ⟨W₀, hW, h1, h2, h3, rfl⟩ := hp
      exact ⟨W₀, hW, h1, h2, h3, by simp [rootHistory]⟩) zero_le).bind fun value₂ ↦
  (bodySpec shape hv r value₂).bind fun _ ↦
  (Spec.ret (Post := fun b h ↦ b = false ∨ StaticG shape h) (T := 0) true).mono
    (fun _ hp ↦ Or.inr (hp.elim False.elim id)) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-- The ghost program of a valid shape is the ghost on its levels. -/
theorem pcsProgramI_eq (hv : shape.Valid) :
    pcsProgramOn shape (pcsLevels shape) = pcsProgramI shape :=
  (pcsProgramI_eq_on hv).symm

variable (shape) in
/-- **The specification of the ghost program of a valid shape** from the empty history. -/
noncomputable def pcsSpec0 (hv : shape.Valid) :
    Spec (pcsProgramI shape) (fun h ↦ h = []) (fun b h ↦ b = false ∨ StaticG shape h)
      pcsTau 0 0 :=
  Spec.congr (pcsProgramI_eq hv) (pcsSpecOn shape hv)

variable (shape) in
/-- **The doom certificate of leanPCS's verifier**: from doom, it accepts only where the static
condition holds. -/
noncomputable def pcsCert (hv : shape.Valid) : CertG (pcsProgramI shape) (StaticG shape) :=
  ((pcsSpec0 shape hv).mono (fun _ h ↦ h.elim) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).toCertG

/-- **The certificate's bound**: every group's escape, after the grind before it, is at most
`τ = 7/2^131`. -/
theorem pcsCert_bound (hv : shape.Valid) (h : List Ev) :
    (2 : ENNReal)⁻¹ ^ grindBits h * (pcsCert shape hv).ε h ≤ pcsTau :=
  Spec.toCertG_bound _ (fun _ ↦ ((pcsSpec0 shape hv).start_V [] rfl).trans zero_le) h

/-- **Doom holds after the statement**, whatever it is: the root history of a well-shaped word
and points of `n` coordinates is doomed. -/
theorem pcsCert_D_root (hv : shape.Valid) (W₀ : Word) (hW : WellShaped shape.lanes W₀)
    (point ood₁ ood₂ : List E) (value value₁ value₂ : E) (hpoint : point.length = shape.n)
    (hood₁ : ood₁.length = shape.n) (hood₂ : ood₂.length = shape.n) :
    (pcsCert shape hv).D
      (rootHistory shape (level₀ shape) W₀ point ood₁ ood₂ value value₁ value₂) := by
  have hr := reachable_rootHistory shape (pcsLevels shape) (level₀ shape) (head_levels hv) W₀ hW
    point ood₁ ood₂ value value₁ value₂ hpoint hood₁ hood₂
  rw [pcsProgramI_eq hv] at hr
  exact Spec.D_of_moves (pcsSpec0 shape hv) (reach_nil_iff.2 hr)
    (isMoveEv_rootHistory shape _ W₀ point ood₁ ood₂ value value₁ value₂)
    ((pcsSpec0 shape hv).start_D [] rfl)

/-! ## What the random-oracle engine asks of the ghost program

The hypotheses of `romSound_logGen` (`LeanVM.Protocol.Compile.Rom.SoundG`) on the program, its
root histories and its completion, stated on `pcsProgramI` and `pcsCmp`. -/

/-- A reachable history of the ghost program ends with a grind of at most `64` bits: its grinds
have `Whir.queryGrindingBits` bits. -/
theorem grindBits_le_of_reachable_pcs {h : List Ev} (hr : (pcsProgramI shape).Reachable h) :
    grindBits h ≤ 64 :=
  (moves_pcsProgramI (by decide) shape).grindBits_le hr

/-- **The certificate's bound, as the engine reads it**: with the grind's discount capped at `64`
bits. -/
theorem pcsCert_bound_min (hv : shape.Valid) (h : List Ev) :
    (2 : ENNReal)⁻¹ ^ min (grindBits h) 64 * (pcsCert shape hv).ε h ≤ pcsTau := by
  by_cases hr : (pcsProgramI shape).Reachable h
  · rw [min_eq_left (grindBits_le_of_reachable_pcs hr)]
    exact pcsCert_bound hv h
  · change (2 : ENNReal)⁻¹ ^ min (grindBits h) 64 * Spec.certε _ h ≤ pcsTau
    simp only [Spec.certε, hr, false_and, ↓reduceIte, mul_zero, zero_le]

/-- **A root history is a root of the ghost program** (`Rooted`): reachable, a boundary with no
grind, at a node of the program. -/
theorem rooted_rootHistory (hv : shape.Valid) (W₀ : Word) (hW : WellShaped shape.lanes W₀)
    (point ood₁ ood₂ : List E) (value value₁ value₂ : E) (hpoint : point.length = shape.n)
    (hood₁ : ood₁.length = shape.n) (hood₂ : ood₂.length = shape.n) :
    (pcsProgramI shape).Reachable
        (rootHistory shape (level₀ shape) W₀ point ood₁ ood₂ value value₁ value₂) ∧
      Boundary (rootHistory shape (level₀ shape) W₀ point ood₁ ood₂ value value₁ value₂) ∧
      grindBits (rootHistory shape (level₀ shape) W₀ point ood₁ ood₂ value value₁ value₂) = 0 ∧
      (pcsProgramI shape).after
          (rootHistory shape (level₀ shape) W₀ point ood₁ ood₂ value value₁ value₂) =
        some ((verifyWhirI (pcsLevels shape)
          [(point, value), (ood₁, value₁), (ood₂, value₂)]).bind fun _ ↦
            VerifierProgram.ret true) := by
  have hr := reachable_rootHistory shape (pcsLevels shape) (level₀ shape) (head_levels hv) W₀ hW
    point ood₁ ood₂ value value₁ value₂ hpoint hood₁ hood₂
  have ha := after_rootHistory_append shape (pcsLevels shape) (level₀ shape) (head_levels hv) W₀
    point ood₁ ood₂ value value₁ value₂ hpoint hood₁ hood₂ []
  rw [List.append_nil, after_nil] at ha
  rw [← pcsProgramI_eq hv]
  refine ⟨hr, ?_, ?_, ha⟩
  · rw [rootHistory_eq_concat]
    exact Rom.boundary_append_read _ _
  · rw [rootHistory_eq_concat]
    exact Rom.grindBits_append_read _ _

/-- The rows of every commitment of the ghost program fit its leaves. -/
theorem rowsFit_pcsProgramI : RowsFit (pcsProgramI shape) :=
  (rows_pcsProgramI shape).rowsFit

/-- **leanPCS's completion fits the ghost program**: it gives each opened leaf the width its
commitment declares. -/
theorem pcsCmp_fits (hv : shape.Valid) :
    Rom.Completion.Fits (pcsCmp shape (pcsLevels shape)) (pcsProgramI shape) := by
  intro h i ps k _ ha c hc q _ leaf hl
  rw [← pcsProgramI_eq hv] at ha
  exact pcsCmp_length shape (pcsLevels shape) (level₀ shape) (head_levels hv)
    (by have := (pcsLevels_facts hv).2.three_le_length; omega) ha hc q leaf hl

/-- **leanPCS's completion does not read the committed words**: it is the same after a history
and after its skeleton. -/
theorem pcsCmp_skeletal (levels : List Level) :
    Rom.Completion.Skeletal (pcsCmp shape levels) :=
  fun h _ _ ↦ by rw [pcsCmp_skel]

end
end LeanPcs
