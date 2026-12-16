module

public import LeanVM.Pcs.Sound.Spec

/-!
# The levels of leanPCS, specified

The steps of the ghost program on the levels of a valid shape, with the certified codes
`pcsCodes shape i` (`LeanVM.Pcs.Params.Deployed`): level `i` has the domain `cdom`, the oracle
`orc` of commitment `i`, the threshold `A`, the degree `D = laneLen - 1` and the list bound `L`.

* **The code switch** (`switchTailSpec`): the next commitment keeps the doom; the out-of-domain
  point and the pad weights separate the next list (`OodSepI`, ZOOK Lemma 9.4); after the
  out-of-domain value and the grind, the queries leave `QDoomI`, and `λ` leaves the next level's
  doom (`LvlPre`), with the claim of `tclaimW_preTable_switchState`.
* **The base case** (`baseTailSpec`): `γ*` leaves the doom of the line `g + γ* F` (`GInv`, ZOOK
  Lemma 7.4); after the disclosed lane and the grind, the queries leave the tail sumcheck's doom or
  a leaf that fails `maskCheck`; the tail rounds are leanVM's (`tailSpec`), and the terminal check
  and `maskCheck` reject.
* **The levels** (`levelsSpecI`): from the doom of a level, no accepting return.
-/

set_option warningAsError false -- TODO(WP-S): remove with the last `sorry`

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound LeanVM.Protocol.EndToEnd VerifierProgram
  Polynomial Finset

@[expose] public section

/-! ## The levels' codes -/

section Codes

variable {shape : Shape} {i : ℕ} {level : Level}

theorem code_level (hl : (pcsLevels shape)[i]? = some level) : (pcsCodes shape i).level = level := by
  simp [pcsCodes, List.getD_eq_getElem?_getD, hl]

theorem lt_of_level (hl : (pcsLevels shape)[i]? = some level) : i < (pcsLevels shape).length := by
  by_contra h
  rw [List.getElem?_eq_none (by omega)] at hl
  cases hl

/-- The code of a level of a valid shape has at most `2^64` points. -/
theorem logN_le (hv : shape.Valid) (hi : i < (pcsLevels shape).length) :
    (pcsCodes shape i).cert.logN ≤ 64 := by
  have h := (level_facts hv hi).2.1
  have hb := ((pcsLevels_facts hv).2.level_bounds (pcsCodes shape i).level (by
    rw [pcsCodes_level hi]; exact List.getElem_mem _)).2.2.2.2.1
  omega

/-- The block length of a level is its domain's. -/
theorem code_n (hv : shape.Valid) (hl : (pcsLevels shape)[i]? = some level) :
    (pcsCodes shape i).n = 2 ^ level.logDomain := by
  rw [n_eq hv (lt_of_level hl), code_level hl]

/-- The target of every entry is below one. -/
theorem pcsTau_lt_one : pcsTau < 1 := by
  have h : pcsTau ≤ (2 : ENNReal)⁻¹ ^ 128 := by
    rw [← pcsTau_add]; exact le_add_of_nonneg_right zero_le
  refine lt_of_le_of_lt h ?_
  rw [← ENNReal.inv_pow, ENNReal.inv_lt_one]
  exact_mod_cast (show (1 : ℕ) < 2 ^ 128 by norm_num)

/-- **The domain of a code**: point `v` is `K.ofBits v`. -/
def cdom (P : PcsCode) (h : P.cert.logN ≤ 64) : Fin P.n ↪ E := domain P.cert.logN 0 (by omega)

/-- The lanes of a leaf of commitment `i`: one word a lane at level `0`, three words a lane
after, the first `3 · 2^ℓ` words of the leaf. -/
def lanesAt (i : ℕ) (level : Level) (leaf : List K) : List E :=
  if i = 0 then leaf.map ofK else extRow (leaf.take (3 * 2 ^ level.fold))

variable (shape) in
/-- **The lane oracle of commitment `i`**: lane `j` of column `v`. -/
def orc (i : ℕ) (level : Level) (cs : List (ℕ × ℕ × Word)) : ℕ → Fin (pcsCodes shape i).n → E :=
  fun j v ↦ (lanesAt i level (wordOf cs i v)).getD j 0

variable (shape) in
/-- The width of the leaves of commitment `i`: `2^(ℓ_0)` words at level `0`, three words a lane
after, and the three words of the mask lane at the last level. -/
def widthAt (i : ℕ) (level : Level) : ℕ :=
  if i = 0 then shape.lanes
  else 3 * 2 ^ level.fold + if i + 1 = (pcsLevels shape).length then 3 else 0

variable (shape) in
/-- Commitment `i` has the level's shape. -/
def Shaped (i : ℕ) (level : Level) (cs : List (ℕ × ℕ × Word)) : Prop :=
  ∃ W, cs[i]? = some (level.logDomain, widthAt shape i level, W) ∧
    WellShaped (widthAt shape i level) W

variable (shape) in
/-- **The doom at the start of level `i`** for the claims `(W j, μ j)`: every tuple of the level's
list violates one of them, and commitment `i` is the last, of the level's shape. -/
def LvlPre (i : ℕ) (level : Level) (h64 : (pcsCodes shape i).cert.logN ≤ 64) {J : ℕ}
    (W : Fin J → List E → (Fin level.logLaneLen → Bool) → E) (μ : Fin J → E)
    (cs : List (ℕ × ℕ × Word)) : Prop :=
  BInv (cdom (pcsCodes shape i) h64) level.fold (pcsCodes shape i).A (pcsCodes shape i).D
      (orc shape i level) W μ cs ∧
    Shaped shape i level cs ∧ cs.length = i + 1

/-- **The fold rounds' hypotheses hold at a level of a valid shape**, for a multiaffine table. -/
theorem roundOK (hv : shape.Valid) (hl : (pcsLevels shape)[i]? = some level)
    (h64 : (pcsCodes shape i).cert.logN ≤ 64) (Wt : List E → (Fin level.logLaneLen → Bool) → E)
    (hW : ∀ c, IsMultiaffine level.fold fun r ↦ Wt r c) :
    RoundOK (cdom (pcsCodes shape i) h64) level.fold (pcsCodes shape i).A (pcsCodes shape i).D
      (pcsCodes shape i).L (pcsCodes shape i).exc Wt pcsTau :=
  ⟨hW, fun Q ↦ card_tlist_le hv (lt_of_level hl) _ Q,
    fun f g ↦ by simpa using foldExact hv (lt_of_level hl) (cdom (pcsCodes shape i) h64) f g,
    fun _ ↦ by have := fold_le hv (lt_of_level hl); rwa [code_level hl] at this⟩

end Codes

/-! ## After the rounds -/

section Steps

variable (shape : Shape) (i : ℕ) (level next : Level) (h64 : (pcsCodes shape i).cert.logN ≤ 64)
  (h64' : (pcsCodes shape (i + 1)).cert.logN ≤ 64) (s : WhirState) (alphas : List E)

/-- **The doom after the rounds** `alphas`, in the state `s` after them: every polynomial of degree
at most `D` agreeing with the folded oracle on at least `A` columns violates the table of `s` and
its claim. -/
def FInv (cs : List (ℕ × ℕ × Word)) : Prop :=
  TViolW level.logLaneLen (cdom (pcsCodes shape i) h64)
    (rowsOf 0 (foldsA alphas (orc shape i level cs))) (fun _ ↦ postTable level s) s.claim
    (pcsCodes shape i).A (pcsCodes shape i).D

/-- The doom after the rounds, with the shape of commitment `i`, the last. -/
def FInvS (cs : List (ℕ × ℕ × Word)) : Prop :=
  FInv shape i level h64 s alphas cs ∧ Shaped shape i level cs ∧ cs.length = i + 1

variable {shape i level h64 s alphas} in
/-- The invariant of the rounds, after all of them, is the doom after the rounds. -/
theorem finv_of_rInv {Wt : List E → (Fin level.logLaneLen → Bool) → E} {σ : E}
    {cs : List (ℕ × ℕ × Word)} (hlen : alphas.length = level.fold)
    (hpost : ∀ c, Wt alphas c = postTable level s c) (hσ : σ = s.claim)
    (h : RInv (cdom (pcsCodes shape i) h64) level.fold (pcsCodes shape i).A (pcsCodes shape i).D
      (orc shape i level) Wt alphas σ cs) : FInv shape i level h64 s alphas cs := by
  obtain ⟨-, hv⟩ := h
  rw [show level.fold - alphas.length = 0 by omega] at hv
  subst hσ
  intro U hU hag
  have := hv U hU hag
  simpa [tclaimW, claimW, hpost] using this

/-! ## The code switch -/

/-- The list of the next level at the commitments `cs`. -/
noncomputable def nextList (cs : List (ℕ × ℕ × Word)) : Finset ((Fin next.fold → Bool) → E[X]) :=
  tlist (cdom (pcsCodes shape (i + 1)) h64') (rowsOf next.fold (orc shape (i + 1) next cs))
    (pcsCodes shape (i + 1)).A (pcsCodes shape (i + 1)).D

/-- The out-of-domain value of the message of a tuple of the next level, at the point and the pad
weights `ob`. -/
noncomputable def oodOf (ob : List E × List E) (U : (Fin next.fold → Bool) → E[X]) : E :=
  oodPadValue (switchDec level next U).1 (switchDec level next U).2 (fun b ↦ ob.1.getD b 0)
    (fun j ↦ ob.2.getD j 0)

/-- **The out-of-domain sample separates the next list**: two members with distinct messages have
distinct out-of-domain values. -/
def OodSepI (cs : List (ℕ × ℕ × Word)) (ob : List E × List E) : Prop :=
  ∀ U ∈ nextList shape i next h64' cs, ∀ U' ∈ nextList shape i next h64' cs,
    switchDec level next U ≠ switchDec level next U' → oodOf level next ob U ≠ oodOf level next ob U'

/-- The folded oracle at the column of leaf `q`. -/
noncomputable def cAt (cs : List (ℕ × ℕ × Word)) (q : ℕ) : E :=
  if h : q < (pcsCodes shape i).n then foldsA alphas (orc shape i level cs) 0 ⟨q, h⟩ else 0

/-- After the next commitment. -/
def SI1 (cs : List (ℕ × ℕ × Word)) : Prop :=
  FInv shape i level h64 s alphas cs ∧ Shaped shape i level cs ∧ Shaped shape (i + 1) next cs ∧
    cs.length = i + 2

/-- After the out-of-domain point and the pad weights. -/
def SI2 (ob : List E × List E) (cs : List (ℕ × ℕ × Word)) : Prop :=
  SI1 shape i level next h64 s alphas cs ∧ ob.1.length = level.logLaneLen ∧
    ob.2.length = level.padLen ∧ OodSepI shape i level next h64' cs ob

/-- **The doom after the queries**: every member of the next list with the out-of-domain value
`y` has a lane polynomial that violates the claim after the rounds or differs from the folded
oracle at a queried leaf. -/
def QDoomI (cs : List (ℕ × ℕ × Word)) (ob : List E × List E) (y : E) (qs : List ℕ) : Prop :=
  ∀ U ∈ nextList shape i next h64' cs, oodOf level next ob U = y →
    tclaimW level.logLaneLen (fun _ ↦ postTable level s)
        (fun _ : Fin 0 → Bool ↦ switchPol level next U) ≠ s.claim ∨
      ∃ k : Fin qs.length, (switchPol level next U).eval (ofK (K.ofBits qs[k])) ≠
        cAt shape i level alphas cs qs[k]

/-- After the query positions. -/
def SI3 (ob : List E × List E) (y : E) (qs : List ℕ) (cs : List (ℕ × ℕ × Word)) : Prop :=
  SI2 shape i level next h64 h64' s alphas ob cs ∧ (∀ q ∈ qs, q < (pcsCodes shape i).n) ∧
    QDoomI shape i level next h64' s alphas cs ob y qs

/-- **The doom at the start of the next level** in the state `s'`: the state is one before its
rounds, and the next level's doom holds for its one claim. -/
def NextPre (s' : WhirState) (cs : List (ℕ × ℕ × Word)) : Prop :=
  s'.Before shape.n next ∧
    LvlPre shape (i + 1) next h64' (fun _ : Fin 1 ↦ preTable next s') (fun _ ↦ s'.claim) cs

/-- The state after the code switch, from the sample `ob`, the out-of-domain value, the positions,
`λ` and the opened leaves. -/
def switchSt (ob : List E × List E) (y : E) (qs : List ℕ) (lam : E) (leaves : List (List K)) :
    WhirState :=
  switchState level s ob.1 ob.2 lam qs (s.claim + lam * y + lam * lam *
    batchedI i (eqKernel alphas) (powers lam qs.length) leaves)

/-- The out-of-domain sample's escape, `C(L', 2) max(logLaneLen, 1)/|E|`. -/
noncomputable def eOodI : ENNReal :=
  (((pcsCodes shape (i + 1)).L.choose 2 * max level.logLaneLen 1 : ℕ) : ENNReal) / Fintype.card E

/-- The query group's escape, `((A - 1)/n)^t`. -/
noncomputable def eQueryI : ENNReal :=
  ((((pcsCodes shape i).A - 1 : ℕ) : ENNReal) / ((pcsCodes shape i).n : ENNReal)) ^
    (pcsCodes shape i).t

/-- The batching challenge's escape, `(t + 1) L'/|E|`. -/
noncomputable def eLamI : ENNReal :=
  ((((pcsCodes shape i).t + 1) * (pcsCodes shape (i + 1)).L : ℕ) : ENNReal) / Fintype.card E

variable {shape i level next h64 h64' s alphas}

/-- The query group's escape is below one. -/
theorem eQueryI_lt_one (hv : shape.Valid) (hi : i < (pcsLevels shape).length) :
    eQueryI shape i < 1 := by
  sorry -- TODO(WP-S): from `query_le` or `query_last_le`, `2^17 τ < 1`

/-- The next commitment appends the next level's word, of its shape. -/
theorem switch_commit {width : ℕ} (hwidth : width = widthAt shape (i + 1) next)
    {cs : List (ℕ × ℕ × Word)} (hI : FInvS shape i level h64 s alphas cs) {W : Word}
    (hW : WellShaped width W) :
    SI1 shape i level next h64 s alphas (cs ++ [(next.logDomain, width, W)]) := by
  obtain ⟨hF, hS, hlen⟩ := hI
  have hi : i < cs.length := by omega
  subst hwidth
  refine ⟨?_, ?_, ⟨W, ?_, hW⟩, by simp [hlen]⟩
  · have e : orc shape i level (cs ++ [(next.logDomain, widthAt shape (i + 1) next, W)]) =
        orc shape i level cs := by
      funext j v
      simp [orc, wordOf_append cs _ hi]
    rw [FInv, e]
    exact hF
  · obtain ⟨W₀, hW₀, hl⟩ := hS
    exact ⟨W₀, by rw [List.getElem?_append_left hi]; exact hW₀, hl⟩
  · rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
    rfl

open Classical in
/-- **The out-of-domain sample's escape** is at most `eOodI` (ZOOK Lemma 9.4). -/
theorem escRet_switch_ood_le (hv : shape.Valid) (hl : (pcsLevels shape)[i]? = some level)
    (hn : (pcsLevels shape)[i + 1]? = some next) (h₀ : List Ev)
    (hI : SI1 shape i level next h64 s alphas (commits h₀)) :
    escRet (fun ob h ↦ SI2 shape i level next h64 h64' s alphas ob (commits h)) h₀ []
      (sampleChallenges level.logLaneLen >>= fun oodPoint ↦
        sampleChallenges level.padLen >>= fun betas ↦ VerifierProgram.ret (oodPoint, betas)) ≤
      eOodI shape i level := by
  sorry -- TODO(WP-S): `retExp_bind`, `retExp_sampleN`, then `card_oodPadEsc_le` on `nextList`

open Classical in
/-- **The query group's escape** is at most `eQueryI`: unless the member of the next list that
the out-of-domain value names violates the claim, its lane polynomial agrees with the folded
oracle on fewer than `A` columns. -/
theorem escRet_switch_queries_le (hv : shape.Valid) (hl : (pcsLevels shape)[i]? = some level)
    (hn : (pcsLevels shape)[i + 1]? = some next) (ob : List E × List E) (y : E) (h₀ : List Ev)
    (hI : SI2 shape i level next h64 h64' s alphas ob (commits h₀)) :
    escRet (fun qs h ↦ SI3 shape i level next h64 h64' s alphas ob y qs (commits h) ∧
      qs.length = level.queries) h₀ [] (sampleQueries level.logDomain level.queries) ≤
      eQueryI shape i := by
  sorry -- TODO(WP-S): the agreement set of the named member, then `escRet_queries_le`

open Classical in
/-- **The batching challenge's escape**: at most `(t + 1) L'` values of `λ` leave the next level's
doom, the leaves being the words' at the positions. -/
theorem card_switch_lambda_le (hv : shape.Valid) (hl : (pcsLevels shape)[i]? = some level)
    (hn : (pcsLevels shape)[i + 1]? = some next) (hs : s.After shape.n level)
    (halphas : alphas.length = level.fold) (ob : List E × List E) (y : E) (qs : List ℕ)
    (cs : List (ℕ × ℕ × Word))
    (hI : SI3 shape i level next h64 h64' s alphas ob y qs cs) :
    (univ.filter fun lam : E ↦ ¬ NextPre shape i next h64'
      (switchSt i level s alphas ob y qs lam (qs.map (wordOf cs i))) cs).card ≤
      (qs.length + 1) * (pcsCodes shape (i + 1)).L := by
  sorry -- TODO(WP-S): `tclaimW_preTable_switchState`, a polynomial of degree `t + 1` in `λ`

variable (shape i level next h64 h64' s alphas) in
open Classical in
/-- **The code switch**: from the doom after the rounds, the groups escape within `τ` after their
grinds and the next level starts in its doom. -/
noncomputable def switchTailSpec {α : Type} {Post : α → List Ev → Prop} {T : ENNReal}
    (hv : shape.Valid) (hl : (pcsLevels shape)[i]? = some level)
    (hn : (pcsLevels shape)[i + 1]? = some next) (width : ℕ)
    (hwidth : width = widthAt shape (i + 1) next) (k : WhirState → List E → VerifierProgram α)
    (cont : ∀ s' betas, Spec (k s' betas)
      (fun h ↦ NextPre shape i next h64' s' (commits h)) Post pcsTau 0 T) :
    Spec (switchTail i level next width s alphas k)
      (fun h ↦ (s.After shape.n level ∧ alphas.length = level.fold) ∧
        FInvS shape i level h64 s alphas (commits h)) Post pcsTau 0 T :=
  if hp : s.After shape.n level ∧ alphas.length = level.fold then
  have hi' : i + 1 < (pcsLevels shape).length := lt_of_level hn
  have hO : eOodI shape i level ≤ pcsTau := by
    have := ood_max_le hv hi'
    rwa [code_level hl] at this
  have hQ : (2 : ENNReal)⁻¹ ^ Whir.queryGrindingBits * (eQueryI shape i + eLamI shape i) ≤
      pcsTau := query_le hv hi'
  (commitInv (T := eOodI shape i level + 0)
      (fun cs ↦ (s.After shape.n level ∧ alphas.length = level.fold) ∧
        FInvS shape i level h64 s alphas cs)
      (SI1 shape i level next h64 s alphas) _ _ _ (fun cs W hI hW ↦ switch_commit hwidth hI.2 hW)
      (by simpa using hO)).bind' fun _ ↦
  (Spec.ofNoMove (Pre := fun h ↦ SI1 shape i level next h64 s alphas (commits h))
    (Post := fun ob h ↦ SI2 shape i level next h64 h64' s alphas ob (commits h)) (T := 0)
    ((noMoves_sampleN _).bind fun _ ↦ (noMoves_sampleN _).bind fun _ ↦ NoMoves.ret _).noMove
    (lt_of_le_of_lt hO pcsTau_lt_one) fun h₀ hI ↦ escRet_switch_ood_le hv hl hn h₀ hI).bind'
      fun ob ↦
  (readInv (SI2 shape i level next h64 h64' s alphas ob) (T := 0) zero_le).bind' fun y ↦
  (grindInv (SI2 shape i level next h64 h64' s alphas ob) (b := Whir.queryGrindingBits)
    (by decide) (T := eQueryI shape i + (eLamI shape i + 0)) (by simpa using hQ)).bind' fun _ ↦
  (Spec.ofNoMove (Pre := fun h ↦ SI2 shape i level next h64 h64' s alphas ob (commits h))
    (Post := fun qs h ↦ SI3 shape i level next h64 h64' s alphas ob y qs (commits h) ∧
      qs.length = level.queries) (T := eLamI shape i + 0)
    (noMoves_sampleQueriesAux _ _ _).noMove (eQueryI_lt_one hv (lt_of_level hl))
    fun h₀ hI ↦ escRet_switch_queries_le hv hl hn ob y h₀ hI).bind' fun qs ↦
  (Spec.sampleE (Pre := fun h ↦ SI3 shape i level next h64 h64' s alphas ob y qs (commits h) ∧
      qs.length = level.queries)
    (Post := fun lam h ↦ NextPre shape i next h64'
        (switchSt i level s alphas ob y qs lam (qs.map (wordOf (commits h) i))) (commits h) ∧
      Shaped shape i level (commits h) ∧ ∀ q ∈ qs, q < (pcsCodes shape i).n) (T := 0)
    (eLamI shape i) fun h₀ hI ↦ by
      rw [eLamI, ENNReal.div_eq_inv_mul]
      refine mul_le_mul' le_rfl (Nat.cast_le.mpr ((card_le_card fun lam hlam ↦ ?_).trans
        ((card_switch_lambda_le hv hl hn hp.1 hp.2 ob y qs _ hI.1).trans (by
          rw [hI.2, PcsCode.t, code_level hl]))))
      simp only [mem_filter, mem_univ, true_and, commits_append_sample, not_and] at hlam ⊢
      exact fun h ↦ hlam h hI.1.1.1.2.1 hI.1.2.1).bind' fun lam ↦
  (Spec.queryP (Pre := fun h ↦ NextPre shape i next h64'
        (switchSt i level s alphas ob y qs lam (qs.map (wordOf (commits h) i))) (commits h) ∧
      Shaped shape i level (commits h) ∧ ∀ q ∈ qs, q < (pcsCodes shape i).n)
    (Post := fun leaves h ↦ NextPre shape i next h64'
      (switchSt i level s alphas ob y qs lam leaves) (commits h)) (T := 0) i qs
    fun h₀ rows hI hans ↦ by
      obtain ⟨hpre, ⟨W, hW, -⟩, hq⟩ := hI
      have hrows : rows = qs.map (wordOf (commits h₀) i) := by
        simp only [answer, hW, Option.map_some, Option.some.injEq] at hans
        rw [← hans, wordOf_eq hW]
        refine List.map_congr_left fun q hqm ↦ ?_
        rw [Nat.mod_eq_of_lt (by rw [← code_n hv hl]; exact hq q hqm)]
      rw [hrows]
      simpa [commits_append, commits] using hpre).bind' fun leaves ↦
  cont _ _
  else Spec.dead.mono (fun _ h ↦ hp h.1) (fun _ _ h ↦ h) le_rfl zero_le le_rfl

end Steps

end
end LeanPcs
