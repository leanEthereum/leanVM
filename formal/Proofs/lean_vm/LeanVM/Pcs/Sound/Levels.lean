module

public import LeanVM.Pcs.Sound.Spec
import LeanVM.Protocol.ToArkLib.Whir.Counting
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.CharP.Two
import Common.Log2Ceil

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

/-! ### Lanes and positions -/

/-- Entry `b` of the list of a tuple. -/
theorem getD_ofFn_fin {n : ℕ} (f : Fin n → E) (b : Fin n) : (List.ofFn f).getD b 0 = f b := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp), Option.getD_some,
    List.getElem_ofFn]

/-- With no lane bit, the lanes are lane `0`. -/
theorem rowsOf_zero {ι : Type*} (O : ℕ → ι → E) (u : Fin 0 → Bool) : rowsOf 0 O u = O 0 := by
  simp [rowsOf, bitsToNat]

/-- `N |E|^(m - 1)` of the `|E|^m` samples have probability `N/|E|`. -/
theorem inv_card_pow_mul (N : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (Fintype.card E : ENNReal)⁻¹ ^ m * ((N * Fintype.card E ^ (m - 1) : ℕ) : ENNReal) =
      (N : ENNReal) / Fintype.card E := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have h0 : (Fintype.card E : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have ht : (Fintype.card E : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [Nat.add_sub_cancel, pow_succ, Nat.cast_mul, Nat.cast_pow, div_eq_mul_inv]
  calc _ = (N : ENNReal) * (Fintype.card E : ENNReal)⁻¹ *
        ((Fintype.card E : ENNReal)⁻¹ ^ k * (Fintype.card E : ENNReal) ^ k) := by ring
    _ = _ := by rw [← mul_pow, ENNReal.inv_mul_cancel h0 ht, one_pow, mul_one]

/-- The out-of-domain point of a level of a valid shape has at most `64` coordinates. -/
theorem logLaneLen_le (hv : shape.Valid) (hl : (pcsLevels shape)[i]? = some level) :
    level.logLaneLen ≤ 64 := by
  have hb := (pcsLevels_facts hv).2.level_bounds level (List.mem_of_getElem? hl)
  rw [Level.logLaneLen, LeanVM.log2Ceil_eq_clog]
  exact (Nat.clog_le_of_le_pow hb.2.2.2.2.2.1.le).trans hb.2.2.2.2.1

/-- **The lane polynomial has degree at most `D`.** -/
theorem natDegree_polyOf_lane (hv : shape.Valid) (hl : (pcsLevels shape)[i]? = some level)
    {lane : List E} (h : lane.length = level.laneLen) :
    (polyOf (toCoefficientOrder level lane)).natDegree ≤ (pcsCodes shape i).D := by
  have hb := (pcsLevels_facts hv).2.level_bounds level (List.mem_of_getElem? hl)
  have hd := natDegree_polyOf_le (toCoefficientOrder level lane) (by
    rw [length_toCoefficientOrder level _ h]
    exact hb.2.2.2.2.2.1.le.trans (Nat.pow_le_pow_right (by norm_num) hb.2.2.2.2.1))
  rw [length_toCoefficientOrder level _ h] at hd
  have := level.two_pow_mainVars_lt_laneLen
  rw [D_eq hv (lt_of_level hl), code_level hl]
  omega

/-- **The verifier's value of a lane at a leaf** is the value of its polynomial at the leaf's
point. -/
theorem novelEval_lane (hv : shape.Valid) (hl : (pcsLevels shape)[i]? = some level)
    {lane : List E} (h : lane.length = level.laneLen) (x : ℕ) :
    novelEval (toCoefficientOrder level lane) (subspaceAtLeaf level x) =
      (polyOf (toCoefficientOrder level lane)).eval (ofK (K.ofBits x)) := by
  have h1 := level.mainVars_lt_logLaneLen
  have h64 := logLaneLen_le hv hl
  rw [subspaceAtLeaf, novelEval_eq (by omega) _ (by
    rw [length_toCoefficientOrder level _ h, Nat.sub_add_cancel (by omega)]
    exact level.laneLen_le)]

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
  have h : (2 : ENNReal)⁻¹ ^ 17 * eQueryI shape i ≤ pcsTau := by
    rcases Nat.lt_or_ge (i + 1) (pcsLevels shape).length with hi' | hi'
    · exact (mul_le_mul' le_rfl le_self_add).trans (query_le hv hi')
    · exact query_last_le hv (by omega)
  have hτ : pcsTau ≤ (2 : ENNReal)⁻¹ ^ 17 * 2⁻¹ ^ 111 :=
    calc pcsTau ≤ pcsTau + 2⁻¹ ^ 131 := le_self_add
      _ = 2⁻¹ ^ (17 + 111) := pcsTau_add
      _ = _ := pow_add _ _ _
  calc eQueryI shape i = 2 ^ 17 * (2⁻¹ ^ 17 * eQueryI shape i) := by
        rw [← mul_assoc, inv_two_pow_cancel, one_mul]
    _ ≤ 2 ^ 17 * (2⁻¹ ^ 17 * 2⁻¹ ^ 111) := mul_le_mul' le_rfl (h.trans hτ)
    _ = 2⁻¹ ^ 111 := by rw [← mul_assoc, inv_two_pow_cancel, one_mul]
    _ < 1 := by
        rw [← ENNReal.inv_pow, ENNReal.inv_lt_one]
        exact_mod_cast (show (1 : ℕ) < 2 ^ 111 by norm_num)

/-- **The positions' escape** from a predicate of the positions and the commitments: if the
positions breaking it, in range and `t` of them, all lie in a set of fewer than `A` columns, its
escape is at most `((A - 1)/n)^t`. -/
theorem escRet_positions_le (hv : shape.Valid) (hl : (pcsLevels shape)[i]? = some level)
    (Q : List ℕ → List (ℕ × ℕ × Word) → Prop) (h₀ : List Ev)
    (S : Finset (Fin (pcsCodes shape i).n)) (hS : S.card + 1 ≤ (pcsCodes shape i).A)
    (hQ : ∀ qs : List ℕ, (∀ q ∈ qs, q < (pcsCodes shape i).n) → qs.length = level.queries →
      ¬ Q qs (commits h₀) → ∀ q ∈ qs, ∀ h : q < (pcsCodes shape i).n,
        (⟨q, h⟩ : Fin (pcsCodes shape i).n) ∈ S) :
    escRet (fun qs h ↦ Q qs (commits h)) h₀ [] (sampleQueries level.logDomain level.queries) ≤
      eQueryI shape i := by
  classical
  have hi := lt_of_level hl
  have hlog : (pcsCodes shape i).cert.logN = level.logDomain := by
    rw [(level_facts hv hi).2.1, code_level hl]
  have hb := (pcsLevels_facts hv).2.level_bounds level (List.mem_of_getElem? hl)
  have h1 : 1 ≤ level.logDomain := Nat.pos_of_ne_zero fun h0 ↦ by
    have := hb.2.2.2.2.2.1
    rw [h0] at this
    have := level.two_pow_mainVars_lt_laneLen
    have := Nat.one_le_two_pow (n := level.mainVars)
    omega
  have h192 : level.logDomain ≤ 192 := hb.2.2.2.2.1.trans (by norm_num)
  rw [← hlog] at h1 h192 ⊢
  refine (escRet_queries_le Q _ level.queries h1 h192 h₀
    (fun j ↦ ∃ h : j < (pcsCodes shape i).n, (⟨j, h⟩ : Fin (pcsCodes shape i).n) ∈ S)
    fun qs hqs hlen hQ' q hq ↦ ⟨hqs q hq, hQ qs hqs hlen hQ' q hq (hqs q hq)⟩).trans ?_
  have hcard : (univ.filter fun j : Fin (2 ^ (pcsCodes shape i).cert.logN) ↦
      ∃ h : (j : ℕ) < (pcsCodes shape i).n, (⟨j, h⟩ : Fin (pcsCodes shape i).n) ∈ S).card ≤
      (pcsCodes shape i).A - 1 := by
    refine le_trans (card_le_card fun j hj ↦ ?_) (by omega : S.card ≤ (pcsCodes shape i).A - 1)
    obtain ⟨-, h, hjS⟩ := mem_filter.mp hj
    exact hjS
  rw [eQueryI, PcsCode.t, code_level hl,
    show (((pcsCodes shape i).n : ℕ) : ENNReal) = 2 ^ (pcsCodes shape i).cert.logN by
      simp [PcsCode.n, PcsCert.n]]
  gcongr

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
theorem escRet_switch_ood_le (hv : shape.Valid) (hn : (pcsLevels shape)[i + 1]? = some next)
    (h₀ : List Ev)
    (hI : SI1 shape i level next h64 s alphas (commits h₀)) :
    escRet (fun ob h ↦ SI2 shape i level next h64 h64' s alphas ob (commits h)) h₀ []
      (sampleChallenges level.logLaneLen >>= fun oodPoint ↦
        sampleChallenges level.padLen >>= fun betas ↦ VerifierProgram.ret (oodPoint, betas)) ≤
      eOodI shape i level := by
  have hμ : 1 ≤ level.logLaneLen := by have := level.mainVars_lt_logLaneLen; omega
  let G : List E × List E → ENNReal := fun ob ↦
    if SI2 shape i level next h64 h64' s alphas ob (commits h₀) then 0 else 1
  let bad := univ.filter fun ob : (Fin level.logLaneLen → E) × (Fin level.padLen → E) ↦
    ∃ U ∈ nextList shape i next h64' (commits h₀), ∃ U' ∈ nextList shape i next h64' (commits h₀),
      switchDec level next U ≠ switchDec level next U' ∧
      oodPadValue (switchDec level next U).1 (switchDec level next U).2 ob.1 ob.2 =
        oodPadValue (switchDec level next U').1 (switchDec level next U').2 ob.1 ob.2
  have hG : ∀ f g, G (List.ofFn f, List.ofFn g) ≤ if (f, g) ∈ bad then 1 else 0 := by
    intro f g
    by_cases hq : SI2 shape i level next h64 h64' s alphas (List.ofFn f, List.ofFn g) (commits h₀)
    · simp [G, hq]
    · have hb : (f, g) ∈ bad := by
        simp only [bad, mem_filter, mem_univ, true_and]
        by_contra hno
        refine hq ⟨hI, by simp, by simp, fun U hU U' hU' hne heq ↦ hno ⟨U, hU, U', hU', hne, ?_⟩⟩
        simpa [oodOf, getD_ofFn_fin] using heq
      simp [G, hq, hb]
  have hexp : escRet (fun ob h ↦ SI2 shape i level next h64 h64' s alphas ob (commits h)) h₀ []
      (sampleChallenges level.logLaneLen >>= fun oodPoint ↦
        sampleChallenges level.padLen >>= fun betas ↦ VerifierProgram.ret (oodPoint, betas)) =
      (Fintype.card E : ENNReal)⁻¹ ^ level.logLaneLen * ∑ f : Fin level.logLaneLen → E,
        (Fintype.card E : ENNReal)⁻¹ ^ level.padLen * ∑ g : Fin level.padLen → E,
          G (List.ofFn f, List.ofFn g) := by
    unfold escRet
    rw [retExp_commits (fun ob cs ↦
      if SI2 shape i level next h64 h64' s alphas ob cs then (0 : ENNReal) else 1), List.append_nil]
    change retExp (fun ob _ ↦ G ob) h₀ [] ((sampleChallenges level.logLaneLen).bind fun o ↦
      (sampleChallenges level.padLen).bind fun β ↦ VerifierProgram.ret (o, β)) = _
    rw [retExp_bind]
    have hin : (fun o (h : List Ev) ↦ retExp (fun ob _ ↦ G ob) h []
        ((sampleChallenges level.padLen).bind fun β ↦ VerifierProgram.ret (o, β))) =
        fun o _ ↦ (Fintype.card E : ENNReal)⁻¹ ^ level.padLen *
          ∑ g : Fin level.padLen → E, G (o, List.ofFn g) := by
      funext o h
      rw [retExp_bind]
      have hret : (fun β (h' : List Ev) ↦ retExp (fun ob _ ↦ G ob) h' []
          (VerifierProgram.ret (o, β))) = fun β _ ↦ G (o, β) := by
        funext β h'
        simp [retExp]
      rw [hret, retExp_sampleN]
    rw [hin, retExp_sampleN]
  rw [hexp]
  calc _ ≤ (Fintype.card E : ENNReal)⁻¹ ^ level.logLaneLen * ∑ f : Fin level.logLaneLen → E,
        (Fintype.card E : ENNReal)⁻¹ ^ level.padLen * ∑ g : Fin level.padLen → E,
          (if (f, g) ∈ bad then (1 : ENNReal) else 0) := by
        gcongr
        exact hG _ _
    _ = (Fintype.card E : ENNReal)⁻¹ ^ (level.logLaneLen + level.padLen) * bad.card := by
        rw [← Finset.mul_sum, ← mul_assoc, ← pow_add, ← Fintype.sum_prod_type', Finset.sum_boole]
        simp
    _ ≤ (Fintype.card E : ENNReal)⁻¹ ^ (level.logLaneLen + level.padLen) *
          (((pcsCodes shape (i + 1)).L.choose 2 * max level.logLaneLen 1 *
            Fintype.card E ^ (level.logLaneLen + level.padLen - 1) : ℕ) : ENNReal) := by
        gcongr
        rw [mul_assoc]
        exact (card_oodPadEsc_le _ (switchDec level next)).trans (Nat.mul_le_mul_right _
          (Nat.choose_le_choose 2 (card_tlist_le hv (lt_of_level hn) _ _)))
    _ = eOodI shape i level := by rw [inv_card_pow_mul _ (by omega), eOodI]

open Classical in
/-- **The query step** (ZOOK Theorem 9.8, the query message). Let every polynomial of degree at
most `D` close to the folded oracle violate the claim after the rounds, and the out-of-domain
sample separate the next list. The positions that break `QDoomI` all lie in a set of at most
`A - 1` columns: the agreement set of the lane polynomial of the one message consistent with the
out-of-domain value. -/
theorem exists_agreeSetI (hv : shape.Valid) (hl : (pcsLevels shape)[i]? = some level)
    (cs : List (ℕ × ℕ × Word)) (ob : List E × List E) (y : E)
    (hF : FInv shape i level h64 s alphas cs) (hsep : OodSepI shape i level next h64' cs ob) :
    ∃ S : Finset (Fin (pcsCodes shape i).n), S.card + 1 ≤ (pcsCodes shape i).A ∧
      ∀ qs : List ℕ, ¬ QDoomI shape i level next h64' s alphas cs ob y qs →
        ∀ q ∈ qs, ∀ h : q < (pcsCodes shape i).n, (⟨q, h⟩ : Fin (pcsCodes shape i).n) ∈ S := by
  have hA : 1 ≤ (pcsCodes shape i).A := by have := D_lt_A hv (lt_of_level hl); omega
  by_cases hex : ∃ U ∈ nextList shape i next h64' cs, oodOf level next ob U = y
  · obtain ⟨U₀, hU₀, ho⟩ := hex
    -- The one message consistent with the answer, as a lane polynomial.
    have huniq : ∀ U ∈ nextList shape i next h64' cs, oodOf level next ob U = y →
        switchPol level next U = switchPol level next U₀ := fun U hU h₁ ↦ by
      refine switchPol_eq_of_dec level.laneLen_le ?_
      by_contra hne
      exact hsep U hU U₀ hU₀ hne (h₁.trans ho.symm)
    have hdeg : DegLE (pcsCodes shape i).D (fun _ : Fin 0 → Bool ↦ switchPol level next U₀) :=
      fun _ ↦ natDegree_polyOf_lane hv hl (by simp [switchF])
    set S := agreeT (cdom (pcsCodes shape i) h64)
      (fun _ : Fin 0 → Bool ↦ switchPol level next U₀)
      (rowsOf 0 (foldsA alphas (orc shape i level cs))) with hSdef
    by_cases hS : (pcsCodes shape i).A ≤ S.card
    · -- It is close, so it violates the claim, and so does every member: no escape.
      have hviol := hF _ hdeg hS
      refine ⟨∅, by simpa using hA, fun qs hqs ↦ absurd (fun U hU h₁ ↦ ?_) hqs⟩
      rw [huniq U hU h₁]
      exact Or.inl hviol
    · refine ⟨S, by omega, fun qs hqs q hq hlt ↦ ?_⟩
      simp only [QDoomI, not_forall, not_or, not_not, not_exists, ne_eq] at hqs
      obtain ⟨U, hU, h₁, -, hall⟩ := hqs
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
      have he := hall ⟨k, hk⟩
      rw [huniq U hU h₁] at he
      have hc : cAt shape i level alphas cs qs[k] =
          foldsA alphas (orc shape i level cs) 0 ⟨qs[k], hlt⟩ := dite_eq_left hlt
      rw [hSdef, mem_agreeT]
      intro r
      rw [rowsOf_zero]
      exact he.trans hc
  · refine ⟨∅, by simpa using hA, fun qs hqs ↦ absurd (fun U hU h₁ ↦ ?_) hqs⟩
    exact absurd ⟨U, hU, h₁⟩ hex

open Classical in
/-- **The query group's escape** is at most `eQueryI`: unless the member of the next list that
the out-of-domain value names violates the claim, its lane polynomial agrees with the folded
oracle on fewer than `A` columns. -/
theorem escRet_switch_queries_le (hv : shape.Valid) (hl : (pcsLevels shape)[i]? = some level)
    (ob : List E × List E) (y : E) (h₀ : List Ev)
    (hI : SI2 shape i level next h64 h64' s alphas ob (commits h₀)) :
    escRet (fun qs h ↦ SI3 shape i level next h64 h64' s alphas ob y qs (commits h) ∧
      qs.length = level.queries) h₀ [] (sampleQueries level.logDomain level.queries) ≤
      eQueryI shape i := by
  obtain ⟨hI1, ho, hb, hsep⟩ := hI
  obtain ⟨S, hScard, hSq⟩ := exists_agreeSetI hv hl (commits h₀) ob y hI1.1 hsep
  exact escRet_positions_le hv hl (fun qs cs ↦
    SI3 shape i level next h64 h64' s alphas ob y qs cs ∧ qs.length = level.queries) h₀ S hScard
    fun qs hqs hlen hQ ↦ hSq qs fun hD ↦ hQ ⟨⟨⟨hI1, ho, hb, hsep⟩, hqs, hD⟩, hlen⟩

/-- **The verifier's batch of the opened leaves** is `Σ_k λ^k c'(q_k)`, with `c'` the folded
oracle, at a level before the last. -/
theorem batchedI_eq (hv : shape.Valid) (hl : (pcsLevels shape)[i]? = some level)
    (hi' : i + 1 < (pcsLevels shape).length) (halphas : alphas.length = level.fold)
    {cs : List (ℕ × ℕ × Word)} (hS : Shaped shape i level cs) {qs : List ℕ}
    (hqs : ∀ q ∈ qs, q < (pcsCodes shape i).n) (lam : E) :
    batchedI i (eqKernel alphas) (powers lam qs.length) (qs.map (wordOf cs i)) =
      ∑ k : Fin qs.length, lam ^ (k : ℕ) * cAt shape i level alphas cs qs[k] := by
  rw [← sum_zip_powers]
  unfold batchedI
  rw [sumE_zipWith_map
    (fun leaf ↦ dot (eqKernel alphas) (if i = 0 then leaf.map ofK else extRow leaf))
    (wordOf cs i) qs _ (length_powers _ _)]
  refine congrArg List.sum (List.map_congr_left fun wq hwq ↦ ?_)
  have hlt := hqs _ (List.of_mem_zip hwq).2
  obtain ⟨W, hW, hlen⟩ := hS
  have hleaf : (wordOf cs i wq.2).length = widthAt shape i level := by
    rw [wordOf_eq hW]
    exact hlen _
  -- Before the last level the lanes are the whole leaf.
  have hlanes : (if i = 0 then (wordOf cs i wq.2).map ofK else extRow (wordOf cs i wq.2)) =
      lanesAt i level (wordOf cs i wq.2) := by
    by_cases h0 : i = 0
    · rw [lanesAt, ite_eq_left h0, ite_eq_left h0]
    · rw [lanesAt, ite_eq_right h0, ite_eq_right h0, List.take_of_length_le (by
        rw [hleaf, widthAt, ite_eq_right h0, ite_eq_right (by omega)]
        omega)]
  have hrow : (lanesAt i level (wordOf cs i wq.2)).length = 2 ^ alphas.length := by
    rw [halphas]
    by_cases h0 : i = 0
    · subst h0
      have hfirst := ((pcsLevels_facts hv).2.first level (by
        rw [Option.mem_def, List.head?_eq_getElem?]
        exact hl)).2.1
      rw [lanesAt, ite_eq_left rfl, List.length_map, hleaf, widthAt, ite_eq_left rfl, Shape.lanes, hfirst]
    · rw [lanesAt, ite_eq_right h0]
      exact length_extRow _ _ (by
        rw [List.length_take, hleaf, widthAt, ite_eq_right h0, ite_eq_right (by omega)]
        omega)
  simp only [cAt, hlt, ↓reduceDIte]
  rw [hlanes, dot_eqKernel_eq_foldsC alphas _ hrow]
  rfl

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
  obtain ⟨⟨⟨hF, hS, hS', hlen⟩, ho, hb, hsep⟩, hqs, hQ⟩ := hI
  have hsw : level.Switch next := (pcsLevels_facts hv).2.switch hl hn
  have hD' : (pcsCodes shape (i + 1)).D = next.laneLen - 1 := by
    rw [D_eq hv (lt_of_level hn), code_level hn]
  have hbatch := fun lam : E ↦ batchedI_eq hv hl (lt_of_level hn) halphas hS hqs lam
  refine (card_le_card fun lam hlam ↦ ?_).trans ((card_filter_exists_le
    (nextList shape i next h64' cs) (fun U (lam : E) ↦
      (tclaimW level.logLaneLen (fun _ ↦ postTable level s)
          (fun _ : Fin 0 → Bool ↦ switchPol level next U) - s.claim) +
        lam * (oodPadValue (switchDec level next U).1 (switchDec level next U).2
          (fun b ↦ ob.1.getD b 0) (fun j ↦ ob.2.getD j 0) - y) +
        lam * lam * ∑ k : Fin qs.length, lam ^ (k : ℕ) *
          ((switchPol level next U).eval (ofK (K.ofBits qs[k])) -
            cAt shape i level alphas cs qs[k]) = 0)
    (N := qs.length + 1) fun U hU ↦ ?_).trans
    (by rw [mul_comm]; exact Nat.mul_le_mul_left _ (card_tlist_le hv (lt_of_level hn) _ _)))
  · simp only [mem_filter, mem_univ, true_and] at hlam ⊢
    by_contra hno
    refine hlam ⟨switchState_before hs hsw ho hb _ _ _,
      ⟨fun U hU hag ↦ ⟨0, fun heq ↦ hno ⟨U, (mem_tlist _ _ _ _ _).mpr ⟨hU, hag⟩, ?_⟩⟩, hS', hlen⟩⟩
    have hid := tclaimW_preTable_switchState hv hl hn hs ho hb lam qs
      (s.claim + lam * y + lam * lam *
        batchedI i (eqKernel alphas) (powers lam qs.length) (qs.map (wordOf cs i))) U
      (by rw [← hD']; exact hU)
    have heq' : tclaimW next.logLaneLen
        (preTable next (switchSt i level s alphas ob y qs lam (qs.map (wordOf cs i)))) U =
        s.claim + lam * y + lam * lam *
          batchedI i (eqKernel alphas) (powers lam qs.length) (qs.map (wordOf cs i)) := heq
    rw [switchSt, hid, hbatch] at heq'
    simp only [mul_sub, Finset.sum_sub_distrib]
    linear_combination heq'
  · have hne : ∃ t, (Fin.cons (tclaimW level.logLaneLen (fun _ ↦ postTable level s)
          (fun _ : Fin 0 → Bool ↦ switchPol level next U) - s.claim)
        (Fin.cons (oodPadValue (switchDec level next U).1 (switchDec level next U).2
          (fun b ↦ ob.1.getD b 0) (fun j ↦ ob.2.getD j 0) - y)
          fun k : Fin qs.length ↦ (switchPol level next U).eval (ofK (K.ofBits qs[k])) -
            cAt shape i level alphas cs qs[k]) : Fin (qs.length + 2) → E) t ≠ 0 := by
      by_cases h1 : oodOf level next ob U = y
      · rcases hQ U hU h1 with h0 | ⟨k, hk⟩
        · exact ⟨0, by simpa [sub_eq_zero] using h0⟩
        · exact ⟨k.succ.succ, by simpa [sub_eq_zero] using hk⟩
      · exact ⟨Fin.succ 0, by simpa [sub_eq_zero, oodOf] using h1⟩
    refine (card_le_card fun lam hlam ↦ ?_).trans
      ((card_powerBatch_eq_zero_le _ hne).trans (by omega))
    simp only [mem_filter, mem_univ, true_and] at hlam ⊢
    rewrite [sum_cons_cons]
    exact hlam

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
    (lt_of_le_of_lt hO pcsTau_lt_one) fun h₀ hI ↦ escRet_switch_ood_le hv hn h₀ hI).bind'
      fun ob ↦
  (readInv (SI2 shape i level next h64 h64' s alphas ob) (T := 0) zero_le).bind' fun y ↦
  (grindInv (SI2 shape i level next h64 h64' s alphas ob) (b := Whir.queryGrindingBits)
    (by decide) (T := eQueryI shape i + (eLamI shape i + 0)) (by simpa using hQ)).bind' fun _ ↦
  (Spec.ofNoMove (Pre := fun h ↦ SI2 shape i level next h64 h64' s alphas ob (commits h))
    (Post := fun qs h ↦ SI3 shape i level next h64 h64' s alphas ob y qs (commits h) ∧
      qs.length = level.queries) (T := eLamI shape i + 0)
    (noMoves_sampleQueriesAux _ _ _).noMove (eQueryI_lt_one hv (lt_of_level hl))
    fun h₀ hI ↦ escRet_switch_queries_le hv hl ob y h₀ hI).bind' fun qs ↦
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

/-! ## The base case -/

section Base

variable (shape : Shape) (i : ℕ) (level : Level) (h64 : (pcsCodes shape i).cert.logN ≤ 64)
  (s : WhirState) (alphas : List E)

/-- **The mask lane** `g` of the last level: the three words after the lanes of each leaf. -/
def maskLane (cs : List (ℕ × ℕ × Word)) : Fin (pcsCodes shape i).n → E :=
  fun v ↦ (extRow ((wordOf cs i v).drop (3 * 2 ^ level.fold))).getD 0 0

/-- **The doom after `γ*`** (ZOOK Lemma 7.4): every polynomial of degree at most `D` agreeing with
`g + γ* F` on at least `A` columns violates the table after the rounds and `μ* + γ* μ'`. -/
def GInv (γ μStar : E) (cs : List (ℕ × ℕ × Word)) : Prop :=
  TViolW level.logLaneLen (cdom (pcsCodes shape i) h64)
    (fun u x ↦ maskLane shape i level cs x +
      γ * rowsOf 0 (foldsA alphas (orc shape i level cs)) u x)
    (fun _ ↦ postTable level s) (μStar + γ * s.claim) (pcsCodes shape i).A (pcsCodes shape i).D

/-- **A queried leaf fails the completion check**: the leaves that commitment `i` holds at `qs`
fail `maskCheck`. -/
def XB (γ : E) (answer : List E) (qs : List ℕ) (cs : List (ℕ × ℕ × Word)) : Prop :=
  i < cs.length ∧ ∀ rows, (cs[i]?.map fun c ↦ qs.map fun p ↦ c.2.2 (p % 2 ^ c.1)) = some rows →
    ¬ maskCheck level (eqKernel alphas) γ answer qs rows

/-- `γ*`'s escape, `(L + exc)/|E|`. -/
noncomputable def eGammaI : ENNReal :=
  (((pcsCodes shape i).L + (pcsCodes shape i).exc : ℕ) : ENNReal) / Fintype.card E

variable {shape i level h64 s alphas}

theorem xb_append {γ : E} {answer : List E} {qs : List ℕ} {cs : List (ℕ × ℕ × Word)}
    (l : List (ℕ × ℕ × Word)) (h : XB i level alphas γ answer qs cs) :
    XB i level alphas γ answer qs (cs ++ l) :=
  ⟨by simp; have := h.1; omega, by rw [List.getElem?_append_left h.1]; exact h.2⟩

open Classical in
/-- **`γ*`'s escapes**: at most `L + exc` values leave the doom of the line. -/
theorem card_base_gamma_le (hv : shape.Valid) (hi : i < (pcsLevels shape).length) (μStar : E)
    (cs : List (ℕ × ℕ × Word)) (hF : FInv shape i level h64 s alphas cs) :
    (univ.filter fun γ : E ↦ ¬ GInv shape i level h64 s alphas γ μStar cs).card ≤
      (pcsCodes shape i).L + (pcsCodes shape i).exc :=
  (card_gammaEsc_le (cdom (pcsCodes shape i) h64) (fun _ : Fin 0 → Bool ↦ maskLane shape i level cs)
    (rowsOf 0 (foldsA alphas (orc shape i level cs))) _ _ (fun _ ↦ postTable level s) s.claim μStar
    ((foldExact hv hi _ _ _).mono (by simp)) hF).trans
    (Nat.add_le_add (card_tlist_le hv hi _ _) le_rfl)

/-- **The mask lane of a completed leaf** at the last level: the leaf's last three words are the
value of the disclosed lane's polynomial plus `γ*` times the fold of its lanes. -/
theorem maskLane_of_complete (hv : shape.Valid) (hl : (pcsLevels shape)[i]? = some level)
    (hlast : i + 1 = (pcsLevels shape).length) (halphas : alphas.length = level.fold) (γ : E)
    {answer : List E} (hans : answer.length = level.laneLen) {cs : List (ℕ × ℕ × Word)}
    (hS : Shaped shape i level cs) (q : Fin (pcsCodes shape i).n)
    (hm : wordOf cs i q = completeLeaf level (eqKernel alphas) γ answer q
      ((wordOf cs i q).take (3 * 2 ^ level.fold))) :
    maskLane shape i level cs q =
      (polyOf (toCoefficientOrder level answer)).eval (cdom (pcsCodes shape i) h64 q) +
        γ * foldsA alphas (orc shape i level cs) 0 q := by
  obtain ⟨W, hW, hlen⟩ := hS
  have hi0 : i ≠ 0 := by have := (pcsLevels_facts hv).2.three_le_length; omega
  have hleaf : (wordOf cs i q).length = 3 * 2 ^ level.fold + 3 := by
    rw [wordOf_eq hW]
    exact (hlen _).trans (by rw [widthAt, ite_eq_right hi0, ite_eq_left hlast])
  have htake : ((wordOf cs i q).take (3 * 2 ^ level.fold)).length = 3 * 2 ^ level.fold := by
    rw [List.length_take, hleaf]
    omega
  have hlanes : lanesAt i level (wordOf cs i q) =
      extRow ((wordOf cs i q).take (3 * 2 ^ level.fold)) := ite_eq_right hi0
  have hfold : foldsA alphas (orc shape i level cs) 0 q =
      dot (eqKernel alphas) (extRow ((wordOf cs i q).take (3 * 2 ^ level.fold))) := by
    rw [dot_eqKernel_eq_foldsC alphas _ (by rw [halphas]; exact length_extRow _ _ htake), ← hlanes]
    rfl
  have hdrop := congrArg (List.drop (3 * 2 ^ level.fold)) hm
  simp only [completeLeaf] at hdrop
  rw [List.drop_left' htake] at hdrop
  show (extRow ((wordOf cs i q).drop (3 * 2 ^ level.fold))).getD 0 0 =
    (polyOf (toCoefficientOrder level answer)).eval (ofK (K.ofBits q)) +
      γ * foldsA alphas (orc shape i level cs) 0 q
  rw [hdrop, hfold, ← novelEval_lane hv hl hans q]
  rfl

open Classical in
/-- **The base case's query step** (ZOOK Lemma 7.4, the query message). From the doom of the line
`g + γ* F`, the positions that leave neither the tail sumcheck's doom nor a leaf that fails
`maskCheck` all lie in a set of at most `A - 1` columns: the agreement set of the disclosed lane's
polynomial with `g + γ* F`. -/
theorem exists_agreeSet_base (hv : shape.Valid) (hl : (pcsLevels shape)[i]? = some level)
    (hlast : i + 1 = (pcsLevels shape).length) (hs : s.After shape.n level)
    (halphas : alphas.length = level.fold) (γ μStar : E) {answer : List E}
    (hans : answer.length = level.laneLen) {cs : List (ℕ × ℕ × Word)}
    (hG : GInv shape i level h64 s alphas γ μStar cs) (hS : Shaped shape i level cs) :
    ∃ S : Finset (Fin (pcsCodes shape i).n), S.card + 1 ≤ (pcsCodes shape i).A ∧
      ∀ qs : List ℕ, (∀ q ∈ qs, q < (pcsCodes shape i).n) →
        ¬ (TailInv s.mainWeightAt (answer.take (2 ^ level.mainVars)) [] level.mainVars
            (μStar + γ * s.claim + dot s.auxWeight (answer.drop (2 ^ level.mainVars))) ∨
          XB i level alphas γ answer qs cs) →
        ∀ q ∈ qs, ∀ h : q < (pcsCodes shape i).n, (⟨q, h⟩ : Fin (pcsCodes shape i).n) ∈ S := by
  have hi := lt_of_level hl
  have hA : 1 ≤ (pcsCodes shape i).A := by have := D_lt_A hv hi; omega
  have hdeg : DegLE (pcsCodes shape i).D
      (fun _ : Fin 0 → Bool ↦ polyOf (toCoefficientOrder level answer)) :=
    fun _ ↦ natDegree_polyOf_lane hv hl hans
  set S := agreeT (cdom (pcsCodes shape i) h64)
    (fun _ : Fin 0 → Bool ↦ polyOf (toCoefficientOrder level answer))
    (fun u x ↦ maskLane shape i level cs x +
      γ * rowsOf 0 (foldsA alphas (orc shape i level cs)) u x) with hSdef
  by_cases hSc : (pcsCodes shape i).A ≤ S.card
  · -- The lane is close to the line, so it violates the claim: the tail sumcheck's doom.
    have hne := hG _ hdeg hSc
    rw [tclaimW_postTable_polyOf hv hl hs hans] at hne
    refine ⟨∅, by simpa using hA, fun qs _ hno ↦ absurd (Or.inl ⟨?_, ?_, ?_⟩) hno⟩
    · have := level.two_pow_mainVars_lt_laneLen
      rw [List.length_take, hans, List.length_nil, zero_add]
      omega
    · have := s.isMultiaffine_mainWeightAt hs.glued (by have := hs.vars; omega)
      rwa [List.length_nil, zero_add, show level.mainVars = shape.n - s.alphas.length by
        have := hs.vars; omega]
    · rw [claimSum_msg0]
      intro heq
      have heq' : ∑ u : Fin level.mainVars → Bool, s.mainWeightAt (bitsL u) *
          (answer.take (2 ^ level.mainVars)).getD (bitsToNat u) 0 =
          μStar + γ * s.claim + dot s.auxWeight (answer.drop (2 ^ level.mainVars)) := heq
      refine hne ?_
      rw [heq', add_assoc, CharTwo.add_self_eq_zero, add_zero]
  · refine ⟨S, by omega, fun qs hqs hno q hq hlt ↦ ?_⟩
    obtain ⟨W, hW, hlen⟩ := hS
    have hlog : (pcsCodes shape i).cert.logN = level.logDomain := by
      rw [(level_facts hv hi).2.1, code_level hl]
    -- The leaves pass `maskCheck`.
    have hcheck : maskCheck level (eqKernel alphas) γ answer qs
        (qs.map fun p ↦ W (p % 2 ^ level.logDomain)) := by
      by_contra hc
      refine hno (Or.inr ⟨(List.getElem?_eq_some_iff.mp hW).1, fun rows hrows hm ↦ hc ?_⟩)
      simp only [hW, Option.map_some, Option.some.injEq] at hrows
      rwa [hrows]
    have hmod : q % 2 ^ level.logDomain = q := Nat.mod_eq_of_lt (by rw [← hlog]; exact hlt)
    have hw : wordOf cs i = W := wordOf_eq hW
    have hm := hcheck _ (mem_zip_map_self (fun p ↦ W (p % 2 ^ level.logDomain)) hq)
    simp only [hmod] at hm
    rw [← hw] at hm
    have hmask := maskLane_of_complete (h64 := h64) hv hl hlast halphas γ hans ⟨W, hW, hlen⟩
      ⟨q, hlt⟩ hm
    rw [hSdef, mem_agreeT]
    intro r
    rw [hmask, rowsOf_zero, add_assoc, CharTwo.add_self_eq_zero, add_zero]

open Classical in
/-- **The base case's query group**: unless the disclosed lane violates the claim, which is the
tail sumcheck's doom, its polynomial agrees with `g + γ* F` on fewer than `A` columns, and a
position off the agreement set opens a leaf that fails `maskCheck`. -/
theorem escRet_base_queries_le (hv : shape.Valid) (hl : (pcsLevels shape)[i]? = some level)
    (hlast : i + 1 = (pcsLevels shape).length) (hs : s.After shape.n level)
    (halphas : alphas.length = level.fold) (γ μStar : E) (answer : List E) (h₀ : List Ev)
    (hI : answer.length = level.laneLen ∧ GInv shape i level h64 s alphas γ μStar (commits h₀) ∧
      Shaped shape i level (commits h₀)) :
    escRet (fun qs h ↦ TailInv s.mainWeightAt (answer.take (2 ^ level.mainVars)) []
        level.mainVars (μStar + γ * s.claim + dot s.auxWeight (answer.drop (2 ^ level.mainVars))) ∨
      XB i level alphas γ answer qs (commits h)) h₀ []
      (sampleQueries level.logDomain level.queries) ≤ eQueryI shape i := by
  obtain ⟨hans, hG, hS⟩ := hI
  obtain ⟨S, hScard, hSq⟩ := exists_agreeSet_base hv hl hlast hs halphas γ μStar hans hG hS
  exact escRet_positions_le hv hl (fun qs cs ↦
    TailInv s.mainWeightAt (answer.take (2 ^ level.mainVars)) [] level.mainVars
        (μStar + γ * s.claim + dot s.auxWeight (answer.drop (2 ^ level.mainVars))) ∨
      XB i level alphas γ answer qs cs) h₀ S hScard fun qs hqs _ hQ ↦ hSq qs hqs hQ

variable (shape i level h64 s alphas) in
open Classical in
/-- **The base case**: from the doom after the rounds, `γ*`, the query group after its grind and
the tail rounds escape within `τ`, and the terminal check or `maskCheck` rejects. -/
noncomputable def baseTailSpec (hv : shape.Valid) (hl : (pcsLevels shape)[i]? = some level)
    (hlast : i + 1 = (pcsLevels shape).length) :
    Spec (baseTail i level s alphas)
      (fun h ↦ (s.After shape.n level ∧ alphas.length = level.fold) ∧
        FInvS shape i level h64 s alphas (commits h)) (fun _ _ ↦ False) pcsTau 0 0 :=
  if hp : s.After shape.n level ∧ alphas.length = level.fold then
  have hi : i < (pcsLevels shape).length := lt_of_level hl
  have hG : eGammaI shape i ≤ pcsTau := gamma_le hv hlast
  have hQ : (2 : ENNReal)⁻¹ ^ Whir.queryGrindingBits * eQueryI shape i ≤ pcsTau :=
    query_last_le hv hlast
  (readInv (fun cs ↦ (s.After shape.n level ∧ alphas.length = level.fold) ∧
      FInvS shape i level h64 s alphas cs) (T := eGammaI shape i + 0)
    (by simpa using hG)).bind' fun μStar ↦
  (Spec.sampleE (Pre := fun h ↦ (s.After shape.n level ∧ alphas.length = level.fold) ∧
      FInvS shape i level h64 s alphas (commits h))
    (Post := fun γ h ↦ GInv shape i level h64 s alphas γ μStar (commits h) ∧
      Shaped shape i level (commits h)) (εmax := pcsTau) (T := 0) (eGammaI shape i)
    fun h₀ hI ↦ by
      rw [eGammaI, ENNReal.div_eq_inv_mul]
      refine mul_le_mul' le_rfl (Nat.cast_le.mpr ((card_le_card fun γ hγ ↦ ?_).trans
        (card_base_gamma_le hv hi μStar _ hI.2.1)))
      simp only [mem_filter, mem_univ, true_and, commits_append_sample, not_and] at hγ ⊢
      exact fun h ↦ hγ h hI.2.2.1).bind' fun γ ↦
  (readNInv (fun cs ↦ GInv shape i level h64 s alphas γ μStar cs ∧ Shaped shape i level cs)
    (T := 0) zero_le level.laneLen).bind' fun answer ↦
  (grindInv (fun cs ↦ answer.length = level.laneLen ∧
      (GInv shape i level h64 s alphas γ μStar cs ∧ Shaped shape i level cs))
    (b := Whir.queryGrindingBits) (by decide) (T := eQueryI shape i + 0)
    (by simpa using hQ)).bind' fun _ ↦
  (Spec.ofNoMove (Pre := fun h ↦ answer.length = level.laneLen ∧
      (GInv shape i level h64 s alphas γ μStar (commits h) ∧ Shaped shape i level (commits h)))
    (Post := fun qs h ↦ TailInv s.mainWeightAt (answer.take (2 ^ level.mainVars)) []
        level.mainVars (μStar + γ * s.claim + dot s.auxWeight (answer.drop (2 ^ level.mainVars))) ∨
      XB i level alphas γ answer qs (commits h)) (T := 0)
    (noMoves_sampleQueriesAux _ _ _).noMove (eQueryI_lt_one hv hi)
    fun h₀ hI ↦ escRet_base_queries_le hv hl hlast hp.1 hp.2 γ μStar answer h₀ hI).bind' fun qs ↦
  (orInvSpec (tailSpec s.mainWeightAt (answer.take (2 ^ level.mainVars)) (εmax := pcsTau) tail_le
      level.mainVars []
      (μStar + γ * s.claim + dot s.auxWeight (answer.drop (2 ^ level.mainVars))))
    (fun h ↦ XB i level alphas γ answer qs (commits h)) (fun h l hx ↦ by
      rw [commits_append]; exact xb_append _ hx)).bind' fun r ↦
  (Spec.require (Post := fun _ h ↦ XB i level alphas γ answer qs (commits h)) fun _ hd hc ↦ by
    rcases hd with hd | hd
    · rw [foldl_glued_eq_mainWeightAt] at hc
      exact absurd hc (tailDone_ne _ _ (by simpa using hd))
    · exact hd).bind' fun _ ↦
  (Spec.queryP (Pre := fun h ↦ XB i level alphas γ answer qs (commits h))
    (Post := fun leaves _ ↦ ¬ maskCheck level (eqKernel alphas) γ answer qs leaves) (T := 0) i qs
    fun h₀ rows hx hans ↦ hx.2 rows hans).bind' fun leaves ↦
  Spec.require (Post := fun _ _ ↦ False) fun _ hx hc ↦ hx hc
  else Spec.dead.mono (fun _ h ↦ hp h.1) (fun _ _ h ↦ h) le_rfl zero_le le_rfl

end Base

/-! ## The levels -/

section Levels

variable {shape : Shape}

theorem level_of_drop {l : List Level} {i : ℕ} {a : Level} {rest : List Level}
    (h : l.drop i = a :: rest) : l[i]? = some a := by
  have := congrArg (·[0]?) h
  simpa using this

theorem drop_succ_of_drop {l : List Level} {i : ℕ} {a : Level} {rest : List Level}
    (h : l.drop i = a :: rest) : l.drop (i + 1) = rest := by
  have := congrArg List.tail h
  simpa using this

theorem last_of_drop {l : List Level} {i : ℕ} {a : Level} (h : l.drop i = [a]) :
    i + 1 = l.length := by
  have := congrArg List.length h
  simp at this
  omega

theorem leafWidth_eq {i : ℕ} {next : Level} {rest : List Level}
    (h : (pcsLevels shape).drop (i + 1) = next :: rest) :
    leafWidth next (next :: rest) = widthAt shape (i + 1) next := by
  have hlen := congrArg List.length h
  simp at hlen
  unfold leafWidth widthAt
  have h1 : ¬ i + 1 = 0 := Nat.succ_ne_zero i
  by_cases hr : rest.length = 0
  · have h2 : (next :: rest).length = 1 := by simp [hr]
    have h3 : i + 1 + 1 = (pcsLevels shape).length := by omega
    simp only [h1, h2, h3, ↓reduceIte]
  · have h2 : ¬ (next :: rest).length = 1 := by simp [hr]
    have h3 : ¬ i + 1 + 1 = (pcsLevels shape).length := by omega
    simp only [h1, h2, h3, ↓reduceIte]

variable (shape) in
/-- **What a level's state must satisfy**, whatever the history: it is a state before the rounds,
`ε` times its table is the batch of the tables `W j`, `ε` times its claim is the batch of the
values `μ j`, and the batching's escape is within `τ`. -/
structure LvlHyp (i : ℕ) (level : Level) {J : ℕ}
    (W : Fin J → List E → (Fin level.logLaneLen → Bool) → E) (μ : Fin J → E)
    (stateOf : E → WhirState) : Prop where
  before : ∀ ε, (stateOf ε).Before shape.n level
  table : ∀ ε r c, ε * preTable level (stateOf ε) r c = ∑ j, ε ^ (j.val + 1) * W j r c
  claim : ∀ ε, ε * (stateOf ε).claim = ∑ j, ε ^ (j.val + 1) * μ j
  multi : ∀ j c, IsMultiaffine level.fold fun r ↦ W j r c
  batch : eBatchW J (pcsCodes shape i).L ≤ pcsTau

/-- A level after the first, in the state `s`, has one claim. -/
theorem lvlHyp_one (hv : shape.Valid) {i : ℕ} {level : Level}
    (hl : (pcsLevels shape)[i]? = some level) {s : WhirState} (hB : s.Before shape.n level) :
    LvlHyp shape i level (fun _ : Fin 1 ↦ preTable level s) (fun _ ↦ s.claim) (fun _ ↦ s) :=
  ⟨fun _ ↦ hB, fun ε r c ↦ by simp, fun ε ↦ by simp,
    fun _ c ↦ isMultiaffine_laneTable _ _ c,
    by simpa [eBatchW] using batch_le hv (lt_of_level hl)⟩

/-- After the rounds of a level, in the state `roundsState`, the doom after the rounds. -/
theorem after_rounds (hv : shape.Valid) {i : ℕ} {level : Level}
    (hl : (pcsLevels shape)[i]? = some level) (h64 : (pcsCodes shape i).cert.logN ≤ 64) {J : ℕ}
    {W : Fin J → List E → (Fin level.logLaneLen → Bool) → E} {μ : Fin J → E}
    {stateOf : E → WhirState} (H : LvlHyp shape i level W μ stateOf) (x : E × List E × E)
    {cs : List (ℕ × ℕ × Word)}
    (hp : (RInv (cdom (pcsCodes shape i) h64) level.fold (pcsCodes shape i).A
        (pcsCodes shape i).D (orc shape i level) (batchW (maskTable level) W x.1) x.2.1 x.2.2 cs ∧
      Shaped shape i level cs ∧ cs.length = i + 1) ∧ x.2.1.length = level.fold) :
    ((roundsState level (stateOf x.1) x.1 x.2.1 x.2.2).After shape.n level ∧
        x.2.1.length = level.fold) ∧
      FInvS shape i level h64 (roundsState level (stateOf x.1) x.1 x.2.1 x.2.2) x.2.1 cs := by
  have hmask : level.MaskOK :=
    (pcsLevels_facts hv).2.maskOK (List.mem_of_getElem? hl)
  refine ⟨⟨roundsState_after (H.before _) hmask _ hp.2 _, hp.2⟩,
    finv_of_rInv hp.2 (fun c ↦ ?_) rfl hp.1.1, hp.1.2⟩
  rw [postTable_roundsState hv hl (H.before _) _ hp.2, H.table]
  rfl

open Classical in
/-- **The levels' specification**: from the doom of level `i`, every group escapes within `τ`
after its grind, and the levels do not return. -/
noncomputable def levelsSpecI (hv : shape.Valid) :
    (rest : List Level) → (i : ℕ) → (level : Level) →
      (pcsLevels shape).drop i = level :: rest → (h64 : (pcsCodes shape i).cert.logN ≤ 64) →
      {J : ℕ} → (W : Fin J → List E → (Fin level.logLaneLen → Bool) → E) → (μ : Fin J → E) →
      (stateOf : E → WhirState) → LvlHyp shape i level W μ stateOf →
      Spec (whirLevelsI i (level :: rest) stateOf)
        (fun h ↦ LvlPre shape i level h64 W μ (commits h)) (fun _ _ ↦ False) pcsTau 0 0
  | [], i, level, hdrop, h64, _, W, μ, stateOf, H =>
    have hl : (pcsLevels shape)[i]? = some level := level_of_drop hdrop
    (entrySpec (cdom (pcsCodes shape i) h64) level.fold (pcsCodes shape i).A (pcsCodes shape i).D
        (pcsCodes shape i).L (pcsCodes shape i).exc (orc shape i level)
        (fun cs ↦ Shaped shape i level cs ∧ cs.length = i + 1) (maskTable level) W μ
        (fun ε ↦ (stateOf ε).claim) H.claim
        (fun ε ↦ roundOK hv hl h64 _
          (isMultiaffine_batchW _ _ (isMultiaffine_laneTable _ _) H.multi ε)) H.batch).bind'
      fun x ↦
    ((baseTailSpec shape i level h64 (roundsState level (stateOf x.1) x.1 x.2.1 x.2.2) x.2.1 hv hl
        (last_of_drop hdrop)).mono (fun _ hp ↦ after_rounds hv hl h64 H x hp) (fun _ _ h ↦ h)
        le_rfl le_rfl le_rfl).bind' fun _ ↦
    Spec.ret (Post := fun _ _ ↦ False) (T := 0) []
  | next :: rest, i, level, hdrop, h64, _, W, μ, stateOf, H =>
    have hl : (pcsLevels shape)[i]? = some level := level_of_drop hdrop
    have hdrop' : (pcsLevels shape).drop (i + 1) = next :: rest := drop_succ_of_drop hdrop
    have hn : (pcsLevels shape)[i + 1]? = some next := level_of_drop hdrop'
    have h64' : (pcsCodes shape (i + 1)).cert.logN ≤ 64 := logN_le hv (lt_of_level hn)
    (entrySpec (cdom (pcsCodes shape i) h64) level.fold (pcsCodes shape i).A (pcsCodes shape i).D
        (pcsCodes shape i).L (pcsCodes shape i).exc (orc shape i level)
        (fun cs ↦ Shaped shape i level cs ∧ cs.length = i + 1) (maskTable level) W μ
        (fun ε ↦ (stateOf ε).claim) H.claim
        (fun ε ↦ roundOK hv hl h64 _
          (isMultiaffine_batchW _ _ (isMultiaffine_laneTable _ _) H.multi ε)) H.batch).bind'
      fun x ↦
    (switchTailSpec shape i level next h64 h64' (roundsState level (stateOf x.1) x.1 x.2.1 x.2.2)
        x.2.1 hv hl hn _ (leafWidth_eq hdrop') _ fun s' betas ↦
      if hB : s'.Before shape.n next then
        ((levelsSpecI hv rest (i + 1) next hdrop' h64' (fun _ : Fin 1 ↦ preTable next s')
          (fun _ ↦ s'.claim) (fun _ ↦ s') (lvlHyp_one hv hn hB)).mono (fun _ hp ↦ hp.2)
          (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun bs ↦
        Spec.ret (Post := fun _ _ ↦ False) (T := 0) (betas :: bs)
      else Spec.dead.mono (fun _ hp ↦ hB hp.1) (fun _ _ h ↦ h) le_rfl zero_le le_rfl).mono
      (fun _ hp ↦ after_rounds hv hl h64 H x hp) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end Levels

end
end LeanPcs
