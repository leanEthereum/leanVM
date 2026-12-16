module

public import LeanVM.Pcs.Sound.Batch
public import LeanVM.Pcs.Sound.Ood
public import LeanVM.Pcs.Sound.Ghost
public import LeanVM.Pcs.Params.Deployed
public import LeanVM.Protocol.Whir.Sound.Novel
public import LeanVM.Protocol.Whir.Sound.Weights
import LeanVM.Protocol.Whir.Sound.Spec
import LeanVM.Protocol.Verifier.EqKernel
import LeanVM.ToMathlib.Finset
import Common.Log2Ceil

/-!
# The weight tables of the round-by-round invariant

The invariant of leanPCS (`TViolW`) holds a tuple of lane polynomials to a claim through a weight
table on the lanes' novel-basis coefficients, multiaffine in the lane bits. This file gives the
tables that the verifier's states denote (`LeanVM.Pcs.Weights.State`), in the coefficient order,
and proves what the specification needs of them.

* `laneTable ℓ T`: the table whose value at the lane `u` and the coefficient `j` is `T u j`,
  extended to lane coordinates in `E` by the weights `eq(r, u)`. It is multiaffine
  (`isMultiaffine_laneTable`), and at the cube point of a lane it is the weight of the lane
  (`laneTable_bitsL`).
* `weightTable level W`: the table of a weight `W` on the message of `level`, zero on the
  coefficients from `laneLen` on. `preTable level s` is the table of the weight that a state
  denotes before the rounds of `level` (`preTable_eq`), and `claimTable level n point` the table
  of the weight `eq(point, ·)` of a claim on the words (`claimTable_eq`). `maskTable level` is the
  mask weight `sl_U`, and `postTable level s` the table on the folded lane `F` of a state after
  the rounds.
* `msgAt`, `switchF`, `switchPad`, `switchPol`, `switchDec`: the message `F ++ r_ood` that a tuple
  of the next level stands for, its lane polynomial and its out-of-domain message. Entry `t` of
  the message is coefficient `seedMaskLen + t / 2^ℓ` of lane `t mod 2^ℓ`.

The claim of a tuple against the table of a weight is the weight against the message of the tuple
(`tclaimW_weightTable`), and the claim of a lane polynomial against `postTable` is the weight of
the state on the cells of the lane (`tclaimW_postTable`). With them the identities of
`LeanVM.Pcs.Weights.State` give, on the levels of a valid shape: `postTable_roundsState` (ZOOK
eq. (12)), `tclaimW_preTable_switchState` (the claim after a code switch),
`tclaimW_postTable_polyOf` (the base case's split), `preTable_inputState` and
`claim_inputState_mul` (level `0`).
-/

namespace LeanPcs

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Compile Polynomial Finset

@[expose] public section

/-! ## Tables -/

/-- The bits of `k`, lowest first. -/
def natBits (m k : ℕ) : Fin m → Bool := fun b ↦ k.testBit b

/-- The bits of the index of a cube point are the point. -/
theorem natBits_bitsToNat {m : ℕ} (u : Fin m → Bool) : natBits m (bitsToNat u) = u :=
  funext fun b ↦ testBit_bitsToNat u b

/-- **The table of a weight on the coefficients of the lanes**: `T u j` at the lane `u < 2^ℓ` and
the coefficient `j`, extended to lane coordinates `r` in `E` by the weights `eq(r, u)`. -/
def laneTable (ℓ : ℕ) {κ : ℕ} (T : ℕ → ℕ → E) : List E → (Fin κ → Bool) → E :=
  fun r c ↦ ∑ u ∈ range (2 ^ ℓ), T u (bitsToNat c) * eqEval (boolPoint ℓ u) r

/-- A table of lane weights is multiaffine in the lane coordinates. -/
theorem isMultiaffine_laneTable (ℓ : ℕ) {κ : ℕ} (T : ℕ → ℕ → E) (c : Fin κ → Bool) :
    IsMultiaffine ℓ fun r ↦ laneTable ℓ T r c := by
  refine IsMultiaffine.sum _ _ fun u _ ↦ ?_
  have h := isMultiaffine_eqEval (boolPoint ℓ u)
  rw [show (boolPoint ℓ u).length = ℓ by simp [boolPoint]] at h
  exact h.const_mul _

/-- A table of lane weights at `r` is the combination of the lanes with the coefficients
`eq(r, u)`. -/
theorem laneTable_eq_sum {ℓ κ : ℕ} (T : ℕ → ℕ → E) {r : List E} (hr : r.length = ℓ)
    (c : Fin κ → Bool) :
    laneTable ℓ T r c = ∑ u ∈ range (2 ^ ℓ), (eqKernel r).getD u 0 * T u (bitsToNat c) := by
  subst hr
  unfold laneTable
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [Complete.getD_eqKernel r u (Finset.mem_range.mp hu), mul_comm]

/-- At the cube point of a lane, a table of lane weights is the weight of the lane. -/
theorem laneTable_bitsL {ℓ κ : ℕ} (T : ℕ → ℕ → E) (u : Fin ℓ → Bool) (c : Fin κ → Bool) :
    laneTable ℓ T (bitsL u) c = T (bitsToNat u) (bitsToNat c) := by
  rw [laneTable_eq_sum T (length_bitsL u), ← boolPoint_bitsToNat,
    sum_eqKernel_boolPoint_mul (bitsToNat_lt u)]

/-- **The table of a weight `W` on the message of `level`**: coefficient `j < laneLen` of lane `u`
weighs what `W` gives its cell (`Level.laneWeight`), and the seed and mask cells weigh nothing. -/
def weightTable (level : Level) (W : ℕ → E) : List E → (Fin level.logLaneLen → Bool) → E :=
  laneTable level.fold fun u j ↦
    if j < level.laneLen then level.laneWeight W u (level.weightIndex j) else 0

/-- **The table of a state before the rounds of `level`**: the table of the weight that the state
denotes on the message (`preTable_eq`). -/
def preTable (level : Level) (s : WhirState) : List E → (Fin level.logLaneLen → Bool) → E :=
  laneTable level.fold fun u j ↦
    if j < level.laneLen then level.laneWeight (s.denote level) u (level.weightIndex j) else 0

/-- The table of a state is the table of the weight it denotes. -/
theorem preTable_eq (level : Level) (s : WhirState) :
    preTable level s = weightTable level (s.denote level) :=
  rfl

/-- **The table of the mask weight** `sl_U` of ZOOK Definition 6.1 on the lanes of `level`. -/
def maskTable (level : Level) : List E → (Fin level.logLaneLen → Bool) → E :=
  laneTable level.fold fun u j ↦
    if j < level.laneLen then
      level.maskCell (sumE (selectorPoint u level.fold)) (level.weightIndex j)
    else 0

/-- **The table of a claim on the `2^n` words** at `point`: word `t` weighs `eq(point, t)`
(`claimTable_eq`). -/
def claimTable (level : Level) (n : ℕ) (point : List E) :
    List E → (Fin level.logLaneLen → Bool) → E :=
  laneTable level.fold fun u j ↦
    if j < level.laneLen then
      level.laneWeight (fun t ↦ if t < 2 ^ n then (eqKernel point).getD t 0 else 0) u
        (level.weightIndex j)
    else 0

/-- The table of a claim is the table of the weight `eq(point, ·)` on the words. -/
theorem claimTable_eq (level : Level) (n : ℕ) (point : List E) :
    claimTable level n point =
      weightTable level fun t ↦ if t < 2 ^ n then (eqKernel point).getD t 0 else 0 :=
  rfl

/-- **The table on the folded lane `F` of a state after the rounds of `level`**. -/
def postTable (level : Level) (s : WhirState) (c : Fin level.logLaneLen → Bool) : E :=
  if bitsToNat c < level.laneLen then s.denoteFolded level (level.weightIndex (bitsToNat c)) else 0

theorem isMultiaffine_batchW {ℓ κ J : ℕ} (sl : List E → (Fin κ → Bool) → E)
    (W : Fin J → List E → (Fin κ → Bool) → E) (hsl : ∀ c, IsMultiaffine ℓ fun r ↦ sl r c)
    (hW : ∀ j c, IsMultiaffine ℓ fun r ↦ W j r c) (ε : E) (c : Fin κ → Bool) :
    IsMultiaffine ℓ fun r ↦ batchW sl W ε r c :=
  (hsl c).add (IsMultiaffine.sum _ _ fun j _ ↦ (hW j c).const_mul _)

/-! ## Sums over the cells of a lane -/

/-- A sum over the cube of a function of the index that vanishes from `n` on. -/
theorem sum_cube_ite_lt {κ n : ℕ} (hn : n ≤ 2 ^ κ) (f : ℕ → E) :
    ∑ c : Fin κ → Bool, (if bitsToNat c < n then f (bitsToNat c) else 0) = ∑ j ∈ range n, f j := by
  rw [sum_cube_eq_range fun j ↦ if j < n then f j else 0,
    ← Finset.sum_subset (Finset.range_subset_range.mpr hn) fun j _ hj ↦
      ite_eq_right (Finset.mem_range.not.mp hj)]
  exact Finset.sum_congr rfl fun j hj ↦ ite_eq_left (Finset.mem_range.mp hj)

/-- The message of the polynomial of at most `2^κ` coefficients is the coefficients. -/
theorem lowMsg_polyOf {κ : ℕ} (hκ : κ ≤ 64) (cs : List E) (h : cs.length ≤ 2 ^ κ)
    (c : Fin κ → Bool) : lowMsg κ (polyOf cs) c = cs.getD (bitsToNat c) 0 := by
  have hpoly : polyOf cs = msgPoly κ fun u ↦ cs.getD (bitsToNat u) 0 := by
    rw [msgPoly_eq_sum_range, polyOf]
    refine Finset.sum_subset (Finset.range_subset_range.mpr h) fun j _ hj ↦ ?_
    rw [List.getD_eq_default _ _ (Nat.le_of_not_lt (Finset.mem_range.not.mp hj)), zero_smul]
  rw [hpoly, lowMsg_msgPoly hκ]

/-- The batched sum with `powersFrom`. -/
private theorem weightedSum_powersFrom {α : Type} (lam : E) (items : List α) (f : α → E) (acc : E) :
    weightedSum (powersFrom acc lam items.length) items f =
      ∑ k : Fin items.length, acc * lam ^ (k : ℕ) * f items[k] := by
  induction items generalizing acc with
  | nil => simp [weightedSum, powersFrom]
  | cons item items ih =>
    have h := ih (acc * lam)
    unfold weightedSum at h ⊢
    simp only [List.length_cons, powersFrom, List.zip_cons_cons, List.map_cons, List.sum_cons, h,
      Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
    change acc * lam * lam ^ (k : ℕ) * f items[k] = acc * lam ^ ((k : ℕ) + 1) * f items[k]
    ring

/-- **A sum over the queries with the weights `powers λ`**: `Σ_k λ^k f(item_k)`. -/
theorem weightedSum_powers {α : Type} (lam : E) (items : List α) (f : α → E) :
    weightedSum (powers lam items.length) items f =
      ∑ k : Fin items.length, lam ^ (k : ℕ) * f items[k] := by
  rw [powers, weightedSum_powersFrom]
  simp

/-- The cells of a lane, summed in the order of their coefficients. -/
theorem Level.sum_weightIndex (level : Level) (f : ℕ → E) :
    ∑ j ∈ range level.laneLen, f (level.weightIndex j) = ∑ c ∈ range level.laneLen, f c :=
  Finset.sum_nbij' level.weightIndex level.coefficientIndex
    (fun _ hj ↦ Finset.mem_range.mpr (level.weightIndex_lt (Finset.mem_range.mp hj)))
    (fun _ hc ↦ Finset.mem_range.mpr (level.coefficientIndex_lt (Finset.mem_range.mp hc)))
    (fun j _ ↦ level.coefficientIndex_weightIndex j)
    (fun c _ ↦ level.weightIndex_coefficientIndex c) fun _ _ ↦ rfl

/-- **The weight of a lane against its coefficients**, over the rows of the message: row `row` of
lane `u` is coefficient `seedMaskLen + row`, and the seed and mask cells weigh nothing. -/
theorem Level.sum_laneWeight_mul (level : Level) (W : ℕ → E) (u : ℕ) (g : ℕ → E) :
    ∑ c ∈ range level.laneLen, level.laneWeight W u c * g (level.coefficientIndex c) =
      ∑ row ∈ range (2 ^ level.mainVars + level.auxLen),
        W (level.messageIndex u row) * g (level.seedMaskLen + row) := by
  have hpos := Nat.two_pow_pos level.mainVars
  have hzero : ∑ j ∈ range level.seedMaskLen, level.laneWeight W u (2 ^ level.mainVars + j) *
      g (level.coefficientIndex (2 ^ level.mainVars + j)) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [level.laneWeight_seedMask W u (Finset.mem_range.mp hj), zero_mul]
  rw [show level.laneLen = 2 ^ level.mainVars + level.seedMaskLen + level.auxLen from
      (Nat.add_assoc _ _ _).symm, Finset.sum_range_add, Finset.sum_range_add, hzero, add_zero,
    Finset.sum_range_add _ (2 ^ level.mainVars)]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun c hc ↦ ?_) (Finset.sum_congr rfl fun h _ ↦ ?_)
  · have hc' := Finset.mem_range.mp hc
    rw [Level.laneWeight, ite_eq_left hc', Level.coefficientIndex, ite_eq_left hc']
  · rw [Level.laneWeight, ite_eq_right (by omega), ite_eq_right (by omega), Level.coefficientIndex,
      ite_eq_right (by omega), ite_eq_right (by omega),
      show 2 ^ level.mainVars + level.seedMaskLen + h - level.seedMaskLen =
        2 ^ level.mainVars + h by omega,
      show 2 ^ level.mainVars + level.seedMaskLen + h =
        level.seedMaskLen + (2 ^ level.mainVars + h) by omega]

/-- **The table of a weight is linear in the weight.** -/
theorem weightTable_linear (level : Level) {ι : Type} (s : Finset ι) (a : ι → E)
    (W : ι → ℕ → E) (W' : ℕ → E) (e : E) (h : ∀ t, e * W' t = ∑ i ∈ s, a i * W i t) (r : List E)
    (c : Fin level.logLaneLen → Bool) :
    e * weightTable level W' r c = ∑ i ∈ s, a i * weightTable level (W i) r c := by
  have hlane : ∀ u c', e * level.laneWeight W' u c' =
      ∑ i ∈ s, a i * level.laneWeight (W i) u c' := fun u c' ↦ by
    unfold Level.laneWeight
    split_ifs
    · exact h _
    · simp
    · exact h _
  simp only [weightTable, laneTable, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  split_ifs
  · rw [← mul_assoc, hlane, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _
  · simp

/-- **The table after the rounds against a lane in the weight order**: the weight of the state on
the cells of the lane. -/
theorem tclaimW_postTable {level : Level} (hlog : level.logLaneLen ≤ 64) (s : WhirState)
    {F : List E} (hF : F.length = level.laneLen) :
    tclaimW level.logLaneLen (fun _ ↦ postTable level s)
        (fun _ : Fin 0 → Bool ↦ polyOf (toCoefficientOrder level F)) =
      ∑ c ∈ range level.laneLen, s.denoteFolded level c * F.getD c 0 := by
  have hlen := length_toCoefficientOrder level F hF
  simp only [tclaimW, claimW, Fintype.sum_unique]
  rw [← level.sum_weightIndex fun c ↦ s.denoteFolded level c * F.getD c 0,
    ← sum_cube_ite_lt level.laneLen_le fun j ↦
      s.denoteFolded level (level.weightIndex j) * F.getD (level.weightIndex j) 0]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [lowMsg_polyOf hlog _ (by rw [hlen]; exact level.laneLen_le), postTable,
    getD_toCoefficientOrder level F 0 _ hF, ite_mul, zero_mul]

/-! ## The message of a tuple of the next level -/

section Switch

variable (level next : Level) (U : (Fin next.fold → Bool) → E[X])

/-- **Entry `t` of the message that a tuple of `next` stands for**: the coefficient
`seedMaskLen + row` of lane `u`, for `t = row 2^ℓ + u` (`Level.messageIndex`). The message is the
folded lane `F` of the level before, then the pad. -/
noncomputable def msgAt (t : ℕ) : E :=
  lowMsg next.logLaneLen (U (natBits next.fold (t % 2 ^ next.fold)))
    (natBits next.logLaneLen (next.seedMaskLen + t / 2 ^ next.fold))

/-- The folded lane `F` of `level` in the message of a tuple of `next`, in the weight order. -/
noncomputable def switchF : List E := (List.range level.laneLen).map (msgAt next U)

/-- **The lane polynomial of `F`**, a word of the code of `level`. -/
noncomputable def switchPol : E[X] := polyOf (toCoefficientOrder level (switchF level next U))

/-- **The out-of-domain message of a tuple of `next`**: `F` on the cube of `logLaneLen`
coordinates, zero past its cells, and the pad. -/
noncomputable def switchDec : ((Fin level.logLaneLen → Bool) → E) × (Fin level.padLen → E) :=
  (fun e ↦ (switchF level next U).getD (bitsToNat e) 0,
    fun j ↦ msgAt next U (level.laneLen + j))

/-- The pad in the message of a tuple of `next`. -/
noncomputable def switchPad : List E :=
  (List.range level.padLen).map fun j ↦ msgAt next U (level.laneLen + j)

/-- `F` has the cells of a lane of `level`. -/
theorem length_switchF : (switchF level next U).length = level.laneLen := by
  rw [switchF, List.length_map, List.length_range]

/-- The pad has `padLen` cells. -/
theorem length_switchPad : (switchPad level next U).length = level.padLen := by
  rw [switchPad, List.length_map, List.length_range]

/-- The message of a tuple of `next` is its `F`, then its pad. -/
theorem getD_switchF_append_switchPad {t : ℕ} (ht : t < level.laneLen + level.padLen) :
    (switchF level next U ++ switchPad level next U).getD t 0 = msgAt next U t := by
  have h : switchF level next U ++ switchPad level next U =
      (List.range (level.laneLen + level.padLen)).map (msgAt next U) := by
    rw [List.range_add, List.map_append, List.map_map]
    rfl
  rw [h, getD_map_range _ ht]

/-- Entry `row 2^ℓ + u` of the message of a tuple: coefficient `seedMaskLen + row` of lane `u`. -/
theorem msgAt_messageIndex {u : ℕ} (hu : u < 2 ^ next.fold) (row : ℕ) :
    msgAt next U (next.messageIndex u row) =
      lowMsg next.logLaneLen (U (natBits next.fold u))
        (natBits next.logLaneLen (next.seedMaskLen + row)) := by
  have hpos : 0 < 2 ^ next.fold := by positivity
  have hmod : (row * 2 ^ next.fold + u) % 2 ^ next.fold = u := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu]
  have hdiv : (row * 2 ^ next.fold + u) / 2 ^ next.fold = row := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hu, Nat.zero_add]
  rw [msgAt, Level.messageIndex, hmod, hdiv]

/-- **The claim of a tuple against the table of a weight on the message**: the weight against the
message of the tuple (`msgAt`). -/
theorem tclaimW_weightTable (W : ℕ → E) :
    tclaimW next.logLaneLen (weightTable next W) U =
      ∑ t ∈ range ((2 ^ next.mainVars + next.auxLen) * 2 ^ next.fold), W t * msgAt next U t := by
  have hlane : ∀ u : Fin next.fold → Bool,
      ∑ c, weightTable next W (bitsL u) c * lowMsg next.logLaneLen (U u) c =
        ∑ row ∈ range (2 ^ next.mainVars + next.auxLen),
          W (next.messageIndex (bitsToNat u) row) *
            msgAt next U (next.messageIndex (bitsToNat u) row) := fun u ↦ by
    have hterm : ∀ row ∈ range (2 ^ next.mainVars + next.auxLen),
        W (next.messageIndex (bitsToNat u) row) *
            msgAt next U (next.messageIndex (bitsToNat u) row) =
          W (next.messageIndex (bitsToNat u) row) *
            lowMsg next.logLaneLen (U u) (natBits next.logLaneLen (next.seedMaskLen + row)) :=
      fun row _ ↦ by rw [msgAt_messageIndex next U (bitsToNat_lt u), natBits_bitsToNat]
    rw [Finset.sum_congr rfl hterm,
      ← next.sum_laneWeight_mul W (bitsToNat u) fun j ↦
        lowMsg next.logLaneLen (U u) (natBits next.logLaneLen j),
      ← next.sum_weightIndex, ← sum_cube_ite_lt next.laneLen_le]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [weightTable, laneTable_bitsL, next.coefficientIndex_weightIndex, natBits_bitsToNat,
      ite_mul, zero_mul]
  simp only [tclaimW, claimW]
  rw [Finset.sum_congr rfl fun u _ ↦ hlane u,
    sum_cube_eq_range fun k ↦ ∑ row ∈ range (2 ^ next.mainVars + next.auxLen),
      W (next.messageIndex k row) * msgAt next U (next.messageIndex k row),
    Finset.sum_comm, Finset.sum_range_mul]
  refine Finset.sum_congr rfl fun row _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Level.messageIndex, Nat.mul_comm row]

variable {level next}

/-- Tuples with the same out-of-domain message have the same lane polynomial. -/
theorem switchPol_eq_of_dec {U U' : (Fin next.fold → Bool) → E[X]}
    (hlen : level.laneLen ≤ 2 ^ level.logLaneLen)
    (h : switchDec level next U = switchDec level next U') :
    switchPol level next U = switchPol level next U' := by
  have hF : switchF level next U = switchF level next U' := by
    refine List.ext_getElem (by simp [switchF]) fun c h₁ _ ↦ ?_
    have hc : c < level.laneLen := by simpa [switchF] using h₁
    have := congrFun (congrArg Prod.fst h)
      ((bitsEquiv level.logLaneLen).symm ⟨c, lt_of_lt_of_le hc hlen⟩)
    have hb : bitsToNat ((bitsEquiv level.logLaneLen).symm ⟨c, lt_of_lt_of_le hc hlen⟩) = c := by
      rw [← bitsEquiv_val, Equiv.apply_symm_apply]
    simp only [switchDec, hb] at this
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₁,
      List.getElem?_eq_getElem (lt_of_lt_of_eq hc (length_switchF level next U').symm)]
      using this
  rw [switchPol, switchPol, hF]

end Switch

/-! ## What the specification needs of the weight algebra -/

section Iface

variable {shape : Shape}

/-- The lanes of a level of a valid shape have at most `2^64` coefficients. -/
theorem logLaneLen_le (hv : shape.Valid) {i : ℕ} {level : Level}
    (hl : (pcsLevels shape)[i]? = some level) : level.logLaneLen ≤ 64 := by
  have hb := (pcsLevels_facts hv).2.level_bounds level (List.mem_of_getElem? hl)
  rw [show level.logLaneLen = Nat.clog 2 level.laneLen from LeanVM.log2Ceil_eq_clog _]
  exact (Nat.clog_le_of_le_pow hb.2.2.2.2.2.1.le).trans hb.2.2.2.2.1

/-- **The table after the rounds** (ZOOK eq. (12)): the mask weight at `α`, plus `ε` times the
table before the rounds at `α`. -/
theorem postTable_roundsState (hv : shape.Valid) {i : ℕ} {level : Level}
    (hl : (pcsLevels shape)[i]? = some level) {s : WhirState} (hs : s.Before shape.n level)
    (epsilon : E) {alphas : List E} (halphas : alphas.length = level.fold) (claim : E)
    (c : Fin level.logLaneLen → Bool) :
    postTable level (roundsState level s epsilon alphas claim) c =
      maskTable level alphas c + epsilon * preTable level s alphas c := by
  have hmask := (pcsLevels_facts hv).2.maskOK (List.mem_of_getElem? hl)
  rw [maskTable, preTable, laneTable_eq_sum _ halphas, laneTable_eq_sum _ halphas, postTable]
  by_cases hc : bitsToNat c < level.laneLen
  · simp only [ite_eq_left hc]
    rw [denoteFolded_roundsState_eq_fold hs hmask epsilon halphas claim (level.weightIndex_lt hc),
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ by ring
  · simp only [ite_eq_right hc, mul_zero, Finset.sum_const_zero, add_zero]

/-- **The claim after a code switch**: against the table of the next state, a tuple of the next
level gives the claim of its `F` against the table after the rounds, plus `λ` times its
out-of-domain value, plus `λ²` times the batch of the values of its lane polynomial at the opened
leaves. -/
theorem tclaimW_preTable_switchState (hv : shape.Valid) {i : ℕ} {level next : Level}
    (hl : (pcsLevels shape)[i]? = some level) (hn : (pcsLevels shape)[i + 1]? = some next)
    {s : WhirState} (hs : s.After shape.n level) {oodPoint betas : List E}
    (hood : oodPoint.length = level.logLaneLen) (hbetas : betas.length = level.padLen) (lam : E)
    (queries : List ℕ) (claim : E) (U : (Fin next.fold → Bool) → E[X]) :
    tclaimW next.logLaneLen (preTable next (switchState level s oodPoint betas lam queries claim))
        U =
      tclaimW level.logLaneLen (fun _ ↦ postTable level s)
          (fun _ : Fin 0 → Bool ↦ switchPol level next U) +
        lam * oodPadValue (switchDec level next U).1 (switchDec level next U).2
          (fun b ↦ oodPoint.getD b 0) (fun j ↦ betas.getD j 0) +
        lam * lam * ∑ k : Fin queries.length,
          lam ^ (k : ℕ) * (switchPol level next U).eval (ofK (K.ofBits queries[k])) := by
  have hswitch := (pcsLevels_facts hv).2.switch hl hn
  have hlog := logLaneLen_le hv hl
  have hF := length_switchF level next U
  have hpad := length_switchPad level next U
  have hpos := level.mainVars_lt_logLaneLen
  -- The message of the next level has the cells of `F`, then the pad.
  have hrows : (2 ^ next.mainVars + next.auxLen) * 2 ^ next.fold =
      level.laneLen + level.padLen := by
    rw [Nat.add_mul, ← pow_add, Nat.add_comm next.mainVars, hswitch.mainVars_eq,
      ← hswitch.carried_eq, Level.laneLen, Nat.add_assoc]
  -- The out-of-domain value of the message.
  have hoodValue : oodPadValue (switchDec level next U).1 (switchDec level next U).2
      (fun b ↦ oodPoint.getD b 0) (fun j ↦ betas.getD j 0) =
      dot (eqKernel oodPoint) (switchF level next U) + dot betas (switchPad level next U) := by
    have hterm : ∀ e : Fin level.logLaneLen → Bool,
        eqB (fun b ↦ oodPoint.getD b 0) e * (switchF level next U).getD (bitsToNat e) 0 =
          (eqKernel oodPoint).getD (bitsToNat e) 0 *
            (switchF level next U).getD (bitsToNat e) 0 := fun e ↦ by
      rw [Complete.getD_eqKernel oodPoint _ (by rw [hood]; exact bitsToNat_lt e), hood,
        boolPoint_bitsToNat, Complete.eqEval_comm, eqEval_bitsL oodPoint hood]
      rfl
    rw [dot_eq_sum_min (eqKernel oodPoint), eqKernel_length, hood, hF,
      min_eq_right level.laneLen_le, Complete.dot_eq_sum betas _ (by rw [hbetas, hpad]), hbetas,
      Finset.sum_range fun j ↦ betas.getD j 0 * (switchPad level next U).getD j 0]
    simp only [oodPadValue, switchDec]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j _ ↦ ?_)
    · rw [Finset.sum_congr rfl fun e _ ↦ hterm e, sum_cube_eq_range fun j ↦
        (eqKernel oodPoint).getD j 0 * (switchF level next U).getD j 0]
      exact (Finset.sum_subset (Finset.range_subset_range.mpr level.laneLen_le) fun j _ hj ↦ by
        rw [List.getD_eq_default (switchF level next U) 0 (by
          rw [hF]; exact Nat.le_of_not_lt (Finset.mem_range.not.mp hj)), mul_zero]).symm
    · rw [switchPad, getD_map_range _ j.isLt]
  -- The values of the lane polynomial of `F` at the opened leaves.
  have hqueries : weightedSum (powers lam queries.length) queries (fun x ↦
      novelEval (toCoefficientOrder level (switchF level next U)) (subspaceAtLeaf level x)) =
      ∑ k : Fin queries.length,
        lam ^ (k : ℕ) * (switchPol level next U).eval (ofK (K.ofBits queries[k])) := by
    rw [weightedSum_powers]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [subspaceAtLeaf, novelEval_eq (by omega) _ (by
      rw [length_toCoefficientOrder level _ hF, Nat.sub_add_cancel (by omega)]
      exact level.laneLen_le), switchPol]
  have hmsg : ∀ t ∈ range (level.laneLen + level.padLen),
      (switchState level s oodPoint betas lam queries claim).denote next t * msgAt next U t =
        (switchState level s oodPoint betas lam queries claim).denote next t *
          (switchF level next U ++ switchPad level next U).getD t 0 := fun t ht ↦ by
    rw [getD_switchF_append_switchPad level next U (Finset.mem_range.mp ht)]
  rw [preTable_eq, tclaimW_weightTable, hrows, Finset.sum_congr rfl hmsg,
    sum_denote_switchState hs hswitch hood hbetas lam queries claim hF hpad, hoodValue, hqueries,
    switchPol, tclaimW_postTable hlog s hF]

/-- **The base case's split of the claim**: against the table after the rounds, the lane
polynomial of `answer` gives its main cells against the glued claims plus its other cells against
`auxWeight`. -/
theorem tclaimW_postTable_polyOf (hv : shape.Valid) {i : ℕ} {level : Level}
    (hl : (pcsLevels shape)[i]? = some level) {s : WhirState} (hs : s.After shape.n level)
    {answer : List E} (hanswer : answer.length = level.laneLen) :
    tclaimW level.logLaneLen (fun _ ↦ postTable level s)
        (fun _ : Fin 0 → Bool ↦ polyOf (toCoefficientOrder level answer)) =
      ∑ u : Fin level.mainVars → Bool, s.mainWeightAt (bitsL u) *
          (answer.take (2 ^ level.mainVars)).getD (bitsToNat u) 0 +
        dot s.auxWeight (answer.drop (2 ^ level.mainVars)) := by
  rw [tclaimW_postTable (logLaneLen_le hv hl) s hanswer, sum_denoteFolded_mul hs hanswer,
    Complete.dot_eq_sum _ (answer.take (2 ^ level.mainVars)) (by
      rw [List.length_map, List.length_range, List.length_take, hanswer]
      exact (min_eq_left level.two_pow_mainVars_lt_laneLen.le).symm),
    List.length_map, List.length_range,
    ← sum_cube_eq_range fun c ↦
      ((List.range (2 ^ level.mainVars)).map (s.denoteFolded level)).getD c 0 *
        (answer.take (2 ^ level.mainVars)).getD c 0]
  refine congrArg (· + _) (Finset.sum_congr rfl fun u _ ↦ ?_)
  rw [getD_map_range _ (bitsToNat_lt u), s.denoteFolded_main level (bitsToNat_lt u),
    boolPoint_bitsToNat]

/-- **The table of level `0`**: `ε` times the table of the input state is the batch of the
claims' tables by `ε, ε², ...`. -/
theorem preTable_inputState (hv : shape.Valid) {level : Level}
    (hl : (pcsLevels shape)[0]? = some level) (claims : List (List E × E))
    (hclaims : ∀ claim ∈ claims, claim.1.length = shape.n) (epsilon : E) (r : List E)
    (c : Fin level.logLaneLen → Bool) :
    epsilon * preTable level (inputState claims epsilon) r c =
      ∑ j : Fin claims.length,
        epsilon ^ (j.val + 1) * claimTable level shape.n claims[j].1 r c := by
  have hvars : level.fold + level.mainVars = shape.n := by
    rw [Nat.add_comm]
    exact ((pcsLevels_facts hv).2.first level (by rw [List.head?_eq_getElem?]; exact hl)).2.2.2.2
  simp only [preTable_eq, claimTable_eq]
  refine weightTable_linear level univ _ _ _ epsilon (fun t ↦ ?_) r c
  rw [denote_inputState claims epsilon hclaims hvars]
  split_ifs
  · rw [weightedSum_powers, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ]; ring
  · simp

/-- The claim of level `0`, times `ε`, is the batch of the claims' values by `ε, ε², ...`. -/
theorem claim_inputState_mul (claims : List (List E × E)) (epsilon : E) :
    epsilon * (inputState claims epsilon).claim =
      ∑ j : Fin claims.length, epsilon ^ (j.val + 1) * claims[j].2 := by
  rw [claim_inputState, weightedSum_powers, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ]; ring

end Iface

end
end LeanPcs
