module

public import ProverAsm.Model.KeccakGkr.Callees.Model
public import ProverAsm.Model.KeccakGkr.Layer.Equiv

/-!
# `prove_layer` on words is `layerProve`

A row on words stands for a row of `E` (`Rep`) when its words are `u64`s and its entries, read at
`s`, are the row's. Every pass, fold and table write keeps it (`passW_values`, `passW_table`,
`rep_foldWriteW`, `rep_tableWriteW`), since the kernels read at `s` are the model's callees
(`Callees.Basic`); so the tail on words makes the model's moves (`tailRoundsW_eq`), and so does
`prove_layer` on words (`packPhaseW_eq`). With `proveLayer_eq`, `prove_layer` on words is the
statement's `layerProve` (`proveLayerW_eq`), given that `PowerBasis::new` succeeds at every layer
point (`prove_layer`'s `expect`).
-/

namespace ProverAsm.Model.KeccakGkr.Callees

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Prover.KeccakGkr
open ProverAsm.Model.KeccakGkr.Clmul
open ProverAsm.Model.KeccakGkr.Power
open ProverAsm.Model.KeccakGkr.Layer (RoundData PassValues Quad Sums Row skipVars LayerWitness
  TailState BlocksHold)

@[expose] public section

/-! ## Rows on words -/

/-- **A row on words stands for a row of `E`**: its words are `u64`s, and its entries at `s` are
the row's. -/
structure Rep (s : E) (r : WRow) (R : Row) : Prop where
  words : Words (3 * keccakBits) r
  get : ∀ j < 1600, entryAt r keccakBits j s = R.getD j 0

theorem rep_zero (s : E) : Rep s zeroRow #[] where
  words := fun _ _ ↦ Nat.two_pow_pos _
  get j _ := by
    show wordsAt 3 (fun _ ↦ 0) s = _
    rw [wordsAt_zero_words]
    rfl

/-- Arrays of rows on words that stand for arrays of rows of `E`, entry for entry, the default
rows past their ends too. -/
def RepArr (s : E) (A : Array WRow) (B : Array Row) : Prop :=
  ∀ i, Rep s (A.getD i zeroRow) (B.getD i #[])

theorem repArr_ofFn {s : E} {n : ℕ} {f : Fin n → WRow} {g : Fin n → Row}
    (h : ∀ i, Rep s (f i) (g i)) : RepArr s (Array.ofFn f) (Array.ofFn g) := fun i ↦ by
  by_cases hi : i < n
  · rw [Layer.getD_ofFn_lt _ hi, Layer.getD_ofFn_lt _ hi]
    exact h _
  · rw [Layer.getD_of_le _ (by simp; omega), Layer.getD_of_le _ (by simp; omega)]
    exact rep_zero s

theorem rep_rowW {s : E} {L : Layer.Rows} {A pads : Array WRow} {B padsE : Array Row}
    (hA : RepArr s A B) (hp : RepArr s pads padsE) (seg r : ℕ) :
    Rep s (rowW L A pads seg r) (L.row B padsE seg r) := by
  unfold rowW Layer.Rows.row
  split_ifs
  · exact hA _
  · exact hp _

/-! ## A quad's sums and a pass -/

/-- Sums on words stand for sums in `E`: `u64` words whose value at `s` is the sum. -/
def SumsRep (s : E) (w : SumsW) (e : Sums) : Prop := ∀ m, Words 9 (w m) ∧ wordsAt 9 (w m) s = e m

theorem sumsRep_zero (s : E) : SumsRep s zeroSums fun _ ↦ 0 :=
  fun _ ↦ ⟨words_zero 9, wordsAt_zero_words 9 s⟩

/-- `Round::add`'s sources lie within a row. -/
theorem roundSources_le : ∀ idx < keccakBits / 64,
    (roundSources idx).1 + 64 ≤ keccakBits ∧ (roundSources idx).2 + 64 ≤ keccakBits := by
  intro idx hidx
  simp only [roundSources, keccakAlong, keccakBits] at hidx ⊢
  omega

/-- **`quad_sums`' terms are `u64` words, at `s` the model's quad sums.** -/
theorem termsW_eq {s : E} {tb : ℕ → ℕ → Limbs} (h : PowerBasis.new (toF s) = some tb)
    (rd : RoundData) {t : Fin 4 → WRow} {T : Fin 4 → Row} (hT : ∀ i, Rep s (t i) (T i)) (m : Fin 8) :
    Words 6 (termsW tb s rd t m) ∧ wordsAt 6 (termsW tb s rd t m) s = Layer.quadSums rd T m :=
  ⟨(fieldOf tb s).words_quadSumsPortable (valid_fieldOf h) (words_rowWords tb _)
      (words_rowWords tb _) (fun i ↦ (hT i).words) roundSources_le m,
    quadSums_eq_round h rd (fun i ↦ (hT i).words) T (fun i j hj ↦ ((hT i).get j hj).symm) m⟩

/-- **`Round::add` on words adds the model's quad**, `add_mul` by `to_poly(eq)`. -/
theorem addQuadW_rep {s : E} {tb : ℕ → ℕ → Limbs} (h : PowerBasis.new (toF s) = some tb)
    (rd : RoundData) {w : SumsW} {e : Sums} (hwe : SumsRep s w e) {t : Fin 4 → WRow}
    {T : Fin 4 → Row} (hT : ∀ i, Rep s (t i) (T i)) (c : E) :
    SumsRep s (addQuadW tb s rd w t c) (Layer.addQuad rd e T c) := fun m ↦ by
  obtain ⟨h1, h2⟩ := termsW_eq h rd hT m
  refine ⟨words_addMul h1 (words_toPolyWords tb c) (hwe m).1, ?_⟩
  show wordsAt 9 (addMul 6 3 (termsW tb s rd t m) (toPolyWords tb c) (w m)) s =
    e m + c * Layer.quadSums rd T m
  rw [wordsAt_addMul (by norm_num) h1 (words_toPolyWords tb c), (hwe m).2, h2,
    wordsAt_toPolyWords h, mul_comm]

/-- **`PolyEval::eval` of nine `u64` words is their value at `s`.** -/
theorem evalSums_eq (s : E) {w : ℕ → ℕ} (hw : Words 9 w) : evalSums s w = wordsAt 9 w s := by
  rw [evalSums, eval_eq, ← wordsAt_toNat]
  exact wordsAt_congr (fun k hk ↦ by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hw k hk)]) s

/-- A loop on both sides keeps a relation each step keeps. -/
theorem foldl_sim {α β γ : Type} (R : α → β → Prop) (f : α → γ → α) (g : β → γ → β)
    (hstep : ∀ a b x, R a b → R (f a x) (g b x)) :
    ∀ (l : List γ) (a : α) (b : β), R a b → R (l.foldl f a) (l.foldl g b)
  | [], _, _, h => h
  | x :: l, a, b, h => foldl_sim R f g hstep l _ _ (hstep a b x h)

/-- **A pass's sums on words stand for the model's**, its written and padding rows standing for
the model's. -/
theorem passSumsW_rep {s : E} {tb : ℕ → ℕ → Limbs} (h : PowerBasis.new (toF s) = some tb)
    (rd : RoundData) (L : Layer.Rows) {padsW : Array WRow} {pads : Array Row}
    (hp : RepArr s padsW pads) (point : List E) {writeW : ℕ → ℕ → WRow} {write : ℕ → ℕ → Row}
    (hw : ∀ seg r, Rep s (writeW seg r) (write seg r)) :
    SumsRep s (passSumsW tb s rd L padsW point writeW) (Layer.passSums rd L pads point write) := by
  unfold passSumsW Layer.passSums
  dsimp only
  have hstep : ∀ (a : SumsW) (b : Sums) (task : ℕ), SumsRep s a b →
      SumsRep s
        (addQuadW tb s rd a (fun k : Fin 4 ↦
          if k.val % min L.m 4 < min (L.live - min L.m 4 * (task % ((L.live + min L.m 4 - 1) / min L.m 4)))
              (min L.m 4) then
            writeW (task / ((L.live + min L.m 4 - 1) / min L.m 4))
              (min L.m 4 * (task % ((L.live + min L.m 4 - 1) / min L.m 4)) + k.val % min L.m 4)
          else padsW.getD (task / ((L.live + min L.m 4 - 1) / min L.m 4)) zeroRow)
          ((eqTable (if min L.m 4 = 4 then point.drop 1 else point)).getD
            (L.m / min L.m 4 * (task / ((L.live + min L.m 4 - 1) / min L.m 4)) +
              task % ((L.live + min L.m 4 - 1) / min L.m 4)) 0))
        (Layer.addQuad rd b (fun k : Fin 4 ↦
          if k.val % min L.m 4 < min (L.live - min L.m 4 * (task % ((L.live + min L.m 4 - 1) / min L.m 4)))
              (min L.m 4) then
            write (task / ((L.live + min L.m 4 - 1) / min L.m 4))
              (min L.m 4 * (task % ((L.live + min L.m 4 - 1) / min L.m 4)) + k.val % min L.m 4)
          else pads.getD (task / ((L.live + min L.m 4 - 1) / min L.m 4)) #[])
          ((eqTable (if min L.m 4 = 4 then point.drop 1 else point)).getD
            (L.m / min L.m 4 * (task / ((L.live + min L.m 4 - 1) / min L.m 4)) +
              task % ((L.live + min L.m 4 - 1) / min L.m 4)) 0)) := by
    intro a b task hab
    refine addQuadW_rep h rd hab (fun k ↦ ?_) _
    split_ifs
    · exact hw _ _
    · exact hp _
  have hin := foldl_sim (SumsRep s) _ _ hstep
    (List.range (L.segments * ((L.live + min L.m 4 - 1) / min L.m 4))) zeroSums (fun _ ↦ 0)
    (sumsRep_zero s)
  by_cases hc : (L.live + min L.m 4 - 1) / min L.m 4 < L.m / min L.m 4
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true hc)]
    refine foldl_sim (SumsRep s) _ _ (fun a b seg hab ↦ ?_) _ _ _ hin
    exact addQuadW_rep h rd hab (fun _ ↦ hp seg) _
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc), ite_eq_right_of_eq_false _ _ (eq_false hc)]
    exact hin

/-- **A pass's values on words are the model's.** -/
theorem passW_values {s : E} {tb : ℕ → ℕ → Limbs} (h : PowerBasis.new (toF s) = some tb)
    (rd : RoundData) (L : Layer.Rows) {padsW : Array WRow} {pads : Array Row}
    (hp : RepArr s padsW pads) (point : List E) {writeW : ℕ → ℕ → WRow} {write : ℕ → ℕ → Row}
    (hw : ∀ seg r, Rep s (writeW seg r) (write seg r)) :
    (passW tb s rd L padsW point writeW).2 = (Layer.pass rd L pads point write).2 := by
  have hS : ∀ m, evalSums s (passSumsW tb s rd L padsW point writeW m) =
      Layer.passSums rd L pads point write m := fun m ↦ by
    have := passSumsW_rep h rd L hp point hw m
    rw [evalSums_eq s this.1, this.2]
  unfold passW Layer.pass
  dsimp only
  simp only [hS]
  split_ifs <;> rfl

/-- **A pass's table on words stands for the model's.** -/
theorem passW_table {s : E} {tb : ℕ → ℕ → Limbs} (rd : RoundData) (L : Layer.Rows)
    {padsW : Array WRow} {pads : Array Row} (point : List E) {writeW : ℕ → ℕ → WRow}
    {write : ℕ → ℕ → Row} (hw : ∀ seg r, Rep s (writeW seg r) (write seg r)) :
    RepArr s (passW tb s rd L padsW point writeW).1 (Layer.pass rd L pads point write).1 := by
  unfold passW Layer.pass
  dsimp only
  split_ifs <;> exact repArr_ofFn fun i ↦ hw _ _

/-! ## Folds -/

/-- **`fold_row` writes the model's folded row.** -/
theorem rep_foldWriteW {s : E} {tb : ℕ → ℕ → Limbs} (h : PowerBasis.new (toF s) = some tb)
    {srcW padsW : Array WRow} {src pads : Array Row} (hs : RepArr s srcW src)
    (hp : RepArr s padsW pads) (from_ : Layer.Rows) (cs : List E) (seg r : ℕ) :
    Rep s (foldWriteW tb s srcW from_ padsW cs seg r) (Layer.foldWrite src from_ pads cs seg r) := by
  have hv := valid_fieldOf h
  refine ⟨?_, fun j hj ↦ ?_⟩
  · exact (fieldOf tb s).words_foldRowPortable hv (rep_rowW hs hp _ _).words
      (fun b _ ↦ (rep_rowW hs hp _ _).words) (fun b _ ↦ words_toPolyWords tb _)
  · rw [foldWriteW, Layer.foldWrite]
    dsimp only
    rw [(fieldOf tb s).foldRowPortable_at hv (show j < keccakBits from hj)
        (rep_rowW hs hp _ _).words (fun b _ ↦ (rep_rowW hs hp _ _).words)
        (fun b _ ↦ words_toPolyWords tb _),
      Layer.getD_ofFn_lt _ (show j < keccakBits from hj)]
    dsimp only
    rw [(rep_rowW hs hp _ _).get j hj, Layer.sumRange_eq, Layer.sumRange_eq]
    refine congrArg _ (Finset.sum_congr rfl fun b _ ↦ ?_)
    rw [wordsAt_toPolyWords h, (rep_rowW hs hp _ _).get j hj]

/-- **A fold and a pass on words are the model's.** -/
theorem foldPassW_eq {s : E} {tb : ℕ → ℕ → Limbs} (h : PowerBasis.new (toF s) = some tb)
    (rd : RoundData) {srcW padsW : Array WRow} {src pads : Array Row} (hs : RepArr s srcW src)
    (hp : RepArr s padsW pads) (from_ : Layer.Rows) (cs point : List E) :
    (foldPassW tb s rd srcW from_ padsW cs point).2 = (Layer.foldPass rd src from_ pads cs point).2 ∧
      RepArr s (foldPassW tb s rd srcW from_ padsW cs point).1
        (Layer.foldPass rd src from_ pads cs point).1 := by
  rw [Layer.foldPass_eq]
  refine ⟨?_, passW_table rd _ point fun seg r ↦ rep_foldWriteW h hs hp from_ cs seg r⟩
  simp only [foldPassW]
  rw [passW_values h rd _ hp point fun seg r ↦ rep_foldWriteW h hs hp from_ cs seg r]

/-- **The value at one on words is the model's.** -/
theorem valueAtOneW_eq {s : E} {tb : ℕ → ℕ → Limbs} (h : PowerBasis.new (toF s) = some tb)
    (rd : RoundData) {tableW padsW : Array WRow} {table pads : Array Row}
    (hs : RepArr s tableW table) (hp : RepArr s padsW pads) (rows : Layer.Rows) (point : List E) :
    valueAtOneW tb s rd tableW rows padsW point = Layer.valueAtOne rd table rows pads point := by
  unfold valueAtOneW Layer.valueAtOne
  dsimp only
  have hl := foldl_range_at (fun w : SumsW ↦ ∀ m, Words 9 (w m)) (fun w ↦ wordsAt 9 (w 0) s)
    (fun sums k ↦ addQuadW tb s rd sums
      (fun _ ↦ rowW rows tableW padsW (k / (rows.m / 2)) (2 * (k % (rows.m / 2)) + 1))
      ((eqTable point).getD k 0))
    (fun k ↦ (eqTable point).getD k 0 * Layer.quadSums rd
      (fun _ ↦ rows.row table pads (k / (rows.m / 2)) (2 * (k % (rows.m / 2)) + 1)) 0)
    (eqTable point).size (fun w k _ hw ↦ by
      have hr := addQuadW_rep h rd (e := fun m ↦ wordsAt 9 (w m) s) (fun m ↦ ⟨hw m, rfl⟩)
        (t := fun _ ↦ rowW rows tableW padsW (k / (rows.m / 2)) (2 * (k % (rows.m / 2)) + 1))
        (T := fun _ ↦ rows.row table pads (k / (rows.m / 2)) (2 * (k % (rows.m / 2)) + 1))
        (fun _ ↦ rep_rowW hs hp _ _) ((eqTable point).getD k 0)
      refine ⟨fun m ↦ (hr m).1, ?_⟩
      rw [(hr 0).2, Layer.addQuad, mul_comm])
    zeroSums (fun _ ↦ words_zero 9)
  rw [evalSums_eq s (hl.1 0), hl.2]
  show wordsAt 9 (fun _ ↦ 0) s + _ = _
  rw [wordsAt_zero_words, zero_add]

/-! ## The table -/

/-- A word of `RowMaps::rows`: eight output bytes. -/
theorem foldl_or_bytes_lt (B : ℕ → ℕ) (hB : ∀ r, B r < 2 ^ 8) :
    ∀ n, (List.range n).foldl (fun w r ↦ w ||| B r <<< (8 * r)) 0 < 2 ^ (8 * n)
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have ih := foldl_or_bytes_lt B hB n
    refine Nat.or_lt_two_pow (lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by omega))) ?_
    rw [Nat.shiftLeft_eq, show 8 * (n + 1) = 8 + 8 * n by ring, pow_add]
    exact Nat.mul_lt_mul_of_pos_right (hB n) (Nat.two_pow_pos _)

/-- `RowMaps::rows` writes `u64`s. -/
theorem words_mapRow (F : PowerField) (fold : ℕ → ℕ → ℕ) (block : ℕ → ℕ) (half : ℕ) :
    Words (3 * keccakBits) (mapRow F fold block half) :=
  PowerField.words_setRow fun j _ _ _ ↦
    foldl_or_bytes_lt _ (fun _ ↦ outByte_lt F fold block j half _) 8

theorem rep_mapRow {s : E} {tb : ℕ → ℕ → Limbs} (h : PowerBasis.new (toF s) = some tb)
    (cs : List E) (block : ℕ → ℕ) (half : ℕ) :
    Rep s (mapRow (fieldOf tb s) (foldWords tb cs) block half)
      (Layer.groupRow s (eqTable cs) block half) :=
  ⟨words_mapRow _ _ _ _, fun _ hj ↦ (groupRow_eq_mapRow h cs block half hj).symm⟩

/-- The scratch's padding rows read at `s`. -/
def readPads (s : E) (P : Array WRow) : Array Row :=
  P.map fun r ↦ Array.ofFn (n := keccakBits) fun j ↦ entryAt r keccakBits j.val s

theorem repArr_readPads (s : E) {P : Array WRow}
    (hP : ∀ i, Words (3 * keccakBits) (P.getD i zeroRow)) : RepArr s P (readPads s P) := fun i ↦ by
  by_cases hi : i < P.size
  · have hg : P.getD i zeroRow = P[i] := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]
    have hm : (readPads s P).getD i #[] =
        Array.ofFn (n := keccakBits) fun j ↦ entryAt P[i] keccakBits j.val s := by
      simp [readPads, Array.getD_eq_getD_getElem?, hi]
    refine ⟨hP i, fun j hj ↦ ?_⟩
    rw [hm, hg, Layer.getD_ofFn_lt _ (show j < keccakBits from hj)]
  · rw [Layer.getD_of_le _ (by omega), Layer.getD_of_le _ (by simp [readPads]; omega)]
    exact rep_zero s

theorem rep_replicate (s : E) : Rep s zeroRow (Array.replicate keccakBits 0) :=
  ⟨(rep_zero s).words, fun j hj ↦ by
    rw [(rep_zero s).get j hj]
    simp [Array.getD_eq_getD_getElem?, show j < keccakBits from hj]⟩

/-- **`Layer::table` on words is the model's**, the scratch's padding rows read at `s`. -/
theorem tablePassW_eq {s : E} {tb : ℕ → ℕ → Limbs} (h : PowerBasis.new (toF s) = some tb)
    (W : LayerWitness) (rounds : List ℕ) (rd : RoundData) (cs point : List E) (layout : Layer.Rows)
    {padsIn : Array WRow} (hpads : ∀ i, Words (3 * keccakBits) (padsIn.getD i zeroRow)) :
    RepArr s (tablePassW tb s W rounds rd cs point layout padsIn).1
        (Layer.tablePass W rounds rd s cs point layout (readPads s padsIn)).1 ∧
      RepArr s (tablePassW tb s W rounds rd cs point layout padsIn).2.1
        (Layer.tablePass W rounds rd s cs point layout (readPads s padsIn)).2.1 ∧
      (tablePassW tb s W rounds rd cs point layout padsIn).2.2 =
        (Layer.tablePass W rounds rd s cs point layout (readPads s padsIn)).2.2 := by
  have hw : ∀ seg r, Rep s (tableWriteW tb s W rounds cs seg r)
      (Layer.groupRow s (eqTable cs) (W.layer (rounds.getD seg 0) (r / 2)) (r % 2)) :=
    fun _ _ ↦ rep_mapRow h cs _ _
  have hp : RepArr s (tablePadsW tb s W rounds cs padsIn)
      (Array.ofFn (n := 2 ^ W.shape.segLog) fun m ↦
        if m.val < rounds.length then
          if W.written < W.shape.nBlocks then
            Layer.groupRow s (eqTable cs) (W.layer (rounds.getD m.val 0) W.written) 0
          else (readPads s padsIn).getD m.val #[]
        else Array.replicate keccakBits 0) :=
    repArr_ofFn fun m ↦ by
      split_ifs
      · exact rep_mapRow h cs _ _
      · exact repArr_readPads s hpads _
      · exact rep_replicate s
  refine ⟨passW_table rd _ point hw, hp, passW_values h rd _ hp point hw⟩

/-! ## The tail -/

/-- The tail's state on words stands for the model's: the same values, claim, challenges and
layout, and a table that stands for the model's. -/
structure TailRep (s : E) (tw : TailStateW) (ts : TailState) : Prop where
  values : tw.values = ts.values
  quad : tw.quad = ts.quad
  value : tw.value = ts.value
  point : tw.point = ts.point
  bound : tw.bound = ts.bound
  layout : tw.layout = ts.layout
  src : RepArr s tw.src ts.src

/-- **The tail on words makes the model's moves.** -/
theorem tailRoundsW_eq {β : Type} {s : E} {tb : ℕ → ℕ → Limbs}
    (h : PowerBasis.new (toF s) = some tb) (rd : RoundData) {padsW : Array WRow}
    {pads : Array Row} (hp : RepArr s padsW pads) (KW : TailStateW → Script β)
    (K : TailState → Script β) (hK : ∀ tw ts, TailRep s tw ts → KW tw = K ts) :
    ∀ (coords : List E) (tw : TailStateW) (ts : TailState), TailRep s tw ts →
      (tailRoundsW tb s rd padsW coords tw).bind KW = (Layer.tailRounds rd pads coords ts).bind K
  | [], tw, ts, hr => by
    simp only [tailRoundsW, Layer.tailRounds, Script.ret_bind]
    exact hK tw ts hr
  | r :: rest, ⟨v, q, val, pt, bd, lay, srcW⟩, ⟨v', q', val', pt', bd', lay', src⟩, hr => by
    obtain ⟨hv, hq, hval, hpt, hbd, hlay, hsrc⟩ := hr
    dsimp only at hv hq hval hpt hbd hlay hsrc
    subst hv hq hval hpt hbd hlay
    simp only [tailRoundsW, Layer.tailRounds, valueAtOneW_eq h rd hsrc hp, Script.bind_assoc]
    refine Script.bind_congr fun x _ ↦ ?_
    obtain ⟨ch, value⟩ := x
    have hf := foldPassW_eq h rd hsrc hp lay (bd ++ [ch]) (rest.drop 1)
    have hrep : TailRep s
        ⟨(foldPassW tb s rd srcW lay padsW (bd ++ [ch]) (rest.drop 1)).2.1.1,
          (foldPassW tb s rd srcW lay padsW (bd ++ [ch]) (rest.drop 1)).2.1.2, value, pt ++ [ch], [],
          (foldPassW tb s rd srcW lay padsW (bd ++ [ch]) (rest.drop 1)).2.2,
          (foldPassW tb s rd srcW lay padsW (bd ++ [ch]) (rest.drop 1)).1⟩
        ⟨(Layer.foldPass rd src lay pads (bd ++ [ch]) (rest.drop 1)).2.1.1,
          (Layer.foldPass rd src lay pads (bd ++ [ch]) (rest.drop 1)).2.1.2, value, pt ++ [ch], [],
          (Layer.foldPass rd src lay pads (bd ++ [ch]) (rest.drop 1)).2.2,
          (Layer.foldPass rd src lay pads (bd ++ [ch]) (rest.drop 1)).1⟩ :=
      ⟨by rw [hf.1], by rw [hf.1], rfl, rfl, rfl, by rw [hf.1], hf.2⟩
    rcases q with _ | q
    · exact tailRoundsW_eq h rd hp KW K hK rest _ _ hrep
    · dsimp only
      split_ifs
      · exact tailRoundsW_eq h rd hp KW K hK rest _ _ hrep
      · exact tailRoundsW_eq h rd hp KW K hK rest _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, hsrc⟩

/-! ## `prove_layer` -/

theorem blockNat_blocksOf {W : LayerWitness} (hW : ∀ r g k, W.layer r g k < 2 ^ 64) (r g : ℕ) :
    W.layer r g = blockNat (blocksOf W r g) :=
  funext fun k ↦ by
    simp only [blockNat, blocksOf, BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt (hW r g k)).symm

/-- `skip_sums`' mixed points are the model's. -/
theorem mixedW_eq {s : E} {tb : ℕ → ℕ → Limbs} (h : PowerBasis.new (toF s) = some tb)
    (W : LayerWitness) (step : ℕ) (claim : KeccakClaim) (hlen : 1600 ≤ claim.weights.length)
    (hW : ∀ r g k, W.layer r g k < 2 ^ 64) :
    mixedW tb W step claim s = Layer.mixedSums W step claim s := by
  refine Layer.ext_getD (by simp [mixedW, Layer.mixedSums]) fun i hi ↦ ?_
  have hi : i < 65 := by simpa [mixedW, Layer.mixedCount] using hi
  rw [mixedW, Layer.getD_ofFn_lt _ (show i < Layer.mixedCount from hi),
    mixedSums_eq_skip h W step claim hlen (blocksOf W) (blockNat_blocksOf hW) hi]

/-- **`prove_layer`'s rounds over the packs and segments on words are the model's**, the scratch's
padding rows read at `s`. -/
theorem packPhaseW_eq {s : E} (h : PowerBasis.new (toF s) = some (basisAt s)) (W : LayerWitness)
    {padsIn : Array WRow} (hpads : ∀ i, Words (3 * keccakBits) (padsIn.getD i zeroRow))
    (step : ℕ) (claim : KeccakClaim) (hlen : 1600 ≤ claim.weights.length)
    (hW : ∀ r g k, W.layer r g k < 2 ^ 64) (perPack : Array (Array E)) (value : E) :
    packPhaseW W padsIn step claim perPack s value =
      Layer.packPhase W (readPads s padsIn) step claim perPack s value := by
  unfold packPhaseW Layer.packPhase
  have hsk : skipSumsW (mixedW (basisAt s) W step claim s) (Layer.binarySums claim perPack s) =
      Layer.skipSums W step claim s (Layer.binarySums claim perPack s) := by
    rw [mixedW_eq h W step claim hlen hW]
    rfl
  dsimp only
  rw [hsk]
  refine Script.bind_congr fun x _ ↦ ?_
  obtain ⟨_, value, point⟩ := x
  dsimp only
  obtain ⟨h1, h2, h3⟩ := tablePassW_eq h W (W.rounds step) ⟨claim.weights.toArray, sumE (Layer.muAt s)⟩
    point (claim.point.drop (skipVars + 1)) ⟨2 * W.shape.nBlocks, 2 * W.written, 2 ^ W.shape.segLog⟩
    hpads
  refine tailRoundsW_eq h _ h2 _ _ (fun tw ts hr ↦ ?_) _ _ _
    ⟨congrArg (fun x : PassValues ↦ x.1) h3, congrArg (fun x : PassValues ↦ x.2) h3, rfl, rfl, rfl,
      rfl, h1⟩
  rw [hr.point]
  exact congrArg (fun row ↦ Script.ret (ts.point, row))
    (congrArg Array.ofFn (funext fun j ↦ (hr.src 0).get j.val j.isLt))

/-- **Every layer point has a power basis**: `PowerBasis::new` succeeds at `keccakLayerPoint t` for
every challenge `t`, which `prove_layer`'s `expect` (`prover.rs:778`) asserts.

Not proved here. The argument (`verifier/src/keccak.rs`, `layer_point`):
1. `PowerBasis::new(s)` eliminates on the limbs of `1, s, …, s^191`, and it finds a pivot in every
   row iff those 192 elements are independent over `GF(2)`, i.e. iff `s` generates `E = GF(2^192)`
   over `GF(2)`. Only the converse, `toPoly_eval`, is proved (`Clmul.PowerBasis`).
2. `s` generates `E` iff it lies in no maximal proper subfield, `K = GF(2^64)` or `GF(2^96)`.
3. With `Tr` the absolute trace, `Tr(y·s) = Tr(t^2 + t + x^61) = Tr(x^61) = 1`, as `Tr(t^2) = Tr(t)`,
   `y·yInv = 1`, and `x^61` has trace one.
4. For `u` in `K`, `Tr(y·u) = Tr_K(u·(y + y^(2^64) + y^(2^128))) = 0`; for `u` in `GF(2^96)`,
   `Tr(y·u) = Tr_96(u·(y + y^(2^96))) = 0`. Those two sums are zero (the test
   `the_point_constants_have_their_traces`). So `s` is in neither subfield.

Points 3 and 4 are finite checks on constants plus the trace's Frobenius invariance; points 1 and 2
need the completeness of the elimination and the subfields of `GF(2^192)`. -/
def LayerPointsHaveBasis : Prop := ∀ t, (PowerBasis.new (toF (keccakLayerPoint t))).isSome

/-- `PowerBasis::new` succeeds at `s` with `basisAt s`. -/
theorem basisAt_spec {s : E} (h : (PowerBasis.new (toF s)).isSome) :
    PowerBasis.new (toF s) = some (basisAt s) := by
  unfold basisAt
  cases hc : PowerBasis.new (toF s) with
  | none => rw [hc] at h; cases h
  | some tb => rfl

/-- **`prove_layer` on words is `layerProve`**: its moves and its claim are the statement's, when
the witness's blocks are `u64` words holding the statement's masks, the claim has its `1600`
position weights, the scratch's padding rows are `u64` words, and `PowerBasis::new` succeeds at
every layer point. -/
theorem proveLayerW_eq {W : LayerWitness} {padsIn : Array WRow} {step P d : ℕ} {col : ℕ → K}
    (hP : 5 ≤ P) (h : BlocksHold W step P (layerMasks col P (11 - d))) (claim : KeccakClaim)
    (hlen : claim.point.length = P + 1) (hw : 1600 ≤ claim.weights.length)
    (hW : ∀ r g k, W.layer r g k < 2 ^ 64)
    (hpads : ∀ i, Words (3 * keccakBits) (padsIn.getD i zeroRow))
    (hbasis : LayerPointsHaveBasis) :
    proveLayerW W padsIn step claim = layerProve col P d claim := by
  unfold proveLayerW layerProve
  dsimp only
  rw [Layer.productCoeffs_eq hP h claim hlen]
  refine Script.bind_congr fun _ _ ↦ ?_
  refine congrArg Script.sample (funext fun t ↦ ?_)
  simp only [Script.ret_bind]
  have hp := Layer.packPhaseCorrect (padsIn := readPads (keccakLayerPoint t) padsIn) hP h claim hlen t
  rw [Layer.productCoeffs_eq hP h claim hlen] at hp
  rw [packPhaseW_eq (basisAt_spec (hbasis t)) W hpads step claim hw hW, hp, Layer.packRoundsSpec,
    Script.bind_assoc]
  refine Script.bind_congr fun pk _ ↦ ?_
  rw [Script.ret_bind]
  dsimp only
  rw [Layer.finishLayer_eq claim _ pk.1 (pk.2.get 0)]

end

end ProverAsm.Model.KeccakGkr.Callees
