module

public import ProverAsm.Model.KeccakGkr.Layer.Folds
public import ProverAsm.Model.KeccakGkr.Layer.Values

/-!
# The rounds on the table

`prove_layer`'s rounds after the bit-level ones (`tailRounds`) are the statement's last pack
rounds (`tailRounds_eq`). The table stands for the rows of a statement's pack state, and the
challenges bound since it was written (at most one, when the round after it reads a quad) fold
those rows into the current state (`TailInv`). In order:

* `LayoutOK`: a table layout of `2^k` rows, and what `Rows.next` makes of it;
* `pass_valuesOK`: a pass gives the round's values at `0` and infinity and, from a quad, the next
  round's at each challenge (`ValuesOK`);
* `tail_coeffs`: a round's coefficients are the statement's, from the claim (`roundCoefficients_eq`)
  when the round's coordinate is not zero, from the value at one (`valueAtOne_eq`) when it is;
* `tailInv_fold`, `tailInv_quad`: a fold and a pass, or a quad, keep the invariant;
* `tailRounds_eq`: the rounds.
-/

namespace ProverAsm.Model.KeccakGkr.Layer

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Prover.KeccakGkr

@[expose] public section

/-! ## Layouts -/

/-- A table layout of `2^k` rows: `2^a` rows a segment, one or two segments, and the one row live
when there is one row. -/
structure LayoutOK (L : Rows) (k : ℕ) : Prop where
  total : L.m * L.segments = 2 ^ k
  segs : L.segments = 1 ∨ L.segments = 2
  pow : ∃ a, L.m = 2 ^ a
  one : L.m = 1 → L.live = 1 ∧ L.segments = 1

/-- A layout of at least two rows has at least two a segment. -/
theorem LayoutOK.two_le {L : Rows} {k : ℕ} (h : LayoutOK L (k + 1)) : 2 ≤ L.m := by
  obtain ⟨a, ha⟩ := h.pow
  rcases a with _ | a
  · have h1 : L.m = 1 := by simpa using ha
    have ht := h.total
    rw [h1, (h.one h1).2, pow_succ] at ht
    omega
  · rw [ha, pow_succ]
    have := Nat.two_pow_pos a
    omega

/-- **`Rows.next` halves the rows.** -/
theorem LayoutOK.next {L : Rows} {k : ℕ} (h : LayoutOK L (k + 1)) : LayoutOK L.next k := by
  have h2 := h.two_le
  have ht := h.total
  rw [pow_succ] at ht
  obtain ⟨a, ha⟩ := h.pow
  unfold Rows.next
  split
  · rename_i hm
    rw [hm] at ht
    refine ⟨by dsimp only; omega, Or.inl rfl, ?_, fun h1 ↦ ⟨by dsimp only at h1 ⊢; omega, rfl⟩⟩
    rcases h.segs with hs | hs
    · exact ⟨0, by dsimp only; rw [hs]; rfl⟩
    · exact ⟨1, by dsimp only; rw [hs]; rfl⟩
  · rename_i hm
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 2 := by
      refine ⟨a - 2, ?_⟩
      rcases a with _ | _ | a
      · simp at ha; omega
      · simp at ha; omega
      · omega
    rw [pow_succ, pow_succ] at ha
    refine ⟨?_, h.segs, ⟨b + 1, ?_⟩, fun h1 ↦ ?_⟩ <;> dsimp only at *
    · rw [ha] at ht ⊢
      rcases h.segs with hs | hs <;> rw [hs] at ht ⊢ <;> omega
    · rw [ha, pow_succ]; omega
    · omega

/-- Binding `cs` halves the rows `|cs|` times. -/
theorem LayoutOK.foldl_next {k : ℕ} (cs : List E) :
    ∀ {L : Rows}, LayoutOK L (k + cs.length) → LayoutOK (cs.foldl (fun l _ ↦ l.next) L) k := by
  induction cs with
  | nil => intro L h; simpa using h
  | cons c cs ih =>
    intro L h
    rw [List.foldl_cons]
    exact ih (LayoutOK.next (k := k + cs.length) h)

/-- The rows' exponent from the segment's and the segments'. -/
theorem LayoutOK.exp {L : Rows} {k a : ℕ} (h : LayoutOK L k) (ha : L.m = 2 ^ a) :
    k = a + if L.segments = 2 then 1 else 0 := by
  have ht := h.total
  rw [ha] at ht
  rcases h.segs with hs | hs
  · rw [hs, Nat.mul_one] at ht
    rw [hs, show (if (1 : ℕ) = 2 then 1 else 0) = 0 from rfl, Nat.add_zero]
    exact (Nat.pow_right_injective le_rfl ht).symm
  · rw [hs, ← pow_succ] at ht
    rw [hs, show (if (2 : ℕ) = 2 then 1 else 0) = 1 from rfl]
    exact (Nat.pow_right_injective le_rfl ht).symm

/-- A row of segment `seg` lies among the layout's rows. -/
theorem lt_rows {L : Rows} {seg r : ℕ} (hseg : seg < L.segments) (hr : r < L.m) :
    r + L.m * seg < L.m * L.segments := by
  have := Nat.mul_le_mul_left L.m (Nat.succ_le_of_lt hseg)
  rw [Nat.mul_succ] at this
  omega

/-- A table that stands for `T` stands for the rows that agree with `T` on the layout's. -/
theorem TableRepr.congr {T U : ℕ → ℕ → E} {L : Rows} {src pads : Array Row}
    (h : TableRepr T L src pads) (hTU : ∀ z < L.m * L.segments, ∀ j < 1600, T z j = U z j) :
    TableRepr U L src pads where
  live_le := h.live_le
  get seg hseg r hr j hj := by rw [h.get seg hseg r hr j hj, hTU _ (lt_rows hseg hr) j hj]

/-! ## A pass's values -/

/-- What a pass gives the rounds on the state `st`: the round's values at `0` and infinity, and,
from a quad, the next round's at each challenge. -/
def ValuesOK (κ : E) (w : Array E) (st : PackState) (v : PassValues) : Prop :=
  v.1 = ((packRound κ w st).getD 0 0, (packRound κ w st).getD 2 0) ∧
  ∀ q, v.2 = some q → ∀ c, q.at c =
    ((packRound κ w (packFold st c)).getD 0 0, (packRound κ w (packFold st c)).getD 2 0)

theorem add_add_self (x y : E) : x + (x + y) = y := by rw [← add_assoc, add_self_E, zero_add]

/-- A round's values at `0` and infinity, on a state whose coordinates are `r :: rest`. -/
theorem packRound_getD_zero (κ : E) (w : Array E) {st : PackState} {r : E} {rest : List E}
    (hst : st.rest = r :: rest) :
    (packRound κ w st).getD 0 0 = ∑ z ∈ Finset.range (2 ^ rest.length),
      (eqTable rest).getD z 0 * chiSum κ w (st.get (2 * z)) := by
  rw [packRound_eq, hst]
  simp only [List.length_cons, Nat.add_sub_cancel, List.tail_cons, List.getD_cons_zero]

theorem packRound_getD_two (κ : E) (w : Array E) {st : PackState} {r : E} {rest : List E}
    (hst : st.rest = r :: rest) :
    (packRound κ w st).getD 2 0 = ∑ z ∈ Finset.range (2 ^ rest.length),
      (eqTable rest).getD z 0 * quadSum w (fun j ↦ st.get (2 * z) j + st.get (2 * z + 1) j) := by
  rw [packRound_eq, hst]
  simp only [List.length_cons, Nat.add_sub_cancel, List.tail_cons, List.getD_cons_succ,
    List.getD_cons_zero]

/-- **A pass's values** on a table that stands for the rows of `st`, its point the coordinates
after the round's. -/
theorem pass_valuesOK (rd : RoundData) {st : PackState} {r : E} {rest : List E}
    (hst : st.rest = r :: rest) (T : ℕ → ℕ → E) {L : Rows} {pads : Array Row}
    (write : ℕ → ℕ → Row) (hL : LayoutOK L (rest.length + 1)) (hlive : L.live ≤ L.m)
    (hT : ∀ z < 2 ^ (rest.length + 1), ∀ j < 1600, T z j = st.get z j)
    (hw : ∀ seg < L.segments, ∀ r < L.live, ∀ j < 1600, (write seg r).getD j 0 = T (r + L.m * seg) j)
    (hp : ∀ seg < L.segments, ∀ r, L.live ≤ r → r < L.m → ∀ j < 1600,
      (pads.getD seg #[]).getD j 0 = T (r + L.m * seg) j) :
    ValuesOK rd.kappa rd.weights st (pass rd L pads rest write).2 := by
  have ht := hL.total
  have h2 := hL.two_le
  have hw' : ∀ seg < L.segments, ∀ r < L.live, ∀ j < 1600,
      (write seg r).getD j 0 = st.get (r + L.m * seg) j := fun seg hs r hr j hj ↦ by
    rw [hw seg hs r hr j hj, hT _ (ht ▸ lt_rows hs (by omega)) j hj]
  have hp' : ∀ seg < L.segments, ∀ r, L.live ≤ r → r < L.m → ∀ j < 1600,
      (pads.getD seg #[]).getD j 0 = st.get (r + L.m * seg) j := fun seg hs r h1 h2 j hj ↦ by
    rw [hp seg hs r h1 h2 j hj, hT _ (ht ▸ lt_rows hs h2) j hj]
  obtain ⟨a, ha⟩ := hL.pow
  rcases (show a = 1 ∨ 2 ≤ a by
      rcases a with _ | _ | a
      · simp at ha; omega
      · omega
      · omega) with rfl | ha2
  · -- Pairs of rows: no quad.
    have hm : L.m = 2 := by simpa using ha
    have hseg : L.segments = 2 ^ rest.length := by rw [hm, pow_succ] at ht; omega
    rw [pass_values_two rd st.get rest write hm hlive hw' hp']
    refine ⟨?_, fun q hq ↦ by simp at hq⟩
    rw [packRound_getD_zero _ _ hst, packRound_getD_two _ _ hst, hseg]
  · -- Quads of rows.
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 2 := ⟨a - 2, by omega⟩
    rw [pow_succ, pow_succ] at ha
    have h4 : 4 ≤ L.m := by have := Nat.two_pow_pos b; omega
    have hm4 : L.m % 4 = 0 := by omega
    have hN : 2 * (L.segments * (L.m / 4)) = 2 ^ rest.length := by
      rw [ha, pow_succ] at ht
      rw [ha]
      rcases hL.segs with hs | hs <;> rw [hs] at ht ⊢ <;> omega
    have hne : rest ≠ [] := by
      intro h0
      rw [h0, List.length_nil, pow_zero] at hN
      omega
    obtain ⟨r', rest', rfl⟩ := List.exists_cons_of_ne_nil hne
    have hv := pass_values_four rd st.get (r' :: rest') write h4 hm4 hne hlive hw' hp'
    dsimp only at hv
    rw [hv]
    refine ⟨?_, ?_⟩
    · rw [packRound_getD_zero _ _ hst, packRound_getD_two _ _ hst, hN]
    rintro q hq c
    obtain rfl := Option.some.inj hq
    have hN' : L.segments * (L.m / 4) = 2 ^ rest'.length := by
      rw [List.length_cons, pow_succ] at hN; omega
    have hfold : (packFold st c).rest = r' :: rest' := by
      rw [show (packFold st c).rest = st.rest.tail from rfl, hst, List.tail_cons]
    have hlt (G : ℕ) (hG : G < 2 ^ rest'.length) (i : ℕ) (hi : i < 2) :
        2 * G + i < 2 ^ (st.rest.length - 1) := by
      rw [hst, List.length_cons, List.length_cons, Nat.add_sub_cancel, pow_succ]; omega
    have hlo (G : ℕ) (hG : G < 2 ^ rest'.length) {j : ℕ} (hj : j < 1600) :
        (packFold st c).get (2 * G) j = st.get (4 * G) j + c * (st.get (4 * G) j +
          st.get (4 * G + 1) j) := by
      rw [packFold_get st c (by simpa using hlt G hG 0 (by decide)) hj,
        show 2 * (2 * G) = 4 * G by ring]
    have hhi (G : ℕ) (hG : G < 2 ^ rest'.length) {j : ℕ} (hj : j < 1600) :
        (packFold st c).get (2 * G + 1) j = st.get (4 * G + 2) j + c * (st.get (4 * G + 2) j +
          st.get (4 * G + 3) j) := by
      rw [packFold_get st c (hlt G hG 1 (by decide)) hj,
        show 2 * (2 * G + 1) = 4 * G + 2 by ring]
    rw [packRound_getD_zero _ _ hfold, packRound_getD_two _ _ hfold, hN', List.drop_one,
      List.tail_cons]
    simp only [Quad.at]
    refine Prod.ext ?_ ?_ <;> dsimp only <;>
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib] <;>
      refine Finset.sum_congr rfl fun G hG ↦ ?_ <;> have hG := Finset.mem_range.1 hG
    · rw [chiSum_congr _ _ fun j hj ↦ hlo G hG hj, chiSum_line]
      simp only [add_add_self]
      ring
    · rw [quadSum_congr _ fun j hj ↦ show (packFold st c).get (2 * G) j +
          (packFold st c).get (2 * G + 1) j = (st.get (4 * G) j + st.get (4 * G + 2) j) +
          c * ((st.get (4 * G) j + st.get (4 * G + 2) j) +
            (st.get (4 * G + 1) j + st.get (4 * G + 3) j)) by
        rw [hlo G hG hj, hhi G hG hj]; ring, quadSum_line]
      simp only [add_add_self]
      ring

/-! ## A round's coefficients -/

/-- **A round's coefficients are the statement's**: from the claim when the round's coordinate is
not zero, from the value at one when it is. -/
theorem tail_coeffs (rd : RoundData) {st : PackState} {r : E} {rest : List E}
    (hst : st.rest = r :: rest) {values : E × E} {value one : E}
    (hv : values = ((packRound rd.kappa rd.weights st).getD 0 0,
      (packRound rd.kappa rd.weights st).getD 2 0))
    (hval : value = fullSum rd.kappa rd.weights st)
    (hone : r = 0 → one = ∑ k ∈ Finset.range (2 ^ rest.length),
      (eqTable rest).getD k 0 * chiSum rd.kappa rd.weights (st.get (2 * k + 1))) :
    (if r = 0 then
      [(roundCoefficients values.1 values.2 value r).getD 0 0, values.1 + values.2 + one,
        (roundCoefficients values.1 values.2 value r).getD 2 0]
    else roundCoefficients values.1 values.2 value r) = packRound rd.kappa rd.weights st := by
  have hR := packRound_eq rd.kappa rd.weights st
  rw [hst] at hR
  simp only [List.length_cons, Nat.add_sub_cancel, List.tail_cons] at hR
  rw [hR] at hv ⊢
  obtain rfl := hv
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  split_ifs with hr
  · rw [hone hr]
    simp only [roundCoefficients, List.getD_cons_zero, List.getD_cons_succ, List.cons.injEq,
      and_true, true_and, mul_add, Finset.sum_add_distrib]
    ring
  · refine roundCoefficients_eq hr ?_
    rw [hval, fullSum_eq_round _ _ hst, hR, polyEval_three, polyEval_three]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    ring

/-! ## The invariant -/

/-- **The rounds' state stands for the statement's pack state `st`**: the table holds the rows of
`base`, which the challenges bound since it was written (`ts.bound`, at most one) fold into `st`;
the values are `st`'s round's and the quad the next round's; a pending challenge leaves no quad,
and the coordinate after it is not zero; the claim is `st`'s. -/
structure TailInv (rd : RoundData) (pads : Array Row) (st : PackState) (ts : TailState)
    (base : PackState) : Prop where
  bound : ts.bound.length ≤ 1
  fold : st = ts.bound.foldl packFold base
  rest : base.rest.length = st.rest.length + ts.bound.length
  layout : LayoutOK ts.layout base.rest.length
  table : TableRepr base.get ts.layout ts.src pads
  values : st.rest ≠ [] → ValuesOK rd.kappa rd.weights st (ts.values, ts.quad)
  pending : ts.bound ≠ [] → ts.quad = none ∧ st.rest.headD 0 ≠ 0
  value : ts.value = fullSum rd.kappa rd.weights st

/-- **A fold and a pass keep the invariant**: the table the pass writes stands for the rows of the
state after the round. -/
theorem tailInv_fold (rd : RoundData) {pads : Array Row} {st base : PackState} {ts : TailState}
    {r : E} {rest : List E} (h : TailInv rd pads st ts base) (hst : st.rest = r :: rest) (ch : E)
    (point : List E) :
    TailInv rd pads (packFold st ch)
      ⟨(foldPass rd ts.src ts.layout pads (ts.bound ++ [ch]) (rest.drop 1)).2.1.1,
        (foldPass rd ts.src ts.layout pads (ts.bound ++ [ch]) (rest.drop 1)).2.1.2,
        fullSum rd.kappa rd.weights (packFold st ch), point, [],
        (foldPass rd ts.src ts.layout pads (ts.bound ++ [ch]) (rest.drop 1)).2.2,
        (foldPass rd ts.src ts.layout pads (ts.bound ++ [ch]) (rest.drop 1)).1⟩
      (packFold st ch) := by
  set cs := ts.bound ++ [ch] with hcs
  have hlen : cs.length = ts.bound.length + 1 := by rw [hcs, List.length_append]; rfl
  have hst' : (packFold st ch).rest = rest := by
    rw [show (packFold st ch).rest = st.rest.tail from rfl, hst, List.tail_cons]
  have hfold : packFold st ch = cs.foldl packFold base := by
    rw [hcs, List.foldl_append, ← h.fold]; rfl
  have hrest : base.rest.length = rest.length + cs.length := by
    rw [h.rest, hst, hlen, List.length_cons]; omega
  have hL := h.layout
  rw [hrest] at hL
  obtain ⟨a, ha⟩ := hL.pow
  have h2 : 2 ≤ ts.layout.m := by
    have := hL
    rw [show rest.length + cs.length = (rest.length + ts.bound.length) + 1 by omega] at this
    exact this.two_le
  have ha1 : 1 ≤ a := by
    rcases a with _ | a
    · simp at ha; omega
    · omega
  have hF := foldPass_write h.table cs (by have := h.bound; omega) ha ha1
    (by rw [← hL.exp ha]; omega)
  obtain ⟨hlive, hw, hp⟩ := hF
  have hdst := LayoutOK.foldl_next cs hL
  have hT : ∀ z < 2 ^ rest.length, ∀ j < 1600, foldRows cs base.get z j = (packFold st ch).get z j :=
    fun z hz j hj ↦ by
      rw [hfold, foldl_packFold_get' base cs (by omega) (by rw [hrest, Nat.add_sub_cancel]; exact hz) hj]
  rw [foldPass_eq]
  refine ⟨by simp, by rfl, by simp [hst'], by rw [hst']; exact hdst, ?_, fun hne ↦ ?_,
    fun h0 ↦ absurd rfl h0, rfl⟩
  · exact (pass_table rd _ _ _ hlive hw hp).congr fun z hz j hj ↦ hT z (hdst.total ▸ hz) j hj
  · rw [hst'] at hne
    obtain ⟨r', rest', rfl⟩ := List.exists_cons_of_ne_nil hne
    exact pass_valuesOK rd hst' _ _ hdst hlive hT hw hp

/-- **A quad keeps the invariant**, the table unchanged and the challenge pending, when the
coordinate after the round's is not zero. -/
theorem tailInv_quad (rd : RoundData) {pads : Array Row} {st base : PackState} {ts : TailState}
    {r : E} {rest : List E} (h : TailInv rd pads st ts base) (hst : st.rest = r :: rest) {q : Quad}
    (hq : ts.quad = some q) (h0 : rest.headD 0 ≠ 0) (ch : E) (point : List E) :
    TailInv rd pads (packFold st ch)
      ⟨q.at ch, none, fullSum rd.kappa rd.weights (packFold st ch), point, ts.bound ++ [ch],
        ts.layout, ts.src⟩ base := by
  have hb : ts.bound = [] := by
    by_contra hne
    rw [(h.pending hne).1] at hq
    cases hq
  have hst' : (packFold st ch).rest = rest := by
    rw [show (packFold st ch).rest = st.rest.tail from rfl, hst, List.tail_cons]
  have hvals := h.values (by rw [hst]; exact List.cons_ne_nil _ _)
  refine ⟨by simp [hb], ?_, ?_, h.layout, h.table, fun _ ↦ ⟨hvals.2 q hq ch, ?_⟩,
    fun _ ↦ ⟨rfl, by rw [hst']; exact h0⟩, rfl⟩
  · rw [hb, List.nil_append, List.foldl_cons, List.foldl_nil, ← List.foldl_nil (f := packFold)
      (b := base), ← hb, ← h.fold]
  · rw [h.rest, hb, hst, hst']; simp
  · intro q' hq'; cases hq'

/-- **The last state's table holds its row**: no challenge is pending, and the one row is live. -/
theorem tailInv_last {rd : RoundData} {pads : Array Row} {st base : PackState} {ts : TailState}
    (h : TailInv rd pads st ts base) (hst : st.rest = []) {j : ℕ} (hj : j < 1600) :
    (ts.src.getD 0 #[]).getD j 0 = st.get 0 j := by
  have hb : ts.bound = [] := by
    by_contra hne
    exact (h.pending hne).2 (by rw [hst]; rfl)
  have hbase : st = base := by rw [h.fold, hb]; rfl
  subst hbase
  have hL := h.layout
  rw [hst, List.length_nil] at hL
  have ht := hL.total
  rw [pow_zero] at ht
  have hm : ts.layout.m = 1 := Nat.eq_one_of_mul_eq_one_right ht
  obtain ⟨hl, hs⟩ := hL.one hm
  have := h.table.get 0 (by omega) 0 (by omega) j hj
  simpa [Rows.row, show 0 < ts.layout.live by omega] using this

/-! ## The rounds -/

/-- **The rounds on the table are the statement's last pack rounds**: from a state that stands for
the statement's (`TailInv`), they send what the statement sends, and the challenges and the last
state they return are the statement's. -/
theorem tailRounds_eq {β : Type} (rd : RoundData) (pads : Array Row) (K' : TailState → Script β)
    (K : List E → PackState → Script β)
    (hK : ∀ ts st base, TailInv rd pads st ts base → st.rest = [] → K' ts = K ts.point st) :
    ∀ (coords : List E) (ts : TailState) (st base : PackState), TailInv rd pads st ts base →
      st.rest = coords →
      (tailRounds rd pads coords ts).bind K' =
        (sumcheckBy (packRound rd.kappa rd.weights) packFold (coords.map some) st).bind
          fun r ↦ K (ts.point ++ r.1) r.2
  | [], ts, st, base, h, hc => by
    simp only [tailRounds, List.map_nil, sumcheckBy, Script.ret_bind, List.append_nil]
    exact hK ts st base h hc
  | r :: rest, ts, st, base, h, hc => by
    have hcoef := tail_coeffs rd hc (h.values (by rw [hc]; exact List.cons_ne_nil _ _)).1
      h.value (one := valueAtOne rd ts.src ts.layout pads rest) fun hr ↦ by
        have hb : ts.bound = [] := by
          by_contra hne
          exact (h.pending hne).2 (by rw [hc]; exact hr)
        have hbase : st = base := by rw [h.fold, hb]; rfl
        subst hbase
        have hL := h.layout
        rw [hc, List.length_cons] at hL
        have h2 := hL.two_le
        obtain ⟨a, ha⟩ := hL.pow
        refine valueAtOne_eq rd st.get h.table h2 ?_ rest ?_
        · rcases a with _ | a
          · simp at ha; omega
          · rw [ha, pow_succ]; omega
        · have ht := hL.total
          rw [pow_succ] at ht
          rcases a with _ | a
          · simp at ha; omega
          · rw [ha, pow_succ] at ht ⊢
            rw [Nat.mul_div_cancel _ (by decide)]
            rw [Nat.mul_comm, ← Nat.mul_assoc, Nat.mul_comm] at ht
            omega
    simp only [tailRounds]
    rw [hcoef]
    simp only [bindRound, List.map_cons, sumcheckBy, wire, Script.bind_assoc]
    refine Script.bind_congr fun _ _ ↦ ?_
    simp only [Script.sampleE, Script.bind]
    congr 1
    funext ch
    simp only [polyEval_packRound]
    have hst' : (packFold st ch).rest = rest := by
      rw [show (packFold st ch).rest = st.rest.tail from rfl, hc, List.tail_cons]
    have hfold := fun pt ↦ tailRounds_eq rd pads K' K hK rest _ _ _
      (tailInv_fold rd h hc ch pt) hst'
    rcases hq : ts.quad with _ | q
    · simp only [hfold, List.append_assoc, List.singleton_append]
    · by_cases h0 : rest.headD 0 = 0
      · simp only [h0, ite_true, hfold, List.append_assoc, List.singleton_append]
      · simp only [h0, ite_false]
        rw [tailRounds_eq rd pads K' K hK rest _ _ _ (tailInv_quad rd h hc hq h0 ch _) hst']
        simp only [List.append_assoc, List.singleton_append]

end

end ProverAsm.Model.KeccakGkr.Layer
