/-
  LeanVM.Guest.B1.Opening.QueriesPlaced2

  The pointers an honest query loads through, and a level-0 iteration's honest valuation.
-/

module

public import LeanVM.Guest.B1.Opening.QueriesComplete1
public import LeanVM.Guest.B1.Opening.QueriesComplete3
public import LeanVM.Guest.B1.Opening.QueriesPlaced1

/-!
## The completeness of one query of `opening_queries`: every statement holds at the honest  values, and the query's result is its fold (or, at the final level, `0`).
-/

/-!
# One query, completeness

`QD.Ok` is what the opening, the windows and the challenges say of an honest query: the siblings,
the row's length, the walk's memory (`MemOk`), the position below `2^(pd + cd)`, the rounds at
`coefs` and, at the final level, the coefficients at `hs` and the fold equal to their novel sum
(`QueryHolds`' last clause). `foldVal_eq`: the guest's fold
of the honest values is the Spec's `foldRow` (`guestFold_value`). `query_complete`: at a valuation
that is the honest values on the query's indices, with the padding run `1, 0, 0, 0, 0`, every
statement of `oqQueryT` holds, its result is `qwFold` (or `0`), and its leaf cells the leaf's
digest's halves.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

theorem getD_extRow : ∀ (l : List K) (i : ℕ), 2 * i + 1 < l.length →
    (extRow l).getD i 0 = E.ofLimbs (l.getD (2 * i) 0) (l.getD (2 * i + 1) 0)
  | c0 :: c1 :: rest, 0, _ => by simp [extRow]
  | c0 :: c1 :: rest, i + 1, h => by
    rw [extRow, List.getD_cons_succ, getD_extRow rest i (by simp at h; omega)]
    simp only [show 2 * (i + 1) = 2 * i + 1 + 1 by omega, List.getD_cons_succ]
  | [_], _, h => by simp at h
  | [], _, h => by simp at h

theorem length_extRow' : ∀ l : List K, (extRow l).length = l.length / 2
  | _ :: _ :: rest => by simp only [extRow, List.length_cons, length_extRow' rest]; omega
  | [_] => by simp [extRow]
  | [] => rfl

theorem getD_reverse_map (l : List K) {i : ℕ} (h : i < l.length) :
    (l.reverse.map ofK).getD i 0 = ofK (l.getD (l.length - 1 - i) 0) := by
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getD_eq_getElem _ _ (by omega)]
  simp [List.getElem_reverse]

namespace QD

/-- What the opening, the windows and the challenges say of an honest query. -/
structure Ok (d : QD) (rd : Reader) (coefsv hsp : E) : Prop where
  hsibs : d.sibs.length = d.s.pd
  hrow : d.row.length = rowLen d.s.base d.s.folds
  hmem : d.wd.MemOk rd
  hcd : 1 ≤ d.cd
  hq : d.q < 2 ^ (d.s.pd + d.cd)
  hR : RoundsAt rd coefsv d.rounds
  hrl : d.rounds.length = d.s.folds
  hfin : d.s.final = 1 → WordsAt rd hsp d.hsv ∧ d.hsv.length = d.s.nHs ∧
    foldRow (lanesOf d.s.base d.row) (K.ofBits d.q) d.rounds =
      novelSum d.hsv (wsChain (d.s.vs.map K.ofBits) (eOfNat d.q)) d.s.nHs d.s.hsBits

variable (d : QD) {rd : Reader} {σ : Val}

/-- **The guest's fold of the honest values is the Spec's.** -/
theorem foldVal_eq (hs : d.s.RowShape) (hrow : d.row.length = rowLen d.s.base d.s.folds)
    (hrl : d.rounds.length = d.s.folds) :
    d.foldVal = foldRow (lanesOf d.s.base d.row) (K.ofBits d.q) d.rounds := by
  have hf1 : 1 ≤ d.s.folds := by rcases hs with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
  have hI : d.s.I = 2 ^ d.s.folds := rfl
  have h2 : 2 ^ d.s.folds = 2 * 2 ^ (d.s.folds - 1) := by rw [← pow_succ']; congr 1; omega
  rw [foldRow_eq, foldVal]
  refine guestFold_value hrl hf1 ?_ (acc := d.acc) (ts := d.t) (fun j _ ↦ rfl) (fun m hm ↦ ?_)
    (fun j _ m _ ↦ rfl)
  · unfold lanesOf; unfold rowLen at hrow
    split
    · rename_i hb
      simp only [hb, ↓reduceIte] at hrow
      simp [hrow]
    · rename_i hb
      simp only [hb, ↓reduceIte] at hrow
      rw [length_extRow', hrow]; omega
  · unfold acc lane0 lanesOf cell
    unfold rowLen at hrow
    split
    · rename_i hb
      simp only [hb, ↓reduceIte] at hrow ⊢
      rw [getD_reverse_map _ (by omega), getD_reverse_map _ (by omega), hrow, ← hI,
        show d.s.I - 1 - (2 * m + 1) = d.s.I - 2 - 2 * m by omega]
    · rename_i hb
      simp only [hb, ↓reduceIte] at hrow ⊢
      rw [getD_extRow _ _ (by omega), getD_extRow _ _ (by omega)]

/-- The final level's equation in the honest values' terms. -/
theorem finEq_of (hs : d.s.RowShape) (hrow : d.row.length = rowLen d.s.base d.s.folds)
    (hrl : d.rounds.length = d.s.folds)
    (h : foldRow (lanesOf d.s.base d.row) (K.ofBits d.q) d.rounds =
      novelSum d.hsv (wsChain (d.s.vs.map K.ofBits) (eOfNat d.q)) d.s.nHs d.s.hsBits) :
    d.finEq := by
  rw [finEq, d.foldVal_eq hs hrow hrl, h]; rfl

/-- The padding run a query emits. -/
theorem pad_of_emit (he : d.emit = true) (hv : d.Hv σ) :
    σ (.n d.prV) = word 1 0 ∧ ∀ i < 4, σ (.n (d.prV + 1 + i)) = word 0 0 := by
  have hk1 := d.k1_eq
  have hkL := d.kL_eq
  have hc := d.ch_eq
  have hcv := d.ch_le_v
  have hpl : d.padVals.length = 5 := by rw [padVals_length, he]; rfl
  have hpr : d.prV = d.k1 := by simp only [prV, oqPr, he, ↓reduceIte]; rfl
  refine ⟨?_, fun i hi => ?_⟩
  · have := d.hv_of hv (i := d.k1 + 0) (by omega) (by omega)
    rw [val_pad d he (by omega)] at this
    simpa only [hpr, Nat.add_zero, List.getD_cons_zero] using this
  · have := d.hv_of hv (i := d.k1 + (i + 1)) (by omega) (by omega)
    rw [val_pad d he (by omega)] at this
    rw [hpr, show d.k1 + 1 + i = d.k1 + (i + 1) by omega, this]
    interval_cases i <;> rfl

theorem rowLen_eq (hs : d.s.RowShape) : rowLen d.s.base d.s.folds = 2 * d.s.ncells := by
  rcases shape_nums hs with ⟨hb, hI, hn, -⟩ | ⟨hb, hI, hn, -⟩ <;>
    simp [rowLen, hb, ← hI, Oq.I, hn]

/-- The query's statements, by piece. -/
theorem oqQueryT_eq (s : Oq) (x bp cap flags coefs hs : V) (b : ℕ) (emit : Bool) (pr : ℕ) :
    oqQueryT s x bp cap flags coefs hs b emit pr =
      (oqPrepT s b ++ (if emit then oqPadT (oqK1 s b) else []) ++
        oqLeafT s b (oqPr s b emit pr) (oqKL s b emit)) ++
      oqWalkT s bp cap flags (oqPr s b emit pr) (oqDig s b emit) (oqCh s b emit) ++
      (oqFoldT s coefs x b (oqFo s b emit) ++
        (if s.final = 1 then oqFinT s x hs (oqVal s (oqFo s b emit)) else [])) := by
  simp only [oqQueryT, List.append_assoc]

/-- The query's honest walk is inline at its values. -/
theorem wd_at (hs : d.s.RowShape) (hrow2 : d.row.length = 2 * d.s.ncells) (hv : d.Hv σ)
    (hpad : σ (.n d.prV) = word 1 0) (hz : ∀ i < 4, σ (.n (d.prV + 1 + i)) = word 0 0)
    {bp cap flags : V} (hbp : σ bp = d.bpv) (hcap : σ cap = d.capv) (hflags : σ flags = d.flagsv) :
    d.wd.At σ d.ch (oqDig d.s d.b d.emit) d.prV bp cap flags := by
  have hleaf := d.oqLeaf_digest hs hrow2 hv hpad hz
  have hdig1 : oqDig d.s d.b d.emit + 1 = oqOut d.s d.kL (d.s.B - 1) 1 := by
    simp only [oqDig, oqOut, kL]; split_ifs <;> omega
  have hfo := d.fo_eq
  have hb := d.b_le_ch
  have hv' := d.fo_le_v
  have he := d.v_lt_e
  refine ⟨fun o ho => ?_, ?_, hpad, hz, hbp, hcap, hflags⟩
  · rw [hv _ (by omega) (by omega), d.val_walk ho]
  · rw [hdig1]; exact hleaf

/-- **One query holds at the honest values**; its result is its fold (`qwFold`) below the final
level (at the final level it is the constant `0`, in no cell); its leaf cells are the leaf's
digest's halves. -/
theorem query_complete (hs : d.s.RowShape) (hfin : d.s.FinOk) {C : CallRel}
    {x bp cap flags coefs hsp : V} (hok : d.Ok rd (σ coefs) (σ hsp)) (hv : d.Hv σ)
    (hx : σ x = d.x) (hpad : σ (.n d.prV) = word 1 0) (hz : ∀ i < 4, σ (.n (d.prV + 1 + i)) = word 0 0)
    (hbp : σ bp = d.bpv) (hcap : σ cap = d.capv) (hflags : σ flags = d.flagsv) :
    BlockOkC C rd σ (oqQueryT d.s x bp cap flags coefs hsp d.b d.emit d.pr) ∧
      (d.s.final ≠ 1 → σ (.n (oqRes d.s d.b d.emit)) = qwFold d.s.base d.rounds (d.q, d.row, d.sibs)) ∧
      (σ (.n (oqOut d.s d.kL (d.s.B - 1) 0)), σ (.n (oqOut d.s d.kL (d.s.B - 1) 1))) =
        digestHalves d.leaf := by
  have hf1 : 1 ≤ d.s.folds := by rcases hs with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
  have hrow2 : d.row.length = 2 * d.s.ncells := by rw [hok.hrow, d.rowLen_eq hs]
  have hleaf := d.oqLeaf_digest hs hrow2 hv hpad hz
  -- the atoms before the walk
  have hA1 : BlockOkC C rd σ (oqPrepT d.s d.b ++ (if d.emit then oqPadT (oqK1 d.s d.b) else []) ++
      oqLeafT d.s d.b (oqPr d.s d.b d.emit d.pr) (oqKL d.s d.b d.emit)) := by
    refine blockOkC_of_blockOk (blockOk_of_atoms (allAtoms_append (allAtoms_append
      (oqPrepT_atoms _ _) (by split; exact oqPadT_atoms _; exact allAtoms_nil)) (oqLeafT_atoms _ _ _ _))
      fun a ha ↦ ?_)
    rcases List.mem_append.mp ha with ha | ha
    · rcases List.mem_append.mp ha with ha | ha
      · unfold oqPrepT at ha
        rcases List.mem_append.mp ha with ha | ha
        · simp only [oqRowT, List.mem_singleton, Stmt.atom.injEq] at ha
          subst ha; trivial
        · split at ha
          · rename_i hb
            exact d.oqPacks_complete hb hv a ha
          · simp at ha
      · cases he : d.emit
        · simp [he] at ha
        · simp only [he, ↓reduceIte] at ha
          exact d.oqPad_complete he hv a ha
    · exact d.oqLeaf_complete hs hv hpad hz a ha
  -- the walk
  have hW : BlockOk rd σ (oqWalkT d.s bp cap flags d.prV (oqDig d.s d.b d.emit) d.ch) :=
    (d.wd_at hs hrow2 hv hpad hz hbp hcap hflags).walk_block hok.hcd hok.hsibs hok.hq hok.hmem
  -- the fold and the check
  have hA2 : BlockOkC C rd σ (oqFoldT d.s coefs x d.b (oqFo d.s d.b d.emit) ++
      (if d.s.final = 1 then oqFinT d.s x hsp (oqVal d.s (oqFo d.s d.b d.emit)) else [])) := by
    refine blockOkC_of_blockOk (blockOk_of_atoms (allAtoms_append (oqFoldT_atoms _ _ _ _ _)
      (by split; exact oqFinT_atoms _ _ _ _; exact allAtoms_nil)) fun a ha ↦ ?_)
    rcases List.mem_append.mp ha with ha | ha
    · exact d.oqFold_complete hf1 hv hok.hR hok.hrl hx a ha
    · split at ha
      · rename_i hfinal
        obtain ⟨hW, hl, heq⟩ := hok.hfin hfinal
        exact d.oqFin_complete hf1 hfinal hfin hv hx hW hl
          (d.finEq_of hs hok.hrow hok.hrl heq) a ha
      · simp at ha
  refine ⟨?_, ?_, hleaf⟩
  · rw [oqQueryT_eq]
    exact blockOkC_append.mpr ⟨blockOkC_append.mpr ⟨hA1, blockOkC_of_blockOk hW⟩, hA2⟩
  · intro hfinal
    simp only [oqRes, hfinal, ↓reduceIte]
    rw [show oqVal d.s (oqFo d.s d.b d.emit) = d.v from rfl,
      d.hv_of hv (by have := d.b_le_fo; have := d.fo_le_v; omega) le_rfl, d.val_v hf1,
      d.foldVal_eq hs hok.hrow hok.hrl]
    rfl

end QD

end
end LeanVM.Guest.B1

/-!
# Pointers of an honest query; an iteration's valuation

`QD.ptr_flag`, `QD.ptr_cap`: at the honest values a query loads its flag through `flags·g^Q` and
its cap leaf through `cap·g^(4Q + 2b_pd)` (`Q = q / 2^(pd+1)`).

`oqQD`: the honest query from `b` of a witness `(q, row, sibs)` below a cap of depth `cd`;
`oqResV`: its result, its fold or (final level) `0`. `oqGuardA_okC`: a loop's guard at its honest
values (`oqGuardV`).

`oqIter1F`: a level-0 iteration's honest values, from its queries, their window pointers and the
chain's word. `oqIter1_at`: its body holds statement by statement (`BlockOkC`, any call), its
tail's guard and arguments, its loads' pointers.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

namespace QD

variable (d : QD) {σ : Val}

theorem cq_lt_e (o : ℕ) (ho : o < 9) : d.b ≤ oqCq d.s d.ch + o ∧ oqCq d.s d.ch + o < d.e := by
  have h1 := d.b_le_ch
  have h2 := d.fo_le_v
  have h3 := d.v_lt_e
  have h4 : d.ch ≤ oqCq d.s d.ch := by rw [oqCq, oqWk_eq]; omega
  have h5 : d.fo = oqCq d.s d.ch + 9 := rfl
  omega

/-- The flag a query loads through: `flags·g^Q`. -/
theorem ptr_flag (hv : d.Hv σ) :
    σ (.n (oqCq d.s d.ch + 2)) = d.flagsv * gen ^ (d.q / 2 ^ (d.s.pd + 1)) := by
  obtain ⟨h1, h2⟩ := d.cq_lt_e 2 (by omega)
  rw [hv _ h1 h2, d.val_cap (by omega)]
  rfl

/-- The cap leaf a query loads through: `cap·g^(4Q + 2b_pd)`. -/
theorem ptr_cap (hv : d.Hv σ) :
    σ (.n (oqCq d.s d.ch + 8)) = d.capv * gen ^ (4 * (d.q / 2 ^ (d.s.pd + 1)) +
      (if d.q.testBit d.s.pd then 2 else 0)) := by
  obtain ⟨h1, h2⟩ := d.cq_lt_e 8 (by omega)
  rw [hv _ h1 h2, d.val_cap (by omega)]
  simp only [WD.capV, WD.qV, WD.wbV, List.getD_cons_succ, List.getD_cons_zero]
  show d.capv * (gen ^ (d.q / 2 ^ (d.s.pd + 1)) * gen ^ (d.q / 2 ^ (d.s.pd + 1))) *
    (gen ^ (d.q / 2 ^ (d.s.pd + 1)) * gen ^ (d.q / 2 ^ (d.s.pd + 1))) *
    (gen ^ (if d.q.testBit d.s.pd then 1 else 0) * gen ^ (if d.q.testBit d.s.pd then 1 else 0)) = _
  split <;> ring

end QD

/-- The call relation asking nothing of a call. -/
def anyCall : CallRel := fun _ _ _ ↦ True

/-- **The honest query from `b`** of the witness `w = (q, row, sibs)` below a cap of depth `cd`,
its window pointer `bp`. -/
def oqQD (s : Oq) (cd b : ℕ) (emit : Bool) (pr : ℕ) (bp cap flags : E) (rounds : List FoldRound)
    (hsv : List E) (w : QW) : QD :=
  ⟨s, cd, b, emit, pr, w.2.1, w.1, w.2.2, bp, cap, flags, rounds, hsv⟩

/-- A query's result: its fold, or `0` at the final level. -/
def oqResV (s : Oq) (rounds : List FoldRound) (w : QW) : E :=
  if s.final = 1 then 0 else qwFold s.base rounds w

/-- A loop's guard values: `2`, `x·2`, `x·2 + N`, `2`, `x·2`. -/
def oqGuardV (x N : E) : List E := [word 2 0, x * word 2 0, x * word 2 0 + N, word 2 0, x * word 2 0]

variable {rd : Reader}

/-- **A loop's guard at its honest values.** -/
theorem oqGuardA_okC {C : CallRel} {σ : Val} {g : ℕ} {x N : E} (h0 : σ (.n oqX) = x)
    (h1 : σ (.n oqN) = N) (hg : ∀ o < 5, σ (.n (g + o)) = (oqGuardV x N).getD o 0) :
    BlockOkC C rd σ (oqGuardA g) ∧ σ (.n (g + 2)) = x * gen + N ∧ σ (.n (g + 4)) = x * gen := by
  have g0 : σ (.n g) = word 2 0 := hg 0 (by omega)
  have g1 : σ (.n (g + 1)) = x * word 2 0 := hg 1 (by omega)
  have g2 : σ (.n (g + 2)) = x * word 2 0 + N := hg 2 (by omega)
  have g3 : σ (.n (g + 3)) = word 2 0 := hg 3 (by omega)
  have g4 : σ (.n (g + 4)) = x * word 2 0 := hg 4 (by omega)
  refine ⟨fun a ha ↦ ?_, by rw [g2, word_gen], by rw [g4, word_gen]⟩
  simp only [oqGuardA, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl
  · exact g0
  · show σ (.n (g + 1)) = σ (.n oqX) * σ (.n g)
    rw [g1, h0, g0]
  · show σ (.n (g + 2)) = σ (.n (g + 1)) + σ (.n oqN)
    rw [g2, g1, h1]
  · exact g3
  · show σ (.n (g + 4)) = σ (.n oqX) * σ (.n (g + 3))
    rw [g4, h0, g3]

/-! ## A level-0 iteration -/

/-- The chain step's values of a level-0 iteration. -/
def oqStep1V (x ch mu v d1 d2 : E) : List E :=
  [ch * x, v, v + d1, (v + d1) * mu, (v + d1) * mu + d2, ((v + d1) * mu + d2) * mu, ch * x]

/-- The tail's values of a level-0 iteration: the chain step (non-final levels), the guard. -/
def oqIter1C (fin : ℕ) (x N ch mu v d1 d2 : E) : List E :=
  (if fin = 1 then [] else oqStep1V x ch mu v d1 d2) ++ oqGuardV x N

theorem oqG1_eq (s : Oq) : oqG1 s = oqC1 s + (if s.final = 1 then 0 else 7) := by
  unfold oqG1; split <;> rfl

theorem oqIter1C_guard (fin : ℕ) (x N ch mu v d1 d2 : E) (o : ℕ) :
    (oqIter1C fin x N ch mu v d1 d2).getD ((if fin = 1 then 0 else 7) + o) 0 =
      (oqGuardV x N).getD o 0 := by
  unfold oqIter1C
  split
  · rw [List.nil_append, Nat.zero_add]
  · rw [List.getD_append_right _ _ _ _ (by simp [oqStep1V])]
    simp [oqStep1V]

theorem oqIter1C_step {fin : ℕ} (hf : fin ≠ 1) (x N ch mu v d1 d2 : E) {o : ℕ} (ho : o < 7) :
    (oqIter1C fin x N ch mu v d1 d2).getD o 0 = (oqStep1V x ch mu v d1 d2).getD o 0 := by
  unfold oqIter1C
  simp only [hf, ↓reduceIte]
  exact List.getD_append _ _ _ _ (by simp [oqStep1V, ho])

/-- **A level-0 iteration's honest values**, from its arguments, its queries, their window pointers
and the chain's word `v`. -/
def oqIter1F (s : Oq) (args : List E) (D1 D2 : QD) (v : E) (i : ℕ) : E :=
  let x := args.getD 0 0
  if i < 10 then args.getD i 0
  else if i = 10 then x * x
  else if i = 11 then args.getD 2 0 * (x * x)
  else if i = 12 then args.getD 3 0 * (x * x)
  else if i = 13 then D1.x
  else if i = 14 then D1.bpv
  else if i < oqE1 s then D1.val i
  else if i = oqE1 s then D2.x
  else if i = oqE1 s + 1 then D2.bpv
  else if i < oqC1 s then D2.val i
  else (oqIter1C s.final x (args.getD 1 0) (args.getD 8 0) (args.getD 9 0) v
    (oqResV s D1.rounds (D1.q, D1.row, D1.sibs)) (oqResV s D2.rounds (D2.q, D2.row, D2.sibs))).getD
      (i - oqC1 s) 0

/-- **A level-0 iteration at its honest values**: at a valuation holding `oqIter1F` (its queries
`D1` at `15`, emitting the padding run, and `D2` after it), its body holds statement by statement,
its parameters are its arguments, and its tail's guard and arguments, its loads' pointers. -/
theorem oqIter1_at {s : Oq} (hs : s.RowShape) (hfin : s.FinOk) {cd j : ℕ}
    {N positions qptrs cap flags coefs hsp ch mu : E} {rounds : List FoldRound} {hsv : List E}
    {w1 w2 : QW} {bp1 bp2 v : E}
    (hok1 : (oqQD s cd 15 true 0 bp1 cap flags rounds hsv w1).Ok rd coefs hsp)
    (hok2 : (oqQD s cd (oqE1 s + 2) false (oqK1 s 15) bp2 cap flags rounds hsv w2).Ok rd coefs hsp)
    (hx1 : LoadHolds rd positions (2 * j) (eOfNat w1.1))
    (hx2 : LoadHolds rd positions (2 * j + 1) (eOfNat w2.1))
    (hb1 : LoadHolds rd qptrs (2 * j) bp1) (hb2 : LoadHolds rd qptrs (2 * j + 1) bp2)
    (hv : s.final ≠ 1 → LoadHolds rd ch j v ∧
      LoadHolds rd ch (j + 1) (((v + oqResV s rounds w1) * mu + oqResV s rounds w2) * mu))
    {σ : Val} (hσ : ∀ i, σ (.n i) = oqIter1F s
      [gen ^ j, N, positions, qptrs, cap, flags, coefs, hsp, ch, mu]
      (oqQD s cd 15 true 0 bp1 cap flags rounds hsv w1)
      (oqQD s cd (oqE1 s + 2) false (oqK1 s 15) bp2 cap flags rounds hsv w2) v i) :
    oqLoopParams.map σ = [gen ^ j, N, positions, qptrs, cap, flags, coefs, hsp, ch, mu] ∧
      BlockOkC anyCall rd σ (oqLoop1A s) ∧
      (oqQD s cd 15 true 0 bp1 cap flags rounds hsv w1).Hv σ ∧
      (oqQD s cd (oqE1 s + 2) false (oqK1 s 15) bp2 cap flags rounds hsv w2).Hv σ ∧
      σ (.n 11) = positions * gen ^ (2 * j) ∧ σ (.n 12) = qptrs * gen ^ (2 * j) ∧
      σ (.n 14) = bp1 ∧ σ (.n (oqE1 s + 1)) = bp2 ∧
      (s.final ≠ 1 → σ (.n (oqC1 s)) = ch * gen ^ j ∧ σ (.n (oqC1 s + 6)) = ch * gen ^ j) ∧
      σ (.n (oqG1 s + 2)) = gen ^ j * gen + N ∧ σ (.n (oqG1 s + 4)) = gen ^ j * gen := by
  set D1 := oqQD s cd 15 true 0 bp1 cap flags rounds hsv w1 with hD1
  set D2 := oqQD s cd (oqE1 s + 2) false (oqK1 s 15) bp2 cap flags rounds hsv w2 with hD2
  set args : List E := [gen ^ j, N, positions, qptrs, cap, flags, coefs, hsp, ch, mu] with hargs
  have hb1' : D1.b = 15 := rfl
  have he1' : D1.e = oqE1 s := rfl
  have hb2' : D2.b = oqE1 s + 2 := rfl
  have he2' : D2.e = oqC1 s := rfl
  have i1 := D1.b_le_ch
  have i2 := D1.ch_lt_e
  have i3 := D2.b_le_ch
  have i4 := D2.ch_lt_e
  have hjj : gen ^ j * gen ^ j = gen ^ (2 * j) := by rw [← pow_add, two_mul]
  have eP : ∀ i < 10, σ (.n i) = args.getD i 0 := fun i hi => by
    rw [hσ]; simp only [oqIter1F, hi, ↓reduceIte]
  have e10 : σ (.n 10) = gen ^ j * gen ^ j := by rw [hσ]; simp [oqIter1F, hargs]
  have e11 : σ (.n 11) = positions * gen ^ (2 * j) := by rw [hσ, ← hjj]; simp [oqIter1F, hargs]
  have e12 : σ (.n 12) = qptrs * gen ^ (2 * j) := by rw [hσ, ← hjj]; simp [oqIter1F, hargs]
  have e13 : σ (.n 13) = D1.x := by rw [hσ]; simp [oqIter1F]
  have e14 : σ (.n 14) = bp1 := by rw [hσ]; simp [oqIter1F, hD1, oqQD]
  have eQ1 : D1.Hv σ := fun i h1 h2 => by
    rw [hσ]
    simp only [oqIter1F, show ¬ i < 10 by omega, show i ≠ 10 by omega, show i ≠ 11 by omega,
      show i ≠ 12 by omega, show i ≠ 13 by omega, show i ≠ 14 by omega,
      show i < oqE1 s by omega, ↓reduceIte]
  have eX2 : σ (.n (oqE1 s)) = D2.x := by
    rw [hσ]
    simp only [oqIter1F, show ¬ oqE1 s < 10 by omega, show oqE1 s ≠ 10 by omega,
      show oqE1 s ≠ 11 by omega, show oqE1 s ≠ 12 by omega, show oqE1 s ≠ 13 by omega,
      show oqE1 s ≠ 14 by omega, lt_irrefl, ↓reduceIte]
  have eB2 : σ (.n (oqE1 s + 1)) = bp2 := by
    rw [hσ]
    simp only [oqIter1F, show ¬ oqE1 s + 1 < 10 by omega, show oqE1 s + 1 ≠ 10 by omega,
      show oqE1 s + 1 ≠ 11 by omega, show oqE1 s + 1 ≠ 12 by omega, show oqE1 s + 1 ≠ 13 by omega,
      show oqE1 s + 1 ≠ 14 by omega, show ¬ oqE1 s + 1 < oqE1 s by omega,
      show oqE1 s + 1 ≠ oqE1 s by omega, ↓reduceIte]
    rfl
  have eQ2 : D2.Hv σ := fun i h1 h2 => by
    rw [hσ]
    simp only [oqIter1F, show ¬ i < 10 by omega, show i ≠ 10 by omega, show i ≠ 11 by omega,
      show i ≠ 12 by omega, show i ≠ 13 by omega, show i ≠ 14 by omega,
      show ¬ i < oqE1 s by omega, show i ≠ oqE1 s by omega, show i ≠ oqE1 s + 1 by omega,
      show i < oqC1 s by omega, ↓reduceIte]
  have eC : ∀ o, σ (.n (oqC1 s + o)) = (oqIter1C s.final (gen ^ j) N ch mu v
      (oqResV s rounds w1) (oqResV s rounds w2)).getD o 0 := fun o => by
    rw [hσ]
    simp only [oqIter1F, show ¬ oqC1 s + o < 10 by omega, show oqC1 s + o ≠ 10 by omega,
      show oqC1 s + o ≠ 11 by omega, show oqC1 s + o ≠ 12 by omega, show oqC1 s + o ≠ 13 by omega,
      show oqC1 s + o ≠ 14 by omega,
      show ¬ oqC1 s + o < oqE1 s by omega, show oqC1 s + o ≠ oqE1 s by omega,
      show oqC1 s + o ≠ oqE1 s + 1 by omega, show ¬ oqC1 s + o < oqC1 s by omega, ↓reduceIte,
      Nat.add_sub_cancel_left]
    rfl
  have hp1 := D1.pad_of_emit rfl eQ1
  have hpr : D2.prV = D1.prV := rfl
  obtain ⟨hA1, hres1, -⟩ := D1.query_complete (σ := σ) (x := .n 13) (bp := .n 14) (cap := .n oqCap)
    (flags := .n oqFlags) (coefs := .n oqCoefs) (hsp := .n oqHs) (C := anyCall) hs hfin
    (by rw [eP 6 (by omega), eP 7 (by omega)]; exact hok1) eQ1 e13 hp1.1 hp1.2 e14
    (eP 4 (by omega)) (eP 5 (by omega))
  obtain ⟨hA2, hres2, -⟩ := D2.query_complete (σ := σ) (x := .n (oqE1 s)) (bp := .n (oqE1 s + 1))
    (cap := .n oqCap) (flags := .n oqFlags) (coefs := .n oqCoefs) (hsp := .n oqHs) (C := anyCall) hs hfin
    (by rw [eP 6 (by omega), eP 7 (by omega)]; exact hok2) eQ2 eX2 (hpr ▸ hp1.1) (hpr ▸ hp1.2) eB2
    (eP 4 (by omega)) (eP 5 (by omega))
  replace hres1 : s.final ≠ 1 → σ (.n (oqRes s 15 true)) = oqResV s rounds w1 := fun hf ↦ by
    simp only [oqResV, hf, ↓reduceIte]; exact hres1 hf
  replace hres2 : s.final ≠ 1 → σ (.n (oqRes s (oqE1 s + 2) false)) = oqResV s rounds w2 := fun hf ↦ by
    simp only [oqResV, hf, ↓reduceIte]; exact hres2 hf
  have eG : ∀ o < 5, σ (.n (oqG1 s + o)) = (oqGuardV (gen ^ j) N).getD o 0 := fun o _ ↦ by
    rw [oqG1_eq, Nat.add_assoc, eC, oqIter1C_guard]
  obtain ⟨hG, eG2, eG4⟩ := oqGuardA_okC (rd := rd) (C := anyCall) (eP 0 (by omega))
    (eP 1 (by omega)) eG
  have eS : s.final ≠ 1 → ∀ o < 7, σ (.n (oqC1 s + o)) =
      (oqStep1V (gen ^ j) ch mu v (oqResV s rounds w1) (oqResV s rounds w2)).getD o 0 :=
    fun hf o ho ↦ by rw [eC, oqIter1C_step hf _ _ _ _ _ _ _ ho]
  refine ⟨?_, fun a ha => ?_, eQ1, eQ2, e11, e12, e14, eB2, fun hf ↦ ⟨?_, ?_⟩, eG2, eG4⟩
  · simp only [oqLoopParams, List.map_cons, List.map_nil]
    rw [eP 0 (by omega), eP 1 (by omega), eP 2 (by omega), eP 3 (by omega), eP 4 (by omega),
      eP 5 (by omega), eP 6 (by omega), eP 7 (by omega), eP 8 (by omega), eP 9 (by omega)]
    rfl
  rotate_left
  · have := eS hf 0 (by omega); rw [Nat.add_zero] at this; exact this
  · exact eS hf 6 (by omega)
  simp only [oqLoop1A, List.mem_append] at ha
  rcases ha with ((((ha | ha) | ha) | ha) | ha) | ha
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · show σ (.n 10) = σ (.n oqX) * σ (.n oqX)
      rw [e10, eP 0 (by omega)]; rfl
    · show σ (.n 11) = σ (.n oqPos) * σ (.n 10)
      rw [e11, e10, hjj, eP 2 (by omega)]; rfl
    · show σ (.n 12) = σ (.n oqQp) * σ (.n 10)
      rw [e12, e10, hjj, eP 3 (by omega)]; rfl
    · show LoadHolds rd (σ (.n 11)) 0 (σ (.n 13))
      rw [e11, e13, loadHolds_mul_gen_pow, Nat.add_zero]
      exact hx1
    · show LoadHolds rd (σ (.n 12)) 0 (σ (.n 14))
      rw [e12, e14, loadHolds_mul_gen_pow, Nat.add_zero]
      exact hb1
  · exact hA1 a ha
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · show LoadHolds rd (σ (.n 11)) 1 (σ (.n (oqE1 s)))
      rw [e11, eX2, loadHolds_mul_gen_pow]
      exact hx2
    · show LoadHolds rd (σ (.n 12)) 1 (σ (.n (oqE1 s + 1)))
      rw [e12, eB2, loadHolds_mul_gen_pow]
      exact hb2
  · exact hA2 a ha
  · split at ha
    · simp at ha
    · rename_i hf
      obtain ⟨hv0, hv1⟩ := hv hf
      have c0 := eS hf 0 (by omega)
      have c1 : σ (.n (oqC1 s + 1)) = v := eS hf 1 (by omega)
      have c2 : σ (.n (oqC1 s + 2)) = v + oqResV s rounds w1 := eS hf 2 (by omega)
      have c3 : σ (.n (oqC1 s + 3)) = (v + oqResV s rounds w1) * mu := eS hf 3 (by omega)
      have c4 : σ (.n (oqC1 s + 4)) = (v + oqResV s rounds w1) * mu + oqResV s rounds w2 :=
        eS hf 4 (by omega)
      have c5 : σ (.n (oqC1 s + 5)) =
          ((v + oqResV s rounds w1) * mu + oqResV s rounds w2) * mu := eS hf 5 (by omega)
      have c6 : σ (.n (oqC1 s + 6)) = ch * gen ^ j := eS hf 6 (by omega)
      rw [Nat.add_zero] at c0
      change σ (.n (oqC1 s)) = ch * gen ^ j at c0
      set c := oqC1 s with hc'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · show σ (.n c) = σ (.n oqChainP) * σ (.n oqX)
        rw [c0, eP 8 (by omega), eP 0 (by omega)]; rfl
      · show LoadHolds rd (σ (.n c)) 0 (σ (.n (c + 1)))
        rw [c0, c1, loadHolds_mul_gen_pow]; exact hv0
      · show σ (.n (c + 2)) = σ (.n (c + 1)) + σ (.n (oqRes s 15 true))
        rw [c2, c1, hres1 hf]
      · show σ (.n (c + 3)) = σ (.n (c + 2)) * σ (.n oqLamInv)
        rw [c3, c2, eP 9 (by omega)]; rfl
      · show σ (.n (c + 4)) = σ (.n (c + 3)) + σ (.n (oqRes s (oqE1 s + 2) false))
        rw [c4, c3, hres2 hf]
      · show σ (.n (c + 5)) = σ (.n (c + 4)) * σ (.n oqLamInv)
        rw [c5, c4, eP 9 (by omega)]; rfl
      · show σ (.n (c + 6)) = σ (.n oqChainP) * σ (.n oqX)
        rw [c6, eP 8 (by omega), eP 0 (by omega)]; rfl
      · show LoadHolds rd (σ (.n (c + 6))) 1 (σ (.n (c + 5)))
        rw [c6, c5, loadHolds_mul_gen_pow]; exact hv1
  · exact hG a ha

end
end LeanVM.Guest.B1
