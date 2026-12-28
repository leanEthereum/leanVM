module

public import LeanVM.Compiler.Check.Moded.Rel

/-! # Places, atoms and hints of the packed walk -/

namespace LeanVM.Compiler.ModedWalk

open LeanVM.Compiler.Kernel LeanVM.Core LeanVM.Core.Memory LeanVM.Semantics LeanVM.Parameters

@[expose] public section

/-- The packed walk's data are the walk's. -/
structure EnvOk (E : Env) (cx : MCx) : Prop where
  cod : ∀ v, cx.locs[v]? = unpackLoc (cod E v)
  LC : ∀ c, bit E.LC c = cx.loadCells.contains c
  MC : ∀ c, bit E.MC c = cx.mulCells.contains c
  pk : E.pk = cx.pk
  hints : ∀ pos, hintsAt cx pos = hk E pos

variable {E : Env} {cx : MCx} {B s : MSt} {f : St} {z : R}

/-! ## Places -/

theorem unpack_cases (x : ℕ) : (x = 0 ∧ unpackLoc x = none) ∨
    (0 < x ∧ x < 1048576 ∧ x >>> 20 = 0 ∧ unpackLoc x = some (.cell x)) ∨
    (1048576 ≤ x ∧ x >>> 20 ≠ 0 ∧ unpackLoc x = some (.shifted (Nat.land x 1048575) (x >>> 20 - 1))) := by
  have e : x >>> 20 = x / 1048576 := Nat.shiftRight_eq_div_pow x 20
  have hu : unpackLoc x = Nat.casesOn (motive := fun _ => Option Loc) (x >>> 20)
    (Nat.casesOn (motive := fun _ => Option Loc) x none fun _ => some (.cell x)) fun e =>
      some (.shifted (Nat.land x 1048575) e) := rfl
  by_cases h : x < 1048576
  · have h0 : x >>> 20 = 0 := by rw [e]; exact Nat.div_eq_of_lt h
    rw [hu, h0]
    cases x with
    | zero => exact Or.inl ⟨rfl, rfl⟩
    | succ n => exact Or.inr (Or.inl ⟨by omega, h, rfl, rfl⟩)
  · have h0 : x >>> 20 ≠ 0 := by rw [e]; omega
    refine Or.inr (Or.inr ⟨by omega, h0, ?_⟩)
    rw [hu]
    cases hx : x >>> 20 with
    | zero => exact absurd hx h0
    | succ n => rfl

theorem blt_eq (a b : ℕ) : Nat.blt a b = decide (a < b) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact iff_of_eq (Nat.ble_eq (x := a + 1) (y := b))

theorem ble_eq' (a b : ℕ) : Nat.ble a b = decide (a ≤ b) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, Nat.ble_eq]

theorem beq_eq' (a b : ℕ) : Nat.beq a b = (a == b) := by rw [Bool.eq_iff_iff, Nat.beq_eq, beq_iff_eq]

theorem isC_iff (x c : ℕ) : isC x c = true ↔ unpackLoc x = some (.cell c) := by
  have e : isC x c = true ↔ x = c ∧ 0 < c ∧ c < 1048576 := by
    unfold isC
    simp only [band_eq, Bool.and_eq_true, Nat.beq_eq, blt_eq, decide_eq_true_eq]
  rw [e]
  rcases unpack_cases x with ⟨h, h'⟩ | ⟨h1, h2, -, h'⟩ | ⟨h1, -, h'⟩ <;> rw [h']
  · simp; omega
  · simp only [Option.some.injEq, Loc.cell.injEq]
    constructor
    · exact fun h => h.1
    · rintro rfl; exact ⟨rfl, h1, h2⟩
  · simp; omega

theorem cell_eq (hE : EnvOk E cx) (v : V) (c : ℕ) : isC (cod E v) c = isCell cx v c := by
  rw [Bool.eq_iff_iff, isC_iff, ← hE.cod]
  unfold isCell vcell
  split <;> simp_all

theorem cellIs_eq (hE : EnvOk E cx) (v : V) (c : ℕ) : isC (cod E v) c = cellIs cx.locs v c := by
  rw [Bool.eq_iff_iff, isC_iff, ← hE.cod]
  unfold cellIs
  split <;> simp_all

theorem nmx_eq (S x : ℕ) : nmx S x = match unpackLoc x with
    | some (.cell c) => bit S c
    | _ => true := by
  unfold nmx
  simp only [ife_eq, Nat.beq_eq]
  rcases unpack_cases x with ⟨h, h'⟩ | ⟨h1, h2, -, h'⟩ | ⟨h1, -, h'⟩ <;> rw [h']
  · simp [h]
  · have : ¬ x = 0 := by omega
    have h3 : Nat.ble 1048576 x = false := by rw [Bool.eq_false_iff, Ne, Nat.ble_eq]; omega
    simp only [this, h3]
    cases bit S x <;> simp
  · have h3 : Nat.ble 1048576 x = true := Nat.ble_eq.mpr h1
    simp [h3]

theorem nm_eq (hE : EnvOk E cx) (h : Rel B f s) (v : V) : nm E f.S v = namesIn cx s [v] := by
  unfold nm namesIn vcell
  rw [natSeqK_eq, nmx_eq, ← hE.cod]
  simp only [List.all_cons, List.all_nil, Bool.and_true]
  rcases cx.locs[v]? with _ | (c | ⟨n, e⟩)
  · rfl
  · exact h.S c
  · rfl

theorem namesIn_cons (v : V) (vs : List V) : namesIn cx s (v :: vs) = (namesIn cx s [v] && namesIn cx s vs) := by
  simp [namesIn]

theorem namesIn_append (a b : List V) : namesIn cx s (a ++ b) = (namesIn cx s a && namesIn cx s b) := by
  simp [namesIn]

theorem nms_eq (hE : EnvOk E cx) (h : Rel B f s) (vs : List V) : nms E f.S vs = namesIn cx s vs := by
  unfold nms
  rw [allL_eq]
  induction vs with
  | nil => rfl
  | cons v vs ih => rw [List.all_cons, ih, nm_eq hE h, namesIn_cons v vs]

theorem ptrTie_eq (hE : EnvOk E cx) (p : V) (off c o : ℕ) : ptrTie (cod E p) off c o = slotIs cx.locs p off c o := by
  unfold ptrTie slotIs
  rw [natSeqK_eq, hE.cod]
  simp only [ife_eq, band_eq, Nat.beq_eq]
  change (if (cod E p) >>> 20 = 0 then _ else _) = _
  rcases unpack_cases (cod E p) with ⟨h, h'⟩ | ⟨h1, h2, h3, h'⟩ | ⟨h1, h3, h'⟩ <;> rw [h']
  · rw [h]
    have : isC 0 c = false := by rw [Bool.eq_false_iff, Ne, isC_iff]; exact fun h => by cases h
    simp [this]
  · rw [ite_eq_left h3, Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, isC_iff, h', Nat.beq_eq, beq_iff_eq, Option.some.injEq, Loc.cell.injEq]
  · rw [ite_eq_right h3, Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq]
    exact Iff.rfl

theorem cAre_eq (hE : EnvOk E cx) (vs : List V) (b j : ℕ) :
    cAre E vs (b + j) = (vs.zipIdx j).all fun q => cellIs cx.locs q.1 (b + q.2) := by
  induction vs generalizing j with
  | nil => rfl
  | cons v vs ih =>
      change band (isC (cod E v) (b + j)) (natSeqK (Nat.succ (b + j)) (cAre E vs)) = _
      rw [band_eq, natSeqK_eq, show Nat.succ (b + j) = b + (j + 1) from rfl, ih, List.zipIdx_cons, List.all_cons,
        cellIs_eq hE]

theorem cAre_run (hE : EnvOk E cx) (vs : List V) (b : ℕ) : cAre E vs b = runIs cx.locs vs b := cAre_eq hE vs b 0

theorem cZip_eq (hE : EnvOk E cx) : ∀ (vs : List V) (cs : List ℕ), cZip E vs cs = (vs.zip cs).all fun q =>
    isCell cx q.1 q.2
  | [], cs => by simp [cZip]
  | v :: vs, [] => by simp [cZip]
  | v :: vs, c :: cs => by
      change band (isC (cod E v) c) (cZip E vs cs) = _
      rw [band_eq, cZip_eq hE vs cs, cell_eq hE]; rfl

/-! ## Hints -/

theorem destP_eq (hE : EnvOk E cx) (d : Dest) (b : BitsDest) (n : ℕ) : destP E d b n = destIs cx.locs d b n := by
  cases d <;> cases b <;> simp [destP, destIs, cAre_run hE, cellIs_eq hE, beq_eq', Bool.and_assoc]

theorem hintP_ok (hE : EnvOk E cx) {ch : Core.Hint} {rh : RHint} (h : hintP E ch rh = true) :
    hintForB cx.locs ch rh = true := by
  unfold hintP at h
  split at h
  case h_12 => cases h
  all_goals
    simp only [band_eq, blt_eq, ble_eq', beq_eq', cAre_run hE, cellIs_eq hE, ptrTie_eq hE, destP_eq hE, len_eq,
      natSeqK_eq, Bool.and_eq_true] at h
    simp only [hintForB, Bool.and_eq_true]
  case h_5 =>
    refine ⟨⟨⟨⟨⟨⟨⟨⟨h.1, h.2.1⟩, h.2.2.1⟩, h.2.2.2.1⟩, h.2.2.2.2.1⟩, h.2.2.2.2.2.1⟩, h.2.2.2.2.2.2.1⟩, ?_⟩,
      h.2.2.2.2.2.2.2.2⟩
    have := h.2.2.2.2.2.2.2.1
    split at this <;> simp_all
  case h_6 =>
    refine ⟨⟨⟨⟨⟨h.1, h.2.1⟩, h.2.2.1⟩, h.2.2.2.1⟩, h.2.2.2.2.1⟩, ?_⟩
    have := h.2.2.2.2.2
    split at this
    · simpa [Bool.and_eq_true] using this
    · simp only [Bool.and_eq_true] at this ⊢; exact ⟨⟨this.1, this.2.1⟩, this.2.2⟩
    · cases this
  all_goals (first | exact h | tauto)

theorem bufP_ok (hE : EnvOk E cx) {ch : Core.Hint} {rh : RHint} (h : bufP E ch rh = true) :
    bufForB cx.locs cx.pk ch rh = true := by
  unfold bufP at h
  split at h
  · simp only [band_eq, blt_eq, cellIs_eq hE, hE.pk, Bool.and_eq_true] at h
    simp only [bufForB, Bool.and_eq_true]
    exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩
  · exact bufForB_of_hintForB (hintP_ok hE h)

theorem pairK_ok (hE : EnvOk E cx) (hz : z ≠ .no) {k : List RHint → List Core.Hint → R} :
    ∀ {bq : List RHint} {cq : List Core.Hint},
    pairK E k bq cq = z → ∃ q, pairQ cx.locs cx.pk bq cq = some q ∧ k q.1 q.2 = z
  | [], cq, h => ⟨([], cq), by cases cq <;> simp [pairQ], h⟩
  | rh :: bq, [], h => ⟨(rh :: bq, []), by simp [pairQ], h⟩
  | rh :: bq, ch :: cq, h => by
      obtain ⟨h1, h2⟩ := chk_ok hz h
      obtain ⟨q, h3, h4⟩ := pairK_ok hE hz h2
      exact ⟨q, by simp only [pairQ, bufP_ok hE h1, ↓reduceIte]; exact h3, h4⟩

/-- **The queues paired.** -/
theorem pr_ok (hE : EnvOk E cx) (hz : z ≠ .no) (h : Rel B f s) {k : St → R} (hk : pr E f k = z) :
    ∃ s' f', pairBufs cx s = some s' ∧ Rel B f' s' ∧ k f' = z := by
  unfold pr at hk
  cases hq : f.q with
  | e =>
      rw [hq] at hk
      refine ⟨s, f, ?_, h, hk⟩
      have h1 := h.bq; have h2 := h.cq
      rw [hq] at h1 h2
      unfold pairBufs
      rw [← h1, ← h2]
      simp only [Q.bq, Q.cq, pairQ, Option.map_some]
      obtain ⟨⟩ := s
      simp_all [Q.bq, Q.cq]
  | mk a b c =>
      rw [hq] at hk
      obtain ⟨q, h1, h2⟩ := pairK_ok hE hz hk
      rw [putQ_eq] at h2
      have e1 := h.hq; have e2 := h.bq; have e3 := h.cq
      rw [hq] at e1 e2 e3
      refine ⟨_, _, ?_, h.setQ (mkQ_hq _ _ _) (mkQ_bq _ _ _) (mkQ_cq _ _ _), h2⟩
      unfold pairBufs
      rw [← e2, ← e3]
      change Option.map _ (pairQ _ _ b c) = _
      rw [h1]
      change some { s with bq := q.1, cq := q.2 } = some { s with hq := a, bq := q.1, cq := q.2 }
      rw [show a = s.hq from e1]

theorem need_of {b : Bool} {st : MSt} (h : b = true) : need b st = some st := by simp [need, h]

theorem leLen_ok {α β : Type} : ∀ {a : List α} {b : List β}, leLen a b = decide (a.length ≤ b.length)
  | [], _ => by simp [leLen]
  | _ :: a, [] => by simp [leLen]
  | _ :: a, _ :: b => by simp [leLen, leLen_ok (a := a) (b := b)]

theorem destK_ok (hz : z ≠ .no) (h : Rel B f s) {d : BitsDest} {pos n : ℕ} {k : St → R} (hk : destK f d pos n k = z) :
    ∃ s' f', destIn s d pos n = some s' ∧ Rel B f' s' ∧ k f' = z := by
  cases d with
  | stack b =>
      change putS _ _ _ = z at hk
      rw [putS_eq] at hk
      exact ⟨_, _, rfl, h.addRun _ _, hk⟩
  | heap p =>
      obtain ⟨h1, h2⟩ := chk_ok hz hk
      rw [putH_eq] at h2
      rw [h.S] at h1
      exact ⟨_, _, by simp only [destIn, h1, ↓reduceIte], h.addHRun _ _ _, h2⟩

theorem needC_ok (hz : z ≠ .no) (h : Rel B f s) {a c : ℕ} {k : St → R} (hk : needC f a c k = z) :
    s.has a = true ∧ ∃ f', Rel B f' (s.add c) ∧ k f' = z := by
  obtain ⟨h1, h2⟩ := chk_ok hz hk
  rw [setC_eq] at h2
  exact ⟨(h.S a) ▸ h1, _, h.ins c, h2⟩

theorem runIn_has (h : Rel B f s) {b n : ℕ} : runIn f.S b n = s.hasRun b n := by
  rw [Bool.eq_iff_iff, runIn_iff, MSt.hasRun_iff]
  exact forall₂_congr fun k _ => by rw [h.S]

theorem bitsK_ok (hE : EnvOk E cx) (h : Rel B f s) {fired : List Core.Hint} {p n : ℕ}
    (hk : bitsK E f fired p n = true) :
    bitsOk cx s fired p n = true := by
  unfold bitsK at hk
  unfold bitsOk
  rw [ife_eq] at hk
  split at hk
  · next h1 =>
      rw [runIn_iff] at h1
      rw [Bool.or_eq_true]
      left
      rw [List.all_eq_true]
      intro j hj
      rw [← h.H]
      have := h1 j (List.mem_range.mp hj)
      rwa [Nat.zero_add] at this
  · rw [band_eq, Bool.and_eq_true, leLen_ok, h.cq, h.bq] at hk
    rw [Bool.or_eq_true]
    right
    rw [Bool.and_eq_true]
    refine ⟨hk.1, ?_⟩
    have h2 := hk.2
    split at h2
    · split at h2
      · simp only [band_eq, Bool.and_eq_true, beq_eq', cell_eq hE] at h2
        simp only [bitsFired, Bool.and_eq_true]
        exact ⟨⟨h2.1, h2.2.1⟩, h2.2.2⟩
      · cases h2
    · cases h2

theorem rhintK_ok (hE : EnvOk E cx) (hz : z ≠ .no) (h : Rel B f s) {fired : List Core.Hint} {rh : RHint} {k : St → R}
    (hk : rhintK E fired f rh k = z) : ∃ s' f', rhintIn cx fired s rh = some s' ∧ Rel B f' s' ∧ k f' = z := by
  cases rh with
  | frameAddress _ => exact ⟨s, f, rfl, h, hk⟩
  | allocFrames ptr _ b _ _ =>
      obtain ⟨h1, f', h2, h3⟩ := needC_ok hz h hk
      exact ⟨_, f', need_of h1, h2, h3⟩
  | alloc ptr _ => rw [rhintK, setC_eq] at hk; exact ⟨_, _, rfl, h.ins _, hk⟩
  | allocDyn ptr b =>
      obtain ⟨h1, f', h2, h3⟩ := needC_ok hz h hk
      exact ⟨_, f', need_of h1, h2, h3⟩
  | allocSel ptr b _ =>
      obtain ⟨h1, f', h2, h3⟩ := needC_ok hz h hk
      exact ⟨_, f', need_of h1, h2, h3⟩
  | witnessStack _ b n => rw [rhintK, putS_eq] at hk; exact ⟨_, _, rfl, h.addRun _ _, hk⟩
  | witnessHeap _ p lo n =>
      obtain ⟨h1, h2⟩ := chk_ok hz hk
      rw [putH_eq] at h2
      exact ⟨_, _, need_of ((h.S p) ▸ h1), h.addHRun _ _ _, h2⟩
  | log2Ceil bits dst n _ =>
      cases bits with
      | stack b =>
          obtain ⟨h1, h2⟩ := chk_ok hz hk
          rw [setC_eq] at h2
          exact ⟨_, _, need_of (by rw [runIn_has h] at h1; exact h1), h.ins _, h2⟩
      | heap p =>
          obtain ⟨h1, h2⟩ := chk_ok hz hk
          obtain ⟨h3, h4⟩ := chk_ok hz h2
          rw [setC_eq] at h4
          exact ⟨_, _, need_of (by
            rw [h.S] at h1; change (s.has p && bitsOk cx s fired p n) = true; rw [h1, bitsK_ok hE h h3]; rfl),
            h.ins _, h4⟩
  | bitDecompose v d n =>
      obtain ⟨h1, h2⟩ := chk_ok hz hk
      obtain ⟨s', f', h3, h4⟩ := destK_ok hz h h2
      exact ⟨s', f', by rw [h.S] at h1; simp only [rhintIn, h1, ↓reduceIte, h3], h4⟩
  | bitDecomposeExp v d n =>
      obtain ⟨h1, h2⟩ := chk_ok hz hk
      obtain ⟨s', f', h3, h4⟩ := destK_ok hz h h2
      exact ⟨s', f', by rw [h.S] at h1; simp only [rhintIn, h1, ↓reduceIte, h3], h4⟩
  | digitDecomposeExp v d _ n _ _ sc =>
      obtain ⟨h1, h2⟩ := chk_ok hz hk
      obtain ⟨h5, h2⟩ := chk_ok hz h2
      obtain ⟨s', f', h3, h4⟩ := destK_ok hz h h2
      refine ⟨s', f', ?_, h4⟩
      rw [h.S] at h1
      have : sc.all s.has = true := by
        cases sc with
        | none => rfl
        | some c => exact (h.S c).symm.trans h5
      simp only [rhintIn, h1, this, Bool.and_self, ↓reduceIte, h3]
  | windowsExp v d skip _ _ n =>
      obtain ⟨h1, h2⟩ := chk_ok hz hk
      obtain ⟨s', f', h3, h4⟩ := destK_ok hz h h2
      exact ⟨s', f', by rw [h.S] at h1; simp only [rhintIn, h1, ↓reduceIte, h3], h4⟩
  | fieldLimbs v b n =>
      obtain ⟨h1, h2⟩ := chk_ok hz hk
      rw [putS_eq] at h2
      exact ⟨_, _, need_of ((h.S v) ▸ h1), h.addRun _ _, h2⟩
  | inverse v dst =>
      obtain ⟨h1, f', h2, h3⟩ := needC_ok hz h hk
      exact ⟨_, f', need_of h1, h2, h3⟩
  | cellAddress ptr _ => rw [rhintK, setC_eq] at hk; exact ⟨_, _, rfl, h.ins _, hk⟩

theorem lhintK_ok (hE : EnvOk E cx) (hz : z ≠ .no) (h : Rel B f s) {fired : List Core.Hint} {lh : LHint} {k : St → R}
    (hk : lhintK E fired f lh k = z) : ∃ s' f', lhintIn cx fired s lh = some s' ∧ Rel B f' s' ∧ k f' = z := by
  cases lh with
  | nextFrameAddress => exact ⟨s, f, rfl, h, hk⟩
  | allocLoopFrames p _ c _ =>
      cases c with
      | constant _ =>
          rw [lhintK, putRes_eq, setC_eq] at hk
          exact ⟨_, _, rfl, (h.setRes true).ins _, hk⟩
      | bound c _ =>
          rw [lhintK, putRes_eq] at hk
          obtain ⟨h1, f', h2, h3⟩ := needC_ok hz (h.setRes true) hk
          exact ⟨_, f', need_of h1, h2, h3⟩
  | allocFrame p _ =>
      rw [lhintK, putRes_eq, setC_eq] at hk
      exact ⟨_, _, rfl, (h.setRes true).ins _, hk⟩
  | allocFrameSel p c _ =>
      rw [lhintK, putRes_eq] at hk
      obtain ⟨h1, f', h2, h3⟩ := needC_ok hz (h.setRes true) hk
      exact ⟨_, f', need_of h1, h2, h3⟩
  | resolved rh => exact rhintK_ok hE hz h hk

theorem lhintsK_ok (hE : EnvOk E cx) (hz : z ≠ .no) {fired : List Core.Hint} {k : St → R} :
    ∀ {hs : List LHint} {f : St} {s : MSt},
    Rel B f s → lhintsK E fired k hs f = z → ∃ s' f', hs.foldlM (lhintIn cx fired) s = some s' ∧ Rel B f' s' ∧ k f' = z
  | [], f, s, h, hk => ⟨s, f, rfl, h, hk⟩
  | lh :: hs, f, s, h, hk => by
      obtain ⟨s1, f1, h1, h2, h3⟩ := lhintK_ok hE hz h hk
      obtain ⟨s2, f2, h4, h5, h6⟩ := lhintsK_ok hE hz h2 h3
      exact ⟨s2, f2, by rw [List.foldlM_cons, h1]; exact h4, h5, h6⟩

theorem nCore_eq (hs : List LHint) : nCore hs = hs.countP isCoreHint := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
      change ife (isCoreHint h) (Nat.succ (nCore hs)) (nCore hs) = _
      rw [ife_eq, ih, List.countP_cons]
      split <;> simp

theorem firedP_ok (hE : EnvOk E cx) : ∀ {hs : List LHint} {fired : List Core.Hint}, firedP E hs fired = true →
    fired.length = hs.countP isCoreHint ∧ firedOk cx hs fired = true
  | [], fired, h => by
      change isNil fired = true at h
      rw [isNil_eq, List.isEmpty_iff] at h
      subst h; simp [firedOk]
  | lh :: hs, fired, h => by
      change ife (isCoreHint lh) _ _ = true at h
      rw [ife_eq] at h
      by_cases hc : isCoreHint lh = true
      · rw [ite_eq_left hc] at h
        cases fired with
        | nil => cases h
        | cons c fired =>
            simp only [band_eq, Bool.and_eq_true] at h
            obtain ⟨h1, h2⟩ := firedP_ok hE h.2
            refine ⟨by rw [List.countP_cons, hc, List.length_cons, h1]; simp, ?_⟩
            unfold firedOk at h2 ⊢
            rw [List.filter_cons, ite_eq_left hc, List.zip_cons_cons, List.all_cons, h2, Bool.and_true]
            have h3 := h.1
            cases lh with
            | resolved rh => exact hintP_ok hE h3
            | _ => cases h3
      · rw [ite_eq_right hc] at h
        obtain ⟨h1, h2⟩ := firedP_ok hE h
        refine ⟨by rw [List.countP_cons, h1]; simp [hc], ?_⟩
        unfold firedOk at h2 ⊢
        rw [List.filter_cons, ite_eq_right hc]
        exact h2

/-- **Hints fire.** -/
theorem fireK_ok (hE : EnvOk E cx) (hz : z ≠ .no) (h : Rel B f s) {hs : List LHint} {k : St → R}
    (hk : fireK E hs f k = z) :
    ∃ s' f', fire cx s hs = some s' ∧ Rel B f' s' ∧ k f' = z := by
  obtain ⟨h1, h2⟩ := chk_ok hz hk
  rw [natSeqK_eq, nCore_eq] at h2
  obtain ⟨s1, f1, h3, h4, h5⟩ := lhintsK_ok hE hz h h2
  obtain ⟨h6, h5⟩ := chk_ok hz h5
  obtain ⟨h7, h5⟩ := chk_ok hz h5
  rw [putQ_eq] at h5
  obtain ⟨h8, h9⟩ := firedP_ok hE h6
  have h10 := h4.setQ (q := mkQ (f.q.hq.drop (hs.countP isCoreHint)) (f1.q.bq ++ hs.filterMap bufHint?) f1.q.cq)
    (mkQ_hq _ _ _) (mkQ_bq _ _ _) (mkQ_cq _ _ _)
  obtain ⟨s2, f2, h11, h12, h13⟩ := pr_ok hE hz h10 h5
  refine ⟨s2, f2, ?_, h12, h13⟩
  rw [h.hq] at h3 h7 h8 h9 h11
  have e : (s.res && !(hs.filterMap bufHint?).isEmpty) = false := by
    rw [ife_eq, isNil_eq, h.res] at h1
    cases hr : s.res
    · rfl
    · rw [hr, ite_eq_left rfl] at h1; simp [h1]
  have e2 : (s.hq.take (hs.countP isCoreHint)).all (fun h => namesIn cx s1 (hintUses h)) = true := by
    rw [allL_eq] at h7
    simp only [nms_eq hE h4] at h7
    exact h7
  dsimp only [fire]
  rw [ite_eq_right (by rw [e]; exact Bool.false_ne_true), h3]
  dsimp only
  rw [ite_eq_left (by rw [e2, h9, h8]; simp)]
  rw [← h11]
  unfold firedSt
  rw [h4.bq, h4.cq]

theorem fire_nil (s : MSt) : fire cx s [] = pairBufs cx s := by
  unfold fire
  simp only [List.filterMap_nil, List.isEmpty_nil, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    List.countP_nil, List.take_zero, List.foldlM_nil, Option.pure_def, List.length_nil, List.all_nil, firedOk,
      List.filter_nil,
    List.zip_nil_left, beq_self_eq_true, Bool.and_self, firedSt, List.drop_zero, List.append_nil]

theorem fireHs_ok (hE : EnvOk E cx) (hz : z ≠ .no) (h : Rel B f s) {hs : List LHint} {k : St → R}
    (hk : fireHs E hs f k = z) :
    ∃ s' f', fireH cx s hs = some s' ∧ Rel B f' s' ∧ k f' = z := by
  obtain ⟨h1, h2⟩ := chk_ok hz hk
  obtain ⟨h3, h2⟩ := chk_ok hz h2
  obtain ⟨s1, f1, h4, h5, h6⟩ := fireK_ok hE hz h h2
  obtain ⟨h7, h6⟩ := chk_ok hz h6
  rw [allL_eq] at h1 h3
  rw [isNil_eq, h5.hq] at h7
  exact ⟨s1, f1, by simp [fireH, h1, h3, h4, need_of h7], h5, h6⟩

theorem fireP_ok (hE : EnvOk E cx) (hz : z ≠ .no) (h : Rel B f s) {pos : ℕ} {k : St → R} (hk : fireP E pos f k = z) :
    ∃ s' f', fireH cx s (ModedWalk.hk E pos) = some s' ∧ Rel B f' s' ∧ k f' = z := by
  unfold fireP at hk
  unfold ModedWalk.hk
  rw [ife_eq] at hk ⊢
  split
  · next h1 => rw [ite_eq_left h1] at hk; exact fireHs_ok hE hz h hk
  · next h1 =>
      rw [ite_eq_right h1] at hk
      obtain ⟨s1, f1, h4, h5, h6⟩ := pr_ok hE hz h hk
      obtain ⟨h7, h6⟩ := chk_ok hz h6
      rw [isNil_eq, h5.hq] at h7
      exact ⟨s1, f1, by simp [fireH, fire_nil, h4, need_of h7], h5, h6⟩

end
end LeanVM.Compiler.ModedWalk
