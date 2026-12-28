module

public import LeanVM.Compiler.Check.Moded.Stmts

/-! # What the packed walk accepts, `modedB` accepts -/

namespace LeanVM.Compiler.ModedWalk

open LeanVM.Compiler.Kernel LeanVM.Core LeanVM.Core.Memory LeanVM.Semantics LeanVM.Parameters

@[expose] public section

variable {E : Env} {cx : MCx} {z : R}

/-! ## What is read of the core body -/

/-- `p` is kept shifted. -/
def Sh (E : Env) (p : V) : Prop := 1048576 ≤ cod E p

theorem Sh.val {p : V} (h : Sh E p) : p = ⟨[], 0, p.idx⟩ := by
  obtain ⟨q, g, k⟩ := p
  cases q with
  | cons _ _ => exact absurd (show 1048576 ≤ 0 from h) (by decide)
  | nil =>
      cases g with
      | zero => rfl
      | succ _ => exact absurd (show 1048576 ≤ 0 from h) (by decide)

theorem Sh.inj {p q : V} (h : Sh E p) (h' : Sh E q) (e : p.idx = q.idx) : p = q := by
  rw [h.val, h'.val, e]

theorem sh_of {locs : VMap Loc} (hl : ∀ v, locs[v]? = unpackLoc (cod E v)) {p : V} {n e : ℕ}
    (h : locs[p]? = some (.shifted n e)) :
    Sh E p := by
  rw [hl] at h
  rcases unpack_cases (cod E p) with ⟨_, h'⟩ | ⟨_, _, _, h'⟩ | ⟨h1, _⟩
  · rw [h'] at h; cases h
  · rw [h'] at h; cases h
  · exact h1

theorem hintDest_eq (h : Core.Hint) : hintDest h = (Memory.Hint.heapDest h).map (·.1) := by
  cases h with
  | witness _ d | bits _ _ _ d | bitsExp _ _ d | digitsExp _ _ _ _ _ _ d | windowsExp _ _ _ _ d => cases d <;> rfl
  | _ => rfl

/-- The masks are the sets. -/
def SetsOk (L M : ℕ) (acc : NMap Unit × NMap Unit) : Prop :=
  (∀ c, bit L c = acc.1.contains c) ∧ ∀ c, bit M c = acc.2.contains c

/-- Every shifted pointer seen in `F` counts as seen. -/
def Seen (E : Env) (F : ℕ) (p : V) (b : Bool) : Prop := Sh E p → bit F p.idx = true → b = true

theorem insC_ok {L x : ℕ} {k : ℕ → R} (h : insC L x k = z) :
    ∃ L', k L' = z ∧ ∀ c, bit L' c = (isC x c || bit L c) := by
  unfold insC at h
  rw [band_eq, ife_eq, natSeqK_eq, blt_eq, blt_eq] at h
  have no : ∀ c, ¬ unpackLoc x = some (.cell c) → isC x c = false := fun c h => by
    rw [← Bool.not_eq_true, isC_iff]; exact h
  rcases unpack_cases x with ⟨h1, h'⟩ | ⟨h1, h2, _, h'⟩ | ⟨h1, _, h'⟩
  · refine ⟨L, by rw [← h, h1]; rfl, fun c => by rw [no c (by rw [h']; simp)]; rfl⟩
  · rw [decide_eq_true h1, decide_eq_true h2] at h
    refine ⟨_, h, fun c => ?_⟩
    rw [bit_ins]
    congr 1
    rw [Bool.eq_iff_iff, isC_iff, h']; simp only [decide_eq_true_eq, Option.some.injEq, Loc.cell.injEq]; exact eq_comm
  · refine ⟨L, by rw [← h, decide_eq_false (show ¬ x < 1048576 by omega), Bool.and_false]; rfl, fun c => by
      rw [no c (by rw [h']; simp)]; rfl⟩

theorem vcell_unpack {locs : VMap Loc} (hl : ∀ v, locs[v]? = unpackLoc (cod E v)) (d : V) (c : ℕ) :
    unpackLoc (cod E d) = some (.cell c) ↔ vcell locs d = some c := by
  rw [← hl]; unfold vcell
  split <;> simp_all

theorem ins_set {locs : VMap Loc} (hl : ∀ v, locs[v]? = unpackLoc (cod E v)) {L L' : ℕ} {m : NMap Unit} {d : V}
    (h : ∀ c, bit L c = m.contains c)
    (h' : ∀ c, bit L' c = (isC (cod E d) c || bit L c)) :
    ∀ c, bit L' c = (match vcell locs d with | some c => m.insert c () | none => m).contains c := by
  intro c
  rw [h', h, Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, isC_iff, vcell_unpack hl]
  cases vcell locs d with
  | none => simp
  | some x =>
      simp only [Option.some.injEq, NMap.contains, NMap.get?_insert]
      by_cases e : c = x
      · simp [e]
      · simp [e, Ne.symm e]

theorem faN_ok {F : ℕ} {p q : V} {b : Bool} (h : faN E F q = true) (hs : Seen E F p b) (hp : Sh E p) (e : q = p) :
    b = true := by
  subst e
  unfold faN at h
  rw [ife_eq, blt_eq, decide_eq_false (by unfold Sh at hp; omega)] at h
  exact hs hp h

/-- What a part of the core body gives: `r` its cells, `ok p b` that the shifted pointer `p` is well used, `b` if seen
before. -/
def CellsOk (E : Env) (F L' M' : ℕ) (r : NMap Unit × NMap Unit) (ok : V → Bool → Bool) : Prop :=
  SetsOk L' M' r ∧ ∀ p b, Sh E p → Seen E F p b → ok p b = true

theorem cellsA_ok {locs : VMap Loc} (hl : ∀ v, locs[v]? = unpackLoc (cod E v)) (hz : z ≠ .no) {a : Atom} {L M F : ℕ}
    {k : ℕ → ℕ → ℕ → R} {acc : NMap Unit × NMap Unit} (ha : SetsOk L M acc) (h : cellsA E a L M F k = z) :
    ∃ L' M' F', k L' M' F' = z ∧ CellsOk E F L' M' (atomCells locs acc a) (fun p b => faS p b (.atom a)) ∧
      ∀ p b, Seen E F p b → Seen E F' p (b || isFaOf p (.atom a)) := by
  have keep : ∀ (a : Atom) p b, Seen E F p b → Seen E F p (b || isFaOf p (.atom a)) := fun a p b h h1 h2 => by
    rw [h h1 h2]; rfl
  have bad : ∀ {q : Option V} {p b}, (∀ q', q = some q' → q' = p → b = true) → (b || q != some p) = true := by
    intro q p b h
    cases q with
    | none => simp
    | some q =>
        by_cases e : q = p
        · rw [h q rfl e]; rfl
        · simp [e]
  cases a with
  | load d p i =>
      obtain ⟨h1, h⟩ := chk_ok hz h
      obtain ⟨L', h2, h3⟩ := insC_ok h
      refine ⟨L', M, F, h2, ⟨?_, fun q b hq hs => bad fun q' e e' => ?_⟩, keep _⟩
      · have := ins_set hl ha.1 h3
        unfold atomCells
        constructor
        · intro c; rw [this]; dsimp only; cases vcell locs d <;> rfl
        · intro c; rw [ha.2]; dsimp only; cases vcell locs d <;> rfl
      · cases e; exact faN_ok h1 hs hq e'
  | mul d x y =>
      obtain ⟨M', h2, h3⟩ := insC_ok h
      refine ⟨L, M', F, h2, ⟨?_, fun q b hq hs => bad fun q' e e' => by cases e⟩, keep _⟩
      have := ins_set hl ha.2 h3
      unfold atomCells
      constructor
      · intro c; rw [ha.1]; dsimp only; cases vcell locs d <;> rfl
      · intro c; rw [this]; dsimp only; cases vcell locs d <;> rfl
  | rangeCheck _ _ _ _ d =>
      obtain ⟨M', h2, h3⟩ := insC_ok h
      refine ⟨L, M', F, h2, ⟨?_, fun q b hq hs => bad fun q' e e' => by cases e⟩, keep _⟩
      have := ins_set hl ha.2 h3
      unfold atomCells
      constructor
      · intro c; rw [ha.1]; dsimp only; cases vcell locs d <;> rfl
      · intro c; rw [this]; dsimp only; cases vcell locs d <;> rfl
  | frameAddr p r =>
      change ife _ _ _ = z at h
      rw [ife_eq, natSeqK_eq, blt_eq] at h
      by_cases hp : cod E p < 1048576
      · rw [decide_eq_true hp] at h
        exact ⟨L, M, F, h, ⟨ha, fun q b hq hs => bad fun q' e e' => by cases e⟩, keep _⟩
      · rw [decide_eq_false hp] at h
        refine ⟨L, M, _, h, ⟨ha, fun q b hq hs => bad fun q' e e' => by cases e⟩, fun q b hs hq hb => ?_⟩
        rw [bit_ins, Bool.or_eq_true, decide_eq_true_eq] at hb
        rcases hb with e | hb
        · have : q = p := hq.inj (show Sh E p by unfold Sh; omega) e
          simp [isFaOf, this]
        · rw [hs hq hb]; rfl
  | hint x =>
      obtain ⟨h1, h⟩ := chk_ok hz h
      refine ⟨L, M, F, h, ⟨ha, fun q b hq hs => bad fun q' e e' => ?_⟩, keep _⟩
      change (Memory.Hint.heapDest x).map (·.1) = some q' at e
      rw [← hintDest_eq] at e
      rw [e] at h1
      exact faN_ok h1 hs hq e'
  | _ => exact ⟨L, M, F, h, ⟨ha, fun q b hq hs => bad fun q' e e' => by cases e⟩, keep _⟩

mutual
theorem cellsL_ok {locs : VMap Loc} (hl : ∀ v, locs[v]? = unpackLoc (cod E v)) (hz : z ≠ .no) :
    ∀ (ss : List Stmt) {L M F : ℕ}
    {k : ℕ → ℕ → ℕ → R} {acc : NMap Unit × NMap Unit}, SetsOk L M acc → cellsL E ss L M F k = z →
    ∃ L' M' F', k L' M' F' = z ∧ CellsOk E F L' M' (blockCells locs acc ss) (fun p b => faL p b ss)
  | [], L, M, F, k, acc, ha, h =>
      ⟨L, M, F, by rw [cellsL] at h; exact h, by rw [blockCells]; exact ha, fun p b _ _ => by simp only [faL]⟩
  | s :: ss, L, M, F, k, acc, ha, h => by
      rw [cellsL] at h
      obtain ⟨L1, M1, F1, h1, h2, h3⟩ := cellsS_ok hl hz s ha h
      obtain ⟨L2, M2, F2, h4, h5⟩ := cellsL_ok hl hz ss h2.1 h1
      refine ⟨L2, M2, F2, h4, by rw [blockCells]; exact h5.1, fun p b hp hb => ?_⟩
      beta_reduce
      rw [faL]; exact (Bool.and_eq_true _ _).mpr ⟨h2.2 p b hp hb, h5.2 p _ hp (h3 p b hb)⟩

theorem cellsS_ok {locs : VMap Loc} (hl : ∀ v, locs[v]? = unpackLoc (cod E v)) (hz : z ≠ .no) : ∀ (s : Stmt) {L M F : ℕ}
    {k : ℕ → ℕ → ℕ → R} {acc : NMap Unit × NMap Unit}, SetsOk L M acc → cellsS E s L M F k = z →
    ∃ L' M' F', k L' M' F' = z ∧ CellsOk E F L' M' (stmtCells locs acc s) (fun p b => faS p b s) ∧
      ∀ p b, Seen E F p b → Seen E F' p (b || isFaOf p s)
  | .atom a, L, M, F, k, acc, ha, h => by
      rw [cellsS] at h
      rw [stmtCells]
      exact cellsA_ok hl hz ha h
  | .ite _ z' n, L, M, F, k, acc, ha, h => by
      rw [cellsS] at h
      obtain ⟨L1, M1, F1, h1, h2⟩ := cellsL_ok hl hz z' ha h
      obtain ⟨L2, M2, F2, h3, h4⟩ := cellsL_ok hl hz n h2.1 h1
      refine ⟨L2, M2, F, h3, ⟨by rw [stmtCells]; exact h4.1, fun p b hp hb => ?_⟩, fun p b hb h5 h6 => by
        rw [hb h5 h6]; rfl⟩
      beta_reduce
      rw [faS]; exact (Bool.and_eq_true _ _).mpr ⟨h2.2 p b hp hb, h4.2 p b hp hb⟩
  | .match_ _ arms, L, M, F, k, acc, ha, h => by
      rw [cellsS] at h
      obtain ⟨L1, M1, h1, h2⟩ := cellsAs_ok hl hz arms ha h
      exact ⟨L1, M1, F, h1, ⟨by rw [stmtCells]; exact h2.1, fun p b hp hb => by
        beta_reduce; rw [faS]; exact h2.2 p b hp hb⟩,
        fun p b hb h5 h6 => by rw [hb h5 h6]; rfl⟩
  | .call .., L, M, F, k, acc, ha, h | .callIf .., L, M, F, k, acc, ha, h | .dispatch .., L, M, F, k, acc, ha, h
  | .ret .., L, M, F, k, acc, ha, h =>
      ⟨L, M, F, by simpa only [cellsS] using h, ⟨by simpa only [stmtCells] using ha, fun p b _ _ => by simp only [faS]⟩,
        fun p b hb h5 h6 => by rw [hb h5 h6]; rfl⟩

theorem cellsAs_ok {locs : VMap Loc} (hl : ∀ v, locs[v]? = unpackLoc (cod E v)) (hz : z ≠ .no) :
    ∀ (as : List (List Stmt))
    {L M F : ℕ} {k : ℕ → ℕ → R} {acc : NMap Unit × NMap Unit}, SetsOk L M acc → cellsAs E as L M F k = z →
    ∃ L' M', k L' M' = z ∧ CellsOk E F L' M' (armsCells locs acc as) (fun p b => faA p b as)
  | [], L, M, F, k, acc, ha, h => ⟨L, M, by rw [cellsAs] at h; exact h, by rw [armsCells]; exact ha, fun p b _ _ => by
      simp only [faA]⟩
  | a :: as, L, M, F, k, acc, ha, h => by
      rw [cellsAs] at h
      obtain ⟨L1, M1, F1, h1, h2⟩ := cellsL_ok hl hz a ha h
      obtain ⟨L2, M2, h3, h4⟩ := cellsAs_ok hl hz as h2.1 h1
      refine ⟨L2, M2, h3, by rw [armsCells]; exact h4.1, fun p b hp hb => ?_⟩
      beta_reduce
      rw [faA]; exact (Bool.and_eq_true _ _).mpr ⟨h2.2 p b hp hb, h4.2 p b hp hb⟩
end

theorem ptrsB_of {tf : TracedFn} {pf : Placed} (hl : ∀ v, pf.locs[v]? = unpackLoc (cod E v))
    (h : ∀ p, Sh E p → faL p false tf.core.body = true) : ptrsB tf pf = true := by
  unfold ptrsB
  rw [List.all_eq_true]
  intro a _
  split
  · next p _ =>
      split
      · next n e he => exact h p (sh_of hl he)
      · rfl
  · rfl

/-! ## The hints -/

theorem hintMask_ok : ∀ (hs : List (ℕ × List LHint)) (M : ℕ) (k : ℕ → R), ∃ M', hintMask hs M k = k M' ∧
    ∀ c, bit M' c = true ↔ bit M c = true ∨ ∃ x ∈ hs, x.1 = c
  | [], M, k => ⟨M, rfl, fun c => by simp⟩
  | x :: hs, M, k => by
      obtain ⟨M', h1, h2⟩ := hintMask_ok hs (ins M x.1) k
      refine ⟨M', ?_, fun c => ?_⟩
      · rw [← h1]; exact natSeqK_eq _ _
      · rw [h2, bit_ins, Bool.or_eq_true, decide_eq_true_eq, List.exists_mem_cons_iff, or_assoc, or_left_comm,
          eq_comm (a := c)]

theorem hintsTrieS_none : ∀ (hs : List (ℕ × List LHint)) (m : NMap (List LHint)) (p : ℕ), m.get? p = none →
    (∀ x ∈ hs, x.1 ≠ p) → (hs.foldl (fun m x => m.insert x.1 x.2) m).get? p = none
  | [], _, _, h, _ => h
  | x :: hs, m, p, h, h' => by
      rw [List.foldl_cons]
      refine hintsTrieS_none hs _ p ?_ fun y hy => h' y (List.mem_cons_of_mem _ hy)
      rw [NMap.get?_insert, ite_eq_right (Ne.symm (h' x List.mem_cons_self))]
      exact h

theorem hk_eq {t : PlaceTable} {LC MC HM : ℕ} {hs : List (ℕ × List LHint)} {pk : V → ℕ → Bool}
    (h : ∀ c, bit HM c = true ↔ ∃ x ∈ hs, x.1 = c) : ModedWalk.hk ⟨t, LC, MC, HM, hintsTrieS hs, pk⟩ =
    hintsOf (hintsTrieS hs) := by
  funext p
  unfold ModedWalk.hk
  rw [ife_eq]
  split
  · rfl
  · next h' =>
      unfold hintsOf hintsTrieS
      rw [hintsTrieS_none hs {} p rfl fun x hx e => h' ((h p).mpr ⟨x, hx, e⟩)]
      rfl

/-! ## The start -/

theorem rel_entry (tf : TracedFn) : Rel {} ⟨entryN tf, 0, .nil, .nil, none, .e, false⟩ (entryS tf) := by
  have h0 : Rel {} ⟨0, 0, .nil, .nil, none, .e, false⟩ {} :=
    ⟨fun c => bit_zero c, fun c => bit_zero c, fun o k => bit_zero k, rfl, rfl, rfl, rfl, rfl, fun _ => by
      simp, fun _ => by simp,
      fun _ _ => by simp, fun _ _ => by simp [GL.mem]⟩
  have key : ∀ {f : St} {s : MSt} {n : ℕ}, Rel {} f s → (∀ d, bit f.S d = decide (d < n)) →
      Rel {} { f with S := runB 0 n } s := fun h hS =>
    { h with S := fun c => by rw [← h.S, hS, bit_runB]; simp }
  have h1 := h0.addRun 0 2
  unfold entryN entryS
  rw [ife_eq, beq_eq']
  dsimp only
  by_cases hi : (tf.core.id == 1) = true
  · rw [ite_eq_left hi, ite_eq_left hi]
    refine key h1 fun d => ?_
    rw [bit_insRun, bit_zero, Bool.eq_iff_iff]; simp
  · rw [ite_eq_right hi, ite_eq_right hi]
    have h2 := h1.addRun 2 tf.core.params.length
    by_cases hr : registeredFn tf = true
    · rw [ite_eq_left hr, hr]
      refine key (h2.ins (2 + tf.core.params.length)) fun d => ?_
      rw [bit_ins, bit_insRun, bit_insRun, bit_zero, Bool.eq_iff_iff, len_eq]
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, false_or]
      change _ ↔ d < 2 + (tf.core.params.length + 1); omega
    · rw [ite_eq_right hr, Bool.not_eq_true _ |>.mp hr]
      refine key h2 fun d => ?_
      rw [bit_insRun, bit_insRun, bit_zero, Bool.eq_iff_iff, len_eq]
      simp [ife]; omega

theorem unpack_zero : unpackLoc 0 = none := by
  rcases unpack_cases 0 with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
  · exact h
  · omega
  · omega

theorem unpack_code {t : PlaceTable} (v : V) : t.locs[v]? = unpackLoc (cod ⟨t, 0, 0, 0, {}, fun _ _ => false⟩ v) := by
  rw [PlaceTable.locs_get]
  obtain ⟨q, g, k⟩ := v
  cases q with
  | cons _ _ => exact unpack_zero.symm
  | nil =>
      cases g with
      | zero => exact PlaceTable.find_eq t k
      | succ _ => exact unpack_zero.symm

/-- **A function the packed walk accepts is moded**, on the hints `hs` by position. -/
theorem modedB_of_walkN {tf : TracedFn} {pf : Placed} {t : PlaceTable} {hs : List (ℕ × List LHint)} {n : ℕ}
    (hl : pf.locs = t.locs) (h : walkN t hs n tf pf.fn.body = true) :
    modedB tf pf (hintsOf (hintsTrieS hs)) = true := by
  have hp : ∀ LC MC HM HT pk v, pf.locs[v]? = unpackLoc (cod ⟨t, LC, MC, HM, HT, pk⟩ v) := by
    intro LC MC HM HT pk v
    rw [hl]; exact unpack_code v
  unfold walkN isOk at h
  obtain ⟨HM, h1, h2⟩ := hintMask_ok hs 0 (fun HM => NMap.casesOn (motive := fun _ => R) (hintsTrieS hs) fun T =>
    T.seq fun T =>
    cellsL ⟨t, 0, 0, HM, ⟨T⟩, constPow tf.core.body⟩ tf.core.body 0 0 0 fun L M _ => natSeqK (entryN tf) fun S =>
      wL ⟨t, L, M, HM, ⟨T⟩, constPow tf.core.body⟩ pf.fn.body 0 0 tf.core.body ⟨S, 0, .nil, .nil, none, .e, false⟩)
  rw [h1] at h
  have h2 : ∀ c, bit HM c = true ↔ ∃ x ∈ hs, x.1 = c := fun c => by rw [h2, bit_zero]; simp
  rw [show (NMap.casesOn (motive := fun _ => R) (hintsTrieS hs) fun T => T.seq fun T =>
    cellsL ⟨t, 0, 0, HM, ⟨T⟩, constPow tf.core.body⟩ tf.core.body 0 0 0 fun L M _ => natSeqK (entryN tf) fun S =>
      wL ⟨t, L, M, HM, ⟨T⟩, constPow tf.core.body⟩ pf.fn.body 0 0 tf.core.body ⟨S, 0, .nil, .nil, none, .e, false⟩) =
    cellsL ⟨t, 0, 0, HM, hintsTrieS hs, constPow tf.core.body⟩ tf.core.body 0 0 0 fun L M _ =>
      wL ⟨t, L, M, HM, hintsTrieS hs, constPow tf.core.body⟩ pf.fn.body 0 0 tf.core.body ⟨entryN tf, 0, .nil, .nil,
        none, .e, false⟩
    by cases hintsTrieS hs; simp only [Trie.seq_eq, natSeqK_eq]] at h
  generalize hr : cellsL _ _ _ _ _ _ = r at h
  cases r with
  | no => cases h
  | ok f' cs' p =>
      have h : p = n := Nat.eq_of_beq_eq_true h
      subst h
      obtain ⟨L, M, F, h3, h4, h5⟩ := cellsL_ok (hp 0 0 HM (hintsTrieS hs) _) ok_ne tf.core.body (acc := ({}, {}))
        (⟨fun c => bit_zero c, fun c => bit_zero c⟩) hr
      have hE : EnvOk ⟨t, L, M, HM, hintsTrieS hs, constPow tf.core.body⟩
        ⟨pf.locs, (blockCells pf.locs ({}, {}) tf.core.body).1, (blockCells pf.locs ({}, {}) tf.core.body).2,
          hintsOf (hintsTrieS hs), constPow tf.core.body⟩ :=
        ⟨hp _ _ _ _ _, h4.1, h4.2, rfl, fun p => (congrFun (hk_eq h2) p).symm⟩
      obtain ⟨s', h6, -⟩ := wL_ok hE pf.fn.body (rel_entry tf) h3
      rw [modedB, h6, Option.isSome_some, Bool.and_true]
      refine ptrsB_of (hp 0 0 HM (hintsTrieS hs) _) fun q hq => h5 q false hq fun _ h => ?_
      rw [bit_zero] at h; cases h

end
end LeanVM.Compiler.ModedWalk
