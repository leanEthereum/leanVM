/-
  LeanVM.Guest.Compiled.Cpl.ApartOk

  What the check of the temporaries' cells and the calling convention's (`Apart.apartB`) says of a placed function.
-/

module

public import LeanVM.Compiler.Complete.ApartOps
public import LeanVM.Compiler.Sound.Slices
public import LeanVM.Compiler.Sound.Spec
public import LeanVM.Guest.Compiled.Cpl.RunVals
public import LeanVM.Guest.Memory.LiftPure

/-!
# What the check of a function says

`coreW_ok`: the walk of a core block meets the cell of each of its temporaries, each once; no other value it names has
the base of its place in `T`; the words of each `ret` are in the cells from `r` on; and a value of a frame run in cell
`c` has the index `I` has there (`CAcc`). `apart_of`: with the walk of the placed body (`Acc`) and the head's checks,
that is `tmpsApartB`, and the cells of the calling convention.
-/

namespace LeanVM.Compiler.Apart

open LeanVM.Compiler.Kernel LeanVM.Core LeanVM.Core.Memory LeanVM.Compiler LeanVM.Compiler.Complete
  LeanVM.Guest.Compiled.Cpl
open LeanVM.Guest

@[expose] public section

/-! ## Places -/

theorem codeK_eq (t : PlaceTable) (k : ℕ) : codeK t k = t.code k := by
  unfold codeK PlaceTable.code leaf
  rw [natSeqK_eq]
  have h1 : Nat.shiftRight k 6 = Nat.div k 64 := Nat.shiftRight_eq_div_pow k 6
  have h2 : Nat.land k 63 = Nat.mod k 64 := Nat.and_two_pow_sub_one_eq_mod k 6
  rw [h1, h2]
  cases t.get (Nat.div k 64) with
  | none =>
    change Nat.land (Nat.shiftRight 0 _) _ = 0
    change (0 >>> _) &&& _ = 0
    rw [Nat.zero_shiftRight, Nat.zero_and]
  | some w => rfl

/-- The code of the place of `v`, by its index. -/
abbrev cd (t : PlaceTable) (v : V) : ℕ := t.code v.idx

theorem codeV_eq (t : PlaceTable) (v : V) : codeV t v = cd t v := codeK_eq t v.idx

theorem codeC_ne {t : PlaceTable} {v : V} {c : ℕ} (hc : c ≠ 0) (h : codeC t v = c) :
    v = PlaceTable.val v.idx ∧ cd t v = c := by
  obtain ⟨p, g, k⟩ := v
  cases p with
  | cons _ _ => exact absurd h.symm hc
  | nil => cases g with
    | zero => exact ⟨rfl, (codeK_eq t k).symm.trans h⟩
    | succ _ => exact absurd h.symm hc

theorem unpack_cell {w : ℕ} (h0 : w ≠ 0) (h : w < 1048576) : unpackLoc w = some (.cell w) := by
  have hs : Nat.shiftRight w 20 = 0 := (Nat.shiftRight_eq_div_pow w 20).trans (Nat.div_eq_of_lt h)
  unfold unpackLoc
  rw [hs]
  cases w with
  | zero => exact absurd rfl h0
  | succ _ => rfl

theorem unpack_some {w : ℕ} {l : Loc} (h : unpackLoc w = some l) :
    (l = .cell w ∧ w ≠ 0 ∧ w < 1048576) ∨ ∃ e, Nat.shiftRight w 20 = e + 1 ∧ l = .shifted (Nat.land w 1048575) e := by
  unfold unpackLoc at h
  cases hs : Nat.shiftRight w 20 with
  | zero =>
    rw [hs] at h
    have hlt : w < 1048576 := by
      have : w / 2 ^ 20 = 0 := (Nat.shiftRight_eq_div_pow w 20).symm.trans hs
      omega
    cases w with
    | zero => cases h
    | succ w => exact Or.inl ⟨(Option.some.inj h).symm, Nat.succ_ne_zero _, hlt⟩
  | succ e =>
    rw [hs] at h
    exact Or.inr ⟨e, rfl, (Option.some.inj h).symm⟩

theorem places_some {t : PlaceTable} {v : V} {l : Loc} (h : t.locs[v]? = some l) :
    v = PlaceTable.val v.idx ∧ unpackLoc (cd t v) = some l := by
  rw [PlaceTable.locs_get] at h
  obtain ⟨p, g, k⟩ := v
  cases p with
  | cons _ _ => cases h
  | nil => cases g with
    | zero => exact ⟨rfl, (t.find_eq k).symm.trans h⟩
    | succ _ => cases h

theorem locBase_eq {t : PlaceTable} {v : V} {l : Loc} (h : t.locs[v]? = some l) : locBase l = cd t v &&& 1048575 := by
  rcases unpack_some (places_some h).2 with ⟨rfl, _, hlt⟩ | ⟨e, _, rfl⟩
  · exact (Nat.and_two_pow_sub_one_of_lt_two_pow (n := 20) hlt).symm
  · rfl

theorem cellP_some {t : PlaceTable} {v : V} {c : ℕ} (h : cellP t.locs v = some c) :
    v = PlaceTable.val v.idx ∧ cd t v = c ∧ c ≠ 0 ∧ c < 1048576 := by
  unfold cellP at h
  split at h
  · next n e =>
    cases h
    obtain ⟨hv, hu⟩ := places_some e
    rcases unpack_some hu with ⟨hl, h0, hlt⟩ | ⟨_, _, hl⟩
    · cases hl
      exact ⟨hv, rfl, h0, hlt⟩
    · cases hl
  · cases h

theorem cellP_of {t : PlaceTable} {v : V} {c : ℕ} (hv : v = PlaceTable.val v.idx) (hc : cd t v = c) (h0 : c ≠ 0)
    (h : c < 1048576) :
    cellP t.locs v = some c := by
  have : t.locs[v]? = some (.cell c) := by
    rw [PlaceTable.locs_get, hv, PlaceTable.places_n, PlaceTable.find_eq]
    change unpackLoc (cd t v) = _
    rw [hc, unpack_cell h0 h]
  unfold cellP
  rw [this]

/-! ## The walk of a core block -/

/-- The value `v` has no place whose base is in `T`. -/
abbrev Free (T : ℕ) (t : PlaceTable) (v : V) : Prop := T.testBit (cd t v &&& 1048575) = false

/-- **What a core block does**, of uses `us`, temporaries `ts`, returned words `rs` and frame runs' values `vs`. -/
structure CAcc (T I : ℕ) (t : PlaceTable) (r : ℕ) (us ts : List V) (rs : List (List V)) (vs : List V) (M M' : ℕ) :
    Prop where
  uses : ∀ v ∈ us, Free T t v
  tmp : ∀ v ∈ ts, v = PlaceTable.val v.idx ∧ T.testBit (cd t v) = true ∧ cd t v < 1048576 ∧ M.testBit (cd t v) = false
  nodup : (ts.map (cd t)).Nodup
  bits : ∀ c, M'.testBit c = true ↔ M.testBit c = true ∨ ∃ v ∈ ts, cd t v = c
  rets : ∀ ws ∈ rs, ∀ k (hk : k < ws.length), cellP t.locs ws[k] = some (r + k)
  runs : ∀ v ∈ vs, ∀ c, cellP t.locs v = some c → I >>> (32 * c) &&& 4294967295 = v.idx

variable {T I r : ℕ} {t : PlaceTable}

theorem CAcc.append {us us' ts ts' vs vs' : List V} {rs rs' : List (List V)} {M M' M'' : ℕ}
    (h : CAcc T I t r us ts rs vs M M')
    (h' : CAcc T I t r us' ts' rs' vs' M' M'') : CAcc T I t r (us ++ us') (ts ++ ts') (rs ++ rs')
      (vs ++ vs') M M'' where
  uses v hv := (List.mem_append.mp hv).elim (h.uses v) (h'.uses v)
  tmp v hv := by
    rcases List.mem_append.mp hv with hv | hv
    · exact h.tmp v hv
    · obtain ⟨h1, h2, h3, h4⟩ := h'.tmp v hv
      refine ⟨h1, h2, h3, ?_⟩
      rw [← Bool.not_eq_true] at h4 ⊢
      exact fun hm => h4 ((h.bits _).mpr (Or.inl hm))
  nodup := by
    rw [List.map_append, List.nodup_append]
    refine ⟨h.nodup, h'.nodup, fun a ha b hb e => ?_⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ha
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hb
    have := (h'.tmp w hw).2.2.2
    rw [(h.bits _).mpr (Or.inr ⟨v, hv, e⟩)] at this
    cases this
  bits c := by
    rw [h'.bits, h.bits]
    simp only [List.mem_append, or_and_right, exists_or, or_assoc]
  rets ws hw := (List.mem_append.mp hw).elim (h.rets ws) (h'.rets ws)
  runs v hv := (List.mem_append.mp hv).elim (h.runs v) (h'.runs v)

theorem CAcc.mono {us us' ts ts' vs vs' : List V} {rs rs' : List (List V)} {M M' : ℕ}
    (h : CAcc T I t r us ts rs vs M M')
    (hu : ∀ v ∈ us', v ∈ us ∨ Free T t v) (ht : ts' = ts) (hr : rs' = rs) (hv : vs' = vs) :
      CAcc T I t r us' ts' rs' vs' M M' := by
  subst ht hr hv
  exact ⟨fun v hv => (hu v hv).elim (h.uses v) id, h.tmp, h.nodup, h.bits, h.rets, h.runs⟩

/-- A block of no temporary. -/
theorem CAcc.still {us : List V} (hu : ∀ v ∈ us, Free T t v) (M : ℕ) : CAcc T I t r us [] [] [] M M :=
  ⟨hu, by simp, by simp, by simp, by simp, by simp⟩

theorem off_at (v : V) : off (at_ T t v) = true ↔ Free T t v := by
  unfold at_
  rw [codeV_eq]
  exact off_shr _ _

theorem off_vals (l : List V) : off (vals T t l) = true ↔ ∀ v ∈ l, Free T t v := by
  unfold vals
  rw [off_orL]
  simp only [off_at]

theorem three_iff (a b c : V) : three T t a b c = true ↔ (Free T t a ∧ Free T t b) ∧ Free T t c := by
  unfold three
  simp only [off_lor, off_at]

theorem tmpW_ne (h0 : T.testBit 0 = false) {v : V} {M z : ℕ} {k : ℕ → ℕ} (hz : z ≠ 0) (h : tmpW T t v M k = z) :
    ∃ M', CAcc T I t r [] [v] [] [] M M' ∧ k M' = z := by
  unfold tmpW at h
  rw [natSeqK_eq] at h
  obtain ⟨h1, h2⟩ := ife_ne hz h
  obtain ⟨h3, h4⟩ := meet_ne hz h2
  rw [band_iff, on_shr] at h1
  have hc : codeC t v ≠ 0 := fun e => by rw [e, h0] at h1; cases h1.1
  obtain ⟨hv, he⟩ := codeC_ne hc rfl
  rw [← he] at h1 h3 h4
  refine ⟨_, ⟨by simp, ?_, by simp, fun c => ?_, by simp, by simp⟩, h4⟩
  · simp only [List.forall_mem_singleton]
    exact ⟨hv, h1.1, Nat.lt_succ_of_le (Nat.le_of_ble_eq_true h1.2), h3⟩
  · rw [testBit_meet, Bool.or_eq_true, decide_eq_true_eq]
    simp only [List.mem_singleton, exists_eq_left]
    exact or_congr_right eq_comm

theorem allB_iff {α : Type} (p : α → Bool) : ∀ l : List α, allB p l = true ↔ ∀ a ∈ l, p a = true
  | [] => ⟨fun _ _ h => absurd h List.not_mem_nil, fun _ => rfl⟩
  | a :: l => by
      change band (p a) (allB p l) = true ↔ _
      rw [band_iff, allB_iff p l, List.forall_mem_cons]

theorem runOk_lane {v : V} (h : runOk I t v = true) {c : ℕ} (hc : cellP t.locs v = some c) :
    I >>> (32 * c) &&& 4294967295 = v.idx := by
  obtain ⟨-, he, h0, hlt⟩ := cellP_some hc
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
  change Nat.rec (motive := fun _ => Bool) true _ (codeK t v.idx) = true at h
  rw [codeK_eq, show t.code v.idx = Nat.succ m from he] at h
  change Bool.rec (motive := fun _ => Bool) true _ (Nat.ble (Nat.succ m) 1048575) = true at h
  rw [show Nat.ble (Nat.succ m) 1048575 = true from Nat.ble_eq.mpr (Nat.le_of_lt_succ hlt)] at h
  exact Nat.eq_of_beq_eq_true h

theorem fromW_ok : ∀ (vs : List V) (c : ℕ), c ≠ 0 → fromW T t vs c = true →
    (∀ v ∈ vs, Free T t v) ∧ ∀ k (hk : k < vs.length), cellP t.locs vs[k] = some (c + k)
  | [], _, _, _ => ⟨by simp, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | v :: vs, c, hc, h => by
      change band (Nat.beq (codeC t v) c) (band _ (band _ (fromW T t vs (Nat.succ c)))) = true at h
      simp only [band_iff, off_shr, Nat.beq_eq, Nat.ble_eq] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      obtain ⟨hv, he⟩ := codeC_ne hc h1
      obtain ⟨ih, ih'⟩ := fromW_ok vs _ (Nat.succ_ne_zero c) h4
      have hlt : c < 1048576 := Nat.lt_succ_of_le h3
      refine ⟨List.forall_mem_cons.mpr ⟨?_, ih⟩, fun k hk => ?_⟩
      · unfold Free
        rw [he, Nat.and_two_pow_sub_one_of_lt_two_pow (n := 20) hlt]
        exact h2
      · cases k with
        | zero => exact cellP_of hv he hc hlt
        | succ k => rw [List.getElem_cons_succ, ih' k, Nat.succ_add_eq_add_succ]

/-- What a walk of the core block of these lists says. -/
abbrev CRuns (T I : ℕ) (t : PlaceTable) (r : ℕ) (w : W) (us ts : List V) (rs : List (List V)) (vs : List V) : Prop :=
  Runs w (CAcc T I t r us ts rs vs)

theorem still_of {w : W} {us : List V} (h : ∀ M k z, z ≠ 0 → w M k = z → (∀ v ∈ us, Free T t v) ∧ k M = z) :
    CRuns T I t r w us [] [] [] := fun M k z hz hw => ⟨M, .still (h M k z hz hw).1 M, (h M k z hz hw).2⟩

section
variable (h0 : T.testBit 0 = false) (hr : r ≠ 0)
include h0

theorem atomW_ok (a : Atom) : CRuns T I t r (cAtom T I t a) (atomUses a) (atomTmps a) [] (runVals [a]) := by
  cases a with
  | rangeCheck x y t1 t2 k' =>
    intro M k z hz h
    obtain ⟨h1, h2⟩ := ife_ne hz h
    rw [three_iff] at h1
    obtain ⟨M', a1, h3⟩ := tmpW_ne (I := I) (r := r) h0 hz h2
    obtain ⟨M'', a2, h4⟩ := tmpW_ne (I := I) (r := r) h0 hz h3
    refine ⟨M'', (a1.append a2).mono (fun v hv => Or.inr ?_) rfl rfl rfl, h4⟩
    simp only [atomUses, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    exacts [h1.1.1, h1.1.2, h1.2]
  | touch x p =>
    intro M k z hz h
    obtain ⟨h1, h2⟩ := ife_ne hz h
    rw [off_at] at h1
    obtain ⟨M', a1, h3⟩ := tmpW_ne (I := I) (r := r) h0 hz h2
    refine ⟨M', a1.mono (fun v hv => Or.inr ?_) rfl rfl rfl, h3⟩
    rw [List.mem_singleton.mp hv]
    exact h1
  | frameAddr p rs =>
    intro M k z hz h
    obtain ⟨h1, h2⟩ := ife_ne hz h
    rw [band_iff, off_lor, off_at, off_vals, allB_iff] at h1
    refine ⟨M, ⟨List.forall_mem_cons.mpr h1.1, by simp [atomTmps], by simp [atomTmps], by simp [atomTmps], by simp, ?_⟩,
      h2⟩
    intro v hv c hc
    simp only [runVals, List.append_nil] at hv
    exact runOk_lane (h1.2 v hv) hc
  | _ =>
    refine still_of fun M k z hz h => ?_
    obtain ⟨h1, h2⟩ := ife_ne hz h
    refine ⟨?_, h2⟩
    simp only [three_iff, off_lor, off_at, off_vals] at h1
    simp only [atomUses, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, false_implies, implies_true,
      and_true]
    first | exact h1 | exact ⟨h1.1.1, h1.1.2, h1.2⟩

omit h0 in
theorem runVals_append : ∀ (a b : List Atom), runVals (a ++ b) = runVals a ++ runVals b
  | [], _ => rfl
  | x :: a, b => by cases x <;> simp [runVals, runVals_append a b]

omit h0 in
theorem cnil : CRuns T I t r wNil [] [] [] [] := fun M _ _ _ h => ⟨M, .still (by simp) M, h⟩

omit h0 in
theorem ccons {α β : Type} (x : α) (y : β) {a b : W} {us us' ts ts' vs vs' : List V} {rs rs' : List (List V)}
    (ha : CRuns T I t r a us ts rs vs) (hb : CRuns T I t r b us' ts' rs' vs') :
    CRuns T I t r (wCons x y a b) (us ++ us') (ts ++ ts') (rs ++ rs') (vs ++ vs') := by
  intro M k z hz h
  obtain ⟨M', hM, h'⟩ := ha M _ z hz h
  obtain ⟨M'', hM', h''⟩ := hb M' k z hz h'
  exact ⟨M'', hM.append hM', h''⟩

include hr

set_option linter.unusedSectionVars false

mutual
theorem coreS_ok : ∀ s : Stmt, CRuns T I t r (coreS T I t r s) (Stmt.uses s) (Stmt.tmps s) (retS s)
    (runVals (Lift.stmtAtoms s))
  | .atom a => by
      rw [Stmt.uses, Stmt.tmps, Lift.stmtAtoms]
      exact atomW_ok h0 a
  | .ite c z n => by
      intro M k y hy h
      change ife _ (coreW T I t r z M fun M => coreW T I t r n M k) 0 = y at h
      obtain ⟨h1, h2⟩ := ife_ne hy h
      rw [off_at] at h1
      obtain ⟨M', a1, h3⟩ := coreW_ok z M _ y hy h2
      obtain ⟨M'', a2, h4⟩ := coreW_ok n M' _ y hy h3
      refine ⟨M'', (a1.append a2).mono ?_ (by rw [Stmt.tmps]) (by rw [retS]) (by rw [Lift.stmtAtoms, runVals_append]),
        h4⟩
      rw [Stmt.uses]
      exact List.forall_mem_cons.mpr ⟨Or.inr h1, fun v hv => Or.inl hv⟩
  | .match_ x arms => by
      intro M k y hy h
      change ife _ (coreA T I t r arms M k) 0 = y at h
      obtain ⟨h1, h2⟩ := ife_ne hy h
      rw [off_at] at h1
      obtain ⟨M', a1, h3⟩ := coreA_ok arms M _ y hy h2
      refine ⟨M', a1.mono ?_ (by rw [Stmt.tmps]) (by rw [retS]) (by rw [Lift.stmtAtoms]), h3⟩
      rw [Stmt.uses]
      exact List.forall_mem_cons.mpr ⟨Or.inr h1, fun v hv => Or.inl hv⟩
  | .call _ a b => by
      refine still_of fun M k z hz h => ?_
      obtain ⟨h1, h2⟩ := ife_ne hz h
      rw [off_lor, off_vals, off_vals] at h1
      exact ⟨by rw [Stmt.uses, List.forall_mem_append]; exact h1, h2⟩
  | .callIf c _ a => by
      refine still_of fun M k z hz h => ?_
      obtain ⟨h1, h2⟩ := ife_ne hz h
      rw [off_lor, off_at, off_vals] at h1
      exact ⟨by rw [Stmt.uses, List.forall_mem_cons]; exact h1, h2⟩
  | .dispatch x _ a b => by
      refine still_of fun M k z hz h => ?_
      obtain ⟨h1, h2⟩ := ife_ne hz h
      rw [off_lor, off_lor, off_at, off_vals, off_vals] at h1
      exact ⟨by rw [Stmt.uses, List.forall_mem_cons, List.forall_mem_append]; exact h1, h2⟩
  | .ret vs => by
      intro M k z hz h
      obtain ⟨h1, h2⟩ := ife_ne hz h
      obtain ⟨h3, h4⟩ := fromW_ok vs r hr h1
      refine ⟨M, ⟨by rw [Stmt.uses]; exact h3, by simp [Stmt.tmps], by simp [Stmt.tmps], by simp [Stmt.tmps], ?_,
        by simp [Lift.stmtAtoms, runVals]⟩, h2⟩
      simp only [retS, List.forall_mem_singleton]
      exact h4

/-- **The walk of a core block.** -/
theorem coreW_ok : ∀ b : List Stmt,
    CRuns T I t r (coreW T I t r b) (Stmt.usesList b) (Stmt.tmpsList b) (retL b) (runVals (Lift.blockAtoms b))
  | [] => by
      rw [Stmt.usesList, Stmt.tmpsList, retL, Lift.blockAtoms, runVals]
      exact cnil
  | s :: ss => by
      rw [Stmt.usesList, Stmt.tmpsList, retL, Lift.blockAtoms, runVals_append]
      exact (ccons s ss (coreS_ok s) (coreW_ok ss) :
        CRuns T I t r (wCons s ss (coreS T I t r s) (coreW T I t r ss)) _ _ _ _)

theorem coreA_ok : ∀ b : List (List Stmt),
    CRuns T I t r (coreA T I t r b) (Stmt.usesArms b) (Stmt.tmpsArms b) (retA b) (runVals (Lift.armsAtoms b))
  | [] => by
      rw [Stmt.usesArms, Stmt.tmpsArms, retA, Lift.armsAtoms, runVals]
      exact cnil
  | s :: ss => by
      rw [Stmt.usesArms, Stmt.tmpsArms, retA, Lift.armsAtoms, runVals_append]
      exact (ccons s ss (coreW_ok s) (coreA_ok ss) :
        CRuns T I t r (wCons s ss (coreW T I t r s) (coreA T I t r ss)) _ _ _ _)
end
end

/-! ## The places -/

theorem lanes_bit {i : ℕ} (hi : i < 64) : lanes.testBit (40 * i) = true := by
  have : ∀ i < 64, lanes.testBit (40 * i) = true := by decide +kernel
  exact this i hi

theorem smear_bit {h i : ℕ} (hs : (smear h).testBit i = true) : ∃ j, 0 < j ∧ j < 20 ∧ h.testBit (i + j) = true := by
  unfold smear at hs
  simp only [natSeqK_eq] at hs
  have e1 : ∀ a b : ℕ, Nat.lor a b = a ||| b := fun _ _ => rfl
  have e2 : ∀ a b : ℕ, Nat.shiftRight a b = a >>> b := fun _ _ => rfl
  simp only [e1, e2, Nat.testBit_or, Nat.testBit_shiftRight, Bool.or_eq_true, ← Nat.add_assoc, or_assoc] at hs
  by_contra hn
  have hf : ∀ j, 0 < j → j < 20 → h.testBit (i + j) = false :=
    fun j a b => Bool.eq_false_iff.mpr fun e => hn ⟨j, a, b, e⟩
  simp [Nat.add_comm, hf] at hs

theorem leafOk_lane {w : ℕ} (h : leafOk w = true) {i : ℕ} (hi : i < 64) :
    Nat.shiftRight (Nat.land (Nat.shiftRight w (Nat.mul 40 i)) 1099511627775) 20 ≠ 1 := by
  intro e
  have hb : ∀ j, j < 20 → w.testBit (40 * i + 20 + j) = decide (j = 0) := by
    intro j hj
    have := congrArg (Nat.testBit · j) e
    change (((w >>> (40 * i)) &&& (2 ^ 40 - 1)) >>> 20).testBit j = Nat.testBit 1 j at this
    rw [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
      decide_eq_true (show 20 + j < 40 by omega), Bool.and_true, ← Nat.add_assoc] at this
    rw [this]
    cases j with
    | zero => rfl
    | succ j =>
        rw [Nat.testBit_one_eq_true_iff_self_eq_zero.not.mpr (Nat.succ_ne_zero j) |> Bool.eq_false_iff.mpr]
        simp
  have hk := congrArg (Nat.testBit · (40 * i)) (Nat.eq_of_beq_eq_true h)
  change (((w >>> 20) &&& lanes) &&& smear (w >>> 20)).testBit _ = ((w >>> 20) &&& lanes).testBit _ at hk
  have h20 : (w >>> 20).testBit (40 * i) = true := by
    rw [Nat.testBit_shiftRight, Nat.add_comm]
    exact hb 0 (by omega)
  rw [Nat.testBit_and, Nat.testBit_and, h20, lanes_bit hi, Bool.and_self, Bool.true_and] at hk
  obtain ⟨j, h0, hj, ht⟩ := smear_bit hk
  rw [Nat.testBit_shiftRight, show 20 + (40 * i + j) = 40 * i + 20 + j by omega, hb j hj] at ht
  exact absurd (of_decide_eq_true ht) (by omega)

theorem noShiftT_get : ∀ {t : Trie ℕ}, noShiftT t = true → ∀ i w, t.getC i = some w → leafOk w = true
  | .nil, _, i, w, h => by rw [Trie.getC_nil] at h; cases h
  | .node v l r, ht, i, w, h => by
      change band (Option.rec (motive := fun _ => Bool) true (fun w => leafOk w) v) (band (noShiftT l) (noShiftT r)) =
        true at ht
      rw [band_iff, band_iff] at ht
      rw [Trie.getC_node] at h
      split at h
      · subst h; exact ht.1
      · split at h
        · exact noShiftT_get ht.2.1 _ w h
        · exact noShiftT_get ht.2.2 _ w h

theorem find_noShift (ht : noShiftT t = true) (k n : ℕ) : t.find k ≠ some (.shifted n 0) := by
  intro h
  rw [PlaceTable.find_eq] at h
  rcases unpack_some h with ⟨hl, _⟩ | ⟨e, he, hl⟩
  · cases hl
  · cases hl
    unfold PlaceTable.code at he
    cases hg : t.get (Nat.div k 64) with
    | none =>
      rw [hg] at he
      change Nat.shiftRight 0 20 = 1 at he
      exact absurd he (by decide)
    | some w =>
      rw [hg] at he
      rw [Trie.get_eq_getC] at hg
      exact leafOk_lane (noShiftT_get ht _ w hg) (Nat.mod_lt k (by decide)) he

theorem mem_trieVals {α : Type} : ∀ {t : Trie α} {i : ℕ} {a : α}, t.getC i = some a → a ∈ trieVals t
  | .nil, i, a, h => by rw [Trie.getC_nil] at h; cases h
  | .node v l r, i, a, h => by
      rw [Trie.getC_node] at h
      simp only [trieVals, List.mem_append]
      split at h
      · subst h; exact Or.inl (Or.inl (by simp))
      · split at h
        · exact Or.inl (Or.inr (mem_trieVals h))
        · exact Or.inr (mem_trieVals h)

theorem trieVals_setDC {α : Type} (a : α) : ∀ (d : ℕ) (t : Trie α) (n : ℕ), ∀ b ∈ trieVals (Trie.setDC a d t n),
    b = a ∨ b ∈ trieVals t
  | 0, _, _, b, h => Or.inr h
  | d + 1, t, n, b, h => by
      have hn : trieVals t = t.val.toList ++ trieVals t.left ++ trieVals t.right := by cases t <;> rfl
      rw [Trie.setDC_succ] at h
      rw [hn]
      simp only [List.mem_append]
      split at h
      · simp only [trieVals, List.mem_append, Option.toList_some, List.mem_singleton] at h
        tauto
      · split at h
        · simp only [trieVals, List.mem_append] at h
          have := trieVals_setDC a d t.left (n / 2) b
          tauto
        · simp only [trieVals, List.mem_append] at h
          have := trieVals_setDC a d t.right (n / 2 - 1) b
          tauto

/-- No place of the map is a cell shifted by `g^0`. -/
theorem noShift0_locs (ht : noShiftT t = true) : noShift0 t.locs = true := by
  have key : ∀ (l : List ℕ) (m : VMap Loc), (∀ b ∈ trieVals m.t, ∀ p ∈ b, ∀ n, p.2 ≠ .shifted n 0) →
      ∀ b ∈ trieVals
        (l.foldl (fun m k => match t.find k with | some l => m.insert (PlaceTable.val k) l | none => m) m).t,
        ∀ p ∈ b, ∀ n, p.2 ≠ .shifted n 0 := by
    intro l
    induction l with
    | nil => exact fun m h => h
    | cons k l ih =>
      intro m h
      rw [List.foldl_cons]
      refine ih _ ?_
      cases hf : t.find k with
      | none => exact h
      | some x =>
        intro b hb p hp n
        change b ∈ trieVals (Trie.set _ _ _) at hb
        rw [Trie.set_eq_setC] at hb
        rcases trieVals_setDC _ _ _ _ b hb with rfl | hb
        · rcases List.mem_cons.mp hp with rfl | hp
          · exact fun e => find_noShift ht k n (hf.trans (congrArg some e))
          · cases hg : m.t.get (Keyed.key (PlaceTable.val k)) with
            | none => rw [hg] at hp; cases hp
            | some b' =>
              rw [hg] at hp
              rw [Trie.get_eq_getC] at hg
              exact h b' (mem_trieVals hg) p hp n
        · exact h b hb p hp n
  unfold noShift0
  simp only [List.all_eq_true]
  intro b hb p hp
  have := key t.vals {} (by intro b hb; cases hb) b hb p hp
  split
  · next n e => exact absurd e (this n)
  · rfl

/-! ## Parts of a body -/

theorem takeR_eq {α : Type} : ∀ (l : List α) (n : ℕ), takeR l n = l.take n
  | [], n => by cases n <;> rfl
  | _ :: _, 0 => rfl
  | x :: l, n + 1 => congrArg (x :: ·) (takeR_eq l n)

/-- The placed statements from number `a` on, the cells `M` met before them, meet the others of `T`. -/
def OpsFrom (T P : ℕ) (b : List PStmt) (a M : ℕ) : Prop := ∀ pos, Acc T P (blockOps (b.drop a) pos) M T

/-- The core statements from number `a` on. -/
def CoreFrom (T I : ℕ) (t : PlaceTable) (r : ℕ) (b : List Stmt) (a M : ℕ) : Prop :=
  CAcc T I t r (Stmt.usesList (b.drop a)) (Stmt.tmpsList (b.drop a)) (retL (b.drop a))
    (runVals (Lift.blockAtoms (b.drop a))) M T

theorem low_of {ps : List V} {r nr : ℕ} (h : headOk T t ps r nr = true) :
    T.testBit 0 = false ∧ T.testBit 1 = false := by
  unfold headOk at h
  rw [band_iff, Nat.beq_eq] at h
  have h1 : T &&& (2 ^ 2 - 1) = 0 := h.1
  have : ∀ k < 2, T.testBit k = false := fun k hk => by
    have := congrArg (Nat.testBit · k) h1
    rwa [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hk, Bool.and_true, Nat.zero_testBit] at this
  exact ⟨this 0 (by decide), this 1 (by decide)⟩

theorem ops_all (h0 : T.testBit 0 = false ∧ T.testBit 1 = false) {P : ℕ} {b : List PStmt}
    (h : goes (opsW T P b) 0 T = true) :
    OpsFrom T P b 0 0 := fun pos => (opsW_ok h0.1 h0.2 b pos).goes h

theorem ops_last (h0 : T.testBit 0 = false ∧ T.testBit 1 = false) {P : ℕ} {b : List PStmt} {a M : ℕ}
    (h : goes (opsW T P (dropR b a)) M T = true) : OpsFrom T P b a M := fun pos => by
  rw [dropR_eq] at h
  exact (opsW_ok h0.1 h0.2 _ pos).goes h

/-- `n` statements from number `a`, then the others. -/
theorem ops_cut (h0 : T.testBit 0 = false ∧ T.testBit 1 = false) {P : ℕ} {b : List PStmt} {a n M M' : ℕ}
    (h : goes (opsW T P (takeR (dropR b a) n)) M M' = true) (h' : OpsFrom T P b (a + n) M') :
      OpsFrom T P b a M := fun pos => by
  rw [dropR_eq, takeR_eq] at h
  rw [← List.take_append_drop n (b.drop a), blockOps_append, List.drop_drop]
  exact ((opsW_ok h0.1 h0.2 _ pos).goes h).append (h' _)

theorem retL_append : ∀ (a b : List Stmt), retL (a ++ b) = retL a ++ retL b
  | [], _ => rfl
  | s :: a, b => by rw [List.cons_append, retL, retL, retL_append a b, List.append_assoc]

theorem blockAtoms_append : ∀ (a b : List Stmt), Lift.blockAtoms (a ++ b) = Lift.blockAtoms a ++ Lift.blockAtoms b
  | [], _ => rfl
  | s :: a, b => by rw [List.cons_append, Lift.blockAtoms, Lift.blockAtoms, blockAtoms_append a b, List.append_assoc]

theorem core_all (h0 : T.testBit 0 = false ∧ T.testBit 1 = false) (hr : r ≠ 0) {b : List Stmt}
    (h : goes (coreW T I t r b) 0 T = true) : CoreFrom T I t r b 0 0 := (coreW_ok h0.1 hr b).goes h

theorem core_last (h0 : T.testBit 0 = false ∧ T.testBit 1 = false) (hr : r ≠ 0) {b : List Stmt} {a M : ℕ}
    (h : goes (coreW T I t r (dropR b a)) M T = true) : CoreFrom T I t r b a M := by
  rw [dropR_eq] at h
  exact (coreW_ok h0.1 hr _).goes h

/-- `n` statements from number `a`, then the others. -/
theorem core_cut (h0 : T.testBit 0 = false ∧ T.testBit 1 = false) (hr : r ≠ 0) {b : List Stmt} {a n M M' : ℕ}
    (h : goes (coreW T I t r (takeR (dropR b a) n)) M M' = true) (h' : CoreFrom T I t r b (a + n) M') :
      CoreFrom T I t r b a M := by
  rw [dropR_eq, takeR_eq] at h
  unfold CoreFrom at h' ⊢
  rw [← List.take_append_drop n (b.drop a), usesList_append, tmpsList_append, retL_append, blockAtoms_append,
    runVals_append,
    List.drop_drop]
  exact ((coreW_ok h0.1 hr _).goes h).append h'

/-! ## The whole check -/

theorem retAt_eq (ps : List V) : retAt ps = 2 + ps.length := by
  have : ∀ l : List V, len l = l.length := fun l => by
    induction l with
    | nil => rfl
    | cons _ _ ih => exact congrArg Nat.succ ih
  unfold retAt
  rw [this]
  rfl

theorem retAt_ne (ps : List V) : retAt ps ≠ 0 := by rw [retAt_eq]; omega

theorem idx_of_mask {i : ℕ} : ∀ {l : List V}, (idxMask l).testBit i = true → ∃ v ∈ l, v.idx = i
  | [], h => by simp [idxMask] at h
  | w :: ws, h => by
      rw [idxMask, Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h | h
      · obtain ⟨v, hv, he⟩ := idx_of_mask h
        exact ⟨v, List.mem_cons_of_mem _ hv, he⟩
      · rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at h
        exact ⟨w, List.mem_cons_self, h⟩

theorem idxNodup_of (f : ℕ → ℕ) : ∀ (l : List V) (m : ℕ),
    (l.map fun v => f v.idx).Nodup → (∀ v ∈ l, m.testBit v.idx = false) →
    idxNodup l m = true
  | [], _, _, _ => rfl
  | v :: l, m, hn, hm => by
      rw [List.map_cons, List.nodup_cons] at hn
      rw [idxNodup, hm v List.mem_cons_self, Bool.not_false, Bool.true_and]
      refine idxNodup_of f l _ hn.2 fun w hw => ?_
      rw [testBit_meet, hm w (List.mem_cons_of_mem _ hw), Bool.false_or, decide_eq_false_iff_not]
      exact fun e => hn.1 (List.mem_map.mpr ⟨w, hw, congrArg f e⟩)

theorem distinct_of : ∀ (l : List V) (m : NMap Unit), (l.map (cd t)).Nodup → (∀ v ∈ l, m.contains (cd t v) = false) →
    distinctCells t.locs l m = true
  | [], _, _, _ => rfl
  | v :: l, m, hn, hm => by
      rw [List.map_cons, List.nodup_cons] at hn
      rw [distinctCells]
      have hrest := fun w hw => hm w (List.mem_cons_of_mem v hw)
      split
      · next c hc =>
        obtain ⟨-, rfl, -⟩ := cellP_some hc
        rw [hm v List.mem_cons_self, Bool.not_false, Bool.true_and]
        refine distinct_of l _ hn.2 fun w hw => ?_
        have hne : cd t w ≠ cd t v := fun e => hn.1 (List.mem_map.mpr ⟨w, hw, e⟩)
        have := hrest w hw
        simp only [NMap.contains, NMap.get?_insert, hne, ite_false] at this ⊢
        exact this
      · exact distinct_of l m hn.2 hrest

theorem fpPtrs_mem (q : ℕ) : ∀ (ops : List LOp) (m : NMap Unit),
    (ops.foldl (fun m o => match o with | .deref p _ _ .fp => m.insert p () | _ => m) m).contains q = true →
      m.contains q = true ∨ ∃ a b, LOp.deref q a b .fp ∈ ops
  | [], _, h => Or.inl h
  | o :: ops, m, h => by
      rw [List.foldl_cons] at h
      rcases fpPtrs_mem q ops _ h with h | ⟨a, b, h⟩
      · by_cases ho : ∃ p a b, o = .deref p a b .fp
        · obtain ⟨p, a, b, rfl⟩ := ho
          change (m.insert p ()).contains q = true at h
          rw [NMap.contains, NMap.get?_insert] at h
          by_cases e : q = p
          · subst e; exact Or.inr ⟨a, b, List.mem_cons_self⟩
          · rw [ite_eq_right e] at h; exact Or.inl h
        · split at h
          · next => exact absurd ⟨_, _, _, rfl⟩ ho
          · exact Or.inl h
      · exact Or.inr ⟨a, b, List.mem_cons_of_mem _ h⟩

/-- **What the check gives**: the temporaries apart; the parameters in the cells from `2` on, the words of each `ret` in
those after them, and two values of frame runs in one cell one value. -/
structure Facts (tf : TracedFn) (pf : Placed) : Prop where
  apart : tmpsApartB tf pf = true
  params : ∀ k (hk : k < tf.core.params.length), cellP pf.locs tf.core.params[k] = some (2 + k)
  rets : ∀ vs ∈ retL tf.core.body, ∀ k (hk : k < vs.length), cellP pf.locs vs[k] = some (2 + tf.core.params.length + k)
  runsFun : ∀ v ∈ runVals (Lift.blockAtoms tf.core.body), ∀ v' ∈ runVals (Lift.blockAtoms tf.core.body),
    ∀ c, cellP pf.locs v = some c → cellP pf.locs v' = some c → v = v'

variable {P : ℕ} {tf : TracedFn} {pf : Placed}

/-- **Temporaries apart, and the calling convention's cells**, from the head's checks and the two walks. -/
theorem apart_of (hl : pf.locs = t.locs) (hh : headOk T t tf.core.params (retAt tf.core.params) tf.rets = true)
    (ho : OpsFrom T P pf.fn.body 0 0) (hc : CoreFrom T I t (retAt tf.core.params) tf.core.body 0 0) :
    Facts tf pf := by
  have h0 := low_of hh
  unfold headOk at hh
  simp only [band_iff, off_shr] at hh
  obtain ⟨-, hself, hpar, hns⟩ := hh
  obtain ⟨pfree, pcell⟩ := fromW_ok _ _ (by decide) hpar
  have ho := ho 0
  unfold CoreFrom at hc
  rw [List.drop_zero] at ho hc
  rw [retAt_eq] at hc hself
  have hself : T.testBit (2 + tf.core.params.length + tf.rets) = false := hself
  refine ⟨?_, by rw [hl]; exact pcell, by rw [hl]; exact hc.rets, fun v hv v' hv' c h h' => ?_⟩
  swap
  · rw [hl] at h h'
    rw [(cellP_some h).1, (cellP_some h').1, ← hc.runs v hv c h, hc.runs v' hv' c h']
  have hfree : ∀ v ∈ Stmt.usesList tf.core.body ++ tf.core.params, Free T t v := fun v hv =>
    (List.mem_append.mp hv).elim (hc.uses v) (pfree v)
  have hcell : ∀ v ∈ Stmt.tmpsList tf.core.body, cellP t.locs v = some (cd t v) := fun v hv => by
    obtain ⟨h1, h2, h3, -⟩ := hc.tmp v hv
    exact cellP_of h1 rfl (fun e => by rw [e, h0.1] at h2; cases h2) h3
  have hset : ∀ c, (tmpCellSet t.locs (Stmt.tmpsList tf.core.body)).contains c = true ↔
    ∃ v ∈ Stmt.tmpsList tf.core.body, cd t v = c := by
    intro c
    rw [tmpCellSet_contains]
    exact ⟨fun ⟨v, hv, h⟩ => ⟨v, hv, (cellP_some h).2.1⟩, fun ⟨v, hv, h⟩ => ⟨v, hv, h ▸ hcell v hv⟩⟩
  have hT : ∀ c, (tmpCellSet t.locs (Stmt.tmpsList tf.core.body)).contains c = true → T.testBit c = true := by
    intro c h
    obtain ⟨v, hv, rfl⟩ := (hset c).mp h
    exact (hc.tmp v hv).2.1
  have hnT : ∀ c, T.testBit c = false → (tmpCellSet t.locs (Stmt.tmpsList tf.core.body)).contains c = false := by
    intro c h
    rw [← Bool.not_eq_true] at h ⊢
    exact fun h' => h (hT c h')
  unfold tmpsApartB
  simp only [nmapSeq_eq, hl]
  simp only [Bool.and_eq_true]
  refine ⟨?_, ⟨⟨⟨?_, distinct_of _ _ hc.nodup (fun _ _ => rfl)⟩, by rw [hnT _ hself]; rfl⟩, noShift0_locs hns⟩, ?_⟩
  · unfold freshOnce
    rw [natSeq_eq, idxNodup_of t.code _ _ hc.nodup (fun _ _ => Nat.zero_testBit _), Bool.true_and, List.all_eq_true]
    intro v hv
    rw [Bool.not_eq_true', ← Bool.not_eq_true]
    intro hb
    obtain ⟨u, hu, he⟩ := idx_of_mask hb
    obtain ⟨-, h2, h3, -⟩ := hc.tmp v hv
    have := hfree u hu
    unfold Free cd at this
    rw [he, Nat.and_two_pow_sub_one_of_lt_two_pow (n := 20) h3, h2] at this
    cases this
  · unfold apartWith
    simp only [Bool.and_eq_true, List.all_eq_true]
    refine ⟨⟨fun v hv => by rw [hl, hcell v hv]; rfl, fun v hv => ?_⟩, fun v hv => ?_⟩
    · split
      · next l e =>
        rw [hl] at e
        rw [locBase_eq e, hnT _ (hfree v hv)]
        rfl
      · rfl
    · rw [hl, hcell v hv]
      have h1 := (hc.tmp v hv).2.1
      have h2 := ho.cnt _ h1
      have h3 := cellCounts_get (tmpCellSet t.locs (Stmt.tmpsList tf.core.body)) (blockOps pf.fn.body 0) (cd t v)
      rw [h1, Nat.zero_testBit] at h2
      rw [(hset _).mpr ⟨v, hv, rfl⟩, ite_eq_left rfl] at h3
      simp only [Bool.toNat_true, Bool.toNat_false, Nat.zero_add] at h2
      rw [← h2] at h3
      cases hg : (cellCounts (tmpCellSet t.locs (Stmt.tmpsList tf.core.body)) (blockOps pf.fn.body 0)).get?
        (cd t v) with
      | none => rw [hg] at h3; cases h3
      | some n =>
        rw [hg] at h3
        change ((cellCounts _ _).get? (cd t v) == some 1) = true
        rw [hg, show n = 1 from h3]
        rfl
  · unfold tmpOpsB
    simp only [List.all_eq_true]
    intro o hm c hcm
    cases hs : (tmpCellSet t.locs (Stmt.tmpsList tf.core.body)).contains c with
    | false => rfl
    | true =>
      obtain ⟨p, rfl, hp, hP⟩ := (ho.ok o hm).tmp c hcm (hT c hs)
      have hf : (fpPtrs (blockOps pf.fn.body 0)).contains p = false := by
        rw [← Bool.not_eq_true]
        intro h
        rcases fpPtrs_mem p _ _ h with h | ⟨a, b, h⟩
        · cases h
        · rw [(ho.ok _ h).fp p a b rfl] at hP
          cases hP
      simp [hnT p hp, hf]

/-- `apart_of` for a placed function given as data. -/
theorem facts_of {b : List PStmt} {id n : ℕ} (hh : headOk T t tf.core.params (retAt tf.core.params) tf.rets = true)
    (ho : OpsFrom T P b 0 0) (hc : CoreFrom T I t (retAt tf.core.params) tf.core.body 0 0) :
      Facts tf ⟨⟨id, b, n⟩, t.locs⟩ :=
  apart_of rfl hh ho hc

/-- **What `apartB` says.** -/
theorem apartB_ok {b : List PStmt} {id n : ℕ} (h : apartB T P I t tf b = true) : Facts tf ⟨⟨id, b, n⟩, t.locs⟩ := by
  unfold apartB at h
  rw [band_iff, band_iff] at h
  have h0 := low_of h.1
  exact facts_of h.1 (ops_all h0 h.2.1) (core_all h0 (retAt_ne _) h.2.2)

end
end LeanVM.Compiler.Apart
