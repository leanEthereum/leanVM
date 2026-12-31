/-
  LeanVM.Compiler.Complete.ApartOps

  What the walk of a placed block (`Apart.opsW`) says of its instructions.
-/

module

public import LeanVM.Compiler.Complete.ApartN
public import LeanVM.Compiler.Complete.Tmps

/-!
# What the walk of a placed block says

`Runs w R`: a walk `w` that does not refuse hands on an `M'` with `R M M'`. `opsW_ok`: that of a placed block meets each
temporary's cell its instructions name once, and by a load into it at offset `0` through a cell that is no temporary's
(`Acc`).
-/

namespace LeanVM.Compiler.Apart

open LeanVM.Compiler.Kernel LeanVM.Core LeanVM.Compiler LeanVM.Compiler.Complete LeanVM.Semantics

@[expose] public section

theorem ife_ne {c : Bool} {x z : ℕ} (hz : z ≠ 0) (h : ife c x 0 = z) : c = true ∧ x = z := by
  cases c with
  | true => exact ⟨rfl, h⟩
  | false => exact absurd h.symm hz

theorem band_iff {a b : Bool} : band a b = true ↔ a = true ∧ b = true := by cases a <;> cases b <;> decide

theorem off_iff (x : ℕ) : off x = true ↔ x.testBit 0 = false := by
  unfold off
  rw [Nat.beq_eq]
  change x &&& 1 = 0 ↔ _
  rw [Nat.and_one_is_mod, Nat.testBit_zero]
  simp

theorem on_iff (x : ℕ) : on x = true ↔ x.testBit 0 = true := by
  unfold on
  rw [Nat.beq_eq]
  change x &&& 1 = 1 ↔ _
  rw [Nat.and_one_is_mod, Nat.testBit_zero]
  simp

theorem off_lor (a b : ℕ) : off (Nat.lor a b) = true ↔ off a = true ∧ off b = true := by
  simp only [off_iff]
  change (a ||| b).testBit 0 = false ↔ _
  rw [Nat.testBit_or, Bool.or_eq_false_iff]

theorem off_shr (T c : ℕ) : off (Nat.shiftRight T c) = true ↔ T.testBit c = false := by
  rw [off_iff]
  change (T >>> c).testBit 0 = false ↔ _
  rw [Nat.testBit_shiftRight, Nat.add_zero]

theorem on_shr (T c : ℕ) : on (Nat.shiftRight T c) = true ↔ T.testBit c = true := by
  rw [on_iff]
  change (T >>> c).testBit 0 = true ↔ _
  rw [Nat.testBit_shiftRight, Nat.add_zero]

theorem off_orL {α : Type} (f : α → ℕ) : ∀ l : List α, off (orL f l) = true ↔ ∀ a ∈ l, off (f a) = true
  | [] => ⟨fun _ _ h => absurd h List.not_mem_nil, fun _ => (off_iff 0).mpr (Nat.zero_testBit 0)⟩
  | a :: l => by
      change off (Nat.lor (f a) (orL f l)) = true ↔ _
      rw [off_lor, off_orL f l, List.forall_mem_cons]

theorem off_cells (T : ℕ) (l : List Cell) : off (cells T l) = true ↔ ∀ c ∈ l, T.testBit c = false := by
  unfold cells
  rw [off_orL]
  simp only [off_shr]

/-- The `n` bits from `c` on are `0`. -/
theorem low_shr {T c n : ℕ} (h : Nat.beq (Nat.mod (Nat.shiftRight T c) (Nat.shiftLeft 1 n)) 0 = true) {k : ℕ}
    (hk : k < n) :
    T.testBit (c + k) = false := by
  rw [Nat.beq_eq] at h
  change T >>> c % 1 <<< n = 0 at h
  rw [Nat.shiftLeft_eq, Nat.one_mul] at h
  have := congrArg (Nat.testBit · k) h
  simpa [Nat.testBit_mod_two_pow, hk, Nat.testBit_shiftRight] using this

theorem low_two {T c d n m : ℕ} (hm : m = 2 ^ n - 1)
    (h : Nat.beq (Nat.land (Nat.lor (Nat.shiftRight T c) (Nat.shiftRight T d)) m) 0 = true) {k : ℕ} (hk : k < n) :
    T.testBit (c + k) = false ∧ T.testBit (d + k) = false := by
  subst hm
  rw [Nat.beq_eq] at h
  change (T >>> c ||| T >>> d) &&& (2 ^ n - 1) = 0 at h
  have := congrArg (Nat.testBit · k) h
  simpa [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow_sub_one, hk, Nat.testBit_shiftRight] using this

theorem meet_ne {c M z : ℕ} {k : ℕ → ℕ} (hz : z ≠ 0) (h : meet c M k = z) :
    M.testBit c = false ∧ k (M ||| 1 <<< c) = z := by
  unfold meet at h
  obtain ⟨h1, h2⟩ := ife_ne hz h
  rw [natSeqK_eq] at h2
  exact ⟨(off_shr M c).mp h1, h2⟩

theorem testBit_meet (M c d : ℕ) : (M ||| 1 <<< c).testBit d = (M.testBit d || decide (d = c)) := by
  rw [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
  congr 1
  exact decide_eq_decide.mpr eq_comm

/-- **A walk that does not refuse hands on an `M'` with `R M M'`.** -/
def Runs (w : W) (R : ℕ → ℕ → Prop) : Prop :=
  ∀ (M : ℕ) (k : ℕ → ℕ) (z : ℕ), z ≠ 0 → w M k = z → ∃ M', R M M' ∧ k M' = z

theorem Runs.goes {w : W} {R : ℕ → ℕ → Prop} (h : Runs w R) {M M' : ℕ} (hg : goes w M M' = true) : R M M' := by
  obtain ⟨N, hR, hN⟩ := h M Nat.succ _ (Nat.succ_ne_zero M') (Nat.eq_of_beq_eq_true hg)
  rwa [← Nat.succ.inj hN]

/-! ## Instructions -/

/-- An instruction names a cell of `T` only as the target of a load at offset `0` through a cell not in `T`. -/
def OpOk (T : ℕ) (o : LOp) : Prop :=
  ∀ c ∈ opCells o, T.testBit c = true → ∃ p, o = .deref p 0 c ∧ T.testBit p = false

/-- **What the instructions `ops` do to the cells of `T` met**: `M'` has those of `M` and those `ops` name, each once.
-/
structure Acc (T : ℕ) (ops : List LOp) (M M' : ℕ) : Prop where
  ok : ∀ o ∈ ops, OpOk T o
  cnt : ∀ c, T.testBit c = true → (M'.testBit c).toNat = (M.testBit c).toNat + (ops.flatMap opCells).count c

variable {T : ℕ}

theorem Acc.append {a b : List LOp} {M M' M'' : ℕ} (h : Acc T a M M') (h' : Acc T b M' M'') :
    Acc T (a ++ b) M M'' where
  ok o ho := (List.mem_append.mp ho).elim (h.ok o) (h'.ok o)
  cnt c hc := by rw [h'.cnt c hc, h.cnt c hc, List.flatMap_append, List.count_append, Nat.add_assoc]

/-- Instructions that name no cell of `T` meet none. -/
theorem Acc.quiet {ops : List LOp} (h : ∀ o ∈ ops, ∀ c ∈ opCells o, T.testBit c = false) (M : ℕ) : Acc T ops M M where
  ok o ho := fun c hc ht => absurd (h o ho c hc) (by simp [ht])
  cnt c hc := by
    rw [List.count_eq_zero_of_not_mem, Nat.add_zero]
    intro hm
    obtain ⟨o, ho, hco⟩ := List.mem_flatMap.mp hm
    exact absurd (h o ho c hco) (by simp [hc])

theorem runs_quiet {w : W} {ops : List LOp}
    (h : ∀ M k z, z ≠ 0 → w M k = z → (∀ o ∈ ops, ∀ c ∈ opCells o, T.testBit c = false) ∧ k M = z) :
    Runs w (Acc T ops) :=
  fun M k z hz hw => ⟨M, Acc.quiet (h M k z hz hw).1 M, (h M k z hz hw).2⟩

/-- The walk of one instruction. -/
theorem opW_ok (o : LOp) : Runs (fun M k => opW T o M k) (Acc T [o]) := by
  intro M k z hz h
  cases o with
  | setNextFrame c a b d => exact ⟨M, .quiet (List.forall_mem_singleton.mpr (by simp [opCells])) M, h⟩
  | deref p j d =>
    change ife _ _ _ = z at h
    cases hc : off (Nat.lor (Nat.shiftRight T p) (Nat.shiftRight T d)) with
    | true =>
      rw [hc] at h
      rw [off_lor, off_shr, off_shr] at hc
      exact ⟨M, .quiet (List.forall_mem_singleton.mpr (by simp [opCells, hc])) M, h⟩
    | false =>
      rw [hc] at h
      obtain ⟨h1, h2⟩ := ife_ne hz h
      obtain ⟨h3, h4⟩ := meet_ne hz h2
      simp only [band_iff, Nat.beq_eq, off_shr] at h1
      obtain ⟨rfl, hp⟩ := h1
      refine ⟨_, ⟨?_, fun c hc => ?_⟩, h4⟩
      · simp only [List.forall_mem_singleton]
        intro c hc ht
        simp only [opCells, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · rw [hp] at ht; cases ht
        · exact ⟨p, rfl, hp⟩
      · have hcp : p ≠ c := fun e => by rw [e, hc] at hp; cases hp
        rw [testBit_meet]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, opCells, List.count_cons, List.count_nil,
          beq_iff_eq,
          hcp, ite_false]
        by_cases e : c = d
        · subst e; simp [h3]
        · simp [e, Ne.symm e]
  | keccak m0 m1 m2 m3 tail b8 cap out x0 x1 f =>
    obtain ⟨h1, h2⟩ := ife_ne hz h
    simp only [band_iff, off_lor, off_shr] at h1
    obtain ⟨⟨⟨⟨a0, a1⟩, a2, a3⟩, a4⟩, hr, hx, ho⟩ := h1
    refine ⟨M, .quiet (List.forall_mem_singleton.mpr fun c hc => ?_) M, h2⟩
    simp only [opCells, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_range] at hc
    rcases hc with
      ((((((rfl | rfl | rfl | rfl | rfl) | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩)
    · exact a0
    · exact a1
    · exact a2
    · exact a3
    · exact a4
    · exact (low_two (n := 4) (by decide) hr hk).1
    · exact (low_two (n := 4) (by decide) hr hk).2
    · exact (low_two (n := 2) (by decide) hx hk).1
    · exact (low_two (n := 2) (by decide) hx hk).2
    · exact low_shr ho hk
  | _ =>
    obtain ⟨h1, h2⟩ := ife_ne hz h
    simp only [off_lor, off_shr] at h1
    exact ⟨M, .quiet (List.forall_mem_singleton.mpr (by simp [opCells, h1])) M, h2⟩

theorem five_iff (a b c d e : ℕ) : five T a b c d e = true ↔
    ((T.testBit a = false ∧ T.testBit b = false) ∧ (T.testBit c = false ∧ T.testBit d = false) ∧
      T.testBit e = false) := by
  unfold five
  simp only [off_lor, off_shr]

/-- Loads and stores between `nfp` and the cells `l`. -/
theorem quiet_args {nfp : Cell} {l : List Cell} (hn : T.testBit nfp = false) (hl : ∀ c ∈ l, T.testBit c = false)
    (g : ℕ → ℕ) :
    ∀ o ∈ l.zipIdx.map (fun x => LOp.deref nfp (g x.2) x.1), ∀ c ∈ opCells o, T.testBit c = false := by
  intro o ho
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ho
  simp [opCells, hn, hl x.1 (List.fst_mem_of_mem_zipIdx hx)]

theorem quiet_rets {nfp : Cell} {l : List Cell} (n : ℕ) (hn : T.testBit nfp = false)
    (hl : ∀ c ∈ l, T.testBit c = false) :
    ∀ o ∈ callRets nfp n l, ∀ c ∈ opCells o, T.testBit c = false := quiet_args hn hl (fun i => argBase + n + i)

/-- A callee's frame stored (`callStores`): beside the cells the statement names, the cell `selfFp`. -/
theorem quiet_stores (hlow : ∀ c < argBase, T.testBit c = false) {nfp back : Cell} {args : List Cell}
    (hn : T.testBit nfp = false) (hb : T.testBit back = false) (ha : ∀ c ∈ args, T.testBit c = false) :
    ∀ o ∈ callStores nfp back args, ∀ c ∈ opCells o, T.testBit c = false := by
  have hs : T.testBit selfFp = false := hlow _ (by decide)
  unfold callStores
  exact List.forall_mem_append.mpr ⟨quiet_args hn ha (fun i => argBase + i),
    List.forall_mem_cons.mpr ⟨by simp [opCells, hn], List.forall_mem_cons.mpr ⟨by simp [opCells, hn, hs],
      List.forall_mem_singleton.mpr (by simp [opCells, hn, hb])⟩⟩⟩

theorem call_ok (hlow : ∀ c < argBase, T.testBit c = false) (c : CallSite) (hs : List LHint) (pos : ℕ) :
    Runs (wCall T hs c) (Acc T (stmtOps (.call hs c) pos)) := by
  obtain ⟨callee, nfp, entry, oc, back, args, rets, loop⟩ := c
  refine runs_quiet fun M k z hz h => ?_
  obtain ⟨h2, h3⟩ := ife_ne hz h
  simp only [off_lor, off_shr, off_cells] at h2
  obtain ⟨⟨hn, he, ho⟩, hb, ha, hr⟩ := h2
  refine ⟨?_, h3⟩
  simp only [stmtOps, callPre, List.forall_mem_append, List.forall_mem_singleton, List.forall_mem_cons]
  exact ⟨⟨⟨⟨by simp [opCells, he], by simp [opCells, hb]⟩, quiet_stores hlow hn hb ha⟩,
    by simp [opCells, he, ho, hn]⟩, quiet_rets _ hn hr⟩

theorem disp_ok (hlow : ∀ c < argBase, T.testBit c = false) (hs : List LHint) (cs : List FnId)
    (nfp back x entry one : Cell) (first : ℕ) (args rets : List Cell) (pos : ℕ) :
    Runs (wDisp T hs cs nfp back x entry one first args rets)
      (Acc T (stmtOps (.dispatch hs cs nfp back x entry one first args rets) pos)) := by
  refine runs_quiet fun M k z hz h => ?_
  obtain ⟨h2, h3⟩ := ife_ne hz h
  simp only [band_iff, five_iff, off_lor, off_cells] at h2
  obtain ⟨⟨⟨hn, hb⟩, ⟨hx, he⟩, ho⟩, ha, hr⟩ := h2
  refine ⟨?_, h3⟩
  simp only [stmtOps, dispatchPre, List.forall_mem_append, List.forall_mem_singleton]
  exact ⟨⟨⟨⟨by simp [opCells, hb], quiet_stores hlow hn hb ha⟩, by simp [opCells, hx, he]⟩,
    by simp [opCells, ho, he, hn]⟩, quiet_rets _ hn hr⟩

theorem runs_cons {α β : Type} (x : α) (y : β) {a b : W} {o o' : List LOp} (ha : Runs a (Acc T o))
    (hb : Runs b (Acc T o')) :
    Runs (wCons x y a b) (Acc T (o ++ o')) := by
  intro M k z hz h
  obtain ⟨M', hM, h'⟩ := ha M _ z hz h
  obtain ⟨M'', hM', h''⟩ := hb M' k z hz h'
  exact ⟨M'', hM.append hM', h''⟩

theorem runs_nil : Runs wNil (Acc T []) := fun M _ _ _ h => ⟨M, .quiet (by simp) M, h⟩

/-! ## Statements

Beside the cells a statement carries, its instructions name cells below `argBase`: a loop helper's closing call and a
`return` the header's, a jump that stays in the frame and a callee's stored frame the cell `selfFp`. `hlow`: none is a
temporary's. -/

theorem next_ok (hlow : ∀ c < argBase, T.testBit c = false) (hs : List LHint) (callee : FnId)
    (nfp entry oc one : Cell) (args : List Cell) (ks : List (ℕ × ℕ × ℕ × ℕ)) (pos : ℕ) :
    Runs (wNext T hs callee nfp entry oc one args ks)
      (Acc T (stmtOps (.loopNext hs callee nfp entry oc one args ks) pos)) := by
  have h0 : T.testBit 0 = false := hlow 0 (by decide)
  have h1 : T.testBit 1 = false := hlow 1 (by decide)
  refine runs_quiet fun M k z hz h => ?_
  obtain ⟨h2, h3⟩ := ife_ne hz h
  simp only [off_lor, off_shr, off_cells] at h2
  obtain ⟨⟨⟨hn, he⟩, ho, h4⟩, ha⟩ := h2
  refine ⟨?_, h3⟩
  simp only [stmtOps, loopPre, List.forall_mem_append, List.forall_mem_singleton, List.forall_mem_cons]
  refine ⟨⟨⟨by simp [opCells, he], fun o ho => ?_⟩, by simp [opCells, hn, h4], by simp [opCells, h1, h4],
    by simp [opCells, h0, h4]⟩, by simp [opCells, he, ho, hn]⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ho
  unfold nextArg
  split
  · simp [opCells]
  · simp [opCells, h4, ha x.1 (List.fst_mem_of_mem_zipIdx hx)]

mutual
theorem stmtW_ok (hlow : ∀ c < argBase, T.testBit c = false) :
    ∀ (s : PStmt) (pos : ℕ), Runs (stmtW T s) (Acc T (stmtOps s pos))
  | .op _ o, _ => opW_ok o
  | .ite hs c bd z els ed one n, pos => by
      intro M k y hy h
      change ife _ (opsW T z M _) 0 = y at h
      obtain ⟨h2, h3⟩ := ife_ne hy h
      simp only [off_lor, off_shr] at h2
      obtain ⟨hc, hb⟩ := h2
      have hs : T.testBit selfFp = false := hlow _ (by decide)
      obtain ⟨M', hM, h4⟩ := opsW_ok hlow z (pos + 2) M _ y hy h3
      simp only [stmtOps]
      have a1 : Acc T [LOp.set bd (.local (elseAt pos z els)), LOp.jump c bd selfFp] M M := .quiet (by
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨by simp [opCells, hb], by simp [opCells, hc, hb, hs]⟩) M
      cases els with
      | false => exact ⟨M', by simpa using a1.append hM, h4⟩
      | true =>
        change ife _ (opsW T n M' k) 0 = y at h4
        obtain ⟨h5, h6⟩ := ife_ne hy h4
        simp only [off_lor, off_shr] at h5
        obtain ⟨M'', hM', h7⟩ := opsW_ok hlow n (elseAt pos z true) M' _ y hy h6
        refine ⟨M'', (a1.append hM).append (Acc.append (.quiet ?_ M') hM'), h7⟩
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨by simp [opCells, h5], by simp [opCells, h5, hs]⟩
  | .chain hs join x entry one fs sts, pos => by
      intro M k y hy h
      change ife _ (stagesW T sts M k) 0 = y at h
      obtain ⟨h2, h3⟩ := ife_ne hy h
      simp only [off_lor, off_shr] at h2
      obtain ⟨⟨hj, hx⟩, he, ho⟩ := h2
      have hs : T.testBit selfFp = false := hlow _ (by decide)
      obtain ⟨M', hM, h4⟩ := stagesW_ok hlow sts (pos + 3) M _ y hy h3
      refine ⟨M', Acc.append (.quiet ?_ M) hM, h4⟩
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨by simp [opCells, hj], by simp [opCells, hx, he], by simp [opCells, ho, he, hs]⟩
  | .call hs c, pos => call_ok hlow c hs pos
  | .loopNext hs c n e oc one a ks, pos => next_ok hlow hs c n e oc one a ks pos
  | .dispatch hs cs n b x e one f a r, pos => disp_ok hlow hs cs n b x e one f a r pos
  | .ret _ one, _ => runs_quiet fun M k z hz h => by
      obtain ⟨h2, h3⟩ := ife_ne hz h
      rw [off_shr] at h2
      refine ⟨?_, h3⟩
      simp only [stmtOps, List.forall_mem_singleton]
      simp [opCells, hlow 0 (by decide), hlow 1 (by decide), h2]
  | .halt _ one dest, _ => runs_quiet fun M k z hz h => by
      obtain ⟨h2, h3⟩ := ife_ne hz h
      simp only [off_lor, off_shr] at h2
      refine ⟨?_, h3⟩
      simp only [stmtOps, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨by simp [opCells, h2], by simp [opCells, h2]⟩

/-- **The walk of a placed block.** -/
theorem opsW_ok (hlow : ∀ c < argBase, T.testBit c = false) :
    ∀ (b : List PStmt) (pos : ℕ), Runs (opsW T b) (Acc T (blockOps b pos))
  | [], _ => runs_nil
  | s :: ss, pos => by
      rw [blockOps]
      exact (runs_cons s ss (stmtW_ok hlow s pos) (opsW_ok hlow ss _) : Runs (wCons s ss (stmtW T s) (opsW T ss)) _)

theorem armsW_ok (hlow : ∀ c < argBase, T.testBit c = false) :
    ∀ (as : List (List PStmt)) (pos : ℕ), Runs (armsW T as) (Acc T (armsOps as pos))
  | [], _ => runs_nil
  | a :: as, pos => by
      rw [armsOps]
      exact (runs_cons a as (opsW_ok hlow a pos) (armsW_ok hlow as _) : Runs (wCons a as (opsW T a) (armsW T as)) _)

theorem stagesW_ok (hlow : ∀ c < argBase, T.testBit c = false) :
    ∀ (ss : List (List (List PStmt))) (pos : ℕ), Runs (stagesW T ss) (Acc T (stagesOps ss pos))
  | [], _ => runs_nil
  | s :: ss, pos => by
      rw [stagesOps]
      exact (runs_cons s ss (armsW_ok hlow s pos) (stagesW_ok hlow ss _) :
        Runs (wCons s ss (armsW T s) (stagesW T ss)) _)
end

end
end LeanVM.Compiler.Apart
