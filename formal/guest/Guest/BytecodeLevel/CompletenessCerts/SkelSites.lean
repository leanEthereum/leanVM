/-
  Guest.BytecodeLevel.CompletenessCerts.SkelSites

  The call sites along the completeness skeleton's walk are apart: each call's callee frame
  pointer cell, and a dispatch's target cell, is one no call before it on the path set up.
-/

module

public import Guest.BytecodeLevel.CompletenessCerts.SkelWalk
public import Guest.BytecodeLevel.Frame

/-!
# Sites apart

The walk keeps the cells the calls on the path set up in a bit set (`SkSt.uq`): a call's step
checks its site's callee frame pointer cell (and a dispatch's target cell) is not in it, then adds
it; a branch's arms start from the set at the branch, and the walk goes on after them with their
union (`closePicked_uq`). By induction on the statement tree (`apS`, `apL`, `apA`), the calls of a
path that falls through a block keep their sites apart (`Apart`) and set up in the set (`InUq`);
`sitesApart_of`: the sites of a body's path are apart (`SitesApart`).
-/

namespace LeanVM.Guest.BytecodeLevel.CompletenessCerts

open LeanVM.Parameters LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Exec LeanVM.Guest.Memory

@[expose] public section

/-! ## Bit sets -/

theorem bitK_testBit (x k : ℕ) : bitK x k = x.testBit k := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  show Nat.beq (Nat.land (x >>> k) 1) 1 = _
  rw [show Nat.land (x >>> k) 1 = (x >>> k) &&& 1 from rfl, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  cases h : Nat.beq (x / 2 ^ k % 2) 1
  · simp only [Bool.false_eq, decide_eq_false_iff_not]
    exact fun h' ↦ by rw [h', Nat.beq_refl] at h; cases h
  · exact (decide_eq_true (Nat.eq_of_beq_eq_true h)).symm

theorem bitK_lor (a b s : ℕ) : bitK (a ||| b) s = (bitK a s || bitK b s) := by
  rw [bitK_testBit, bitK_testBit, bitK_testBit, Nat.testBit_or]

/-- Every bit of `u` is one of `v`'s. -/
def Sub (u v : ℕ) : Prop := ∀ s, bitK u s = true → bitK v s = true

theorem Sub.refl (u : ℕ) : Sub u u := fun _ h ↦ h

theorem Sub.trans {u v w : ℕ} (h1 : Sub u v) (h2 : Sub v w) : Sub u w := fun s h ↦ h2 s (h1 s h)

theorem sub_lor_l (a b : ℕ) : Sub a (a ||| b) := fun s h ↦ by rw [bitK_lor, h]; rfl

theorem sub_lor_r (a b : ℕ) : Sub b (a ||| b) := fun s h ↦ by rw [bitK_lor, h, Bool.or_true]

theorem sub_setK (u n : ℕ) : Sub u (setK u n) := fun s h ↦ by rw [bitK_setK, h]; rfl

theorem bitK_setK_self (u n : ℕ) : bitK (setK u n) n = true := by rw [bitK_setK]; simp

/-! ## Sites apart -/

section Apart

variable {j : ℕ}

/-- **The sites of the calls `cs` are apart** (`SitesApart` on a path's calls). -/
def Apart (j : ℕ) (cs : List Call) : Prop :=
  ∀ (i i' : ℕ) (c c' : Call) (s s' : Site), i ≠ i' → cs[i]? = some c → cs[i']? = some c' → siteOf j c = some s →
    siteOf j c' = some s' → s.q ≠ s'.q ∧ (s.tgt ≠ 0 → s.tgt ≠ s'.tgt ∧ s.tgt ≠ s'.q)

/-- **The sites of the calls `cs` are set up in `u`**: their callee frame pointer cells, and their
dispatch targets. -/
def InUq (j : ℕ) (cs : List Call) (u : ℕ) : Prop :=
  ∀ c ∈ cs, ∀ s, siteOf j c = some s → bitK u s.q = true ∧ (s.tgt ≠ 0 → bitK u s.tgt = true)

theorem Apart.nil : Apart j [] := fun _ _ _ _ _ _ _ h ↦ by simp at h

theorem InUq.nil (u : ℕ) : InUq j [] u := fun _ h ↦ absurd h List.not_mem_nil

theorem InUq.mono {cs : List Call} {u v : ℕ} (h : InUq j cs u) (hs : Sub u v) : InUq j cs v :=
  fun c hc s hs' ↦ ⟨hs _ (h c hc s hs').1, fun ht ↦ hs _ ((h c hc s hs').2 ht)⟩

theorem getElem?_snoc {α : Type} {cs : List α} {c x : α} {i : ℕ} (h : (cs ++ [c])[i]? = some x) :
    (i < cs.length ∧ cs[i]? = some x) ∨ (i = cs.length ∧ x = c) := by
  rcases Nat.lt_or_ge i cs.length with hi | hi
  · exact .inl ⟨hi, by rwa [List.getElem?_append_left hi] at h⟩
  · rw [List.getElem?_append_right hi] at h
    have h0 : i - cs.length = 0 := by
      by_contra hne
      rw [List.getElem?_eq_none (by simp; omega)] at h
      cases h
    rw [h0] at h
    exact .inr ⟨by omega, by simpa using h.symm⟩

/-- A call without a site keeps the sites apart. -/
theorem Apart.snoc_none {cs : List Call} {c : Call} (h : Apart j cs) (hs : siteOf j c = none) : Apart j (cs ++ [c]) := by
  intro i i' c1 c2 s1 s2 hne h1 h2 hs1 hs2
  rcases getElem?_snoc h1 with ⟨-, h1⟩ | ⟨-, rfl⟩
  · rcases getElem?_snoc h2 with ⟨-, h2⟩ | ⟨-, rfl⟩
    · exact h i i' c1 c2 s1 s2 hne h1 h2 hs1 hs2
    · rw [hs] at hs2; cases hs2
  · rw [hs] at hs1; cases hs1

theorem ne_of_bitK {u a b : ℕ} (ha : bitK u a = true) (hb : bitK u b = false) : a ≠ b := fun e ↦ by
  rw [e, hb] at ha; cases ha

/-- **A call whose site's cells are not set up** keeps the sites apart. -/
theorem Apart.snoc {cs : List Call} {c : Call} {s : Site} {u : ℕ} (h : Apart j cs) (hu : InUq j cs u)
    (hs : siteOf j c = some s) (hq : bitK u s.q = false) (ht : s.tgt ≠ 0 → bitK u s.tgt = false) :
    Apart j (cs ++ [c]) := by
  have old : ∀ i c1 s1, cs[i]? = some c1 → siteOf j c1 = some s1 →
      (s1.q ≠ s.q ∧ (s1.tgt ≠ 0 → s1.tgt ≠ s.tgt ∧ s1.tgt ≠ s.q)) ∧
      (s.q ≠ s1.q ∧ (s.tgt ≠ 0 → s.tgt ≠ s1.tgt ∧ s.tgt ≠ s1.q)) := fun i c1 s1 hc hs1 ↦ by
    obtain ⟨h1, h2⟩ := hu c1 (List.mem_of_getElem? hc) s1 hs1
    refine ⟨⟨ne_of_bitK h1 hq, fun h0 ↦ ⟨fun e ↦ ?_, ne_of_bitK (h2 h0) hq⟩⟩,
      ⟨(ne_of_bitK h1 hq).symm, fun h0 ↦ ⟨fun e ↦ ?_, (ne_of_bitK h1 (ht h0)).symm⟩⟩⟩
    · exact ne_of_bitK (h2 h0) (ht (e ▸ h0)) e
    · exact ne_of_bitK (h2 (e ▸ h0)) (ht h0) e.symm
  intro i i' c1 c2 s1 s2 hne h1 h2 hs1 hs2
  rcases getElem?_snoc h1 with ⟨-, g1⟩ | ⟨rfl, rfl⟩ <;> rcases getElem?_snoc h2 with ⟨-, g2⟩ | ⟨rfl, rfl⟩
  · exact h i i' c1 c2 s1 s2 hne g1 g2 hs1 hs2
  · rw [hs] at hs2; cases hs2; exact (old i c1 s1 g1 hs1).1
  · rw [hs] at hs1; cases hs1; exact (old i' c2 s2 g2 hs2).2
  · exact absurd rfl hne

/-- The calls `cs` and a call whose site's cells are set up in `v`, set up in `v`. -/
theorem InUq.snoc {cs : List Call} {c : Call} {u v : ℕ} (h : InUq j cs u) (huv : Sub u v)
    (hc : ∀ s, siteOf j c = some s → bitK v s.q = true ∧ (s.tgt ≠ 0 → bitK v s.tgt = true)) : InUq j (cs ++ [c]) v :=
  fun c1 h1 s hs ↦ by
    rcases List.mem_append.mp h1 with h1 | h1
    · exact (h.mono huv) c1 h1 s hs
    · rw [List.mem_singleton.mp h1] at hs; exact hc s hs

end Apart


/-! ## The arms' bit sets -/

section Arms

variable {X : SX}

theorem closeArm_uq {st st' : SkSt} {P : Pend} {ps : List Pend} (h : closeArm X st P ps = some st') :
    (P.left = 0 ∧ st'.uq = P.um ||| st.uq) ∨
      (P.left ≠ 0 ∧ st'.uq = P.u0 ∧ ∃ P', st'.stk = P' :: ps ∧ P'.um = P.um ||| st.uq ∧ P'.u0 = P.u0 ∧
        P'.left = P.left - 1) := by
  obtain ⟨_, _, _, _, _, _, _, hc⟩ := closeArmB_spec (closeArm_spec h)
  rcases hc with ⟨hl, -, rfl⟩ | ⟨hl, -, -, rfl⟩ | ⟨hl, -, -, -, -, rfl⟩
  · exact .inl ⟨hl, rfl⟩
  · exact .inl ⟨hl, rfl⟩
  · exact .inr ⟨hl, rfl, _, rfl, rfl, rfl, rfl⟩

/-- The arms after the taken one: the set after the branch holds the union of the arms closed. -/
theorem tail_uq : ∀ (bs : List (List Stmt)) {t a : ℕ} {N st' : SkSt}, SkA X t a N bs st' →
    ∀ {P : Pend} {ps : List Pend}, N.stk = P :: ps → P.left + 1 = bs.length → Sub P.um st'.uq
  | [], _, _, _, _, _, _, _, _, hl => by simp at hl
  | b :: bs, _, _, N, st', h, P, ps, hs, hl => by
    cases h with
    | cons hL hZ _ hN hrest =>
    rw [stkL hL, hs] at hZ
    obtain ⟨rfl, rfl⟩ := List.cons.inj hZ
    rcases closeArm_uq hN with ⟨hl0, hu⟩ | ⟨hl0, -, P', hs', hum, -, hl'⟩
    · obtain rfl : bs = [] := List.eq_nil_of_length_eq_zero (by simp at hl; omega)
      cases hrest
      rw [hu]
      exact sub_lor_l _ _
    · have := tail_uq bs hrest hs' (by simp at hl; omega)
      rw [hum] at this
      exact (sub_lor_l _ _).trans this

/-- **The taken arm's set is in the set after the branch.** -/
theorem closePicked_uq {Z N st' : SkSt} {P : Pend} {ps : List Pend} {t a : ℕ} {bs : List (List Stmt)}
    (hN : closeArm X Z P ps = some N) (hrest : SkA X t a N bs st') (hl : P.left = bs.length) : Sub Z.uq st'.uq := by
  rcases closeArm_uq hN with ⟨hl0, hu⟩ | ⟨hl0, -, P', hs', hum, -, hl'⟩
  · obtain rfl : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    cases hrest
    rw [hu]
    exact sub_lor_r _ _
  · have := tail_uq bs hrest hs' (by omega)
    rw [hum] at this
    exact (sub_lor_r _ _).trans this

end Arms

/-! ## Along the walk -/

section Walk

variable {X : SX} {j : ℕ} {σ : Val}

theorem calls_append (a b : List Ev) : calls (a ++ b) = calls a ++ calls b := by
  simp [calls, List.filterMap_append]

theorem siteOf_eq (hP : X.P = plumbOf j) (c : Call) : siteOf j c = siteS X c.args c.rets := by
  unfold siteS siteOf; rw [hP]

variable (X) in
/-- **What a statement's walk keeps** (`apS`): the calls of a path falling through it, after `cs`,
keep their sites apart and set up. -/
def ApSc (j : ℕ) (σ : Val) (s : Stmt) : Prop :=
  ∀ {c : Local.Ctx} {p : ℕ} {st st' : SkSt}, SkS X c p st s st' → Stmt.noRet s = true → ∀ {es' : List Ev},
    walk1 σ s = .fall es' → ∀ {cs : List Call}, Apart j cs → InUq j cs st.uq →
    Apart j (cs ++ calls es') ∧ InUq j (cs ++ calls es') st'.uq

variable (X) in
/-- **What a block's walk keeps** (`apL`). -/
def ApLc (j : ℕ) (σ : Val) (ss : List Stmt) : Prop :=
  ∀ {c : Local.Ctx} {p : ℕ} {st st' : SkSt}, SkL X c p st ss st' → Stmt.noRetList ss = true → ∀ {es' : List Ev},
    walk σ ss = .fall es' → ∀ {cs : List Call}, Apart j cs → InUq j cs st.uq →
    Apart j (cs ++ calls es') ∧ InUq j (cs ++ calls es') st'.uq

variable (X) in
/-- **What the walk of a branch's arms keeps** (`apA`), the path taking the arm `r` from the current. -/
def ApAc (j : ℕ) (σ : Val) (bs : List (List Stmt)) : Prop :=
  ∀ {t a : ℕ} {st st' : SkSt}, SkA X t a st bs st' → ∀ {P : Pend} {ps : List Pend} {r : ℕ}, st.stk = P :: ps →
    st.uq = P.u0 → P.left + 1 = bs.length → r < bs.length → Stmt.noRetArms bs = true → ∀ {es' : List Ev},
    walk σ (bs.getD r []) = .fall es' → ∀ {cs : List Call}, Apart j cs → InUq j cs st.uq →
    Apart j (cs ++ calls es') ∧ InUq j (cs ++ calls es') st'.uq

theorem apL_nil : ApLc X j σ [] := by
  intro c p st st' h _ es' hw cs ha hu
  cases h
  rw [walk] at hw
  cases hw
  simpa [calls] using ⟨ha, hu⟩

theorem apL_cons {s : Stmt} {ss : List Stmt} (hs : ApSc X j σ s) (hss : ApLc X j σ ss) : ApLc X j σ (s :: ss) := by
  intro c p st st' h hnr es' hw cs ha hu
  cases h with
  | cons h1 h2 =>
  simp only [Stmt.noRetList, Bool.and_eq_true] at hnr
  rw [walk] at hw
  obtain ⟨e1, he1⟩ : ∃ e1, walk1 σ s = .fall e1 := by
    rcases walk1_fall s hnr.1 with ⟨e1, he⟩ | he
    · exact ⟨e1, he⟩
    · rw [he] at hw; cases hw
  rw [he1] at hw
  obtain ⟨e2, he2, rfl⟩ : ∃ e2, walk σ ss = .fall e2 ∧ es' = e1 ++ e2 := by
    rcases walk_fall ss hnr.2 with ⟨e2, he⟩ | he
    · rw [he] at hw; exact ⟨e2, he, by simpa [Out.seq, Out.pre] using hw.symm⟩
    · rw [he] at hw; cases hw
  obtain ⟨ha1, hu1⟩ := hs h1 hnr.1 he1 ha hu
  rw [calls_append, ← List.append_assoc]
  exact hss h2 hnr.2 he2 ha1 hu1

theorem apS_atom {a : Core.Atom} : ApSc X j σ (.atom a) := by
  intro c p st st' h _ es' hw cs ha hu
  cases h with
  | atom h =>
    rw [walk1] at hw
    cases hw
    obtain ⟨-, rfl⟩ := atomStep_spec h
    rw [show calls [Ev.atom a] = [] from rfl, List.append_nil]
    exact ⟨ha, hu⟩
  | ctl hl _ => simp [LeafCtl] at hl

/-- A conditional call's frame, set up whether taken or not. -/
theorem calls_callIf (cv : V) (g : FnId) (args : List V) : ∃ b,
    calls [Ev.inK cv, if σ cv = 0 then Ev.skip g args else Ev.call g args []] = [⟨g, args, [], b⟩] := by
  split
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

theorem apS_ctl (hP : X.P = plumbOf j) {s : Stmt} (hs : LeafCtl s) : ApSc X j σ s := by
  intro c p st st' h hnr es' hw cs ha hu
  cases h with
  | atom h => simp [LeafCtl] at hs
  | ite h _ => simp [LeafCtl] at hs
  | match_ h _ => simp [LeafCtl] at hs
  | ctl _ h =>
  have hk := (ctlStep_spec h).2
  cases s with
  | call g args rets =>
    rw [walk1] at hw
    cases hw
    obtain ⟨x, r, c, -, -, -, hq, -, -, -, -, hsite, -, -, rfl⟩ := call_spec hk
    obtain ⟨s0, hs0, hsq, -, hst⟩ := siteOkS_spec hP hsite ⟨g, args, rets, true⟩ rfl rfl
    refine ⟨Apart.snoc ha hu hs0 (by rw [hsq]; exact hq) (fun h0 ↦ absurd hst h0), InUq.snoc hu (sub_setK _ _) ?_⟩
    intro s1 hs1
    rw [hs0] at hs1
    cases hs1
    exact ⟨by rw [hsq]; exact bitK_setK_self _ _, fun h0 ↦ absurd hst h0⟩
  | dispatch v gs args rets =>
    rw [walk1] at hw
    obtain ⟨g, -, hpk⟩ := pick_some gs 0 (by rw [hw]; nofun)
    rw [hpk] at hw
    cases hw
    obtain ⟨x, r, c, -, -, -, hq, ht, -, -, -, -, -, -, -, -, -, hsite, -, -, rfl⟩ := dispatch_spec hk
    obtain ⟨s0, hs0, hsq, -, hst⟩ := siteOkS_spec hP hsite ⟨g, args, rets, true⟩ rfl rfl
    refine ⟨Apart.snoc ha hu hs0 (by rw [hsq]; exact hq) (fun _ ↦ by rw [hst]; exact ht),
      InUq.snoc hu ((sub_setK _ _).trans (sub_setK _ _)) ?_⟩
    intro s1 hs1
    rw [hs0] at hs1
    cases hs1
    exact ⟨by rw [hsq]; exact sub_setK _ _ _ (bitK_setK_self _ _), fun _ ↦ by rw [hst]; exact bitK_setK_self _ _⟩
  | callIf cv g args =>
    rw [walk1] at hw
    cases hw
    obtain ⟨b, hb⟩ := calls_callIf (σ := σ) cv g args
    rw [hb]
    by_cases hkt : cKind (gv Local.ctlW X.D.T.ctls st.ci) = ctlTail
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hsn, rfl⟩ := tail_spec hk hkt
      have hn : siteOf j ⟨g, args, [], b⟩ = none := by rw [siteOf_eq hP]; exact hsn
      exact ⟨ha.snoc_none hn, InUq.snoc hu (Sub.refl _) fun s1 hs1 ↦ by rw [hn] at hs1; cases hs1⟩
    · obtain ⟨_, r, _, _, -, -, -, -, -, -, -, hq, -, -, -, -, -, -, hsite, -, -, rfl⟩ := callIf_spec hk hkt
      obtain ⟨s0, hs0, hsq, -, hst⟩ := siteOkS_spec hP hsite ⟨g, args, [], b⟩ rfl rfl
      refine ⟨Apart.snoc ha hu hs0 (by rw [hsq]; exact hq) (fun h0 ↦ absurd hst h0), InUq.snoc hu (sub_setK _ _) ?_⟩
      intro s1 hs1
      rw [hs0] at hs1
      cases hs1
      exact ⟨by rw [hsq]; exact bitK_setK_self _ _, fun h0 ↦ absurd hst h0⟩
  | ret _ => simp [Stmt.noRet] at hnr
  | atom _ => simp [LeafCtl] at hs
  | ite _ _ _ => simp [LeafCtl] at hs
  | match_ _ _ => simp [LeafCtl] at hs

theorem apA_nil : ApAc X j σ [] := by
  intro t a st st' _ P ps r _ _ _ hr
  exact absurd hr (Nat.not_lt_zero _)

theorem apA_cons {b : List Stmt} {bs : List (List Stmt)} (hb : ApLc X j σ b) (hbs : ApAc X j σ bs) :
    ApAc X j σ (b :: bs) := by
  intro t a st st' h P ps r hs hu0 hl hr hnr es' hw cs ha hu
  cases h with
  | cons hL hZ _ hN hrest =>
  rw [stkL hL, hs] at hZ
  obtain ⟨rfl, rfl⟩ := List.cons.inj hZ
  simp only [Stmt.noRetArms, Bool.and_eq_true] at hnr
  cases r with
  | zero =>
    obtain ⟨ha1, hu1⟩ := hb hL hnr.1 (by simpa using hw) ha hu
    exact ⟨ha1, hu1.mono (closePicked_uq hN hrest (by simp at hl; omega))⟩
  | succ r =>
    rcases closeArm_uq hN with ⟨hl0, -⟩ | ⟨-, hu1, P', hs', -, hu0', hl'⟩
    · obtain rfl : bs = [] := List.eq_nil_of_length_eq_zero (by simp at hl; omega)
      simp at hr
    · exact hbs hrest hs' (by rw [hu1, hu0']) (by rw [hl']; simp only [List.length_cons] at hl hr; omega) (by simpa using hr) hnr.2 (by simpa using hw) ha
        (by rw [hu1, ← hu0]; exact hu)

theorem apS_ite {cv : V} {z m : List Stmt} (hA : ApAc X j σ [z, m]) : ApSc X j σ (.ite cv z m) := by
  intro c p st st' h hnr es' hw cs ha hu
  cases h with
  | ctl hl _ => simp [LeafCtl] at hl
  | ite h ha' =>
  simp only [Stmt.noRet, Bool.and_eq_true] at hnr
  obtain ⟨_, _, _, _, -, -, -, -, ho⟩ := ite_spec (ctlStep_spec h).2
  obtain ⟨e, es1, -, -, -, -, rfl⟩ := openArms_spec ho
  obtain ⟨r, hr⟩ : ∃ r, r = if σ cv = 0 then 0 else 1 := ⟨_, rfl⟩
  have harm : [z, m].getD r [] = if σ cv = 0 then z else m := by rw [hr]; split <;> rfl
  obtain ⟨ea, hwa, rfl⟩ : ∃ ea, walk σ ([z, m].getD r []) = .fall ea ∧ es' = Ev.inK cv :: ea := by
    rw [walk1, show (if σ cv = 0 then walk σ z else walk σ m) = walk σ (if σ cv = 0 then z else m) by
      split <;> rfl] at hw
    rw [harm]
    cases ho' : walk σ (if σ cv = 0 then z else m) with
    | fall ea => rw [ho'] at hw; exact ⟨ea, rfl, by simpa [Out.pre] using hw.symm⟩
    | ret _ _ => rw [ho'] at hw; cases hw
    | stuck => rw [ho'] at hw; cases hw
  have hc : calls (Ev.inK cv :: ea) = calls ea := rfl
  rw [hc]
  exact hA ha' rfl rfl rfl (show r < 2 by rw [hr]; split <;> omega) (by simp [Stmt.noRetArms, hnr.1, hnr.2]) hwa ha hu

theorem apS_match {v : V} {arms : List (List Stmt)} (hA : ApAc X j σ arms) : ApSc X j σ (.match_ v arms) := by
  intro c p st st' h hnr es' hw cs ha hu
  cases h with
  | ctl hl _ => simp [LeafCtl] at hl
  | match_ h ha' =>
  rename_i A
  simp only [Stmt.noRet] at hnr
  rw [walk1] at hw
  obtain ⟨i, hi, -, -, hwa, -⟩ := walkArms_take (acs := X.acs) (key := armKey X.acs v) arms 0 hw
  obtain ⟨-, -, -, hlen, ct, chn, -, hc⟩ := match_spec (ctlStep_spec h).2
  have fin : ∀ si c0 base, openArms X st p si c0 0 (arms.length - 1) (armKey X.acs v) base ct chn = some A →
      Apart j (cs ++ calls es') ∧ InUq j (cs ++ calls es') st'.uq := by
    intro si c0 base ho
    obtain ⟨e, es1, -, -, -, -, rfl⟩ := openArms_spec ho
    exact hA ha' rfl rfl (by show arms.length - 1 + 1 = _; omega) hi hnr hwa ha hu
  rcases hc with ⟨_, _, _, _, ho⟩ | ⟨_, _, _, _, _, _, _, _, _, ho⟩
  · exact fin _ _ _ ho
  · exact fin _ _ _ ho

mutual
theorem apS (hP : X.P = plumbOf j) : ∀ s : Stmt, ApSc X j σ s
  | .ite _ z m => apS_ite (apA_cons (apL hP z) (apA_cons (apL hP m) apA_nil))
  | .match_ _ arms => apS_match (apA hP arms)
  | .atom _ => apS_atom
  | .call .. => apS_ctl hP (by simp [LeafCtl])
  | .callIf .. => apS_ctl hP (by simp [LeafCtl])
  | .dispatch .. => apS_ctl hP (by simp [LeafCtl])
  | .ret _ => apS_ctl hP (by simp [LeafCtl])
termination_by structural s => s

theorem apL (hP : X.P = plumbOf j) : ∀ ss : List Stmt, ApLc X j σ ss
  | [] => apL_nil
  | s :: ss => apL_cons (apS hP s) (apL hP ss)
termination_by structural ss => ss

theorem apA (hP : X.P = plumbOf j) : ∀ bs : List (List Stmt), ApAc X j σ bs
  | [] => apA_nil
  | b :: bs => apA_cons (apL hP b) (apA hP bs)
termination_by structural bs => bs
end

end Walk


/-- **The sites of a function's path are apart**, its body accepted by the skeleton. -/
theorem sitesApart_of {X : SX} {f : CompiledFunction} {j : ℕ} (h : CplcOk X f j) {σ : Val} {es : List Ev}
    {vs : List V} (hw : walk σ (coreOf j).body = .ret es vs) : SitesApart j es := by
  obtain ⟨-, -, ends, -, st', hL, -⟩ := h.walk
  rw [List.drop_zero] at hL
  generalize bodyCtx (Local.sizeL (coreOf j).body) = c at hL
  have pre : ∀ (A rest : List Stmt), (coreOf j).body = A ++ rest → Stmt.noRetList A = true → ∀ {eA : List Ev},
      walk σ A = .fall eA → ∃ mid, SkL X c (0 + Local.sizeL A) mid rest st' ∧ Apart j (calls eA) := by
    intro A rest hb hA eA hwA
    rw [hb] at hL
    obtain ⟨mid, hLA, hLr⟩ := skL_split A hL
    exact ⟨mid, hLr, by simpa using (apL h.pins.P A hLA hA hwA Apart.nil (InUq.nil _)).1⟩
  cases hlp : (coreOf j).loop
  · obtain ⟨A, vs0, hb, hA⟩ := lastOkC_split (lastOkC_of h.last)
    rw [hb, walk_appendC] at hw
    rcases walk_noRetC A hA with ⟨eA, hwA⟩ | hwA
    swap
    · rw [hwA] at hw; cases hw
    rw [hwA, show walk σ [Stmt.ret vs0] = .ret [] vs0 from rfl] at hw
    simp only [Out.seq, Out.pre, Out.ret.injEq, List.append_nil] at hw
    obtain ⟨rfl, -⟩ := hw
    obtain ⟨-, -, hap⟩ := pre A _ hb hA hwA
    exact hap
  · obtain ⟨A, cv, hb, hA⟩ := tail_split hlp (lastOkC_of h.last)
    rw [hb, walk_appendC] at hw
    rcases walk_noRetC A hA with ⟨eA, hwA⟩ | hwA
    swap
    · rw [hwA] at hw; cases hw
    rw [hwA, show walk σ [Stmt.callIf cv (coreOf j).id (tailArgs (coreOf j)), .ret []] =
      .ret [Ev.inK cv, if σ cv = 0 then Ev.skip (coreOf j).id (tailArgs (coreOf j))
        else Ev.call (coreOf j).id (tailArgs (coreOf j)) []] [] from rfl] at hw
    simp only [Out.seq, Out.pre, Out.ret.injEq] at hw
    obtain ⟨rfl, -⟩ := hw
    obtain ⟨mid, hLr, hap⟩ := pre A _ hb hA hwA
    cases hLr with
    | cons h1 _ =>
    cases h1 with
    | ctl _ h1 =>
    have hk := (ctlStep_spec h1).2
    obtain ⟨b, hcb⟩ := calls_callIf (σ := σ) cv (coreOf j).id (tailArgs (coreOf j))
    show Apart j (calls _)
    rw [calls_append, hcb]
    by_cases hkt : cKind (gv Local.ctlW X.D.T.ctls mid.ci) = ctlTail
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hsn, -⟩ := tail_spec hk hkt
      exact hap.snoc_none (by rw [siteOf_eq h.pins.P]; exact hsn)
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hne, -⟩ := callIf_spec hk hkt
      rw [← h.pins.name] at hne
      simp at hne

end
end LeanVM.Guest.BytecodeLevel.CompletenessCerts
