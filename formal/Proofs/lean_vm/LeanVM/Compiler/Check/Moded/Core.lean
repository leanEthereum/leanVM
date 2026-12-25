module

public import LeanVM.Compiler.Check.Moded.Atoms

/-! # The core walk and the instructions of the packed walk -/

namespace LeanVM.Compiler.ModedWalk

open LeanVM.Compiler.Kernel LeanVM.Core LeanVM.Core.Memory LeanVM.Semantics LeanVM.Parameters

@[expose] public section

variable {E : Env} {cx : MCx} {B s : MSt} {f : St} {z : R}

/-! ## The core walk -/

theorem fLoad_eq (hE : EnvOk E cx) (h : Rel B f s) (d p : V) (off : ℕ) :
    fLoad E f.S f.H d p off = (namesIn cx s [d, p] && (slotOf cx p off).any fun x => s.hasH x.1 x.2) := by
  unfold fLoad
  rw [band_eq, natSeqK_eq, nm_eq hE h, namesIn_cons d [p], Bool.and_assoc]
  congr 1
  unfold slotOf namesIn vcell
  simp only [hE.cod, ife_eq, band_eq, Nat.beq_eq, List.all_cons, List.all_nil, Bool.and_true]
  change (if (cod E p) >>> 20 = 0 then _ else _) = _
  rcases unpack_cases (cod E p) with ⟨h1, h'⟩ | ⟨h1, h2, h3, h'⟩ | ⟨h1, h3, h'⟩ <;> rw [h']
  · rw [h1]; rfl
  · rw [ite_eq_left h3]
    simp only [blt_eq, h1, decide_true, Bool.true_and, Option.any_some, h.S, h.H]
  · rw [ite_eq_right h3]
    simp only [Option.any_some, h.H, Bool.true_and]
    rfl

theorem finA_eq (hE : EnvOk E cx) (h : Rel B f s) {a : Atom} (hc : s.cur = some a) :
    finish cx s = if finA E f.S f.H a = true then some { s with cur := none } else none := by
  unfold finish
  rw [hc]
  cases a with
  | hint _ => rfl
  | load d p off => simp only [finA, fLoad_eq hE h]; rfl
  | keccak i o _ => simp only [finA, band_eq, nms_eq hE h, ← namesIn_append]; rfl
  | _ =>
      simp only [finA, n2, n3, band_eq, nm_eq hE h]
      simp only [atomNames, atomUses]
      try rw [namesIn_cons _ [_, _]]
      try rw [namesIn_cons _ [_]]
      rfl

theorem fin_eq (hE : EnvOk E cx) (h : Rel B f s) :
    finish cx s = if fin E f = true then some { s with cur := none } else none := by
  obtain ⟨S, O, H, G, c, q, r⟩ := f
  cases c with
  | none =>
      have hc : s.cur = none := h.cur.symm
      change _ = some _
      unfold finish
      rw [hc]
      obtain ⟨⟩ := s
      simp only at hc
      subst hc
      rfl
  | some a => exact finA_eq hE h h.cur.symm

theorem ent_ok (h : Rel B f s) (a : Atom) (k : St → R) :
    ∃ f', ent f a k = k f' ∧ Rel B f' (enter { s with cur := none } a) ∧ f'.S = f.S := by
  have hn : ∀ a : Atom, (∀ x, a ≠ .hint x) → ent f a k = entC f a k ∧ enter { s with cur := none } a =
    { s with cur := some a } := by
    intro a ha
    cases a with
    | hint x => exact absurd rfl (ha x)
    | _ => exact ⟨rfl, rfl⟩
  by_cases ha : ∀ x, a ≠ .hint x
  · obtain ⟨h1, h2⟩ := hn a ha
    rw [h1, h2]
    obtain ⟨S, O, H, G, c, q, r⟩ := f
    exact ⟨_, rfl, h.setCur _, rfl⟩
  · simp only [not_forall, not_not] at ha
    obtain ⟨x, rfl⟩ := ha
    obtain ⟨S, O, H, G, c, q, r⟩ := f
    have e1 := h.hq; have e2 := h.bq; have e3 := h.cq
    simp only at e1 e2 e3
    refine ⟨_, rfl, ?_, rfl⟩
    have := (h.setCur (some (.hint x))).setQ (q :=
      ife (isHeapBufB x) (.mk q.hq q.bq (q.cq ++ [x])) (.mk (q.hq ++ [x]) q.bq q.cq))
      (hq := queued s.hq (.hint x)) (bq := s.bq) (cq := queuedBuf s.cq (.hint x))
      (by simp only [ife_eq, queued]; split <;> simp [Q.hq, ← e1])
      (by simp only [ife_eq]; split <;> simp [Q.bq, ← e2])
      (by simp only [ife_eq, queuedBuf]; split <;> simp [Q.cq, ← e3])
    exact this

theorem fin_true (hE : EnvOk E cx) (h : Rel B f s) (hf : fin E f = true) :
    finish cx s = some { s with cur := none } := by
  rw [fin_eq hE h, ite_eq_left hf]

theorem drainK_ok (hE : EnvOk E cx) (hz : z ≠ .no) {k : List Stmt → St → R} : ∀ {cs : List Stmt} {f : St} {s : MSt},
    Rel B f s → drainK E k cs f = z → ∃ s' cs' f', drain cx s cs = some (s', cs') ∧ Rel B f' s' ∧ k cs' f' = z
  | [], f, s, h, hk => by
      obtain ⟨h1, h2⟩ := chk_ok hz hk
      rw [clr_eq] at h2
      exact ⟨_, [], _, by simp only [drain, fin_true hE h h1]; rfl, h.setCur none, h2⟩
  | c :: cs, f, s, h, hk => by
      obtain ⟨h1, h2⟩ := chk_ok hz hk
      have hf := fin_true hE h h1
      cases c with
      | atom a =>
          obtain ⟨f1, h3, h4, -⟩ := ent_ok h a fun st => drainK E k cs st
          have h2 : drainK E k cs f1 = z := h3.symm.trans h2
          obtain ⟨s', cs', f', h5, h6, h7⟩ := drainK_ok hE hz h4 h2
          exact ⟨s', cs', f', by simp only [drain, hf]; exact h5, h6, h7⟩
      | _ =>
          have h2 : clr f _ = z := h2
          rw [clr_eq] at h2
          exact ⟨_, _, _, by simp only [drain, hf]; rfl, h.setCur none, h2⟩

theorem fillK_ok (hE : EnvOk E cx) (hz : z ≠ .no) {n : ℕ} {k : List Stmt → St → R} :
    ∀ {cs : List Stmt} {f : St} {s : MSt},
    Rel B f s → fillK E n k cs f = z → ∃ s' cs' f', fill cx n s cs = some (s', cs') ∧ Rel B f' s' ∧ k cs' f' = z
  | [], f, s, h, hk => by
      obtain ⟨h1, h2⟩ := chk_ok hz hk
      rw [len_eq, h.hq, Nat.ble_eq] at h1
      exact ⟨s, [], f, by simp only [fill, h1, ↓reduceIte], h, h2⟩
  | c :: cs, f, s, h, hk => by
      change ife _ _ _ = z at hk
      rw [ife_eq, len_eq, h.hq] at hk
      have e : (Nat.ble n s.hq.length = true) = (n ≤ s.hq.length) := Nat.ble_eq
      by_cases h1 : n ≤ s.hq.length
      · rw [ite_eq_left (e.mpr h1)] at hk
        exact ⟨s, _, f, by unfold fill; exact ite_eq_left h1, h, hk⟩
      · rw [ite_eq_right (fun h => h1 (e.mp h))] at hk
        cases c with
        | atom a =>
            obtain ⟨h2, h3⟩ := chk_ok hz hk
            obtain ⟨f1, h4, h5, -⟩ := ent_ok h a fun st => fillK E n k cs st
            obtain ⟨s', cs', f', h6, h7, h8⟩ := fillK_ok hE hz h5 (h4.symm.trans h3)
            exact ⟨s', cs', f', by rw [fill, ite_eq_right h1]; simp only [fin_true hE h h2]; exact h6, h7, h8⟩
        | _ => exact absurd hk.symm hz

/-- The same cells, slots and ones. -/
def Same (s s' : MSt) : Prop := s'.S = s.S ∧ s'.H = s.H ∧ s'.ones = s.ones

theorem seekK_ok (hE : EnvOk E cx) {p : Atom → Bool} {k : List Stmt → St → R} {y : R} :
    ∀ {cs : List Stmt} {f : St} {s : MSt}, Rel B f s → seekK E p k y cs f = z →
      (∃ s' cs' f', seekNext cx p s cs = some (s', cs') ∧ Rel B f' s' ∧
        (∃ a, s'.cur = some a ∧ p a = true) ∧ Same s s' ∧
        k cs' f' = z) ∨ (seekNext cx p s cs = none ∧ y = z)
  | [], f, s, h, hk => Or.inr ⟨by simp [seekNext], hk⟩
  | c :: cs, f, s, h, hk => by
      cases c with
      | atom a =>
          change ife _ _ _ = z at hk
          rw [ife_eq] at hk
          by_cases hf : fin E f = true
          · rw [ite_eq_left hf] at hk
            obtain ⟨f1, h4, h5, -⟩ := ent_ok h a fun st => ife (p a) (k cs st) (seekK E p k y cs st)
            have hk := h4.symm.trans hk
            simp only [ife_eq] at hk
            simp only [seekNext, fin_true hE h hf]
            by_cases ha : p a = true
            · rw [ite_eq_left ha] at hk
              exact Or.inl ⟨_, cs, f1, by rw [ite_eq_left ha], h5, ⟨a, rfl, ha⟩, ⟨rfl, rfl, rfl⟩, hk⟩
            · rw [ite_eq_right ha] at hk ⊢
              exact seekK_ok hE h5 hk
          · rw [ite_eq_right hf] at hk
            exact Or.inr ⟨by simp only [seekNext, fin_eq hE h, ite_eq_right hf], hk⟩
      | _ => exact Or.inr ⟨by simp [seekNext], hk⟩

/-- **The core atom of an instruction**, found with its hints fired, or none. -/
theorem seekQ_ok (hE : EnvOk E cx) (hz : z ≠ .no) (h : Rel B f s) {p : Atom → Bool} {cs : List Stmt}
    {k : List Stmt → St → R}
    {y : R} (hk : seekQ E p f cs k y = z) :
    (∃ s' cs' f', seek cx p s cs = some (s', cs') ∧ Rel B f' s' ∧ (∃ a, s'.cur = some a ∧ p a = true) ∧ Same s s' ∧
      (s'.hq.isEmpty && decide (s'.cq.length ≤ s'.bq.length)) = true ∧ k cs' f' = z) ∨
        (seek cx p s cs = none ∧ y = z) := by
  have hr : ∀ {f' : St} {s' : MSt}, Rel B f' s' →
      Q.casesOn (motive := fun _ => Bool) f'.q true (fun h b c => band (isNil h) (leLen c b)) = true →
      (s'.hq.isEmpty && decide (s'.cq.length ≤ s'.bq.length)) = true := by
    intro f' s' h' hq
    rw [← h'.hq, ← h'.cq, ← h'.bq]
    revert hq
    cases f'.q with
    | e => intro _; rfl
    | mk a b c =>
      intro hq; change band (isNil a) (leLen c b) = true at hq; rw [band_eq, isNil_eq, leLen_ok] at hq; exact hq
  unfold seekQ at hk
  dsimp only at hk
  unfold seek
  rw [ife_eq, h.cur] at hk
  have e : (Option.rec (motive := fun _ => Bool) false (fun v => p v) s.cur : Bool) = s.cur.any p := by
    cases s.cur <;> rfl
  rw [e] at hk
  by_cases ha : s.cur.any p = true
  · rw [ite_eq_left ha] at hk ⊢
    obtain ⟨h1, h2⟩ := chk_ok hz hk
    refine Or.inl ⟨s, cs, f, rfl, h, ?_, ⟨rfl, rfl, rfl⟩, hr h h1, h2⟩
    cases hc : s.cur with
    | none => rw [hc] at ha; cases ha
    | some a => rw [hc] at ha; exact ⟨a, rfl, ha⟩
  · rw [ite_eq_right ha] at hk ⊢
    rcases seekK_ok hE h hk with ⟨s', cs', f', h1, h2, h3, h4, h5⟩ | h1
    · obtain ⟨h6, h7⟩ := chk_ok hz h5
      exact Or.inl ⟨s', cs', f', h1, h2, h3, h4, hr h2 h6, h7⟩
    · exact Or.inr h1

/-! ## Instructions -/

variable {n : ℕ} {cs cs' : List Stmt} {f' : St} {n' : ℕ}

theorem nxt_ok (hk : nxt n f cs = .ok f' cs' n') : f' = f ∧ cs' = cs ∧ n' = n := by
  unfold nxt at hk; rw [natSeqK_eq] at hk; cases hk; exact ⟨rfl, rfl, rfl⟩

/-- The result of an instruction: the walk's. -/
def Res (B : MSt) (o : Option (MSt × List Stmt)) (n : ℕ) (f' : St) (cs' : List Stmt) (n' : ℕ) : Prop :=
  ∃ s', o = some (s', cs') ∧ Rel B f' s' ∧ n' = n

theorem res_nxt {s1 : MSt} {o} (ho : o = some (s1, cs)) (h : Rel B f s1) (hk : nxt n f cs = .ok f' cs' n') :
    Res B o n f' cs' n' := by
  obtain ⟨rfl, rfl, rfl⟩ := nxt_ok hk; exact ⟨s1, ho, h, rfl⟩

theorem res_fS {s1 : MSt} {o} {S : ℕ} (ho : o = some (s1, cs)) (h : Rel B { f with S := S } s1)
    (hk : fS n f cs S = .ok f' cs' n') : Res B o n f' cs' n' := by
  unfold fS at hk; rw [putS_eq] at hk; exact res_nxt ho h hk

theorem same_has {s s' : MSt} (h : Same s s') (c : ℕ) : s'.has c = s.has c := by unfold MSt.has; rw [h.1]
theorem same_hasH {s s' : MSt} (h : Same s s') (o k : ℕ) : s'.hasH o k = s.hasH o k := by unfold MSt.hasH; rw [h.2.1]

theorem loadT_eq (hE : EnvOk E cx) (o1 o2 o3 : ℕ) : loadT E o1 o2 o3 = fun a => loadOk cx (some a) o1 o2 o3 := by
  funext a
  cases a with
  | load d p o =>
      simp only [loadT, loadOk, band_eq, cell_eq hE, ptrTie_eq hE]
      congr 1
  | _ => rfl

theorem mulT_eq (hE : EnvOk E cx) (h : Rel B f s) (x y z : ℕ) : mulT E f.S x y z =
    fun a => (s.has y && solveAtom cx true x y z a) || (s.has x && solveAtom cx false x y z a) := by
  funext a
  cases a with
  | mul d a b =>
      simp only [mulT, solveAtom, band_eq, bor_eq, cell_eq hE, h.S]
      cases isCell cx d z <;> cases isCell cx a x <;> cases isCell cx b y <;> cases s.has x <;> cases s.has y <;> rfl
  | rangeCheck a b _ _ k =>
      simp only [mulT, solveAtom, band_eq, cell_eq hE, h.S]
      cases isCell cx k z <;> cases isCell cx a x <;> cases isCell cx b y <;> cases s.has x <;> cases s.has y <;> rfl
  | _ => simp [mulT, solveAtom]

theorem kecT_eq (hE : EnvOk E cx) (out : ℕ) (fl : KeccakFlags) : kecT E out fl = keccakTie cx out fl := by
  funext a
  cases a with
  | keccak i o fl' =>
      simp only [kecT, keccakTie, band_eq, beq_eq', len_eq, cAre_run hE, Bool.and_assoc]
      congr 2
      unfold runIs
      congr 1
      funext q
      rw [← cellIs_eq hE, cell_eq hE]
  | _ => rfl

theorem isOne_ok {k : KVal} (h : isOne k = true) : k = .const 1 0 0 := by
  cases k with
  | const a b c =>
      simp only [isOne, band_eq, Bool.and_eq_true, Nat.beq_eq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h; rfl
  | _ => cases h

theorem isOne_no {k : KVal} (h : ¬ isOne k = true) : k ≠ .const 1 0 0 := by
  rintro rfl; exact h rfl

theorem oSet_ok (h : Rel B f s) {o : ℕ} {k : KVal} (hk : oSet n f cs o k = .ok f' cs' n') :
    Res B ((opIn cx none s (.set o k)).map (·, cs)) n f' cs' n' := by
  unfold oSet at hk
  rw [ife_eq] at hk
  by_cases h1 : isOne k = true
  · rw [ite_eq_left h1, putO_eq] at hk
    obtain rfl := isOne_ok h1
    exact res_fS rfl ((h.ins o).addOne o) hk
  · rw [ite_eq_right h1] at hk
    refine res_fS (s1 := s.add o) ?_ (h.ins o) hk
    have := isOne_no h1
    have e : opIn cx none s (.set o k) = some (s.add o) := by
      unfold opIn
      dsimp only
      split
      · exact absurd rfl this
      · rfl
    rw [e]; rfl

theorem oMul_ok (hE : EnvOk E cx) (h : Rel B f s) {x y z : ℕ} (hk : oMul E n f cs f.S x y z = .ok f' cs' n') :
    Res B (opAt cx s (.mul x y z) cs) n f' cs' n' := by
  unfold oMul at hk
  rw [ife_eq, band_eq, h.S, h.S] at hk
  unfold opAt
  dsimp only
  by_cases hxy : (s.has x && s.has y) = true
  · rw [ite_eq_left hxy] at hk
    rw [ite_eq_right (by rw [hxy]; simp)]
    rw [Bool.and_eq_true] at hxy
    have h1 := h.addOld hxy.1
    have h2 := h1.addOld (c := y) (by rw [Rel.has_add', hxy.2]; simp)
    exact res_fS (by simp only [opIn, need, hxy.1, hxy.2, Bool.and_self, Bool.true_or, ↓reduceIte]; rfl) (h2.ins z) hk
  · rw [ite_eq_right hxy] at hk
    unfold oMul' at hk
    obtain ⟨h1, hk⟩ := chk_ok ok_ne hk
    rw [h.S] at h1
    rw [ife_eq] at hk
    simp only [bor_eq, band_eq, h.S, h.O] at hk
    have hz' : ∀ {f1 : St} {s1 : MSt}, Rel B f1 s1 → s1.has z = true →
        Rel B { f1 with S := ins (ins f1.S x) y } (((s1.add x).add y).add z) := fun hr hz =>
      ((hr.ins x).ins y).addOld (by rw [Rel.has_add', Rel.has_add', hz]; simp)
    by_cases h2 : ((s.has y && s.ones.contains y) || (s.has x && s.ones.contains x)) = true
    · rw [ite_eq_left h2] at hk
      rw [ite_eq_right (by
        rw [Bool.or_eq_true] at h2
        rcases h2 with h2 | h2 <;> simp [h2])]
      refine res_fS (s1 := ((s.add x).add y).add z) ?_ (hz' h h1) hk
      simp only [opIn]
      rw [need_of]
      · rfl
      · simp only [solveOk, h1, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true] at h2 ⊢
        rcases h2 with h2 | h2
        · exact Or.inl (Or.inr ⟨h2.1, Or.inl h2.2⟩)
        · exact Or.inr ⟨h2.1, Or.inl h2.2⟩
    · rw [ite_eq_right h2] at hk
      obtain ⟨h3, hk⟩ := chk_ok ok_ne hk
      rw [hE.MC] at h3
      rw [Bool.or_eq_true, not_or, Bool.not_eq_true, Bool.not_eq_true] at h2
      rw [ite_eq_left (by rw [h1, h3, h2.1, h2.2, Bool.eq_false_iff.mpr hxy]; rfl)]
      rw [mulT_eq hE h] at hk
      rcases seekQ_ok hE ok_ne h hk with ⟨s', cs1, f1, h4, h5, ⟨a, h6, h7⟩, h8, h9, h10⟩ | ⟨-, h4⟩
      · rw [h4]
        dsimp only
        rw [ite_eq_left h9]
        have hS : f.S = f.S := rfl
        have hz1 : s'.has z = true := (same_has h8 z).trans h1
        refine res_fS (s1 := ((s'.add x).add y).add z) ?_ ?_ h10
        · simp only [opIn]
          rw [need_of]
          · rfl
          · simp only [solveOk, h6, same_has h8, h1, Option.any_some, Bool.true_and, Bool.or_eq_true,
              Bool.and_eq_true] at h7 ⊢
            rcases h7 with h7 | h7
            · exact Or.inl (Or.inr ⟨h7.1, Or.inr h7.2⟩)
            · exact Or.inr ⟨h7.1, Or.inr h7.2⟩
        · refine (((h5.add (c := x) (f' := { f1 with S := ins f1.S x }) (fun d => bit_ins _ _ _)
            rfl rfl rfl rfl rfl rfl).add (c := y)
            (f' := { f1 with S := ins (ins f.S x) y }) (fun d => ?_) rfl rfl rfl rfl rfl rfl).addOld
            (by rw [Rel.has_add', Rel.has_add', hz1]; simp))
          change bit (ins (ins f.S x) y) d = _
          rw [bit_ins, bit_ins]
          congr 1
          change _ = bit (ins f1.S x) d
          rw [bit_ins, h.S, h5.S, same_has h8]
      · exact absurd h4.symm ok_ne

theorem oSt_ok (h : Rel B f s) {o1 o2 : ℕ} {o} (ho : o = some (s.addH o1 o2, cs))
    (hk : oSt n f cs o1 o2 = .ok f' cs' n') :
    Res B o n f' cs' n' := by
  unfold oSt at hk
  rw [putH_eq] at hk
  exact res_nxt ho (h.addH o1 o2) hk

theorem oDer_ok (hE : EnvOk E cx) (h : Rel B f s) {o1 o2 o3 : ℕ} {m : DerefMode}
    (hk : oDer E n f cs f.S o1 o2 o3 m = .ok f' cs' n') : Res B (opAt cx s (.deref o1 o2 o3 m) cs) n f' cs' n' := by
  obtain ⟨h1, hk⟩ := chk_ok ok_ne hk
  rw [h.S] at h1
  cases m with
  | cell =>
      change ife _ _ _ = _ at hk
      rw [ife_eq, h.S] at hk
      unfold opAt
      dsimp only
      by_cases h3 : s.has o3 = true
      · rw [ite_eq_left h3] at hk
        rw [ite_eq_right (by rw [h3]; simp)]
        exact oSt_ok h (by simp [opIn, h1, h3]) hk
      · rw [ite_eq_right h3] at hk
        unfold oRd at hk
        rw [ife_eq, h.H] at hk
        by_cases h2 : s.hasH o1 o2 = true
        · rw [ite_eq_left h2] at hk
          rw [ite_eq_right (by rw [h2]; simp)]
          exact res_fS (by simp [opIn, h1, h3, h2]) (h.ins o3) hk
        · rw [ite_eq_right h2, ife_eq, hE.LC] at hk
          have hp : ∀ {s' : MSt}, Same s s' → loadOk cx s'.cur o1 o2 o3 = true →
              opIn cx s'.cur s' (.deref o1 o2 o3 .cell) = some ((s'.add o3).addH o1 o2) := by
            intro s' hs hl
            simp [opIn, same_has hs, same_hasH hs, h1, h3, h2, hl]
          have hn : (opIn cx none s (.deref o1 o2 o3 .cell)).map (·, cs) = some (s, cs) := by
            simp [opIn, h1, h3, h2, loadOk]
          by_cases h4 : cx.loadCells.contains o3 = true
          · rw [ite_eq_left h4] at hk
            rw [ite_eq_left (by simp [h1, h3, h2, h4])]
            unfold oLd at hk
            rw [loadT_eq hE] at hk
            rcases seekQ_ok hE ok_ne h hk with ⟨s', cs1, f1, h5, h6, ⟨a, h7, h8⟩, h9, h10, h11⟩ | ⟨h5, h6⟩
            · rw [h5]
              dsimp only
              rw [ite_eq_left h10]
              rw [putS_eq, putH_eq] at h11
              refine res_nxt (s1 := (s'.add o3).addH o1 o2) ?_ ?_ h11
              · rw [hp h9 (by rw [h7]; exact h8)]; rfl
              · refine Rel.addH (h6.add (f' := { f1 with S := ins f.S o3 }) (fun d => ?_) rfl rfl rfl rfl rfl rfl) o1 o2
                rw [bit_ins, h.S, h6.S, same_has h9]
            · rw [h5]
              dsimp only
              exact res_nxt hn h h6
          · rw [ite_eq_right h4] at hk
            rw [ite_eq_right (by simp [h4])]
            exact res_nxt hn h hk
  | fp => exact oSt_ok h (by simp [opAt, opIn, h1]) hk
  | pc => exact oSt_ok h (by simp [opAt, opIn, h1]) hk

theorem oKec_ok (hE : EnvOk E cx) (h : Rel B f s) {m0 m1 m2 m3 tail b8 cap out x0 x1 : ℕ} {fl : KeccakFlags}
    (hk : oKec E n f cs f.S m0 m1 m2 m3 tail b8 cap out x0 x1 fl = .ok f' cs' n') :
    Res B (opAt cx s (.keccak m0 m1 m2 m3 tail b8 cap out x0 x1 fl) cs) n f' cs' n' := by
  obtain ⟨h1, hk⟩ := chk_ok ok_ne hk
  simp only [band_eq, h.S, runIn_has h, Bool.and_eq_true] at h1
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h1
  rw [natSeqK_eq, ife_eq, runIn_has h] at hk
  have e : (Option.casesOn (motive := fun _ => Bool) fl.place true fun _ => s.hasRun out (keccakOutCount fl) : Bool) =
      (fl.place.isNone || s.hasRun out (keccakOutCount fl)) := by cases fl.place <;> rfl
  rw [e] at hk
  unfold opAt
  dsimp only
  have hr : ∀ {s' : MSt}, Same s s' → ∀ b n, s'.hasRun b n = s.hasRun b n := fun hs b n => by
    unfold MSt.hasRun; simp only [same_has hs]
  by_cases h2 : (fl.place.isNone || s.hasRun out (keccakOutCount fl)) = true
  · rw [ite_eq_left h2] at hk
    rw [ite_eq_right (by
      rw [Bool.or_eq_true] at h2
      rcases h2 with h2 | h2
      · cases hf : fl.place <;> simp [hf] at h2 ⊢
      · simp [h2])]
    refine res_fS ?_ (h.addRun _ _) hk
    simp only [opIn]
    rw [need_of (by simp only [a1, a2, a3, a4, a5, a6, a7, a8, a9, h2]; rfl)]
    rfl
  · rw [ite_eq_right h2] at hk
    have h2' : (fl.place.isSome && !s.hasRun out (keccakOutCount fl)) = true := by
      cases hf : fl.place <;> simp_all
    rw [ite_eq_left h2']
    rw [kecT_eq hE] at hk
    rcases seekQ_ok hE ok_ne h hk with ⟨s', cs1, f1, h5, h6, ⟨a, h7, h8⟩, h9, h10, h11⟩ | ⟨-, h5⟩
    · rw [h5]
      dsimp only
      rw [ite_eq_left h10]
      refine res_fS (s1 := s'.addRun out (keccakOutCount fl)) ?_ ?_ h11
      · simp only [opIn]
        rw [need_of (by simp only [same_has h9, hr h9, a1, a2, a3, a4, a5, a6, a7, a8, a9, h7,
          Option.any_some, h8]; simp)]
        rfl
      · refine Rel.foldAdd out _ h6 (fun d => ?_) rfl rfl rfl rfl rfl rfl
        change bit (insRun f.S out _) d = _
        rw [bit_insRun, h.S, h6.S, same_has h9]
        congr 1
        rw [Bool.eq_iff_iff]
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_range]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨d - out, h2, by omega⟩
        · rintro ⟨k, h1, rfl⟩; exact ⟨by omega, by omega⟩
    · exact absurd h5.symm ok_ne

theorem jump_ok (h : Rel B f s) {c d e : ℕ}
    (hk : chk (bit f.S c) (chk (bit f.S d) (chk (bit f.S e) (nxt n f cs))) = .ok f' cs' n') :
    Res B ((opIn cx none s (.jump c d e)).map (·, cs)) n f' cs' n' := by
  obtain ⟨h1, hk⟩ := chk_ok ok_ne hk
  obtain ⟨h2, hk⟩ := chk_ok ok_ne hk
  obtain ⟨h3, hk⟩ := chk_ok ok_ne hk
  rw [h.S] at h1 h2 h3
  exact res_nxt (by simp [opIn, h1, h2, h3, need]) h hk

/-- **An instruction.** -/
theorem opK_ok (hE : EnvOk E cx) (h : Rel B f s) {o : LOp} (hk : opK E n f cs o = .ok f' cs' n') :
    Res B (opAt cx s o cs) n f' cs' n' := by
  cases o with
  | mulNextFrame a b c =>
      obtain ⟨h1, hk⟩ := chk_ok ok_ne hk
      obtain ⟨h2, hk⟩ := chk_ok ok_ne hk
      rw [h.S] at h1 h2
      exact res_nxt (by simp [opAt, opIn, h1, h2, need]) h hk
  | setNextFrame c a b d => exact res_nxt (by simp [opAt, opIn]) h hk
  | set o k => exact oSet_ok h hk
  | xor a b c =>
      obtain ⟨h1, hk⟩ := chk_ok ok_ne hk
      obtain ⟨h2, hk⟩ := chk_ok ok_ne hk
      rw [h.S] at h1 h2
      exact res_fS (by simp [opAt, opIn, h1, h2, need]) (h.ins c) hk
  | mul x y z => exact oMul_ok hE h hk
  | deref o1 o2 o3 m => exact oDer_ok hE h hk
  | jump c d e => exact jump_ok h hk
  | slot _ _ _ => exact absurd hk.symm ok_ne
  | keccak m0 m1 m2 m3 tail b8 cap out x0 x1 fl => exact oKec_ok hE h hk

theorem exitK_ok (h : Rel B f s) {o : LOp} (hk : exitK n f cs o = .ok f' cs' n') :
    Res B ((opIn cx none s o).map (·, cs)) n f' cs' n' := by
  cases o with
  | set o k => exact oSet_ok h hk
  | jump c d e => exact jump_ok h hk
  | slot x a d =>
      obtain ⟨h1, hk⟩ := chk_ok ok_ne hk
      rw [h.S] at h1
      exact res_fS (by simp [opIn, h1, need]) (h.ins d) hk
  | _ => exact absurd hk.symm ok_ne

/-- **A placed instruction.** -/
theorem sOp_ok (hE : EnvOk E cx) (h : Rel B f s) {o : LOp} {pos : ℕ} {ex : Bool} {hs : List LHint}
    (hk : sOp E o pos ex cs f = .ok f' cs' n') : Res B (chkS cx (.op hs o) pos ex cs s)
    (pos + 1) f' cs' n' := by
  unfold sOp at hk
  rw [ife_eq] at hk
  rw [chkS, hE.hints]
  cases ex with
  | true =>
      rw [ite_eq_left rfl] at hk ⊢
      obtain ⟨h1, hk⟩ := chk_ok ok_ne hk
      obtain ⟨s1, cs1, f1, h2, h3, h4⟩ := drainK_ok hE ok_ne h hk
      obtain ⟨h5, h4⟩ := chk_ok ok_ne h4
      rw [isNil_eq, List.isEmpty_iff] at h5
      subst h5
      have e : ModedWalk.hk E pos = [] := by
        rw [bnot_eq, Bool.not_eq_true'] at h1
        unfold ModedWalk.hk; rw [ife_eq, h1]; rfl
      rw [e, h2]
      exact exitK_ok h3 h4
  | false =>
      rw [ite_eq_right Bool.false_ne_true] at hk ⊢
      unfold stepOp ModedWalk.hk
      rw [ife_eq] at hk ⊢
      by_cases hb : bit E.HM pos = true
      · rw [ite_eq_left hb] at hk ⊢
        obtain ⟨h1, hk⟩ := chk_ok ok_ne hk
        obtain ⟨h2, hk⟩ := chk_ok ok_ne hk
        rw [allL_eq] at h1 h2
        rw [natSeqK_eq, nCore_eq] at hk
        obtain ⟨s1, cs1, f1, h3, h4, h5⟩ := fillK_ok hE ok_ne h hk
        obtain ⟨s2, f2, h6, h7, h8⟩ := fireK_ok hE ok_ne h4 h5
        obtain ⟨s3, h9, h10⟩ := opK_ok hE h7 h8
        exact ⟨s3, by simp only [h1, h2, h3, h6, h9]; rfl, h10⟩
      · rw [ite_eq_right hb] at hk ⊢
        obtain ⟨s1, f1, h1, h2, h3⟩ := pr_ok hE ok_ne h hk
        obtain ⟨s2, h4, h5⟩ := opK_ok hE h2 h3
        refine ⟨s2, ?_, h5⟩
        have e : fill cx 0 s cs = some (s, cs) := by unfold fill; simp
        simp only [List.all_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.countP_nil, e, fire_nil, h1, h4]

end
end LeanVM.Compiler.ModedWalk
