module

public import LeanVM.Compiler.Check.Moded.Walk
public import LeanVM.Compiler.ModedSound

/-!
# The packed state and the state of `chkL`

`Rel`: the state of the packed walk (`Walk.lean`) and that of `chkL` agree: the same cells, slots and queues, and the
same gained since the branch began. `wL_ok` (`Stmts.lean`): what the packed walk accepts, `chkL` accepts.
-/

namespace LeanVM.Compiler.ModedWalk

open LeanVM.Compiler.Kernel LeanVM.Core LeanVM.Core.Memory LeanVM.Semantics LeanVM.Parameters

@[expose] public section

/-! ## Evaluation -/

@[simp] theorem ife_eq {β : Type} (c : Bool) (t e : β) : ife c t e = if c = true then t else e := by cases c <;> rfl
@[simp] theorem band_eq (a b : Bool) : band a b = (a && b) := by cases a <;> rfl
@[simp] theorem bor_eq (a b : Bool) : bor a b = (a || b) := by cases a <;> rfl
@[simp] theorem seqB_eq {β : Type} (b : Bool) (k : Bool → β) : seqB b k = k b := by cases b <;> rfl
@[simp] theorem isNil_eq {α : Type} (l : List α) : isNil l = l.isEmpty := by cases l <;> rfl
@[simp] theorem len_eq {α : Type} (l : List α) : len l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => change Nat.succ (len l) = _; rw [ih]; rfl
@[simp] theorem allL_eq {α : Type} (p : α → Bool) (l : List α) : allL p l = l.all p := by
  induction l with
  | nil => rfl
  | cons a l ih => change band (p a) (allL p l) = _; rw [ih, band_eq, List.all_cons]

theorem chk_ok {c : Bool} {r z : R} (hz : z ≠ .no) (h : chk c r = z) : c = true ∧ r = z := by
  cases c with
  | false => exact absurd h.symm hz
  | true => exact ⟨rfl, h⟩

theorem ok_ne {f cs p} : R.ok f cs p ≠ .no := by simp

/-! ## Masks -/

theorem bit_eq (S c : ℕ) : bit S c = S.testBit (c + 64) := by
  unfold bit Nat.testBit
  change Nat.beq ((S >>> (c + 64)) &&& 1) 1 = _
  rw [Nat.and_comm]
  rcases Nat.mod_two_eq_zero_or_one (S >>> (c + 64)) with h | h <;> simp [Nat.one_and_eq_mod_two, h]; rfl

theorem bit_lor (a b d : ℕ) : bit (Nat.lor a b) d = (bit a d || bit b d) := by
  simp only [bit_eq]; exact Nat.testBit_or _ _ _

theorem bit_land (a b d : ℕ) : bit (Nat.land a b) d = (bit a d && bit b d) := by
  simp only [bit_eq]; exact Nat.testBit_and _ _ _

theorem bit_zero (d : ℕ) : bit 0 d = false := by rw [bit_eq, Nat.zero_testBit]

theorem bit_mix (S M d : ℕ) : bit (mix S M) d = (bit S d || bit M d) := by
  unfold mix
  rw [bit_lor]
  congr 1
  simp only [bit_eq]
  change (S ^^^ (M % 18446744073709551557)).testBit (d + 64) = _
  have h : (M % 18446744073709551557).testBit (d + 64) = false := by
    apply Nat.testBit_lt_two_pow
    calc M % 18446744073709551557 < 18446744073709551557 := Nat.mod_lt _ (by decide)
      _ ≤ 2 ^ 64 := by decide
      _ ≤ 2 ^ (d + 64) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.testBit_xor, h, Bool.xor_false]

theorem testBit_onesN (n k : ℕ) : (onesN n).testBit k = decide (k < n) := by
  have : onesN n = 2 ^ n - 1 := by
    change (1 <<< n) - 1 = _
    rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [this, Nat.testBit_two_pow_sub_one]

theorem bit_runB (b n d : ℕ) : bit (runB b n) d = (decide (b ≤ d) && decide (d - b < n)) := by
  rw [bit_eq]
  change (onesN n <<< (b + 64)).testBit _ = _
  rw [Nat.testBit_shiftLeft, testBit_onesN, show d + 64 - (b + 64) = d - b by omega]
  congr 1

theorem bit_oneB (c d : ℕ) : bit (oneB c) d = decide (d = c) := by
  have : oneB c = runB c 1 := rfl
  rw [this, bit_runB, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem bit_ins (S c d : ℕ) : bit (ins S c) d = (decide (d = c) || bit S d) := by
  unfold ins; rw [bit_mix, bit_oneB, Bool.or_comm]

theorem bit_insRun (S b n d : ℕ) : bit (insRun S b n) d = (bit S d || (decide (b ≤ d) && decide (d - b < n))) := by
  unfold insRun; rw [bit_mix, bit_runB]

theorem runIn_iff (S b n : ℕ) : runIn S b n = true ↔ ∀ k < n, bit S (b + k) = true := by
  unfold runIn
  rw [natSeqK_eq, Nat.beq_eq]
  have e : ∀ k, (Nat.land (Nat.shiftRight S (Nat.add b 64)) (onesN n)).testBit k =
      (bit S (b + k) && decide (k < n)) := fun k => by
    change ((S >>> (b + 64)) &&& onesN n).testBit k = _
    rw [Nat.testBit_and, Nat.testBit_shiftRight, testBit_onesN, bit_eq, show b + 64 + k = b + k + 64 by omega]
  constructor
  · intro h k hk
    have := congrArg (·.testBit k) h
    simp only [e, testBit_onesN, hk, decide_true, Bool.and_true] at this
    exact this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    rw [e, testBit_onesN]
    by_cases hk : k < n
    · simp [h k hk]
    · simp [hk]

/-! ## Slots -/

theorem getH_set (H : Trie ℕ) (o m o' : ℕ) : getH (H.set o m) o' = if o' = o then m else getH H o' := by
  unfold getH
  rw [Trie.get_set]
  split <;> rfl

def GL.mem : GL → ℕ → ℕ → Prop
  | .nil, _, _ => False
  | .c o m t, o', k => (o' = o ∧ bit m k = true) ∨ t.mem o' k

/-! ## The states agree -/

/-- **The packed state `f` is `s`**, `B` the state its branch began at. -/
structure Rel (B : MSt) (f : St) (s : MSt) : Prop where
  S : ∀ c, bit f.S c = s.has c
  O : ∀ c, bit f.O c = s.ones.contains c
  H : ∀ o k, bit (getH f.H o) k = s.hasH o k
  cur : f.cur = s.cur
  hq : f.q.hq = s.hq
  bq : f.q.bq = s.bq
  cq : f.q.cq = s.cq
  res : f.res = s.res
  gS : ∀ c, s.has c = true ↔ B.has c = true ∨ c ∈ s.aS
  gO : ∀ c, s.ones.contains c = true ↔ B.ones.contains c = true ∨ c ∈ s.aO
  gH : ∀ o k, s.hasH o k = true ↔ B.hasH o k = true ∨ (o, k) ∈ s.aH
  G : ∀ o k, s.hasH o k = true ↔ B.hasH o k = true ∨ f.G.mem o k

variable {B s : MSt} {f f' : St} {cs' : List Stmt} {p' : ℕ} {k : St → R}

namespace Rel

theorem has_add' (s : MSt) (c d : Cell) : (s.add c).has d = (decide (d = c) || s.has d) := by
  rw [Bool.eq_iff_iff, MSt.has_add]; simp

theorem add (h : Rel B f s) {c : ℕ} (hS : ∀ d, bit f'.S d = (decide (d = c) || bit f.S d)) (hO : f'.O = f.O)
    (hH : f'.H = f.H)
    (hG : f'.G = f.G) (hc : f'.cur = f.cur) (hq : f'.q = f.q) (hr : f'.res = f.res) : Rel B f' (s.add c) where
  S d := by rw [hS, h.S, has_add']
  O d := by rw [hO, h.O]; rfl
  H o k := by rw [hH, h.H]; rfl
  cur := hc.trans h.cur
  hq := (congrArg Q.hq hq).trans h.hq
  bq := (congrArg Q.bq hq).trans h.bq
  cq := (congrArg Q.cq hq).trans h.cq
  res := hr.trans h.res
  gS d := by
    rw [MSt.has_add, h.gS]
    change _ ↔ _ ∨ d ∈ c :: s.aS
    rw [List.mem_cons]; tauto
  gO := h.gO
  gH := h.gH
  G o k := by rw [hG]; exact h.G o k

theorem foldAdd (b : ℕ) : ∀ (l : List ℕ) {f f' : St} {s : MSt}, Rel B f s →
    (∀ d, bit f'.S d = (bit f.S d || decide (∃ k ∈ l, d = b + k))) → f'.O = f.O → f'.H = f.H → f'.G = f.G →
    f'.cur = f.cur →
    f'.q = f.q → f'.res = f.res → Rel B f' (l.foldl (fun st k => st.add (b + k)) s)
  | [], f, f', s, h, hS, hO, hH, hG, hc, hq, hr => by
      obtain ⟨S', O', H', G', c', q', r'⟩ := f'
      obtain ⟨S, O, H, G, c, q, r⟩ := f
      simp only at hO hH hG hc hq hr
      subst hO hH hG hc hq hr
      exact { h with S := fun d => by rw [hS]; simpa using h.S d }
  | k :: l, f, f', s, h, hS, hO, hH, hG, hc, hq, hr => by
      rw [List.foldl_cons]
      have h1 : Rel B { f with S := ins f.S (b + k) } (s.add (b + k)) :=
        h.add (fun d => bit_ins _ _ _) rfl rfl rfl rfl rfl rfl
      refine foldAdd b l h1 (fun d => ?_) hO hH hG hc hq hr
      rw [hS, bit_ins]
      by_cases e : d = b + k <;> simp [e]

theorem addRun (h : Rel B f s) (b n : ℕ) : Rel B { f with S := insRun f.S b n } (s.addRun b n) := by
  refine foldAdd b _ h (fun d => ?_) rfl rfl rfl rfl rfl rfl
  change bit (insRun f.S b n) d = _
  rw [bit_insRun]
  congr 1
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_range]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨d - b, h2, by omega⟩
  · rintro ⟨k, h1, rfl⟩; exact ⟨by omega, by omega⟩

theorem addOne (h : Rel B f s) (c : ℕ) : Rel B { f with O := ins f.O c } (s.addOne c) where
  S := h.S
  O d := by
    change bit (ins f.O c) d = _
    rw [bit_ins, h.O, Bool.eq_iff_iff, MSt.ones_addOne]; simp
  H := h.H
  cur := h.cur
  hq := h.hq
  bq := h.bq
  cq := h.cq
  res := h.res
  gS := h.gS
  gO d := by
    rw [MSt.ones_addOne, h.gO]
    change _ ↔ _ ∨ d ∈ c :: s.aO
    rw [List.mem_cons]; tauto
  gH := h.gH
  G := h.G

/-- `f` with the offsets `m` through `o` written. -/
noncomputable def setH (f : St) (o m : ℕ) : St :=
  ⟨f.S, f.O, f.H.set o (mix (getH f.H o) m), .c o m f.G, f.cur, f.q, f.res⟩

theorem foldAddH (o lo : ℕ) (h : Rel B f s) (l : List ℕ) (m : ℕ) (hm : ∀ d, bit m d = decide (∃ j ∈ l, d = lo + j)) :
    Rel B (setH f o m) (l.foldl (fun st k => st.addH o (lo + k)) s) := by
  have hH : ∀ o' k', (l.foldl (fun st k => st.addH o (lo + k)) s).hasH o' k' = true ↔
      (o' = o ∧ bit m k' = true) ∨ s.hasH o' k' = true := by
    intro o' k'
    rw [MSt.hasH_foldAddH, hm, decide_eq_true_eq]
  have hr : ∀ (l : List ℕ) (s : MSt), (l.foldl (fun st k => st.addH o (lo + k)) s).cur = s.cur ∧
      (l.foldl (fun st k => st.addH o (lo + k)) s).hq = s.hq ∧ (l.foldl (fun st k => st.addH o (lo + k)) s).bq = s.bq ∧
      (l.foldl (fun st k => st.addH o (lo + k)) s).cq = s.cq ∧
        (l.foldl (fun st k => st.addH o (lo + k)) s).res = s.res ∧
      (l.foldl (fun st k => st.addH o (lo + k)) s).aS = s.aS ∧ (l.foldl (fun st k => st.addH o (lo + k)) s).aO = s.aO ∧
      ∀ x, x ∈ (l.foldl (fun st k => st.addH o (lo + k)) s).aH ↔ (∃ j ∈ l, x = (o, lo + j)) ∨ x ∈ s.aH := by
    intro l
    induction l with
    | nil => intro s; simp
    | cons a l ih =>
        intro s
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih (s.addH o (lo + a))
        refine ⟨h1, h2, h3, h4, h5, h6, h7, fun x => ?_⟩
        rw [List.foldl_cons, h8]
        change _ ∨ x ∈ (o, lo + a) :: s.aH ↔ _
        rw [List.mem_cons]
        simp only [List.mem_cons, exists_eq_or_imp]
        rw [or_left_comm, or_assoc]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hr l s
  have hS : ∀ c, (l.foldl (fun st k => st.addH o (lo + k)) s).has c = s.has c := fun c => by
    unfold MSt.has; rw [MSt.foldAddH_S]
  refine ⟨fun c => ?_, fun c => ?_, fun o' k' => ?_, h.cur.trans h1.symm, h.hq.trans h2.symm, h.bq.trans h3.symm,
    h.cq.trans h4.symm, h.res.trans h5.symm, fun c => ?_, fun c => ?_, fun o' k' => ?_, fun o' k' => ?_⟩
  · rw [hS]; exact h.S c
  · rw [MSt.foldAddH_ones]; exact h.O c
  · change bit (getH (f.H.set o _) o') k' = _
    rw [Bool.eq_iff_iff, hH, getH_set, ← h.H]
    split
    · next e => subst e; rw [bit_mix, Bool.or_eq_true]; tauto
    · next e => simp [e]
  · rw [hS, h6]; exact h.gS c
  · rw [MSt.foldAddH_ones, h7]; exact h.gO c
  · rw [hH, h8, h.gH, hm, decide_eq_true_eq]
    simp only [Prod.mk.injEq]
    constructor
    · rintro (⟨rfl, j, hj, rfl⟩ | h | h)
      · exact Or.inr (Or.inl ⟨j, hj, rfl, rfl⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · rintro (h | ⟨j, hj, rfl, rfl⟩ | h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl ⟨rfl, j, hj, rfl⟩
      · exact Or.inr (Or.inr h)
  · rw [hH, h.G]
    change _ ↔ _ ∨ ((o' = o ∧ _) ∨ f.G.mem o' k')
    tauto

theorem addH (h : Rel B f s) (o j : ℕ) : Rel B (setH f o (oneB j)) (s.addH o j) :=
  foldAddH o j h [0] (oneB j) fun d => by rw [bit_oneB]; simp

theorem addHRun (h : Rel B f s) (o lo n : ℕ) : Rel B (setH f o (runB lo n)) (s.addHRun o lo n) := by
  refine foldAddH o lo h (List.range n) _ fun d => ?_
  rw [bit_runB, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_range]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨d - lo, h2, by omega⟩
  · rintro ⟨k, h1, rfl⟩; exact ⟨by omega, by omega⟩

theorem setRes (h : Rel B f s) (r : Bool) : Rel B { f with res := r } { s with res := r } :=
  { h with res := rfl }

theorem setQ (h : Rel B f s) {q : Q} {hq bq cq} (h1 : q.hq = hq) (h2 : q.bq = bq) (h3 : q.cq = cq) :
    Rel B { f with q := q } { s with hq := hq, bq := bq, cq := cq } :=
  { h with hq := h1, bq := h2, cq := h3 }

theorem setCur (h : Rel B f s) (c : Option Atom) : Rel B { f with cur := c } { s with cur := c } :=
  { h with cur := rfl }

end Rel

/-! ## Writes -/

theorem putS_eq (f : St) (S : ℕ) (k : St → R) : putS f S k = k { f with S := S } := by
  cases f; simp only [putS, natSeqK_eq]
theorem putO_eq (f : St) (S : ℕ) (k : St → R) : putO f S k = k { f with O := S } := by
  cases f; simp only [putO, natSeqK_eq]
theorem putRes_eq (f : St) (k : St → R) : putRes f k = k { f with res := true } := by cases f; rfl
theorem putQ_eq (f : St) (q : Q) (k : St → R) : putQ f q k = k { f with q := q } := by cases f; rfl
theorem clr_eq (f : St) (k : St → R) : clr f k = k { f with cur := none } := by cases f; rfl
theorem putH_eq (f : St) (o m : ℕ) (k : St → R) : putH f o m k = k (Rel.setH f o m) := by
  cases f; unfold putH; simp only [natSeqK_eq, Trie.seq_eq]; rfl
theorem setC_eq (f : St) (c : ℕ) (k : St → R) : setC f c k = k { f with S := ins f.S c } := putS_eq _ _ _
theorem fresh_eq (f : St) (k : St → R) : fresh f k = k { f with G := .nil } := by cases f; rfl

theorem Rel.ins (h : Rel B f s) (c : ℕ) : Rel B { f with S := ins f.S c } (s.add c) :=
  h.add (fun _ => bit_ins _ _ _) rfl rfl rfl rfl rfl rfl

@[simp] theorem mkQ_hq (a b c) : (mkQ a b c).hq = a := by unfold mkQ; cases a <;> cases b <;> cases c <;> rfl
@[simp] theorem mkQ_bq (a b c) : (mkQ a b c).bq = b := by unfold mkQ; cases a <;> cases b <;> cases c <;> rfl
@[simp] theorem mkQ_cq (a b c) : (mkQ a b c).cq = c := by unfold mkQ; cases a <;> cases b <;> cases c <;> rfl

/-- A cell written already. -/
theorem Rel.addOld (h : Rel B f s) {c : ℕ} (hc : s.has c = true) : Rel B f (s.add c) := by
  have e : ∀ d, (s.add c).has d = s.has d := fun d => by
    rw [Rel.has_add', Bool.eq_iff_iff]
    by_cases hd : d = c
    · subst hd; simp [hc]
    · simp [hd]
  exact ⟨fun d => (h.S d).trans (e d).symm, h.O, h.H, h.cur, h.hq, h.bq, h.cq, h.res, fun d => by
    rw [e, h.gS]
    change _ ↔ _ ∨ d ∈ c :: s.aS
    rw [List.mem_cons]
    constructor
    · tauto
    · rintro (h1 | rfl | h1)
      · exact Or.inl h1
      · exact (h.gS _).mp hc
      · exact Or.inr h1, h.gO, h.gH, h.G⟩

end
end LeanVM.Compiler.ModedWalk
