/-
  LeanVM.Compiler.Sound.Keys

  What the checks of the jump tables' groups say of a run's memory.
-/

module

public import LeanVM.Compiler.Keys
public import LeanVM.Compiler.Sound.Pool

/-!
# A function finds its jump tables written

`guards_filled`: where `main`'s body has its meaning and `guardsB` holds of it, the slots of a group are written if the
group's guard is not zero.

`PStmt.semList_pre`: the meaning of a body does not change when a callee's precondition drops a fact that every call the
check allows (`callsL`) has by itself, for a `.call` from its condition cell not being zero.
-/

namespace LeanVM.Compiler

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core

@[expose] public section

variable {κ : ℕ} {Γ : Site κ} {fp : K}

/-! ## The branches that write the groups' slots -/

/-- The slots `vs` of `main`'s frame at `fp` from cell `c` on are written. -/
def SetsHold (Γ : Site κ) (fp : K) (c : ℕ) (vs : List KVal) : Prop :=
  ∀ i v, vs[i]? = some v → Holds Γ.L 0 fp (Γ.R (.set (c + i) v))

theorem sets_sem : ∀ {ps : List PStmt} {vs : List KVal} {c pos : ℕ} {N : Prop} {kj : E → E → Prop} {kret : Prop}
    {khalt : E → E → Prop}, setsB c ps vs = true → PStmt.SemList Γ fp ps pos N kj kret khalt →
      N ∧ SetsHold Γ fp c vs
  | [], [], _, _, _, _, _, _, _, h => ⟨h, fun _ _ h => by simp at h⟩
  | [], _ :: _, _, _, _, _, _, _, h, _ => by simp [setsB] at h
  | .op _ o :: ps, [], _, _, _, _, _, _, h, _ => by cases o <;> simp [setsB] at h
  | .op _ o :: ps, v :: vs, c, pos, _, _, _, _, h, hs => by
      cases o with
      | set o k =>
          simp only [setsB, Bool.and_eq_true, Nat.beq_eq] at h
          obtain ⟨rfl, hk, h⟩ := h
          obtain ⟨rfl, -⟩ := KVal.eq_of_entryEq hk
          obtain ⟨h0, hs⟩ := hs
          obtain ⟨hN, hrest⟩ := sets_sem h hs
          refine ⟨hN, fun i w hi => ?_⟩
          cases i with
          | zero => cases hi; exact h0
          | succ i =>
              have := hrest i w hi
              rwa [Nat.succ_add_eq_add_succ] at this
      | _ => simp [setsB] at h
  | .ite .. :: _, _, _, _, _, _, _, _, h, _ | .chain .. :: _, _, _, _, _, _, _, _, h, _
  | .call .. :: _, _, _, _, _, _, _, _, h, _ | .loopNext .. :: _, _, _, _, _, _, _, _, h, _
  | .dispatch .. :: _, _, _, _, _, _, _, _, h, _ | .ret .. :: _, _, _, _, _, _, _, _, h, _
  | .halt .. :: _, _, _, _, _, _, _, _, h, _ => by simp [setsB] at h

/-- An instruction that is no jump, then what follows it. -/
theorem opSem_split {o : LOp} (hj : o.isJump = false) {pos : ℕ} {N : Prop} {kj : E → E → Prop}
    (h : OpSem Γ fp o pos N kj) : Holds Γ.L (Γ.pc0 + pos) fp (Γ.R o) ∧ N := by
  cases o <;> first | exact h | cases hj

/-- The branch of a group: past it the run goes on, and where the guard is not zero the `nonzero` block's cells are
written. -/
theorem guard_sem (hl : Γ.l.PowOk) {hs : List LHint} {c bdest sfp edest one : Cell} {nz : List PStmt} {vs : List KVal} {base pos : ℕ}
    {N : Prop} {kj : E → E → Prop} {kret : Prop} {khalt : E → E → Prop} (hsfp : wd Γ.L fp sfp = ofK fp)
    (hpc : Γ.pc0 + (pos + 4 + blockSize nz) < 2 ^ 128) (hb : setsB base nz vs = true)
    (h : PStmt.Sem Γ fp (.ite hs c bdest sfp [] true edest one nz) pos N kj kret khalt) :
    N ∧ (wd Γ.L fp c ≠ 0 → SetsHold Γ fp base vs) := by
  simp only [PStmt.Sem, ↓reduceIte, PStmt.SemList] at h
  obtain ⟨hset, vc, d, f, hc, hd, hf, -, -, -, h0, h1⟩ := h
  have he : elseAt pos [] true = pos + 4 := rfl
  have hd' : d = Γ.tgt (elseAt pos [] true) := by
    rw [← holds_set_local hl (by omega) hset, wd_of_read hd]
  have hf' : f = ofK fp := by rw [← hsfp, wd_of_read hf]
  rw [wd_of_read hc]
  by_cases hv : vc = 0
  · refine ⟨?_, fun h => absurd hv h⟩
    obtain ⟨hset', vo, d', f', ho, hd2, hf2, -, -, -, g0, g1⟩ := h0 hv
    by_cases hvo : vo = 0
    · exact (sets_sem hb (g0 hvo)).1
    · exact g1 hvo (by rw [← holds_set_local hl (by omega) hset', wd_of_read hd2]) (by rw [← hsfp, wd_of_read hf2])
  · have := sets_sem hb (h1 hv hd' hf')
    exact ⟨this.1, fun _ => this.2⟩

theorem guardsB_op {S : Slots} {base : ℕ} {one : Option Cell} {g : Cell × ℕ × ℕ} {gs : List (Cell × ℕ × ℕ)}
    {hs : List LHint} {o : LOp} {ss : List PStmt} (h : guardsB S base one (g :: gs) (.op hs o :: ss) = true) :
    o.isJump = false ∧ ∃ one', guardsB S base one' (g :: gs) ss = true ∧
      (one' = one ∨ ∃ c, o = .set c (.const 1 0 0) ∧ one' = some c) := by
  obtain ⟨c, a, b⟩ := g
  unfold guardsB at h
  split at h
  · next heq =>
    cases heq
    exact ⟨rfl, _, h, .inr ⟨_, rfl, rfl⟩⟩
  · next heq =>
    cases heq
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨h.1, _, h.2, .inl rfl⟩
  · next heq => cases heq
  · cases h

/-- **The groups' slots are written where their guards are not zero.** -/
theorem guards_filled (hl : Γ.l.PowOk) {S : Slots} {base : ℕ} : ∀ {ps : List PStmt} {one : Option Cell}
    {gs : List (Cell × ℕ × ℕ)} {pos : ℕ} {N : Prop} {kj : E → E → Prop} {kret : Prop} {khalt : E → E → Prop},
    guardsB S base one gs ps = true → (∀ o, one = some o → wd Γ.L fp o = ofK fp) → fp = 1 →
      Γ.pc0 + (pos + blockSize ps) < 2 ^ 128 → PStmt.SemList Γ fp ps pos N kj kret khalt →
      ∀ g ∈ gs, wd Γ.L fp g.1 ≠ 0 → ∀ s v, g.2.1 ≤ s → s < g.2.2 → S.vals[s]? = some v →
        Holds Γ.L 0 fp (Γ.R (.set (base + s) v))
  | _, _, [], _, _, _, _, _, _, _, _, _, _ => fun _ h => nomatch h
  | [], _, _ :: _, _, _, _, _, _, h, _, _, _, _ => by simp [guardsB] at h
  | .op _ o :: ss, one, g :: gs, pos, N, kj, kret, khalt, h, ho, hfp, hpc, hs => by
      simp only [blockSize, stmtSize] at hpc
      obtain ⟨hj, one', h, hone⟩ := guardsB_op h
      have hs := opSem_split hj (show OpSem Γ fp o pos _ kj from hs)
      refine guards_filled hl h (fun c hc => ?_) hfp (by simp only [stmtSize]; omega) hs.2
      rcases hone with rfl | ⟨c', rfl, rfl⟩
      · exact ho c hc
      · cases hc
        rw [holds_set_const hs.1, word_one, hfp, ofK_one]
  | .ite hs c' bd sfp z he ed oe nz :: ss, one, (c, a, b) :: gs, pos, N, kj, kret, khalt, h, ho, hfp, hpc, hsem => by
      unfold guardsB at h
      split at h
      · next h1 => cases h1
      · next h1 => cases h1
      · next h1 =>
        cases h1
        simp only [blockSize, stmtSize, ↓reduceIte] at hpc
        simp only [Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq] at h
        obtain ⟨rfl, hone, hset, hrest⟩ := h
        obtain ⟨hN, hw⟩ := guard_sem hl (ho _ hone) (by omega) hset hsem
        intro g' hg'
        rcases List.mem_cons.mp hg' with rfl | hg'
        · intro hne s v (h1 : a ≤ s) (h2 : s < b) hv
          have := hw hne (s - a) v (by
            rw [List.getElem?_take, ite_eq_left (by omega), List.getElem?_drop, Array.getElem?_toList,
              Nat.add_sub_cancel' h1]
            exact hv)
          rwa [Nat.add_assoc, Nat.add_sub_cancel' h1] at this
        · exact guards_filled hl hrest ho hfp (by simp only [stmtSize, blockSize, ↓reduceIte]; omega) hN g' hg'
      · cases h
  | .chain .. :: _, _, _ :: _, _, _, _, _, _, h, _, _, _, _ | .call .. :: _, _, _ :: _, _, _, _, _, _, h, _, _, _, _
  | .loopNext .. :: _, _, _ :: _, _, _, _, _, _, h, _, _, _, _
  | .dispatch .. :: _, _, _ :: _, _, _, _, _, _, h, _, _, _, _
  | .ret .. :: _, _, _ :: _, _, _, _, _, _, h, _, _, _, _
  | .halt .. :: _, _, _ :: _, _, _, _, _, _, h, _, _, _, _ => by simp [guardsB] at h

/-! ## The callees' preconditions -/

/-- The function's code with other preconditions of its callees. -/
def Site.withPre (Γ : Site κ) (Pre : FnId → K → Prop) : Site κ := { Γ with Pre }

theorem CallSem.pre {Pre : FnId → K → Prop} {g : FnId} {ret : Option (Registers K)} {k k' : Prop} {d f : E}
    (hp : ∀ fp', Pre g fp' → Γ.Pre g fp') (hk : k → k') (h : CallSem Γ g ret k d f) :
    CallSem (Γ.withPre Pre) g ret k' d f :=
  fun hd hpre hr => (h hd (hp _ hpre) hr).imp_right hk

theorem JumpAt.imp {oc od of : ℕ} {fall fall' : Prop} {t t' : E → E → Prop} (h0 : fall → fall')
    (h1 : wd Γ.L fp oc ≠ 0 → ∀ d f, t d f → t' d f) (h : JumpAt Γ fp oc od of fall t) :
    JumpAt Γ fp oc od of fall' t' := by
  obtain ⟨c, d, f, hc, hd, hf, kc, kd, kf, g0, g1⟩ := h
  exact ⟨c, d, f, hc, hd, hf, kc, kd, kf, fun h => h0 (g0 h), fun h => h1 (by rwa [wd_of_read hc]) _ _ (g1 h)⟩

/-- `Pre` gives the callee's precondition at every call `ok` allows, a `.call`'s condition not being zero. -/
def CallsPre (Γ : Site κ) (fp : K) (ok : Option Cell → FnId → Bool) (Pre : FnId → K → Prop) : Prop :=
  ∀ oc g, ok oc g = true → (∀ c, oc = some c → wd Γ.L fp c ≠ 0) → ∀ fp', Pre g fp' → Γ.Pre g fp'

variable {ok : Option Cell → FnId → Bool} {Pre : FnId → K → Prop}

mutual
theorem PStmt.sem_pre (H : CallsPre Γ fp ok Pre) : ∀ (s : PStmt) {pos : ℕ} {N N' : Prop} {kj kj' : E → E → Prop} {kret : Prop}
    {khalt : E → E → Prop}, s.callsB ok = true → (N → N') → (∀ d f, kj d f → kj' d f) →
      PStmt.Sem Γ fp s pos N kj kret khalt → PStmt.Sem (Γ.withPre Pre) fp s pos N' kj' kret khalt
  | .op _ o, _, _, _, _, _, _, _, _, hN, hj, h => by
      cases o <;> first | exact JumpAt.imp hN (fun _ => hj) h | exact h.imp_right hN
  | .ite _ c b sfp z he ed one nz, _, _, _, _, _, _, _, hc, hN, hj, h => by
      simp only [PStmt.callsB, Bool.and_eq_true] at hc
      refine h.imp_right (JumpAt.imp (PStmt.semList_pre H z hc.1 ?_ hj) fun _ d f ht hd hf => ?_)
      · cases he with
        | false => exact hN
        | true => exact And.imp_right (JumpAt.imp (PStmt.semList_pre H nz hc.2 hN hj) fun _ d f ht hd hf => hN (ht hd hf))
      · have := ht hd hf
        cases he with
        | false => exact hN this
        | true => exact PStmt.semList_pre H nz hc.2 hN hj this
  | .chain _ _ _ _ _ _ _ st, _, _, _, _, _, _, _, hc, hN, _, h =>
      h.imp_right (And.imp_right (JumpAt.imp id fun _ d f => PStmt.stagesJump_pre H st hc hN d f))
  | .call _ c, _, _, _, _, _, _, _, hc, hN, _, h => by
      refine h.imp_right (JumpAt.imp (And.imp_right hN) fun hw d f ht => ?_)
      have hp := H _ _ hc fun c' h => by cases h; exact hw
      cases ht' : c.tail with
      | true => rw [ht'] at ht; exact CallSem.pre hp id ht
      | false => rw [ht'] at ht; exact CallSem.pre hp (And.imp_right hN) ht
  | .loopNext _ g _ _ _ _ _ _, _, _, _, _, _, _, _, hc, hN, _, h =>
      h.imp_right (JumpAt.imp hN fun _ _ _ => CallSem.pre (H _ _ hc fun _ h => nomatch h) id)
  | .dispatch _ gs _ _ _ _ _ _ _ _ _, _, _, _, _, _, _, _, hc, hN, _, h =>
      h.imp_right (JumpAt.imp id fun _ _ _ ht g hg =>
        CallSem.pre (H _ _ (List.all_eq_true.mp hc g hg) fun _ h => nomatch h) (And.imp_right hN) (ht g hg))
  | .ret _ _, _, _, _, _, _, _, _, _, _, _, h => h
  | .halt _ _ _, _, _, _, _, _, _, _, _, _, _, h => h

/-- **The meaning of a body asks its callees' preconditions only of the calls the check allows.** -/
theorem PStmt.semList_pre (H : CallsPre Γ fp ok Pre) : ∀ (ss : List PStmt) {pos : ℕ} {N N' : Prop} {kj kj' : E → E → Prop} {kret : Prop}
    {khalt : E → E → Prop}, callsL ok ss = true → (N → N') → (∀ d f, kj d f → kj' d f) →
      PStmt.SemList Γ fp ss pos N kj kret khalt → PStmt.SemList (Γ.withPre Pre) fp ss pos N' kj' kret khalt
  | [], _, _, _, _, _, _, _, _, hN, _, h => hN h
  | s :: ss, _, _, _, _, _, _, _, hc, hN, hj, h => by
      simp only [callsL, Bool.and_eq_true] at hc
      exact PStmt.sem_pre H s hc.1 (PStmt.semList_pre H ss hc.2 hN hj) hj h

theorem PStmt.stagesJump_pre (H : CallsPre Γ fp ok Pre) : ∀ (st : List (List (List PStmt))) {pos : ℕ} {N N' : Prop} {kret : Prop}
    {khalt : E → E → Prop}, callsSg ok st = true → (N → N') → ∀ d f,
      PStmt.StagesJump Γ fp st pos N kret khalt d f → PStmt.StagesJump (Γ.withPre Pre) fp st pos N' kret khalt d f
  | [], _, _, _, _, _, _, hN, _, _, h => fun hd hf => hN (h hd hf)
  | s :: ss, _, _, _, _, _, hc, hN, d, f, h => by
      simp only [callsSg, Bool.and_eq_true] at hc
      exact And.imp (PStmt.armsJump_pre H s hc.1 (PStmt.stagesJump_pre H ss hc.2 hN) d f)
        (PStmt.stagesJump_pre H ss hc.2 hN d f) h

theorem PStmt.armsJump_pre (H : CallsPre Γ fp ok Pre) : ∀ (as : List (List PStmt)) {pos : ℕ} {kj kj' : E → E → Prop} {kret : Prop}
    {khalt : E → E → Prop}, callsA ok as = true → (∀ d f, kj d f → kj' d f) → ∀ d f,
      PStmt.ArmsJump Γ fp as pos kj kret khalt d f → PStmt.ArmsJump (Γ.withPre Pre) fp as pos kj' kret khalt d f
  | [], _, _, _, _, _, _, _, _, _, h => h
  | a :: as, _, _, _, _, _, hc, hj, d, f, h => by
      simp only [callsA, Bool.and_eq_true] at hc
      exact And.imp (fun h hd hf => PStmt.semList_pre H a hc.1 (hj _ _) hj (h hd hf)) (PStmt.armsJump_pre H as hc.2 hj d f) h
end

end
end LeanVM.Compiler
