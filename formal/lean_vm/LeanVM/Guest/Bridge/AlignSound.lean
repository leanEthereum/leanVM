/-
  LeanVM.Guest.Bridge.AlignSound

  What the pairing's pass reads of its pending list, its hints and its table jumps, and the pairing of a hint atom with an ISA flow hint (`Pairs`).
-/

module

public import LeanVM.Guest.Bridge.AlignRun

/-!
# The pass's parts, sound

`Arr l o z`: offset `o` is recorded in `l` with the cursor of `z`. An arrival leaves the pending list only at its offset (`spanP_split`), against the cursor recorded there (`allKey_iff`). `HsInv`: the hints left are the advice's past the earlier pcs, the hints at a state's pc the advice's there (`hsInv_lookup`). A registered table jump is a `match`'s not forward in the frame (`tabReg_mem`). The pairing's pass (`CoreMode/PairSound.lean`) is sound by these.

`Pairs X a h`: the hint atom `a` compiles the ISA flow hint `h` under the cell map, what the alignment's interface (`AlignSpec.lean`) states of each offset's flow hints.
-/

namespace LeanVM.Guest.Bridge

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.Exec (natSeq natSeq_eq)
open LeanVM.Guest.Check (getF)

public section

/-- **Offset `o` recorded in `l` with the cursor of `z`.** -/
@[expose] def Arr (l : List (ℕ × Zip)) (o : ℕ) (z : Zip) : Prop := ∃ c, (o, c) ∈ l ∧ c.key = z.key

/-! ## The pending list -/

theorem spanP_split (i : ℕ) : ∀ (l : List (ℕ × Zip)) {p : ℕ × Zip}, p ∈ l →
    (p ∈ (spanP i l).1 ∧ p.1 = i) ∨ p ∈ (spanP i l).2
  | [], _, h => by simp at h
  | a :: l, p, h => by
    change (p ∈ (bif Nat.beq a.1 i then (match spanP i l with | (h, t) => (a :: h, t)) else ([], a :: l)).1 ∧ _) ∨
      p ∈ (bif Nat.beq a.1 i then (match spanP i l with | (h, t) => (a :: h, t)) else ([], a :: l)).2
    have ih := fun hp ↦ spanP_split i l (p := p) hp
    cases hb : Nat.beq a.1 i <;> simp only [Bool.cond_true, Bool.cond_false]
    · exact Or.inr h
    · generalize spanP i l = S at ih ⊢
      obtain ⟨hh, t⟩ := S
      rcases List.mem_cons.mp h with rfl | h
      · exact Or.inl ⟨List.mem_cons_self, Nat.beq_eq.mp hb⟩
      · rcases ih h with ⟨h1, h2⟩ | h1
        · exact Or.inl ⟨List.mem_cons_of_mem _ h1, h2⟩
        · exact Or.inr h1

theorem mem_insP (a : ℕ × Zip) : ∀ (l : List (ℕ × Zip)) {p : ℕ × Zip}, p = a ∨ p ∈ l → p ∈ insP a l
  | [], p, h => by
    rcases h with rfl | h
    · exact List.mem_singleton_self _
    · simp at h
  | b :: l, p, h => by
    change p ∈ (bif Nat.blt b.1 a.1 then b :: insP a l else a :: b :: l)
    cases hb : Nat.blt b.1 a.1 <;> simp only [Bool.cond_true, Bool.cond_false]
    · rcases h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ h
    · rcases h with h | h
      · exact List.mem_cons_of_mem _ (mem_insP a l (Or.inl h))
      · rcases List.mem_cons.mp h with h | h
        · exact h ▸ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (mem_insP a l (Or.inr h))

theorem mem_mergeP : ∀ (as l : List (ℕ × Zip)) {p : ℕ × Zip}, p ∈ as ∨ p ∈ l → p ∈ mergeP as l
  | [], _, _, h => h.elim (fun h ↦ by simp at h) id
  | a :: as, l, p, h => by
    change p ∈ insP a (mergeP as l)
    rcases h with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · exact mem_insP _ _ (Or.inl rfl)
      · exact mem_insP _ _ (Or.inr (mem_mergeP as l (Or.inl h)))
    · exact mem_insP _ _ (Or.inr (mem_mergeP as l (Or.inr h)))

theorem minOff_le : ∀ (tg : List (ℕ × Zip)) {p : ℕ × Zip}, p ∈ tg → minOff tg ≤ p.1
  | [], _, h => by simp at h
  | a :: tg, p, h => by
    change Nat.min a.1 (minOff tg) ≤ p.1
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.min_le_left _ _
    · exact (Nat.min_le_right _ _).trans (minOff_le tg h)

theorem allKey_iff {here : List (ℕ × Zip)} {c : Zip} : allKey here c = true ↔ ∀ p ∈ here, p.2.key = c.key := by
  simp [allKey, List.all_eq_true, keyEq_iff]

/-! ## The pass's invariant -/

/-- **The hints left are the advice's past the pcs before the state's**, by increasing pc. -/
@[expose] def HsInv (X : AlignCtx) (hs0 : List (ℕ × List Prover.Exec.Hint)) (st : St) : Prop :=
  ∃ pre, hs0 = pre ++ st.hs ∧ (∀ q ∈ pre, q.1 < X.entry + st.i) ∧ (∀ q ∈ st.hs, X.entry + st.i ≤ q.1) ∧
    pcsUp st.hs = true

theorem pcsUp_lt : ∀ {a : ℕ × List Prover.Exec.Hint} {l : List (ℕ × List Prover.Exec.Hint)},
    pcsUp (a :: l) = true → ∀ q ∈ l, a.1 < q.1
  | _, [], _, q, hq => by simp at hq
  | a, b :: l, h, q, hq => by
    simp only [pcsUp, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hq with rfl | hq
    · exact h.1
    · exact h.1.trans (pcsUp_lt h.2 q hq)

theorem pcsUp_tail {a : ℕ × List Prover.Exec.Hint} {l : List (ℕ × List Prover.Exec.Hint)}
    (h : pcsUp (a :: l) = true) : pcsUp l = true := by
  cases l with
  | nil => rfl
  | cons b l => simp only [pcsUp, Bool.and_eq_true] at h; exact h.2

theorem hsInv_step {X : AlignCtx} {hs0 : List (ℕ × List Prover.Exec.Hint)} {st : St} (h : HsInv X hs0 st)
    (st' : St) (hi : st'.i = st.i + 1) (hh : st'.hs = (hintsAt (Nat.add X.entry st.i) st.hs).2) :
    HsInv X hs0 st' := by
  obtain ⟨pre, rfl, hpre, hge, hup⟩ := h
  unfold HsInv
  rw [hi]
  cases hd : st.hs with
  | nil =>
    rw [hd] at hh
    refine ⟨pre, by rw [hh]; rfl, fun q hq ↦ by have := hpre q hq; omega, by simp [hh, hintsAt], ?_⟩
    rw [hh]; rfl
  | cons a t =>
    rw [hd] at hh hge hup
    obtain ⟨p, q⟩ := a
    change st'.hs = (bif Nat.beq p (Nat.add X.entry st.i) then (q, t) else ([], (p, q) :: t)).2 at hh
    have hp := hge (p, q) List.mem_cons_self
    cases hb : Nat.beq p (Nat.add X.entry st.i) <;> simp only [hb, Bool.cond_true, Bool.cond_false] at hh
    · have hne : p ≠ X.entry + st.i := fun e ↦ by simp [e] at hb
      refine ⟨pre, by rw [hh], fun q hq ↦ by have := hpre q hq; omega, ?_, by rw [hh]; exact hup⟩
      rw [hh]
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · simp only at hp ⊢; omega
      · have := pcsUp_lt hup r hr; simp only at hp this; omega
    · have he : p = X.entry + st.i := Nat.beq_eq.mp hb
      refine ⟨pre ++ [(p, q)], by rw [hh, List.append_assoc]; rfl, fun r hr ↦ ?_, ?_, ?_⟩
      · rcases List.mem_append.mp hr with hr | hr
        · have := hpre r hr; omega
        · rw [List.mem_singleton.mp hr]; simp only; omega
      · rw [hh]
        intro r hr
        have := pcsUp_lt hup r hr
        simp only at this
        omega
      · rw [hh]; exact pcsUp_tail hup

/-- **The hints at the state's pc are the advice's there.** -/
theorem hsInv_lookup {X : AlignCtx} {hs0 : List (ℕ × List Prover.Exec.Hint)} {st : St} (h : HsInv X hs0 st) :
    (hintsAt (Nat.add X.entry st.i) st.hs).1 = (hs0.lookup (X.entry + st.i)).getD [] := by
  obtain ⟨pre, rfl, hpre, hge, hup⟩ := h
  have hl : ∀ (pre : List (ℕ × List Prover.Exec.Hint)), (∀ q ∈ pre, q.1 < X.entry + st.i) →
      (pre ++ st.hs).lookup (X.entry + st.i) = st.hs.lookup (X.entry + st.i) := by
    intro pre hpre
    induction pre with
    | nil => rfl
    | cons a pre ih =>
      have ha := hpre a List.mem_cons_self
      rw [List.cons_append, List.lookup, show (X.entry + st.i == a.1) = false by simp; omega]
      exact ih fun q hq ↦ hpre q (List.mem_cons_of_mem _ hq)
  rw [hl pre hpre]
  cases hd : st.hs with
  | nil => rfl
  | cons a t =>
    rw [hd] at hge hup
    obtain ⟨p, q⟩ := a
    change (bif Nat.beq p (Nat.add X.entry st.i) then (q, t) else ([], (p, q) :: t)).1 = _
    cases hb : Nat.beq p (Nat.add X.entry st.i) <;> simp only [Bool.cond_true, Bool.cond_false]
    · have hne : p ≠ X.entry + st.i := fun e ↦ by simp [e] at hb
      have hp := hge (p, q) List.mem_cons_self
      have hnone : ((p, q) :: t).lookup (X.entry + st.i) = none := by
        rw [List.lookup_eq_none_iff]
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · simp only [bne_iff_ne, ne_eq]; omega
        · have := pcsUp_lt hup r hr; simp only at hp this; simp only [bne_iff_ne, ne_eq]; omega
      rw [hnone]; rfl
    · have he : p = X.entry + st.i := Nat.beq_eq.mp hb
      rw [List.lookup, show (X.entry + st.i == p) = true by simp [he]]
      rfl

/-! ## Table jumps -/

theorem fwdOff_eq {X : AlignCtx} {i t o : ℕ} (h : X.fwdOff i t = some o) : o = t - X.entry ∧ X.entry + i < t := by
  simp only [AlignCtx.fwdOff, Bool.cond_eq_ite, natSeq_eq] at h
  split at h
  · rename_i hb
    exact ⟨(Option.some.inj h).symm, Nat.blt_eq.mp hb⟩
  · cases h

theorem tabReg_mem {X : AlignCtx} {i : ℕ} {ins : OffsetInstruction} {z : Zip} {tg : List (ℕ × Zip)}
    {tabs : List (ℕ × Zip × ℕ)} {t : ℕ × Zip × ℕ} (h : t ∈ tabReg X i ins z tg tabs) :
    t ∈ tabs ∨ ∃ oc od of x arms ss a, ins = .jump oc od of ∧ z.cur = .match_ x arms :: ss ∧ tg ≠ [] ∧
      fwdJ X i oc od of = false ∧ getF X.arms od = some a ∧ t = (a.2, z, minOff tg) := by
  unfold tabReg at h
  cases ins with
  | jump oc od of =>
    cases hz : z.cur with
    | nil => simp only [hz] at h; exact Or.inl h
    | cons s ss =>
      cases s with
      | match_ x arms =>
        cases tg with
        | nil => simp only [hz] at h; exact Or.inl h
        | cons p ps =>
          simp only [hz] at h
          cases hf : fwdJ X i oc od of <;> simp only [hf, Bool.cond_true, Bool.cond_false] at h
          · cases ha : getF X.arms od with
            | none => simp only [ha] at h; exact Or.inl h
            | some a =>
              simp only [ha] at h
              rcases List.mem_cons.mp h with rfl | h
              · exact Or.inr ⟨oc, od, of, x, arms, ss, a, rfl, rfl, by simp, hf, ha, rfl⟩
              · exact Or.inl h
          · exact Or.inl h
      | _ => simp only [hz] at h; exact Or.inl h
  | _ => exact Or.inl h

/-! ## Positions -/

theorem Zip.pos_cons (up : List (ℕ × ℕ × List Stmt)) (k : ℕ) (s : Stmt) (ss : List Stmt) :
    Zip.pos ⟨up, k, s :: ss⟩ = s :: Zip.pos ⟨up, k + 1, ss⟩ := rfl

/-- A hint atom of the frame's flow compiling an ISA flow hint. -/
@[expose] def Pairs (X : AlignCtx) (a : Atom) (h : Prover.Exec.Hint) : Prop :=
  ∃ hc, a = .hint hc ∧ compiles X.locAt hc h = true

/-! ## The record -/

theorem lookup_of_desc : ∀ {l : List (ℕ × Zip)}, l.Pairwise (fun a b ↦ b.1 < a.1) → ∀ {o : ℕ} {c : Zip},
    (o, c) ∈ l → l.lookup o = some c
  | [], _, _, _, h => by simp at h
  | a :: l, hp, o, c, h => by
    rw [List.pairwise_cons] at hp
    rcases List.mem_cons.mp h with rfl | h
    · simp [List.lookup]
    · have := hp.1 _ h
      rw [List.lookup, show (o == a.1) = false by simp only at this; simp; omega]
      exact lookup_of_desc hp.2 h

theorem mem_of_lookup : ∀ {l : List (ℕ × Zip)} {o : ℕ} {c : Zip}, l.lookup o = some c → (o, c) ∈ l
  | [], _, _, h => by simp [List.lookup] at h
  | ⟨k, b⟩ :: l, o, c, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i he
      cases h
      have : o = k := by simpa using he
      rw [this]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_lookup h)

end

end LeanVM.Guest.Bridge
