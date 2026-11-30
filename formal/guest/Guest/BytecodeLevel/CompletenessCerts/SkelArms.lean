/-
  Guest.BytecodeLevel.CompletenessCerts.SkelArms

  The completeness skeleton's arms as the walk closes them: an arm's close stated as propositions,
  and the arms after the one a path takes, walked but not run, closing as it did.
-/

module

public import Guest.BytecodeLevel.CompletenessCerts.WalkedOf
public import Guest.BytecodeLevel.CompletenessCerts.SkelCnt

/-!
# Closing arms

`closeArm_ok`: what an arm's close checks and the state it leaves. Only the arm a path takes runs;
the arms after it are walked (`tailA`): each closes to the join the taken one closed to, or into the
same chained table, and the counts after the arms are at least the taken one's (`closePicked`), or
those at the jump if the arms are counted apart. The block count only grows (`nbS`, `nbL`, `nbA`).
-/

namespace LeanVM.Guest.BytecodeLevel.CompletenessCerts

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Parameters

@[expose] public section

variable {X : SX}

/-! ## The block count grows -/

theorem closeArm_nb {st st' : SkSt} {P : Pend} {ps : List Pend} (h : closeArm X st P ps = some st') :
    st.nb ≤ st'.nb := by
  rcases (closeArm_eff h).2.2 with ⟨-, -, h1, -⟩ | ⟨-, -, h1, -⟩ <;> omega

mutual
theorem nbS : ∀ {c : Local.Ctx} {p : ℕ} {st st' : SkSt} {s : Stmt}, SkS X c p st s st' → st.nb ≤ st'.nb
  | _, _, _, _, _, .atom h => (atomStep_eff h).2.1.ge
  | _, _, _, _, _, .ctl hs h => (leafCtl_eff hs h).2.1.ge
  | _, _, _, _, _, .ite h ha => by
    have := (branch_eff h (by simp [LeafCtl]) fun _ h ↦ Stmt.noConfusion h).2.1
    have := nbA ha
    omega
  | _, _, _, _, _, .match_ h ha => by
    have := (branch_eff h (by simp [LeafCtl]) fun _ h ↦ Stmt.noConfusion h).2.1
    have := nbA ha
    omega

theorem nbL : ∀ {c : Local.Ctx} {p : ℕ} {st st' : SkSt} {ss : List Stmt}, SkL X c p st ss st' → st.nb ≤ st'.nb
  | _, _, _, _, _, .nil => le_rfl
  | _, _, _, _, _, .cons h1 h2 => (nbS h1).trans (nbL h2)

theorem nbA : ∀ {t a : ℕ} {st st' : SkSt} {bs : List (List Stmt)}, SkA X t a st bs st' → st.nb ≤ st'.nb
  | _, _, _, _, _, .nil => le_rfl
  | _, _, _, _, _, .cons hL _ _ hN hrest => ((nbL hL).trans (closeArm_nb hN)).trans (nbA hrest)
end

/-! ## An arm's close -/

/-- **An arm closes** (`closeArm`), by its current segment, the arm's own or the join's already: the
arm's counts `ca`, its join `J + 1` (`0`: a chained table jump, `ch`), no chained `match` pending, the
branch's join and kind of close kept, within its cap; then the walk goes on after the branch, at the
chained table or at the join's segment, or the next arm opens. -/
theorem closeArm_ok {st st' : SkSt} {P : Pend} {ps : List Pend} (h : closeArm X st P ps = some st') :
    ∃ ca J ch, (bif Nat.beq (sBlk (segR X.D st.si)) st.B then cAdd st.c (sCnt (segR X.D st.si)) else some st.c) =
        some ca ∧
      J = (bif Nat.beq (sBlk (segR X.D st.si)) st.B then
        (bif Nat.beq (sExit (segR X.D st.si)) Local.exTbl then 0 else sJoin (segR X.D st.si))
        else sStart (segR X.D st.si) + 1) ∧
      ch = (Nat.beq (sBlk (segR X.D st.si)) st.B && Nat.beq (sExit (segR X.D st.si)) Local.exTbl) ∧
      st.ch = false ∧ (ch = true ∨ J ≠ 0) ∧ (P.k = 0 ∨ P.ch = ch) ∧ (P.J = 0 ∨ P.J = J) ∧
      (P.cnt = true → cLe ca (cOfL (P.caps.headD [])) = true) ∧ (ch = true → P.chn ≠ 0) ∧
      ((P.left = 0 ∧ st'.stk = ps ∧ st'.ch = ch ∧ (ch = true → st'.cn = P.chn) ∧
          (ch = false → sStart (segR X.D st'.si) + 1 = J) ∧ st'.c = bif P.cnt then P.cj else cMax P.cm ca) ∨
        (P.left ≠ 0 ∧ ∃ P', st'.stk = P' :: ps ∧ P'.left = P.left - 1 ∧ P'.k = P.k + 1 ∧ P'.ch = ch ∧ P'.J = J ∧
          P'.cm = cMax P.cm ca ∧ P'.cnt = P.cnt ∧ P'.cj = P.cj ∧ P'.chn = P.chn)) := by
  obtain ⟨ca, J, ch, hca, hJ, hch, hb, hc⟩ := closeArmB_spec (closeArm_spec h)
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, -⟩ := by simpa only [Bool.and_eq_true] using hb
  refine ⟨ca, J, ch, hca, hJ, hch, by simpa using h1, ?_, ?_, ?_, fun hc ↦ by simpa [hc] using h5,
    fun hc e ↦ by simp [hc, e] at h6, ?_⟩
  · rcases Bool.or_eq_true _ _ |>.mp h2 with h | h
    · exact .inl h
    · exact .inr fun e ↦ by simp [e] at h
  · rcases Bool.or_eq_true _ _ |>.mp h3 with h | h
    · exact .inl (Nat.eq_of_beq_eq_true h)
    · exact .inr (beq_iff_eq.mp h)
  · rcases Bool.or_eq_true _ _ |>.mp h4 with h | h
    · exact .inl (Nat.eq_of_beq_eq_true h)
    · exact .inr (Nat.eq_of_beq_eq_true h)
  · rcases hc with ⟨hl, rfl, rfl⟩ | ⟨hl, rfl, hs, rfl⟩ | ⟨hl, -, -, -, -, rfl⟩
    · exact .inl ⟨hl, rfl, rfl, fun _ ↦ rfl, fun h ↦ (by cases h), rfl⟩
    · exact .inl ⟨hl, rfl, rfl, fun h ↦ (by cases h), fun _ ↦ hs, rfl⟩
    · exact .inr ⟨hl, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## The arms after the taken one -/

/-- **After a branch's arms**, the pend `P` of the last closed so far popped: the walk at the chained
table the arms jump into, or at the join's segment, the counts those at the jump if the arms are
counted apart, else at least `P`'s most. -/
def ArmsEnd (X : SX) (P : Pend) (ps : List Pend) (st : SkSt) : Prop :=
  st.stk = ps ∧ st.ch = P.ch ∧ (P.ch = true → st.cn = P.chn) ∧ (P.ch = false → sStart (segR X.D st.si) + 1 = P.J) ∧
    (P.cnt = true → st.c = P.cj) ∧ (P.cnt = false → ∀ op, cnt P.cm op ≤ cnt st.c op)

theorem cnt_le_cMax_l (a b : ℕ) (op : Opcode) : cnt a op ≤ cnt (cMax a b) op := by rw [cnt_cMax]; omega

theorem cnt_le_cMax_r (a b : ℕ) (op : Opcode) : cnt b op ≤ cnt (cMax a b) op := by rw [cnt_cMax]; omega

/-- **The arms after the taken one close as it did**: the walk of the arms `bs`, the pend `P` of the
arms closed so far on top, ends after the branch as `P` says. -/
theorem tailA : ∀ (bs : List (List Stmt)) {t a : ℕ} {N st' : SkSt}, SkA X t a N bs st' →
    ∀ {P : Pend} {ps : List Pend}, N.stk = P :: ps → P.left + 1 = bs.length → P.k ≠ 0 →
      (P.ch = false → P.J ≠ 0) → ArmsEnd X P ps st'
  | [], _, _, _, _, _, _, _, _, hl, _, _ => by simp at hl
  | b :: bs, _, _, N, st', h, P, ps, hs, hl, hk, hJ => by
    cases h with
    | cons hL hZ _ hN hrest =>
    rw [stkL hL, hs] at hZ
    obtain ⟨rfl, rfl⟩ := List.cons.inj hZ
    obtain ⟨ca, J, ch, -, -, -, -, hcJ, hkc, hPJ, -, -, hc⟩ := closeArm_ok hN
    have hch : P.ch = ch := hkc.resolve_left hk
    have hJ' : P.ch = false → P.J = J := fun h0 ↦ hPJ.resolve_left (hJ h0)
    rcases hc with ⟨hl0, h1, h2, h3, h4, h5⟩ | ⟨hl0, P', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    · obtain rfl : bs = [] := List.eq_nil_of_length_eq_zero (by simp at hl; omega)
      cases hrest
      refine ⟨h1, h2.trans hch.symm, fun h ↦ h3 (hch ▸ h), fun h ↦ by rw [h4 (hch ▸ h), hJ' h], fun h ↦ by
        rw [h5, h, Bool.cond_true], fun h op ↦ by rw [h5, h, Bool.cond_false]; exact cnt_le_cMax_l _ _ _⟩
    · obtain ⟨b', bs', rfl⟩ : ∃ b' bs', bs = b' :: bs' := by
        cases bs with
        | nil => simp at hl; omega
        | cons b' bs' => exact ⟨b', bs', rfl⟩
      obtain ⟨e1, e2, e3, e4, e5, e6⟩ := tailA (b' :: bs') hrest h1 (by simp at hl ⊢; omega) (by omega)
        (fun h ↦ by rw [h5]; rcases hcJ with h' | h'
                    · rw [← h4, h] at h'; cases h'
                    · exact h')
      refine ⟨e1, by rw [e2, h4, hch], fun h ↦ by rw [e3 (by rw [h4, ← hch]; exact h), h9], fun h ↦ by
        rw [e4 (by rw [h4, ← hch]; exact h), h5, hJ' h], fun h ↦ by rw [e5 (by rw [h7]; exact h), h8], fun h op ↦ ?_⟩
      have := e6 (by rw [h7]; exact h) op
      rw [h6] at this
      exact (cnt_le_cMax_l _ _ _).trans this

/-- **The taken arm's close, then the arms after it**: its counts `ca`, its join `J + 1` or chained
table jump (`ch`); after the branch, the walk at that table or at the join's segment, the counts
those at the jump if the arms are counted apart, else at least `ca`. -/
theorem closePicked {Z N st' : SkSt} {P : Pend} {ps : List Pend} {t a : ℕ} {bs : List (List Stmt)}
    (hN : closeArm X Z P ps = some N) (hrest : SkA X t a N bs st') (hl : P.left = bs.length) :
    ∃ ca J ch, (bif Nat.beq (sBlk (segR X.D Z.si)) Z.B then cAdd Z.c (sCnt (segR X.D Z.si)) else some Z.c) =
        some ca ∧
      J = (bif Nat.beq (sBlk (segR X.D Z.si)) Z.B then
        (bif Nat.beq (sExit (segR X.D Z.si)) Local.exTbl then 0 else sJoin (segR X.D Z.si))
        else sStart (segR X.D Z.si) + 1) ∧
      ch = (Nat.beq (sBlk (segR X.D Z.si)) Z.B && Nat.beq (sExit (segR X.D Z.si)) Local.exTbl) ∧
      Z.ch = false ∧ (P.cnt = true → cLe ca (cOfL (P.caps.headD [])) = true) ∧ (ch = true → P.chn ≠ 0) ∧
      st'.stk = ps ∧ st'.ch = ch ∧ (ch = true → st'.cn = P.chn) ∧ (ch = false → J ≠ 0 ∧ sStart (segR X.D st'.si) + 1 = J) ∧
      (P.cnt = true → st'.c = P.cj) ∧ (P.cnt = false → ∀ op, cnt ca op ≤ cnt st'.c op) := by
  obtain ⟨ca, J, ch, hca, hJ, hch, hZ, hcJ, -, -, hcap, hchn, hc⟩ := closeArm_ok hN
  have hJ0 : ch = false → J ≠ 0 := fun h ↦ hcJ.resolve_left (by rw [h]; exact Bool.false_ne_true)
  refine ⟨ca, J, ch, hca, hJ, hch, hZ, hcap, hchn, ?_⟩
  rcases hc with ⟨hl0, h1, h2, h3, h4, h5⟩ | ⟨hl0, P', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  · obtain rfl : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    cases hrest
    exact ⟨h1, h2, h3, fun h ↦ ⟨hJ0 h, h4 h⟩, fun h ↦ by rw [h5, h, Bool.cond_true], fun h op ↦ by
      rw [h5, h, Bool.cond_false]; exact cnt_le_cMax_r _ _ _⟩
  · obtain ⟨e1, e2, e3, e4, e5, e6⟩ := tailA bs hrest h1 (by omega) (by omega) (fun h ↦ by rw [h5]; exact hJ0 (h4 ▸ h))
    refine ⟨e1, by rw [e2, h4], fun h ↦ by rw [e3 (by rw [h4]; exact h), h9], fun h ↦ ⟨hJ0 h, by
      rw [e4 (by rw [h4]; exact h), h5]⟩, fun h ↦ by rw [e5 (by rw [h7]; exact h), h8], fun h op ↦ ?_⟩
    have := e6 (by rw [h7]; exact h) op
    rw [h6] at this
    exact (cnt_le_cMax_r _ _ _).trans this

end
end LeanVM.Guest.BytecodeLevel.CompletenessCerts
