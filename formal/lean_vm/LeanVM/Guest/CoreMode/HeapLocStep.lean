/-
  LeanVM.Guest.CoreMode.HeapLocStep

  The lean heap walk's items one by one: what each takes, the counters it moves and what it expects next.
-/

module

public import LeanVM.Guest.CoreMode.HeapLocFrame
public import LeanVM.Guest.CoreMode.HeapLocDec

/-!
# One item

`HLoc.one` (`HeapLoc.lean`) takes one item at a position, by what the previous one expects and its kind. Here, its
outcomes as views (`OneV`, `StmtV`, `CallV`, `CallIfV`, `RetV`, `LoopRetV`, `PreV`), each constructor a case of the
checker with the fields it checked, and:

* `one_ctr`: an item moves each counter of `W`, `R`, `F`, `E`, `A`, `PF`, `Q`, `EQ` by at most one: one of them
  (`Bump`), or, a read defining an `E` row, those of `W` and `E`;
* `Path`: the items of a position so far, from the walk's counters; `steps_row`: the item of a chain that defines a
  row of a table, between the counters at the chain's ends, with the items before it and after it.
-/

namespace LeanVM.Guest.CoreMode.HLoc

open LeanVM.Guest.Core LeanVM.Guest.Local
open LeanVM.Guest.Exec (natSeq natSeq_eq)

@[expose] public noncomputable section

theorem cond_none {α : Type} {b : Bool} {x : Option α} {r : α} (h : cond b x none = some r) :
    b = true ∧ x = some r := by
  cases b
  · cases h
  · exact ⟨rfl, h⟩

theorem cond_some {α : Type} {b : Bool} {a r : α} (h : cond b (some a) none = some r) : b = true ∧ a = r := by
  obtain ⟨h1, h2⟩ := cond_none h
  exact ⟨h1, Option.some.inj h2⟩

theorem cond_or {α : Type} {b : Bool} {x y : Option α} {r : α} (h : cond b x y = some r) :
    (b = true ∧ x = some r) ∨ (b = false ∧ y = some r) := by
  cases b
  · exact .inr ⟨rfl, h⟩
  · exact .inl ⟨rfl, h⟩

theorem bseq_eq {α : Type} (b : Bool) (k : Bool → α) : bseq b k = k b := by cases b <;> rfl

theorem beq_f {a b : ℕ} (h : Nat.beq a b = false) : a ≠ b := fun e ↦ by rw [e, Nat.beq_refl] at h; cases h

theorem Cur.setPa_eq (cu : Cur) (pa : List CCell) :
    cu.setPa pa =
      ⟨pa, cu.ra, cu.pb, cu.ib, cu.rb, cu.jb, cu.mb, cu.kb, cu.pp, cu.qa, cu.fb, cu.jf, cu.qb, cu.jq⟩ := by
  cases cu; rfl

theorem Cur.setRa_eq (cu : Cur) (ra : List CRun) :
    cu.setRa ra =
      ⟨cu.pa, ra, cu.pb, cu.ib, cu.rb, cu.jb, cu.mb, cu.kb, cu.pp, cu.qa, cu.fb, cu.jf, cu.qb, cu.jq⟩ := by
  cases cu; rfl

theorem Cur.setPb_eq (cu : Cur) (pb : List CCell) (ib : ℕ) :
    cu.setPb pb ib =
      ⟨cu.pa, cu.ra, pb, ib, cu.rb, cu.jb, cu.mb, cu.kb, cu.pp, cu.qa, cu.fb, cu.jf, cu.qb, cu.jq⟩ := by
  cases cu; rfl

theorem Cur.setRb_eq (cu : Cur) (rb : List CRun) (jb : ℕ) :
    cu.setRb rb jb =
      ⟨cu.pa, cu.ra, cu.pb, cu.ib, rb, jb, cu.mb, cu.kb, cu.pp, cu.qa, cu.fb, cu.jf, cu.qb, cu.jq⟩ := by
  cases cu; rfl

theorem Cur.setMb_eq (cu : Cur) (mb : List (ℕ × CCell)) (kb : ℕ) :
    cu.setMb mb kb =
      ⟨cu.pa, cu.ra, cu.pb, cu.ib, cu.rb, cu.jb, mb, kb, cu.pp, cu.qa, cu.fb, cu.jf, cu.qb, cu.jq⟩ := by
  cases cu; rfl

theorem Cur.setPp_eq (cu : Cur) (pp : List (CCell × List ℕ)) :
    cu.setPp pp =
      ⟨cu.pa, cu.ra, cu.pb, cu.ib, cu.rb, cu.jb, cu.mb, cu.kb, pp, cu.qa, cu.fb, cu.jf, cu.qb, cu.jq⟩ := by
  cases cu; rfl

theorem Cur.setQa_eq (cu : Cur) (qa : List (CRun × List ℕ)) :
    cu.setQa qa =
      ⟨cu.pa, cu.ra, cu.pb, cu.ib, cu.rb, cu.jb, cu.mb, cu.kb, cu.pp, qa, cu.fb, cu.jf, cu.qb, cu.jq⟩ := by
  cases cu; rfl

theorem Cur.setFb_eq (cu : Cur) (fb : List (CCell × List ℕ)) (jf : ℕ) :
    cu.setFb fb jf =
      ⟨cu.pa, cu.ra, cu.pb, cu.ib, cu.rb, cu.jb, cu.mb, cu.kb, cu.pp, cu.qa, fb, jf, cu.qb, cu.jq⟩ := by
  cases cu; rfl

theorem Cur.setQb_eq (cu : Cur) (qb : List (CRun × List ℕ)) (jq : ℕ) :
    cu.setQb qb jq =
      ⟨cu.pa, cu.ra, cu.pb, cu.ib, cu.rb, cu.jb, cu.mb, cu.kb, cu.pp, cu.qa, cu.fb, cu.jf, qb, jq⟩ := by
  cases cu; rfl

theorem Cur.done_spec {cu : Cur} (h : cu.done = true) : cu.pa = [] ∧ cu.ra = [] ∧ cu.pp = [] ∧ cu.qa = [] := by
  simp only [Cur.done, Bool.and_eq_true, List.isEmpty_iff] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem Cur.done_of {cu : Cur} (h1 : cu.pa = []) (h2 : cu.ra = []) (h3 : cu.pp = []) (h4 : cu.qa = []) :
    cu.done = true := by
  simp [Cur.done, h1, h2, h3, h4]

/-! ## The views -/

theorem map_some {α β : Type} {f : α → β} {o : Option α} {r : β} (h : o.map f = some r) : ∃ a, o = some a ∧ f a = r :=
    by
  cases o with
  | none => cases h
  | some a => exact ⟨a, rfl, Option.some.inj h⟩

/-- **A needed point, run, pointer fact or pointer run's item** (`preItem`). -/
inductive PreV (sl : ℕ → Option (ℕ × ℕ)) (cn : Cn) (cu : Cur) (x k : ℕ) : Cn → Cur → Ex → Prop
  | pt {s : CCell} {pa : List CCell} {e : Ex} : cu.pa = s :: pa → k = 7 → fld x 169 18446744073709551616 = 1 →
      fld x 149 1048576 = 1048575 →
      sigCellX sl s (fld x 297 16) (fld x 109 1048576) (fld x 129 1048576) (fld x 25 18446744073709551616)
        (.wit (fld x 25 18446744073709551616)) = some e →
      PreV sl cn cu x k cn (cu.setPa pa) e
  | run {s : CRun} {ra : List CRun} {e : Ex} : cu.pa = [] → cu.ra = s :: ra → k = 19 → fld x 297 16 = 0 →
      sigRun sl s x (.witR (fld x 25 18446744073709551616) s.stride (fld x 169 18446744073709551616)
        (fld x 233 18446744073709551616) .none) = some e →
      PreV sl cn cu x k cn (cu.setRa ra) e
  | pf {s : CCell} {offs : List ℕ} {pp : List (CCell × List ℕ)} {e : Ex} : cu.pa = [] → cu.ra = [] →
      cu.pp = (s, offs) :: pp → k = 12 → fld x 369 1048576 = rngOf offs →
      sigCellX sl s (fld x 297 16) (fld x 109 1048576) (fld x 129 1048576) (fld x 25 18446744073709551616)
        (pfuEx x .none) = some e →
      PreV sl cn cu x k cn (cu.setPp pp) e
  | q {s : CRun} {offs : List ℕ} {qa : List (CRun × List ℕ)} {e : Ex} : cu.pa = [] → cu.ra = [] → cu.pp = [] →
      cu.qa = (s, offs) :: qa → k = 19 → fld x 297 16 = 2 →
      sigRun sl s x (.witQ (fld x 25 18446744073709551616) s.stride (fld x 169 18446744073709551616)
        (fld x 233 18446744073709551616) (qNeed offs)) = some e →
      PreV sl cn cu x k cn (cu.setQa qa) e
  | kill : k = 18 → fld x 297 16 = 6 →
      PreV sl cn cu x k cn ((((cu.setPa []).setRa []).setPp []).setQa []) .none

theorem preItem_view {sl : ℕ → Option (ℕ × ℕ)} {cn : Cn} {cu : Cur} {x k : ℕ} {cn' : Cn} {cu' : Cur} {e : Ex}
    (h : preItem sl cn cu x k = some (cn', cu', e)) : PreV sl cn cu x k cn' cu' e := by
  unfold preItem at h
  rcases cond_or h with ⟨hk, h⟩ | ⟨-, h⟩
  · simp only [Bool.and_eq_true] at hk
    cases h
    exact .kill (beq_t hk.1) (beq_t hk.2)
  split at h
  · rename_i s pa hpa
    obtain ⟨h1, h⟩ := cond_none h
    simp only [Bool.and_eq_true] at h1
    obtain ⟨e', he, h⟩ := map_some h
    cases h
    exact .pt hpa (beq_t h1.1.1) (beq_t h1.1.2) (beq_t h1.2) he
  · rename_i hpa
    split at h
    · rename_i s ra hra
      obtain ⟨h1, h⟩ := cond_none h
      simp only [Bool.and_eq_true] at h1
      obtain ⟨e', he, h⟩ := map_some h
      cases h
      exact .run hpa hra (beq_t h1.1) (beq_t h1.2) he
    · rename_i hra
      split at h
      · rename_i s offs pp hpp
        obtain ⟨h1, h⟩ := cond_none h
        simp only [Bool.and_eq_true] at h1
        obtain ⟨e', he, h⟩ := map_some h
        cases h
        exact .pf hpa hra hpp (beq_t h1.1) (beq_t h1.2) he
      · rename_i hpp
        split at h
        · rename_i s offs qa hqa
          obtain ⟨h1, h⟩ := cond_none h
          simp only [Bool.and_eq_true] at h1
          obtain ⟨e', he, h⟩ := map_some h
          cases h
          exact .q hpa hra hpp hqa (beq_t h1.1) (beq_t h1.2) he
        · cases h

/-- **A call's item** (`callItem`). -/
inductive CallV (q : ℕ) (c : Ctx) (cn : Cn) (cu : Cur) (x k : ℕ) (args rets : List V) (retM : List (ℕ × CCell))
    (retEq : List (CCell × CCell)) (ga : List CCell) : Cn → Cur → Ex → Prop
  | pre {cn' : Cn} {cu' : Cur} {e : Ex} : PreV (gSlot args ga) cn cu x k cn' cu' e →
      CallV q c cn cu x k args rets retM retEq ga cn' cu' e
  | post {s : CCell} {pb : List CCell} {e : Ex} : cu.done = true → k = 7 →
      skipTo cu.pb cu.ib (fld x 369 1048576) = some (s, pb) → fld x 169 18446744073709551616 = 0 →
      fld x 149 1048576 = cn.nW → fld x 233 18446744073709551616 = defSc q c → fld x 305 18446744073709551616 = 0 →
      sigCellX (callSlot args rets retM) s (fld x 297 16) (fld x 109 1048576) (fld x 129 1048576)
        (fld x 25 18446744073709551616) .none = some e →
      CallV q c cn cu x k args rets retM retEq ga (cn.setW (cn.nW + 1)) (cu.setPb pb (fld x 369 1048576 + 1)) e
  | postR {s : CRun} {rb : List CRun} {e : Ex} : cu.done = true → k = 19 → fld x 297 16 = 1 →
      skipTo cu.rb cu.jb (fld x 369 1048576) = some (s, rb) →
      sigRun (callSlot args rets retM) s x (.rdef (fld x 25 18446744073709551616) s.stride
        (fld x 169 18446744073709551616) (fld x 233 18446744073709551616)) = some e →
      CallV q c cn cu x k args rets retM retEq ga cn (cu.setRb rb (fld x 369 1048576 + 1)) e
  | postQ {s : CRun} {offs : List ℕ} {qb : List (CRun × List ℕ)} {e : Ex} : cu.done = true → k = 19 →
      fld x 297 16 ≠ 1 → skipTo cu.qb cu.jq (fld x 369 1048576) = some ((s, offs), qb) → fld x 297 16 = 3 →
      sigRun (callSlot args rets retM) s x (.qdef (fld x 25 18446744073709551616) s.stride
        (fld x 169 18446744073709551616) (fld x 233 18446744073709551616) (rngGot offs)) = some e →
      CallV q c cn cu x k args rets retM retEq ga cn (cu.setQb qb (fld x 369 1048576 + 1)) e
  | postP {s : CCell} {offs : List ℕ} {fb : List (CCell × List ℕ)} {e : Ex} : cu.done = true → k = 28 →
      skipTo cu.fb cu.jf (fld x 369 1048576) = some ((s, offs), fb) →
      fld x 169 18446744073709551616 = rngGot offs → fld x 149 1048576 = cn.nPF →
      fld x 233 18446744073709551616 = defSc q c →
      sigCellX (callSlot args rets retM) s (fld x 297 16) (fld x 109 1048576) (fld x 129 1048576)
        (fld x 25 18446744073709551616) .none = some e → fld x 301 16 ≠ 1 →
      CallV q c cn cu x k args rets retM retEq ga (cn.setPF (cn.nPF + 1)) (cu.setFb fb (fld x 369 1048576 + 1)) e
  | eqd {a b : CCell} {e : Ex} : cu.done = true → k = 28 → fld x 301 16 = 1 →
      nth retEq (fld x 369 1048576) = some (a, b) → b.bases = [] → fld x 169 18446744073709551616 = b.off →
      fld x 149 1048576 = cn.nEQ → fld x 233 18446744073709551616 = defSc q c →
      sigCellX (callSlot args rets retM) a (fld x 297 16) (fld x 109 1048576) (fld x 129 1048576)
        (fld x 25 18446744073709551616) .none = some e →
      CallV q c cn cu x k args rets retM retEq ga (cn.setEQ (cn.nEQ + 1)) cu e
  | retM {j : ℕ} {s : CCell} {mb : List (ℕ × CCell)} {v : V} {e : Ex} : cu.done = true → k = 20 →
      skipTo cu.mb cu.kb (fld x 369 1048576) = some ((j, s), mb) → nth rets j = some v →
      fld x 89 1048576 = cn.nE → fld x 233 18446744073709551616 = defSc q c →
      vIs v (fld x 169 18446744073709551616) = true →
      sigCellX (argSlot args) s (fld x 297 16) (fld x 305 18446744073709551616) (fld x 129 1048576)
        (fld x 25 18446744073709551616) .none = some e →
      CallV q c cn cu x k args rets retM retEq ga (cn.setE (cn.nE + 1)) (cu.setMb mb (fld x 369 1048576 + 1)) e
  | deadW : k = 18 → fld x 297 16 = 7 → fld x 233 18446744073709551616 = defSc q c → fld x 301 16 = 0 →
      fld x 89 1048576 = cn.nW → CallV q c cn cu x k args rets retM retEq ga (cn.setW (cn.nW + 1)) cu .none
  | deadR : k = 18 → fld x 297 16 = 7 → fld x 233 18446744073709551616 = defSc q c → fld x 301 16 = 1 →
      fld x 89 1048576 = cn.nR → CallV q c cn cu x k args rets retM retEq ga (cn.setR (cn.nR + 1)) cu .none
  | drun : k = 21 → fld x 301 16 = 1 → fld x 89 1048576 = cn.nR →
      fld x 305 18446744073709551616 = defSc q c →
      CallV q c cn cu x k args rets retM retEq ga (cn.setR (cn.nR + 1)) cu
        (.witR (fld x 25 18446744073709551616) (fld x 129 1048576) (fld x 169 18446744073709551616)
          (fld x 233 18446744073709551616) .none)

theorem callItem_view {q : ℕ} {c : Ctx} {cn : Cn} {cu : Cur} {x k : ℕ} {args rets : List V}
    {retM : List (ℕ × CCell)} {retEq : List (CCell × CCell)} {ga : List CCell} {cn' : Cn} {cu' : Cur} {e : Ex}
    (h : callItem q c args rets retM retEq ga cn cu x k = some (cn', cu', e)) :
    CallV q c cn cu x k args rets retM retEq ga cn' cu' e := by
  unfold callItem at h
  rcases cond_or h with ⟨hk, h⟩ | ⟨hk18, h⟩
  · simp only [Bool.and_eq_true] at hk
    unfold deadItem at h
    obtain ⟨hX, h⟩ := cond_none h
    have h7 : Nat.beq (fld x 297 16) 7 = true ∧ Nat.beq (fld x 233 18446744073709551616) (defSc q c) = true :=
      ⟨hk.2, hX⟩
    replace hk := hk.1
    rcases cond_or h with ⟨h0, h⟩ | ⟨-, h⟩
    · simp only [Bool.and_eq_true] at h0
      cases h
      rw [beq_t h0.2]
      exact .deadW (beq_t hk) (beq_t h7.1) (beq_t h7.2) (beq_t h0.1) (beq_t h0.2)
    · obtain ⟨h1, h⟩ := cond_some h
      simp only [Bool.and_eq_true] at h1
      cases h
      rw [beq_t h1.2]
      exact .deadR (beq_t hk) (beq_t h7.1) (beq_t h7.2) (beq_t h1.1) (beq_t h1.2)
  rcases cond_or h with ⟨hk, h⟩ | ⟨hk21, h⟩
  · unfold drunItem at h
    obtain ⟨h1, h⟩ := cond_some h
    simp only [Bool.and_eq_true] at h1
    cases h
    rw [beq_t h1.1.2]
    exact .drun (beq_t hk) (beq_t h1.1.1) (beq_t h1.1.2) (beq_t h1.2)
  rcases cond_or h with ⟨hd, h⟩ | ⟨-, h⟩
  · rcases cond_or h with ⟨hk, h⟩ | ⟨hk, h⟩
    · split at h
      · rename_i s pb hs
        obtain ⟨h1, h⟩ := cond_none h
        simp only [Bool.and_eq_true] at h1
        obtain ⟨e', he, h⟩ := map_some h
        cases h
        rw [beq_t h1.1.1.2]
        exact .post hd (beq_t hk) hs (beq_t h1.1.1.1) (beq_t h1.1.1.2) (beq_t h1.2) (beq_t h1.1.2) he
      · cases h
    rcases cond_or h with ⟨hk', h⟩ | ⟨hk', h⟩
    · rcases cond_or h with ⟨hl, h⟩ | ⟨hl, h⟩
      · split at h
        · rename_i s rb hs
          obtain ⟨e', he, h⟩ := map_some h
          cases h
          exact .postR hd (beq_t hk') (beq_t hl) hs he
        · cases h
      · split at h
        · rename_i s offs qb hs
          obtain ⟨h1, h⟩ := cond_none h
          obtain ⟨e', he, h⟩ := map_some h
          cases h
          exact .postQ hd (beq_t hk') (beq_f hl) hs (beq_t h1) he
        · cases h
    rcases cond_or h with ⟨hq, h⟩ | ⟨hq, h⟩
    · simp only [Bool.and_eq_true] at hq
      split at h
      · rename_i a b hab
        obtain ⟨h1, h⟩ := cond_none h
        simp only [Bool.and_eq_true, List.isEmpty_iff] at h1
        obtain ⟨e', he, h⟩ := map_some h
        cases h
        rw [beq_t h1.1.2]
        exact .eqd hd (beq_t hq.1) (beq_t hq.2) hab h1.1.1.1 (beq_t h1.1.1.2) (beq_t h1.1.2) (beq_t h1.2) he
      · cases h
    rcases cond_or h with ⟨hk'', h⟩ | ⟨hk'', h⟩
    · split at h
      · rename_i s offs fb hs
        obtain ⟨h1, h⟩ := cond_none h
        simp only [Bool.and_eq_true] at h1
        obtain ⟨e', he, h⟩ := map_some h
        cases h
        rw [beq_t h1.1.2]
        exact .postP hd (beq_t hk'') hs (beq_t h1.1.1) (beq_t h1.1.2) (beq_t h1.2) he fun h1 ↦ by
          rw [beq_t hk'', h1] at hq; cases hq
      · cases h
    obtain ⟨hk3, h⟩ := cond_none h
    split at h
    · rename_i j s mb hs
      split at h
      · rename_i v hv
        obtain ⟨h1, h⟩ := cond_none h
        simp only [Bool.and_eq_true] at h1
        obtain ⟨e', he, h⟩ := map_some h
        cases h
        rw [beq_t h1.1.1]
        exact .retM hd (beq_t hk3) hs hv (beq_t h1.1.1) (beq_t h1.1.2) h1.2 he
      · cases h
    · cases h
  · exact .pre (preItem_view h)

/-- **A conditional call's item** (`callIfItem`). -/
inductive CallIfV (cn : Cn) (cu : Cur) (x k : ℕ) (cv : V) (args : List V) (ga : List CCell) : Cn → Cur → Ex → Prop
  | pre {cn' : Cn} {cu' : Cur} {e : Ex} : PreV (gSlot args ga) cn cu x k cn' cu' e →
      CallIfV cn cu x k cv args ga cn' cu' e
  | sum : cu.done = true → k = 25 → cn.s = 0 → vIs cv (fld x 25 18446744073709551616 % 2097152) = true →
      CallIfV cn cu x k cv args ga
        (cn.setS (1 + fld x 169 18446744073709551616 + fld x 233 18446744073709551616 * 18446744073709551616)) cu .none
  | run {s : CRun} {rb : List CRun} {e : Ex} : cu.done = true → k = 19 → fld x 297 16 = 1 → cn.s ≠ 0 →
      (cn.s = 1 + fld x 169 18446744073709551616 + fld x 233 18446744073709551616 * 18446744073709551616 ∨
        cn.s = 1 + fld x 233 18446744073709551616 + fld x 169 18446744073709551616 * 18446744073709551616) →
      skipTo cu.rb cu.jb (fld x 369 1048576) = some (s, rb) →
      sigRun (argSlot args) s x (.rdef (fld x 25 18446744073709551616) s.stride (fld x 169 18446744073709551616)
        (fld x 233 18446744073709551616)) = some e →
      CallIfV cn cu x k cv args ga cn (cu.setRb rb (fld x 369 1048576 + 1)) e
  | runQ {s : CRun} {offs : List ℕ} {qb : List (CRun × List ℕ)} {e : Ex} : cu.done = true → k = 19 →
      fld x 297 16 = 3 → cn.s ≠ 0 →
      (cn.s = 1 + fld x 169 18446744073709551616 + fld x 233 18446744073709551616 * 18446744073709551616 ∨
        cn.s = 1 + fld x 233 18446744073709551616 + fld x 169 18446744073709551616 * 18446744073709551616) →
      skipTo cu.qb cu.jq (fld x 369 1048576) = some ((s, offs), qb) →
      sigRun (argSlot args) s x (.qdef (fld x 25 18446744073709551616) s.stride (fld x 169 18446744073709551616)
        (fld x 233 18446744073709551616) (rngGot offs)) = some e →
      CallIfV cn cu x k cv args ga cn (cu.setQb qb (fld x 369 1048576 + 1)) e

theorem callIfItem_view {cn : Cn} {cu : Cur} {x k : ℕ} {cv : V} {args : List V} {ga : List CCell} {cn' : Cn}
    {cu' : Cur} {e : Ex} (h : callIfItem cv args ga cn cu x k = some (cn', cu', e)) :
    CallIfV cn cu x k cv args ga cn' cu' e := by
  unfold callIfItem at h
  rcases cond_or h with ⟨hd, h⟩ | ⟨-, h⟩
  · rcases cond_or h with ⟨hk, h⟩ | ⟨hk, h⟩
    · obtain ⟨h1, h⟩ := cond_some h
      simp only [Bool.and_eq_true] at h1
      cases h
      exact .sum hd (beq_t hk) (beq_t h1.1) h1.2
    · obtain ⟨h1, h⟩ := cond_none h
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h1
      rcases cond_or h with ⟨hl, h⟩ | ⟨-, h⟩
      · split at h
        · rename_i s rb hs
          obtain ⟨e', he, h⟩ := map_some h
          cases h
          exact .run hd (beq_t h1.1.1) (beq_t hl) (beq_f h1.1.2) (h1.2.imp beq_t beq_t) hs he
        · cases h
      · split at h
        · rename_i s offs qb hs
          obtain ⟨h3, h⟩ := cond_none h
          obtain ⟨e', he, h⟩ := map_some h
          cases h
          exact .runQ hd (beq_t h1.1.1) (beq_t h3) (beq_f h1.1.2) (h1.2.imp beq_t beq_t) hs he
        · cases h
  · exact .pre (preItem_view h)

/-- **A return's item** (`retItem`). -/
inductive RetV (g : G) (q : ℕ) (c : Ctx) (cn : Cn) (cu : Cur) (x k : ℕ) (vs : List V) : Cn → Cur → Ex → Prop
  | fas {kp i : ℕ} : k = 7 → fld x 169 18446744073709551616 = 0 → fasAt g (fld x 369 1048576) = some (kp, i) →
      fld x 297 16 = 0 → fld x 109 1048576 = kp → fld x 129 1048576 = i → fld x 149 1048576 = cn.nW →
      fld x 233 18446744073709551616 = factSc q c → fld x 305 18446744073709551616 = 0 →
      RetV g q c cn cu x k vs (cn.setW (cn.nW + 1)) cu .none
  | pre {cn' : Cn} {cu' : Cur} {e : Ex} : PreV (retSlot g.m vs) cn cu x k cn' cu' e →
      RetV g q c cn cu x k vs cn' cu' e
  | retM {j : ℕ} {s : CCell} {mb : List (ℕ × CCell)} {v : V} {e : Ex} : cu.done = true →
      cu.mb = (j, s) :: mb → nth vs j = some v → k = 22 → vIs v (fld x 169 18446744073709551616) = true →
      sigCellX (retSlot g.m []) s (fld x 297 16) (fld x 305 18446744073709551616) (fld x 129 1048576)
        (fld x 25 18446744073709551616) .none = some e →
      RetV g q c cn cu x k vs cn (cu.setMb mb 0) e
  | pb {s : CCell} {pb : List CCell} {e : Ex} : cu.done = true → cu.mb = [] → cu.pb = s :: pb → k = 7 →
      fld x 169 18446744073709551616 = 1 → fld x 149 1048576 = 1048575 →
      sigCellX (nvSlot g.own.nv) s (fld x 297 16) (fld x 109 1048576) (fld x 129 1048576)
        (fld x 25 18446744073709551616) (.wit (fld x 25 18446744073709551616)) = some e →
      RetV g q c cn cu x k vs cn (cu.setPb pb 0) e
  | rb {s : CRun} {rb : List CRun} {e : Ex} : cu.done = true → cu.mb = [] → cu.pb = [] → cu.rb = s :: rb →
      k = 19 → fld x 297 16 = 0 →
      sigRun (nvSlot g.own.nv) s x (.witR (fld x 25 18446744073709551616) s.stride (fld x 169 18446744073709551616)
        (fld x 233 18446744073709551616) .none) = some e →
      RetV g q c cn cu x k vs cn (cu.setRb rb 0) e
  | eq {a b : CCell} {e : Ex} : cu.done = true → cu.mb = [] → cu.pb = [] → cu.rb = [] →
      nth g.own.retEq cn.k = some (a, b) → k = 22 → fld x 301 16 = 1 → b.bases = [] →
      fld x 233 18446744073709551616 = b.off →
      sigCellX (retSlot g.m vs) a (fld x 297 16) (fld x 305 18446744073709551616) (fld x 129 1048576)
        (fld x 25 18446744073709551616) .none = some e →
      RetV g q c cn cu x k vs (cn.setK (cn.k + 1)) cu e

theorem retItem_view {g : G} {q : ℕ} {c : Ctx} {cn : Cn} {cu : Cur} {x k : ℕ} {vs : List V} {cn' : Cn} {cu' : Cur}
    {e : Ex} (h : retItem g q c vs cn cu x k = some (cn', cu', e)) : RetV g q c cn cu x k vs cn' cu' e := by
  unfold retItem at h
  rcases cond_or h with ⟨h7, h⟩ | ⟨-, h⟩
  · simp only [Bool.and_eq_true] at h7
    unfold fasItem at h
    split at h
    · rename_i kp i hz
      obtain ⟨h1, h⟩ := cond_some h
      simp only [Bool.and_eq_true] at h1
      cases h
      rw [beq_t h1.1.1.2]
      exact .fas (beq_t h7.1) (beq_t h7.2) hz (beq_t h1.1.1.1.1.1) (beq_t h1.1.1.1.1.2) (beq_t h1.1.1.1.2)
        (beq_t h1.1.1.2) (beq_t h1.1.2) (beq_t h1.2)
    · cases h
  rcases cond_or h with ⟨hd, h⟩ | ⟨-, h⟩
  · split at h
    · rename_i j s mb hmb
      split at h
      · rename_i v hv
        obtain ⟨h1, h⟩ := cond_none h
        simp only [Bool.and_eq_true] at h1
        obtain ⟨e', he, h⟩ := map_some h
        cases h
        exact .retM hd hmb hv (beq_t h1.1) h1.2 he
      · cases h
    · rename_i hmb
      split at h
      · rename_i s pb hpb
        obtain ⟨h1, h⟩ := cond_none h
        simp only [Bool.and_eq_true] at h1
        obtain ⟨e', he, h⟩ := map_some h
        cases h
        exact .pb hd hmb hpb (beq_t h1.1.1) (beq_t h1.1.2) (beq_t h1.2) he
      · rename_i hpb
        split at h
        · rename_i s rb hrb
          obtain ⟨h1, h⟩ := cond_none h
          simp only [Bool.and_eq_true] at h1
          obtain ⟨e', he, h⟩ := map_some h
          cases h
          exact .rb hd hmb hpb hrb (beq_t h1.1) (beq_t h1.2) he
        · rename_i hrb
          unfold eqItem at h
          split at h
          · rename_i a b hk
            obtain ⟨h1, h⟩ := cond_none h
            simp only [Bool.and_eq_true, List.isEmpty_iff] at h1
            obtain ⟨e', he, h⟩ := map_some h
            cases h
            exact .eq hd hmb hpb hrb hk (beq_t h1.1.1.1) (beq_t h1.1.1.2) h1.1.2 (beq_t h1.2) he
          · cases h
  · exact .pre (preItem_view h)

/-- **A loop helper's return item** (`loopRetItem`): an own guarantee point at the parameters, or at the exit slots
(the end parameter `1`, the cell not over the counter); likewise a run, a pointer fact, a pointer run; or a run or a
pointer run `[counter, end)` accumulated, its point or pointer fact at the counter. -/
inductive LoopRetV (m ip : ℕ) (ei : CIdx) (cn : Cn) (cu : Cur) (x k : ℕ) : Cn → Cur → Ex → Prop
  | pt {s : CCell} {pa : List CCell} {sl : ℕ → Option (ℕ × ℕ)} {e : Ex} : cu.pa = s :: pa → k = 7 →
      fld x 169 18446744073709551616 = 1 → fld x 149 1048576 = 1048575 →
      (sl = retSlot m [] ∨ (ei = .val 1 ∧ noSlot0 s = true ∧ sl = exitSlot m ip)) →
      sigCellX sl s (fld x 297 16) (fld x 109 1048576) (fld x 129 1048576) (fld x 25 18446744073709551616)
        (.wit (fld x 25 18446744073709551616)) = some e →
      LoopRetV m ip ei cn cu x k cn (cu.setPa pa) e
  | run {s : CRun} {ra : List CRun} {sl : ℕ → Option (ℕ × ℕ)} {e : Ex} : cu.pa = [] → cu.ra = s :: ra → k = 19 →
      fld x 297 16 = 0 → (sl = retSlot m [] ∨ (ei = .val 1 ∧ noSlot0R s = true ∧ sl = exitSlot m ip)) →
      sigRun sl s x (.witR (fld x 25 18446744073709551616) s.stride (fld x 169 18446744073709551616)
        (fld x 233 18446744073709551616) .none) = some e →
      LoopRetV m ip ei cn cu x k cn (cu.setRa ra) e
  | acc {s : CRun} {ra : List CRun} {e : Ex} : cu.pa = [] → cu.ra = s :: ra → k = 7 →
      fld x 169 18446744073709551616 = 1 → fld x 149 1048576 = 1048575 → s.lo = .val 0 → s.hi = ei →
      noSlot0 s.base = true →
      sigCellX (retSlot m []) ⟨(0, s.stride) :: s.base.bases, s.base.off⟩ (fld x 297 16) (fld x 109 1048576)
        (fld x 129 1048576) (fld x 25 18446744073709551616) (.wit (fld x 25 18446744073709551616)) = some e →
      LoopRetV m ip ei cn cu x k cn (cu.setRa ra) e
  | pf {s : CCell} {offs : List ℕ} {pp : List (CCell × List ℕ)} {sl : ℕ → Option (ℕ × ℕ)} {e : Ex} : cu.pa = [] →
      cu.ra = [] → cu.pp = (s, offs) :: pp → k = 12 → fld x 369 1048576 = rngOf offs →
      (sl = retSlot m [] ∨ (ei = .val 1 ∧ noSlot0 s = true ∧ sl = exitSlot m ip)) →
      sigCellX sl s (fld x 297 16 % 4) (fld x 109 1048576) (fld x 129 1048576) (fld x 25 18446744073709551616)
        (pfuEx x .none) = some e →
      LoopRetV m ip ei cn cu x k cn (cu.setPp pp) e
  | q {s : CRun} {offs : List ℕ} {qa : List (CRun × List ℕ)} {sl : ℕ → Option (ℕ × ℕ)} {e : Ex} : cu.pa = [] →
      cu.ra = [] → cu.pp = [] → cu.qa = (s, offs) :: qa → k = 19 → fld x 297 16 = 2 →
      (sl = retSlot m [] ∨ (ei = .val 1 ∧ noSlot0R s = true ∧ sl = exitSlot m ip)) →
      sigRun sl s x (.witQ (fld x 25 18446744073709551616) s.stride (fld x 169 18446744073709551616)
        (fld x 233 18446744073709551616) (qNeed offs)) = some e →
      LoopRetV m ip ei cn cu x k cn (cu.setQa qa) e
  | accQ {s : CRun} {offs : List ℕ} {qa : List (CRun × List ℕ)} {e : Ex} : cu.pa = [] → cu.ra = [] → cu.pp = [] →
      cu.qa = (s, offs) :: qa → k = 12 → fld x 369 1048576 = rngOf offs → fld x 297 16 < 4 → s.lo = .val 0 →
      s.hi = ei → noSlot0 s.base = true →
      sigCellX (retSlot m []) ⟨(0, s.stride) :: s.base.bases, s.base.off⟩ (fld x 297 16) (fld x 109 1048576)
        (fld x 129 1048576) (fld x 25 18446744073709551616) (pfuEx x .none) = some e →
      LoopRetV m ip ei cn cu x k cn (cu.setQa qa) e

theorem loop_slot {m ip : ℕ} {ei : CIdx} {b : ℕ} {ok : Bool}
    (h : (Nat.beq b 0 || (Nat.beq b 1 && CIdx.beq ei (.val 1) && ok)) = true) :
    cond (Nat.beq b 0) (retSlot m []) (exitSlot m ip) = retSlot m [] ∨
      (ei = .val 1 ∧ ok = true ∧ cond (Nat.beq b 0) (retSlot m []) (exitSlot m ip) = exitSlot m ip) := by
  cases h0 : Nat.beq b 0
  · rw [h0, Bool.false_or] at h
    simp only [Bool.and_eq_true] at h
    exact .inr ⟨CIdx.beq_eq h.1.2, h.2, rfl⟩
  · exact .inl rfl

theorem loopRetItem_view {m ip : ℕ} {ei : CIdx} {cn : Cn} {cu : Cur} {x k : ℕ} {cn' : Cn} {cu' : Cur} {e : Ex}
    (h : loopRetItem m ip ei cn cu x k = some (cn', cu', e)) : LoopRetV m ip ei cn cu x k cn' cu' e := by
  unfold loopRetItem at h
  rw [bseq_eq] at h
  split at h
  · rename_i s pa hpa
    obtain ⟨h1, h⟩ := cond_none h
    rw [Bool.and_eq_true] at h1
    obtain ⟨e', he, h⟩ := map_some h
    cases h
    simp only [Bool.and_eq_true] at h1
    exact .pt hpa (beq_t h1.1.1.1) (beq_t h1.1.1.2) (beq_t h1.1.2) (loop_slot h1.2) he
  · rename_i hpa
    split at h
    · rename_i s ra hra
      rcases cond_or h with ⟨hk, h⟩ | ⟨hk, h⟩
      · obtain ⟨h1, h⟩ := cond_none h
        rw [Bool.and_eq_true] at h1
        obtain ⟨e', he, h⟩ := map_some h
        cases h
        exact .run hpa hra (beq_t hk) (beq_t h1.1) (loop_slot (b := fld x 301 16 / 2) h1.2) he
      · obtain ⟨h1, h⟩ := cond_none h
        simp only [Bool.and_eq_true] at h1
        obtain ⟨e', he, h⟩ := map_some h
        cases h
        exact .acc hpa hra (beq_t h1.1.1.1.1.1.1) (beq_t h1.1.1.1.1.1.2) (beq_t h1.1.1.1.1.2)
          (CIdx.beq_eq h1.1.1.2) (CIdx.beq_eq h1.1.2) h1.2 he
    · rename_i hra
      split at h
      · rename_i s offs pp hpp
        simp only [natSeq_eq] at h
        obtain ⟨h1, h⟩ := cond_none h
        rw [Bool.and_eq_true, Bool.and_eq_true] at h1
        obtain ⟨e', he, h⟩ := map_some h
        cases h
        exact .pf hpa hra hpp (beq_t h1.1.1) (beq_t h1.1.2) (loop_slot (b := fld x 297 16 / 4) h1.2) he
      · rename_i hpp
        split at h
        · rename_i s offs qa hqa
          rcases cond_or h with ⟨hk, h⟩ | ⟨hk, h⟩
          · obtain ⟨h1, h⟩ := cond_none h
            rw [Bool.and_eq_true] at h1
            obtain ⟨e', he, h⟩ := map_some h
            cases h
            exact .q hpa hra hpp hqa (beq_t hk) (beq_t h1.1) (loop_slot (b := fld x 301 16 / 2) h1.2) he
          · obtain ⟨h1, h⟩ := cond_none h
            simp only [Bool.and_eq_true] at h1
            obtain ⟨e', he, h⟩ := map_some h
            cases h
            exact .accQ hpa hra hpp hqa (beq_t h1.1.1.1.1.1) (beq_t h1.1.1.1.1.2) (blt_t h1.1.1.1.2)
              (CIdx.beq_eq h1.1.1.2) (CIdx.beq_eq h1.1.2) h1.2 he
        · cases h

/-- **A witness's outcomes** (`witAt`): a read's witness, a cell among a residual's cells (kind 18, their witnesses
next), a cell past the word at a pointer run's cell (kind 30, that cell's membership next) or at a pointer fact's
cell (kind 30, `hv = 1`), a cell of a run extended by the point after it (kind 31, `hv = 3`, its witness next) or by
the points before it (kind 31, their witnesses next), or a cell of a run witnessed next (kind 3, `hv = 2`). -/
theorem witAt_cases {g : G} {fs : List Fr} {x cw : ℕ} {nx e : Ex} (h : witAt g fs x cw nx = some e) :
    (witOne g fs x cw = true ∧ e = nx) ∨
      (x % 32 = 18 ∧ fld x 25 18446744073709551616 = cw ∧ ∃ l, permJ g (pathG g fs) x = some l ∧ e = cellsEx l nx) ∨
      (x % 32 = 30 ∧ fld x 25 18446744073709551616 = cw ∧ fld x 301 16 ≠ 1 ∧
        e = .mem (lane g.T.W (3 * fld x 109 1048576)) (fld x 89 1048576) nx) ∨
      (x % 32 = 30 ∧ fld x 25 18446744073709551616 = cw ∧ fld x 301 16 = 1 ∧ e = nx) ∨
      (x % 32 = 31 ∧ fld x 25 18446744073709551616 = cw ∧ fld x 301 16 = 3 ∧
        e = .pts (fld x 233 18446744073709551616) 1 1 nx) ∨
      (x % 32 = 31 ∧ fld x 25 18446744073709551616 = cw ∧ fld x 301 16 ≠ 3 ∧
        e = .pts (lane g.T.R (5 * fld x 89 1048576) - lane g.T.R (5 * fld x 89 1048576 + 1))
          (lane g.T.R (5 * fld x 89 1048576 + 1)) (cond (Nat.beq (fld x 301 16) 2) 2 1) nx) ∨
      (x % 32 = 3 ∧ fld x 25 18446744073709551616 = cw ∧ fld x 301 16 = 2 ∧
        e = .witR (fld x 233 18446744073709551616) (fld x 149 1048576) (fld x 369 1048576)
          (lane g.T.F (4 * fld x 109 1048576 + 1)) nx) := by
  unfold witAt at h
  rcases cond_or h with ⟨h1, h⟩ | ⟨-, h⟩
  · exact .inl ⟨h1, (Option.some.inj h).symm⟩
  obtain ⟨hc, h⟩ := cond_none h
  rcases cond_or h with ⟨h18, h⟩ | ⟨-, h⟩
  · obtain ⟨l, hl, rfl⟩ := map_some h
    exact .inr (.inl ⟨beq_t h18, beq_t hc, l, hl, rfl⟩)
  rcases cond_or h with ⟨h30, h⟩ | ⟨-, h⟩
  · rcases cond_or h with ⟨h1, h⟩ | ⟨h1, h⟩
    · exact .inr (.inr (.inr (.inl ⟨beq_t h30, beq_t hc, beq_t h1, (Option.some.inj h).symm⟩)))
    · exact .inr (.inr (.inl ⟨beq_t h30, beq_t hc, beq_f h1, (Option.some.inj h).symm⟩))
  simp only [natSeq_eq] at h
  rcases cond_or h with ⟨h31, h⟩ | ⟨-, h⟩
  · rcases cond_or h with ⟨h3, h⟩ | ⟨h3, h⟩
    · exact .inr (.inr (.inr (.inr (.inl ⟨beq_t h31, beq_t hc, beq_t h3, (Option.some.inj h).symm⟩))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨beq_t h31, beq_t hc, beq_f h3, (Option.some.inj h).symm⟩)))))
  · obtain ⟨h3, h⟩ := cond_some h
    simp only [Bool.and_eq_true] at h3
    exact .inr (.inr (.inr (.inr (.inr (.inr ⟨beq_t h3.1, beq_t hc, beq_t h3.2, h.symm⟩)))))

/-- **A run witness's outcomes** (`witROne`) for the run `(c0, S, lo, hi)`, then `nx`: inside a run in scope
(kind 6), empty (kind 27, `lv = 1`), point by point (kind 27), inside a derived run (kind 18, `lv = 1`), split at a
symbolic index (`lv = 2`), merged (`lv = 3`), split at a constant (`lv = 4`) or rebased (`lv = 5`). -/
inductive WitRV (g : G) (q : ℕ) (fs : List Fr) (x c0 S lo hi : ℕ) (nx : Ex) : Ex → Prop
  | cov : x % 32 = 6 → fld x 25 18446744073709551616 = c0 → fld x 129 1048576 = S →
      fld x 169 18446744073709551616 = lo → fld x 233 18446744073709551616 = hi → WitRV g q fs x c0 S lo hi nx nx
  | empty : x % 32 = 27 → fld x 297 16 = 1 → fld x 25 18446744073709551616 = c0 → fld x 129 1048576 = S →
      fld x 169 18446744073709551616 = lo → fld x 233 18446744073709551616 = hi → WitRV g q fs x c0 S lo hi nx nx
  | pts {e : Ex} : x % 32 = 27 → fld x 25 18446744073709551616 = c0 → fld x 129 1048576 = S → lo < 4294967296 →
      hi < 4294967296 → ptsEx c0 S lo hi nx = some e → WitRV g q fs x c0 S lo hi nx e
  | der : x % 32 = 18 → fld x 297 16 = 1 → subRJ g (pathY g fs x) x c0 S lo hi = true →
      WitRV g q fs x c0 S lo hi nx (.witR (fld x 25 18446744073709551616) (fld x 129 1048576)
        (fld x 169 18446744073709551616) (fld x 233 18446744073709551616) nx)
  | cat : x % 32 = 18 → fld x 297 16 = 2 → catJ g.T q x c0 S hi = true →
      WitRV g q fs x c0 S lo hi nx (.witR c0 S lo (fld x 169 18446744073709551616)
        (.witR (fld x 25 18446744073709551616) S 0 (fld x 233 18446744073709551616) nx))
  | mrg : x % 32 = 18 → fld x 297 16 = 3 → mrgJ g.T q x lo hi = true →
      WitRV g q fs x c0 S lo hi nx (.runs c0 (S * fld x 369 1048576) (lo / fld x 369 1048576)
        (fld x 169 18446744073709551616) S (fld x 369 1048576) nx)
  | split : x % 32 = 18 → fld x 297 16 = 4 → fld x 169 18446744073709551616 < 4294967296 →
      WitRV g q fs x c0 S lo hi nx (.witR c0 S lo (fld x 169 18446744073709551616)
        (.witR c0 S (fld x 169 18446744073709551616) hi nx))
  | rebase : x % 32 = 18 → fld x 297 16 = 5 → fld x 233 18446744073709551616 = hi → lo < 4294967296 →
      fld x 169 18446744073709551616 < 4294967296 → fld x 169 18446744073709551616 + fld x 369 1048576 ≤ lo →
      plus c0 (S * fld x 369 1048576) (fld x 25 18446744073709551616) = true →
      WitRV g q fs x c0 S lo hi nx (.witR (fld x 25 18446744073709551616) S (fld x 169 18446744073709551616) hi nx)

theorem witROne_view {g : G} {q : ℕ} {fs : List Fr} {cn : Cn} {cu : Cur} {x c0 S lo hi : ℕ} {nx : Ex} {cn' : Cn}
    {cu' : Cur} {e : Ex} (h : witROne g q fs cn cu x c0 S lo hi nx = some (cn', cu', e)) :
    cn' = cn ∧ cu' = cu ∧ WitRV g q fs x c0 S lo hi nx e := by
  unfold witROne at h
  simp only [natSeq_eq] at h
  rcases cond_or h with ⟨h1, h⟩ | ⟨-, h⟩
  · simp only [Bool.and_eq_true] at h1
    cases h
    exact ⟨rfl, rfl, .cov (beq_t h1.1.1.1.1) (beq_t h1.1.1.1.2) (beq_t h1.1.1.2) (beq_t h1.1.2) (beq_t h1.2)⟩
  rcases cond_or h with ⟨h1, h⟩ | ⟨-, h⟩
  · simp only [Bool.and_eq_true] at h1
    cases h
    exact ⟨rfl, rfl, .empty (beq_t h1.1.1.1.1.1) (beq_t h1.1.1.1.1.2) (beq_t h1.1.1.1.2) (beq_t h1.1.1.2)
      (beq_t h1.1.2) (beq_t h1.2)⟩
  rcases cond_or h with ⟨h1, h⟩ | ⟨-, h⟩
  · simp only [ptsIs, Bool.and_eq_true] at h1
    obtain ⟨e', he, h⟩ := map_some h
    cases h
    exact ⟨rfl, rfl, .pts (beq_t h1.1.1.1.1) (beq_t h1.1.1.1.2) (beq_t h1.1.1.2) (blt_t h1.1.2) (blt_t h1.2) he⟩
  rcases cond_or h with ⟨h1, h⟩ | ⟨-, h⟩
  · simp only [Bool.and_eq_true] at h1
    cases h
    exact ⟨rfl, rfl, .der (beq_t h1.1.1) (beq_t h1.1.2) h1.2⟩
  rcases cond_or h with ⟨h1, h⟩ | ⟨-, h⟩
  · simp only [Bool.and_eq_true] at h1
    cases h
    exact ⟨rfl, rfl, .cat (beq_t h1.1.1) (beq_t h1.1.2) h1.2⟩
  rcases cond_or h with ⟨h1, h⟩ | ⟨-, h⟩
  · simp only [Bool.and_eq_true] at h1
    cases h
    exact ⟨rfl, rfl, .mrg (beq_t h1.1.1) (beq_t h1.1.2) h1.2⟩
  rcases cond_or h with ⟨h1, h⟩ | ⟨-, h⟩
  · simp only [Bool.and_eq_true] at h1
    cases h
    exact ⟨rfl, rfl, .split (beq_t h1.1.1) (beq_t h1.1.2) (blt_t h1.2)⟩
  obtain ⟨h1, h⟩ := cond_some h
  simp only [Bool.and_eq_true] at h1
  cases h
  exact ⟨rfl, rfl, .rebase (beq_t h1.1.1.1.1.1.1) (beq_t h1.1.1.1.1.1.2) (beq_t h1.1.1.1.1.2) (blt_t h1.1.1.1.2)
    (blt_t h1.1.1.2) (ble_t h1.1.2) h1.2⟩

/-- **One item's outcome** at `q` (statement `s`, context `c`, frames popped `pp`, around `fs`), from the counters
`cn` and lists `cu`, after `ex`: the counters, lists and expectation after it. -/
inductive OneV (g : G) (q : ℕ) (s : Option Stmt) (c : Ctx) (pp fs : List Fr) (cn : Cn) (cu : Cur) (x : ℕ) :
    Ex → Cn → Cur → Ex → Prop
  | wit {cw : ℕ} {e : Ex} : witAt g fs x cw .none = some e → OneV g q s c pp fs cn cu x (.wit cw) cn cu e
  | pts {c0 S n : ℕ} {nx nx' e : Ex} : ptsNext c0 S n nx = some nx' → witAt g fs x c0 nx' = some e →
      OneV g q s c pp fs cn cu x (.pts c0 S n nx) cn cu e
  | witR {c0 S lo hi : ℕ} {nx e : Ex} : WitRV g q fs x c0 S lo hi nx e →
      OneV g q s c pp fs cn cu x (.witR c0 S lo hi nx) cn cu e
  | runs {c0 S lo hi d n : ℕ} {nx nx' e : Ex} : runsNext c0 S lo hi d n nx = some nx' →
      WitRV g q fs x c0 S lo hi nx' e → OneV g q s c pp fs cn cu x (.runs c0 S lo hi d n nx) cn cu e
  | ptsP {c0 S n kk : ℕ} {e : Ex} : x % 32 = 12 → fld x 25 18446744073709551616 = c0 → fld x 369 1048576 = kk →
      ptsPNext c0 S n kk = some e → OneV g q s c pp fs cn cu x (.ptsP c0 S n kk) cn cu (pfuEx x e)
  | ptsQ {c0 S lo hi kk : ℕ} {e : Ex} : x % 32 = 27 → fld x 25 18446744073709551616 = c0 → fld x 129 1048576 = S →
      lo < 4294967296 → hi < 4294967296 → ptsPEx c0 S lo hi kk = some e →
      OneV g q s c pp fs cn cu x (.witQ c0 S lo hi kk) cn cu e
  | mem {c0 r : ℕ} {nx : Ex} : (x % 32 = 2 ∨ x % 32 = 3 ∨ x % 32 = 5) → fld x 301 16 = 1 →
      fld x 25 18446744073709551616 = c0 → fld x 89 1048576 = r → OneV g q s c pp fs cn cu x (.mem c0 r nx) cn cu nx
  | cells {cc : CCell} {l : List CCell} {nx : Ex} : cellV g.T (fld x 25 18446744073709551616) cc = true →
      witOne g fs x (fld x 25 18446744073709551616) = true →
      OneV g q s c pp fs cn cu x (.cells (cc :: l) nx) cn cu (cellsEx l nx)
  | rdef {c0 S lo hi : ℕ} : x % 32 = 21 → fld x 89 1048576 = cn.nR → fld x 25 18446744073709551616 = c0 →
      fld x 129 1048576 = S → fld x 169 18446744073709551616 = lo → fld x 233 18446744073709551616 = hi →
      fld x 305 18446744073709551616 = defSc q c →
      OneV g q s c pp fs cn cu x (.rdef c0 S lo hi) (cn.setR (cn.nR + 1)) cu .none
  | facEnd {v o e acc fin : ℕ} {nx : Ex} : x % 32 = 23 → fld x 305 18446744073709551616 = v →
      fld x 233 18446744073709551616 = o → fld x 369 1048576 = e → fld x 169 18446744073709551616 = acc →
      fld x 25 18446744073709551616 = fin → OneV g q s c pp fs cn cu x (.fac [(v, o, e)] acc fin nx) cn cu nx
  | facMid {v o e acc fin : ℕ} {l : List (ℕ × ℕ × ℕ)} {nx : Ex} : l ≠ [] → x % 32 = 23 →
      fld x 305 18446744073709551616 = v → fld x 233 18446744073709551616 = o → fld x 369 1048576 = e →
      fld x 169 18446744073709551616 = acc →
      OneV g q s c pp fs cn cu x (.fac ((v, o, e) :: l) acc fin nx) cn cu (.fac l (fld x 25 18446744073709551616) fin
          nx)
  | src {r lv a e : ℕ} {b : Bool} {arms l : List (ℕ × ℕ × Bool)} : ftArms arms = (a, e, b) :: l → x % 32 = 17 →
      fld x 89 1048576 = r → fld x 297 16 = lv → fld x 25 18446744073709551616 = e + a * 1048576 →
      OneV g q s c pp fs cn cu x (.src r lv arms) cn cu (srcEx r lv l)
  | witQ {c0 S lo hi kk : ℕ} : x % 32 = 26 → fld x 25 18446744073709551616 = c0 → fld x 129 1048576 = S →
      fld x 169 18446744073709551616 = lo → fld x 233 18446744073709551616 = hi →
      fld x 389 4294967296 * 1048576 + fld x 369 1048576 = kk →
      OneV g q s c pp fs cn cu x (.witQ c0 S lo hi kk) cn cu .none
  | qdef {c0 S lo hi kk : ℕ} : x % 32 = 29 → fld x 89 1048576 = cn.nQ → fld x 25 18446744073709551616 = c0 →
      fld x 129 1048576 = S → fld x 169 18446744073709551616 = lo → fld x 233 18446744073709551616 = hi →
      fld x 149 1048576 = kk → fld x 305 18446744073709551616 = defSc q c →
      OneV g q s c pp fs cn cu x (.qdef c0 S lo hi kk) (cn.setQ (cn.nQ + 1)) cu .none
  | fact : x % 32 = 11 → fld x 89 1048576 = cn.nF → fld x 233 18446744073709551616 = factSc q c →
      factJ g (pathY g fs x) x = true → OneV g q s c pp fs cn cu x .none (cn.setF (cn.nF + 1)) cu .none
  | base : x % 32 = 13 → fld x 89 1048576 = cn.nE → OneV g q s c pp fs cn cu x .none (cn.setE (cn.nE + 1)) cu .none
  | eqn : x % 32 = 9 → fld x 297 16 = 1 → fld x 89 1048576 = cn.nE → fld x 109 1048576 < cn.nE →
      fld x 233 18446744073709551616 = factSc q c →
      (pathG g fs).any (CCond.beq (.zero (fld x 169 18446744073709551616))) = true →
      OneV g q s c pp fs cn cu x .none (cn.setE (cn.nE + 1)) cu .none
  | sel : x % 32 = 10 → fld x 297 16 = 1 → fld x 89 1048576 = cn.nE → fld x 233 18446744073709551616 = factSc q c →
      (pathG g fs).any (CCond.beq (.arm (fld x 169 18446744073709551616) (fld x 25 18446744073709551616))) = true →
      OneV g q s c pp fs cn cu x .none (cn.setE (cn.nE + 1)) cu .none
  | joinW {f : Fr} : x % 32 = 16 → frAt (fld x 169 18446744073709551616) pp = some f → f.emp = false → f.rest = [] →
      fld x 233 18446744073709551616 = f.fe + f.pe * 1048576 + f.pa * 1099511627776 → fld x 297 16 = 0 →
      fld x 89 1048576 = cn.nW → OneV g q s c pp fs cn cu x .none (cn.setW (cn.nW + 1)) cu (srcEx cn.nW 0 f.arms)
  | joinR {f : Fr} : x % 32 = 16 → frAt (fld x 169 18446744073709551616) pp = some f → f.emp = false → f.rest = [] →
      fld x 233 18446744073709551616 = f.fe + f.pe * 1048576 + f.pa * 1099511627776 → fld x 297 16 = 1 →
      fld x 89 1048576 = cn.nR → OneV g q s c pp fs cn cu x .none (cn.setR (cn.nR + 1)) cu (srcEx cn.nR 1 f.arms)
  | stmt {s' : Stmt} {cn' : Cn} {cu' : Cur} {ex' : Ex} : x % 32 ≠ 11 → x % 32 ≠ 13 → x % 32 ≠ 16 → s = some s' →
      stmtItem g q s' c cn cu x (x % 32) = some (cn', cu', ex') → (x % 32 = 9 → fld x 297 16 ≠ 1) →
      (x % 32 = 10 → fld x 297 16 ≠ 1) → OneV g q s c pp fs cn cu x .none cn' cu' ex'

/-- **A statement's item** (`stmtItem`), by the statement. -/
inductive StmtV (g : G) (q : ℕ) (s : Stmt) (c : Ctx) (cn : Cn) (cu : Cur) (x k : ℕ) : Cn → Cur → Ex → Prop
  | load {d ptr : V} {off : ℕ} : s = .atom (.load d ptr off) → k = 7 → cn.k = 0 → fld x 297 16 = 0 →
      vIs ptr (fld x 109 1048576) = true → fld x 129 1048576 = off →
      (fld x 169 18446744073709551616 = 1 ∨
        (fld x 169 18446744073709551616 = 0 ∧ notRead g d ptr off (fld x 369 1048576) (fld x 301 16) = true)) →
      fld x 149 1048576 = 1048575 →
      StmtV g q s c cn cu x k (cn.setK 1) cu (cond (Nat.beq (fld x 169 18446744073709551616) 1)
        (.wit (fld x 25 18446744073709551616)) .none)
  | loadW {d ptr : V} {off : ℕ} : s = .atom (.load d ptr off) → k = 7 → cn.k = 0 → fld x 297 16 = 0 →
      vIs ptr (fld x 109 1048576) = true → fld x 129 1048576 = off →
      (fld x 169 18446744073709551616 = 1 ∨
        (fld x 169 18446744073709551616 = 0 ∧ notRead g d ptr off (fld x 369 1048576) (fld x 301 16) = true)) →
      fld x 149 1048576 ≠ 1048575 → fld x 149 1048576 = cn.nW → fld x 233 18446744073709551616 = defSc q c →
      (fld x 305 18446744073709551616 = 0 ∨ vIs d (fld x 305 18446744073709551616 - 1) = true) →
      StmtV g q s c cn cu x k ((cn.setW (cn.nW + 1)).setK 1) cu
        (cond (Nat.beq (fld x 169 18446744073709551616) 1) (.wit (fld x 25 18446744073709551616)) .none)
  | loadE {d ptr : V} {off : ℕ} : s = .atom (.load d ptr off) → k = 7 → cn.k = 0 → fld x 297 16 = 0 →
      vIs ptr (fld x 109 1048576) = true → fld x 129 1048576 = off → fld x 169 18446744073709551616 = 1 →
      (fld x 301 16 = 2 ∧ gwOk g cn x = true ∨ fld x 301 16 = 3) → fld x 389 4294967296 = cn.nE →
      fld x 149 1048576 ≠ 1048575 → fld x 149 1048576 = cn.nW → fld x 233 18446744073709551616 = defSc q c →
      (fld x 305 18446744073709551616 = 0 ∨ vIs d (fld x 305 18446744073709551616 - 1) = true) →
      StmtV g q s c cn cu x k (((cn.setW (cn.nW + 1)).setK 1).setE (cn.nE + 1)) cu
        (.wit (fld x 25 18446744073709551616))
  | log2 {ptr : V} {off len nbits a : ℕ} {b : V} : s = .atom (.hint (.log2Ceil (.heap ptr off len) nbits a b)) →
      k = 7 → cn.k < min nbits len → fld x 297 16 = 0 → vIs ptr (fld x 109 1048576) = true →
      fld x 129 1048576 = off + cn.k → fld x 169 18446744073709551616 = 1 → fld x 149 1048576 = 1048575 →
      StmtV g q s c cn cu x k (cn.setK (cn.k + 1)) cu (.wit (fld x 25 18446744073709551616))
  | mul {d a b : V} : s = .atom (.mul d a b) → fld x 89 1048576 = cn.nE → fld x 233 18446744073709551616 = defSc q c →
      ((k = 8 ∧ pk3V d a b (fld x 25 18446744073709551616) = true) ∨
        (k = 14 ∧ (pk3V a d b (fld x 25 18446744073709551616) = true ∨
          pk3V b d a (fld x 25 18446744073709551616) = true))) →
      StmtV g q s c cn cu x k (cn.setE (cn.nE + 1)) cu .none
  | copy {d s0 : V} : (s = .atom (.copy d s0) ∨ s = .atom (.assertEq d s0)) → k = 9 → fld x 89 1048576 = cn.nE →
      fld x 233 18446744073709551616 = defSc q c →
      (pk2V d s0 (fld x 25 18446744073709551616) = true ∨ pk2V s0 d (fld x 25 18446744073709551616) = true) →
      StmtV g q s c cn cu x k (cn.setE (cn.nE + 1)) cu .none
  | const {d : V} {e : LeanVM.Parameters.E} : s = .atom (.const d e) → k = 10 → fld x 89 1048576 = cn.nE →
      fld x 233 18446744073709551616 = defSc q c → vIs d (fld x 169 18446744073709551616) = true →
      powOf g.pows e = some (fld x 25 18446744073709551616) → StmtV g q s c cn cu x k (cn.setE (cn.nE + 1)) cu .none
  | add {d a b : V} : s = .atom (.add d a b) → k = 24 → cn.k = 0 → fld x 89 1048576 = cn.nA →
      fld x 233 18446744073709551616 = defSc q c → pk3V d a b (fld x 25 18446744073709551616) = true →
      StmtV g q s c cn cu x k ((cn.setA (cn.nA + 1)).setK 1) cu .none
  | hint {h : Hint} {ptr : V} {off len : ℕ} : s = .atom (.hint h) → hintHeap h = some (ptr, off, len) → k = 15 →
      fld x 89 1048576 = cn.nR → fld x 233 18446744073709551616 = defSc q c →
      vIs ptr (fld x 25 18446744073709551616) = true → fld x 129 1048576 = off →
      fld x 169 18446744073709551616 = len → StmtV g q s c cn cu x k (cn.setR (cn.nR + 1)) cu .none
  | call {f : String} {args rets : List V} {cn' : Cn} {cu' : Cur} {e : Ex} : s = .call f args rets →
      CallV q c cn cu x k args rets (g.sigOf f).retM (g.sigOf f).retEq (gargsOf g.ga f args) cn' cu' e →
      StmtV g q s c cn cu x k cn' cu' e
  | callIf {cv : V} {f : String} {args : List V} {cn' : Cn} {cu' : Cur} {e : Ex} : s = .callIf cv f args →
      CallIfV cn cu x k cv args (gargsOf g.ga f args) cn' cu' e → StmtV g q s c cn cu x k cn' cu' e
  | ret {vs : List V} {cn' : Cn} {cu' : Cur} {e : Ex} : s = .ret vs → g.lp = none →
      RetV g q c cn cu x k vs cn' cu' e → StmtV g q s c cn cu x k cn' cu' e
  | loopRet {vs : List V} {ip : ℕ} {ei : CIdx} {cn' : Cn} {cu' : Cur} {e : Ex} : s = .ret vs →
      g.lp = some (ip, ei) → LoopRetV g.m ip ei cn cu x k cn' cu' e → StmtV g q s c cn cu x k cn' cu' e

theorem eItem_view {b : Bool} {cn : Cn} {cu : Cur} {x : ℕ} {cn' : Cn} {cu' : Cur} {e : Ex}
    (h : eItem b cn cu x = some (cn', cu', e)) :
    b = true ∧ fld x 89 1048576 = cn.nE ∧ cn' = cn.setE (cn.nE + 1) ∧ cu' = cu ∧ e = .none := by
  unfold eItem at h
  obtain ⟨h1, h⟩ := cond_some h
  simp only [Bool.and_eq_true] at h1
  cases h
  exact ⟨h1.1, beq_t h1.2, by rw [beq_t h1.2], rfl, rfl⟩

theorem stmtItem_view {g : G} {q : ℕ} {s : Stmt} {c : Ctx} {cn : Cn} {cu : Cur} {x k : ℕ} {cn' : Cn} {cu' : Cur}
    {e : Ex} (h : stmtItem g q s c cn cu x k = some (cn', cu', e)) : StmtV g q s c cn cu x k cn' cu' e := by
  unfold stmtItem at h
  split at h
  · rename_i a
    unfold atomItems at h
    split at h
    · unfold loadItem at h
      obtain ⟨h1, h⟩ := cond_none h
      simp only [Bool.and_eq_true, Bool.or_eq_true] at h1
      obtain ⟨⟨⟨⟨⟨hk, hck⟩, hlv⟩, hp⟩, ho⟩, hJ⟩ := h1
      have hJ' := hJ.imp beq_t fun h ↦ And.intro (beq_t h.1) h.2
      rcases cond_or h with ⟨h2, h⟩ | ⟨h2, h⟩
      · cases h
        exact .load rfl (beq_t hk) (beq_t hck) (beq_t hlv) hp (beq_t ho) hJ' (beq_t h2)
      · obtain ⟨h3, h⟩ := cond_none h
        simp only [Bool.and_eq_true, Bool.or_eq_true] at h3
        rw [bseq_eq] at h
        obtain ⟨h4, h⟩ := cond_some h
        cases hg : (Nat.beq (fld x 169 18446744073709551616) 1 &&
            (Nat.beq (fld x 301 16) 2 || Nat.beq (fld x 301 16) 3))
        · rw [hg] at h
          cases h
          rw [beq_t h3.1.1]
          exact .loadW rfl (beq_t hk) (beq_t hck) (beq_t hlv) hp (beq_t ho) hJ' (beq_f h2) (beq_t h3.1.1)
            (beq_t h3.1.2) (h3.2.imp_left beq_t)
        · rw [hg, Bool.not_true, Bool.false_or] at h4
          rw [hg] at h
          simp only [Bool.and_eq_true, Bool.or_eq_true] at hg
          obtain ⟨hv, hE⟩ : (fld x 301 16 = 2 ∧ gwOk g cn x = true ∨ fld x 301 16 = 3) ∧
              fld x 389 4294967296 = cn.nE := by
            rcases hg.2 with hv | hv
            · rw [hv, Bool.cond_true] at h4
              refine ⟨.inl ⟨beq_t hv, h4⟩, ?_⟩
              unfold gwOk at h4
              split at h4
              · simp only [Bool.and_eq_true] at h4; exact beq_t h4.1.2
              · cases h4
            · rw [beq_t hv, show Nat.beq 3 2 = false from rfl, Bool.cond_false] at h4
              exact ⟨.inr (beq_t hv), beq_t h4⟩
          cases h
          rw [beq_t h3.1.1, hE, beq_t hg.1]
          exact .loadE rfl (beq_t hk) (beq_t hck) (beq_t hlv) hp (beq_t ho) (beq_t hg.1) hv hE (beq_f h2)
            (beq_t h3.1.1) (beq_t h3.1.2) (h3.2.imp_left beq_t)
    · unfold bitItem at h
      obtain ⟨h1, h⟩ := cond_some h
      simp only [Bool.and_eq_true] at h1
      cases h
      rw [beq_t h1.1.1.2, Nat.add_sub_cancel_left]
      exact .log2 rfl (beq_t h1.1.1.1.1.1.1) (blt_t h1.1.1.1.1.1.2) (beq_t h1.1.1.1.1.2) h1.1.1.1.2
        (beq_t h1.1.1.2) (beq_t h1.1.2) (beq_t h1.2)
    · obtain ⟨h1, h2, rfl, rfl, rfl⟩ := eItem_view h
      simp only [Bool.and_eq_true, Bool.or_eq_true] at h1
      exact .mul rfl h2 (beq_t h1.1) (h1.2.imp (fun h ↦ ⟨beq_t h.1, h.2⟩) fun h ↦ ⟨beq_t h.1, h.2⟩)
    · obtain ⟨h1, h2, rfl, rfl, rfl⟩ := eItem_view h
      simp only [Bool.and_eq_true, Bool.or_eq_true] at h1
      exact .copy (.inl rfl) (beq_t h1.1.1) h2 (beq_t h1.1.2) h1.2
    · obtain ⟨h1, h2, rfl, rfl, rfl⟩ := eItem_view h
      simp only [Bool.and_eq_true, Bool.or_eq_true] at h1
      exact .copy (.inr rfl) (beq_t h1.1.1) h2 (beq_t h1.1.2) h1.2
    · obtain ⟨h1, h2, rfl, rfl, rfl⟩ := eItem_view h
      simp only [Bool.and_eq_true] at h1
      refine .const rfl (beq_t h1.1.1.1) h2 (beq_t h1.1.1.2) h1.1.2 ?_
      have h3 := h1.2
      split at h3
      · rename_i n hn; rw [hn, beq_t h3]
      · cases h3
    · unfold addItem at h
      obtain ⟨h1, h⟩ := cond_some h
      simp only [Bool.and_eq_true] at h1
      cases h
      rw [beq_t h1.1.1.2]
      exact .add rfl (beq_t h1.1.1.1.1) (beq_t h1.1.1.1.2) (beq_t h1.1.1.2) (beq_t h1.1.2) h1.2
    · rename_i hh _
      cases hhh : hintHeap hh with
      | none => simp only [hhh] at h; cases h
      | some t =>
        obtain ⟨ptr, off, len⟩ := t
        simp only [hhh] at h
        unfold hintItem at h
        obtain ⟨h1, h⟩ := cond_some h
        simp only [Bool.and_eq_true] at h1
        cases h
        rw [beq_t h1.1.1.1.1.2]
        exact .hint rfl hhh (beq_t h1.1.1.1.1.1) (beq_t h1.1.1.1.1.2) (beq_t h1.1.1.1.2) h1.1.1.2 (beq_t h1.1.2)
          (beq_t h1.2)
    · cases h
  · exact .call rfl (callItem_view h)
  · exact .callIf rfl (callIfItem_view h)
  · split at h
    · rename_i ip ei hlp
      exact .loopRet rfl hlp (loopRetItem_view h)
    · rename_i hlp
      exact .ret rfl hlp (retItem_view h)
  · cases h

/-- **`one` by its views.** -/
theorem one_view {g : G} {q : ℕ} {s : Option Stmt} {c : Ctx} {pp fs : List Fr} {cn : Cn} {cu : Cur} {ex : Ex}
    {x : ℕ} {cn' : Cn} {cu' : Cur} {ex' : Ex}
    (h : one g q (guardAt s) (siOf g q c s) c pp fs cn cu ex x = some (cn', cu', ex')) :
    OneV g q s c pp fs cn cu x ex cn' cu' ex' := by
  rw [one_eq] at h
  obtain ⟨-, h⟩ := cond_none h
  unfold oneEx oneNone rdefOne qdefOne facOne srcOne factOne joinOne at h
  cases ex with
  | wit cw =>
    obtain ⟨e', he, h⟩ := map_some h
    cases h
    exact .wit he
  | witR c0 S lo hi nx =>
    obtain ⟨rfl, rfl, hw⟩ := witROne_view h
    exact .witR hw
  | runs c0 S lo hi d n nx =>
    dsimp only at h
    split at h
    · rename_i nx' hn
      obtain ⟨rfl, rfl, hw⟩ := witROne_view h
      exact .runs hn hw
    · cases h
  | ptsP c0 S n kk =>
    obtain ⟨h1, h⟩ := cond_none h
    simp only [Bool.and_eq_true] at h1
    obtain ⟨e', he, h⟩ := map_some h
    cases h
    exact .ptsP (beq_t h1.1.1) (beq_t h1.1.2) (beq_t h1.2) he
  | pts c0 S n nx =>
    dsimp only at h
    split at h
    · rename_i nx hn
      obtain ⟨e', he, h⟩ := map_some h
      cases h
      exact .pts hn he
    · cases h
  | mem c0 r nx =>
    dsimp only at h
    simp only [natSeq_eq] at h
    obtain ⟨h1, h2⟩ := cond_some h
    simp only [Bool.and_eq_true, Bool.or_eq_true] at h1
    cases h2
    have hk : x % 32 = 2 ∨ x % 32 = 3 ∨ x % 32 = 5 := by
      rcases h1.1.1.1 with (h | h) | h
      exacts [.inl (beq_t h), .inr (.inl (beq_t h)), .inr (.inr (beq_t h))]
    exact .mem hk (beq_t h1.1.1.2) (beq_t h1.1.2) (beq_t h1.2)
  | cells l nx =>
    dsimp only at h
    split at h
    · obtain ⟨h1, h2⟩ := cond_some h
      simp only [Bool.and_eq_true] at h1
      cases h2
      exact .cells h1.1 h1.2
    · cases h
  | rdef c0 S lo hi =>
    obtain ⟨h1, h2⟩ := cond_some h
    simp only [Bool.and_eq_true] at h1
    cases h2
    rw [beq_t h1.1.1.1.1.1.2]
    exact .rdef (beq_t h1.1.1.1.1.1.1) (beq_t h1.1.1.1.1.1.2) (beq_t h1.1.1.1.1.2) (beq_t h1.1.1.1.2)
      (beq_t h1.1.1.2) (beq_t h1.1.2) (beq_t h1.2)
  | fac l acc fin nx =>
    match l, h with
    | [], h => cases h
    | (v, o, e) :: l', h =>
      obtain ⟨h1, h2⟩ := cond_none h
      simp only [Bool.and_eq_true] at h1
      match l', h2 with
      | [], h2 =>
        obtain ⟨h3, h4⟩ := cond_some h2
        cases h4
        exact .facEnd (beq_t h1.1.1.1.1) (beq_t h1.1.1.1.2) (beq_t h1.1.1.2) (beq_t h1.1.2) (beq_t h1.2) (beq_t h3)
      | _ :: _, h2 =>
        cases h2
        exact .facMid (List.cons_ne_nil _ _) (beq_t h1.1.1.1.1) (beq_t h1.1.1.1.2) (beq_t h1.1.1.2) (beq_t h1.1.2)
          (beq_t h1.2)
  | src r lv arms =>
    dsimp only at h
    split at h
    · rename_i a e b l hft
      obtain ⟨h1, h2⟩ := cond_some h
      simp only [Bool.and_eq_true] at h1
      cases h2
      exact .src hft (beq_t h1.1.1.1) (beq_t h1.1.1.2) (beq_t h1.1.2) (beq_t h1.2)
    · cases h
  | witQ c0 S lo hi kk =>
    rcases cond_or h with ⟨h1, h2⟩ | ⟨-, h⟩
    · simp only [Bool.and_eq_true] at h1
      cases h2
      exact .witQ (beq_t h1.1.1.1.1.1) (beq_t h1.1.1.1.1.2) (beq_t h1.1.1.1.2) (beq_t h1.1.1.2) (beq_t h1.1.2)
        (beq_t h1.2)
    · obtain ⟨h1, h⟩ := cond_none h
      simp only [ptsIs, Bool.and_eq_true] at h1
      obtain ⟨e', he, h⟩ := map_some h
      cases h
      exact .ptsQ (beq_t h1.1.1.1.1) (beq_t h1.1.1.1.2) (beq_t h1.1.1.2) (blt_t h1.1.2) (blt_t h1.2) he
  | qdef c0 S lo hi kk =>
    obtain ⟨h1, h2⟩ := cond_some h
    simp only [Bool.and_eq_true] at h1
    cases h2
    rw [beq_t h1.1.1.1.1.1.1.2]
    exact .qdef (beq_t h1.1.1.1.1.1.1.1) (beq_t h1.1.1.1.1.1.1.2) (beq_t h1.1.1.1.1.1.2) (beq_t h1.1.1.1.1.2)
      (beq_t h1.1.1.1.2) (beq_t h1.1.1.2) (beq_t h1.1.2) (beq_t h1.2)
  | none =>
    dsimp only at h
    rcases cond_or h with ⟨hk, h⟩ | ⟨hk, h⟩
    · obtain ⟨h1, h2⟩ := cond_some h
      simp only [Bool.and_eq_true] at h1
      cases h2
      rw [beq_t h1.1.1]
      exact .fact (beq_t hk) (beq_t h1.1.1) (beq_t h1.1.2) h1.2
    rcases cond_or h with ⟨hk', h⟩ | ⟨hk', h⟩
    · obtain ⟨-, h2, rfl, rfl, rfl⟩ := eItem_view h
      exact .base (beq_t hk') h2
    rcases cond_or h with ⟨hk'', h⟩ | ⟨hk'', h⟩
    · split at h
      · rename_i f hf
        obtain ⟨h1, h⟩ := cond_none h
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff] at h1
        rcases cond_or h with ⟨hl, h⟩ | ⟨hl, h⟩
        · obtain ⟨h2, h3⟩ := cond_some h
          cases h3
          rw [beq_t h2]
          exact .joinW (beq_t hk'') hf h1.1.1 h1.1.2 (beq_t h1.2) (beq_t hl) (beq_t h2)
        · obtain ⟨h2, h3⟩ := cond_some h
          simp only [Bool.and_eq_true] at h2
          cases h3
          rw [beq_t h2.2]
          exact .joinR (beq_t hk'') hf h1.1.1 h1.1.2 (beq_t h1.2) (beq_t h2.1) (beq_t h2.2)
      · cases h
    rcases cond_or h with ⟨h9, h⟩ | ⟨h9, h⟩
    · unfold eqOne at h
      obtain ⟨h1, h2⟩ := cond_some h
      simp only [Bool.and_eq_true] at h1 h9
      cases h2
      rw [beq_t h1.1.1.1]
      exact .eqn (beq_t h9.1) (beq_t h9.2) (beq_t h1.1.1.1) (blt_t h1.1.1.2) (beq_t h1.1.2) h1.2
    rcases cond_or h with ⟨h10, h⟩ | ⟨h10, h⟩
    · unfold selOne at h
      obtain ⟨h1, h2⟩ := cond_some h
      simp only [Bool.and_eq_true] at h1 h10
      cases h2
      rw [beq_t h1.1.1]
      exact .sel (beq_t h10.1) (beq_t h10.2) (beq_t h1.1.1) (beq_t h1.1.2) h1.2
    · cases s with
      | none => cases h
      | some s' =>
        refine .stmt (beq_f hk) (beq_f hk') (beq_f hk'') rfl h (fun e9 e1 ↦ ?_) fun e10 e1 ↦ ?_
        · rw [show Nat.mod x 32 = 9 from e9, e1] at h9
          exact absurd h9 (by decide)
        · rw [show Nat.mod x 32 = 10 from e10, e1] at h10
          exact absurd h10 (by decide)

/-- **An item's guard** is none or its site's (`guardOk`). -/
theorem one_guard {g : G} {q gq : ℕ} {si : SI} {c : Ctx} {pp fs : List Fr} {cn : Cn} {cu : Cur} {ex : Ex} {x : ℕ}
    {r : Cn × Cur × Ex} (h : one g q gq si c pp fs cn cu ex x = some r) : guardOk gq x = true :=
  (cond_none h).1

/-! ## Counters -/

/-- Counter `i` of the walk: `0` `W`, `1` `R`, `2` `F`, `3` `E`, `4` `A`, `5` `PF`, `6` `Q`, else `EQ`. -/
def ctr (i : ℕ) (cn : Cn) : ℕ :=
  match i with
  | 0 => cn.nW
  | 1 => cn.nR
  | 2 => cn.nF
  | 3 => cn.nE
  | 4 => cn.nA
  | 5 => cn.nPF
  | 6 => cn.nQ
  | _ => cn.nEQ

/-- **`cn'` is `cn` with the counter `j` one more** (`j ≤ 7`), or none (`j = 8`). -/
def Bump (cn cn' : Cn) (j : ℕ) : Prop := ∀ i ≤ 7, ctr i cn' = ctr i cn + if i = j then 1 else 0

theorem bump_ctr {cn cn' : Cn} {j : ℕ} (h : Bump cn cn' j) {i : ℕ} (hi : i ≤ 7) :
    ctr i cn' = ctr i cn ∨ ctr i cn' = ctr i cn + 1 := by
  rw [h i hi]; split <;> simp

theorem bump_self (cn : Cn) : Bump cn cn 8 := by
  intro i hi
  have : i ≠ 8 := by omega
  simp [this]

theorem bump_w (cn : Cn) : Bump cn (cn.setW (cn.nW + 1)) 0 := by
  obtain ⟨⟩ := cn; intro i hi; match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
theorem bump_r (cn : Cn) : Bump cn (cn.setR (cn.nR + 1)) 1 := by
  obtain ⟨⟩ := cn; intro i hi; match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
theorem bump_f (cn : Cn) : Bump cn (cn.setF (cn.nF + 1)) 2 := by
  obtain ⟨⟩ := cn; intro i hi; match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
theorem bump_e (cn : Cn) : Bump cn (cn.setE (cn.nE + 1)) 3 := by
  obtain ⟨⟩ := cn; intro i hi; match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
theorem bump_a (cn : Cn) : Bump cn ((cn.setA (cn.nA + 1)).setK 1) 4 := by
  obtain ⟨⟩ := cn; intro i hi; match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
theorem bump_wk (cn : Cn) : Bump cn ((cn.setW (cn.nW + 1)).setK 1) 0 := by
  obtain ⟨⟩ := cn; intro i hi; match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
theorem bump_pf (cn : Cn) : Bump cn (cn.setPF (cn.nPF + 1)) 5 := by
  obtain ⟨⟩ := cn; intro i hi; match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
theorem bump_q (cn : Cn) : Bump cn (cn.setQ (cn.nQ + 1)) 6 := by
  obtain ⟨⟩ := cn; intro i hi; match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
theorem bump_eq (cn : Cn) : Bump cn (cn.setEQ (cn.nEQ + 1)) 7 := by
  obtain ⟨⟩ := cn; intro i hi; match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
theorem bump_k (cn : Cn) (v : ℕ) : Bump cn (cn.setK v) 8 := by
  obtain ⟨⟩ := cn; intro i hi; match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
theorem bump_s (cn : Cn) (v : ℕ) : Bump cn (cn.setS v) 8 := by
  obtain ⟨⟩ := cn; intro i hi; match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

theorem preV_cn {sl : ℕ → Option (ℕ × ℕ)} {cn : Cn} {cu : Cur} {x k : ℕ} {cn' : Cn} {cu' : Cur} {e : Ex}
    (h : PreV sl cn cu x k cn' cu' e) : cn' = cn := by cases h <;> rfl

theorem loopRetV_cn {m ip : ℕ} {ei : CIdx} {cn : Cn} {cu : Cur} {x k : ℕ} {cn' : Cn} {cu' : Cur} {e : Ex}
    (h : LoopRetV m ip ei cn cu x k cn' cu' e) : cn' = cn := by cases h <;> rfl

/-- A read defining an `E` row moves the counters of `W` and `E`, by one each. -/
theorem loadE_ctr (cn : Cn) {i : ℕ} (hi : i ≤ 7) :
    ctr i (((cn.setW (cn.nW + 1)).setK 1).setE (cn.nE + 1)) = ctr i cn + if i = 0 ∨ i = 3 then 1 else 0 := by
  obtain ⟨⟩ := cn; match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

theorem stmtV_ctr {g : G} {q : ℕ} {s : Stmt} {c : Ctx} {cn : Cn} {cu : Cur} {x k : ℕ} {cn' : Cn} {cu' : Cur}
    {e : Ex} (h : StmtV g q s c cn cu x k cn' cu' e) {i : ℕ} (hi : i ≤ 7) :
    ctr i cn' = ctr i cn ∨ ctr i cn' = ctr i cn + 1 := by
  cases h with
  | load => exact bump_ctr (bump_k cn 1) hi
  | loadW => exact bump_ctr (bump_wk cn) hi
  | loadE => rw [loadE_ctr cn hi]; split <;> simp
  | log2 => exact bump_ctr (bump_k cn _) hi
  | mul => exact bump_ctr (bump_e cn) hi
  | copy => exact bump_ctr (bump_e cn) hi
  | const => exact bump_ctr (bump_e cn) hi
  | add => exact bump_ctr (bump_a cn) hi
  | hint => exact bump_ctr (bump_r cn) hi
  | call _ h =>
    cases h with
    | pre h => rw [preV_cn h]; exact bump_ctr (bump_self cn) hi
    | post => exact bump_ctr (bump_w cn) hi
    | postR => exact bump_ctr (bump_self cn) hi
    | postQ => exact bump_ctr (bump_self cn) hi
    | postP => exact bump_ctr (bump_pf cn) hi
    | eqd => exact bump_ctr (bump_eq cn) hi
    | retM => exact bump_ctr (bump_e cn) hi
    | deadW => exact bump_ctr (bump_w cn) hi
    | deadR => exact bump_ctr (bump_r cn) hi
    | drun => exact bump_ctr (bump_r cn) hi
  | callIf _ h =>
    cases h with
    | pre h => rw [preV_cn h]; exact bump_ctr (bump_self cn) hi
    | sum => exact bump_ctr (bump_s cn _) hi
    | run => exact bump_ctr (bump_self cn) hi
    | runQ => exact bump_ctr (bump_self cn) hi
  | ret _ _ h =>
    cases h with
    | fas => exact bump_ctr (bump_w cn) hi
    | pre h => rw [preV_cn h]; exact bump_ctr (bump_self cn) hi
    | retM => exact bump_ctr (bump_self cn) hi
    | pb => exact bump_ctr (bump_self cn) hi
    | rb => exact bump_ctr (bump_self cn) hi
    | eq => exact bump_ctr (bump_k cn _) hi
  | loopRet _ _ h => rw [loopRetV_cn h]; exact bump_ctr (bump_self cn) hi

/-- **An item moves each counter by at most one.** -/
theorem one_ctr {g : G} {q : ℕ} {s : Option Stmt} {c : Ctx} {pp fs : List Fr} {cn : Cn} {cu : Cur} {ex : Ex}
    {x : ℕ} {cn' : Cn} {cu' : Cur} {ex' : Ex}
    (h : one g q (guardAt s) (siOf g q c s) c pp fs cn cu ex x = some (cn', cu', ex'))
    {i : ℕ} (hi : i ≤ 7) : ctr i cn' = ctr i cn ∨ ctr i cn' = ctr i cn + 1 := by
  cases one_view h with
  | rdef => exact bump_ctr (bump_r cn) hi
  | qdef => exact bump_ctr (bump_q cn) hi
  | fact => exact bump_ctr (bump_f cn) hi
  | base => exact bump_ctr (bump_e cn) hi
  | eqn => exact bump_ctr (bump_e cn) hi
  | sel => exact bump_ctr (bump_e cn) hi
  | joinW => exact bump_ctr (bump_w cn) hi
  | joinR => exact bump_ctr (bump_r cn) hi
  | stmt _ _ _ _ h => exact stmtV_ctr (stmtItem_view h) hi
  | _ => exact bump_ctr (bump_self cn) hi

/-! ## Chains of items -/

/-- **The items `L` of a position so far**: a chain of `one` steps from `(cn0, cu0, ex0)`. -/
inductive Path (g : G) (q : ℕ) (s : Option Stmt) (c : Ctx) (pp fs : List Fr) (cn0 : Cn) (cu0 : Cur) (ex0 : Ex) :
    List ℕ → Cn → Cur → Ex → Prop
  | refl : Path g q s c pp fs cn0 cu0 ex0 [] cn0 cu0 ex0
  | tail {L : List ℕ} {cn : Cn} {cu : Cur} {ex : Ex} {x : ℕ} {cn' : Cn} {cu' : Cur} {ex' : Ex} :
      Path g q s c pp fs cn0 cu0 ex0 L cn cu ex →
        one g q (guardAt s) (siOf g q c s) c pp fs cn cu ex x = some (cn', cu', ex') →
      Path g q s c pp fs cn0 cu0 ex0 (L ++ [x]) cn' cu' ex'

variable {g : G} {q : ℕ} {s : Option Stmt} {c : Ctx} {pp fs : List Fr}

theorem Path.head {cn0 : Cn} {cu0 : Cur} {ex0 : Ex} {x : ℕ} {cn1 : Cn} {cu1 : Cur} {ex1 : Ex}
    (h1 : one g q (guardAt s) (siOf g q c s) c pp fs cn0 cu0 ex0 x = some (cn1, cu1, ex1)) {cn : Cn} {cu : Cur}
    {ex : Ex} {L : List ℕ} (h : Path g q s c pp fs cn1 cu1 ex1 L cn cu ex) :
    Path g q s c pp fs cn0 cu0 ex0 (x :: L) cn cu ex := by
  induction h with
  | refl => exact .tail .refl h1
  | tail _ h2 ih => exact .tail ih h2

theorem steps_ctr_le {i : ℕ} (hi : i ≤ 7) {L : List ℕ} {cn : Cn} {cu : Cur} {ex : Ex} {cnE : Cn} {cuE : Cur}
    (h : Steps g q s c pp fs L cn cu ex cnE cuE) : ctr i cn ≤ ctr i cnE := by
  induction h with
  | nil => exact le_rfl
  | cons h1 _ ih => rcases one_ctr h1 hi with e | e <;> omega

/-- **The item defining a row**: in a chain of items, the one that moves counter `i` from `r` to `r + 1`, with the
items before it and after it. -/
theorem steps_row {i : ℕ} (hi : i ≤ 7) {r : ℕ} {L : List ℕ} {cn : Cn} {cu : Cur} {ex : Ex} {cnE : Cn} {cuE : Cur}
    (h : Steps g q s c pp fs L cn cu ex cnE cuE) (h1 : ctr i cn ≤ r) (h2 : r < ctr i cnE) :
    ∃ cn1 cu1 ex1 x cn2 cu2 ex2 L1 L2, x ∈ L ∧ (∀ y ∈ L1, y ∈ L) ∧ (∀ y ∈ L2, y ∈ L) ∧
      Path g q s c pp fs cn cu ex L1 cn1 cu1 ex1 ∧
      one g q (guardAt s) (siOf g q c s) c pp fs cn1 cu1 ex1 x = some (cn2, cu2, ex2) ∧ ctr i cn1 = r ∧
      ctr i cn2 = r + 1 ∧
      Steps g q s c pp fs L2 cn2 cu2 ex2 cnE cuE := by
  induction h with
  | nil => omega
  | @cons x L cn cn1 cn' cu cu1 cu' ex ex1 ho hs ih =>
    rcases one_ctr ho hi with e | e
    · obtain ⟨a, b, d, y, e1, e2, e3, L1, L2, hy, hL1, hL, hp, h3, h4, h5, h6⟩ := ih (by omega) h2
      refine ⟨a, b, d, y, e1, e2, e3, x :: L1, L2, List.mem_cons_of_mem _ hy, fun z hz ↦ ?_,
        fun z hz ↦ List.mem_cons_of_mem _ (hL z hz), hp.head ho, h3, h4, h5, h6⟩
      rcases List.mem_cons.mp hz with rfl | hz
      exacts [List.mem_cons_self .., List.mem_cons_of_mem _ (hL1 z hz)]
    · by_cases hr : ctr i cn = r
      · exact ⟨cn, cu, ex, x, cn1, cu1, ex1, [], L, List.mem_cons_self .., (fun z hz ↦ by cases hz),
          fun z hz ↦ List.mem_cons_of_mem _ hz, .refl, ho, hr, by omega, hs⟩
      · obtain ⟨a, b, d, y, e1, e2, e3, L1, L2, hy, hL1, hL, hp, h3, h4, h5, h6⟩ := ih (by omega) h2
        refine ⟨a, b, d, y, e1, e2, e3, x :: L1, L2, List.mem_cons_of_mem _ hy, fun z hz ↦ ?_,
          fun z hz ↦ List.mem_cons_of_mem _ (hL z hz), hp.head ho, h3, h4, h5, h6⟩
        rcases List.mem_cons.mp hz with rfl | hz
        exacts [List.mem_cons_self .., List.mem_cons_of_mem _ (hL1 z hz)]

/-- Between monotone counts, a row's step. -/
theorem seg_of {f : ℕ → ℕ} : ∀ (N : ℕ), (∀ q < N, f q ≤ f (q + 1)) → ∀ r, f 0 ≤ r → r < f N →
    ∃ q < N, f q ≤ r ∧ r < f (q + 1)
  | 0, _, r, h1, h2 => by omega
  | N + 1, hm, r, h1, h2 => by
    by_cases h : r < f N
    · obtain ⟨q, hq, h3, h4⟩ := seg_of N (fun q hq ↦ hm q (by omega)) r h1 h
      exact ⟨q, by omega, h3, h4⟩
    · exact ⟨N, by omega, by omega, h2⟩

/-! ## What an expectation forces -/

/-- **A guarantee run's row expected**: the next item defines it (kind 21), the next `R` row. -/
theorem steps_rdef {L : List ℕ} {cn : Cn} {cu : Cur} {c0 S lo hi : ℕ} {cnE : Cn} {cuE : Cur}
    (h : Steps g q s c pp fs L cn cu (.rdef c0 S lo hi) cnE cuE) :
    ∃ x L', L = x :: L' ∧ x % 32 = 21 ∧ fld x 89 1048576 = cn.nR ∧ fld x 25 18446744073709551616 = c0 ∧
      fld x 129 1048576 = S ∧ fld x 169 18446744073709551616 = lo ∧ fld x 233 18446744073709551616 = hi ∧
      fld x 305 18446744073709551616 = defSc q c ∧ Steps g q s c pp fs L' (cn.setR (cn.nR + 1)) cu .none cnE cuE := by
  cases h with
  | cons ho hs =>
    cases one_view ho with
    | rdef h1 h2 h3 h4 h5 h6 h7 => exact ⟨_, _, rfl, h1, h2, h3, h4, h5, h6, h7, hs⟩

/-- A falling arm is among the arms from the first falling one. -/
theorem ftArms_mem : ∀ {l : List (ℕ × ℕ × Bool)} {a : ℕ × ℕ × Bool}, a ∈ l → a.2.2 = true → a ∈ ftArms l
  | y :: l, a, ha, hf => by
    have e : ftArms (y :: l) = cond y.2.2 (y :: l) (ftArms l) := rfl
    rw [e]
    cases hy : y.2.2
    · rcases List.mem_cons.mp ha with rfl | ha
      · rw [hy] at hf; cases hf
      · exact ftArms_mem ha hf
    · exact ha

theorem steps_src' {r lv : ℕ} : ∀ {L : List ℕ} {cn : Cn} {cu : Cur} {l : List (ℕ × ℕ × Bool)} {cnE : Cn} {cuE : Cur},
    Steps g q s c pp fs L cn cu (.src r lv l) cnE cuE → ∀ a ∈ l, a.2.2 = true → ∃ x ∈ L, x % 32 = 17 ∧
      fld x 89 1048576 = r ∧ fld x 297 16 = lv ∧ fld x 25 18446744073709551616 = a.2.1 + a.1 * 1048576
  | _, _, _, _, _, _, .cons ho hs, a, ha, hf => by
    cases one_view ho with
    | @src _ _ a0 e0 b0 _ l' hft h1 h2 h3 h4 =>
      have ha' := ftArms_mem ha hf
      rw [hft] at ha'
      rcases List.mem_cons.mp ha' with rfl | ha'
      · exact ⟨_, List.mem_cons_self .., h1, h2, h3, h4⟩
      · unfold srcEx at hs
        split at hs
        · rename_i hn
          have := ftArms_mem ha' hf
          rw [hn] at this; cases this
        · obtain ⟨x, hx, h⟩ := steps_src' hs a (ftArms_mem ha' hf) hf
          exact ⟨x, List.mem_cons_of_mem _ hx, h⟩

/-- **The sources of a join expected**: one item per falling arm (kind 17), of its block. -/
theorem steps_src {r lv : ℕ} {L : List ℕ} {cn : Cn} {cu : Cur} {arms : List (ℕ × ℕ × Bool)} {cnE : Cn} {cuE : Cur}
    (h : Steps g q s c pp fs L cn cu (srcEx r lv arms) cnE cuE) : ∀ a ∈ arms, a.2.2 = true → ∃ x ∈ L, x % 32 = 17 ∧
      fld x 89 1048576 = r ∧ fld x 297 16 = lv ∧ fld x 25 18446744073709551616 = a.2.1 + a.1 * 1048576 := by
  intro a ha hf
  unfold srcEx at h
  split at h
  · rename_i hn
    have := ftArms_mem ha hf
    rw [hn] at this; cases this
  · exact steps_src' h a (ftArms_mem ha hf) hf

/-! ## Cursors and arms -/

theorem skipTo_rec {α : Type} {a : α} {t : List α} : ∀ (n : ℕ) (l : List α),
    Nat.rec (motive := fun _ => List α → Option (α × List α))
      (fun l => match l with
        | a :: t => some (a, t)
        | [] => none)
      (fun _ r l => match l with
        | _ :: t => r t
        | [] => none) n l = some (a, t) → a ∈ l ∧ ∀ y ∈ t, y ∈ l
  | 0, a' :: t', h => by
    cases h
    exact ⟨List.mem_cons_self .., fun y hy ↦ List.mem_cons_of_mem _ hy⟩
  | 0, [], h => by cases h
  | n + 1, _ :: t', h => by
    obtain ⟨h1, h2⟩ := skipTo_rec n t' h
    exact ⟨List.mem_cons_of_mem _ h1, fun y hy ↦ List.mem_cons_of_mem _ (h2 y hy)⟩
  | n + 1, [], h => by cases h

/-- **An entry taken by its index** is among the list's, and so are the entries after it. -/
theorem skipTo_mem {α : Type} {l : List α} {i Z : ℕ} {a : α} {t : List α} (h : skipTo l i Z = some (a, t)) :
    a ∈ l ∧ ∀ y ∈ t, y ∈ l := by
  unfold skipTo at h
  obtain ⟨-, h⟩ := cond_none h
  exact skipTo_rec _ l h

/-- **A nonempty arm is entered**: its start, end and whether it falls through are among a frame's arms. -/
theorem mem_entd : ∀ (a : ℕ) {bs : List (List Stmt)} {i : ℕ} {b : List Stmt}, bs[i]? = some b → b ≠ [] →
    (a + sizeA (bs.take i), a + sizeA (bs.take i) + sizeL b, !endsRetR b) ∈ entd a bs
  | _, [], _, _, h, _ => by cases h
  | a, b' :: bs, 0, b, h, hb => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    have : b'.isEmpty = false := by cases b' <;> simp_all
    simp only [entd, this, Bool.cond_false, List.take_zero, sizeA, Nat.add_zero]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  | a, b' :: bs, i + 1, b, h, hb => by
    simp only [List.getElem?_cons_succ] at h
    have := mem_entd (a + sizeL b') h hb
    simp only [entd, List.take_succ_cons, sizeA]
    refine List.mem_append_left _ ?_
    rwa [← Nat.add_assoc]

/-! ## Along the walk -/

theorem ctr_cs {i : ℕ} (hi : i ≤ 7) (I : List ℕ) (fr : List Fr) (cn : Cn) :
    ctr i (cs ⟨I, fr, cn.nW, cn.nR, cn.nF, cn.nE, cn.nA, cn.nPF, cn.nQ, cn.nEQ⟩) = ctr i cn := by
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

variable {ss : List Stmt}

/-- **A position of the walk**: its frames, its items (a prefix of the stream, each of the position), a chain of
`one` steps from the walk's counters and the statement's lists, its obligations, the state after. -/
theorem walk_pos (hn : sizeL ss < 1048575) {F : ℕ → WS} (h0 : (F 0).fr = [])
    (hs : ∀ q s c, AtB ss q s c → step g (F q) q s c = some (F (q + 1))) {q : ℕ} (hq : q < sizeL ss) :
    ∃ s c fs1 L cnE cuE, AtB ss q s c ∧ PopOk ss q (popF c.t (F q).fr).1 ∧ InOk ss q fs1 ∧
      (F q).I = L ++ (F (q + 1)).I ∧ (∀ x ∈ L, fld x 5 1048576 = q) ∧
      Steps g q (some s) c (popF c.t (F q).fr).1 fs1 L (cs (F q)) (curOf g s) .none cnE cuE ∧
      fin g s cnE.k cuE = true ∧ (∀ i ≤ 7, ctr i (cs (F (q + 1))) = ctr i cnE) ∧
      (F (q + 1)).fr = push q s c fs1 := by
  obtain ⟨s, c, hat⟩ := atL_exists ⟨sizeL ss, 1048575, 0⟩ 0 ss q (Nat.zero_le _) (by omega)
  obtain ⟨hp, fs1, L, cn, cu, hin, -, hI, hL, hst, hf, he⟩ := walk_at hn h0 hs hat
  refine ⟨s, c, fs1, L, cn, cu, hat, hp, hin, hI, hL, hst, hf, fun i hi ↦ ?_, by rw [he]⟩
  rw [he]; exact ctr_cs hi _ _ _

/-- The stream left at a position is a suffix of the whole. -/
theorem walk_suffix (hn : sizeL ss < 1048575) {F : ℕ → WS} (h0 : (F 0).fr = [])
    (hs : ∀ q s c, AtB ss q s c → step g (F q) q s c = some (F (q + 1))) :
    ∀ q, q ≤ sizeL ss → ∀ x ∈ (F q).I, x ∈ (F 0).I
  | 0, _, _, hx => hx
  | q + 1, hq, x, hx => by
    obtain ⟨-, -, -, L, -, -, -, -, -, hI, -⟩ := walk_pos hn h0 hs (show q < sizeL ss by omega)
    exact walk_suffix hn h0 hs q (by omega) x (by rw [hI]; exact List.mem_append_right _ hx)

/-- **The rows defined before the exit**: counter `i` moves from `r` to `r + 1` at one item of one position. -/
theorem walk_row (hn : sizeL ss < 1048575) {F : ℕ → WS} (h0 : (F 0).fr = [])
    (hs : ∀ q s c, AtB ss q s c → step g (F q) q s c = some (F (q + 1))) {i r : ℕ} (hi : i ≤ 7)
    (h1 : ctr i (cs (F 0)) ≤ r) (h2 : r < ctr i (cs (F (sizeL ss)))) :
    ∃ q s c fs1, AtB ss q s c ∧ PopOk ss q (popF c.t (F q).fr).1 ∧ InOk ss q fs1 ∧
      ∃ cn1 cu1 ex1 x cn2 cu2 ex2 L1 L2 cnE cuE, x ∈ (F 0).I ∧ (∀ y ∈ L1, y ∈ (F 0).I ∧ fld y 5 1048576 = q) ∧
        (∀ y ∈ L2, y ∈ (F 0).I ∧ fld y 5 1048576 = q) ∧ fld x 5 1048576 = q ∧
        Path g q (some s) c (popF c.t (F q).fr).1 fs1 (cs (F q)) (curOf g s) .none L1 cn1 cu1 ex1 ∧
        one g q (guardAt (some s)) (stmtItem g q s c) c (popF c.t (F q).fr).1 fs1 cn1 cu1 ex1 x =
          some (cn2, cu2, ex2) ∧ ctr i cn1 = r ∧ ctr i cn2 = r + 1 ∧
        Steps g q (some s) c (popF c.t (F q).fr).1 fs1 L2 cn2 cu2 ex2 cnE cuE ∧
        fin g s cnE.k cuE = true := by
  obtain ⟨q, hq, h3, h4⟩ := seg_of (f := fun q ↦ ctr i (cs (F q))) (sizeL ss) (fun q hq ↦ by
    obtain ⟨_, _, _, _, _, _, -, -, -, -, -, hst, -, hc, -⟩ := walk_pos hn h0 hs hq
    rw [hc i hi]; exact steps_ctr_le hi hst) r h1 h2
  obtain ⟨s, c, fs1, L, cnE, cuE, hat, hp, hin, hI, hL, hst, hf, hc, -⟩ := walk_pos hn h0 hs hq
  rw [hc i hi] at h4
  obtain ⟨cn1, cu1, ex1, x, cn2, cu2, ex2, L1, L2, hx, hL1, hL2, hpa, ho, e1, e2, hst2⟩ := steps_row hi hst h3 h4
  have hsub : ∀ y ∈ L, y ∈ (F 0).I := fun y hy ↦
    walk_suffix hn h0 hs q (by omega) y (by rw [hI]; exact List.mem_append_left _ hy)
  exact ⟨q, s, c, fs1, hat, hp, hin, cn1, cu1, ex1, x, cn2, cu2, ex2, L1, L2, cnE, cuE, hsub x hx,
    fun y hy ↦ ⟨hsub y (hL1 y hy), hL y (hL1 y hy)⟩, fun y hy ↦ ⟨hsub y (hL2 y hy), hL y (hL2 y hy)⟩, hL x hx, hpa,
    ho, e1, e2, hst2, hf⟩

/-- **Where items are taken**: a position `q < sizeL ss` (its statement, context, frames popped and around), or the
exit (no statement, the root context, every frame left popped, none around). -/
def Site (ss : List Stmt) (F : ℕ → WS) (q : ℕ) (so : Option Stmt) (c : Ctx) (pp fs : List Fr) : Prop :=
  (∃ s, so = some s ∧ AtB ss q s c ∧ pp = (popF c.t (F q).fr).1 ∧ PopOk ss q pp ∧ InOk ss q fs) ∨
    (q = sizeL ss ∧ so = none ∧ c = ⟨sizeL ss, 1048575, 0⟩ ∧ pp = (F q).fr ∧ PopOk ss q pp ∧ fs = [])

/-- The lists a site's items start from. -/
def cur0 (g : G) : Option Stmt → Cur
  | some s => curOf g s
  | none => Cur.e

/-- **The rows of a walk**: counter `i` moves from `r` to `r + 1` at one item of one site, the exit's included (its
step ending at the state `wX`). -/
theorem walk_row_all (hn : sizeL ss < 1048575) {F : ℕ → WS} (h0 : (F 0).fr = [])
    (hs : ∀ q s c, AtB ss q s c → step g (F q) q s c = some (F (q + 1))) {wX : WS}
    (hx : stepWith g (sizeL ss) 0 (root (sizeL ss)) noItem Cur.e (fun _ _ => true) (fun _ => [])
      (F (sizeL ss)) = some wX) {i r : ℕ} (hi : i ≤ 7) (h1 : ctr i (cs (F 0)) ≤ r) (h2 : r < ctr i (cs wX)) :
    ∃ q so c pp fs, Site ss F q so c pp fs ∧
      ∃ cn1 cu1 ex1 x cn2 cu2 ex2 L1 L2 cnE cuE, x ∈ (F 0).I ∧ (∀ y ∈ L1, y ∈ (F 0).I ∧ fld y 5 1048576 = q) ∧
        (∀ y ∈ L2, y ∈ (F 0).I ∧ fld y 5 1048576 = q) ∧ fld x 5 1048576 = q ∧
        Path g q so c pp fs (cs (F q)) (cur0 g so) .none L1 cn1 cu1 ex1 ∧
        one g q (guardAt so) (siOf g q c so) c pp fs cn1 cu1 ex1 x = some (cn2, cu2, ex2) ∧ ctr i cn1 = r ∧
        ctr i cn2 = r + 1 ∧
        Steps g q so c pp fs L2 cn2 cu2 ex2 cnE cuE := by
  have hk := walk_frames hn h0 hs _ le_rfl
  obtain ⟨fs1, L, cnX, cuX, ha, hI, hL, -, hst, -, he⟩ := stepWith_spec (so := none) hx
  have hpop : popF (root (sizeL ss)).t (F (sizeL ss)).fr = ((F (sizeL ss)).fr, []) := exit_pop hn hk
  rw [hpop] at ha hst
  cases ha
  by_cases hr : r < ctr i (cs (F (sizeL ss)))
  · obtain ⟨q, s, c, fs1, hat, hp, hin, cn1, cu1, ex1, x, cn2, cu2, ex2, L1, L2, cnE, cuE, hxI, hL1, hL2, hxq, hpa,
      ho, e1, e2, hst2, -⟩ := walk_row hn h0 hs hi h1 hr
    exact ⟨q, some s, c, _, fs1, .inl ⟨s, rfl, hat, rfl, hp, hin⟩, cn1, cu1, ex1, x, cn2, cu2, ex2, L1, L2, cnE, cuE,
      hxI, hL1, hL2, hxq, hpa, ho, e1, e2, hst2⟩
  · have h2' : r < ctr i cnX := by rw [he] at h2; rwa [ctr_cs hi] at h2
    obtain ⟨cn1, cu1, ex1, x, cn2, cu2, ex2, L1, L2, hx, hL1, hL2, hpa, ho, e1, e2, hst2⟩ :=
      steps_row hi hst (by omega) h2'
    have hp : PopOk ss (sizeL ss) (F (sizeL ss)).fr := stk_exit hk
    have hsub : ∀ y ∈ L, y ∈ (F 0).I := fun y hy ↦
      walk_suffix hn h0 hs _ le_rfl y (by rw [hI]; exact List.mem_append_left _ hy)
    exact ⟨sizeL ss, none, _, _, [], .inr ⟨rfl, rfl, rfl, rfl, hp, rfl⟩, cn1, cu1, ex1, x, cn2, cu2, ex2, L1, L2, _, _,
      hsub x hx, fun y hy ↦ ⟨hsub y (hL1 y hy), hL y (hL1 y hy)⟩, fun y hy ↦ ⟨hsub y (hL2 y hy), hL y (hL2 y hy)⟩,
      hL x hx, hpa, ho, e1, e2, hst2⟩

end

end LeanVM.Guest.CoreMode.HLoc
