/-
  LeanVM.Guest.CheckStatic

  A window's static checks: the parts of `checkWin` that do not run its code.
-/

module

public import LeanVM.Guest.CheckSound
public import LeanVM.Guest.TrieFacts
public import LeanVM.Guest.CheckSplit
public import LeanVM.Guest.B2C.KernelList

/-!
# The windows' static checks

What the completeness and frame proofs read off a function's windows' checks is static: each
window's cells consecutive (`Cert.contOk`), its insertions (`Cert.insOk`), and at the first window
the parameters at cells `2, 3, …` (`runAt`). `StaticOk` is that part of every window's `checkWin`
(`winStatic_of`), decided on its own (`staticFast`) without running the windows' code.
-/

namespace LeanVM.Guest.Check

open LeanVM.Guest.Exec

@[expose] public section

/-- Window `i`'s static checks: its cells follow the window before's, its insertions, and at the
first window the parameters at the cells from `2`. -/
noncomputable def winStatic (cf : Core.Fn) (C : Cert) (i : ℕ) : Bool :=
  C.contOk i && C.insOk (listElementOrDefault C.ins i []) &&
    (bif i == 0 then (C.locAt i).seq fun loc ↦ runAt loc 2 cf.params else true)

/-- Every window of a function passes its static checks. -/
def StaticOk (cf : Core.Fn) (C : Cert) : Prop := ∀ i ≤ C.cuts.length, winStatic cf C i = true

/-! ## The static checks in one pass

Window by window, `winStatic` reads `los`, `cells` and `ins` by index, each insertion's window by
index, and builds window `0`'s cells' trie for its parameters. `staticFast` walks `los` and `cells` in
step once (`contL`); when some window takes insertions, it stores each window's start and cells by its
index (`winT`), where an insertion reads its window, each window's insertions in order reading on from the cell the
one before read (`insL`, a cursor: the certificates list them by window and value); and it reads the parameters'
cells off window `0`'s list (`parW`). -/

/-- A list's length, by its recursor. -/
def lenS {α : Type} (l : List α) : ℕ := List.rec (motive := fun _ ↦ ℕ) 0 (fun _ _ r ↦ Nat.succ r) l

/-- The windows' starts `los` from `e` on: each the one before plus its window's cells (`[]` past
`cells`' end), walked in step. -/
def contL (los : List ℕ) : List (List ℕ) → ℕ → Bool :=
  List.rec (motive := fun _ ↦ List (List ℕ) → ℕ → Bool) (fun _ _ ↦ true)
    (fun lo _ r cells e ↦ Nat.beq lo e &&
      List.rec (motive := fun _ ↦ Bool) (r [] lo)
        (fun cs cells' _ ↦ natSeq (Nat.add lo (lenS cs)) fun e' ↦ r cells' e') cells) los

/-- Each window's start and cells (`[]` past `cells`' end) stored by its index from `i` into `t`. -/
noncomputable def winT (los : List ℕ) : List (List ℕ) → ℕ → Trie (ℕ × List ℕ) → Trie (ℕ × List ℕ) :=
  List.rec (motive := fun _ ↦ List (List ℕ) → ℕ → Trie (ℕ × List ℕ) → Trie (ℕ × List ℕ)) (fun _ _ t ↦ t)
    (fun lo _ r cells i t ↦ natSeq (Nat.succ i) fun i' ↦
      List.rec (motive := fun _ ↦ Trie (ℕ × List ℕ)) ((setF (lo, []) indexDepth t i).seq fun t ↦ r [] i' t)
        (fun cs cells' _ ↦ (setF (lo, cs) indexDepth t i).seq fun t ↦ r cells' i' t) cells) los

/-- Entry `n` of a list, by the recursors. -/
def nthO (l : List ℕ) : ℕ → Option ℕ :=
  List.rec (motive := fun _ ↦ ℕ → Option ℕ) (fun _ ↦ none)
    (fun a _ r n ↦ bif Nat.beq n 0 then some a else natSeq (Nat.sub n 1) r) l

/-- Insertion `p` against the windows' trie `W` of a function of `n` cuts (`insOk`'s test). -/
noncomputable def insW (W : Trie (ℕ × List ℕ)) (n : ℕ) (p : ℕ × ℕ × ℕ) : Bool :=
  Nat.ble p.2.2 n && Option.rec (motive := fun _ ↦ Bool) false
    (fun e ↦ Nat.ble e.1 p.1 && Option.rec (motive := fun _ ↦ Bool) false (fun c ↦ Nat.beq c p.2.1)
      (nthO e.2 (Nat.sub p.1 e.1))) (getF W p.2.2)

/-- `l.drop n`, read as `nthO` reads `l[n]?`. -/
def dropO (l : List ℕ) : ℕ → List ℕ :=
  List.rec (motive := fun _ ↦ ℕ → List ℕ) (fun _ ↦ [])
    (fun a t r n ↦ bif Nat.beq n 0 then a :: t else natSeq (Nat.sub n 1) r) l

/-- A cursor in window `w`'s cells, from `lo`: the offset `k` reached and the cells `cs` from it. -/
abbrev Cur := ℕ × ℕ × ℕ × List ℕ

/-- The cursor at offset `k` of window `w` from `lo`, its cells `cs` from there, if the first is `c`. -/
def atCell (c w lo k : ℕ) (cs : List ℕ) : Option Cur :=
  List.rec (motive := fun _ ↦ Option Cur) none (fun c' _ _ ↦ bif Nat.beq c' c then some (w, lo, k, cs) else none) cs

/-- **Insertion `p` from the cursor `q`**: `insW`'s test, the cell read on from the cursor when `p` is in its window
at or past its offset, else from the start of `p`'s window; the cursor at `p`'s cell. -/
noncomputable def insCur (W : Trie (ℕ × List ℕ)) (n : ℕ) (p : ℕ × ℕ × ℕ) (q : Cur) : Option Cur :=
  bif Nat.ble p.2.2 n then
    (bif Nat.beq p.2.2 q.1 && Nat.ble (Nat.add q.2.1 q.2.2.1) p.1 then
      atCell p.2.1 q.1 q.2.1 (Nat.sub p.1 q.2.1) (dropO q.2.2.2 (Nat.sub (Nat.sub p.1 q.2.1) q.2.2.1))
    else Option.rec (motive := fun _ ↦ Option Cur) none
      (fun e ↦ bif Nat.ble e.1 p.1 then atCell p.2.1 p.2.2 e.1 (Nat.sub p.1 e.1) (dropO e.2 (Nat.sub p.1 e.1))
        else none) (getF W p.2.2))
  else none

/-- A window's insertions in order, each from the cursor the one before leaves. -/
noncomputable def insL (W : Trie (ℕ × List ℕ)) (n : ℕ) (ps : List (ℕ × ℕ × ℕ)) (q : Cur) : Bool :=
  List.rec (motive := fun _ ↦ Cur → Bool) (fun _ ↦ true)
    (fun p _ r q ↦ Option.rec (motive := fun _ ↦ Bool) false r (insCur W n p q)) ps q

/-- Every window's insertions against its cells, when there are any. -/
noncomputable def insAll (C : Cert) (n : ℕ) : Bool :=
  bif B2C.allR (fun ps ↦ ps.isEmpty) C.ins then true
  else (winT C.los C.cells 0 .nil).seq (fun W ↦ B2C.allR (fun ps ↦ insL W n ps (Nat.succ n, 0, 0, [])) C.ins)

/-- The values `vs` at cells `base, base + 1, …` in window `0`'s own cells `cs` from value `lo`, none
of them among its insertions `ps` (`runAt` on `Cert.locAt 0`, without building its trie). -/
noncomputable def parW (cs : List ℕ) (lo : ℕ) (ps : List (ℕ × ℕ × ℕ)) : List Core.V → ℕ → Bool :=
  List.rec (motive := fun _ ↦ ℕ → Bool) (fun _ ↦ true)
    (fun v _ r base ↦ B2C.allR (fun p ↦ !Nat.beq p.1 v.idx) ps && Nat.ble lo v.idx &&
      cs[v.idx - lo]? == some base && r (Nat.succ base))

/-- Window `0`'s cells and insertions fit the tries' keys, and the parameters are at cells `2, 3, …`. -/
noncomputable def paramsFast (cf : Core.Fn) (C : Cert) : Bool :=
  Nat.blt (Nat.add (listElementOrDefault C.los 0 0) (lenS (listElementOrDefault C.cells 0 []))) (2 ^ indexDepth) &&
    B2C.allR (fun p ↦ Nat.blt (Nat.succ p.1) (2 ^ indexDepth)) (listElementOrDefault C.ins 0 []) &&
    parW (listElementOrDefault C.cells 0 []) (listElementOrDefault C.los 0 0) (listElementOrDefault C.ins 0 []) cf.params 2

/-- **Every window's static checks in one pass**: a start and cells for each window, the starts
consecutive, every insertion of every window against its window's cells, the parameters at window `0`. -/
noncomputable def staticFast (cf : Core.Fn) (C : Cert) : Bool :=
  natSeq (lenS C.cuts) fun n ↦
  Nat.ble (Nat.succ n) (lenS C.los) && contL C.los C.cells 0 &&
    insAll C n && paramsFast cf C

theorem nthO_eq : ∀ (l : List ℕ) (n : ℕ), nthO l n = l[n]?
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | a :: l, n + 1 => by
    show (bif Nat.beq (n + 1) 0 then some a else natSeq (Nat.sub (n + 1) 1) (nthO l)) = _
    rw [natSeq_eq, show Nat.sub (n + 1) 1 = n from Nat.add_sub_cancel _ _, nthO_eq l n]; rfl

theorem dropO_eq : ∀ (l : List ℕ) (n : ℕ), dropO l n = l.drop n
  | [], _ => by simp [dropO]
  | _ :: _, 0 => rfl
  | a :: l, n + 1 => by
    show (bif Nat.beq (n + 1) 0 then a :: l else natSeq (Nat.sub (n + 1) 1) (dropO l)) = _
    rw [natSeq_eq, show Nat.sub (n + 1) 1 = n from Nat.add_sub_cancel _ _, dropO_eq l n]; rfl

/-- A cursor of a function of `n` cuts in the windows `W`: past the windows, or at its offset of a window's cells. -/
def CurOk (W : Trie (ℕ × List ℕ)) (n : ℕ) (q : Cur) : Prop :=
  q.1 ≤ n → ∃ cells, getF W q.1 = some (q.2.1, cells) ∧ q.2.2.2 = cells.drop q.2.2.1

theorem atCell_spec {c w lo k : ℕ} {cells : List ℕ} {q : Cur} (h : atCell c w lo k (cells.drop k) = some q) :
    cells[k]? = some c ∧ q = (w, lo, k, cells.drop k) := by
  unfold atCell at h
  rw [← List.head?_drop]
  rcases hd : cells.drop k with _ | ⟨c', t⟩
  · rw [hd] at h; cases h
  · rw [hd] at h
    change (bif Nat.beq c' c then some (w, lo, k, c' :: t) else none) = some q at h
    cases hb : Nat.beq c' c
    · rw [hb] at h; cases h
    · rw [hb] at h
      rw [Nat.beq_eq] at hb
      cases h
      exact ⟨by simp [hb], rfl⟩

/-- **A step of the cursor passes `insW`'s test**, and leaves a cursor. -/
theorem insCur_spec {W : Trie (ℕ × List ℕ)} {n : ℕ} {p : ℕ × ℕ × ℕ} {q q' : Cur} (hq : CurOk W n q)
    (h : insCur W n p q = some q') : insW W n p = true ∧ CurOk W n q' := by
  -- the cell at offset `k` of a window `(lo, cells)` of `W` at `p`'s window
  have fin : ∀ lo cells, getF W p.2.2 = some (lo, cells) → lo ≤ p.1 → Nat.ble p.2.2 n = true →
      atCell p.2.1 p.2.2 lo (p.1 - lo) (cells.drop (p.1 - lo)) = some q' → insW W n p = true ∧ CurOk W n q' := by
    intro lo cells hg hlo hn ha
    obtain ⟨hc, rfl⟩ := atCell_spec ha
    refine ⟨?_, fun _ ↦ ⟨cells, hg, rfl⟩⟩
    simp only [insW, hn, hg, Bool.true_and, Nat.ble_eq.mpr hlo]
    rw [show Nat.sub p.1 lo = p.1 - lo from rfl, nthO_eq, hc]
    exact Nat.beq_refl _
  unfold insCur at h
  cases hn : Nat.ble p.2.2 n
  · rw [hn] at h; cases h
  rw [hn] at h
  simp only [Bool.cond_true] at h
  cases hc : (Nat.beq p.2.2 q.1 && Nat.ble (Nat.add q.2.1 q.2.2.1) p.1)
  · rw [hc] at h
    simp only [Bool.cond_false] at h
    rcases hg : getF W p.2.2 with _ | ⟨lo, cells⟩
    · rw [hg] at h; cases h
    · rw [hg] at h
      change (bif Nat.ble lo p.1 then atCell p.2.1 p.2.2 lo (Nat.sub p.1 lo) (dropO cells (Nat.sub p.1 lo))
        else none) = some q' at h
      cases hl : Nat.ble lo p.1
      · rw [hl] at h; cases h
      · rw [hl, Bool.cond_true, dropO_eq] at h
        exact fin lo cells hg (Nat.ble_eq.mp hl) hn h
  · rw [hc, Bool.cond_true] at h
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hc
    obtain ⟨hw, hk⟩ := hc
    obtain ⟨w, lo, k, cs⟩ := q
    simp only at hw hk h
    subst hw
    obtain ⟨cells, hg, hcs⟩ := hq (Nat.ble_eq.mp hn)
    simp only at hg hcs
    subst hcs
    have hk' : lo + k ≤ p.1 := hk
    rw [dropO_eq, List.drop_drop, show k + Nat.sub (Nat.sub p.1 lo) k = p.1 - lo by
      show k + ((p.1 - lo) - k) = p.1 - lo; omega] at h
    exact fin lo cells hg (by omega) hn h

/-- **A window's insertions in order pass `insW`'s test**, from any cursor. -/
theorem insL_spec {W : Trie (ℕ × List ℕ)} {n : ℕ} :
    ∀ (ps : List (ℕ × ℕ × ℕ)) (q : Cur), CurOk W n q → insL W n ps q = true → ∀ p ∈ ps, insW W n p = true
  | [], _, _, _ => fun _ h ↦ absurd h List.not_mem_nil
  | p :: ps, q, hq, h => by
    change Option.rec (motive := fun _ ↦ Bool) false (insL W n ps) (insCur W n p q) = true at h
    rcases hc : insCur W n p q with _ | q'
    · rw [hc] at h; cases h
    · rw [hc] at h
      obtain ⟨h1, h2⟩ := insCur_spec hq hc
      exact List.forall_mem_cons.mpr ⟨h1, insL_spec ps q' h2 h⟩

theorem lenS_eq {α : Type} : ∀ l : List α, lenS l = l.length
  | [] => rfl
  | _ :: l => by show Nat.succ (lenS l) = _; rw [lenS_eq l]; rfl

private theorem nth_cons_succ {α : Type} (a : α) (l : List α) (i : ℕ) (d : α) :
    listElementOrDefault (a :: l) (i + 1) d = listElementOrDefault l i d := rfl

private theorem nth_nil {α : Type} (i : ℕ) (d : α) : listElementOrDefault [] i d = d := by cases i <;> rfl

/-- `contL`'s first start is `e`, and each start the one before plus its window's cells. -/
theorem contL_spec : ∀ (los : List ℕ) (cells : List (List ℕ)) (e : ℕ), contL los cells e = true →
    (los ≠ [] → listElementOrDefault los 0 0 = e) ∧
    ∀ i, i + 1 < los.length → listElementOrDefault los (i + 1) 0 =
      listElementOrDefault los i 0 + (listElementOrDefault cells i []).length
  | [], _, _, _ => ⟨fun h ↦ absurd rfl h, fun _ h ↦ absurd h (by simp)⟩
  | lo :: los, cells, e, h => by
    have hrec : ∀ cells' e', contL los cells' e' = true → (los ≠ [] → listElementOrDefault los 0 0 = e') ∧
        ∀ i, i + 1 < los.length → listElementOrDefault los (i + 1) 0 =
          listElementOrDefault los i 0 + (listElementOrDefault cells' i []).length :=
      fun cells' e' h' ↦ contL_spec los cells' e' h'
    have h0 : Nat.beq lo e = true ∧ ∃ c cells', (c, cells') = (listElementOrDefault cells 0 [], cells.tail) ∧
        contL los cells' (lo + c.length) = true := by
      cases cells with
      | nil =>
        have h' : (Nat.beq lo e && contL los [] lo) = true := h
        rw [Bool.and_eq_true] at h'
        exact ⟨h'.1, [], [], rfl, by simpa using h'.2⟩
      | cons c cells =>
        have h' : (Nat.beq lo e && natSeq (Nat.add lo (lenS c)) fun e' ↦ contL los cells e') = true := h
        rw [Bool.and_eq_true, natSeq_eq, lenS_eq] at h'
        exact ⟨h'.1, c, cells, rfl, h'.2⟩
    obtain ⟨hb, c, cells', hcc, hc⟩ := h0
    rw [Nat.beq_eq] at hb
    obtain ⟨hcd, hct⟩ := Prod.mk.inj hcc
    obtain ⟨hr0, hr⟩ := hrec cells' _ hc
    refine ⟨fun _ ↦ hb, fun i hi ↦ ?_⟩
    cases i with
    | zero =>
      rw [nth_cons_succ, hr0 (by intro h; subst h; simp at hi)]
      show lo + c.length = lo + _
      rw [hcd]
    | succ i =>
      rw [nth_cons_succ, nth_cons_succ, hr i (by simpa using hi), hct]
      cases cells with
      | nil => simp [nth_nil]
      | cons _ _ => rfl

/-- What `winT` stores at `w`: a window's start and cells from index `i`, or what `t` held. -/
theorem winT_get : ∀ (los : List ℕ) (cells : List (List ℕ)) (i : ℕ) (t : Trie (ℕ × List ℕ)) {w : ℕ}
    {b : ℕ × List ℕ}, getF (winT los cells i t) w = some b →
      (i ≤ w ∧ b = (listElementOrDefault los (w - i) 0, listElementOrDefault cells (w - i) [])) ∨ getF t w = some b
  | [], _, _, _, _, _, h => .inr h
  | lo :: los, cells, i, t, w, b, h => by
    have key : ∀ (c : List ℕ) (cells' : List (List ℕ)), c = listElementOrDefault cells 0 [] →
        (∀ k, listElementOrDefault cells' k [] = listElementOrDefault cells (k + 1) []) →
        getF (winT los cells' (i + 1) (setF (lo, c) indexDepth t i)) w = some b →
        (i ≤ w ∧ b = (listElementOrDefault (lo :: los) (w - i) 0, listElementOrDefault cells (w - i) [])) ∨
          getF t w = some b := by
      intro c cells' hc hk h
      rcases winT_get los cells' (i + 1) _ h with ⟨hw, hb⟩ | h'
      · refine .inl ⟨by omega, ?_⟩
        rw [hb, show w - i = (w - (i + 1)) + 1 by omega, nth_cons_succ, hk]
      · rcases getF_setF h' with ⟨hw, hb⟩ | h''
        · subst hw; refine .inl ⟨le_refl _, ?_⟩
          rw [hb, Nat.sub_self, hc]; rfl
        · exact .inr h''
    cases cells with
    | nil =>
      have h' : getF (natSeq (Nat.succ i) fun i' ↦ (setF (lo, []) indexDepth t i).seq fun t ↦ winT los [] i' t) w =
        some b := h
      rw [natSeq_eq, Trie.seq_eq] at h'
      exact key [] [] (by simp [nth_nil]) (fun k ↦ by simp [nth_nil]) h'
    | cons c cells =>
      have h' : getF (natSeq (Nat.succ i) fun i' ↦
          (setF (lo, c) indexDepth t i).seq fun t ↦ winT los cells i' t) w = some b := h
      rw [natSeq_eq, Trie.seq_eq] at h'
      exact key c cells rfl (fun k ↦ rfl) h'

theorem runAt_of_parW {cs : List ℕ} {lo : ℕ} {ps : List (ℕ × ℕ × ℕ)}
    (hb : lo + cs.length < 2 ^ indexDepth) (hp : ∀ p ∈ ps, p.1 + 1 < 2 ^ indexDepth) :
    ∀ (vs : List Core.V) (base : ℕ), parW cs lo ps vs base = true →
      runAt (insTrie ps (locTrieFrom cs lo .nil)) base vs = true
  | [], _, _ => rfl
  | v :: vs, base, h => by
    replace h : (B2C.allR (fun p ↦ !Nat.beq p.1 v.idx) ps && Nat.ble lo v.idx && cs[v.idx - lo]? == some base &&
      parW cs lo ps vs (Nat.succ base)) = true := h
    simp only [Bool.and_eq_true, B2C.allR_eq, List.all_eq_true, Bool.not_eq_true', Nat.ble_eq,
      beq_iff_eq] at h
    obtain ⟨⟨⟨hn, hlo⟩, hc⟩, hr⟩ := h
    have hr' := runAt_of_parW hb hp vs (Nat.succ base) hr
    simp only [runAt, Bool.and_eq_true, beq_iff_eq]
    refine ⟨?_, hr'⟩
    have hnot : v.idx ∉ ps.map (·.1) := by
      simp only [List.mem_map, not_exists, not_and]
      intro p hp' he
      have := hn p hp'
      simp [he] at this
    have hlt : v.idx - lo < cs.length := by
      rcases Nat.lt_or_ge (v.idx - lo) cs.length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at hc; cases hc
    unfold cellOf
    rw [insTrie_getF_of_not ps _ _ hp hnot, locTrieFrom_getF cs lo _ _ hb]
    simp only [hlo, true_and, show v.idx < lo + cs.length by omega, ↓reduceIte, hc]
    rfl

/-- **The one-pass check gives every window's static checks.** -/
theorem staticOk_of_fast {cf : Core.Fn} {C : Cert} (h : staticFast cf C = true) : StaticOk cf C := by
  simp only [staticFast, natSeq_eq, Bool.and_eq_true, Nat.ble_eq, lenS_eq] at h
  obtain ⟨⟨⟨hlen, hcont⟩, hins⟩, hpar⟩ := h
  obtain ⟨hc0, hcs⟩ := contL_spec _ _ _ hcont
  intro i hi
  simp only [winStatic, Trie.seq_eq, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp only [Cert.contOk, Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · cases hi0 : (i == 0)
      · rfl
      · simp only [Bool.cond_true, beq_iff_eq]
        exact hc0 (by intro h; rw [h] at hlen; simp at hlen)
    · cases hb : Nat.blt i C.cuts.length
      · rfl
      · simp only [Bool.cond_true, beq_iff_eq]
        exact hcs i (by rw [Nat.blt_eq] at hb; omega)
  · simp only [Cert.insOk, List.all_eq_true, Bool.and_eq_true]
    intro p hp
    have hmem : listElementOrDefault C.ins i [] ∈ C.ins ∨ listElementOrDefault C.ins i [] = [] := by
      rcases Nat.lt_or_ge i C.ins.length with hl | hl
      · rw [nth_eq hl]; exact .inl (List.getElem_mem hl)
      · exact .inr (nth_of_le hl)
    rcases hmem with hm | hm
    · unfold insAll at hins
      cases hE : B2C.allR (fun ps ↦ ps.isEmpty) C.ins
      · rw [hE] at hins
        simp only [Bool.cond_false, Trie.seq_eq, B2C.allR_eq, List.all_eq_true] at hins
        have hw := insL_spec _ _ (fun h ↦ absurd h (Nat.not_succ_le_self _)) (hins _ hm) p hp
        simp only [insW, Bool.and_eq_true, Nat.ble_eq] at hw
        obtain ⟨hn, hg⟩ := hw
        rcases hget : getF (winT C.los C.cells 0 .nil) p.2.2 with _ | e
        · rw [hget] at hg; exact absurd hg (by simp)
        · rw [hget] at hg
          simp only [Bool.and_eq_true, Nat.ble_eq] at hg
          obtain ⟨hlo, hc⟩ := hg
          rcases winT_get _ _ _ _ hget with ⟨-, he⟩ | hnil
          · subst he
            simp only [Nat.sub_zero] at hc
            refine ⟨⟨Nat.ble_eq.mpr hn, Nat.ble_eq.mpr hlo⟩, ?_⟩
            rw [show Nat.sub p.1 (listElementOrDefault C.los p.2.2 0) = p.1 - listElementOrDefault C.los p.2.2 0 from rfl,
              nthO_eq] at hc
            rcases hx : (listElementOrDefault C.cells p.2.2 [])[p.1 - listElementOrDefault C.los p.2.2 0]? with _ | c
            · rw [hx] at hc; exact absurd hc (by simp)
            · rw [hx] at hc
              have hc' : c = p.2.1 := by simpa using hc
              rw [hc']; exact beq_self_eq_true _
          · simp [getF_eq] at hnil
      · have hE' := hE
        simp only [B2C.allR_eq, List.all_eq_true, List.isEmpty_iff] at hE'
        rw [hE' _ hm] at hp; simp at hp
    · rw [hm] at hp; simp at hp
  · cases hi0 : (i == 0)
    · rfl
    · rw [beq_iff_eq] at hi0; subst hi0
      simp only [paramsFast, Bool.and_eq_true, Nat.blt_eq, B2C.allR_eq, List.all_eq_true, lenS_eq] at hpar
      obtain ⟨⟨hb, hp⟩, hw⟩ := hpar
      simp only [Bool.cond_true, Cert.locAt, Trie.seq_eq]
      exact runAt_of_parW hb (fun p hp' ↦ hp p hp') _ _ hw

variable {G : Glob} {f : CompiledFunction} {cf : Core.Fn} {C : Cert}

/-- A window's check passes its static checks. -/
theorem winStatic_of {main : Bool} {i : ℕ} (hc : checkWin G f cf C main i = true) : winStatic cf C i = true := by
  unfold checkWin at hc
  rcases hR : execWinS C.facts f (C.cutAt i).J (C.cutAt i).env ((C.succAt i).drop 1) (C.endAt f i) with
    ⟨segs, dead⟩
  rw [hR] at hc
  simp only [listSeq_eq, Trie.seq_eq, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, -⟩, -⟩, h0⟩, -⟩ := hc
  simp only [winStatic, Trie.seq_eq, Bool.and_eq_true]
  refine ⟨⟨h1, h2⟩, ?_⟩
  cases hi : (i == 0)
  · rfl
  · rw [hi] at h0
    simp only [Bool.cond_true, Bool.and_eq_true] at h0
    simpa [Trie.seq_eq] using h0.1

theorem winStatic_parts {i : ℕ} (h : winStatic cf C i = true) :
    C.contOk i = true ∧ C.insOk (listElementOrDefault C.ins i []) = true := by
  simp only [winStatic, Trie.seq_eq, Bool.and_eq_true] at h
  exact h.1

/-- The windows' cells are consecutive. -/
theorem StaticOk.cont (hs : StaticOk cf C) : Cont C C.cuts.length := by
  refine ⟨?_, fun i hi ↦ ?_⟩
  · have := (winStatic_parts (hs 0 (Nat.zero_le _))).1
    simp only [Cert.contOk, beq_self_eq_true, Bool.cond_true, Bool.and_eq_true, beq_iff_eq] at this
    exact this.1
  · have := (winStatic_parts (hs i (by omega))).1
    simp only [Cert.contOk, Nat.blt_eq.mpr hi, Bool.cond_true, Bool.and_eq_true, beq_iff_eq] at this
    exact this.2

/-- A window's insertions. -/
theorem StaticOk.ins (hs : StaticOk cf C) {i : ℕ} (hi : i ≤ C.cuts.length) :
    C.insOk (listElementOrDefault C.ins i []) = true :=
  (winStatic_parts (hs i hi)).2

/-- The first window places the parameters at cells `2, 3, …`. -/
theorem StaticOk.params (hs : StaticOk cf C) :
    ∀ m (hm : m < cf.params.length), C.locs.getD cf.params[m].idx 0 = 2 + m := by
  have hcont := hs.cont
  have h := hs 0 (Nat.zero_le _)
  have hins := (winStatic_parts h).2
  simp only [winStatic, Trie.seq_eq, Bool.and_eq_true, beq_self_eq_true, Bool.cond_true] at h
  intro m hm
  have := runAt_sound h.2 m hm
  unfold cellOf at this
  rcases hg : getF (C.locAt 0) cf.params[m].idx with _ | c
  · rw [hg, Option.getD_none] at this; omega
  · rw [hg, Option.getD_some] at this
    rw [locAt_val hcont (Nat.zero_le _) hins rfl hg, this]

end

end LeanVM.Guest.Check
