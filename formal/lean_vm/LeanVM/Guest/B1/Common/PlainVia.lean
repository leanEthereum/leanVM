/-
  LeanVM.Guest.B1.Common.PlainVia

  A flat run reading only through given pointers at given offsets, its token loads too, decided on its statements;
  a tree's token accesses in a region (`Tree.TokAt`), node by node; `Tree.PlainIn` from both.
-/

module

public import LeanVM.Guest.B1.Common.PlainFlat

/-!
# Reads through pointers at offsets

`plainVia tkf ptrs s`: the statement reads memory, but at a token load, only through a pointer of `ptrs` at an
offset in its range, its hints on the stack, and runs no frame address; `tokVia tkf tptrs s`: its token loads
through `tptrs`. On a flat run, each pointer `g^b` (`PtrsIn`), its reads are words `b + k` for `k` in the
pointer's range (`plain_via`, `tok_via`).

`Tree.TokAt P tk Y t`: each token access of `t` is at a word of `Y`; it holds of a node whose own token loads are
there over callees that have it (`tokAt_node`). `plainIn_of_at`: reads in `X`, token accesses in `Y`, each word of
`X` in `R` or a data cell of the tree off `Y`, give `Tree.PlainIn` on `R`.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-! ## Pointers at offsets -/

/-- Offset `off` of pointer `p` in the range of one of `ptrs` (a pointer, offsets `[lo, hi)`). -/
def offIn (ptrs : List (V × ℕ × ℕ)) (p : V) (off : ℕ) : Bool :=
  ptrs.any fun q => q.1 == p && decide (q.2.1 ≤ off) && decide (off < q.2.2)

/-- **A statement reading through `ptrs`**: a load not of a token value (`tkf`) through a pointer of `ptrs` in
its range, its hints' words on the stack, no frame run. -/
def plainVia (tkf : V → Bool) (ptrs : List (V × ℕ × ℕ)) : Stmt → Bool
  | .atom (.load d p off) => tkf d || offIn ptrs p off
  | .atom (.hint h) => hintIn [] h
  | .atom (.frameAddr _ run) => run.isEmpty
  | _ => true

/-- **A statement's token loads through `tptrs`.** -/
def tokVia (tkf : V → Bool) (tptrs : List (V × ℕ × ℕ)) : Stmt → Bool
  | .atom (.load d p off) => !tkf d || offIn tptrs p off
  | _ => true

/-- **Pointers powers of `g`**, each offset in a pointer's range a word of `X`. -/
def PtrsIn (σ : Val) (ptrs : List (V × ℕ × ℕ)) (X : ℕ → Prop) : Prop :=
  ∀ q ∈ ptrs, ∃ b, σ q.1 = gen ^ b ∧ ∀ k, q.2.1 ≤ k → k < q.2.2 → X (b + k)

/-- The words an event's token loads read. -/
def _root_.LeanVM.Guest.Memory.Ev.tokAddrs (tkf : V → Bool) (σ : Val) : Ev → List K
  | .atom (.load d p off) => if tkf d = true then [ldAddr σ p off] else []
  | _ => []

section

variable {σ : Val} {X Y : ℕ → Prop}

theorem PtrsIn.append {p q : List (V × ℕ × ℕ)} (hp : PtrsIn σ p X) (hq : PtrsIn σ q X) : PtrsIn σ (p ++ q) X :=
  fun r hr => (List.mem_append.mp hr).elim (hp r) (hq r)

theorem PtrsIn.mono {p : List (V × ℕ × ℕ)} (h : PtrsIn σ p X) (hXY : ∀ i, X i → Y i) : PtrsIn σ p Y := fun r hr =>
  let ⟨b, hb, hk⟩ := h r hr
  ⟨b, hb, fun k h1 h2 => hXY _ (hk k h1 h2)⟩

theorem offIn_sound {ptrs : List (V × ℕ × ℕ)} (hX : PtrsIn σ ptrs X) {p : V} {off : ℕ}
    (h : offIn ptrs p off = true) : ∃ i, ldAddr σ p off = addressOfIndex i ∧ X i := by
  simp only [offIn, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨q, hq, ⟨rfl, h1⟩, h2⟩ := h
  obtain ⟨b, hb, hX'⟩ := hX q hq
  exact ⟨b + off, gpow_ptr hb off, hX' off h1 h2⟩

/-- **A flat run reading through pointers at offsets** reads, but its token loads, words of `X`. -/
theorem plain_via {tkf : V → Bool} {ptrs : List (V × ℕ × ℕ)} {l : List Stmt} (hl : l.all sFlat = true)
    (hp : l.all (plainVia tkf ptrs) = true) (hX : PtrsIn σ ptrs X) :
    ∀ e ∈ l.flatMap (flEvs σ), ∀ A ∈ e.plainAddrs tkf σ, ∃ i, A = addressOfIndex i ∧ X i := by
  intro e he A hA
  obtain ⟨a, rfl⟩ := atom_of_plainAddrs hA
  have hs := List.all_eq_true.mp hp _ (atom_mem_flat hl he)
  have hnil : ∀ q ∈ ([] : List (V × ℕ)), ∃ b, σ q.1 = gen ^ b ∧ ∀ k < q.2, X (b + k) :=
    fun q hq => (List.not_mem_nil hq).elim
  cases a with
  | load d p off =>
    simp only [Ev.plainAddrs] at hA
    split at hA
    · exact (List.not_mem_nil hA).elim
    · rename_i hd
      rw [List.mem_singleton] at hA
      subst hA
      simp only [plainVia, Bool.or_eq_true] at hs
      rcases hs with hs | hs
      · exact absurd hs hd
      · obtain ⟨i, hi, hXi⟩ := offIn_sound hX hs
        exact ⟨i, hi, hXi⟩
  | hint h =>
    simp only [Ev.plainAddrs] at hA
    simp only [plainVia] at hs
    cases h <;> simp only [hintIn] at hs <;> simp only [Core.Hint.heapAddrs] at hA <;>
      first | exact (List.not_mem_nil hA).elim | exact destIn_sound hnil hs A hA
  | frameAddr p run =>
    simp only [plainVia, List.isEmpty_iff] at hs
    subst hs
    simp [Ev.plainAddrs, atomEqns] at hA
  | rangeCheck => simp [Ev.plainAddrs] at hA
  | touch => simp [Ev.plainAddrs] at hA
  | _ => simp [Ev.plainAddrs, atomEqns] at hA

/-- **A flat run's token loads through pointers at offsets** read words of `Y`. -/
theorem tok_via {tkf : V → Bool} {tptrs : List (V × ℕ × ℕ)} {l : List Stmt} (hl : l.all sFlat = true)
    (hp : l.all (tokVia tkf tptrs) = true) (hY : PtrsIn σ tptrs Y) :
    ∀ e ∈ l.flatMap (flEvs σ), ∀ A ∈ e.tokAddrs tkf σ, ∃ i, A = addressOfIndex i ∧ Y i := by
  intro e he A hA
  cases e with
  | atom a =>
    cases a with
    | load d p off =>
      have hs := List.all_eq_true.mp hp _ (atom_mem_flat hl he)
      simp only [Ev.tokAddrs] at hA
      split at hA
      · rename_i hd
        rw [List.mem_singleton] at hA
        subst hA
        simp only [tokVia, Bool.or_eq_true, Bool.not_eq_true'] at hs
        rcases hs with hs | hs
        · rw [hd] at hs; cases hs
        · exact offIn_sound hY hs
      · exact (List.not_mem_nil hA).elim
    | _ => simp [Ev.tokAddrs] at hA
  | _ => simp [Ev.tokAddrs] at hA

end

/-! ## Token accesses in a region -/

section Tok

variable {P : Core.Program} {tk : FnId → V → Bool} {X Y R : ℕ → Prop}

/-- **Token accesses in a region**: each token access of `t` is at a word of `Y`. -/
def _root_.LeanVM.Guest.Memory.Tree.TokAt (P : Core.Program) (tk : FnId → V → Bool) (Y : ℕ → Prop) (t : Tree) :
    Prop :=
  ∀ a ∈ t.accs P tk, ∃ i, a.2 = addressOfIndex i ∧ Y i

/-- A node's access is one of its own token loads' or one of a callee's. -/
theorem mem_evAccs {f : FnId} {σ : Val} : ∀ (es : List Ev) (D : List V) (ks : List (List TokAcc)) (a : TokAcc),
    a ∈ evAccs tk f σ D es ks → (∃ e ∈ es, a.2 ∈ e.tokAddrs (tk f) σ) ∨ ∃ l ∈ ks, a ∈ l
  | [], _, _, a, h => by simp [evAccs] at h
  | e :: es, D, ks, a, h => by
    rw [evAccs, List.mem_append] at h
    have h2 : ∀ l ∈ (evAcc tk f σ D e ks).2, l ∈ ks := by
      intro l hl
      cases e with
      | atom a' => cases a' <;> exact hl
      | inK _ => exact hl
      | call _ _ _ =>
        rcases ks with _ | ⟨k, ks⟩
        · exact hl
        · exact List.mem_cons_of_mem _ hl
      | skip _ _ =>
        rcases ks with _ | ⟨k, ks⟩
        · exact hl
        · exact List.mem_cons_of_mem _ hl
    rcases h with h | h
    · cases e with
      | atom a' =>
        cases a' with
        | load d p off =>
          simp only [evAcc] at h
          split at h
          · rename_i hd
            rw [List.mem_singleton] at h
            subst h
            exact Or.inl ⟨_, List.mem_cons_self, by simp [Ev.tokAddrs, hd]⟩
          · exact (List.not_mem_nil h).elim
        | _ => simp [evAcc] at h
      | inK _ => simp [evAcc] at h
      | call _ _ _ =>
        rcases ks with _ | ⟨k, ks⟩
        · simp [evAcc] at h
        · exact Or.inr ⟨k, List.mem_cons_self, h⟩
      | skip _ _ =>
        rcases ks with _ | ⟨k, ks⟩
        · simp [evAcc] at h
        · exact Or.inr ⟨k, List.mem_cons_self, h⟩
    · rcases mem_evAccs es _ _ a h with ⟨e', he', ha⟩ | ⟨l, hl, ha⟩
      · exact Or.inl ⟨e', List.mem_cons_of_mem _ he', ha⟩
      · exact Or.inr ⟨l, h2 l hl, ha⟩

theorem mem_accsKids : ∀ {ks : List Tree} {l : List TokAcc}, l ∈ Tree.accsKids P tk ks → ∃ k ∈ ks, l = k.accs P tk
  | [], _, h => by rw [Tree.accsKids] at h; exact (List.not_mem_nil h).elim
  | k :: ks, l, h => by
    rw [accsKids_cons] at h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨k, List.mem_cons_self, rfl⟩
    · obtain ⟨k', hk', rfl⟩ := mem_accsKids h
      exact ⟨k', List.mem_cons_of_mem _ hk', rfl⟩

theorem tokAt_phantom {f : FnId} {σ : Val} : (Tree.phantom f σ).TokAt P tk Y := fun a ha => by
  rw [accs_phantom] at ha
  exact (List.not_mem_nil ha).elim

/-- **A node's token accesses in `Y`**: its own token loads' and its callees'. -/
theorem tokAt_node {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree}
    (hown : ∀ e ∈ (Tree.node f σ bufs kids).events P, ∀ A ∈ e.tokAddrs (tk f) σ, ∃ i, A = addressOfIndex i ∧ Y i)
    (hk : ∀ k ∈ kids, k.TokAt P tk Y) : (Tree.node f σ bufs kids).TokAt P tk Y := fun a ha => by
  rw [Tree.accs] at ha
  rcases mem_evAccs _ _ _ a ha with ⟨e, he, hA⟩ | ⟨l, hl, hal⟩
  · exact hown e he _ hA
  · obtain ⟨k, hk', rfl⟩ := mem_accsKids hl
    exact hk k hk' a hal

theorem _root_.LeanVM.Guest.Memory.Tree.TokAt.mono {t : Tree} (h : t.TokAt P tk X) (hXY : ∀ i, X i → Y i) :
    t.TokAt P tk Y := fun a ha =>
  let ⟨i, hi, hx⟩ := h a ha
  ⟨i, hi, hXY i hx⟩

/-- **Plain reads off the token cells**: reads in `X`, token accesses in `Y`, each word of `X` in `R` or a data cell
of `t` no word of `Y` names. -/
theorem plainIn_of_at {t : Tree} (hX : t.PlainAt P tk X) (hY : t.TokAt P tk Y)
    (h : ∀ i, X i → R i ∨ (t.DataAddrs P (addressOfIndex i) ∧ ∀ j, Y j → addressOfIndex j ≠ addressOfIndex i)) :
    t.PlainIn P tk R := by
  intro A hA
  obtain ⟨i, rfl, hi⟩ := hX A hA
  rcases h i hi with h | ⟨hd, hn⟩
  · exact Or.inl ⟨i, rfl, h⟩
  · refine Or.inr ⟨hd, fun hT => ?_⟩
    obtain ⟨j, hj, hYj⟩ := hY _ hT
    exact hn j hYj hj.symm

end Tok

end
end LeanVM.Guest.B1
