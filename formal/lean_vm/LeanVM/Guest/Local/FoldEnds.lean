/-
  LeanVM.Guest.Local.FoldEnds

  A walk given more arm ends than it uses: the same walk, the extra ends left after it.
-/

module

public import LeanVM.Guest.Local.Fold

/-!
# A walk with more arm ends

`foldL_ends`: if `foldL step ss c p st es` returns `x`, then the walk from `es ++ m` returns `x`
with `m` after its ends left (`withEnds`), and likewise for a statement and a list of arms. So a
walk cut into pieces, each checked with its own arm ends, is the whole walk with the pieces' ends
joined.
-/

namespace LeanVM.Guest.Local

open LeanVM.Guest.Core

@[expose] public section

variable {St : Type}

variable {step : St → ℕ → Stmt → Ctx → Option St}

/-- A walk's result with `m` after its arm ends left. -/
def withEnds (m : List ℕ) (x : FoldR St) : FoldR St := (x.1, x.2.1, x.2.2 ++ m)

theorem armRun_ends {r : Ctx → ℕ → St → List ℕ → Option (FoldR St)} (m : List ℕ)
    (hr : ∀ c a st es y, r c a st es = some y → r c a st (es ++ m) = some (withEnds m y)) {t a : ℕ} {st : St}
    {es : List ℕ} {x : FoldR St} (h : armRun r t a st es = some x) :
    armRun r t a st (es ++ m) = some (withEnds m x) := by
  obtain ⟨e, es0, rfl, hx, h0⟩ := armRun_spec h
  show bindO (r ⟨e, t, a⟩ a st (es0 ++ m)) (fun y ↦ bif Nat.beq y.1 e then some y else none) = _
  rw [hr _ _ _ _ _ h0, bindO_some]
  simp [withEnds, hx]

theorem leafF_ends (m : List ℕ) {s : Stmt} {c : Ctx} {p : ℕ} {st : St} {es : List ℕ} {x : FoldR St}
    (h : leafF step s c p st es = some x) : leafF step s c p st (es ++ m) = some (withEnds m x) := by
  obtain ⟨st1, h1, h⟩ := bindO_eq_some h
  rw [seqN_eq] at h
  cases h
  unfold leafF
  rw [h1, bindO_some, seqN_eq]
  rfl

mutual
/-- **A statement's walk with more arm ends**: the same, those left after it. -/
theorem foldS_ends (m : List ℕ) : ∀ (s : Stmt) {c : Ctx} {p : ℕ} {st : St} {es : List ℕ} {x : FoldR St},
    foldS step s c p st es = some x → foldS step s c p st (es ++ m) = some (withEnds m x)
  | .ite y z n, c, p, st, es, x, h => by
      rw [foldS_ite] at h ⊢
      obtain ⟨st1, h1, h⟩ := bindO_eq_some h
      obtain ⟨r, hz, hn⟩ := bindO_eq_some h
      unfold iteF
      rw [h1, bindO_some, armRun_ends m (fun _ _ _ _ _ hy ↦ foldL_ends m z hy) hz, bindO_some]
      exact armRun_ends m (fun _ _ _ _ _ hy ↦ foldL_ends m n hy) hn
  | .match_ y arms, c, p, st, es, x, h => by
      rw [foldS_match] at h ⊢
      obtain ⟨st1, h1, h⟩ := bindO_eq_some h
      unfold matchF
      rw [h1, bindO_some]
      exact foldA_ends m arms h
  | .atom _, _, _, _, _, _, h => leafF_ends m h
  | .call .., _, _, _, _, _, h => leafF_ends m h
  | .callIf .., _, _, _, _, _, h => leafF_ends m h
  | .dispatch .., _, _, _, _, _, h => leafF_ends m h
  | .ret _, _, _, _, _, _, h => leafF_ends m h

/-- **A block's walk with more arm ends.** -/
theorem foldL_ends (m : List ℕ) : ∀ (ss : List Stmt) {c : Ctx} {p : ℕ} {st : St} {es : List ℕ} {x : FoldR St},
    foldL step ss c p st es = some x → foldL step ss c p st (es ++ m) = some (withEnds m x)
  | [], c, p, st, es, x, h => by
      rw [foldL_nil] at h ⊢
      cases h
      rfl
  | s :: ss, c, p, st, es, x, h => by
      rw [foldL_cons] at h ⊢
      obtain ⟨r, hs, hss⟩ := bindO_eq_some h
      unfold consF
      rw [foldS_ends m s hs, bindO_some]
      exact foldL_ends m ss hss

/-- **A list of arms' walk with more arm ends.** -/
theorem foldA_ends (m : List ℕ) : ∀ (bs : List (List Stmt)) {t a : ℕ} {st : St} {es : List ℕ} {x : FoldR St},
    foldA step bs t a st es = some x → foldA step bs t a st (es ++ m) = some (withEnds m x)
  | [], t, a, st, es, x, h => by
      rw [foldA_nil] at h ⊢
      cases h
      rfl
  | b :: bs, t, a, st, es, x, h => by
      rw [foldA_cons] at h ⊢
      obtain ⟨r, hb, hbs⟩ := bindO_eq_some h
      unfold armsF
      rw [armRun_ends m (fun _ _ _ _ _ hy ↦ foldL_ends m b hy) hb, bindO_some]
      exact foldA_ends m bs hbs
end


end
end LeanVM.Guest.Local
