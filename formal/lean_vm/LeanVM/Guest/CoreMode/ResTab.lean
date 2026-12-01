/-
  LeanVM.Guest.CoreMode.ResTab

  A function's residuals checked with its body's range checks and constants in tries, built once per kernel
  evaluation by one walk of the body by the recursors (`rcTK`, `constTS`), so that a residual a range check bounds
  (`Res.rcBound`) is two lookups, not two scans of the body.
-/

module

public import LeanVM.Guest.CoreMode.ResIx
public import LeanVM.Guest.TrieFacts

/-!
# The residuals' tries

`firstGo f l t` stores in `t` each key's first entry among the atoms `l` (`f` gives an atom's key and entry), keys
below the tries' depth: a first-atom trie (`TabOk`). `rcBndT R C x` reads a range check's bound of value `x` in the
range checks' trie `R` and the constants' `C` (`rcBndT_spec'`: `Res.rcBound`'s answer). `cheapT` decides a residual
`e(x) < n` by it, or by a top-level selector, and `resFamT` tries it before `resFamG` (`all_of_T'`). A generator's
hint names the disjunct of `resFamG` that holds of each other residual (`resFamHint`), tried first (`resFamTH`).

`firstGo` goes by structural recursion, which the kernel evaluates through its `brecOn` encoding and `match`es at
every atom; `firstK` is the same walk over the body's statements by `List.rec`, `Stmt.casesOn` and `Option.casesOn`,
the key bound a literal (`firstK_eq`). `rcTK` builds the range checks' trie by it, and `constTS` the constants' at
the keys of a bitset only (`keyIn`): the range checks' bounds, which the generator names, not every constant of the
body. A function's residuals are checked by `resOk_of_THK`.
-/

namespace LeanVM.Guest.CoreMode

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core
open LeanVM.Guest.Exec (Trie)
open LeanVM.Guest.Check (getF setF)

@[expose] public section

/-- Each key's first entry among the atoms `l` (`f`), keys below the tries' depth, over `t`. -/
noncomputable def firstGo {β : Type} (f : Atom → Option (ℕ × β)) : List Atom → Trie β → Trie β
  | [], t => t
  | a :: l, t => match f a with
    | some (i, b) => bif Nat.blt (i + 1) (2 ^ Exec.indexDepth) then
        match getF t i with
        | some _ => firstGo f l t
        | none => (setF b Exec.indexDepth t i).seq fun t ↦ firstGo f l t
      else firstGo f l t
    | none => firstGo f l t

/-- `a` is the first atom of `l` that `f` gives key `x`, with `b`. -/
def FirstIn {β : Type} (f : Atom → Option (ℕ × β)) (x : ℕ) (b : β) (l : List Atom) : Prop :=
  ∃ pre a post, l = pre ++ a :: post ∧ f a = some (x, b) ∧ ∀ a' ∈ pre, ∀ b', f a' ≠ some (x, b')

theorem FirstIn.cons {β : Type} {f : Atom → Option (ℕ × β)} {x : ℕ} {b : β} {a : Atom} {l : List Atom}
    (h : FirstIn f x b l) (ha : ∀ b', f a ≠ some (x, b')) : FirstIn f x b (a :: l) := by
  obtain ⟨pre, a', post, rfl, h1, h2⟩ := h
  refine ⟨a :: pre, a', post, rfl, h1, fun a'' ha'' b' ↦ ?_⟩
  rcases List.mem_cons.1 ha'' with rfl | ha''
  · exact ha b'
  · exact h2 a'' ha'' b'

theorem firstGo_spec {β : Type} {f : Atom → Option (ℕ × β)} {x : ℕ} {b : β} (hx : x + 1 < 2 ^ Exec.indexDepth) :
    ∀ (l : List Atom) (t : Trie β), getF (firstGo f l t) x = some b →
      getF t x = some b ∨ (getF t x = none ∧ FirstIn f x b l)
  | [], t, h => Or.inl h
  | a :: l, t, h => by
    unfold firstGo at h
    cases hf : f a with
    | none =>
      rw [hf] at h
      rcases firstGo_spec hx l t h with h | ⟨h0, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨h0, h.cons fun b' e ↦ by rw [hf] at e; cases e⟩
    | some p =>
      obtain ⟨i, c⟩ := p
      rw [hf] at h
      simp only at h
      have hne : ∀ (h0 : x ≠ i) b', f a ≠ some (x, b') := fun h0 b' e ↦ by
        rw [hf] at e; simp only [Option.some.injEq, Prod.mk.injEq] at e; exact h0 e.1.symm
      cases hb : Nat.blt (i + 1) (2 ^ Exec.indexDepth)
      · rw [hb, Bool.cond_false] at h
        have hix : x ≠ i := fun e ↦ by
          subst e
          have : Nat.blt (x + 1) (2 ^ Exec.indexDepth) = true := by rw [Nat.blt_eq]; exact hx
          rw [this] at hb; cases hb
        rcases firstGo_spec hx l t h with h | ⟨h0, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨h0, h.cons (hne hix)⟩
      · rw [hb, Bool.cond_true] at h
        have hi : i + 1 < 2 ^ Exec.indexDepth := by rw [← Nat.blt_eq]; exact hb
        cases ht : getF t i with
        | some _ =>
          rw [ht] at h
          rcases firstGo_spec hx l t h with h | ⟨h0, h⟩
          · exact Or.inl h
          · have hix : x ≠ i := fun e ↦ by subst e; rw [ht] at h0; cases h0
            exact Or.inr ⟨h0, h.cons (hne hix)⟩
        | none =>
          rw [ht, Exec.Trie.seq_eq] at h
          have hs : getF (setF c Exec.indexDepth t i) x = if x = i then some c else getF t x := by
            rw [Check.getF_eq, Check.setF_eq, Check.get_set_eq c _ t i x hi, ← Check.getF_eq]
          rcases firstGo_spec hx l _ h with h | ⟨h0, h⟩
          · rw [hs] at h
            by_cases hix : x = i
            · subst hix
              simp only [↓reduceIte, Option.some.injEq] at h
              subst h
              exact Or.inr ⟨ht, [], a, l, rfl, hf, fun _ h ↦ absurd h List.not_mem_nil⟩
            · simp only [hix, ↓reduceIte] at h
              exact Or.inl h
          · rw [hs] at h0
            by_cases hix : x = i
            · subst hix; simp at h0
            · simp only [hix, ↓reduceIte] at h0
              exact Or.inr ⟨h0, h.cons (hne hix)⟩

theorem firstGo_nil {β : Type} {f : Atom → Option (ℕ × β)} {x : ℕ} {b : β} {l : List Atom}
    (hx : x + 1 < 2 ^ Exec.indexDepth) (h : getF (firstGo f l .nil) x = some b) : FirstIn f x b l := by
  rcases firstGo_spec hx l _ h with h | ⟨-, h⟩
  · cases h
  · exact h

/-- A constant atom's value number and word. -/
def constKey : Atom → Option (ℕ × E)
  | .const d w => (vnum d).map fun i ↦ (i, w)
  | _ => none

/-- A range check's value number and its bound's value. -/
def rcKey : Atom → Option (ℕ × V)
  | .rangeCheck x _ _ _ k => (vnum x).map fun i ↦ (i, k)
  | _ => none

theorem vnum_n (x : ℕ) : vnum (V.n x) = some x := rfl

theorem findSome?_first {α γ : Type} {g : α → Option γ} {c : γ} {l : List α} (pre : List α) (a : α)
    (post : List α) (hl : l = pre ++ a :: post) (ha : g a = some c) (hpre : ∀ a' ∈ pre, g a' = none) :
    l.findSome? g = some c := by
  subst hl
  rw [List.findSome?_append, List.findSome?_eq_none_iff.2 hpre, Option.none_or, List.findSome?_cons, ha]

theorem constOf_first {as : List Atom} {x : ℕ} {w : E} (h : FirstIn constKey x w as) :
    Res.constOf as (V.n x) = some w := by
  obtain ⟨pre, a, post, hl, ha, hpre⟩ := h
  unfold Res.constOf
  refine findSome?_first pre a post hl ?_ fun a' ha' ↦ ?_
  · cases a with
    | const d w' =>
      cases hd : vnum d with
      | none => simp [constKey, hd] at ha
      | some i =>
        simp only [constKey, hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at ha
        obtain ⟨rfl, rfl⟩ := ha
        simp [vnum_eq hd]
    | _ => simp [constKey] at ha
  · cases a' with
    | const d w' =>
      have hd : d ≠ V.n x := fun e ↦ hpre _ ha' w' (by simp [constKey, e, vnum_n])
      simp [hd]
    | _ => rfl

theorem rcBound_first {as : List Atom} {x e : ℕ} {k : V} (h : FirstIn rcKey x k as)
    (hk : (Res.constOf as k).bind Res.powOf = some e) (he : e + 1 ≤ 2 ^ 33) :
    Res.rcBound as (V.n x) = some (e + 1) := by
  obtain ⟨pre, a, post, hl, ha, hpre⟩ := h
  unfold Res.rcBound
  refine findSome?_first pre a post hl ?_ fun a' ha' ↦ ?_
  · cases a with
    | rangeCheck y t1 t2 t3 k' =>
      cases hy : vnum y with
      | none => simp [rcKey, hy] at ha
      | some i =>
        simp only [rcKey, hy, Option.map_some, Option.some.injEq, Prod.mk.injEq] at ha
        obtain ⟨rfl, rfl⟩ := ha
        simp only [vnum_eq hy, ↓reduceIte, hk, he]
    | _ => simp [rcKey] at ha
  · cases a' with
    | rangeCheck y t1 t2 t3 k' =>
      have hy : y ≠ V.n x := fun e ↦ hpre _ ha' k' (by simp [rcKey, e, vnum_n])
      simp [hy]
    | _ => rfl

/-- A range check's bound of value `x`, by the tries `R` of range checks and `C` of constants. -/
noncomputable def rcBndT (R : Trie V) (C : Trie E) (x : ℕ) : Option ℕ :=
  bif Nat.blt (x + 1) (2 ^ Exec.indexDepth) then
    match getF R x with
    | some k => match vnum k with
      | some j => bif Nat.blt (j + 1) (2 ^ Exec.indexDepth) then
          match getF C j with
          | some w => match Res.powOf w with
            | some e => bif Nat.ble (e + 1) (2 ^ 33) then some (e + 1) else none
            | none => none
          | none => none
        else none
      | none => none
    | none => none
  else none

/-- **Each entry of `t` at a key `x` below the trie's depth comes from the first atom of `l` that `f` maps to `x`.**
`firstGo` from the empty trie gives one (`tabOk_firstGo`). -/
def TabOk {β : Type} (f : Atom → Option (ℕ × β)) (l : List Atom) (t : Trie β) : Prop :=
  ∀ x b, x + 1 < 2 ^ Exec.indexDepth → getF t x = some b → FirstIn f x b l

theorem tabOk_firstGo {β : Type} (f : Atom → Option (ℕ × β)) (l : List Atom) : TabOk f l (firstGo f l .nil) :=
  fun _ _ hx h ↦ firstGo_nil hx h

theorem rcBndT_spec' {body : List Stmt} {R : Trie V} {C : Trie E} (hTR : TabOk rcKey (Res.topAtoms body) R)
    (hTC : TabOk constKey (Res.topAtoms body) C) {x N : ℕ} (h : rcBndT R C x = some N) :
    Res.rcBound (Res.topAtoms body) (V.n x) = some N := by
  unfold rcBndT at h
  cases hx : Nat.blt (x + 1) (2 ^ Exec.indexDepth) <;> rw [hx] at h
  · cases h
  rw [Bool.cond_true] at h
  have hx : x + 1 < 2 ^ Exec.indexDepth := by rw [← Nat.blt_eq]; exact hx
  cases hR : getF R x with
  | none => rw [hR] at h; cases h
  | some k =>
    rw [hR] at h
    simp only at h
    cases hk : vnum k with
    | none => rw [hk] at h; cases h
    | some j =>
      rw [hk] at h
      simp only at h
      cases hj : Nat.blt (j + 1) (2 ^ Exec.indexDepth) <;> rw [hj] at h
      · cases h
      rw [Bool.cond_true] at h
      have hj : j + 1 < 2 ^ Exec.indexDepth := by rw [← Nat.blt_eq]; exact hj
      cases hC : getF C j with
      | none => rw [hC] at h; cases h
      | some w =>
        rw [hC] at h
        simp only at h
        cases hp : Res.powOf w with
        | none => rw [hp] at h; cases h
        | some e =>
          rw [hp] at h
          simp only at h
          cases hb : Nat.ble (e + 1) (2 ^ 33) <;> rw [hb] at h
          · cases h
          rw [Bool.cond_true, Option.some.injEq] at h
          subst h
          have hc := constOf_first (hTC _ _ hj hC)
          rw [← vnum_eq hk] at hc
          exact rcBound_first (hTR _ _ hx hR) (by rw [hc, Option.bind_some, hp])
            (by rw [← Nat.ble_eq]; exact hb)

/-- `e(x) < n` with `x` range checked below `N ≤ n` (looked up in `R`, `C`) or a top-level selector
of at most `n` arms (`resFam`'s first case). -/
noncomputable def cheapT (R : Trie V) (C : Trie E) (fn : Fn) : CRes → Bool
  | .lt (.val x) (.num n) => Nat.blt n capE && Nat.blt x GB &&
      ((match rcBndT R C x with
        | some N => Nat.ble N n
        | none => false) || (Res.topSels fn.body).any fun p ↦ decide (p.1 = V.n x) && decide (p.2 ≤ n))
  | _ => false

/-- **A residual of a family, a range check's bound looked up first** (`cheapT`), else `resFamG`. -/
noncomputable def resFamT (R : Trie V) (C : Trie E) (fn : Fn) (xc : List ℕ) (gw : List (CCell × ℕ)) (r : CRes) :
    Bool :=
  cheapT R C fn r || resFamG fn xc gw r

theorem resFamG_of_T' {fn : Fn} {xc : List ℕ} {gw : List (CCell × ℕ)} {R : Trie V} {C : Trie E}
    (hTR : TabOk rcKey (Res.topAtoms fn.body) R) (hTC : TabOk constKey (Res.topAtoms fn.body) C) {r : CRes}
    (h : resFamT R C fn xc gw r = true) : resFamG fn xc gw r = true := by
  unfold resFamT cheapT at h
  rcases Bool.or_eq_true_iff.1 h with h | h
  · cases r with
    | lt a b =>
      cases a with
      | val x =>
        cases b with
        | num n =>
          simp only [Bool.and_eq_true, Nat.blt_eq, Bool.or_eq_true] at h
          obtain ⟨⟨hn, hg⟩, hT | hT⟩ := h
          · cases hN : rcBndT R C x with
            | none => rw [hN] at hT; cases hT
            | some N =>
              rw [hN, Nat.ble_eq] at hT
              have hrc := rcBndT_spec' hTR hTC hN
              simp [resFamG, resFam, hrc, hT, hn, CRes.vals, CIdx.vals, hg]
          · simp [resFamG, resFam, hT, hn, CRes.vals, CIdx.vals, hg]
        | _ => simp at h
      | _ => simp at h
    | _ => simp at h
  · exact h

/-- `resOk`'s residuals by `resFamT` at tries of the body's first atoms (`TabOk`). -/
theorem all_of_T' {fn : Fn} {xc : List ℕ} {gw : List (CCell × ℕ)} {l : List CRes} {R : Trie V} {C : Trie E}
    (hTR : TabOk rcKey (Res.topAtoms fn.body) R) (hTC : TabOk constKey (Res.topAtoms fn.body) C)
    (h : l.all (resFamT R C fn xc gw) = true) : l.all (resFamG fn xc gw) = true :=
  List.all_eq_true.2 fun r hr ↦ resFamG_of_T' hTR hTC (List.all_eq_true.1 h r hr)

/-! ## Hints -/

/-- **The disjunct of `resFamG` a hint names**: `1` `resFam` over the indexed atoms (`resFamX`, `ResIx.lean`) or `resQ`,
`2` `resQ`, `3` `rcPts`, `4` `rcTab`, `5` `ownFam`, each with its values below `GB`; `6` the ghost families (`mlSub`,
`stSub`, `cmSub`, `gwFam`); none for any other hint. A generator's hint skips the disjuncts before the one that holds. -/
noncomputable def resFamHint (fn : Fn) (xc : List ℕ) (gw : List (CCell × ℕ)) : ℕ → CRes → Bool
  | 1, r => (resFamX (AtomIx.of (Res.topAtoms fn.body)) fn xc r || resQ fn r) && r.vals.all (Nat.blt · GB)
  | 2, r => resQ fn r && r.vals.all (Nat.blt · GB)
  | 3, r => rcPts fn r && r.vals.all (Nat.blt · GB)
  | 4, r => rcTab fn r && r.vals.all (Nat.blt · GB)
  | 5, r => ownFam fn r && r.vals.all (Nat.blt · GB)
  | 6, r => mlSub fn r || stSub fn r || cmSub fn r || gwFam fn gw r
  | _, _ => false

/-- `resFamT`, the disjunct its hint `h` names tried before `resFamG`. -/
noncomputable def resFamTH (R : Trie V) (C : Trie E) (fn : Fn) (xc : List ℕ) (gw : List (CCell × ℕ)) (h : ℕ)
    (r : CRes) : Bool :=
  cheapT R C fn r || resFamHint fn xc gw h r || resFamG fn xc gw r

theorem resFamG_of_hint {fn : Fn} {xc : List ℕ} {gw : List (CCell × ℕ)} {h : ℕ} {r : CRes}
    (hr : resFamHint fn xc gw h r = true) : resFamG fn xc gw r = true := by
  unfold resFamHint at hr
  unfold resFamG
  split at hr <;> first
    | (simp_all; done)
    | (simp only [resFamX_of, Bool.or_eq_true, Bool.and_eq_true] at hr ⊢; tauto)

theorem resFamTH_sound {R : Trie V} {C : Trie E} {fn : Fn} {xc : List ℕ} {gw : List (CCell × ℕ)} :
    ∀ h r, resFamTH R C fn xc gw h r = true → resFamT R C fn xc gw r = true := by
  intro h r hr
  simp only [resFamTH, Bool.or_eq_true] at hr
  simp only [resFamT, Bool.or_eq_true]
  rcases hr with (hr | hr) | hr
  · exact Or.inl hr
  · exact Or.inr (resFamG_of_hint hr)
  · exact Or.inr hr

/-- Each entry of `l` passes `q` at its hint, the entries of `hs` in order (`0` past them). -/
def allH {α : Type} (q : ℕ → α → Bool) : List ℕ → List α → Bool
  | _, [] => true
  | [], a :: l => q 0 a && allH q [] l
  | h :: hs, a :: l => q h a && allH q hs l

theorem all_of_allH {α : Type} {p : α → Bool} {q : ℕ → α → Bool} (hq : ∀ h a, q h a = true → p a = true) :
    ∀ (hs : List ℕ) (l : List α), allH q hs l = true → l.all p = true
  | _, [], _ => rfl
  | [], a :: l, h => by
    simp only [allH, Bool.and_eq_true] at h
    simp [hq 0 a h.1, all_of_allH hq [] l h.2]
  | x :: hs, a :: l, h => by
    simp only [allH, Bool.and_eq_true] at h
    simp [hq x a h.1, all_of_allH hq hs l h.2]

/-- The hints of the runs `rs`: each `(h, n)` is `n` residuals of hint `h`. -/
def hintRuns (rs : List (ℕ × ℕ)) : List ℕ := rs.flatMap fun r ↦ List.replicate r.2 r.1

/-! ## The tries by the recursors -/

/-- `firstGo`'s step at atom `a`, the rest `k`. -/
noncomputable def firstStep {β : Type} (f : Atom → Option (ℕ × β)) (a : Atom) (k : Trie β → Trie β)
    (t : Trie β) : Trie β :=
  Option.casesOn (motive := fun _ ↦ Trie β) (f a) (k t) fun p ↦
    Prod.casesOn (motive := fun _ ↦ Trie β) p fun i b ↦
    Bool.rec (motive := fun _ ↦ Trie β) (k t)
      (Option.casesOn (motive := fun _ ↦ Trie β) (getF t i) ((setF b Exec.indexDepth t i).seq k)
      fun _ ↦ k t) (Nat.blt (Nat.succ i) 1048576)

/-- **`firstGo f (Res.topAtoms body)`, by the recursors** (`firstK_eq`). -/
noncomputable def firstK {β : Type} (f : Atom → Option (ℕ × β)) (body : List Stmt) : Trie β → Trie β :=
  List.rec (motive := fun _ ↦ Trie β → Trie β) (fun t ↦ t)
    (fun s _ ih t ↦ Stmt.casesOn (motive_1 := fun _ ↦ Trie β) s (fun a ↦ firstStep f a ih t)
      (fun _ _ _ ↦ Bool.rec (motive := fun _ ↦ Trie β) t (ih t) (Memory.noRetR s))
      (fun _ _ ↦ Bool.rec (motive := fun _ ↦ Trie β) t (ih t) (Memory.noRetR s))
      (fun _ _ _ ↦ Bool.rec (motive := fun _ ↦ Trie β) t (ih t) (Memory.noRetR s))
      (fun _ _ _ ↦ Bool.rec (motive := fun _ ↦ Trie β) t (ih t) (Memory.noRetR s))
      (fun _ _ _ _ ↦ Bool.rec (motive := fun _ ↦ Trie β) t (ih t) (Memory.noRetR s))
      (fun _ ↦ Bool.rec (motive := fun _ ↦ Trie β) t (ih t) (Memory.noRetR s))) body

theorem firstStep_eq {β : Type} (f : Atom → Option (ℕ × β)) (a : Atom) (l : List Atom) (t : Trie β) :
    firstStep f a (firstGo f l) t = firstGo f (a :: l) t := by
  unfold firstStep
  rw [firstGo]
  rcases f a with _ | ⟨i, b⟩
  · rfl
  · have h : (2 : ℕ) ^ Exec.indexDepth = 1048576 := rfl
    simp only [h]
    cases Nat.blt (Nat.succ i) 1048576 <;> cases getF t i <;> rfl

theorem firstK_eq {β : Type} (f : Atom → Option (ℕ × β)) :
    ∀ (body : List Stmt) (t : Trie β), firstK f body t = firstGo f (Res.topAtoms body) t
  | [], _ => rfl
  | s :: ss, t => by
    have ih := firstK_eq f ss
    by_cases ha : ∃ a, s = .atom a
    · obtain ⟨a, rfl⟩ := ha
      exact (congrArg (firstStep f a · t) (funext ih)).trans (firstStep_eq f a _ t)
    · have hs : ∀ a, s ≠ .atom a := fun a h ↦ ha ⟨a, h⟩
      have e1 : firstK f (s :: ss) t = Bool.rec (motive := fun _ ↦ Trie β) t (firstK f ss t) (Memory.noRetR s) := by
        cases s <;> first | exact absurd rfl (hs _) | rfl
      have e2 : Res.topAtoms (s :: ss) = if Memory.noRetR s then Res.topAtoms ss else [] := by
        cases s <;> first | exact absurd rfl (hs _) | rfl
      rw [e1, e2]
      cases Memory.noRetR s
      · rfl
      · exact ih t

/-- `f` at the keys of the bitset `S` only. -/
noncomputable def keyIn {β : Type} (S : ℕ) (f : Atom → Option (ℕ × β)) (a : Atom) : Option (ℕ × β) :=
  Option.casesOn (motive := fun _ ↦ Option (ℕ × β)) (f a) none fun p ↦
    Bool.rec (motive := fun _ ↦ Option (ℕ × β)) none (some p) (Nat.testBit S p.1)

theorem FirstIn.of_keyIn {β : Type} {S x : ℕ} {f : Atom → Option (ℕ × β)} {b : β} {l : List Atom}
    (h : FirstIn (keyIn S f) x b l) : FirstIn f x b l := by
  obtain ⟨pre, a, post, rfl, ha, hpre⟩ := h
  have hk : ∀ a' p, keyIn S f a' = some p → f a' = some p ∧ Nat.testBit S p.1 = true := fun a' p h ↦ by
    unfold keyIn at h
    cases hf : f a' with
    | none => rw [hf] at h; cases h
    | some q =>
      rw [hf] at h
      change Bool.rec (motive := fun _ ↦ Option (ℕ × β)) none (some q) (Nat.testBit S q.1) = some p at h
      cases hb : Nat.testBit S q.1
      · rw [hb] at h; cases h
      · rw [hb] at h; cases h; exact ⟨rfl, hb⟩
  obtain ⟨hfa, hx⟩ := hk a _ ha
  have hx' : Nat.testBit S x = true := hx
  refine ⟨pre, a, post, rfl, hfa, fun a' ha' b' hf ↦ hpre a' ha' b' ?_⟩
  simp only [keyIn, hf]
  rw [hx']

/-- **The body's range checks' trie, by the recursors** (`tabOk_rcTK`). -/
noncomputable def rcTK (body : List Stmt) : Trie V := firstK rcKey body .nil

/-- **The body's constants' trie at the values of the bitset `S`**, by the recursors (`tabOk_constTS`): the bounds
of the range checks a check reads, not every constant of the body. -/
noncomputable def constTS (S : ℕ) (body : List Stmt) : Trie E := firstK (keyIn S constKey) body .nil

theorem tabOk_rcTK (body : List Stmt) : TabOk rcKey (Res.topAtoms body) (rcTK body) := by
  rw [rcTK, firstK_eq]
  exact tabOk_firstGo _ _

theorem tabOk_constTS (S : ℕ) (body : List Stmt) : TabOk constKey (Res.topAtoms body) (constTS S body) := by
  rw [constTS, firstK_eq]
  exact fun x b hx h ↦ (tabOk_firstGo _ _ x b hx h).of_keyIn

/-- **A function's residuals of families, by the tries** (`rcTK`, `constTS` at the bitset `S`), each at its hint
from `hs`. -/
theorem resOk_of_THK {Cf : CFun} {S : ℕ} {hs : List ℕ}
    (h : allH (resFamTH (rcTK Cf.fn.body) (constTS S Cf.fn.body) Cf.fn Cf.xc Cf.H.sig.gw) hs Cf.H.res = true) :
    resOk Cf = true :=
  all_of_T' (tabOk_rcTK _) (tabOk_constTS _ _) (all_of_allH resFamTH_sound hs _ h)

end

end LeanVM.Guest.CoreMode
