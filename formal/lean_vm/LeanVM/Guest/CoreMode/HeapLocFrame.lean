/-
  LeanVM.Guest.CoreMode.HeapLocFrame

  The lean heap walk's branch frames: before each position, exactly the branches around the last position visited,
  each in the arm the walk is in.
-/

module

public import LeanVM.Guest.CoreMode.HeapLoc

/-!
# The walk's frames

`HLoc.step` (`HeapLoc.lean`) keeps a stack of branch frames (`Fr`). Here, what the stack is at each position of a
body `ss` (root context `⟨sizeL ss, NONE, 0⟩`):

* `FrAt t br ct p f`: `f` is the frame of the branch `br` at `t` (context `ct`) once the walk has visited the position
  `p` of its subtree: `p = t` (no arm entered yet), or `p` in its arm `i` (the arms not entered after it, the arms
  entered with their ends and whether they fall through, `entd`, and whether an empty arm was passed).
* `StkAt ss p fs`: the frames are those of the branches whose subtree contains `p`, innermost first, each `FrAt`.
* `stk_step`: at position `q` (statement `s`, context `c`), `popF c.t` pops exactly the frames of the branches whose
  subtree ends at `q` (`PopOk`), `advance c` puts the rest, the branches around `q`, in the arm of `q` (`InOk`), and
  `push` gives the stack after `q`. `walk_frames`: so before each position `q`, `Stk ss q`.
* `walk_at`: the walk at a position, its frames and its step's parts; `stk_exit`: the frames left at the exit end
  there; `InOk.arm`: a frame around `q` is in the arm `j` of `q`.
* `PopOk.join`: a popped frame with no arm left and no empty arm passed lists every arm, each nonempty, with its end,
  and ends where its branch's subtree does.
* `step_eq`: `step` at a statement is `stepWith` with its own items (`stmtItem`), lists (`curOf`), obligations
  (`fin`) and frames after it (`push`); `stepWith_spec`: the items of a position are a prefix of the stream, a chain
  of `one` steps (`Steps`), the obligations met.
-/

namespace LeanVM.Guest.CoreMode.HLoc

open LeanVM.Guest.Core LeanVM.Guest.Local

@[expose] public noncomputable section

/-! ## Branches and their arms -/

/-- A branch's arms: an `ite`'s zero and nonzero blocks, a `match`'s arms. -/
def armsOf : Stmt → List (List Stmt)
  | .ite _ z n => [z, n]
  | .match_ _ arms => arms
  | _ => []

/-- A branch: an `ite` or a `match`. -/
def IsBr : Stmt → Prop
  | .ite .. => True
  | .match_ .. => True
  | _ => False

/-- A branch's guard, as a value number. -/
def guardN : Stmt → Option ℕ
  | .ite x _ _ => vnum x
  | .match_ x _ => vnum x
  | _ => none

/-- An `ite`. -/
def isIte : Stmt → Bool
  | .ite .. => true
  | _ => false

/-- Start of arm `i` of the branch at `t`. -/
def armSt (t : ℕ) (bs : List (List Stmt)) (i : ℕ) : ℕ := t + 1 + sizeA (bs.take i)

theorem size_br {s : Stmt} (h : IsBr s) : size s = sizeA (armsOf s) + 1 := by
  cases s <;> simp_all [IsBr, size, armsOf, sizeA]

theorem sizeA_take_mono : ∀ (bs : List (List Stmt)) {i k : ℕ}, i ≤ k → sizeA (bs.take i) ≤ sizeA (bs.take k)
  | [], _, _, _ => by simp [sizeA]
  | _ :: _, 0, _, _ => by simp [sizeA]
  | _ :: _, _ + 1, 0, h => by omega
  | b :: bs, i + 1, k + 1, h => by
      simp only [List.take_succ_cons, sizeA]
      have := sizeA_take_mono bs (i := i) (k := k) (by omega)
      omega

theorem sizeL_pos {b : List Stmt} (h : b ≠ []) : 0 < sizeL b := by
  cases b with
  | nil => exact absurd rfl h
  | cons s ss => have := size_pos s; simp only [sizeL]; omega

theorem armSt_end {t : ℕ} {bs : List (List Stmt)} {i : ℕ} {b : List Stmt} (hb : bs[i]? = some b) :
    armSt t bs i + sizeL b ≤ t + 1 + sizeA bs := by
  have := sizeA_take_le bs (i + 1)
  rw [sizeA_take_succ hb] at this
  unfold armSt; omega

theorem armSt_lt {t : ℕ} {bs : List (List Stmt)} {i k : ℕ} {b : List Stmt} (hb : bs[i]? = some b) (h : i < k) :
    armSt t bs i + sizeL b ≤ armSt t bs k := by
  have := sizeA_take_mono bs (show i + 1 ≤ k by omega)
  rw [sizeA_take_succ hb] at this
  unfold armSt; omega

/-- **Arms are disjoint**: a position in arms `i` and `k` has `i = k`. -/
theorem arm_unique {t : ℕ} {bs : List (List Stmt)} {i k : ℕ} {b b' : List Stmt} (hb : bs[i]? = some b)
    (hb' : bs[k]? = some b') {p : ℕ} (h1 : armSt t bs i ≤ p) (h2 : p < armSt t bs i + sizeL b)
    (h3 : armSt t bs k ≤ p) (h4 : p < armSt t bs k + sizeL b') : i = k := by
  rcases Nat.lt_trichotomy i k with h | h | h
  · have := armSt_lt (t := t) hb h; omega
  · exact h
  · have := armSt_lt (t := t) hb' h; omega

/-- Arms between two starts that coincide are empty. -/
theorem arm_empty {t : ℕ} {bs : List (List Stmt)} {m k j : ℕ} {b : List Stmt} (he : armSt t bs m = armSt t bs k)
    (h1 : m ≤ j) (h2 : j < k) (hb : bs[j]? = some b) : b = [] := by
  have a1 := sizeA_take_mono bs h1
  have a2 := sizeA_take_mono bs (show j + 1 ≤ k by omega)
  rw [sizeA_take_succ hb] at a2
  unfold armSt at he
  cases b with
  | nil => rfl
  | cons s ss => have := size_pos s; simp only [sizeL] at a2; omega

/-! ## Positions in a branch -/

/-- **A position inside a branch is top-level in one of its arms' blocks, or deeper.** -/
theorem atS_br {t : ℕ} {br : Stmt} {q : ℕ} {s : Stmt} {c : Ctx} (h : AtS t br q s c) :
    IsBr br ∧ ∃ i b, (armsOf br)[i]? = some b ∧
      AtL ⟨armSt t (armsOf br) i + sizeL b, t, armSt t (armsOf br) i⟩ (armSt t (armsOf br) i) b q s c := by
  cases h with
  | zero h => exact ⟨trivial, 0, _, rfl, by simpa [armSt, armsOf, sizeA] using h⟩
  | nonzero h => exact ⟨trivial, 1, _, rfl, by simpa [armSt, armsOf, sizeA, Nat.add_assoc] using h⟩
  | arm h =>
    refine ⟨trivial, ?_⟩
    obtain ⟨i, b, hb, h⟩ := atA_idx h
    exact ⟨i, b, hb, by simpa [armSt, armsOf] using h⟩
where
  atA_idx {t : ℕ} : ∀ {a : ℕ} {bs : List (List Stmt)} {q : ℕ} {s : Stmt} {c : Ctx}, AtA t a bs q s c →
      ∃ i b, bs[i]? = some b ∧ AtL ⟨a + sizeA (bs.take i) + sizeL b, t, a + sizeA (bs.take i)⟩
        (a + sizeA (bs.take i)) b q s c
    | _, _ :: _, _, _, _, .here h => ⟨0, _, rfl, by simpa [sizeA] using h⟩
    | _, _ :: _, _, _, _, .next h => by
        obtain ⟨i, b, hb, h⟩ := atA_idx h
        exact ⟨i + 1, b, by simpa using hb, by simpa [sizeA, Nat.add_assoc] using h⟩

mutual
/-- **A position's parent**: its block is the body's, or an arm of the branch at its context's `t`. -/
theorem atL_par : ∀ {c : Ctx} {p : ℕ} {ss : List Stmt} {q : ℕ} {s : Stmt} {c' : Ctx},
    AtL c p ss q s c' → c' = c ∨ ∃ br ct, AtL c p ss c'.t br ct ∧ AtS c'.t br q s c'
  | _, _, _ :: _, _, _, _, .head .. => .inl rfl
  | _, _, _ :: _, _, _, _, .inside h => by
      rcases atS_par h with h' | ⟨br, ct, h1, h2⟩
      · exact .inr ⟨_, _, by rw [h']; exact .head .., by rw [h']; exact h⟩
      · exact .inr ⟨br, ct, .inside h1, h2⟩
  | _, _, _ :: _, _, _, _, .tail h => by
      rcases atL_par h with h' | ⟨br, ct, h1, h2⟩
      · exact .inl h'
      · exact .inr ⟨br, ct, .tail h1, h2⟩

theorem atS_par : ∀ {p : ℕ} {s0 : Stmt} {q : ℕ} {s : Stmt} {c' : Ctx},
    AtS p s0 q s c' → c'.t = p ∨ ∃ br ct, AtS p s0 c'.t br ct ∧ AtS c'.t br q s c'
  | _, .ite .., _, _, _, .zero h => by
      rcases atL_par h with h' | ⟨br, ct, h1, h2⟩
      · exact .inl (by rw [h'])
      · exact .inr ⟨br, ct, .zero h1, h2⟩
  | _, .ite .., _, _, _, .nonzero h => by
      rcases atL_par h with h' | ⟨br, ct, h1, h2⟩
      · exact .inl (by rw [h'])
      · exact .inr ⟨br, ct, .nonzero h1, h2⟩
  | _, .match_ .., _, _, _, .arm h => by
      rcases atA_par h with h' | ⟨br, ct, h1, h2⟩
      · exact .inl h'
      · exact .inr ⟨br, ct, .arm h1, h2⟩

theorem atA_par : ∀ {t a : ℕ} {bs : List (List Stmt)} {q : ℕ} {s : Stmt} {c' : Ctx},
    AtA t a bs q s c' → c'.t = t ∨ ∃ br ct, AtA t a bs c'.t br ct ∧ AtS c'.t br q s c'
  | _, _, _ :: _, _, _, _, .here h => by
      rcases atL_par h with h' | ⟨br, ct, h1, h2⟩
      · exact .inl (by rw [h'])
      · exact .inr ⟨br, ct, .here h1, h2⟩
  | _, _, _ :: _, _, _, _, .next h => by
      rcases atA_par h with h' | ⟨br, ct, h1, h2⟩
      · exact .inl h'
      · exact .inr ⟨br, ct, .next h1, h2⟩
end

/-! ## Positions of a body -/

/-- Position `q` of the body `ss` holds `s`, top-level in a block of context `c`. -/
def AtB (ss : List Stmt) (q : ℕ) (s : Stmt) (c : Ctx) : Prop := AtL ⟨sizeL ss, 1048575, 0⟩ 0 ss q s c

variable {ss : List Stmt}

theorem AtB.range {q : ℕ} {s : Stmt} {c : Ctx} (h : AtB ss q s c) : q + size s ≤ sizeL ss := by
  have := atL_sub h; omega

/-- A branch around `q` is in its arms, at `c.t` or around it. -/
theorem AtB.around {t q : ℕ} {br s : Stmt} {ct c : Ctx} (ht : AtB ss t br ct) (hq : AtB ss q s c) (h1 : t < q)
    (h2 : q < t + size br) : IsBr br ∧ ∃ i b, (armsOf br)[i]? = some b ∧ armSt t (armsOf br) i ≤ q ∧
      q < armSt t (armsOf br) i + sizeL b ∧ (c.t = t ∧ c = ⟨armSt t (armsOf br) i + sizeL b, t, armSt t (armsOf br) i⟩ ∨
        armSt t (armsOf br) i ≤ c.t ∧ c.t < q) := by
  obtain ⟨hbr, i, b, hb, h⟩ := atS_br (atL_inside ht hq h1 h2)
  have hr := atL_range h
  refine ⟨hbr, i, b, hb, hr.1, hr.2, ?_⟩
  rcases atL_ctx h with rfl | h'
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨h'.1, by omega⟩

/-- **Nesting**: a branch inside another's subtree has its subtree inside it. -/
theorem AtB.nest {t1 t2 : ℕ} {b1 b2 : Stmt} {c1 c2 : Ctx} (h1 : AtB ss t1 b1 c1) (h2 : AtB ss t2 b2 c2)
    (hl : t1 < t2) (hr : t2 < t1 + size b1) : t2 + size b2 ≤ t1 + size b1 :=
  atS_sub (atL_inside h1 h2 hl hr)

/-- A context below the root's is an arm of the branch at its `t`, around the position. -/
theorem AtB.parent {q : ℕ} {s : Stmt} {c : Ctx} (h : AtB ss q s c) (hc : c.t ≠ 1048575) :
    ∃ br ct, AtB ss c.t br ct ∧ c.t < q ∧ q < c.t + size br := by
  rcases atL_par h with rfl | ⟨br, ct, h1, h2⟩
  · exact absurd rfl hc
  · have := atS_range h2
    exact ⟨br, ct, h1, this⟩

theorem AtB.t_lt {q : ℕ} {s : Stmt} {c : Ctx} (h : AtB ss q s c) : c.t = 1048575 ∨ c.t < q := by
  rcases atL_ctx h with rfl | h'
  · exact .inl rfl
  · exact .inr (by omega)

/-! ## Frames -/

/-- The arms entered, from `a`: the nonempty ones, latest first, each with its start, its end and whether it falls
through (no top-level `ret`). -/
def entd : ℕ → List (List Stmt) → List (ℕ × ℕ × Bool)
  | _, [] => []
  | a, b :: bs => entd (a + sizeL b) bs ++ cond b.isEmpty [] [(a, a + sizeL b, !endsRetR b)]

/-- **The frame of the branch `br` at `t`** (context `ct`), the walk past the position `p` of its subtree: `p = t`,
no arm entered, or `p` in arm `i`. -/
def FrAt (t : ℕ) (br : Stmt) (ct : Ctx) (p : ℕ) (f : Fr) : Prop :=
  f.t = t ∧ f.x = guardN br ∧ f.ite = isIte br ∧ f.pa = ct.a ∧ f.pe = ct.e ∧
    ((p = t ∧ f.rest = armsOf br ∧ f.nx = 0 ∧ f.a = 1048575 ∧ f.arms = [] ∧ f.emp = false) ∨
      ∃ i b, (armsOf br)[i]? = some b ∧ armSt t (armsOf br) i ≤ p ∧ p < armSt t (armsOf br) i + sizeL b ∧
        f.rest = (armsOf br).drop (i + 1) ∧ f.nx = i + 1 ∧ f.j = i ∧ f.a = armSt t (armsOf br) i ∧
        f.arms = entd (t + 1) ((armsOf br).take (i + 1)) ∧ f.emp = ((armsOf br).take i).any List.isEmpty)

/-- **The stack past position `p`**: the frames of the branches whose subtree contains `p`, innermost first. -/
def StkAt (ss : List Stmt) (p : ℕ) (fs : List Fr) : Prop :=
  (∀ f ∈ fs, ∃ br ct, AtB ss f.t br ct ∧ IsBr br ∧ f.t ≤ p ∧ p < f.t + size br ∧ FrAt f.t br ct p f) ∧
    fs.Pairwise (fun a b ↦ b.t < a.t) ∧
    ∀ t br ct, AtB ss t br ct → IsBr br → t ≤ p → p < t + size br → ∃ f ∈ fs, f.t = t

/-- The stack before position `q`: empty, or past `q - 1`. -/
def Stk (ss : List Stmt) : ℕ → List Fr → Prop
  | 0, fs => fs = []
  | p + 1, fs => StkAt ss p fs

/-- **Frames popped at `q`**: of branches whose subtree ends at `q`. -/
def PopOk (ss : List Stmt) (q : ℕ) (pp : List Fr) : Prop :=
  ∀ f ∈ pp, ∃ br ct, AtB ss f.t br ct ∧ IsBr br ∧ f.t + size br = q ∧ FrAt f.t br ct (q - 1) f

/-- **Frames around `q`**: of branches whose subtree contains `q` past their own position, in the arm of `q`. -/
def InOk (ss : List Stmt) (q : ℕ) (fs : List Fr) : Prop :=
  ∀ f ∈ fs, ∃ br ct, AtB ss f.t br ct ∧ IsBr br ∧ f.t < q ∧ q < f.t + size br ∧ FrAt f.t br ct q f

/-! ## A statement's step

`step` dispatches on the statement once, to `stepWith` with its parts: its own items, its lists, its obligations,
the frames after it (`step_eq`). -/

/-- **A statement's own items.** -/
def stmtItem (g : G) (q : ℕ) (s : Stmt) (c : Ctx) (cn : Cn) (cu : Cur) (x k : ℕ) : Out :=
  match s with
  | .atom a => atomItems g q c a cn cu x k
  | .call f args rets => callItem q c args rets (g.sigOf f).retM (g.sigOf f).retEq (gargsOf g.ga f args) cn cu x k
  | .callIf cv f args => callIfItem cv args (gargsOf g.ga f args) cn cu x k
  | .ret vs => match g.lp with
    | some (ip, ei) => loopRetItem g.m ip ei cn cu x k
    | none => retItem g q c vs cn cu x k
  | _ => none

/-- The own items of a site: its statement's, none at the exit. -/
def siOf (g : G) (q : ℕ) (c : Ctx) : Option Stmt → SI
  | some s => stmtItem g q s c
  | none => noItem

/-- **A site's guard**: a conditional call's (`guardOf`), else `0`. -/
def guardAt : Option Stmt → ℕ
  | some (.callIf cv _ _) => guardOf cv
  | _ => 0

/-- **A statement's lists**: a call's (its callee's preconditions needed, its guarantees offered), a conditional
call's (its callee's preconditions, its guarantee runs), a return's (the own guarantees needed). -/
def curOf (g : G) (s : Stmt) : Cur :=
  match s with
  | .call f _ _ => match g.sigOf f with
    | G => ⟨G.pre, G.preR, G.post, 0, G.postR, 0, G.retM, 0, G.preP, G.prePR, G.postP, 0, G.postPR, 0⟩
  | .callIf _ f _ => match g.sigOf f with
    | G => ⟨G.pre, G.preR, [], 0, G.postR, 0, [], 0, G.preP, G.prePR, [], 0, G.postPR, 0⟩
  | .ret _ => match g.lp with
    | some _ => ⟨g.own.post, g.own.postR, [], 0, [], 0, [], 0, g.own.postP, g.own.postPR, [], 0, [], 0⟩
    | none => ⟨g.own.post, g.own.postR, g.own.postN, 0, g.own.postRN, 0, g.own.retM, 0, g.own.postP, g.own.postPR, [],
        0, [], 0⟩
  | _ => Cur.e

/-- **A statement's obligations** after its items. -/
def fin (g : G) (s : Stmt) : ℕ → Cur → Bool :=
  match s with
  | .atom a => fun k _ => atomFin a k
  | .call f args _ => fun _ cu => cu.done && callFin (g.sigOf f) (gargsOf g.ga f args)
  | .callIf _ f args => fun _ cu => cu.done && callFin (g.sigOf f) (gargsOf g.ga f args)
  | .ret _ => match g.lp with
    | some _ => fun _ cu => cu.done && loopFin g.own
    | none => fun k cu => cu.done && cu.mb.isEmpty && cu.pb.isEmpty && cu.rb.isEmpty && retFin g.own k
  | _ => fun _ _ => true

/-- **The frames after a statement**: a branch's pushed. -/
def push (q : ℕ) (s : Stmt) (c : Ctx) : List Fr → List Fr :=
  match s with
  | .ite x z n => (branchFr q x true [z, n] c :: ·)
  | .match_ x arms => (branchFr q x false arms c :: ·)
  | _ => id

/-- **The walk's step at a statement**, when it is taken: `stepWith` with its parts. -/
theorem step_eq (g : G) (st : WS) (q : ℕ) {s : Stmt} (c : Ctx) {st' : WS} (h : step g st q s c = some st') :
    stepWith g q (guardAt (some s)) c (stmtItem g q s c) (curOf g s) (fin g s) (push q s c) st = some st' := by
  cases s with
  | dispatch => cases h
  | ret vs =>
    unfold step stepStmt at h
    unfold stmtItem curOf fin
    cases hl : g.lp with
    | none => rw [hl] at h; exact h
    | some p =>
      obtain ⟨ip, ei⟩ := p
      rw [hl] at h
      revert h
      cases (Nat.beq (q + 1) c.e && Nat.beq c.a 0) <;> intro h
      · cases h
      · exact h
  | _ => exact h

/-- The frame a branch pushes. -/
def brFr (q : ℕ) (s : Stmt) (c : Ctx) : Fr := ⟨q, guardN s, isIte s, armsOf s, 0, 0, 1048575, c.a, c.e, [], false⟩

theorem push_br {q : ℕ} {s : Stmt} {c : Ctx} {fs : List Fr} (h : IsBr s) : push q s c fs = brFr q s c :: fs := by
  cases s <;> simp_all [IsBr, push, brFr, branchFr, guardN, isIte, armsOf]

theorem push_nbr {q : ℕ} {s : Stmt} {c : Ctx} {fs : List Fr} (h : ¬ IsBr s) : push q s c fs = fs := by
  cases s <;> simp_all [IsBr, push]

theorem entd_snoc : ∀ (a : ℕ) (l : List (List Stmt)) (b : List Stmt),
    entd a (l ++ [b]) = cond b.isEmpty [] [(a + sizeA l, a + sizeA l + sizeL b, !endsRetR b)] ++ entd a l
  | a, [], b => by simp [entd, sizeA]
  | a, b0 :: l, b => by
      simp only [List.cons_append, entd, entd_snoc (a + sizeL b0) l b, sizeA, List.append_assoc, Nat.add_assoc]

theorem take_succ_some {bs : List (List Stmt)} {i : ℕ} {b : List Stmt} (hb : bs[i]? = some b) :
    bs.take (i + 1) = bs.take i ++ [b] := by
  rw [List.take_add_one, hb]; rfl

theorem entd_take_succ {a : ℕ} {bs : List (List Stmt)} {i : ℕ} {b : List Stmt} (hb : bs[i]? = some b)
    (hne : b ≠ []) : entd a (bs.take (i + 1)) =
      (a + sizeA (bs.take i), a + sizeA (bs.take i) + sizeL b, !endsRetR b) :: entd a (bs.take i) := by
  rw [take_succ_some hb, entd_snoc]
  cases b with
  | nil => exact absurd rfl hne
  | cons _ _ => rfl

theorem any_take_succ {bs : List (List Stmt)} {i : ℕ} {b : List Stmt} (hb : bs[i]? = some b) :
    (bs.take (i + 1)).any List.isEmpty = ((bs.take i).any List.isEmpty || b.isEmpty) := by
  rw [take_succ_some hb, List.any_append]; simp

/-- Empty arms enter nothing, and are an empty arm passed. -/
theorem take_gap {a : ℕ} {bs : List (List Stmt)} {m : ℕ} :
    ∀ d, m + d ≤ bs.length → (∀ j b', m ≤ j → j < m + d → bs[j]? = some b' → b' = []) →
      entd a (bs.take (m + d)) = entd a (bs.take m) ∧
        (bs.take (m + d)).any List.isEmpty = ((bs.take m).any List.isEmpty || decide (0 < d))
  | 0, _, _ => by simp
  | d + 1, hl, hz => by
      obtain ⟨ih1, ih2⟩ := take_gap d (by omega) fun j b' h1 h2 hb ↦ hz j b' h1 (by omega) hb
      have hb : bs[m + d]? = some bs[m + d] := List.getElem?_eq_getElem (by omega)
      have h0 := hz (m + d) _ (by omega) (by omega) hb
      rw [show m + (d + 1) = m + d + 1 by omega, take_succ_some hb, entd_snoc, List.any_append, ih1, ih2, h0]
      simp

theorem drop_some {bs : List (List Stmt)} : ∀ {m : ℕ} {b : List Stmt}, bs[m]? = some b →
    bs.drop m = b :: bs.drop (m + 1) := by
  induction bs with
  | nil => intro m b h; simp at h
  | cons b0 bs ih =>
    intro m b h
    cases m with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; rfl
    | succ m => simp only [List.getElem?_cons_succ] at h; simpa using ih h

theorem enter_skip (f : Fr) (a e : ℕ) {rest : List (List Stmt)} (h : f.rest = [] :: rest) :
    f.enter a e = ({ f with rest := rest, nx := f.nx + 1, emp := true } : Fr).enter a e := by
  obtain ⟨t, x, i, r, nx, j, a', pa, pe, arms, emp⟩ := f
  simp only at h; subst h; rfl

theorem enter_arm (f : Fr) (a e : ℕ) {arm : List Stmt} {rest : List (List Stmt)} (h : f.rest = arm :: rest)
    (ha : arm ≠ []) : f.enter a e =
      some ⟨f.t, f.x, f.ite, rest, f.nx + 1, f.nx, a, f.pa, f.pe, (a, e, !endsRetR arm) :: f.arms, f.emp⟩ := by
  obtain ⟨t, x, i, r, nx, j, a', pa, pe, arms, emp⟩ := f
  obtain ⟨s, ss, rfl⟩ := List.exists_cons_of_ne_nil ha
  simp only at h; subst h; rfl

/-- **Entering the next nonempty arm**: the empty arms from `m` passed, arm `m + d` entered. -/
theorem enter_spec (a e : ℕ) (bs : List (List Stmt)) : ∀ (d : ℕ) (f : Fr) (m : ℕ), f.rest = bs.drop m → f.nx = m →
    ∀ {b : List Stmt}, bs[m + d]? = some b → b ≠ [] →
      (∀ j b', m ≤ j → j < m + d → bs[j]? = some b' → b' = []) →
      f.enter a e = some ⟨f.t, f.x, f.ite, bs.drop (m + d + 1), m + d + 1, m + d, a, f.pa, f.pe,
        (a, e, !endsRetR b) :: f.arms, f.emp || decide (0 < d)⟩
  | 0, f, m, hr, hn, b, hb, hne, _ => by
      rw [enter_arm f a e (by rw [hr]; exact drop_some hb) hne, hn]
      simp
  | d + 1, f, m, hr, hn, b, hb, hne, hz => by
      have hl : m < bs.length := by
        by_contra hc
        rw [List.getElem?_eq_none (by omega)] at hb
        cases hb
      have hm : bs[m]? = some bs[m] := List.getElem?_eq_getElem hl
      have h0 := hz m _ le_rfl (by omega) hm
      rw [h0] at hm
      rw [enter_skip f a e (by rw [hr]; exact drop_some hm)]
      have := enter_spec a e bs d ({ f with rest := bs.drop (m + 1), nx := f.nx + 1, emp := true } : Fr) (m + 1)
        rfl (by simp [hn]) (b := b) (by rw [show m + 1 + d = m + (d + 1) by omega]; exact hb) hne
        (fun j b' h1 h2 hb' ↦ hz j b' (by omega) (by omega) hb')
      rw [this, show m + 1 + d = m + (d + 1) by omega]
      simp

theorem popF_eq (t : ℕ) : ∀ fs : List Fr,
    popF t fs = (fs.takeWhile fun f ↦ !Nat.beq f.t t, fs.dropWhile fun f ↦ !Nat.beq f.t t)
  | [] => rfl
  | f :: fs => by
      show cond (Nat.beq f.t t) ([], f :: fs) (f :: (popF t fs).1, (popF t fs).2) = _
      rw [popF_eq t fs]
      cases h : Nat.beq f.t t
      · simp [h]
      · simp [h]

theorem advance_same {c : Ctx} {f : Fr} {fs : List Fr} (ht : f.t = c.t) (ha : f.a = c.a) :
    advance c (f :: fs) = some (f :: fs) := by
  simp only [advance, ht, ha, Nat.beq_refl, Bool.cond_true]

theorem advance_enter {c : Ctx} {f : Fr} {fs : List Fr} (ht : f.t = c.t) (ha : f.a ≠ c.a) :
    advance c (f :: fs) = (f.enter c.a c.e).map (· :: fs) := by
  have : Nat.beq f.a c.a = false := by
    cases h : Nat.beq f.a c.a
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true h) ha
  simp only [advance, ht, this, Nat.beq_refl, Bool.cond_true, Bool.cond_false]

/-- A frame past `p` in arm `i` is the same frame past any `p'` of that arm. -/
theorem frAt_move {t : ℕ} {br : Stmt} {ct : Ctx} {p p' : ℕ} {f : Fr} (h : FrAt t br ct p f) (htp : t < p)
    (hp : ∀ i b, (armsOf br)[i]? = some b → armSt t (armsOf br) i ≤ p → p < armSt t (armsOf br) i + sizeL b →
      armSt t (armsOf br) i ≤ p' ∧ p' < armSt t (armsOf br) i + sizeL b) : FrAt t br ct p' f := by
  obtain ⟨h1, h2, h3, h4, h5, ⟨rfl, -⟩ | ⟨i, b, hb, hl, hh, h6⟩⟩ := h
  · omega
  · obtain ⟨hl', hh'⟩ := hp i b hb hl hh
    exact ⟨h1, h2, h3, h4, h5, .inr ⟨i, b, hb, hl', hh', h6⟩⟩

/-- **The stack after `q`**, from the frames around `q`. -/
theorem stk_push {q : ℕ} {s : Stmt} {c : Ctx} (hq : AtB ss q s c) {fs : List Fr} (hin : InOk ss q fs)
    (hpw : fs.Pairwise fun a b ↦ b.t < a.t)
    (hc : ∀ t br ct, AtB ss t br ct → IsBr br → t < q → q < t + size br → ∃ f ∈ fs, f.t = t) :
    StkAt ss q (push q s c fs) := by
  have hall : ∀ f ∈ fs, ∃ br ct, AtB ss f.t br ct ∧ IsBr br ∧ f.t ≤ q ∧ q < f.t + size br ∧ FrAt f.t br ct q f :=
    fun f hf ↦ by
      obtain ⟨br, ct, h1, h2, h3, h4, h5⟩ := hin f hf
      exact ⟨br, ct, h1, h2, by omega, h4, h5⟩
  by_cases hs : IsBr s
  · rw [push_br hs]
    refine ⟨fun f hf ↦ ?_, List.pairwise_cons.mpr ⟨fun f hf ↦ ?_, hpw⟩, fun t br ct ht hb h1 h2 ↦ ?_⟩
    · rcases List.mem_cons.mp hf with rfl | hf
      · exact ⟨s, c, hq, hs, le_rfl, by have := size_pos s; simp only [brFr]; omega,
          rfl, rfl, rfl, rfl, rfl, .inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
      · exact hall f hf
    · obtain ⟨_, _, _, _, h3, _⟩ := hin f hf
      exact h3
    · rcases Nat.lt_or_ge t q with h | h
      · obtain ⟨f, hf, rfl⟩ := hc t br ct ht hb h h2
        exact ⟨f, List.mem_cons_of_mem _ hf, rfl⟩
      · exact ⟨_, List.mem_cons_self .., show q = t by omega⟩
  · rw [push_nbr hs]
    refine ⟨hall, hpw, fun t br ct ht hb h1 h2 ↦ ?_⟩
    rcases Nat.lt_or_ge t q with h | h
    · exact hc t br ct ht hb h h2
    · obtain ⟨rfl, -⟩ := atL_unique hq (show AtB ss q br ct by rw [show q = t by omega]; exact ht)
      exact absurd hb hs

/-! ## The step -/

theorem mem_tw {α : Type} {p : α → Bool} : ∀ {l : List α} {x : α}, x ∈ l.takeWhile p → p x = true
  | [], _, h => by cases h
  | y :: l, x, h => by
      cases hy : p y
      · simp [List.takeWhile, hy] at h
      · simp only [List.takeWhile, hy, List.mem_cons] at h
        rcases h with rfl | h
        · exact hy
        · exact mem_tw h

theorem dw_nil {α : Type} {p : α → Bool} : ∀ {l : List α}, (∀ x ∈ l, p x = true) → l.dropWhile p = []
  | [], _ => rfl
  | y :: l, h => by
      simp only [List.dropWhile, h y List.mem_cons_self]
      exact dw_nil fun x hx ↦ h x (List.mem_cons_of_mem _ hx)

theorem tw_all {α : Type} {p : α → Bool} : ∀ {l : List α}, (∀ x ∈ l, p x = true) → l.takeWhile p = l
  | [], _ => rfl
  | y :: l, h => by
      simp only [List.takeWhile, h y List.mem_cons_self]
      rw [tw_all fun x hx ↦ h x (List.mem_cons_of_mem _ hx)]

theorem dw_head {α : Type} {p : α → Bool} : ∀ {l : List α} {a : α} {r : List α}, l.dropWhile p = a :: r →
    p a = false
  | [], _, _, h => by cases h
  | y :: l, a, r, h => by
      cases hy : p y
      · simp only [List.dropWhile, hy, List.cons.injEq] at h
        rw [← h.1]; exact hy
      · simp only [List.dropWhile, hy] at h
        exact dw_head h

theorem notAt_true {t : ℕ} {f : Fr} (h : (!Nat.beq f.t t) = true) : f.t ≠ t := fun e ↦ by
  rw [e, Nat.beq_refl] at h; cases h

theorem notAt_false {t : ℕ} {f : Fr} (h : (!Nat.beq f.t t) = false) : f.t = t := by
  cases e : Nat.beq f.t t
  · rw [e] at h; cases h
  · exact Nat.eq_of_beq_eq_true e

theorem notAt_of_ne {t : ℕ} {f : Fr} (h : f.t ≠ t) : (!Nat.beq f.t t) = true := by
  cases e : Nat.beq f.t t
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h

theorem isEmpty_of_pos {b : List Stmt} (h : 0 < sizeL b) : b.isEmpty = false ∧ b ≠ [] := by
  cases b with
  | nil => simp [sizeL] at h
  | cons _ _ => exact ⟨rfl, List.cons_ne_nil _ _⟩

/-! ## The items of a position -/

/-- **A chain of items at `q`**, each taken by `one` (with the site's own items, `siOf`) from the counters, lists and
expectation the previous left, the last leaving nothing expected. -/
inductive Steps (g : G) (q : ℕ) (s : Option Stmt) (c : Ctx) (pp fs : List Fr) :
    List ℕ → Cn → Cur → Ex → Cn → Cur → Prop
  | nil (cn : Cn) (cu : Cur) : Steps g q s c pp fs [] cn cu .none cn cu
  | cons {x : ℕ} {L : List ℕ} {cn cn1 cn' : Cn} {cu cu1 cu' : Cur} {ex ex1 : Ex} :
      one g q (guardAt s) (siOf g q c s) c pp fs cn cu ex x = some (cn1, cu1, ex1) →
        Steps g q s c pp fs L cn1 cu1 ex1 cn' cu' →
      Steps g q s c pp fs (x :: L) cn cu ex cn' cu'

/-- The counters a position's items start from. -/
def cs (st : WS) : Cn := ⟨st.nW, st.nR, st.nF, st.nE, st.nA, st.nPF, st.nQ, st.nEQ, 0, 0⟩

theorem posEnd_spec {fr : List Fr} {fn : ℕ → Cur → Bool} {I : List ℕ} {cn : Cn} {cu : Cur} {ex : Ex} {w : WS}
    (h : posEnd fr fn I cn cu ex = some w) :
    ex = .none ∧ fn cn.k cu = true ∧ w = ⟨I, fr, cn.nW, cn.nR, cn.nF, cn.nE, cn.nA, cn.nPF, cn.nQ, cn.nEQ⟩ := by
  obtain ⟨nW, nR, nF, nE, nA, nPF, nQ, nEQ, k, s⟩ := cn
  unfold posEnd at h
  rw [Ex.noneB_eq] at h
  cases ex <;> cases hf : fn k cu <;> simp [Ex.isNone, hf] at h
  exact ⟨rfl, rfl, h.symm⟩

/-- **The items of a position**: a prefix of the stream, each of the position, a chain of `one` steps, the next item,
if any, of another position; then the obligations `fn` met and the state after. -/
theorem runGo_spec {g : G} {q : ℕ} {so : Option Stmt} {c : Ctx} {pp fs fr : List Fr} {fn : ℕ → Cur → Bool}
    {w : WS} : ∀ {I : List ℕ} {cn : Cn} {cu : Cur} {ex : Ex},
      runGo g q (guardAt so) (siOf g q c so) c pp fs fr fn I cn cu ex = some w →
      ∃ L cn' cu', I = L ++ w.I ∧ (∀ x ∈ L, fld x 5 1048576 = q) ∧ (∀ x ∈ w.I.head?, fld x 5 1048576 ≠ q) ∧
        Steps g q so c pp fs L cn cu ex cn' cu' ∧ fn cn'.k cu' = true ∧
        w = ⟨w.I, fr, cn'.nW, cn'.nR, cn'.nF, cn'.nE, cn'.nA, cn'.nPF, cn'.nQ, cn'.nEQ⟩
  | [], cn, cu, ex, h => by
    obtain ⟨rfl, hf, rfl⟩ := posEnd_spec h
    exact ⟨[], cn, cu, rfl, fun _ h ↦ (by cases h), fun _ h ↦ (by cases h), .nil cn cu, hf, rfl⟩
  | x :: xs, cn, cu, ex, h => by
    change cond (Nat.beq (fld x 5 1048576) q) (match one g q (guardAt so) (siOf g q c so) c pp fs cn cu ex x with
      | some (cn', cu', ex') => runGo g q (guardAt so) (siOf g q c so) c pp fs fr fn xs cn' cu' ex'
      | none => none) (posEnd fr fn (x :: xs) cn cu ex) = some w at h
    cases hq : Nat.beq (fld x 5 1048576) q
    · rw [hq, Bool.cond_false] at h
      obtain ⟨rfl, hf, rfl⟩ := posEnd_spec h
      refine ⟨[], cn, cu, rfl, fun _ h ↦ (by cases h), fun y hy ↦ ?_, .nil cn cu, hf, rfl⟩
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hy
      intro e; rw [e, Nat.beq_refl] at hq; cases hq
    · rw [hq, Bool.cond_true] at h
      cases ho : one g q (guardAt so) (siOf g q c so) c pp fs cn cu ex x with
      | none => rw [ho] at h; cases h
      | some r =>
        obtain ⟨cn1, cu1, ex1⟩ := r
        rw [ho] at h
        obtain ⟨L, cn', cu', hI, hL, hh, hs, hf, hw⟩ := runGo_spec h
        refine ⟨x :: L, cn', cu', by rw [hI]; rfl, fun y hy ↦ ?_, hh, .cons ho hs, hf, hw⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact Nat.eq_of_beq_eq_true hq
        · exact hL y hy

/-- **A step's parts**: the frames popped and advanced, the items of `q` (a prefix of the stream), the obligations,
the state after. -/
theorem stepWith_spec {g : G} {q : ℕ} {so : Option Stmt} {c : Ctx} {cu : Cur} {fn : ℕ → Cur → Bool}
    {ps : List Fr → List Fr} {st st' : WS} (h : stepWith g q (guardAt so) c (siOf g q c so) cu fn ps st = some st') :
    ∃ fs1 L cn cu', advance c (popF c.t st.fr).2 = some fs1 ∧ st.I = L ++ st'.I ∧ (∀ x ∈ L, fld x 5 1048576 = q) ∧
      (∀ x ∈ st'.I.head?, fld x 5 1048576 ≠ q) ∧ Steps g q so c (popF c.t st.fr).1 fs1 L (cs st) cu .none cn cu' ∧
      fn cn.k cu' = true ∧ st' = ⟨st'.I, ps fs1, cn.nW, cn.nR, cn.nF, cn.nE, cn.nA, cn.nPF, cn.nQ, cn.nEQ⟩ := by
  obtain ⟨I, fr, nW, nR, nF, nE, nA, nPF, nQ, nEQ⟩ := st
  unfold stepWith at h
  dsimp only at h ⊢
  cases hp : popF c.t fr with
  | mk pp fs0 =>
    rw [hp] at h
    dsimp only at h ⊢
    cases ha : advance c fs0 with
    | none => rw [ha] at h; cases h
    | some fs1 =>
      rw [ha] at h
      obtain ⟨L, cn, cu', hI, hL, hh, hs, hf, hw⟩ := runGo_spec h
      exact ⟨fs1, L, cn, cu', rfl, hI, hL, hh, hs, hf, hw⟩

/-- **A statement's step's parts.** -/
theorem step_some {g : G} {st : WS} {q : ℕ} {s : Stmt} {c : Ctx} {st' : WS} (h : step g st q s c = some st') :
    ∃ fs1 L cn cu, advance c (popF c.t st.fr).2 = some fs1 ∧ st.I = L ++ st'.I ∧ (∀ x ∈ L, fld x 5 1048576 = q) ∧
      Steps g q (some s) c (popF c.t st.fr).1 fs1 L (cs st) (curOf g s) .none cn cu ∧ fin g s cn.k cu = true ∧
      st' = ⟨st'.I, push q s c fs1, cn.nW, cn.nR, cn.nF, cn.nE, cn.nA, cn.nPF, cn.nQ, cn.nEQ⟩ := by
  replace h := step_eq g st q c h
  obtain ⟨fs1, L, cn, cu, ha, hI, hL, -, hst, hf, he⟩ := stepWith_spec (so := some s) h
  exact ⟨fs1, L, cn, cu, ha, hI, hL, hst, hf, he⟩

/-- **The frames at a position**: those popped end there (`PopOk`), the rest advanced are around it (`InOk`), and
the stack after it (`StkAt`). -/
theorem stk_step (hn : sizeL ss < 1048575) {q : ℕ} {s : Stmt} {c : Ctx} (hq : AtB ss q s c) {fs : List Fr}
    (hs : Stk ss q fs) : PopOk ss q (popF c.t fs).1 ∧ ∃ fs1, advance c (popF c.t fs).2 = some fs1 ∧
      InOk ss q fs1 ∧ StkAt ss q (push q s c fs1) := by
  have hqn := hq.range
  have hsp := size_pos s
  cases q with
  | zero =>
    have : fs = [] := hs
    subst this
    refine ⟨fun f hf ↦ ?_, [], rfl, fun f hf ↦ ?_,
      stk_push hq (fun f hf ↦ ?_) List.Pairwise.nil fun _ _ _ _ _ h _ ↦ absurd h (Nat.not_lt_zero _)⟩
    · simp [popF] at hf
    · cases hf
    · cases hf
  | succ p =>
    have hs : StkAt ss p fs := hs
    obtain ⟨hall, hpw, hcomp⟩ := hs
    rw [popF_eq]
    have hsplit : fs.takeWhile (fun f ↦ !Nat.beq f.t c.t) ++ fs.dropWhile (fun f ↦ !Nat.beq f.t c.t) = fs :=
      List.takeWhile_append_dropWhile
    have hmt : ∀ f ∈ fs.takeWhile (fun f ↦ !Nat.beq f.t c.t), f ∈ fs := fun f hf ↦ by
      rw [← hsplit]; exact List.mem_append_left _ hf
    have hmd : ∀ f ∈ fs.dropWhile (fun f ↦ !Nat.beq f.t c.t), f ∈ fs := fun f hf ↦ by
      rw [← hsplit]; exact List.mem_append_right _ hf
    have hpw' := hpw
    rw [← hsplit] at hpw'
    obtain ⟨-, hpw2, hpw12⟩ := List.pairwise_append.mp hpw'
    -- a branch around `q` is at `c.t` or around it
    have hct : ∀ t br ct, AtB ss t br ct → t < p + 1 → p + 1 < t + size br → t ≤ c.t ∧ c.t < p + 1 := by
      intro t br ct ht h1 h2
      obtain ⟨-, i, b, -, -, -, ⟨he, -⟩ | ⟨he, hl⟩⟩ := AtB.around ht hq h1 h2
      · omega
      · unfold armSt at he; omega
    -- the frame of a dropped branch is not taken
    have hdrop : ∀ f ∈ fs, f.t = c.t → f ∈ fs.dropWhile (fun f ↦ !Nat.beq f.t c.t) := by
      intro f hf he
      rw [← hsplit] at hf
      rcases List.mem_append.mp hf with hf | hf
      · have hm := mem_tw hf
        exact absurd he (notAt_true hm)
      · exact hf
    have hpop : PopOk ss (p + 1) (fs.takeWhile fun f ↦ !Nat.beq f.t c.t) := by
      intro f hf
      have hm := mem_tw hf
      have hne := notAt_true hm
      obtain ⟨br, ct, h1, h2, h3, h4, h5⟩ := hall f (hmt f hf)
      refine ⟨br, ct, h1, h2, ?_, by simpa using h5⟩
      by_contra hne'
      obtain ⟨hle, hcq⟩ := hct _ _ _ h1 (by omega) (by omega)
      obtain ⟨br0, ct0, h0, h01, h02⟩ := hq.parent (by omega)
      obtain ⟨g, hg, hgt⟩ := hcomp _ _ _ h0 (AtB.around h0 hq h01 h02).1 (by omega) (by omega)
      have := hpw12 f hf g (hdrop g hg hgt)
      omega
    refine ⟨hpop, ?_⟩
    -- the frames of the rest around `q`, and the completeness of what is advanced
    have hfin : ∀ g'' g' rest, fs.dropWhile (fun f ↦ !Nat.beq f.t c.t) = g' :: rest → g''.t = c.t →
        (∃ br ct, AtB ss c.t br ct ∧ IsBr br ∧ c.t < p + 1 ∧ p + 1 < c.t + size br ∧ FrAt c.t br ct (p + 1) g'') →
        InOk ss (p + 1) (g'' :: rest) ∧ (g'' :: rest).Pairwise (fun a b ↦ b.t < a.t) ∧
          ∀ t br ct, AtB ss t br ct → IsBr br → t < p + 1 → p + 1 < t + size br → ∃ f ∈ g'' :: rest, f.t = t := by
      intro g'' g' rest hd hgt hg''
      rw [hd] at hpw2 hmd
      obtain ⟨hlt, hpwr⟩ := List.pairwise_cons.mp hpw2
      have hdh := dw_head hd
      have hg'c : g'.t = c.t := notAt_false hdh
      refine ⟨fun f hf ↦ ?_, List.pairwise_cons.mpr ⟨fun f hf ↦ by rw [hgt, ← hg'c]; exact hlt f hf, hpwr⟩,
        fun t br ct ht hb h1 h2 ↦ ?_⟩
      · rcases List.mem_cons.mp hf with rfl | hf
        · rw [hgt]; exact hg''
        · have hft := hlt f hf
          obtain ⟨br, ct, h1, h2, h3, h4, h5⟩ := hall f (hmd f (List.mem_cons_of_mem _ hf))
          obtain ⟨br0, ct0, h0, h01, h02⟩ := hq.parent (show c.t ≠ 1048575 by omega)
          have hnest := AtB.nest h1 h0 (by omega) (by omega)
          refine ⟨br, ct, h1, h2, by omega, by omega, frAt_move h5 (by omega) fun i b hb hl hh ↦ ?_⟩
          obtain ⟨-, i', b', hb', hl', hh', ⟨he, -⟩ | ⟨he, -⟩⟩ := AtB.around h1 hq (by omega) (by omega)
          · omega
          · have := arm_unique hb hb' hl hh (by omega) (by omega)
            subst this
            rw [hb] at hb'; cases hb'
            exact ⟨by omega, hh'⟩
      · obtain ⟨f, hf, rfl⟩ := hcomp t br ct ht hb (by omega) (by omega)
        rw [← hsplit] at hf
        rcases List.mem_append.mp hf with hf | hf
        · obtain ⟨br', ct', h1', -, h3', -⟩ := hpop f hf
          obtain ⟨rfl, rfl⟩ := atL_unique ht h1'
          omega
        · rw [hd] at hf
          rcases List.mem_cons.mp hf with rfl | hf
          · exact ⟨g'', List.mem_cons_self .., by rw [hgt, hg'c]⟩
          · exact ⟨f, List.mem_cons_of_mem _ hf, rfl⟩
    by_cases hc : c.t = 1048575
    · have hd : fs.dropWhile (fun f ↦ !Nat.beq f.t c.t) = [] := dw_nil fun f hf ↦ by
        obtain ⟨br, ct, h1, -, h3, -⟩ := hall f hf
        exact notAt_of_ne (by omega)
      rw [hd]
      refine ⟨[], rfl, fun f hf ↦ (by cases hf), stk_push hq (fun f hf ↦ (by cases hf)) List.Pairwise.nil ?_⟩
      intro t br ct ht _ h1 h2
      have := hct t br ct ht h1 h2
      omega
    · obtain ⟨br0, ct0, h0, h01, h02⟩ := hq.parent hc
      obtain ⟨hbr0, k, bk, hbk, hk1, hk2, hcc⟩ := AtB.around h0 hq h01 h02
      have hcak : c.a = armSt c.t (armsOf br0) k ∧ c.e = armSt c.t (armsOf br0) k + sizeL bk := by
        rcases hcc with ⟨-, he⟩ | ⟨he, -⟩
        · rw [he]; exact ⟨rfl, rfl⟩
        · unfold armSt at he; omega
      obtain ⟨hca, hce⟩ := hcak
      obtain ⟨hbke, hbkn⟩ := isEmpty_of_pos (show 0 < sizeL bk by omega)
      obtain ⟨g, hg, hgt⟩ := hcomp _ _ _ h0 hbr0 (by omega) (by omega)
      cases hd : fs.dropWhile (fun f ↦ !Nat.beq f.t c.t) with
      | nil => have := hdrop g hg hgt; rw [hd] at this; cases this
      | cons g' rest =>
        have hdh := dw_head hd
        have hg'c : g'.t = c.t := notAt_false hdh
        have hg'm : g' ∈ fs := hmd g' (by rw [hd]; exact List.mem_cons_self ..)
        obtain ⟨br', ct', h0', -, -, -, hfr⟩ := hall g' hg'm
        rw [hg'c] at h0' hfr
        obtain ⟨rfl, rfl⟩ := atL_unique h0' h0
        have hA0 : armSt c.t (armsOf br') 0 = c.t + 1 := by simp [armSt, sizeA]
        have hlen : k < (armsOf br').length := by
          by_contra hh; rw [List.getElem?_eq_none (by omega)] at hbk; cases hbk
        have hent : ∀ (m d : ℕ), m + d = k → g'.rest = (armsOf br').drop m → g'.nx = m → g'.a ≠ c.a →
            armSt c.t (armsOf br') m = armSt c.t (armsOf br') k →
            advance c (g' :: rest) = some (⟨g'.t, g'.x, g'.ite, (armsOf br').drop (k + 1), k + 1, k, c.a, g'.pa,
              g'.pe, (c.a, c.e, !endsRetR bk) :: g'.arms, g'.emp || decide (0 < d)⟩ :: rest) ∧
            entd (c.t + 1) ((armsOf br').take (k + 1)) =
              (c.a, c.e, !endsRetR bk) :: entd (c.t + 1) ((armsOf br').take m) ∧
            ((armsOf br').take k).any List.isEmpty =
              (((armsOf br').take m).any List.isEmpty || decide (0 < d)) := by
          intro m d hmd hr hnx hga hA
          have hz : ∀ j b', m ≤ j → j < m + d → (armsOf br')[j]? = some b' → b' = [] :=
            fun j b' h1 h2 hb ↦ arm_empty hA h1 (by omega) hb
          obtain ⟨hg1, hg2⟩ := take_gap (a := c.t + 1) d (by omega) hz
          rw [hmd] at hg1 hg2
          refine ⟨?_, ?_, hg2⟩
          · have := enter_spec c.a c.e (armsOf br') d g' m hr hnx (b := bk) (by rw [hmd]; exact hbk) hbkn hz
            rw [hmd] at this
            rw [advance_enter hg'c hga, this]
            rfl
          · rw [entd_take_succ hbk hbkn, hg1, hca, hce]; rfl
        have hfr' := hfr
        obtain ⟨g1, g2, g3, g4, g5, ⟨hpt, gr, gnx, ga, garms, gemp⟩ |
          ⟨i, bi, hbi, hi1, hi2, gr, gnx, gj, ga, garms, gemp⟩⟩ := hfr
        · -- no arm entered: `q` opens arm `k`, the arms before it empty
          have hAk : armSt c.t (armsOf br') k = p + 1 := by unfold armSt at hk1 ⊢; omega
          obtain ⟨hadv, harms, hany⟩ := hent 0 k (by omega) (by simpa using gr) gnx (by rw [ga, hca]; omega)
            (by rw [hA0, hAk]; omega)
          obtain ⟨hin, hpwn, hcn⟩ := hfin
            ⟨g'.t, g'.x, g'.ite, (armsOf br').drop (k + 1), k + 1, k, c.a, g'.pa, g'.pe, (c.a, c.e, !endsRetR bk) ::
                g'.arms, g'.emp || decide (0 < k)⟩
            g' rest hd hg'c ⟨br', ct', h0, hbr0, h01, h02, hg'c, g2, g3, g4, g5,
            .inr ⟨k, bk, hbk, hk1, hk2, rfl, rfl, rfl, hca, by rw [harms, garms]; simp [entd],
              by rw [hany, gemp]; simp⟩⟩
          exact ⟨_, hadv, hin, stk_push hq hin hpwn hcn⟩
        · obtain ⟨hbie, -⟩ := isEmpty_of_pos (show 0 < sizeL bi by omega)
          by_cases hga : g'.a = c.a
          · -- `q` in the arm the frame is in
            have hik : i = k := arm_unique hbi hbk hi1 hi2 (by rw [← hca, ← hga, ga]; exact hi1) (by omega)
            subst hik
            obtain rfl : bi = bk := Option.some.inj (hbi.symm.trans hbk)
            obtain ⟨hin, hpwn, hcn⟩ := hfin g' g' rest hd hg'c ⟨br', ct', h0, hbr0, h01, h02, hg'c, g2, g3, g4, g5,
              .inr ⟨i, bi, hbi, by omega, hk2, gr, gnx, gj, ga, garms, gemp⟩⟩
            exact ⟨_, advance_same hg'c hga, hin, stk_push hq hin hpwn hcn⟩
          · -- `q` opens a later arm `k`, the arms between empty
            have hAk : armSt c.t (armsOf br') k = p + 1 := by
              by_contra hne
              have := arm_unique hbi hbk hi1 hi2 (by omega) (by omega)
              subst this
              exact hga (by rw [ga, hca])
            have hik : i < k := by
              rcases Nat.lt_trichotomy i k with h | rfl | h
              · exact h
              · exact absurd (by rw [ga, hca]) hga
              · have := armSt_lt (t := c.t) hbk h; omega
            have hA : armSt c.t (armsOf br') (i + 1) = armSt c.t (armsOf br') k := by
              have a1 := sizeA_take_succ hbi
              have a2 := sizeA_take_mono (armsOf br') (show i + 1 ≤ k by omega)
              unfold armSt at hi2 hAk ⊢; omega
            obtain ⟨hadv, harms, hany⟩ := hent (i + 1) (k - (i + 1)) (by omega) gr gnx hga hA
            obtain ⟨hin, hpwn, hcn⟩ := hfin
              ⟨g'.t, g'.x, g'.ite, (armsOf br').drop (k + 1), k + 1, k, c.a, g'.pa, g'.pe, (c.a, c.e, !endsRetR bk) ::
                  g'.arms, g'.emp || decide (0 < k - (i + 1))⟩
              g' rest hd hg'c ⟨br', ct', h0, hbr0, h01, h02, hg'c, g2, g3, g4, g5,
              .inr ⟨k, bk, hbk, hk1, hk2, rfl, rfl, rfl, hca, by rw [harms, garms],
                by rw [hany, any_take_succ hbi, hbie, Bool.or_false, gemp]⟩⟩
            exact ⟨_, hadv, hin, stk_push hq hin hpwn hcn⟩

/-! ## Along the walk -/

/-- **The stack before each position of the walk.** -/
theorem walk_frames (hn : sizeL ss < 1048575) {g : G} {F : ℕ → WS} (h0 : (F 0).fr = [])
    (hs : ∀ q s c, AtB ss q s c → step g (F q) q s c = some (F (q + 1))) :
    ∀ q, q ≤ sizeL ss → Stk ss q (F q).fr
  | 0, _ => h0
  | q + 1, hq => by
      obtain ⟨s, c, hat⟩ := atL_exists ⟨sizeL ss, 1048575, 0⟩ 0 ss q (Nat.zero_le _) (by omega)
      obtain ⟨-, fs1, ha, -, hk⟩ := stk_step hn hat (walk_frames hn h0 hs q (by omega))
      obtain ⟨fs1', L, cn, cu, ha', -, -, -, -, he⟩ := step_some (hs q s c hat)
      rw [ha] at ha'
      cases ha'
      show StkAt ss q (F (q + 1)).fr
      rw [he]; exact hk

/-- **The walk at a position**: the frames popped end there, those advanced are around it, the items and the
obligations, the state after. -/
theorem walk_at (hn : sizeL ss < 1048575) {g : G} {F : ℕ → WS} (h0 : (F 0).fr = [])
    (hs : ∀ q s c, AtB ss q s c → step g (F q) q s c = some (F (q + 1))) {q : ℕ} {s : Stmt} {c : Ctx}
    (hat : AtB ss q s c) :
    PopOk ss q (popF c.t (F q).fr).1 ∧ ∃ fs1 L cn cu, InOk ss q fs1 ∧ advance c (popF c.t (F q).fr).2 = some fs1 ∧
      (F q).I = L ++ (F (q + 1)).I ∧ (∀ x ∈ L, fld x 5 1048576 = q) ∧
      Steps g q (some s) c (popF c.t (F q).fr).1 fs1 L (cs (F q)) (curOf g s) .none cn cu ∧ fin g s cn.k cu = true ∧
      F (q + 1) = ⟨(F (q + 1)).I, push q s c fs1, cn.nW, cn.nR, cn.nF, cn.nE, cn.nA, cn.nPF, cn.nQ, cn.nEQ⟩ := by
  have hq := hat.range
  obtain ⟨hp, fs1, ha, hin, -⟩ := stk_step hn hat (walk_frames hn h0 hs q (by have := size_pos s; omega))
  obtain ⟨fs1', L, cn, cu, ha', hI, hL, hst, hf, he⟩ := step_some (hs q s c hat)
  rw [ha] at ha'
  cases ha'
  exact ⟨hp, fs1, L, cn, cu, hin, ha, hI, hL, hst, hf, he⟩

/-- **At the exit** every frame left ends there. -/
theorem stk_exit {fs : List Fr} (hs : Stk ss (sizeL ss) fs) : PopOk ss (sizeL ss) fs := by
  intro f hf
  obtain ⟨p, hp⟩ : ∃ p, sizeL ss = p + 1 := by
    cases h : sizeL ss with
    | zero =>
      rw [h] at hs
      have : fs = [] := hs
      subst this
      cases hf
    | succ p => exact ⟨p, rfl⟩
  rw [hp] at hs
  obtain ⟨br, ct, h1, h2, h3, h4, h5⟩ := hs.1 f hf
  have := h1.range
  exact ⟨br, ct, h1, h2, by omega, by rw [hp]; simpa using h5⟩

/-- **At the exit** every frame left is popped, none advanced. -/
theorem exit_pop (hn : sizeL ss < 1048575) {fs : List Fr} (hs : Stk ss (sizeL ss) fs) :
    popF 1048575 fs = (fs, []) := by
  have ht : ∀ f ∈ fs, (!Nat.beq f.t 1048575) = true := fun f hf ↦ by
    obtain ⟨br, ct, hat, -, -⟩ := stk_exit hs f hf
    have := hat.range
    have := size_pos br
    exact notAt_of_ne (by omega)
  rw [popF_eq, tw_all ht, dw_nil ht]

/-- **A frame around `q`** is in the arm `j` of `q`. -/
theorem InOk.arm {q : ℕ} {fs : List Fr} (h : InOk ss q fs) {f : Fr} (hf : f ∈ fs) :
    ∃ br ct b, AtB ss f.t br ct ∧ IsBr br ∧ f.x = guardN br ∧ f.ite = isIte br ∧ (armsOf br)[f.j]? = some b ∧
      armSt f.t (armsOf br) f.j ≤ q ∧ q < armSt f.t (armsOf br) f.j + sizeL b := by
  obtain ⟨br, ct, h1, h2, h3, -, g1, g2, g3, -, -, ⟨hpt, -⟩ | ⟨i, b, hb, hi1, hi2, -, -, gj, -⟩⟩ := h f hf
  · omega
  · rw [gj]
    exact ⟨br, ct, b, h1, h2, g2, g3, hb, hi1, hi2⟩

/-- **A join's frame**: popped with no arm left and no empty arm passed, it lists every arm of its branch, each
nonempty, with its end and whether it falls through, and its arms end where the branch's subtree does. -/
theorem PopOk.join {q : ℕ} {pp : List Fr} (h : PopOk ss q pp) {f : Fr} (hf : f ∈ pp) (hr : f.rest = [])
    (he : f.emp = false) : ∃ br ct, AtB ss f.t br ct ∧ IsBr br ∧ f.t + size br = q ∧ f.pa = ct.a ∧ f.pe = ct.e ∧
      f.fe = q ∧ (∀ (i : ℕ) (b : List Stmt), (armsOf br)[i]? = some b → b ≠ []) ∧ f.arms = entd (f.t + 1) (armsOf br)
          := by
  obtain ⟨br, ct, h1, h2, h3, -, -, -, g4, g5, ⟨-, gr, -, -, garms, -⟩ | ⟨i, b, hb, hi1, hi2, gr, -, -, -, garms,
    gemp⟩⟩ := h f hf
  · rw [hr] at gr
    have hs := size_br h2
    rw [← gr] at hs
    refine ⟨br, ct, h1, h2, h3, g4, g5, ?_, fun i b hb ↦ (by rw [← gr] at hb; cases hb), by rw [garms, ← gr]; rfl⟩
    simp only [Fr.fe, garms]
    simp only [sizeA] at hs
    omega
  · have hd : (armsOf br).drop (i + 1) = [] := by rw [← gr]; exact hr
    have hlen : (armsOf br).length = i + 1 := by
      have h1' := List.drop_eq_nil_iff.mp hd
      have h2' : i < (armsOf br).length := by
        by_contra hh; rw [List.getElem?_eq_none (by omega)] at hb; cases hb
      omega
    have htk : (armsOf br).take (i + 1) = armsOf br := List.take_of_length_le (by omega)
    obtain ⟨-, hbn⟩ := isEmpty_of_pos (show 0 < sizeL b by omega)
    refine ⟨br, ct, h1, h2, h3, g4, g5, ?_, fun j b' hb' ↦ ?_, by rw [garms, htk]⟩
    · simp only [Fr.fe, garms, entd_take_succ hb hbn]
      have := size_br h2
      have a1 := sizeA_take_succ hb
      rw [htk] at a1
      omega
    · rcases Nat.lt_or_ge j i with hj | hj
      · have hm : b' ∈ (armsOf br).take i :=
          List.mem_of_getElem? (i := j) (by rw [List.getElem?_take]; simpa [hj] using hb')
        have hx : ((armsOf br).take i).any List.isEmpty = false := by rw [← gemp]; exact he
        intro hn
        subst hn
        exact List.any_eq_false.mp hx [] hm rfl
      · have hji : j = i := by
          by_contra hh; rw [List.getElem?_eq_none (by omega)] at hb'; cases hb'
        subst hji
        obtain rfl : b = b' := Option.some.inj (hb.symm.trans hb')
        exact hbn

end

end LeanVM.Guest.CoreMode.HLoc
