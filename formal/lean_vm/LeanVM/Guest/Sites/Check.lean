module

public import LeanVM.Guest.Glob
import all LeanVM.Guest.Glob

/-!
# The readers' frame reads, resolved to cells

A reader of the decoder reads function `j`'s value `v` in a frame at the frame's cell
`(certOf j).locs[v]` (`Fast.frameVFastN`). The program need not hold every function's cells:
the readers' reads are listed (`Sites/Inventory.lean`), their cells resolved when the program is
generated (`Sites/Cells.lean`, by `scripts/decoder-table-chunks`) and checked here by the kernel.

* `Site`: a family of reads, `line n j f` (at each key `d < n`, function `j`'s value `f d`),
  `grid n arms f` (at each key `d < n`, the reads `f d k`, `k < arms`, all of one cell), or
  `row j` (every cell of function `j`);
* `Site.Ok s cs`: `cs` holds the reads' cells, key by key (`Site.Ok.line`, `Site.Ok.cell`), or
  the row;
* `pairsChk`: the kernel's check, and `pairsChk_spec`.

The check runs on recursors (`notes/kernel-cost.md`): a function's cells flattened by `flatR`,
each read by `getR`, whose drops the kernel builds once per function and check and shares between
its reads (the first read of a far cell recurses as deep as the cell).
-/

namespace LeanVM.Guest.Sites

open LeanVM.Guest.Exec LeanVM.Guest.Check

@[expose] public section

/-- Function `j`'s cell of value `v` (`0` past its cells). -/
noncomputable def cellOf (j v : ℕ) : ℕ := (certOf j).locs.getD v 0

/-- **A family of frame reads**: `(j, v)` is function `j`'s value `v`. -/
inductive Site where
  /-- At each key `d < n`, function `j`'s value `f d`. -/
  | line (n j : ℕ) (f : ℕ → ℕ)
  /-- At each key `d < n`, the reads `f d k`, `k < arms`, all of one cell. -/
  | grid (n arms : ℕ) (f : ℕ → ℕ → ℕ × ℕ)
  /-- Every cell of function `j`. -/
  | row (j : ℕ)

/-- **`cs` holds the site's cells**: key `d`'s at `d`, or the row. -/
def Site.Ok : Site → List ℕ → Prop
  | .line n j f, cs => cs.length = n ∧ ∀ d < n, cellOf j (f d) = cs.getD d 0
  | .grid n arms f, cs =>
    cs.length = n ∧ ∀ d < n, ∀ k < arms, cellOf (f d k).1 (f d k).2 = cs.getD d 0
  | .row j, cs => (certOf j).locs = cs

/-- A key's read is at the key's cell. -/
theorem Site.Ok.line {n j : ℕ} {f : ℕ → ℕ} {cs : List ℕ} (h : (Site.line n j f).Ok cs) {d : ℕ}
    (hd : d < n) : cellOf j (f d) = cs.getD d 0 :=
  h.2 d hd

/-- Each read of a key is at the key's cell. -/
theorem Site.Ok.cell {n arms : ℕ} {f : ℕ → ℕ → ℕ × ℕ} {cs : List ℕ}
    (h : (Site.grid n arms f).Ok cs) {d k : ℕ} (hd : d < n) (hk : k < arms) :
    cellOf (f d k).1 (f d k).2 = cs.getD d 0 :=
  h.2 d hd k hk

/-! ## Lists on recursors -/

section Lists

variable {α : Type}

/-- `l` without its first `n` entries, a tail a step. -/
def dropR (l : List α) (n : ℕ) : List α :=
  Nat.rec (motive := fun _ ↦ List α) l (fun _ r ↦ r.tail) n

/-- Entry `n` of `l` (`d` past its end). -/
def getR (l : List α) (n : ℕ) (d : α) : α := (dropR l n).headD d

theorem dropR_eq (l : List α) (n : ℕ) : dropR l n = l.drop n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.drop_add_one_eq_tail_drop, ← ih]; rfl

theorem getR_eq (l : List α) (n : ℕ) (d : α) : getR l n d = l.getD n d := by
  rw [getR, dropR_eq, List.headD_eq_head?_getD, List.head?_drop, List.getD_eq_getElem?_getD]

/-- `getR` in compiled code (`getR_csimp`). -/
def getC (l : List α) (n : ℕ) (d : α) : α := l.getD n d

@[csimp] theorem getR_csimp : @getR = @getC := by
  funext α l n d
  exact getR_eq l n d

/-- `l` before `r`. -/
noncomputable def appendR (l r : List α) : List α :=
  List.rec (motive := fun _ ↦ List α) r (fun a _ ih ↦ a :: ih) l

/-- The lists joined. -/
noncomputable def flatR (ls : List (List α)) : List α :=
  List.rec (motive := fun _ ↦ List α) [] (fun l _ ih ↦ appendR l ih) ls

theorem appendR_eq (l r : List α) : appendR l r = l ++ r := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (a :: ·) ih

theorem flatR_eq (ls : List (List α)) : flatR ls = ls.flatten := by
  induction ls with
  | nil => rfl
  | cons l ls ih => exact (appendR_eq l _).trans (congrArg (l ++ ·) ih)

end Lists

/-- Whether two lists of numbers are equal. -/
noncomputable def eqR (l r : List ℕ) : Bool :=
  List.rec (motive := fun _ ↦ List ℕ → Bool) (fun r ↦ List.rec true (fun _ _ _ ↦ false) r)
    (fun a _ ih r ↦ List.rec false (fun b r' _ ↦ Nat.beq a b && ih r') r) l r

theorem eqR_spec : ∀ {l r : List ℕ}, eqR l r = true → l = r
  | [], [], _ => rfl
  | [], _ :: _, h => absurd h (by simp [eqR])
  | _ :: _, [], h => absurd h (by simp [eqR])
  | a :: l, b :: r, h => by
      have h' : Nat.beq a b = true ∧ eqR l r = true := by simpa [eqR] using h
      rw [Nat.eq_of_beq_eq_true h'.1, eqR_spec h'.2]

/-! ## The kernel's check -/

/-- Function `j`'s cells on recursors (its certificate by `getR`, its windows joined by `flatR`):
one term per function, whose drops the kernel builds once per check and shares between its reads. -/
noncomputable def cellsR (j : ℕ) : List ℕ := flatR (getR Data.certs j default).cells

theorem cellsR_eq (j : ℕ) : cellsR j = (certOf j).locs := by
  have h : listElementOrDefault Data.certs j default = Data.certs.getD j default :=
    (elemR_eq _ _ _).symm.trans (elemR_getD _ _ _)
  rw [cellsR, flatR_eq, getR_eq, Check.Cert.locs]
  unfold certOf
  rw [h]

/-- Whether function `j`'s cell of value `v` is `c`. The function is forced first, so that its
cells' term is the same at every read. -/
noncomputable def readOk (c : ℕ) (p : ℕ × ℕ) : Bool :=
  natSeq p.1 fun j ↦ Nat.beq (getR (cellsR j) p.2 0) c

theorem readOk_spec {c : ℕ} {p : ℕ × ℕ} (h : readOk c p = true) : cellOf p.1 p.2 = c := by
  simp only [readOk, natSeq_eq, Nat.beq_eq, cellsR_eq, getR_eq] at h
  exact h

/-- The `k < arms` reads `g k` all at the cell `c`. -/
noncomputable def armsOk (g : ℕ → ℕ × ℕ) (c arms : ℕ) : Bool :=
  Nat.rec (motive := fun _ ↦ Bool) true (fun k ih ↦ readOk c (g k) && ih) arms

theorem armsOk_spec {g : ℕ → ℕ × ℕ} {c : ℕ} :
    ∀ {arms : ℕ}, armsOk g c arms = true → ∀ k < arms, cellOf (g k).1 (g k).2 = c
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | arms + 1, h, k, hk => by
      have h' : readOk c (g arms) = true ∧ armsOk g c arms = true := by
        simpa [armsOk] using h
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · exact armsOk_spec h'.2 k hk
      · exact readOk_spec h'.1

/-- Keys `d, d + 1, …` of a grid of `n` keys against the cells `cs`, the key forced at each
step. -/
noncomputable def gridOk (n arms : ℕ) (f : ℕ → ℕ → ℕ × ℕ) (cs : List ℕ) : ℕ → Bool :=
  List.rec (motive := fun _ ↦ ℕ → Bool) (fun d ↦ Nat.beq d n)
    (fun c _ ih d ↦ armsOk (f d) c arms && natSeq (Nat.succ d) ih) cs

theorem gridOk_spec {n arms : ℕ} {f : ℕ → ℕ → ℕ × ℕ} :
    ∀ {cs : List ℕ} {d : ℕ}, gridOk n arms f cs d = true → d + cs.length = n ∧
      ∀ i < cs.length, ∀ k < arms, cellOf (f (d + i) k).1 (f (d + i) k).2 = cs.getD i 0
  | [], d, h => ⟨by simpa [gridOk] using h, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  | c :: cs, d, h => by
      have h' : armsOk (f d) c arms = true ∧ gridOk n arms f cs (d + 1) = true := by
        simpa [gridOk, natSeq_eq] using h
      obtain ⟨hn, hc⟩ := gridOk_spec h'.2
      refine ⟨by simp only [List.length_cons]; omega, fun i hi k hk ↦ ?_⟩
      rcases i with _ | i
      · exact armsOk_spec h'.1 k hk
      · rw [show d + (i + 1) = d + 1 + i by omega, List.getD_cons_succ]
        exact hc i (by simpa using hi) k hk

/-- Keys `d, d + 1, …` of a line of `n` keys against the cells `cs`, off the function's cells
`L`. -/
noncomputable def lineOk (n : ℕ) (L : List ℕ) (f : ℕ → ℕ) (cs : List ℕ) : ℕ → Bool :=
  List.rec (motive := fun _ ↦ ℕ → Bool) (fun d ↦ Nat.beq d n)
    (fun c _ ih d ↦ Nat.beq (getR L (f d) 0) c && natSeq (Nat.succ d) ih) cs

theorem lineOk_spec {n : ℕ} {L : List ℕ} {f : ℕ → ℕ} :
    ∀ {cs : List ℕ} {d : ℕ}, lineOk n L f cs d = true → d + cs.length = n ∧
      ∀ i < cs.length, L.getD (f (d + i)) 0 = cs.getD i 0
  | [], d, h => ⟨by simpa [lineOk] using h, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  | c :: cs, d, h => by
      have h' : Nat.beq (getR L (f d) 0) c = true ∧ lineOk n L f cs (d + 1) = true := by
        simpa [lineOk, natSeq_eq] using h
      obtain ⟨hn, hc⟩ := lineOk_spec h'.2
      refine ⟨by simp only [List.length_cons]; omega, fun i hi ↦ ?_⟩
      rcases i with _ | i
      · simpa [getR_eq] using h'.1
      · rw [show d + (i + 1) = d + 1 + i by omega, List.getD_cons_succ]
        exact hc i (by simpa using hi)

/-- **The check of a site's cells.** -/
noncomputable def Site.chk : Site → List ℕ → Bool
  | .line n j f, cs => natSeq j fun j ↦ lineOk n (cellsR j) f cs 0
  | .grid n arms f, cs => gridOk n arms f cs 0
  | .row j, cs => natSeq j fun j ↦ eqR (cellsR j) cs

theorem Site.chk_spec : ∀ {s : Site} {cs : List ℕ}, s.chk cs = true → s.Ok cs
  | .line n j f, cs, h => by
      rw [Site.chk, natSeq_eq] at h
      obtain ⟨hn, hc⟩ := lineOk_spec h
      refine ⟨by omega, fun d hd ↦ ?_⟩
      simpa [cellOf, cellsR_eq] using hc d (by omega)
  | .grid n arms f, cs, h => by
      obtain ⟨hn, hc⟩ := gridOk_spec h
      refine ⟨by omega, fun d hd k hk ↦ ?_⟩
      simpa using hc d (by omega) k hk
  | .row _, _, h => by
      rw [Site.chk, natSeq_eq] at h
      exact (cellsR_eq _).symm.trans (eqR_spec h)

/-- **The check of sites' cells**, pair by pair. -/
noncomputable def pairsChk (ps : List (Site × List ℕ)) : Bool :=
  List.rec (motive := fun _ ↦ Bool) true (fun p _ ih ↦ p.1.chk p.2 && ih) ps

theorem pairsChk_spec : ∀ {ps : List (Site × List ℕ)}, pairsChk ps = true → ∀ p ∈ ps, p.1.Ok p.2
  | [], _, _, hp => absurd hp List.not_mem_nil
  | q :: ps, h, p, hp => by
      have h' : q.1.chk q.2 = true ∧ pairsChk ps = true := by simpa [pairsChk] using h
      rcases List.mem_cons.1 hp with rfl | hp
      · exact Site.chk_spec h'.1
      · exact pairsChk_spec h'.2 p hp

/-- Pair `i`'s cells are its site's. -/
theorem pairsChk_get {ps : List (Site × List ℕ)} (h : pairsChk ps = true) (i : ℕ)
    (hi : i < ps.length) : ps[i].1.Ok ps[i].2 :=
  pairsChk_spec h _ (List.getElem_mem hi)

end

end LeanVM.Guest.Sites
