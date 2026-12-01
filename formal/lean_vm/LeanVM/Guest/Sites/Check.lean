module

public import LeanVM.Guest.Deployed.Places
public import LeanVM.Guest.CoreMode.HeapBase

/-!
# The readers' frame reads, resolved to place codes

A reader of the decoder reads function `j`'s value `v` in a frame by its place code `cellOf j v`,
row `j` of the back end's table of places (`Deployed.Places.rows`, `PlaceCode.lean`). The program
need not hold every function's codes: the readers' reads are listed (`Sites/Inventory.lean`), their
codes resolved when the program is generated (`Sites/Cells.lean`, by `scripts/decoder-table-chunks`)
and checked here by the kernel.

* `cell cs i`: code `i` of the packed codes `cs`, four 16-bit codes a number;
* `Site`: rows of reads, row `q` function `j`'s values `b + o` for the offsets `o` of a list
  (`Row`), each read with a code (`rows`) or each row's reads at one code (`arms`); or every code
  of a function (`whole`);
* `Site.Ok s c`: row `q`'s read `k` is at the code `c q k`; `Site.cells`: the codes `c` of a
  site's packed codes, `Split.cells`: of a two-level table (a class code for each group and class,
  a class for each member);
* `pairsChk`: the kernel's check of sites against their packed codes, each row's read as a list in
  order (`Site.rowsOf`), and `pairsChk_spec`; `Split.chk` and `Split.chk_spec`, of a two-level
  table.

The check (`notes/kernel-cost.md`) reads a value's code off its function's row: a drop of the row
by the recursor (`dropN`), whose suffixes the kernel caches. A row of reads forces the drop to its
last read first, every `256`th suffix before the next (`dropB`), so that no read recurses more than
`256` deep, and each read is then a cached suffix.
-/

namespace LeanVM.Guest.Sites

open LeanVM.Core
open LeanVM.Guest.Exec (natSeq natSeq_eq)

@[expose] public section

/-! ## Lists and numbers on recursors -/

section Lists

variable {α : Type}

/-- `l` without its first `n` entries, a tail a step: the kernel caches each suffix. -/
def dropN (l : List α) (n : ℕ) : List α :=
  Nat.rec (motive := fun _ ↦ List α) l
    (fun _ r ↦ List.rec (motive := fun _ ↦ List α) [] (fun _ t _ ↦ t) r) n

theorem dropN_eq (l : List α) (n : ℕ) : dropN l n = l.drop n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show List.rec (motive := fun _ ↦ List α) [] (fun _ t _ ↦ t) (dropN l n) = _
    rw [ih, List.drop_add_one_eq_tail_drop]
    cases l.drop n <;> rfl

/-- Entry `n` of `l` (`d` past its end). -/
def getN (l : List α) (n : ℕ) (d : α) : α :=
  List.rec (motive := fun _ ↦ α) d (fun a _ _ ↦ a) (dropN l n)

theorem getN_eq (l : List α) (n : ℕ) (d : α) : getN l n d = l.getD n d := by
  rw [getN, dropN_eq, List.getD_eq_getElem?_getD, ← List.head?_drop]
  cases l.drop n <;> rfl

/-- Function `j`'s place codes (`Deployed.Places.rows`). -/
noncomputable def rowOf (j : ℕ) : List ℕ := getN Deployed.Places.rows j []

/-- **Function `j`'s place code of value `v`** (`0` past its row). -/
noncomputable def cellOf (j v : ℕ) : ℕ := getN (rowOf j) v 0

theorem cellOf_eq (j v : ℕ) : cellOf j v = (Deployed.Places.rows.getD j []).getD v 0 := by
  rw [cellOf, rowOf, getN_eq, getN_eq]

/-- `getN` in compiled code (`getN_csimp`): a compiled recursor evaluates every minor premise. -/
def getC (l : List α) (n : ℕ) (d : α) : α := l.getD n d

@[csimp] theorem getN_csimp : @getN = @getC := by
  funext α l n d
  exact getN_eq l n d

/-- `l ++ r` by the recursor. -/
def appN (l r : List α) : List α := List.rec (motive := fun _ ↦ List α) r (fun a _ ih ↦ a :: ih) l

theorem appN_eq (l r : List α) : appN l r = l ++ r := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (a :: ·) ih

/-- `appN` in compiled code (`appN_csimp`). -/
def appC (l r : List α) : List α := l ++ r

@[csimp] theorem appN_csimp : @appN = @appC := by
  funext α l r
  exact appN_eq l r

/-- `t`, `l`'s spine evaluated first. -/
def lseq {β : Type} (l : List α) (t : β) : β := List.rec (motive := fun _ ↦ β) t (fun _ _ _ ↦ t) l

theorem lseq_eq {β : Type} (l : List α) (t : β) : lseq l t = t := by cases l <;> rfl

/-- `l` without its first `256 b` entries, each earlier multiple of `256` forced first. -/
def rung (l : List α) (b : ℕ) : List α :=
  Nat.rec (motive := fun _ ↦ List α) l (fun b r ↦ lseq r (dropN l (Nat.mul 256 (Nat.succ b)))) b

/-- `l` without its first `o` entries, the drop at the multiple of `256` below `o` forced first,
so that the drop recurses at most `256` deep. -/
def dropB (l : List α) (o : ℕ) : List α := lseq (rung l (Nat.shiftRight o 8)) (dropN l o)

theorem dropB_eq (l : List α) (o : ℕ) : dropB l o = l.drop o := by
  rw [dropB, lseq_eq, dropN_eq]

end Lists

/-- `natSeq` in compiled code (`natSeq_csimp`): a compiled `Nat.rec` calls `k` at every number
below `n`. -/
def natSeqC {β : Type} (n : ℕ) (k : ℕ → β) : β := k n

@[csimp] theorem natSeq_csimp : @natSeq = @natSeqC := by
  funext β n k
  exact natSeq_eq n k

/-- **Code `i` of the packed codes `cs`**: four 16-bit codes a number, the first in its low bits. -/
def cell (cs : List ℕ) (i : ℕ) : ℕ := cs.getD (i / 4) 0 >>> (16 * (i % 4)) &&& 65535

/-- A row of reads: function `fn`'s values `base + o`, for the offsets `o` of `offs`. -/
structure Row where
  fn : ℕ
  base : ℕ
  offs : List ℕ

/-- The row's read `k`: its value (offset `0` past `offs`). -/
def Row.val (r : Row) (k : ℕ) : ℕ := r.base + r.offs.getD k 0

/-- **A family of frame reads.** -/
inductive Site where
  /-- Rows `r q`, `q < n`, of `K` reads, read `k` of row `q` at cell `q · K + k`. -/
  | rows (n K : ℕ) (r : ℕ → Row)
  /-- Rows `r q`, `q < n`, of `K` reads, all of row `q`'s at cell `q`. -/
  | arms (n K : ℕ) (r : ℕ → Row)
  /-- Every value `v` of function `j`, at cell `v`. -/
  | whole (j : ℕ)

/-- **Row `q`'s read `k` is at the cell `c q k`**; `whole j`'s value `v` at `c 0 v`. -/
def Site.Ok : Site → (ℕ → ℕ → ℕ) → Prop
  | .rows n K r, c | .arms n K r, c => ∀ q < n, ∀ k < K, cellOf (r q).fn ((r q).val k) = c q k
  | .whole j, c => ∀ v < (rowOf j).length, cellOf j v = c 0 v

/-- The cells of a site, off its packed cells `cs`. -/
def Site.cells : Site → List ℕ → ℕ → ℕ → ℕ
  | .rows _ K _, cs => fun q k ↦ cell cs (q * K + k)
  | .arms .., cs => fun q _ ↦ cell cs q
  | .whole _, cs => fun _ v ↦ cell cs v

/-- A read of a site of rows is at its cell. -/
theorem Site.Ok.rows {n K : ℕ} {r : ℕ → Row} {c : ℕ → ℕ → ℕ} (h : (Site.rows n K r).Ok c) {q k : ℕ}
    (hq : q < n) (hk : k < K) : cellOf (r q).fn ((r q).val k) = c q k :=
  h q hq k hk

/-- A read of a site of arms is at its cell. -/
theorem Site.Ok.arms {n K : ℕ} {r : ℕ → Row} {c : ℕ → ℕ → ℕ} (h : (Site.arms n K r).Ok c) {q k : ℕ}
    (hq : q < n) (hk : k < K) : cellOf (r q).fn ((r q).val k) = c q k :=
  h q hq k hk

/-- A value of a whole function is at its cell. -/
theorem Site.Ok.whole {j : ℕ} {c : ℕ → ℕ → ℕ} (h : (Site.whole j).Ok c) {v : ℕ}
    (hv : v < (rowOf j).length) : cellOf j v = c 0 v :=
  h v hv

/-- **A two-level table of a site's cells** (`Split.site`): `rows` rows of `K` reads, row `q` of
group `grp q` and member `mem q`. Group `g` is function `gfn g`'s values from `gbase g` on, of
table `gtab g`, with `width` class cells; member `m` is of table `mtab m`, its reads at the
offsets `moffs m`, each read's class a cell of the classes (`Split.cells`). -/
structure Split where
  rows : ℕ
  K : ℕ
  width : ℕ
  grp : ℕ → ℕ
  mem : ℕ → ℕ
  groups : ℕ
  gfn : ℕ → ℕ
  gbase : ℕ → ℕ
  gtab : ℕ → ℕ
  members : ℕ
  mtab : ℕ → ℕ
  moffs : ℕ → List ℕ

/-- Row `q`: its group's function and base, its member's offsets. -/
def Split.row (s : Split) (q : ℕ) : Row := ⟨s.gfn (s.grp q), s.gbase (s.grp q), s.moffs (s.mem q)⟩

/-- The site of a two-level table. -/
def Split.site (s : Split) : Site := .rows s.rows s.K s.row

/-- Row `q`'s read `k`'s cell: the class cell `width · grp q + id` of the class cells `cls`, its
class `id` cell `K · mem q + k` of the classes `ids`, both packed. -/
def Split.cells (s : Split) (ids cls : List ℕ) (q k : ℕ) : ℕ :=
  cell cls (s.width * s.grp q + cell ids (s.K * s.mem q + k))


/-- The greatest of `l`, or `0`. -/
def maxR (l : List ℕ) : ℕ :=
  List.rec (motive := fun _ ↦ ℕ) 0 (fun a _ ih ↦ Bool.rec a ih (Nat.ble a ih)) l

/-- `a && b`, through a constant: a walk steps through it without nesting a call per step. -/
def andK (a b : Bool) : Bool := Bool.rec false b a

theorem andK_eq (a b : Bool) : andK a b = (a && b) := by cases a <;> rfl

theorem andK_true {a b : Bool} (h : andK a b = true) : a = true ∧ b = true := by
  rwa [andK_eq, Bool.and_eq_true] at h

/-- The cells packed in `cs`, unpacked lazily, on recursors. -/
def unpackN (cs : List ℕ) : List ℕ :=
  List.rec (motive := fun _ ↦ List ℕ) []
    (fun a _ ih ↦ Nat.land a 65535 :: Nat.land (Nat.shiftRight a 16) 65535 ::
      Nat.land (Nat.shiftRight a 32) 65535 :: Nat.land (Nat.shiftRight a 48) 65535 :: ih) cs

theorem unpackN_getD : ∀ (cs : List ℕ) (i : ℕ), (unpackN cs).getD i 0 = cell cs i
  | [], i => by simp [unpackN, cell]
  | a :: t, i => by
    rcases i with _ | _ | _ | _ | i
    · rfl
    · rfl
    · rfl
    · rfl
    · show (unpackN t).getD i 0 = _
      rw [unpackN_getD t i, cell, cell, show (i + 4) / 4 = i / 4 + 1 by omega,
        show (i + 4) % 4 = i % 4 by omega, List.getD_cons_succ]

/-- `n` copies of `e`, by the recursor. -/
def repN (n e : ℕ) : List ℕ := Nat.rec (motive := fun _ ↦ List ℕ) [] (fun _ ih ↦ e :: ih) n

theorem repN_eq (n e : ℕ) : repN n e = List.replicate n e := by
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg (e :: ·) ih).trans List.replicate_succ.symm

/-- Each row's cells off the packed cells `cs`, as a list that the row reads in order. -/
def Site.rowsOf : Site → List ℕ → ℕ → List ℕ
  | .rows _ K _, cs => fun q ↦ dropN (unpackN cs) (Nat.mul q K)
  | .arms _ K _, cs => fun q ↦ repN K (getN (unpackN cs) q 0)
  | .whole _, cs => fun _ ↦ unpackN cs

/-- Row `q`'s read `k`'s cell, off the rows' lists of cells `E`. -/
def Site.expect : Site → (ℕ → List ℕ) → ℕ → ℕ → ℕ
  | .whole _, E => fun _ v ↦ (E 0).getD v 0
  | _, E => fun q k ↦ (E q).getD k 0

/-- A site's cells off its packed cells, read as its rows' lists. -/
theorem Site.ok_cells {s : Site} {cs : List ℕ} (h : s.Ok (s.expect (s.rowsOf cs))) :
    s.Ok (s.cells cs) := by
  cases s with
  | rows n K r =>
    intro q hq k hk
    rw [h q hq k hk]
    simp only [Site.expect, Site.rowsOf, Site.cells, dropN_eq, List.getD_eq_getElem?_getD,
      List.getElem?_drop, Nat.mul_eq]
    rw [← List.getD_eq_getElem?_getD, unpackN_getD]
  | arms n K r =>
    intro q hq k hk
    rw [h q hq k hk]
    simp only [Site.expect, Site.rowsOf, Site.cells, repN_eq, getN_eq, List.getD_eq_getElem?_getD,
      List.getElem?_replicate, hk, ite_true, Option.getD_some]
    rw [← List.getD_eq_getElem?_getD, unpackN_getD]
  | whole j =>
    intro v hv
    rw [h v hv]
    exact unpackN_getD cs v

/-! ## Rows -/

/-- `k a t` with `l`'s head and tail, `0` and `[]` past its end. -/
def hdTl {β : Type} (l : List ℕ) (k : ℕ → List ℕ → β) : β :=
  List.rec (motive := fun _ ↦ β) (k 0 []) (fun a t _ ↦ k a t) l

theorem hdTl_eq {β : Type} (l : List ℕ) (k : ℕ → List ℕ → β) :
    hdTl l k = k (l.getD 0 0) l.tail := by
  cases l <;> rfl

theorem getD_tail (l : List ℕ) (i : ℕ) : l.tail.getD i 0 = l.getD (i + 1) 0 := by
  cases l <;> simp

/-- `n` reads of function `j`'s values `b + o`, at the offsets `os` (then `0`), at the codes `es`
(then `0`) in order, each the head of the row's suffix (`dropN`, whose suffixes the kernel caches). -/
noncomputable def readsK (j b : ℕ) : ℕ → List ℕ → List ℕ → Bool :=
  Nat.rec (motive := fun _ ↦ List ℕ → List ℕ → Bool) (fun _ _ ↦ true)
    (fun _ ih os es ↦ hdTl os fun a t ↦ hdTl es fun x xs ↦
      hdTl (dropN (rowOf j) (Nat.add b a)) fun c _ ↦ andK (Nat.beq c x) (ih t xs))

theorem readsK_spec {j b : ℕ} : ∀ n os es, readsK j b n os es = true →
    ∀ i < n, cellOf j (b + os.getD i 0) = es.getD i 0
  | 0, _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, os, es, h, i, hi => by
    replace h : andK (Nat.beq ((dropN (rowOf j) (Nat.add b (os.getD 0 0))).getD 0 0) (es.getD 0 0))
        (readsK j b n os.tail es.tail) = true := by
      simpa only [readsK, hdTl_eq] using h
    obtain ⟨he, hn⟩ := andK_true h
    rcases i with _ | i
    · rw [← Nat.eq_of_beq_eq_true he]
      simp only [cellOf, getN_eq, dropN_eq, Nat.add_eq, List.getD_eq_getElem?_getD, List.getElem?_drop,
        Nat.add_zero]
    · rw [← getD_tail, ← getD_tail]
      exact readsK_spec n os.tail es.tail hn i (by omega)

/-- **The `K` reads of row `r` at the codes `es`**: the drop of the function's row to the row's
last read forced first (`dropB`), each read then a cached suffix. -/
noncomputable def rowK (K : ℕ) (es : List ℕ) (r : Row) : Bool :=
  natSeq r.fn fun j ↦ natSeq r.base fun b ↦ natSeq (maxR r.offs) fun m ↦
    lseq (dropB (rowOf j) (Nat.add b m)) (readsK j b K r.offs es)

theorem rowK_spec {K : ℕ} {es : List ℕ} {r : Row} (h : rowK K es r = true) :
    ∀ k < K, cellOf r.fn (r.val k) = es.getD k 0 := by
  simp only [rowK, natSeq_eq, lseq_eq] at h
  exact readsK_spec K r.offs es h

/-- Every code of a row is the one at its position in `E` (`0` past `E`). -/
def wholeK (row : List ℕ) (E : List ℕ) : Bool :=
  List.rec (motive := fun _ ↦ List ℕ → Bool) (fun _ ↦ true)
    (fun x _ ih E ↦ hdTl E fun e t ↦ andK (Nat.beq x e) (ih t)) row E

theorem wholeK_spec : ∀ (row E : List ℕ), wholeK row E = true → ∀ v < row.length,
    row.getD v 0 = E.getD v 0
  | [], _, _, _, hv => absurd hv (Nat.not_lt_zero _)
  | x :: row, E, h, v, hv => by
    replace h : andK (Nat.beq x (E.getD 0 0)) (wholeK row E.tail) = true := by
      simpa only [wholeK, hdTl_eq] using h
    obtain ⟨he, hn⟩ := andK_true h
    rcases v with _ | v
    · exact Nat.eq_of_beq_eq_true he
    · rw [List.getD_cons_succ, ← getD_tail]
      exact wholeK_spec row E.tail hn v (by simpa using hv)

/-- The tests `t d next`, `d < n`, each continuing with `next`. -/
def allK (n : ℕ) (t : ℕ → Bool → Bool) : Bool :=
  Nat.rec (motive := fun _ ↦ ℕ → Bool) (fun _ ↦ true)
    (fun _ ih d ↦ t d (natSeq (Nat.succ d) ih)) n 0

theorem allK_spec {n : ℕ} {t : ℕ → Bool → Bool} {P : ℕ → Prop}
    (ht : ∀ d k, t d k = true → P d ∧ k = true) (h : allK n t = true) : ∀ d < n, P d := by
  suffices H : ∀ m d, Nat.rec (motive := fun _ ↦ ℕ → Bool) (fun _ ↦ true)
      (fun _ ih d ↦ t d (natSeq (Nat.succ d) ih)) m d = true → ∀ i < m, P (d + i) from
    fun d hd ↦ by simpa using H n 0 h d hd
  intro m
  induction m with
  | zero => intro _ _ i hi; exact absurd hi (Nat.not_lt_zero _)
  | succ m ih =>
    intro d h i hi
    obtain ⟨hd, hk⟩ := ht d _ h
    rw [natSeq_eq] at hk
    rcases i with _ | i
    · exact hd
    · rw [show d + (i + 1) = d + 1 + i by omega]
      exact ih (d + 1) hk i (by omega)

/-! ## The kernel's check -/

/-- **The check of a site's codes**, each row's as a list it reads in order. -/
noncomputable def Site.chk : Site → (ℕ → List ℕ) → Bool
  | .rows n K r, E | .arms n K r, E => allK n fun q k ↦ andK (rowK K (E q) (r q)) k
  | .whole j, E => natSeq j fun j ↦ wholeK (rowOf j) (E 0)

theorem Site.chk_spec : ∀ {s : Site} {E : ℕ → List ℕ}, s.chk E = true → s.Ok (s.expect E)
  | .rows n K r, E, h | .arms n K r, E, h =>
    allK_spec (P := fun q ↦ ∀ k < K, cellOf (r q).fn ((r q).val k) = (E q).getD k 0)
      (fun _ _ ht ↦ by obtain ⟨h1, h2⟩ := andK_true ht; exact ⟨rowK_spec h1, h2⟩) h
  | .whole j, E, h => by
    rw [Site.chk, natSeq_eq] at h
    intro v hv
    rw [cellOf, getN_eq]
    exact wholeK_spec _ _ h v hv

/-- **The check of sites' codes**, pair by pair. -/
noncomputable def pairsChk (ps : List (Site × (ℕ → List ℕ))) : Bool :=
  List.rec (motive := fun _ ↦ Bool) true (fun p _ ih ↦ andK (p.1.chk p.2) ih) ps

theorem pairsChk_spec :
    ∀ {ps : List (Site × (ℕ → List ℕ))}, pairsChk ps = true → ∀ p ∈ ps, p.1.Ok (p.1.expect p.2)
  | [], _, _, hp => absurd hp List.not_mem_nil
  | q :: ps, h, p, hp => by
    obtain ⟨h1, h2⟩ := andK_true h
    rcases List.mem_cons.1 hp with rfl | hp
    · exact Site.chk_spec h1
    · exact pairsChk_spec h2 p hp

/-- Pair `i`'s codes are its site's. -/
theorem pairsChk_get {ps : List (Site × (ℕ → List ℕ))} (h : pairsChk ps = true)
    (i : ℕ) (hi : i < ps.length) : ps[i].1.Ok (ps[i].1.expect ps[i].2) :=
  pairsChk_spec h _ (List.getElem_mem hi)

/-! ## Two-level tables

A two-level table's reads are checked a table and a group at a time, through a map of each
table's offsets to their classes (`maps`, one number a table, `4` bits an offset from the table's
first `mins`, `0` unread, else the class and one): each member's reads are at offsets of its class
(`memChk`), and each group's row holds at each mapped offset its class's cell, read at the map's
entries (`ents`, `16 o + c` for the lane `c ≠ 0` at offset `o`, offsets descending; `entsOk`
checks them the map's), so that a row's reads are its group's cells at its member's classes. -/

/-- Lane `o` of `L`, `4` bits a lane. -/
def lane (L o : ℕ) : ℕ := L >>> (4 * o) &&& 15

/-- A member's `n` next reads at the offsets `os` (then `0`), their classes `es` (then `0`): each
offset from `s` on, mapped from `s` to its class by `L`. -/
def memChk (s L : ℕ) : ℕ → List ℕ → List ℕ → Bool :=
  Nat.rec (motive := fun _ ↦ List ℕ → List ℕ → Bool) (fun _ _ ↦ true)
    (fun _ ih os es ↦ hdTl os fun a t ↦ hdTl es fun x xs ↦ andK (Nat.ble s a)
      (andK (Nat.beq (Nat.land (Nat.shiftRight L (Nat.mul 4 (Nat.sub a s))) 15) (Nat.succ x))
        (ih t xs)))

theorem memChk_spec {s L : ℕ} : ∀ n os es, memChk s L n os es = true →
    ∀ i < n, s ≤ os.getD i 0 ∧ lane L (os.getD i 0 - s) = es.getD i 0 + 1
  | 0, _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, os, es, h, i, hi => by
    replace h : andK (Nat.ble s (os.getD 0 0)) (andK (Nat.beq (Nat.land (Nat.shiftRight L
        (Nat.mul 4 (Nat.sub (os.getD 0 0) s))) 15) (Nat.succ (es.getD 0 0)))
        (memChk s L n os.tail es.tail)) = true := by
      simpa only [memChk, hdTl_eq] using h
    obtain ⟨hs, h'⟩ := andK_true h
    obtain ⟨he, hn⟩ := andK_true h'
    rcases i with _ | i
    · rw [Nat.beq_eq] at he
      rw [Nat.ble_eq] at hs
      exact ⟨hs, he⟩
    · rw [← getD_tail, ← getD_tail]
      exact memChk_spec n os.tail es.tail hn i (by omega)

theorem lane_eq (L o : ℕ) : lane L o = L / 16 ^ o % 16 := by
  rw [lane, Nat.shiftRight_eq_div_pow, show (15 : ℕ) = 2 ^ 4 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, pow_mul]
  rfl

theorem lane_lt (L o : ℕ) : lane L o < 16 := by
  rw [lane_eq]; exact Nat.mod_lt _ (by omega)

/-- Lanes `o + i`, `i < n`, of a map whose `n` lanes from `o` are `c`. -/
theorem lane_of_mod {L o n c : ℕ} (h : L / 16 ^ o % 16 ^ n = c) {i : ℕ} (hi : i < n) :
    lane L (o + i) = c / 16 ^ i % 16 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = i + (1 + k) := ⟨n - i - 1, by omega⟩
  rw [lane_eq, pow_add, ← Nat.div_div_eq_div_mul, ← h, pow_add, Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (dvd_pow_self 16 (by omega : 1 + k ≠ 0))]

/-- The entries `E` below `q`, offsets descending, are the nonzero lanes of `L` below `q`. -/
def entsWalk (L : ℕ) : List ℕ → ℕ → Bool :=
  List.rec (motive := fun _ ↦ ℕ → Bool) (fun q ↦ Nat.beq (Nat.mod L (Nat.pow 16 q)) 0)
    (fun e _ ih q ↦ natSeq (Nat.div e 16) fun o ↦
      andK (Nat.blt o q) (andK (Nat.beq (Nat.mod (Nat.div L (Nat.pow 16 o)) (Nat.pow 16 (Nat.sub q o)))
        (Nat.mod e 16)) (ih o)))

theorem entsWalk_cons (L e : ℕ) (E : List ℕ) (q : ℕ) : entsWalk L (e :: E) q =
    andK (Nat.blt (e / 16) q) (andK (Nat.beq (L / 16 ^ (e / 16) % 16 ^ (q - e / 16)) (e % 16))
      (entsWalk L E (e / 16))) :=
  natSeq_eq (Nat.div e 16) fun o ↦ andK (Nat.blt o q) (andK (Nat.beq (Nat.mod (Nat.div L (Nat.pow 16 o))
    (Nat.pow 16 (Nat.sub q o))) (Nat.mod e 16)) (entsWalk L E o))

theorem entsWalk_spec {L : ℕ} : ∀ (E : List ℕ) (q : ℕ), entsWalk L E q = true →
    ∀ o < q, lane L o ≠ 0 → 16 * o + lane L o ∈ E
  | [], q, h, o, ho, hl => by
    have h0 : L / 16 ^ 0 % 16 ^ q = 0 := by
      rw [pow_zero, Nat.div_one]; exact Nat.eq_of_beq_eq_true h
    exact absurd (by simpa using lane_of_mod h0 ho) hl
  | e :: E, q, h, o, ho, hl => by
    rw [entsWalk_cons] at h
    obtain ⟨hq, h'⟩ := andK_true h
    obtain ⟨hm, hr⟩ := andK_true h'
    rw [Nat.blt_eq] at hq
    replace hm := Nat.eq_of_beq_eq_true hm
    rcases Nat.lt_trichotomy o (e / 16) with hlt | heq | hgt
    · exact List.mem_cons_of_mem _ (entsWalk_spec E _ hr o hlt hl)
    · subst heq
      have := lane_of_mod hm (i := 0) (by omega)
      rw [Nat.add_zero, pow_zero, Nat.div_one, Nat.mod_mod] at this
      rw [this, Nat.div_add_mod]
      exact List.mem_cons_self
    · exfalso
      obtain ⟨i, rfl⟩ : ∃ i, o = e / 16 + (i + 1) := ⟨o - e / 16 - 1, by omega⟩
      have := lane_of_mod hm (i := i + 1) (by omega)
      rw [Nat.div_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by omega))
        (Nat.le_self_pow (by omega) 16))] at this
      exact hl (by simpa using this)

/-- **`E` holds the nonzero lanes of `L`**, `16 o + c` for the lane `c` at offset `o`, offsets
descending. -/
def entsOk (L : ℕ) (E : List ℕ) : Bool :=
  hdTl E fun e _ ↦ natSeq (Nat.succ (Nat.div e 16)) fun q ↦
    andK (Nat.beq (Nat.div L (Nat.pow 16 q)) 0) (entsWalk L E q)

theorem entsOk_eq (L : ℕ) (E : List ℕ) : entsOk L E =
    andK (Nat.beq (L / 16 ^ (E.getD 0 0 / 16 + 1)) 0) (entsWalk L E (E.getD 0 0 / 16 + 1)) := by
  rw [entsOk, hdTl_eq]
  exact natSeq_eq _ fun q ↦ andK (Nat.beq (Nat.div L (Nat.pow 16 q)) 0) (entsWalk L E q)

theorem entsOk_spec {L : ℕ} {E : List ℕ} (h : entsOk L E = true) (o : ℕ) (hl : lane L o ≠ 0) :
    16 * o + lane L o ∈ E := by
  rw [entsOk_eq] at h
  obtain ⟨hz, hw⟩ := andK_true h
  refine entsWalk_spec E _ hw o ?_ hl
  by_contra hq
  apply hl
  have hz' : L / 16 ^ (E.getD 0 0 / 16 + 1) = 0 := Nat.eq_of_beq_eq_true hz
  obtain ⟨i, hi⟩ : ∃ i, o = E.getD 0 0 / 16 + 1 + i := ⟨o - (E.getD 0 0 / 16 + 1), by omega⟩
  rw [lane_eq, hi, pow_add, ← Nat.div_div_eq_div_mul, hz', Nat.zero_div, Nat.zero_mod]

/-- `entsOk` of each table: its map in `maps`, its entries in `ents`. -/
def tabsOk : List ℕ → List (List ℕ) → Bool :=
  List.rec (motive := fun _ ↦ List (List ℕ) → Bool)
    (List.rec (motive := fun _ ↦ Bool) true (fun _ _ _ ↦ false))
    (fun L _ ih Es ↦ List.rec (motive := fun _ ↦ Bool) (andK (entsOk L []) (ih []))
      (fun E t _ ↦ andK (entsOk L E) (ih t)) Es)

theorem tabsOk_spec : ∀ {maps : List ℕ} {ents : List (List ℕ)}, tabsOk maps ents = true →
    ∀ t, entsOk (maps.getD t 0) (ents.getD t []) = true
  | [], [], _, _ => by rw [List.getD_nil, List.getD_nil]; rfl
  | [], _ :: _, h, _ => absurd h Bool.false_ne_true
  | L :: maps, [], h, t => by
    obtain ⟨h1, h2⟩ := andK_true h
    rcases t with _ | t
    · exact h1
    · simpa using tabsOk_spec h2 t
  | L :: maps, E :: ents, h, t => by
    obtain ⟨h1, h2⟩ := andK_true h
    rcases t with _ | t
    · exact h1
    · exact tabsOk_spec h2 t

/-- Each entry `e` of `E`: function `j`'s value `b + e / 16` at the class cell `c0 + e % 16 - 1`
of `cls`, read off the row's and the cells' cached suffixes. -/
noncomputable def entsK (j b c0 : ℕ) (cls : List ℕ) : List ℕ → Bool :=
  List.rec (motive := fun _ ↦ Bool) true
    (fun e _ ih ↦ hdTl (dropN (rowOf j) (Nat.add b (Nat.div e 16))) fun x _ ↦
      hdTl (dropN (unpackN cls) (Nat.add c0 (Nat.pred (Nat.mod e 16)))) fun y _ ↦
        andK (Nat.beq x y) ih)

theorem entsK_cons (j b c0 : ℕ) (cls : List ℕ) (e : ℕ) (E : List ℕ) : entsK j b c0 cls (e :: E) =
    andK (Nat.beq ((rowOf j).getD (b + e / 16) 0) (cell cls (c0 + (e % 16 - 1))))
      (entsK j b c0 cls E) := by
  show hdTl (dropN (rowOf j) (Nat.add b (Nat.div e 16))) (fun x _ ↦
    hdTl (dropN (unpackN cls) (Nat.add c0 (Nat.pred (Nat.mod e 16)))) fun y _ ↦
      andK (Nat.beq x y) (entsK j b c0 cls E)) = _
  rw [hdTl_eq, hdTl_eq, ← unpackN_getD]
  simp only [dropN_eq, List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_zero]
  rfl

theorem entsK_spec {j b c0 : ℕ} {cls : List ℕ} : ∀ {E : List ℕ}, entsK j b c0 cls E = true →
    ∀ e ∈ E, cellOf j (b + e / 16) = cell cls (c0 + (e % 16 - 1))
  | [], _, _, he => absurd he List.not_mem_nil
  | e :: E, h, e', he => by
    rw [entsK_cons] at h
    obtain ⟨hx, hr⟩ := andK_true h
    rcases List.mem_cons.1 he with h1 | he
    · rw [h1, cellOf, getN_eq]
      exact Nat.eq_of_beq_eq_true hx
    · exact entsK_spec hr e' he

/-- Group `g`'s check: its function's row from its base and its table's first offset `st`, at its
table's entries `E`, its class codes `width · g, …` of `cls`; the row's drop to the first entry's
(the last) offset forced first (`dropB`). -/
noncomputable def grpChk (s : Split) (cls : List ℕ) (st : ℕ) (E : List ℕ) (g : ℕ) : Bool :=
  natSeq (s.gfn g) fun j ↦ natSeq (Nat.add (s.gbase g) st) fun b ↦ natSeq (Nat.mul s.width g) fun c0 ↦
    hdTl E fun e _ ↦ lseq (dropB (rowOf j) (Nat.add b (Nat.div e 16))) (entsK j b c0 cls E)

theorem grpChk_spec {s : Split} {cls : List ℕ} {st L g : ℕ} {E : List ℕ}
    (h : grpChk s cls st E g = true) (hE : entsOk L E = true) (o : ℕ) (ho : lane L o ≠ 0) :
    cellOf (s.gfn g) (s.gbase g + st + o) = cell cls (s.width * g + (lane L o - 1)) := by
  simp only [grpChk, natSeq_eq, Nat.add_eq, Nat.mul_eq, hdTl_eq, lseq_eq] at h
  have := entsK_spec h _ (entsOk_spec hE o ho)
  have hl := lane_lt L o
  rwa [show (16 * o + lane L o) / 16 = o by omega, show (16 * o + lane L o) % 16 = lane L o by omega]
    at this

/-- **The check of a two-level table**: the rows' groups and members within range and of one
table, each member's reads at offsets of their classes, each table's entries its map's, each
group's row at its classes' cells, by the tables' first offsets `mins`, maps `maps` and entries
`ents`. -/
noncomputable def Split.chk (s : Split) (ids cls mins maps : List ℕ) (ents : List (List ℕ)) : Bool :=
  andK (allK s.rows fun q k ↦ andK (andK (Nat.blt (s.mem q) s.members) (Nat.blt (s.grp q) s.groups))
      (andK (Nat.beq (s.mtab (s.mem q)) (s.gtab (s.grp q))) k))
    (andK (allK s.members fun m k ↦ andK
        (memChk (getN mins (s.mtab m) 0) (getN maps (s.mtab m) 0) s.K (s.moffs m)
          (dropN (unpackN ids) (Nat.mul s.K m))) k)
      (andK (tabsOk maps ents) (allK s.groups fun g k ↦
        andK (grpChk s cls (getN mins (s.gtab g) 0) (getN ents (s.gtab g) []) g) k)))

theorem Split.chk_spec {s : Split} {ids cls mins maps : List ℕ} {ents : List (List ℕ)}
    (h : s.chk ids cls mins maps ents = true) : s.site.Ok (s.cells ids cls) := by
  obtain ⟨hr, h'⟩ := andK_true h
  obtain ⟨hm, h''⟩ := andK_true h'
  obtain ⟨ht, hg⟩ := andK_true h''
  have hR := allK_spec (P := fun q ↦ s.mem q < s.members ∧ s.grp q < s.groups ∧
      s.mtab (s.mem q) = s.gtab (s.grp q)) (fun q k ht ↦ by
    obtain ⟨h1, h2⟩ := andK_true ht
    obtain ⟨h3, h4⟩ := andK_true h1
    obtain ⟨h5, h6⟩ := andK_true h2
    rw [Nat.blt_eq] at h3 h4
    exact ⟨⟨h3, h4, Nat.eq_of_beq_eq_true h5⟩, h6⟩) hr
  have hM := allK_spec (P := fun m ↦ memChk (getN mins (s.mtab m) 0) (getN maps (s.mtab m) 0) s.K
      (s.moffs m) (dropN (unpackN ids) (Nat.mul s.K m)) = true) (fun _ _ ht ↦ andK_true ht) hm
  have hG := allK_spec (P := fun g ↦
      grpChk s cls (getN mins (s.gtab g) 0) (getN ents (s.gtab g) []) g = true)
    (fun _ _ ht ↦ andK_true ht) hg
  intro q hq k hk
  obtain ⟨hmq, hgq, htab⟩ := hR q hq
  obtain ⟨hs, hl⟩ := memChk_spec _ _ _ (hM _ hmq) k hk
  have e : (dropN (unpackN ids) (Nat.mul s.K (s.mem q))).getD k 0 =
      cell ids (s.K * s.mem q + k) := by
    rw [dropN_eq, Nat.mul_eq, List.getD_eq_getElem?_getD, List.getElem?_drop,
      ← List.getD_eq_getElem?_getD, unpackN_getD]
  rw [e, htab] at hl
  rw [htab] at hs
  have hE : entsOk (getN maps (s.gtab (s.grp q)) 0) (getN ents (s.gtab (s.grp q)) []) = true := by
    rw [getN_eq, getN_eq]; exact tabsOk_spec ht _
  have := grpChk_spec (hG _ hgq) hE ((s.moffs (s.mem q)).getD k 0 - getN mins (s.gtab (s.grp q)) 0)
    (by omega)
  rw [hl, Nat.add_sub_cancel, Nat.add_assoc, Nat.add_sub_cancel' hs] at this
  exact this

end

end LeanVM.Guest.Sites
