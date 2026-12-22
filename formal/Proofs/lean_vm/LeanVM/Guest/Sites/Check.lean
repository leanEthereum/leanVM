module

public import LeanVM.Guest.DecoderTables.GuestPlaces
public import LeanVM.Guest.ExecCore
import Mathlib.Data.List.GetD
import Mathlib.Util.CompileInductive
import Mathlib.Tactic.Conv
import Batteries.Tactic.Init

/-!
# The readers' frame reads, resolved to cells

A reader of the decoder reads function `j`'s value `v` in a frame at the frame's cell
`(guestPlaces.getD j #[])[v]`, the back end's place code of `v` (`Fast.frameVFastN`). The program need not hold every function's cells:
the readers' reads are listed (`Sites/Inventory.lean`), their cells resolved when the program is
generated (`Sites/Cells.lean`, by `scripts/decoder-table-chunks`) and checked here by the kernel.

* `cell cs i`: cell `i` of the packed cells `cs`, two 32-bit place codes a number;
* `Site`: rows of reads, row `q` function `j`'s values `b + o` for the offsets `o` of a list
  (`Row`), each read with a cell (`rows`) or each row's reads at one cell (`arms`); or every cell
  of a function (`whole`);
* `Site.Ok s c`: row `q`'s read `k` is at the cell `c q k`; `Site.cells`: the cells `c` of a
  site's packed cells;
* `pairsChk`: the kernel's check of sites against their packed cells, each row's read as a list in
  order (`Site.rowsOf`), and `pairsChk_spec`, given that every function's runs of place codes
  (`DecoderTables.guestPlacesRuns`) are its codes, every run but the last of `1024` (`Conts`,
  which `Sites/Cells.lean` decides).

The check reads a value's code in the function's run that holds it,
off the run's literal: a drop of the literal by the recursor (`dropN`), whose suffixes the
kernel caches. A row's reads are in one window but where it straddles two (`rowK`): the drop to
its last read is forced first, every `256`th suffix before the next (`dropB`), so that no read
recurses more than `256` deep, and each read is then a cached suffix. A walk over the rows carries
the window of the last one, and searches the function's windows only when a row is not in it.
-/

namespace LeanVM.Guest.Sites

open LeanVM.Core LeanVM.Guest.Exec LeanVM.Guest.DecoderTables

@[expose] public section

/-- Function `j`'s place code of value `v` (`0` past its codes): the cell `c` as `c`. -/
def cellOf (j v : ℕ) : ℕ := (guestPlaces.getD j #[]).getD v 0

/-- **Cell `i` of the packed cells `cs`**: two 32-bit place codes a number, the first in its low
bits. -/
def cell (cs : List ℕ) (i : ℕ) : ℕ := cs.getD (i / 2) 0 >>> (32 * (i % 2)) &&& 4294967295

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
  | .whole j, c => ∀ v < (guestPlaces.getD j #[]).size, cellOf j v = c 0 v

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
    (hv : v < (guestPlaces.getD j #[]).size) : cellOf j v = c 0 v :=
  h v hv

/-- Function `j`'s runs of place codes. -/
def runsOf (j : ℕ) : List (List ℕ) := guestPlacesRuns.getD j []

/-- **Every function's runs are its codes**, every run but the last of `1024` codes. -/
def Conts : Prop := ∀ j, (guestPlaces.getD j #[]).toList = (runsOf j).flatten ∧
  ∀ w, w + 1 < (runsOf j).length → ((runsOf j).getD w []).length = 1024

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

/-- The head of `l`, if any. -/
def hdO (l : List α) : Option α := List.rec (motive := fun _ ↦ Option α) none (fun a _ _ ↦ some a) l

theorem hdO_eq (l : List α) : hdO l = l.head? := by cases l <;> rfl

/-- Entry `n` of `l` (`d` past its end). -/
def getN (l : List α) (n : ℕ) (d : α) : α :=
  List.rec (motive := fun _ ↦ α) d (fun a _ _ ↦ a) (dropN l n)

theorem getN_eq (l : List α) (n : ℕ) (d : α) : getN l n d = l.getD n d := by
  rw [getN, dropN_eq, List.getD_eq_getElem?_getD, ← List.head?_drop]
  cases l.drop n <;> rfl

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

/-- Whether `l` is empty. -/
def isNil (l : List α) : Bool := List.rec (motive := fun _ ↦ Bool) true (fun _ _ _ ↦ false) l

theorem isNil_eq (l : List α) : isNil l = l.isEmpty := by cases l <;> rfl

/-- `l`'s length, the count forced at each step. -/
def lenI (l : List α) : ℕ :=
  List.rec (motive := fun _ ↦ ℕ → ℕ) (fun n ↦ n) (fun _ _ ih n ↦ natSeq (Nat.succ n) ih) l 0

theorem lenI_eq (l : List α) : lenI l = l.length := by
  suffices h : ∀ n, List.rec (motive := fun _ ↦ ℕ → ℕ) (fun n ↦ n)
      (fun _ _ ih n ↦ natSeq (Nat.succ n) ih) l n = n + l.length from (h 0).trans (Nat.zero_add _)
  induction l with
  | nil => intro n; rfl
  | cons a l ih =>
    intro n
    show natSeq (Nat.succ n) _ = _
    rw [natSeq_eq, ih, List.length_cons]
    omega

end Lists

/-- `natSeq` in compiled code (`natSeq_csimp`): a compiled `Nat.rec` calls `k` at every number
below `n`. -/
def natSeqC {β : Type} (n : ℕ) (k : ℕ → β) : β := k n

@[csimp] theorem natSeq_csimp : @natSeq = @natSeqC := by
  funext β n k
  exact natSeq_eq n k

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
    (fun a _ ih ↦ Nat.land a 4294967295 :: Nat.land (Nat.shiftRight a 32) 4294967295 :: ih) cs

theorem unpackN_getD : ∀ (cs : List ℕ) (i : ℕ), (unpackN cs).getD i 0 = cell cs i
  | [], i => by simp [unpackN, cell]
  | a :: t, i => by
    rcases i with _ | _ | i
    · rfl
    · rfl
    · show (unpackN t).getD i 0 = _
      rw [unpackN_getD t i, cell, cell, show (i + 2) / 2 = i / 2 + 1 by omega,
        show (i + 2) % 2 = i % 2 by omega, List.getD_cons_succ]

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

/-! ## A function's windows -/

/-- Function `j`'s window `w`: its run `w`. -/
def win (j w : ℕ) : List ℕ := getN (getN guestPlacesRuns j []) w []

/-- The first value of function `j`'s window `w`. -/
def lo (_ w : ℕ) : ℕ := Nat.mul 1024 w

/-- Function `j`'s last window. -/
def nc (j : ℕ) : ℕ := Nat.pred (lenI (getN guestPlacesRuns j []))

theorem win_eq (j w : ℕ) : win j w = (runsOf j).getD w [] := by
  rw [win, getN_eq, getN_eq, runsOf]

theorem nc_eq (j : ℕ) : nc j = (runsOf j).length - 1 := by
  rw [nc, lenI_eq, getN_eq, runsOf, Nat.pred_eq_sub_one]

/-- Past function `j`'s window `w`: the next window's first value, the last's at `2^32`; `0`
past the last. -/
def hi (j w : ℕ) : ℕ :=
  Bool.rec 0 (Bool.rec (lo j (Nat.succ w)) 4294967296 (Nat.beq w (nc j))) (Nat.ble w (nc j))

/-- Whether function `j`'s window `w` holds the value `v` by its bounds. -/
def inW (j w v : ℕ) : Bool := andK (Nat.ble (lo j w) v) (Nat.blt v (hi j w))

/-- Whether window `w` is function `j`'s last. -/
def lastW (j w : ℕ) : Bool := isNil (dropN (getN guestPlacesRuns j []) (Nat.succ w))

theorem le_nc {j w v : ℕ} (h : Nat.blt v (hi j w) = true) : w ≤ nc j := by
  by_contra hw
  have hb : Nat.ble w (nc j) = false := by
    rw [Bool.eq_false_iff, Ne, Nat.ble_eq]
    exact hw
  have : hi j w = 0 := by unfold hi; rw [hb]
  rw [this, Nat.blt_eq] at h
  exact Nat.not_lt_zero _ h

/-- The runs before window `w ≤ nc j` hold `1024 · w` codes. -/
theorem take_length {j w : ℕ} (hc : Conts) (hw : w ≤ nc j) :
    ((runsOf j).take w).flatten.length = 1024 * w := by
  rw [nc_eq] at hw
  rw [List.length_flatten]
  have hfull := (hc j).2
  induction w with
  | zero => simp
  | succ w ih =>
    have hlt : w < (runsOf j).length := by omega
    rw [List.take_add_one, List.map_append, List.sum_append, ih (by omega),
      List.getElem?_eq_getElem hlt]
    have := hfull w (by omega)
    rw [List.getD_eq_getElem _ _ hlt] at this
    simp [this]
    omega

/-- **Value `v`'s code is `e`, read in function `j`'s window `w`**, off the window's drop `D` to
`v` (past the window only when it is the last, at code `0`); then `next`. -/
def cellW (j w : ℕ) (D : List ℕ) (e : ℕ) (next : Bool) : Bool :=
  Option.rec (andK (lastW j w) (andK (Nat.beq e 0) next)) (fun c ↦ andK (Nat.beq c e) next) (hdO D)

theorem cellW_spec {j w v e : ℕ} {D : List ℕ} {next : Bool} (hc : Conts)
    (hw : w ≤ nc j) (hl : lo j w ≤ v) (hD : D = (win j w).drop (v - lo j w))
    (h : cellW j w D e next = true) : cellOf j v = e ∧ next = true := by
  have hlo : lo j w = 1024 * w := rfl
  have hcodes : (guestPlaces.getD j #[]).toList =
      ((runsOf j).take w).flatten ++ ((runsOf j).getD w [] ++ ((runsOf j).drop (w + 1)).flatten) := by
    rw [(hc j).1]
    generalize runsOf j = R
    rcases Nat.lt_or_ge w R.length with hlt | hge
    · rw [List.getD_eq_getElem _ _ hlt, ← List.flatten_cons, ← List.drop_eq_getElem_cons hlt,
        ← List.flatten_append, List.take_append_drop]
    · rw [List.take_of_length_le hge, List.getD_eq_default _ _ hge,
        List.drop_of_length_le (show R.length ≤ w + 1 by omega)]
      simp
  have hcell : cellOf j v = (guestPlaces.getD j #[]).toList.getD v 0 := by
    unfold cellOf; generalize guestPlaces.getD j #[] = A
    rw [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, Array.getElem?_toList]
  have hpre := take_length hc hw
  unfold cellW at h
  rw [hD, hdO_eq, List.head?_drop, win_eq] at h
  have hv : v = 1024 * w + (v - lo j w) := by rw [hlo] at hl ⊢; omega
  cases hg : ((runsOf j).getD w [])[v - lo j w]? with
  | some c =>
    rw [hg] at h
    obtain ⟨he, hn⟩ := andK_true h
    rw [Nat.beq_eq] at he
    refine ⟨?_, hn⟩
    rw [hcell, hcodes, hv, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hpre,
      Nat.add_sub_cancel_left, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hg).1, hg, he]
    rfl
  | none =>
    rw [hg] at h
    obtain ⟨hlast, h'⟩ := andK_true h
    obtain ⟨he, hn⟩ := andK_true h'
    rw [Nat.beq_eq] at he
    rw [lastW, isNil_eq, dropN_eq, getN_eq, List.isEmpty_iff] at hlast
    rw [show guestPlacesRuns.getD j [] = runsOf j from rfl] at hlast
    refine ⟨?_, hn⟩
    rw [hcell, hcodes, hlast, List.flatten_nil, List.append_nil, he, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none]
    · rfl
    · have := List.getElem?_eq_none_iff.mp hg
      rw [List.length_append, hpre]
      omega

/-! ## The reads -/

/-- **A read of function `j`'s value `v` at the cell `e`**, in the window `w` of the last read,
else in the first window that holds it (`scan`); then `k` with the window it is in. -/
noncomputable def readK (j v e w : ℕ) (k : ℕ → Bool) : Bool :=
  Bool.rec (scan j v e k) (cellW j w (dropB (win j w) (Nat.sub v (lo j w))) e (k w)) (inW j w v)
where
  /-- The function's windows from the first, the read in the first that holds `v`. -/
  scan (j v e : ℕ) (k : ℕ → Bool) : Bool :=
    Nat.rec (motive := fun _ ↦ ℕ → Bool) (fun _ ↦ false)
      (fun _ ih w ↦ Bool.rec (natSeq (Nat.succ w) ih)
        (cellW j w (dropB (win j w) (Nat.sub v (lo j w))) e (k w)) (inW j w v))
      (Nat.succ (nc j)) 0

theorem inW_read {j w v e : ℕ} {k : ℕ → Bool} (hc : Conts) (hi : inW j w v = true)
    (h : cellW j w (dropB (win j w) (Nat.sub v (lo j w))) e (k w) = true) :
    cellOf j v = e ∧ ∃ w', k w' = true := by
  obtain ⟨hl, hh⟩ := andK_true hi
  rw [Nat.ble_eq] at hl
  obtain ⟨he, hk⟩ := cellW_spec hc (le_nc hh) hl (dropB_eq _ _) h
  exact ⟨he, w, hk⟩

theorem readK.scan_spec {j v e : ℕ} {k : ℕ → Bool} (hc : Conts) :
    ∀ m w, Nat.rec (motive := fun _ ↦ ℕ → Bool) (fun _ ↦ false)
      (fun _ ih w ↦ Bool.rec (natSeq (Nat.succ w) ih)
        (cellW j w (dropB (win j w) (Nat.sub v (lo j w))) e (k w)) (inW j w v)) m w = true →
      cellOf j v = e ∧ ∃ w', k w' = true
  | 0, _, h => absurd h (by simp)
  | m + 1, w, h => by
    simp only at h
    cases hi : inW j w v
    · rw [hi] at h
      exact scan_spec hc m (w + 1) (by simpa [natSeq_eq] using h)
    · rw [hi] at h
      exact inW_read hc hi h

theorem readK_spec {j v e w : ℕ} {k : ℕ → Bool} (hc : Conts) (h : readK j v e w k = true) :
    cellOf j v = e ∧ ∃ w', k w' = true := by
  unfold readK at h
  cases hi : inW j w v
  · rw [hi] at h
    exact readK.scan_spec hc (Nat.succ (nc j)) 0 h
  · rw [hi] at h
    exact inW_read hc hi h

/-! ## Rows -/

/-- A window of function `j` that holds `v`: `w`, else the first. -/
noncomputable def findW (j v w : ℕ) : ℕ :=
  Bool.rec (Nat.rec (motive := fun _ ↦ ℕ → ℕ) (fun _ ↦ 0)
      (fun _ ih w ↦ Bool.rec (natSeq (Nat.succ w) ih) w (inW j w v)) (Nat.succ (nc j)) 0)
    w (inW j w v)

/-- `k a t` with `l`'s head and tail, `0` and `[]` past its end. -/
def hdTl {β : Type} (l : List ℕ) (k : ℕ → List ℕ → β) : β :=
  List.rec (motive := fun _ ↦ β) (k 0 []) (fun a t _ ↦ k a t) l

theorem hdTl_eq {β : Type} (l : List ℕ) (k : ℕ → List ℕ → β) :
    hdTl l k = k (l.getD 0 0) l.tail := by
  cases l <;> rfl

theorem getD_tail (l : List ℕ) (i : ℕ) : l.tail.getD i 0 = l.getD (i + 1) 0 := by
  cases l <;> simp

/-- A row's `n` next reads, at the offsets `os` (then `0`), each off the window's drop by `ob` and
the offset, at the cells `es` (then `0`) in order; then `done`. -/
noncomputable def fastK (j w ob : ℕ) (done : Bool) : ℕ → List ℕ → List ℕ → Bool :=
  Nat.rec (motive := fun _ ↦ List ℕ → List ℕ → Bool) (fun _ _ ↦ done)
    (fun _ ih os es ↦ hdTl os fun a t ↦ hdTl es fun x xs ↦
      cellW j w (dropN (win j w) (Nat.add ob a)) x (ih t xs))

theorem fastK_spec {j w b : ℕ} {done : Bool} (hc : Conts) (hw : w ≤ nc j)
    (hl : lo j w ≤ b) : ∀ n os es, fastK j w (b - lo j w) done n os es = true →
      done = true ∧ ∀ i < n, cellOf j (b + os.getD i 0) = es.getD i 0
  | 0, _, _, h => ⟨h, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  | n + 1, os, es, h => by
    replace h : cellW j w (dropN (win j w) (Nat.add (b - lo j w) (os.getD 0 0))) (es.getD 0 0)
        (fastK j w (b - lo j w) done n os.tail es.tail) = true := by
      simpa only [fastK, hdTl_eq] using h
    obtain ⟨he, hn⟩ := cellW_spec (v := b + os.getD 0 0) hc hw (Nat.le_add_right_of_le hl)
      (by rw [dropN_eq]; congr 1; simp only [Nat.add_eq]; omega) h
    obtain ⟨hd, hr⟩ := fastK_spec hc hw hl n os.tail es.tail hn
    refine ⟨hd, fun i hi ↦ ?_⟩
    rcases i with _ | i
    · exact he
    · rw [← getD_tail, ← getD_tail]
      exact hr i (by omega)

/-- A row's `n` next reads, at the offsets `os` (then `0`), each in the window it finds (`readK`)
from `w`, at the cells `es` (then `0`) in order; then `done` with the window. -/
noncomputable def slowK (j b : ℕ) (done : ℕ → Bool) : ℕ → List ℕ → List ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ ↦ List ℕ → List ℕ → ℕ → Bool) (fun _ _ w ↦ done w)
    (fun _ ih os es w ↦ hdTl os fun a t ↦ hdTl es fun x xs ↦
      readK j (Nat.add b a) x w fun w ↦ ih t xs w)

theorem slowK_spec {j b : ℕ} {done : ℕ → Bool} (hc : Conts) :
    ∀ n os es w, slowK j b done n os es w = true →
      (∃ w', done w' = true) ∧ ∀ i < n, cellOf j (b + os.getD i 0) = es.getD i 0
  | 0, _, _, w, h => ⟨⟨w, h⟩, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  | n + 1, os, es, w, h => by
    replace h : readK j (Nat.add b (os.getD 0 0)) (es.getD 0 0) w
        (fun w ↦ slowK j b done n os.tail es.tail w) = true := by
      simpa only [slowK, hdTl_eq] using h
    obtain ⟨he, w', hn⟩ := readK_spec hc h
    obtain ⟨hd, hr⟩ := slowK_spec hc n os.tail es.tail w' hn
    refine ⟨hd, fun i hi ↦ ?_⟩
    rcases i with _ | i
    · exact he
    · rw [← getD_tail, ← getD_tail]
      exact hr i (by omega)

/-- **The `K` reads of row `r` at the cells `es`**, from the window `w` of the last row; then `k'`
with the window of its own. When the window `findW` finds for the row's first value holds its
last, the drop to the last is forced first and each read is a cached suffix (`fastK`); else each
read finds its window (`slowK`). -/
noncomputable def rowK (K : ℕ) (es : List ℕ) (r : Row) (w : ℕ) (k' : ℕ → Bool) : Bool :=
  natSeq r.fn fun j ↦ natSeq r.base fun b ↦ natSeq (maxR r.offs) fun m ↦
    natSeq (findW j b w) fun w ↦
    Bool.rec (slowK j b k' K r.offs es w)
      (natSeq (Nat.sub b (lo j w)) fun ob ↦
        lseq (dropB (win j w) (Nat.add ob m)) (fastK j w ob (k' w) K r.offs es))
      (andK (Nat.ble (lo j w) b) (Nat.blt (Nat.add b m) (hi j w)))

theorem rowK_spec {K : ℕ} {es : List ℕ} {r : Row} {w : ℕ} {k' : ℕ → Bool} (hc : Conts)
    (h : rowK K es r w k' = true) :
    (∀ k < K, cellOf r.fn (r.val k) = es.getD k 0) ∧ ∃ w', k' w' = true := by
  simp only [rowK, natSeq_eq] at h
  revert h
  generalize findW r.fn r.base w = w
  intro h
  cases hg : andK (Nat.ble (lo r.fn w) r.base) (Nat.blt (Nat.add r.base (maxR r.offs)) (hi r.fn w))
  · rw [hg] at h
    obtain ⟨hd, hr⟩ := slowK_spec hc K r.offs es w h
    exact ⟨fun k hk ↦ hr k hk, hd⟩
  · rw [hg] at h
    obtain ⟨hl, hh⟩ := andK_true hg
    rw [Nat.ble_eq] at hl
    rw [lseq_eq] at h
    obtain ⟨hd, hr⟩ := fastK_spec hc (le_nc hh) hl K r.offs es h
    exact ⟨fun k hk ↦ hr k hk, w, hd⟩

/-- **The rows `q < n`**, each tested by `t q w k` from the window `w` of the last row, which
continues with `k` at the window of its own. -/
noncomputable def keysK (n : ℕ) (t : ℕ → ℕ → (ℕ → Bool) → Bool) : Bool :=
  Nat.rec (motive := fun _ ↦ ℕ → ℕ → Bool) (fun _ _ ↦ true)
    (fun _ ih d w ↦ t d w fun w' ↦ natSeq (Nat.succ d) fun d' ↦ ih d' w') n 0 0

theorem keysK_spec {n : ℕ} {t : ℕ → ℕ → (ℕ → Bool) → Bool} {P : ℕ → Prop}
    (ht : ∀ d w k, t d w k = true → P d ∧ ∃ w', k w' = true) (h : keysK n t = true) :
    ∀ d < n, P d := by
  suffices H : ∀ m d w, Nat.rec (motive := fun _ ↦ ℕ → ℕ → Bool) (fun _ _ ↦ true)
      (fun _ ih d w ↦ t d w fun w' ↦ natSeq (Nat.succ d) fun d' ↦ ih d' w') m d w = true →
      ∀ i < m, P (d + i) from fun d hd ↦ by simpa using H n 0 0 h d hd
  intro m
  induction m with
  | zero => intro _ _ _ i hi; exact absurd hi (Nat.not_lt_zero _)
  | succ m ih =>
    intro d w h i hi
    obtain ⟨hd, w', hk⟩ := ht d w _ h
    rw [natSeq_eq] at hk
    rcases i with _ | i
    · exact hd
    · rw [show d + (i + 1) = d + 1 + i by omega]
      exact ih (d + 1) w' hk i (by omega)

/-! ## The kernel's check -/

/-- **The check of a site's cells**, each row's as a list it reads in order. -/
noncomputable def Site.chk : Site → (ℕ → List ℕ) → Bool
  | .rows n K r, E | .arms n K r, E => keysK n fun q w k ↦ rowK K (E q) (r q) w k
  | .whole j, E => natSeq j fun j ↦ keysK (lenI (getN guestPlacesList j [])) fun v w k ↦
      natSeq (getN (E 0) v 0) fun e ↦ readK j v e w k

theorem Site.chk_spec (hc : Conts) : ∀ {s : Site} {E : ℕ → List ℕ}, s.chk E = true →
    s.Ok (s.expect E)
  | .rows n K r, E, h | .arms n K r, E, h =>
    keysK_spec (P := fun q ↦ ∀ k < K, cellOf (r q).fn ((r q).val k) = (E q).getD k 0)
      (fun _ _ _ ht ↦ rowK_spec hc ht) h
  | .whole j, E, h => by
    rw [Site.chk, natSeq_eq] at h
    have hn : lenI (getN guestPlacesList j []) = (guestPlaces.getD j #[]).size := by
      rw [lenI_eq, getN_eq]
      simp only [guestPlaces, guestPlacesLit, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
        List.getElem?_map, List.getD_eq_getElem?_getD]
      cases guestPlacesList[j]? <;> rfl
    rw [hn] at h
    refine keysK_spec (P := fun v ↦ cellOf j v = (E 0).getD v 0) (fun _ _ _ ht ↦ ?_) h
    rw [← getN_eq]
    exact readK_spec hc (by simpa only [natSeq_eq] using ht)

/-- **The check of sites' cells**, pair by pair. -/
noncomputable def pairsChk (ps : List (Site × (ℕ → List ℕ))) : Bool :=
  List.rec (motive := fun _ ↦ Bool) true (fun p _ ih ↦ andK (p.1.chk p.2) ih) ps

theorem pairsChk_spec (hc : Conts) :
    ∀ {ps : List (Site × (ℕ → List ℕ))}, pairsChk ps = true → ∀ p ∈ ps, p.1.Ok (p.1.expect p.2)
  | [], _, _, hp => absurd hp List.not_mem_nil
  | q :: ps, h, p, hp => by
    obtain ⟨h1, h2⟩ := andK_true h
    rcases List.mem_cons.1 hp with rfl | hp
    · exact Site.chk_spec hc h1
    · exact pairsChk_spec hc h2 p hp

/-- Pair `i`'s cells are its site's. -/
theorem pairsChk_get {ps : List (Site × (ℕ → List ℕ))} (h : pairsChk ps = true) (hc : Conts)
    (i : ℕ) (hi : i < ps.length) : ps[i].1.Ok (ps[i].1.expect ps[i].2) :=
  pairsChk_spec hc h _ (List.getElem_mem hi)

end

end LeanVM.Guest.Sites
