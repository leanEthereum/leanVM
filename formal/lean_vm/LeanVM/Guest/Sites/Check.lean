module

public import LeanVM.Guest.Glob
public import LeanVM.Guest.CheckSound
import all LeanVM.Guest.Glob
import Mathlib.Util.CompileInductive
import Mathlib.Tactic.Conv
import Batteries.Tactic.Init

/-!
# The readers' frame reads, resolved to cells

A reader of the decoder reads function `j`'s value `v` in a frame at the frame's cell
`(certOf j).locs[v]` (`Fast.frameVFastN`). The program need not hold every function's cells:
the readers' reads are listed (`Sites/Inventory.lean`), their cells resolved when the program is
generated (`Sites/Cells.lean`, by `scripts/decoder-table-chunks`) and checked here by the kernel.

* `cell cs i`: cell `i` of the packed cells `cs`, four 16-bit cells a number;
* `Site`: rows of reads, row `q` function `j`'s values `b + o` for the offsets `o` of a list
  (`Row`), each read with a cell (`rows`) or each row's reads at one cell (`arms`); or every cell
  of a function (`whole`);
* `Site.Ok s c`: row `q`'s read `k` is at the cell `c q k`; `Site.cells`: the cells `c` of a
  site's packed cells, `Split.cells`: of a two-level table (a class cell for each group and class,
  a class for each member);
* `pairsChk`: the kernel's check of sites against their packed cells, each row's read as a list in
  order (`Site.rowsOf`), and `pairsChk_spec`; `Split.chk` and `Split.chk_spec`, of a two-level
  table; both given that every certificate's windows are consecutive (`Conts`, which the static
  checks give).

The check (`notes/kernel-cost.md`) reads a value's cell in the certificate's window that holds it,
off the window's literal: a drop of the literal by the recursor (`dropN`), whose suffixes the
kernel caches. A row's reads are in one window but where it straddles two (`rowK`): the drop to
its last read is forced first, every `256`th suffix before the next (`dropB`), so that no read
recurses more than `256` deep, and each read is then a cached suffix. A walk over the rows carries
the window of the last one, and searches the function's windows only when a row is not in it. A
two-level table is checked by class rather than by read: each table's map of offsets to classes
against its members' classes, and each group's window walked once against its table's map.
-/

namespace LeanVM.Guest.Sites

open LeanVM.Guest.Exec LeanVM.Guest.Check

@[expose] public section

/-- Function `j`'s cell of value `v` (`0` past its cells). -/
noncomputable def cellOf (j v : ℕ) : ℕ := (certOf j).locs.getD v 0

/-- **Cell `i` of the packed cells `cs`**: four 16-bit cells a number, the first in its low bits. -/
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
  | .whole j, c => ∀ v < (certOf j).locs.length, cellOf j v = c 0 v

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
    (hv : v < (certOf j).locs.length) : cellOf j v = c 0 v :=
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

/-- **Every certificate's windows are consecutive** (`StaticOk.cont`). -/
def Conts : Prop := ∀ j, Cont (certOf j) (certOf j).cuts.length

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

/-! ## A function's windows -/

/-- Function `j`'s certificate, as the data holds it. -/
noncomputable def certR (j : ℕ) : Cert := getN Data.certs j default

theorem led_eq {α : Type} (l : List α) (n : ℕ) (d : α) : listElementOrDefault l n d = l.getD n d :=
  (elemR_eq _ _ _).symm.trans (elemR_getD _ _ _)

/-- `certR` holds `certOf`'s cells, starts and cuts. -/
theorem certR_spec (j : ℕ) : (certR j).cells = (certOf j).cells ∧ (certR j).los = (certOf j).los ∧
    (certR j).cuts = (certOf j).cuts := by
  rw [certR, getN_eq]
  unfold certOf
  rw [led_eq]
  split
  rename_i heq
  rw [heq]
  exact ⟨rfl, rfl, rfl⟩

/-- Function `j`'s window `w`. -/
noncomputable def win (j w : ℕ) : List ℕ := getN (certR j).cells w []

/-- The first value of function `j`'s window `w`. -/
noncomputable def lo (j w : ℕ) : ℕ := getN (certR j).los w 0

/-- Function `j`'s last window by its cuts. -/
noncomputable def nc (j : ℕ) : ℕ := lenI (certR j).cuts

/-- Past function `j`'s window `w`: the next window's first value, the last's at `2^32`; `0`
past the last. -/
noncomputable def hi (j w : ℕ) : ℕ :=
  Bool.rec 0 (Bool.rec (lo j (Nat.succ w)) 4294967296 (Nat.beq w (nc j))) (Nat.ble w (nc j))

/-- Whether function `j`'s window `w` holds the value `v` by its bounds. -/
noncomputable def inW (j w v : ℕ) : Bool := andK (Nat.ble (lo j w) v) (Nat.blt v (hi j w))

/-- Whether window `w` is function `j`'s last. -/
noncomputable def lastW (j w : ℕ) : Bool := isNil (dropN (certR j).cells (Nat.succ w))

theorem le_nc {j w v : ℕ} (h : Nat.blt v (hi j w) = true) : w ≤ (certOf j).cuts.length := by
  rw [← (certR_spec j).2.2, ← lenI_eq]
  by_contra hw
  have hb : Nat.ble w (nc j) = false := by
    rw [Bool.eq_false_iff, Ne, Nat.ble_eq]
    exact hw
  have : hi j w = 0 := by unfold hi; rw [hb]
  rw [this, Nat.blt_eq] at h
  exact Nat.not_lt_zero _ h

/-- Values from window `w`'s first on, past window `w` when it is the last, are past the cells. -/
theorem length_le {C : Cert} (hc : Cont C C.cuts.length) {w : ℕ} (hw : w ≤ C.cuts.length)
    (hl : C.cells.length ≤ w + 1) :
    C.locs.length ≤ listElementOrDefault C.los w 0 + (C.cells.getD w []).length := by
  rw [cont_lo hc w hw, Cert.locs_eq, List.length_flatten]
  conv_lhs => rw [← List.take_of_length_le hl, List.take_add_one, List.map_append, List.sum_append]
  rcases Nat.lt_or_ge w C.cells.length with h | h
  · simp [List.getElem?_eq_getElem h, List.getD_eq_getElem?_getD]
  · simp [List.getElem?_eq_none h]

/-- **Value `v`'s cell is `e`, read in function `j`'s window `w`**, off the window's drop `D` to
`v` (past the window only when it is the last, at cell `0`); then `next`. -/
noncomputable def cellW (j w : ℕ) (D : List ℕ) (e : ℕ) (next : Bool) : Bool :=
  Option.rec (andK (lastW j w) (andK (Nat.beq e 0) next)) (fun c ↦ andK (Nat.beq c e) next) (hdO D)

theorem cellW_spec {j w v e : ℕ} {D : List ℕ} {next : Bool} (hc : Conts)
    (hw : w ≤ (certOf j).cuts.length) (hl : lo j w ≤ v) (hD : D = (win j w).drop (v - lo j w))
    (h : cellW j w D e next = true) : cellOf j v = e ∧ next = true := by
  have hlo : listElementOrDefault (certOf j).los w 0 = lo j w := by
    rw [lo, getN_eq, (certR_spec j).2.1, led_eq]
  unfold cellW at h
  rw [hD, hdO_eq, List.head?_drop, win, getN_eq, (certR_spec j).1] at h
  cases hg : ((certOf j).cells.getD w [])[v - lo j w]? with
  | some c =>
    rw [hg] at h
    obtain ⟨he, hn⟩ := andK_true h
    rw [Nat.beq_eq] at he
    rw [← led_eq] at hg
    obtain ⟨hm, hget⟩ := List.getElem?_eq_some_iff.mp hg
    have := cont_locs (hc j) hw hm
    rw [hlo, Nat.add_sub_cancel' hl] at this
    exact ⟨by rw [cellOf, this, hget, he], hn⟩
  | none =>
    rw [hg] at h
    obtain ⟨hlast, h'⟩ := andK_true h
    obtain ⟨he, hn⟩ := andK_true h'
    rw [Nat.beq_eq] at he
    rw [lastW, isNil_eq, dropN_eq, (certR_spec j).1, List.isEmpty_iff,
      List.drop_eq_nil_iff] at hlast
    have hlen := length_le (hc j) hw hlast
    rw [hlo] at hlen
    have hv : (certOf j).locs.length ≤ v := by
      have := List.getElem?_eq_none_iff.mp hg
      omega
    exact ⟨by rw [cellOf, List.getD_eq_getElem?_getD, List.getElem?_eq_none hv, he]; rfl, hn⟩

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

theorem fastK_spec {j w b : ℕ} {done : Bool} (hc : Conts) (hw : w ≤ (certOf j).cuts.length)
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
  | .whole j, E => natSeq j fun j ↦ keysK (lenI (Core.flatR (certR j).cells)) fun v w k ↦
      natSeq (getN (E 0) v 0) fun e ↦ readK j v e w k

theorem Site.chk_spec (hc : Conts) : ∀ {s : Site} {E : ℕ → List ℕ}, s.chk E = true →
    s.Ok (s.expect E)
  | .rows n K r, E, h | .arms n K r, E, h =>
    keysK_spec (P := fun q ↦ ∀ k < K, cellOf (r q).fn ((r q).val k) = (E q).getD k 0)
      (fun _ _ _ ht ↦ rowK_spec hc ht) h
  | .whole j, E, h => by
    rw [Site.chk, natSeq_eq] at h
    have hn : lenI (Core.flatR (certR j).cells) = (certOf j).locs.length := by
      rw [lenI_eq, Core.flatR_eq, (certR_spec j).1, Cert.locs_eq]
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

/-! ## Two-level tables

A two-level table's reads are checked a table and a group at a time, through a map of each
table's offsets to their classes (`maps`, one number a table, `4` bits an offset from the table's
first `mins`, `0` unread, else the class and one): each member's reads are at offsets of its class
(`memChk`), and each group's window, walked once from its base and the table's first offset, holds
at each mapped offset its class's cell (`walkL`), so that a row's reads are its group's cells at
its member's classes. -/

/-- Lane `o` of `L`, `4` bits a lane. -/
def lane (L o : ℕ) : ℕ := L >>> (4 * o) &&& 15

theorem lane_succ (L o : ℕ) : lane (L >>> 4) o = lane L (o + 1) := by
  rw [lane, lane, show 4 * (o + 1) = 4 + 4 * o by omega, Nat.shiftRight_add]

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

/-- The window's drop `D` from a group's base, its offsets mapped by `L`: each mapped offset's
cell its class's in `C` (the class's lane less one), every mapped offset in `D`. -/
def walkL (C : List ℕ) : List ℕ → ℕ → Bool :=
  List.rec (motive := fun _ ↦ ℕ → Bool) (fun L ↦ Nat.beq L 0)
    (fun x _ ih L ↦ natSeq (Nat.land L 15) fun c ↦
      Bool.rec (andK (Nat.beq x (getN C (Nat.pred c) 0)) (ih (Nat.shiftRight L 4)))
        (ih (Nat.shiftRight L 4)) (Nat.beq c 0))

theorem walkL_spec {C : List ℕ} : ∀ (D : List ℕ) (L : ℕ), walkL C D L = true →
    ∀ o, lane L o ≠ 0 → D[o]? = some (C.getD (lane L o - 1) 0)
  | [], L, h, o, ho => by
    have : L = 0 := Nat.eq_of_beq_eq_true h
    subst this
    simp [lane] at ho
  | x :: D, L, h, o, ho => by
    replace h : Bool.rec (andK (Nat.beq x (getN C (Nat.pred (Nat.land L 15)) 0))
        (walkL C D (Nat.shiftRight L 4))) (walkL C D (Nat.shiftRight L 4))
        (Nat.beq (Nat.land L 15) 0) = true := by
      simpa only [walkL, natSeq_eq] using h
    have hrest : walkL C D (L >>> 4) = true := by
      cases hc : Nat.beq (Nat.land L 15) 0
      · rw [hc] at h; exact (andK_true h).2
      · rw [hc] at h; exact h
    rcases o with _ | o
    · have hl : Nat.land L 15 ≠ 0 := by simpa [lane] using ho
      have hb : Nat.beq (Nat.land L 15) 0 = false := by
        rw [Bool.eq_false_iff, Ne, Nat.beq_eq]; exact hl
      rw [hb] at h
      obtain ⟨he, _⟩ := andK_true h
      rw [Nat.beq_eq, getN_eq] at he
      simp only [List.getElem?_cons_zero, he, lane, Nat.mul_zero, Nat.shiftRight_zero]
      rfl
    · rw [← lane_succ] at ho ⊢
      exact walkL_spec D (L >>> 4) hrest o ho

/-- Group `g`'s check: its window from its base and its table's first offset `st` (`findW`), walked
by its table's map `L`, its class cells `width · g, …` of `cls`. -/
noncomputable def grpChk (s : Split) (cls : List ℕ) (st L g : ℕ) : Bool :=
  natSeq (s.gfn g) fun j ↦ natSeq (Nat.add (s.gbase g) st) fun b ↦ natSeq (findW j b 0) fun w ↦
    andK (andK (Nat.ble (lo j w) b) (Nat.ble w (nc j)))
      (walkL (dropN (unpackN cls) (Nat.mul s.width g)) (dropB (win j w) (Nat.sub b (lo j w))) L)

theorem grpChk_spec {s : Split} {cls : List ℕ} {st L g : ℕ} (hc : Conts)
    (h : grpChk s cls st L g = true) (o : ℕ) (ho : lane L o ≠ 0) :
    cellOf (s.gfn g) (s.gbase g + st + o) = cell cls (s.width * g + (lane L o - 1)) := by
  simp only [grpChk, natSeq_eq, Nat.add_eq] at h
  revert h
  generalize findW (s.gfn g) (s.gbase g + st) 0 = w
  intro h
  obtain ⟨hg, hw⟩ := andK_true h
  obtain ⟨hl, hn⟩ := andK_true hg
  rw [Nat.ble_eq] at hl hn
  rw [nc, lenI_eq, (certR_spec _).2.2] at hn
  have hD := walkL_spec _ _ hw o ho
  rw [dropB_eq, List.getElem?_drop, win, getN_eq, (certR_spec _).1, ← led_eq] at hD
  obtain ⟨hm, hget⟩ := List.getElem?_eq_some_iff.mp hD
  have hlo : listElementOrDefault (certOf (s.gfn g)).los w 0 = lo (s.gfn g) w := by
    rw [lo, getN_eq, (certR_spec _).2.1, led_eq]
  have := cont_locs (hc _) hn hm
  rw [hlo, show lo (s.gfn g) w + (Nat.sub (s.gbase g + st) (lo (s.gfn g) w) + o) =
    s.gbase g + st + o by simp only [Nat.sub_eq]; omega] at this
  rw [cellOf, this, hget, dropN_eq, Nat.mul_eq, List.getD_eq_getElem?_getD, List.getElem?_drop,
    ← List.getD_eq_getElem?_getD, unpackN_getD]

/-- **The check of a two-level table**: the rows' groups and members within range and of one
table, each member's reads at offsets of their classes, each group's window at its classes' cells,
by the tables' first offsets `mins` and maps `maps`. -/
noncomputable def Split.chk (s : Split) (ids cls mins maps : List ℕ) : Bool :=
  andK (allK s.rows fun q k ↦ andK (andK (Nat.blt (s.mem q) s.members) (Nat.blt (s.grp q) s.groups))
      (andK (Nat.beq (s.mtab (s.mem q)) (s.gtab (s.grp q))) k))
    (andK (allK s.members fun m k ↦ andK
        (memChk (getN mins (s.mtab m) 0) (getN maps (s.mtab m) 0) s.K (s.moffs m)
          (dropN (unpackN ids) (Nat.mul s.K m))) k)
      (allK s.groups fun g k ↦
        andK (grpChk s cls (getN mins (s.gtab g) 0) (getN maps (s.gtab g) 0) g) k))

theorem Split.chk_spec {s : Split} {ids cls mins maps : List ℕ} (hc : Conts)
    (h : s.chk ids cls mins maps = true) : s.site.Ok (s.cells ids cls) := by
  obtain ⟨hr, h'⟩ := andK_true h
  obtain ⟨hm, hg⟩ := andK_true h'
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
      grpChk s cls (getN mins (s.gtab g) 0) (getN maps (s.gtab g) 0) g = true)
    (fun _ _ ht ↦ andK_true ht) hg
  intro q hq k hk
  obtain ⟨hmq, hgq, ht⟩ := hR q hq
  obtain ⟨hs, hl⟩ := memChk_spec _ _ _ (hM _ hmq) k hk
  have e : (dropN (unpackN ids) (Nat.mul s.K (s.mem q))).getD k 0 =
      cell ids (s.K * s.mem q + k) := by
    rw [dropN_eq, Nat.mul_eq, List.getD_eq_getElem?_getD, List.getElem?_drop,
      ← List.getD_eq_getElem?_getD, unpackN_getD]
  rw [e, ht] at hl
  rw [ht] at hs
  have := grpChk_spec hc (hG _ hgq) ((s.moffs (s.mem q)).getD k 0 - getN mins (s.gtab (s.grp q)) 0)
    (by omega)
  rw [hl, Nat.add_sub_cancel, Nat.add_assoc, Nat.add_sub_cancel' hs] at this
  exact this

end

end LeanVM.Guest.Sites
