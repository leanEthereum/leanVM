/-
  LeanVM.Guest.B1.Common.Layout

  Small facts of a layout's memory and region, of the runs inside a layout, of a flat body's
  dispatches, and of a loop's frames and guard.
-/

module

public import LeanVM.Guest.B1.Tables.FlatAt
public import LeanVM.Guest.B1.KeccakGkr.WinTab

/-!
# Layouts and flat bodies: small facts

* `mem_at1` to `mem_at4`: an entry of a list, by its place; `cons_len`, `list_six`, `list_ten`: a list of a known length, by its entries.
* `memL_nil`, `load_of_readsAt`, `load_of_memL`, `load_ptr_add`, `load_of_memL_add`, `regionL_nil`, `regionL_of_mem`, `regionL_within`, `regionL_right`: a layout's memory and region, entry by entry.
* `SubAt W k ys`: the words `ys` sit in `W` from the offset `k`, with its lemmas.
* `InRun L q`: the run `q` lies inside an entry of the layout `L`. A memory that holds `L` holds `q` (`InRun.reads`, from `readsAt_run`), and the cells of `q` are in `L`'s region (`InRun.region`); `memL_of_inRun` and `regionL_of_inRun` say so of a layout of runs inside one layout, `memL_of_subs` and `region_of_subs` of one of runs inside three.
* `dispIn`, `dispOk_of_dispIn`, `dispOk_of_noDisp`: the dispatches of a body that a `Bool` check reads are in range; `dispS`, `dispOk_of_dispS`: those of a body whose dispatches are computed.
* `loop_frames`, `loop_words`, `loop_guard`: a loop's frames and words, an iteration's and the rest's, and its guard at a counter, entered unless the counter is the last.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Memory
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Guest.B1.VerifySub (ptr ptr_add)

@[expose] public section

/-! ## A list's entries, by their place -/

theorem mem_at1 {α : Type} {a b : α} {l : List α} : b ∈ a :: b :: l :=
  List.mem_cons_of_mem _ List.mem_cons_self

theorem mem_at2 {α : Type} {a b c : α} {l : List α} : c ∈ a :: b :: c :: l :=
  List.mem_cons_of_mem _ mem_at1

theorem mem_at3 {α : Type} {a b c d : α} {l : List α} : d ∈ a :: b :: c :: d :: l :=
  List.mem_cons_of_mem _ mem_at2

theorem mem_at4 {α : Type} {a b c d e : α} {l : List α} : e ∈ a :: b :: c :: d :: e :: l :=
  List.mem_cons_of_mem _ mem_at3

/-! ## Lists of a known length -/

theorem cons_len {α : Type} {l : List α} {k : ℕ} (h : l.length = k + 1) :
    ∃ a l', l = a :: l' ∧ l'.length = k := by
  cases l with
  | nil => exact absurd h (Nat.succ_ne_zero k).symm
  | cons a l' => exact ⟨a, l', rfl, Nat.succ.inj h⟩

theorem list_six {α : Type} {l : List α} (h : l.length = 6) :
    ∃ a b c d e f, l = [a, b, c, d, e, f] := by
  match l, h with
  | [a, b, c, d, e, f], _ => exact ⟨a, b, c, d, e, f, rfl⟩

theorem list_ten {α : Type} {l : List α} (h : l.length = 10) :
    ∃ a b c d e f g h' i j, l = [a, b, c, d, e, f, g, h', i, j] := by
  match l, h with
  | [a, b, c, d, e, f, g, h', i, j], _ => exact ⟨a, b, c, d, e, f, g, h', i, j, rfl⟩

/-! ## A layout's memory and region -/

theorem memL_nil {rd : Reader} : MemL rd [] := fun _ h ↦ absurd h List.not_mem_nil

theorem regionL_nil {i : ℕ} : ¬ RegionL [] i := fun ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil

/-- A word of a run the memory holds, loaded. -/
theorem load_of_readsAt {rd : Reader} {p : E} {xs : List E} (h : ReadsAt rd p xs) {k : ℕ}
    (hk : k < xs.length) : LoadHolds rd p k (xs.getD k 0) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  exact h k hk

/-- A word of a layout's entry, read at its pointer. -/
theorem load_of_memL {rd : Reader} {L : Layout} (h : MemL rd L) {b : ℕ} {ws : List E}
    (hq : (b, ws) ∈ L) {k : ℕ} (hk : k < ws.length) {v : E} (hv : ws.getD k 0 = v) :
    LoadHolds rd (ptr b) k v := by
  subst hv
  exact load_of_readsAt (h _ hq) hk

/-- A load through the pointer `j` cells on is the load `j` offsets on. -/
theorem load_ptr_add {rd : Reader} {b j k : ℕ} {w : E} :
    LoadHolds rd (ptr (b + j)) k w ↔ LoadHolds rd (ptr b) (j + k) w := by
  rw [ptr_add, loadHolds_mul_gen_pow]

/-- A word of a layout's entry `j` cells past a pointer, read at the pointer. -/
theorem load_of_memL_add {rd : Reader} {L : Layout} (h : MemL rd L) {b j : ℕ} {ws : List E}
    (hq : (b + j, ws) ∈ L) {k : ℕ} (hk : k < ws.length) {v : E} (hv : ws.getD k 0 = v) :
    LoadHolds rd (ptr b) (j + k) v :=
  load_ptr_add.mp (load_of_memL h hq hk hv)

/-- A cell of a layout's entry is in its region. -/
theorem regionL_of_mem {L : Layout} {b : ℕ} {ws : List E} (h : (b, ws) ∈ L) {i : ℕ} (h1 : b ≤ i)
    (h2 : i < b + ws.length) : RegionL L i :=
  ⟨(b, ws), h, h1, h2⟩

/-- A cell of a run within a layout's entry is in the layout's region. -/
theorem regionL_within {L : Layout} {b : ℕ} {xs : List E} (hq : (b, xs) ∈ L) {b' len i : ℕ}
    (h1 : b ≤ b') (h2 : b' + len ≤ b + xs.length) (hi1 : b' ≤ i) (hi2 : i < b' + len) :
    RegionL L i :=
  ⟨(b, xs), hq, by dsimp only; omega, by dsimp only; omega⟩

theorem regionL_right {L L' : Layout} {i : ℕ} (h : RegionL L' i) : RegionL (L ++ L') i :=
  let ⟨q, hq, h⟩ := h
  ⟨q, List.mem_append_right _ hq, h⟩

/-! ## Slices of a list -/

/-- The words `ys` sit in `W` from the offset `k` (the form `readsAt_run` takes). -/
abbrev SubAt (W : List E) (k : ℕ) (ys : List E) : Prop :=
  ∀ j (hj : j < ys.length), W[k + j]? = some ys[j]

section Slices

variable {W xs ys zs : List E} {k j : ℕ} {y : E}

theorem subAt_nil (W : List E) (k : ℕ) : SubAt W k [] :=
  fun _ hj ↦ absurd hj (Nat.not_lt_zero _)

theorem subAt_self (W : List E) : SubAt W 0 W := fun j hj ↦ by
  rw [Nat.zero_add, List.getElem?_eq_getElem hj]

/-- A slice's cells are inside the list. -/
theorem SubAt.lt_length (h : SubAt W k ys) (hj : j < ys.length) : k + j < W.length :=
  (List.getElem?_eq_some_iff.mp (h j hj)).1

/-- A slice's cell, by the cell of its words. -/
theorem SubAt.get (h : SubAt W k ys) (hy : ys[j]? = some y) : W[k + j]? = some y := by
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hy
  exact h j hj

/-- **A slice is its first cell and the slice after it.** -/
theorem subAt_cons : SubAt W k (y :: ys) ↔ W[k]? = some y ∧ SubAt W (k + 1) ys := by
  constructor
  · intro h
    refine ⟨h 0 (Nat.zero_lt_succ _), fun j hj ↦ ?_⟩
    have := h (j + 1) (Nat.succ_lt_succ hj)
    rw [Nat.add_assoc, Nat.add_comm 1 j]
    exact this
  · rintro ⟨h0, h1⟩ j hj
    rcases j with _ | j
    · exact h0
    · have := h1 j (Nat.lt_of_succ_lt_succ hj)
      rw [Nat.add_assoc, Nat.add_comm 1 j] at this
      exact this

theorem subAt_singleton : SubAt W k [y] ↔ W[k]? = some y :=
  subAt_cons.trans (and_iff_left (subAt_nil _ _))

/-- The first words of a slice. -/
theorem subAt_left (h : SubAt W k (xs ++ ys)) : SubAt W k xs := fun j hj ↦ by
  have := h j (by rw [List.length_append]; omega)
  rwa [List.getElem_append_left hj] at this

/-- The words of a slice after its first ones. -/
theorem subAt_right (h : SubAt W k (xs ++ ys)) : SubAt W (k + xs.length) ys := fun j hj ↦ by
  have := h (xs.length + j) (by rw [List.length_append]; omega)
  rw [List.getElem_append_right (Nat.le_add_right _ _)] at this
  simp only [Nat.add_sub_cancel_left] at this
  rwa [Nat.add_assoc]

/-- The words after a prefix. -/
theorem subAt_append_right (xs ys : List E) : SubAt (xs ++ ys) xs.length ys := fun j hj ↦ by
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem?_eq_getElem hj]

/-- Words appended after a list keep its slices. -/
theorem SubAt.append_right (h : SubAt W k ys) (Z : List E) : SubAt (W ++ Z) k ys :=
  fun j hj ↦ by
    rw [List.getElem?_append_left (h.lt_length hj)]
    exact h j hj

/-- Words put before a list move its slices by their count. -/
theorem SubAt.append_left (h : SubAt W k ys) (X : List E) :
    SubAt (X ++ W) (X.length + k) ys := fun j hj ↦ by
  rw [List.getElem?_append_right (by omega), show X.length + k + j - X.length = k + j by omega]
  exact h j hj

/-- A slice of a slice. -/
theorem SubAt.trans (h1 : SubAt W k ys) (h2 : SubAt ys j zs) : SubAt W (k + j) zs :=
  fun t ht ↦ by
    have hlt := h2.lt_length ht
    have e2 := h2 t ht
    rw [List.getElem?_eq_getElem hlt] at e2
    rw [Nat.add_assoc, h1 (j + t) hlt]
    exact e2

theorem SubAt.drop (h : SubAt W k ys) (m : ℕ) : SubAt W (k + m) (ys.drop m) := fun j hj ↦ by
  have hj' : m + j < ys.length := by
    rw [List.length_drop] at hj
    omega
  rw [List.getElem_drop, Nat.add_assoc]
  exact h (m + j) hj'

/-- The words from an offset on. -/
theorem subAt_drop (W : List E) (k : ℕ) : SubAt W k (W.drop k) := by
  have := (subAt_self W).drop k
  rwa [Nat.zero_add] at this

/-- A prefix of the words from an offset is a slice. -/
theorem subAt_of_prefix (h : ys <+: W.drop k) : SubAt W k ys := fun j hj ↦ by
  obtain ⟨t, ht⟩ := h
  have e : (W.drop k)[j]? = some ys[j] := by
    rw [← ht, List.getElem?_append_left hj, List.getElem?_eq_getElem hj]
  rwa [List.getElem?_drop] at e

/-- A slice under a map. -/
theorem subAt_map (h : SubAt W k ys) (f : E → E) : SubAt (W.map f) k (ys.map f) := fun j hj ↦ by
  rw [List.getElem?_map, h j (by simpa using hj), List.getElem_map]
  rfl

end Slices

/-! ## Runs inside a layout -/

/-- **A memory that holds a run holds the runs inside it**: the words `ys` from the offset `k`. -/
theorem readsAt_run {rd : Reader} {a k : ℕ} {xs ys : List E} (h : ReadsAt rd (ptr a) xs)
    (hy : ∀ j (hj : j < ys.length), xs[k + j]? = some ys[j]) : ReadsAt rd (ptr (a + k)) ys := by
  intro j hj
  obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.mp (hy j hj)
  have hx := h (k + j) hlt
  rw [he] at hx
  rw [ptr_add]
  exact (loadHolds_mul_gen_pow rd _ _ _ _).mpr hx

/-- **A run inside an entry of a layout**: the words `q.2` from the address `q.1`. -/
def InRun (L : Layout) (q : ℕ × List E) : Prop :=
  ∃ b ys k, (b, ys) ∈ L ∧ q.1 = b + k ∧ ∀ j (hj : j < q.2.length), ys[k + j]? = some q.2[j]

/-- An entry is a run inside itself. -/
theorem InRun.self {L : Layout} {q : ℕ × List E} (h : q ∈ L) : InRun L q := by
  obtain ⟨a, xs⟩ := q
  exact ⟨a, xs, 0, h, rfl, fun j hj ↦ by
    rw [Nat.zero_add]
    exact List.getElem?_eq_getElem hj⟩

/-- A memory that holds a layout holds the runs inside it. -/
theorem InRun.reads {rd : Reader} {L : Layout} {q : ℕ × List E} (h : InRun L q)
    (hm : MemL rd L) : ReadsAt rd (ptr q.1) q.2 := by
  obtain ⟨b, ys, k, hb, hq, hy⟩ := h
  obtain ⟨a, xs⟩ := q
  obtain rfl : a = b + k := hq
  exact readsAt_run (VerifySub.memL_entry hm hb) hy

/-- A cell of a run inside a layout is in the layout's region. -/
theorem InRun.region {L : Layout} {q : ℕ × List E} (h : InRun L q) {i : ℕ} (h1 : q.1 ≤ i)
    (h2 : i < q.1 + q.2.length) : RegionL L i := by
  obtain ⟨b, ys, k, hb, hq, hy⟩ := h
  have hlen : k + (i - q.1) < ys.length :=
    (List.getElem?_eq_some_iff.mp (hy (i - q.1) (by omega))).1
  exact ⟨_, hb, by show b ≤ i; omega, by show i < b + ys.length; omega⟩

/-- A run inside a layout is inside a larger one. -/
theorem InRun.mono {L L' : Layout} {q : ℕ × List E} (h : InRun L q) (hs : ∀ x ∈ L, x ∈ L') :
    InRun L' q :=
  let ⟨b, ys, k, hb, hq, hy⟩ := h
  ⟨b, ys, k, hs _ hb, hq, hy⟩

/-- A slice of a run inside a layout is a run inside it. -/
theorem InRun.sub {L : Layout} {e k : ℕ} {ws ws' : List E} (h : InRun L (e, ws))
    (hs : SubAt ws k ws') : InRun L (e + k, ws') := by
  obtain ⟨b, ys, k0, hb, he, hy⟩ := h
  have he' : e = b + k0 := he
  exact ⟨b, ys, k0 + k, hb, by show e + k = b + (k0 + k); omega, SubAt.trans hy hs⟩

/-- A slice of an entry is a run inside the layout, at its address. -/
theorem inRun_at {L : Layout} {b a k : ℕ} {W ys : List E} (hb : (b, W) ∈ L) (hs : SubAt W k ys)
    (ha : a = b + k) : InRun L (a, ys) :=
  ⟨b, W, k, hb, ha, hs⟩

/-- A memory that holds a layout holds a layout of runs inside it. -/
theorem memL_of_inRun {rd : Reader} {L L' : Layout} (hM : MemL rd L) (h : ∀ q ∈ L', InRun L q) :
    MemL rd L' := fun q hq ↦ (h q hq).reads hM

/-- The region of a layout of runs inside a layout is in its region. -/
theorem regionL_of_inRun {L L' : Layout} (h : ∀ q ∈ L', InRun L q) {i : ℕ} (hi : RegionL L' i) :
    RegionL L i := by
  obtain ⟨q, hq, h1, h2⟩ := hi
  exact (h q hq).region h1 h2

/-- A memory that holds three layouts holds a layout of runs inside them. -/
theorem memL_of_subs {rd : Reader} {Lk A B C : Layout}
    (h : ∀ q ∈ Lk, InRun A q ∨ InRun B q ∨ InRun C q) (hA : MemL rd A) (hB : MemL rd B)
    (hC : MemL rd C) : MemL rd Lk :=
  fun q hq ↦ (h q hq).elim (·.reads hA) fun h' ↦ h'.elim (·.reads hB) (·.reads hC)

/-- The region of a layout of runs inside three layouts is in theirs. -/
theorem region_of_subs {Lk A B C : Layout}
    (h : ∀ q ∈ Lk, InRun A q ∨ InRun B q ∨ InRun C q) {i : ℕ} (hi : RegionL Lk i) :
    RegionL A i ∨ RegionL B i ∨ RegionL C i := by
  obtain ⟨q, hq, h1, h2⟩ := hi
  rcases h q hq with h' | h' | h'
  · exact Or.inl (h'.region h1 h2)
  · exact Or.inr (Or.inl (h'.region h1 h2))
  · exact Or.inr (Or.inr (h'.region h1 h2))

/-! ## A flat body's dispatches -/

/-- A statement whose dispatch, if it is one, is on a value of `l`, with at least that value's
count of callees. A statement that is no dispatch is one of `dispIn []`. -/
def dispIn (l : List (V × ℕ)) : Stmt → Bool
  | .dispatch x fs _ _ => l.any fun p ↦ decide (p.1 = x) && decide (p.2 ≤ fs.length)
  | _ => true

/-- **A body's dispatches are in range** when each is on a value that is `g^j`, `j` below the
value's count. -/
theorem dispOk_of_dispIn {σ : Val} {l : List (V × ℕ)}
    (hl : ∀ p ∈ l, ∃ j < p.2, j < 2 ^ 64 - 1 ∧ σ p.1 = gen ^ j) {ss : List Stmt}
    (h : ss.all (dispIn l) = true) : ∀ s ∈ ss, DispOk σ s := by
  intro s hs
  have h' := List.all_eq_true.mp h s hs
  cases s with
  | dispatch x fs a r =>
    simp only [dispIn, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h'
    obtain ⟨p, hp, rfl, hlen⟩ := h'
    obtain ⟨j, hj, h64, hx⟩ := hl p hp
    exact ⟨j, Nat.lt_of_lt_of_le hj hlen, h64, by rw [hx, gen_pow_eq_ofK]⟩
  | _ => trivial

/-- A body without a dispatch asks nothing of a valuation's selectors. -/
theorem dispOk_of_noDisp {σ : Val} {ss : List Stmt} (h : ss.all (dispIn []) = true) :
    ∀ s ∈ ss, DispOk σ s :=
  dispOk_of_dispIn (fun _ hp ↦ absurd hp List.not_mem_nil) h

/-- A dispatch's selector and callees. -/
def dispS : Stmt → Option (V × List FnId)
  | .dispatch x fs _ _ => some (x, fs)
  | _ => none

/-- **A body's dispatches are in range** when each one's selector is the address word of one of
its callees' places. -/
theorem dispOk_of_dispS {σ : Val} {l : List Stmt}
    (h : ∀ q ∈ l.filterMap dispS, ∃ j < q.2.length, j < 2 ^ 64 - 1 ∧
      σ q.1 = ofK (addressOfIndex j)) : ∀ s ∈ l, DispOk σ s := by
  intro s hs
  cases s with
  | dispatch x fs a r => exact h (x, fs) (List.mem_filterMap.mpr ⟨_, hs, rfl⟩)
  | _ => trivial

/-! ## A loop's frames and guard -/

/-- **A loop's frames**, `c + 1` iterations of `F` words and the tail's `T`: this iteration's and,
unless it is the last, the rest's (the bound of `loop_stepDemK`). -/
theorem loop_frames (F T : ℕ) {c : ℕ} {more : Bool} (h : more = false → c = 0) :
    (c + 1) * F + T = F + if more then c * F + T else T := by
  cases more
  · simp [h rfl]
  · rw [ite_eq_left rfl, Nat.succ_mul]
    omega

/-- **A loop's words**: an iteration's frame `F` and its callees' `y ≤ a`, then the rest's `x`, at
most `r` when entered and the tail's `T` when not, are within `F + a + r` where `r` is `T` at the
last iteration (the bounds of `loop_stepDemK`). -/
theorem loop_words {F a r T x y : ℕ} {more : Bool} (h1 : more = true → x ≤ r)
    (h2 : more = false → x = T) (hr : more = false → r = T) (hy : y ≤ a) :
    F + y + x ≤ F + a + r := by
  cases more
  · rw [h2 rfl, hr rfl]
    omega
  · have := h1 rfl
    omega

/-- **A loop's guard** at the counter `g^i`, its end `g^m`: the next iteration is entered unless
it would be iteration `m`. -/
theorem loop_guard {i m : ℕ} (hm : m < 2 ^ 64 - 1) (hi : i < m) :
    gen ^ i * gen + gen ^ m ≠ 0 ↔ i + 1 < m := by
  rw [Ne, gen_pow_add_eq_zero_iff]
  exact ⟨fun h ↦ by by_contra hc; exact h (by rw [show m = i + 1 by omega]),
    fun h e ↦ by have := gen_pow_inj hm (by omega) e; omega⟩

end
end LeanVM.Guest.B1
