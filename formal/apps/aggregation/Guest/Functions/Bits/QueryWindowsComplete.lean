/-
  Guest.Functions.Bits.QueryWindowsComplete

  `decode_query_windows` is complete: on the honest run's values, every atom of its template holds.
-/

module

public import Guest.Functions.Bits.QueryWindowsHonest
import Guest.ValRef
import Guest.LitRef
import Guest.Data.ValNames.decode_query_windows__L
import Guest.Value.FieldBits
public import Spec.Isa.Execute
import Guest.Value.Bits
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# `decode_query_windows`, complete (`guests/lean_ethereum.py`)

**The honest valuation** is built block by block along the template `qwBody d cd`, each block
appending the words of the values it defines (`QwStab l P`: `P` holds of every valuation extending
the words `l`, so later blocks keep it): the window cells hold `g^`(the window's bits)
(`qwRunW`), a range check's helper `g^(2^w - 1 - n)` and the two words it reads below `2^8`, a
table read the pattern `n` (`WinTabs`), a split window's two runs `g^(n mod 2^a)`, `g^(n / 2^a)`,
the sums as the soundness proof computes them (`qwLoT`, `qwHiT`), each position's store
`qwPosOf d w j`, its window pointer `run·g^(j·qwN)`.

`qwAK rd Q σ ss`: every atom of the block holds, and is one of the kinds a placed proof needs
(`QwEnv.Ok`): a load through `queries` at a position `j < 128 / d` or at its pointer `qWins + j`,
or through `tabs·g^e`, `e < 256`; a `frameAddr` of a run from a cell of `wins`, at the run's
address shifted to it; no `HeapBuf`.

**`qw_holds`** (generic in the shape, `QwShape`): on a reader defined below `2^8` (the range
checks), holding the window table at `tabs`, the honest windows at `run` (where it holds a word,
`FrameRun`), and in the records at `queries` the positions and the pointers `run·g^(j·qwN)`, some
valuation takes the parameters to `[w, queries, tabs]` and makes the body hold, returning `[]`
(`decode_query_windows_complete_SpecP`).
-/

namespace LeanVM.Guest.Functions

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value Common.Parameters
open Common.KeccakHash Iop Common.Parameters

@[expose] public section

/-! ## Stable facts -/

/-- `P` holds of every valuation extending the words `l`. -/
def QwStab (l : List E) (P : Val → Prop) : Prop := ∀ t, P (Val.ofArgs (l ++ t))

theorem QwStab.ext {l : List E} {P : Val → Prop} (h : QwStab l P) (m : List E) : QwStab (l ++ m) P :=
  fun t ↦ by rw [List.append_assoc]; exact h (m ++ t)

theorem QwStab.and {l : List E} {P R : Val → Prop} (h : QwStab l P) (h' : QwStab l R) :
    QwStab l fun σ ↦ P σ ∧ R σ := fun t ↦ ⟨h t, h' t⟩

theorem QwStab.mono {l : List E} {P R : Val → Prop} (h : QwStab l P) (hPR : ∀ σ, P σ → R σ) :
    QwStab l R := fun t ↦ hPR _ (h t)

/-- The words a block appends, at their values. -/
theorem qwOaN {l m t : List E} {k N : ℕ} (hl : l.length = k) (hm : m.length = N) {i : ℕ}
    (h1 : k ≤ i) (h2 : i < k + N) : Val.ofArgs (l ++ m ++ t) (.n i) = m.getD (i - k) 0 := by
  rw [ofArgs_n, List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
    List.getElem?_append_left (by omega), hl, ← List.getD_eq_getElem?_getD]

/-- **Some words extend `l` to `k'` values, making `P` stable.** -/
def QwExt (l : List E) (k' : ℕ) (P : Val → Prop) : Prop := ∃ m, (l ++ m).length = k' ∧ QwStab (l ++ m) P

theorem QwExt.mono {l : List E} {k' : ℕ} {P R : Val → Prop} (h : QwExt l k' P) (hPR : ∀ σ, P σ → R σ) :
    QwExt l k' R :=
  let ⟨m, hm, hs⟩ := h
  ⟨m, hm, hs.mono hPR⟩

/-- **Blocks in sequence**: the next block runs on what the first appended. -/
theorem QwExt.bind {l : List E} {k1 k2 : ℕ} {P1 P2 : Val → Prop} (h1 : QwExt l k1 P1)
    (h2 : ∀ m, (l ++ m).length = k1 → QwStab (l ++ m) P1 → QwExt (l ++ m) k2 P2) :
    QwExt l k2 fun σ ↦ P1 σ ∧ P2 σ := by
  obtain ⟨m1, hl1, hs1⟩ := h1
  obtain ⟨m2, hl2, hs2⟩ := h2 m1 hl1 hs1
  refine ⟨m1 ++ m2, by rw [← List.append_assoc, hl2], fun t ↦ ⟨?_, ?_⟩⟩
  · have := hs1 (m2 ++ t)
    simp only [List.append_assoc] at this ⊢
    exact this
  · have := hs2 t
    simp only [List.append_assoc] at this ⊢
    exact this

theorem QwExt.nil {l : List E} {k : ℕ} {P : Val → Prop} (hl : l.length = k) (h : QwStab l P) :
    QwExt l k P := ⟨[], by simp [hl], by simpa using h⟩

/-! ## The atoms' kinds -/

/-- What a placed proof needs of the values. -/
structure QwEnv where
  queries : E
  tabs : E
  run : E
  np : ℕ
  word : E
  cells : List V

/-- **An atom of a kind a placed proof covers**: its loads through `queries` at a position below
`np` or at its window pointer, or through `tabs·g^e`, `e < 256`; its `frameAddr`s of runs from a
cell `y` of the `wins` run `cells`, at `run` shifted to it; its hints windows of the word into frame
cells, holding the executor's windows of `word` (`Hint.Exact`); no `HeapBuf`. -/
def QwEnv.Ok (Q : QwEnv) (σ : Val) : Atom → Prop
  | .load _ q off => (σ q = Q.queries ∧ off < Q.np) ∨ (σ q = Q.queries ∧ ∃ j < Q.np, off = qWins + j) ∨
      ∃ e < 256, σ q = Q.tabs * gen ^ e ∧ off = 0
  | .frameAddr q run => ∃ y < lit% qwCap, run.head? = Q.cells[y]? ∧ σ q = Q.run * gen ^ y
  | .hint (.windowsExp v start width count (.stack ds)) => v = .n (valf% «decode_query_windows» "squeezed_word") ∧
      ds.map σ = (List.range count).map fun i ↦
        ofK (g ^ ((LeanVM.Prover.Exec.wordNat Q.word >>> (start + i * width)) % 2 ^ width))
  | .hint _ => False
  | _ => True

/-- Every atom of the block holds and is of a covered kind. -/
def qwAK (rd : Reader) (Q : QwEnv) (σ : Val) (ss : List Stmt) : Prop :=
  ∀ a, Stmt.atom a ∈ ss → a.Holds rd σ ∧ Q.Ok σ a

theorem qwAK_append {rd : Reader} {Q : QwEnv} {σ : Val} {xs ys : List Stmt} :
    qwAK rd Q σ (xs ++ ys) ↔ qwAK rd Q σ xs ∧ qwAK rd Q σ ys := by
  simp only [qwAK, List.mem_append]
  exact ⟨fun h ↦ ⟨fun a ha ↦ h a (Or.inl ha), fun a ha ↦ h a (Or.inr ha)⟩,
    fun h a ha ↦ ha.elim (h.1 a) (h.2 a)⟩

theorem qwAK_cons {rd : Reader} {Q : QwEnv} {σ : Val} {a : Atom} {ss : List Stmt} :
    qwAK rd Q σ (.atom a :: ss) ↔ (a.Holds rd σ ∧ Q.Ok σ a) ∧ qwAK rd Q σ ss := by
  simp only [qwAK, List.mem_cons, Stmt.atom.injEq]
  exact ⟨fun h ↦ ⟨h a (Or.inl rfl), fun b hb ↦ h b (Or.inr hb)⟩,
    fun h b hb ↦ hb.elim (fun e ↦ e ▸ h.1) (h.2 b)⟩

theorem qwAK_nil {rd : Reader} {Q : QwEnv} {σ : Val} : qwAK rd Q σ [] ↔ True := by simp [qwAK]

theorem qwAK.ah {rd : Reader} {Q : QwEnv} {σ : Val} {ss : List Stmt} (h : qwAK rd Q σ ss) :
    qwAH rd σ ss := fun a ha ↦ (h a ha).1

theorem QwExt.and_stab {l : List E} {k : ℕ} {P R : Val → Prop} (h : QwExt l k P) (h' : QwStab l R) :
    QwExt l k fun σ ↦ P σ ∧ R σ :=
  let ⟨m, hm, hs⟩ := h
  ⟨m, hm, hs.and (h'.ext m)⟩

/-! ## Squares, scaling, sums -/

theorem qwSquares_complete {rd : Reader} {Q : QwEnv} : ∀ (a : ℕ) {l : List E} {k : ℕ},
    l.length = k → ∀ {x : V} {X : E}, QwStab l (fun σ ↦ σ x = X) →
      QwExt l (k + a) fun σ ↦ qwAK rd Q σ (qwSquares x a k).1 ∧ σ (qwSquares x a k).2 = X ^ (2 ^ a)
  | 0, l, k, hl, x, X, h => QwExt.nil (by simpa using hl) (h.mono fun σ hx ↦ by
      simp only [qwSquares, qwAK_nil, true_and, pow_zero, pow_one]; exact hx)
  | a + 1, l, k, hl, x, X, h => by
    have h1 : QwExt l (k + 1) fun σ ↦ qwAK rd Q σ [.atom (.mul (.n k) x x)] ∧ σ (.n k) = X * X := by
      refine ⟨[X * X], by simp [hl], fun t ↦ ?_⟩
      have hx := h ([X * X] ++ t)
      rw [← List.append_assoc] at hx
      have e : Val.ofArgs (l ++ [X * X] ++ t) (.n k) = X * X := by
        rw [qwOaN hl (m := [X * X]) (N := 1) rfl le_rfl (by omega)]; simp
      simp only [qwAK_cons, qwAK_nil, Atom.Holds, QwEnv.Ok, e, hx]
      simp
    have h2 := h1.bind fun m hm hs ↦
      qwSquares_complete (rd := rd) (Q := Q) a hm (x := .n k) (X := X * X) (hs.mono fun σ h ↦ h.2)
    rw [show k + (a + 1) = k + 1 + a by omega]
    refine h2.mono fun σ ⟨⟨ha, _⟩, hr, hv⟩ ↦ ?_
    simp only [qwSquares, qwAK_cons]
    refine ⟨⟨(qwAK_cons.mp ha).1, hr⟩, ?_⟩
    rw [hv, ← sq, ← pow_mul, ← pow_succ']

theorem qwScale_complete {rd : Reader} {Q : QwEnv} {l : List E} {k : ℕ} (hl : l.length = k)
    {x : V} {X : E} (c : ℕ) (h : QwStab l fun σ ↦ σ x = X) :
    QwExt l (qwScale x c k).2.1 fun σ ↦
      qwAK rd Q σ (qwScale x c k).1 ∧ σ (qwScale x c k).2.2 = X * cbWord c := by
  by_cases hc : c = 0
  · subst hc
    exact QwExt.nil (by simp [qwScale, hl]) (h.mono fun σ hx ↦ by
      simp [qwScale, qwAK_nil, hx, cbWord_zero'])
  · refine ⟨[cbWord c, X * cbWord c], by simp [qwScale, hc, hl], fun t ↦ ?_⟩
    have hx := h ([cbWord c, X * cbWord c] ++ t)
    rw [← List.append_assoc] at hx
    have hm : [cbWord c, X * cbWord c].length = 2 := rfl
    simp only [qwScale, hc, ↓reduceIte, qwAK_cons, qwAK_nil, Atom.Holds, QwEnv.Ok, and_true]
    simp (disch := omega) only [qwOaN hl hm, Nat.add_sub_cancel_left, Nat.sub_self,
      List.getD_cons_zero, List.getD_cons_succ]
    rw [hx]
    simp

theorem qwAcc_complete {rd : Reader} {Q : QwEnv} {l : List E} {k : ℕ} (hl : l.length = k)
    {acc : Option V} {tv : V} {A T : E} (h : QwStab l fun σ ↦ qwOpt σ acc = A ∧ σ tv = T) :
    QwExt l (qwAcc acc tv k).2.1 fun σ ↦
      qwAK rd Q σ (qwAcc acc tv k).1 ∧ qwOpt σ (qwAcc acc tv k).2.2 = A + T := by
  cases acc with
  | none =>
    exact QwExt.nil (by simp [qwAcc, hl]) (h.mono fun σ ⟨ha, ht⟩ ↦ by
      simp only [qwAcc, qwAK_nil, true_and, qwOpt] at ha ⊢
      rw [← ha, ht, zero_add])
  | some a =>
    refine ⟨[A + T], by simp [qwAcc, hl], fun t ↦ ?_⟩
    obtain ⟨ha, ht⟩ := h ([A + T] ++ t)
    rw [← List.append_assoc] at ha ht
    have e : Val.ofArgs (l ++ [A + T] ++ t) (.n k) = A + T := by
      rw [qwOaN hl (m := [A + T]) (N := 1) rfl le_rfl (by omega)]; simp
    simp only [qwOpt] at ha
    simp only [qwAcc, qwAK_cons, qwAK_nil, Atom.Holds, QwEnv.Ok, qwOpt, e, ha, ht]
    simp

/-! ## Reads below `2^8` -/

/-- The word at `g^e`, or `0`. -/
noncomputable def qwRd (rd : Reader) (e : ℕ) : E := (rd (Common.Parameters.addressOfIndex e)).getD 0

theorem qw_limb_gen_pow (e : ℕ) : (gen ^ e).limb 0 = Common.Parameters.addressOfIndex e := by
  rw [gen_pow_eq_ofK, limb_ofK]; rfl

theorem qw_lh {rd : Reader} (hlow : ∀ i < 256, (rd (Common.Parameters.addressOfIndex i)).isSome) {e : ℕ}
    (he : e < 256) : LoadHolds rd (gen ^ e) 0 (qwRd rd e) := by
  refine ⟨gen_pow_isInK e, ?_⟩
  have h0 : Common.Parameters.addressOfIndex 0 = 1 := by simp [Common.Parameters.addressOfIndex]
  rw [qw_limb_gen_pow, h0, mul_one, qwRd]
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hlow e he)
  rw [hv]; rfl

theorem qw_gen_pow_bound {w n : ℕ} (hw : w ≤ 11) (hn : n < 2 ^ w) :
    qwBound w = gen ^ n * gen ^ (2 ^ w - 1 - n) := by
  rw [qwBound_eq hw, ← pow_add, gen_pow_eq_ofK]
  congr 2; omega

/-- A window of `W` hinted as `g^n`, `n` its bits from `start`: the executor's window. -/
theorem qw_win_words {W : E} {start w n : ℕ} (h : n = (eToNat W >>> start) % 2 ^ w) :
    [gen ^ n] = (List.range 1).map fun i ↦
      ofK (g ^ ((LeanVM.Prover.Exec.wordNat W >>> (start + i * w)) % 2 ^ w)) := by
  subst h
  simp only [List.range_one, List.map_cons, List.map_nil, Nat.zero_mul, Nat.add_zero, gen_pow_eq_ofK]
  rfl

theorem qw_split_lo {X s w a : ℕ} (ha : a ≤ w) : (X >>> s) % 2 ^ w % 2 ^ a = (X >>> s) % 2 ^ a :=
  Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 ha)

theorem qw_split_hi {X s w a : ℕ} (ha : a ≤ w) :
    (X >>> s) % 2 ^ w / 2 ^ a = (X >>> (s + a)) % 2 ^ (w - a) := by
  rw [show 2 ^ w = 2 ^ a * 2 ^ (w - a) by rw [← Nat.pow_add, Nat.add_sub_cancel' ha],
    Nat.mod_mul_right_div_self, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow (X >>> s) a]

/-- **Window `i` of position `j`'s honest value is the word's bits** at the window's place. -/
theorem qwVal_posOf {d cd : ℕ} (hs : QwShape d cd) (w : E) {j i : ℕ} (hi : i < qwN d cd) :
    qwVal d cd (qwPosOf d w j) i = (eToNat w >>> (j * d + (qwWin d cd i).1)) % 2 ^ (qwWin d cd i).2 := by
  obtain ⟨-, -, -, hd⟩ := hs.2.2.2.2.2.1 i hi
  have hp : 2 ^ d = 2 ^ (qwWin d cd i).1 * 2 ^ (d - (qwWin d cd i).1) := by
    rw [← Nat.pow_add]; congr 1; omega
  rw [qwVal, qwPosOf, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow, hp, Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, ← Nat.pow_add,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))]

section reads

variable {rd : Reader} {Q : QwEnv} (hT : WinTabs rd Q.tabs)
  (hlow : ∀ i < 256, (rd (Common.Parameters.addressOfIndex i)).isSome)
include hT hlow

omit hlow in
theorem qw_tabs {n : ℕ} (hn : n < 256) : LoadHolds rd (Q.tabs * gen ^ n) 0 (eOfNat n) :=
  (loadHolds_mul_gen_pow rd Q.tabs n 0 _).mpr (hT n (lt_of_lt_of_le hn (by decide)))

/-! ## A window read -/

theorem qwRead_complete {l : List E} {k : ℕ} (hl : l.length = k) {c : V} {start w n : ℕ}
    (hw : w ≤ 8) (hn : n < 2 ^ w) (hnW : n = (eToNat Q.word >>> start) % 2 ^ w) (hpre : QwStab l fun σ ↦ σ c = gen ^ n ∧ σ (.n (valf% «decode_query_windows» "tabs")) = Q.tabs) :
    QwExt l (qwRead c start w k).2.1 fun σ ↦
      qwAK rd Q σ (qwRead c start w k).1 ∧ σ (qwRead c start w k).2.2 = eOfNat n := by
  have h2w : 2 ^ w ≤ 256 := le_trans (Nat.pow_le_pow_right (n := 2) (by decide) hw) (by decide)
  refine ⟨[qwBound w, gen ^ (2 ^ w - 1 - n), qwRd rd n, qwRd rd (2 ^ w - 1 - n), Q.tabs * gen ^ n,
    eOfNat n], by simp [qwRead, hl], fun t ↦ ?_⟩
  obtain ⟨hc, h3⟩ := hpre (_ ++ t)
  rw [← List.append_assoc] at hc h3
  have hm : List.length [qwBound w, gen ^ (2 ^ w - 1 - n), qwRd rd n, qwRd rd (2 ^ w - 1 - n),
    Q.tabs * gen ^ n, eOfNat n] = 6 := rfl
  simp only [qwRead, qwAK_cons, qwAK_nil, Atom.Holds, QwEnv.Ok, and_true, List.map_cons, List.map_nil]
  simp (disch := omega) only [qwOaN hl hm, Nat.add_sub_cancel_left, Nat.sub_self, List.getD_cons_zero,
    List.getD_cons_succ]
  rw [hc, h3]
  exact ⟨⟨⟨trivial, trivial, qw_win_words hnW⟩, trivial,
    ⟨qw_lh hlow (by omega), qw_gen_pow_bound (by omega) hn, qw_lh hlow (by omega)⟩, rfl,
    qw_tabs hT (by omega), Or.inr (Or.inr ⟨n, by omega, rfl⟩)⟩, trivial⟩

/-! ## A split window -/

/-- The split's first statements: the two runs hinted, range checked. -/
def qwSplitA (start a w k : ℕ) : List Stmt :=
  [.atom (.hint (.windowsExp (.n (valf% «decode_query_windows» "squeezed_word")) start a 1 (.stack [.n k]))),
    .atom (.hint (.windowsExp (.n (valf% «decode_query_windows» "squeezed_word")) (start + a) (w - a) 1 (.stack [.n (k + 1)]))),
    .atom (.const (.n (k + 2)) (qwBound a)),
    .atom (.rangeCheck (.n k) (.n (k + 3)) (.n (k + 4)) (.n (k + 5)) (.n (k + 2))),
    .atom (.const (.n (k + 6)) (qwBound (w - a))),
    .atom (.rangeCheck (.n (k + 1)) (.n (k + 7)) (.n (k + 8)) (.n (k + 9)) (.n (k + 6)))]

/-- The split's last statements: the join, the two table reads. -/
def qwSplitC (c : V) (a k : ℕ) (sq : V) : List Stmt :=
  [.atom (.mul c (.n k) sq), .atom (.mul (.n (k + 10 + a)) (.n (valf% «decode_query_windows» "tabs")) (.n k)),
    .atom (.load (.n (k + 11 + a)) (.n (k + 10 + a)) 0),
    .atom (.mul (.n (k + 12 + a)) (.n (valf% «decode_query_windows» "tabs")) (.n (k + 1))),
    .atom (.load (.n (k + 13 + a)) (.n (k + 12 + a)) 0)]

omit hT hlow in
theorem qwSplit_eq (c : V) (start a w k : ℕ) : qwSplit c start a w k =
    (qwSplitA start a w k ++ (qwSquares (.n (k + 1)) a (k + 10)).1 ++
      qwSplitC c a k (qwSquares (.n (k + 1)) a (k + 10)).2, k + 14 + a, .n (k + 11 + a),
      .n (k + 13 + a)) := rfl

omit hT in
theorem qwSplitA_complete {l : List E} {k : ℕ} (hl : l.length = k) {start a w n1 n2 : ℕ}
    (ha : a ≤ 8) (hwa : w - a ≤ 8) (hn1 : n1 < 2 ^ a) (hn2 : n2 < 2 ^ (w - a))
    (hn1W : n1 = (eToNat Q.word >>> start) % 2 ^ a)
    (hn2W : n2 = (eToNat Q.word >>> (start + a)) % 2 ^ (w - a)) :
    QwExt l (k + 10) fun σ ↦ qwAK rd Q σ (qwSplitA start a w k) ∧ σ (.n k) = gen ^ n1 ∧
      σ (.n (k + 1)) = gen ^ n2 := by
  have h2a : 2 ^ a ≤ 256 := le_trans (Nat.pow_le_pow_right (n := 2) (by decide) ha) (by decide)
  have h2b : 2 ^ (w - a) ≤ 256 :=
    le_trans (Nat.pow_le_pow_right (n := 2) (by decide) hwa) (by decide)
  refine ⟨[gen ^ n1, gen ^ n2, qwBound a, gen ^ (2 ^ a - 1 - n1), qwRd rd n1,
    qwRd rd (2 ^ a - 1 - n1), qwBound (w - a), gen ^ (2 ^ (w - a) - 1 - n2), qwRd rd n2,
    qwRd rd (2 ^ (w - a) - 1 - n2)], by simp [hl], fun t ↦ ?_⟩
  have hm : List.length [gen ^ n1, gen ^ n2, qwBound a, gen ^ (2 ^ a - 1 - n1), qwRd rd n1,
    qwRd rd (2 ^ a - 1 - n1), qwBound (w - a), gen ^ (2 ^ (w - a) - 1 - n2), qwRd rd n2,
    qwRd rd (2 ^ (w - a) - 1 - n2)] = 10 := rfl
  simp only [qwSplitA, qwAK_cons, qwAK_nil, Atom.Holds, QwEnv.Ok, and_true, List.map_cons, List.map_nil]
  simp (disch := omega) only [qwOaN hl hm, Nat.add_sub_cancel_left, Nat.sub_self,
    List.getD_cons_zero, List.getD_cons_succ]
  repeat' first
    | exact qw_lh hlow (by omega)
    | exact qw_gen_pow_bound (by omega) (by omega)
    | exact qw_win_words hn1W
    | exact qw_win_words hn2W
    | trivial
    | refine ⟨?_, ?_⟩

omit hlow in
theorem qwSplitC_complete {l : List E} {k a : ℕ} (hl : l.length = k + 10 + a) {c sq : V}
    {n1 n2 : ℕ} (hn1 : n1 < 256) (hn2 : n2 < 256)
    (hpre : QwStab l fun σ ↦ σ c = gen ^ n1 * (gen ^ n2) ^ 2 ^ a ∧ σ (.n k) = gen ^ n1 ∧
      σ (.n (k + 1)) = gen ^ n2 ∧ σ sq = (gen ^ n2) ^ 2 ^ a ∧ σ (.n (valf% «decode_query_windows» "tabs")) = Q.tabs) :
    QwExt l (k + 14 + a) fun σ ↦ qwAK rd Q σ (qwSplitC c a k sq) ∧
      σ (.n (k + 11 + a)) = eOfNat n1 ∧ σ (.n (k + 13 + a)) = eOfNat n2 := by
  refine ⟨[Q.tabs * gen ^ n1, eOfNat n1, Q.tabs * gen ^ n2, eOfNat n2], by simp [hl]; omega,
    fun t ↦ ?_⟩
  obtain ⟨hc, hk, hk1, hsq, h3⟩ := hpre ([Q.tabs * gen ^ n1, eOfNat n1, Q.tabs * gen ^ n2,
    eOfNat n2] ++ t)
  rw [← List.append_assoc] at hc hk hk1 hsq h3
  have hm : List.length [Q.tabs * gen ^ n1, eOfNat n1, Q.tabs * gen ^ n2, eOfNat n2] = 4 := rfl
  have e0 := qwOaN (t := t) hl hm (i := k + 10 + a) (by omega) (by omega)
  have e1 := qwOaN (t := t) hl hm (i := k + 11 + a) (by omega) (by omega)
  have e2 := qwOaN (t := t) hl hm (i := k + 12 + a) (by omega) (by omega)
  have e3 := qwOaN (t := t) hl hm (i := k + 13 + a) (by omega) (by omega)
  rw [show k + 10 + a - (k + 10 + a) = 0 by omega] at e0
  rw [show k + 11 + a - (k + 10 + a) = 1 by omega] at e1
  rw [show k + 12 + a - (k + 10 + a) = 2 by omega] at e2
  rw [show k + 13 + a - (k + 10 + a) = 3 by omega] at e3
  simp only [List.getD_cons_zero, List.getD_cons_succ] at e0 e1 e2 e3
  simp only [qwSplitC, qwAK_cons, qwAK_nil, Atom.Holds, QwEnv.Ok, and_true, e0, e1, e2, e3, hc, hk,
    hk1, hsq, h3]
  repeat' first
    | exact qw_tabs hT (by omega)
    | exact Or.inr (Or.inr ⟨_, by omega, rfl⟩)
    | trivial
    | refine ⟨?_, ?_⟩

theorem qwSplit_complete {l : List E} {k : ℕ} (hl : l.length = k) {c : V} {start a w n1 n2 : ℕ}
    (ha1 : 1 ≤ a) (ha : a < w) (hw : w ≤ 8) (hn1 : n1 < 2 ^ a) (hn2 : n2 < 2 ^ (w - a))
    (hn1W : n1 = (eToNat Q.word >>> start) % 2 ^ a)
    (hn2W : n2 = (eToNat Q.word >>> (start + a)) % 2 ^ (w - a))
    (hpre : QwStab l fun σ ↦ σ c = gen ^ (n1 + 2 ^ a * n2) ∧ σ (.n (valf% «decode_query_windows» "tabs")) = Q.tabs) :
    QwExt l (qwSplit c start a w k).2.1 fun σ ↦ qwAK rd Q σ (qwSplit c start a w k).1 ∧
      σ (qwSplit c start a w k).2.2.1 = eOfNat n1 ∧ σ (qwSplit c start a w k).2.2.2 = eOfNat n2 := by
  have h2a : 2 ^ a ≤ 256 :=
    le_trans (Nat.pow_le_pow_right (n := 2) (by decide) (show a ≤ 8 by omega)) (by decide)
  have h2b : 2 ^ (w - a) ≤ 256 :=
    le_trans (Nat.pow_le_pow_right (n := 2) (by decide) (show w - a ≤ 8 by omega)) (by decide)
  rw [qwSplit_eq]
  have h := (qwSplitA_complete (Q := Q) hlow hl (start := start) (w := w) (show a ≤ 8 by omega)
    (show w - a ≤ 8 by omega) hn1 hn2 hn1W hn2W).bind fun m1 hm1 hs1 ↦
    (qwSquares_complete (rd := rd) (Q := Q) a hm1 (x := .n (k + 1)) (X := gen ^ n2)
      (hs1.mono fun σ h ↦ h.2.2)).bind fun m2 hm2 hs2 ↦
      qwSplitC_complete hT (k := k) (c := c) hm2 (show n1 < 256 by omega) (show n2 < 256 by omega)
        ((((hpre.ext m1).ext m2).and ((hs1.ext m2).and hs2)).mono fun σ ⟨⟨hc, h3⟩, ⟨_, hk, hk1⟩, _, hsq⟩ ↦
          ⟨by rw [hc, pow_add, ← pow_mul, mul_comm n2], hk, hk1, hsq, h3⟩)
  exact h.mono fun σ ⟨⟨hA, _, _⟩, ⟨hB, _⟩, hC, h1, h2⟩ ↦
    ⟨qwAK_append.mpr ⟨qwAK_append.mpr ⟨hA, hB⟩, hC⟩, h1, h2⟩

/-! ## A window -/

omit hT hlow in
/-- **A window's cell**: a fresh value (`none`) takes the word it is given; a cell of the run already
holds it. -/
theorem qwCell_complete {l : List E} {k : ℕ} (hl : l.length = k) {w0 : Option ℕ} {at0 i : ℕ}
    {X : E} {P : Val → Prop}
    (hpre : QwStab l fun σ ↦ (w0.isSome = true → σ (qwCell w0 at0 i k) = X) ∧ P σ) :
    QwExt l (qwNext w0 k) fun σ ↦ σ (qwCell w0 at0 i k) = X ∧ P σ := by
  cases w0 with
  | none =>
    refine ⟨[X], by simp [qwNext, hl], fun t ↦ ⟨?_, ?_⟩⟩
    · show Val.ofArgs (l ++ [X] ++ t) (.n k) = X
      rw [qwOaN hl (m := [X]) (N := 1) rfl le_rfl (by omega)]; simp
    · have := (hpre ([X] ++ t)).2
      rwa [← List.append_assoc] at this
  | some b => exact QwExt.nil (by simp [qwNext, hl]) (hpre.mono fun σ h ↦ ⟨h.1 rfl, h.2⟩)

theorem qwWindow_complete {l : List E} {k : ℕ} (hl : l.length = k) {d cd base cut at0 : ℕ}
    {w0 : Option ℕ} {i : ℕ} {lo hi : Option V} {n : ℕ} {LO HI : E} (hw : (qwWin d cd i).2 ≤ 8)
    (hn : n < 2 ^ (qwWin d cd i).2)
    (hnW : n = (eToNat Q.word >>> (base + (qwWin d cd i).1)) % 2 ^ (qwWin d cd i).2)
    (hpre : QwStab l fun σ ↦ (w0.isSome = true → σ (qwCell w0 at0 i k) = gen ^ n) ∧
      σ (.n (valf% «decode_query_windows» "tabs")) = Q.tabs ∧ qwOpt σ lo = LO ∧ qwOpt σ hi = HI) :
    QwExt l (qwWindow d cd base cut at0 w0 i k lo hi).2.1 fun σ ↦
      (qwAK rd Q σ (qwWindow d cd base cut at0 w0 i k lo hi).1 ∧
      qwOpt σ (qwWindow d cd base cut at0 w0 i k lo hi).2.2.1 =
        LO + qwLoT (qwWin d cd i).1 (qwWin d cd i).2 cut n ∧
      qwOpt σ (qwWindow d cd base cut at0 w0 i k lo hi).2.2.2 =
        HI + qwHiT (qwWin d cd i).1 (qwWin d cd i).2 cut n) ∧ σ (qwCell w0 at0 i k) = gen ^ n := by
  refine ((qwCell_complete hl hpre).bind fun m0 hm0 hpre' ↦ ?_).mono
    fun σ ⟨⟨hc, _⟩, h⟩ ↦ ⟨h, hc⟩
  set off := (qwWin d cd i).1
  set w := (qwWin d cd i).2
  unfold qwWindow
  simp only
  by_cases h1 : off + w ≤ cut
  · rw [ite_pos' h1]
    have h := ((qwRead_complete hT hlow hm0 (c := qwCell w0 at0 i k) (start := base + off) hw hn hnW
      (hpre'.mono fun σ h ↦ ⟨h.1, h.2.1⟩)).bind fun m1 hm1 hs1 ↦
      (qwScale_complete (rd := rd) (Q := Q) hm1 off (hs1.mono fun σ h ↦ h.2)).bind fun m2 hm2 hs2 ↦
        qwAcc_complete (rd := rd) (Q := Q) hm2 (acc := lo)
          ((((hpre'.ext m1).ext m2).and hs2).mono fun σ h ↦ ⟨h.1.2.2.1, h.2.2⟩)).and_stab hpre'
    refine h.mono fun σ ⟨⟨⟨hr, _⟩, ⟨hs, _⟩, ha, hav⟩, _, _, _, hhi⟩ ↦ ⟨?_, ?_, ?_⟩
    · exact qwAK_append.mpr ⟨qwAK_append.mpr ⟨hr, hs⟩, ha⟩
    · rw [hav, qwLoT, ite_pos' h1]
    · rw [hhi, qwHiT, ite_pos' h1, add_zero]
  · rw [ite_neg' h1]
    by_cases h2 : off < cut
    · rw [ite_pos' h2]
      have hlt : n % 2 ^ (cut - off) < 2 ^ (cut - off) := Nat.mod_lt _ (by positivity)
      have hdl : n / 2 ^ (cut - off) < 2 ^ (w - (cut - off)) := by
        rw [Nat.div_lt_iff_lt_mul (by positivity), ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
        exact hn
      have h := ((qwSplit_complete hT hlow hm0 (c := qwCell w0 at0 i k) (start := base + off)
        (show 1 ≤ cut - off by omega) (show cut - off < w by omega) hw hlt hdl
        (by rw [hnW, qw_split_lo (by omega)]) (by rw [hnW, qw_split_hi (by omega)])
        (hpre'.mono fun σ h ↦ ⟨by rw [h.1, Nat.mod_add_div], h.2.1⟩)).bind fun m1 hm1 hs1 ↦
        (qwScale_complete (rd := rd) (Q := Q) hm1 off (hs1.mono fun σ h ↦ h.2.1)).bind
          fun m2 hm2 hs2 ↦
          (qwAcc_complete (rd := rd) (Q := Q) hm2 (acc := lo)
            ((((hpre'.ext m1).ext m2).and hs2).mono fun σ h ↦ ⟨h.1.2.2.1, h.2.2⟩)).bind
            fun m3 hm3 hs3 ↦
            qwAcc_complete (rd := rd) (Q := Q) hm3 (acc := hi)
              ((((hpre'.ext m1).ext m2).ext m3).and ((hs1.ext m2).ext m3) |>.mono
                fun σ h ↦ ⟨h.1.2.2.2, h.2.2.2⟩))
      refine h.mono fun σ ⟨⟨hr, _⟩, ⟨hs, _⟩, ⟨ha, hav⟩, hb, hbv⟩ ↦ ⟨?_, ?_, ?_⟩
      · exact qwAK_append.mpr ⟨qwAK_append.mpr ⟨qwAK_append.mpr ⟨hr, hs⟩, ha⟩, hb⟩
      · rw [hav, qwLoT, ite_neg' h1, ite_pos' h2]
      · rw [hbv, qwHiT, ite_neg' h1, ite_pos' h2]
    · rw [ite_neg' h2]
      have h := ((qwRead_complete hT hlow hm0 (c := qwCell w0 at0 i k) (start := base + off) hw hn hnW
        (hpre'.mono fun σ h ↦ ⟨h.1, h.2.1⟩)).bind fun m1 hm1 hs1 ↦
        (qwScale_complete (rd := rd) (Q := Q) hm1 (off - cut) (hs1.mono fun σ h ↦ h.2)).bind
          fun m2 hm2 hs2 ↦
          qwAcc_complete (rd := rd) (Q := Q) hm2 (acc := hi)
            ((((hpre'.ext m1).ext m2).and hs2).mono fun σ h ↦ ⟨h.1.2.2.2, h.2.2⟩)).and_stab hpre'
      refine h.mono fun σ ⟨⟨⟨hr, _⟩, ⟨hs, _⟩, ha, hav⟩, _, _, hlo, _⟩ ↦ ⟨?_, ?_, ?_⟩
      · exact qwAK_append.mpr ⟨qwAK_append.mpr ⟨hr, hs⟩, ha⟩
      · rw [hlo, qwLoT, ite_neg' h1, ite_neg' h2, add_zero]
      · rw [hav, qwHiT, ite_neg' h1, ite_neg' h2]

/-! ## A position's windows -/

theorem qwWindows_complete {d cd base cut at0 : ℕ} {w0 : Option ℕ} {ns : ℕ → ℕ} :
    ∀ (i m : ℕ) {l : List E} {k : ℕ}, l.length = k → ∀ {lo hi : Option V} {LO HI : E},
    (∀ t < m, (qwWin d cd (i + t)).2 ≤ 8 ∧ ns (i + t) < 2 ^ (qwWin d cd (i + t)).2 ∧
      ns (i + t) = (eToNat Q.word >>> (base + (qwWin d cd (i + t)).1)) % 2 ^ (qwWin d cd (i + t)).2) →
    QwStab l (fun σ ↦ (∀ t < m, ∀ k', w0.isSome = true →
        σ (qwCell w0 at0 (i + t) k') = gen ^ ns (i + t)) ∧
      σ (.n (valf% «decode_query_windows» "tabs")) = Q.tabs ∧ qwOpt σ lo = LO ∧ qwOpt σ hi = HI) →
    QwExt l (qwWindows d cd base cut at0 w0 i m k lo hi).2.1 fun σ ↦
      qwAK rd Q σ (qwWindows d cd base cut at0 w0 i m k lo hi).1 ∧
      qwOpt σ (qwWindows d cd base cut at0 w0 i m k lo hi).2.2.1 = LO +
        ∑ t ∈ Finset.range m, qwLoT (qwWin d cd (i + t)).1 (qwWin d cd (i + t)).2 cut (ns (i + t)) ∧
      qwOpt σ (qwWindows d cd base cut at0 w0 i m k lo hi).2.2.2 = HI +
        ∑ t ∈ Finset.range m, qwHiT (qwWin d cd (i + t)).1 (qwWin d cd (i + t)).2 cut (ns (i + t)) ∧
      ∀ t < m, σ ((qwCells d cd base cut at0 w0 i m k lo hi).getD t (.n 0)) = gen ^ ns (i + t)
  | _, 0, l, k, hl, lo, hi, LO, HI, _, h => QwExt.nil (by simp [qwWindows, hl]) (h.mono fun σ h ↦ by
      simp [qwWindows, qwAK_nil, h.2.2.1, h.2.2.2])
  | i, m + 1, l, k, hl, lo, hi, LO, HI, hb, h => by
    simp only [qwWindows, qwCells]
    have hb0 := hb 0 (by omega)
    simp only [Nat.add_zero] at hb0
    have h1 := qwWindow_complete hT hlow hl (base := base) (cut := cut) (at0 := at0) (w0 := w0)
      (lo := lo) (hi := hi) hb0.1 hb0.2.1 hb0.2.2 (h.mono fun σ h' ↦
        ⟨fun hs ↦ by simpa using h'.1 0 (by omega) k hs, h'.2.1, h'.2.2.1, h'.2.2.2⟩)
    have e : ∀ t, i + 1 + t = i + (t + 1) := fun t ↦ by omega
    have h2 := h1.bind fun m1 hm1 hs1 ↦
      qwWindows_complete (ns := ns) (base := base) (cut := cut) (w0 := w0) (i + 1) m hm1
      (fun t ht ↦ by rw [e]; exact hb (t + 1) (by omega))
      (((h.ext m1).and hs1).mono fun σ ⟨⟨hc, h3, _, _⟩, ⟨_, hlo, hhi⟩, _⟩ ↦
        ⟨fun t ht k' hs ↦ by rw [e]; exact hc (t + 1) (by omega) k' hs, h3, hlo, hhi⟩)
    refine h2.mono fun σ ⟨⟨⟨hw, _, _⟩, hc0⟩, hr, elo, ehi, hcs⟩ ↦
      ⟨qwAK_append.mpr ⟨hw, hr⟩, ?_, ?_, fun t ht ↦ ?_⟩
    · simp only [e] at elo
      rw [elo, Finset.sum_range_succ', Nat.add_zero]; ring
    · simp only [e] at ehi
      rw [ehi, Finset.sum_range_succ', Nat.add_zero]; ring
    · rcases t with _ | t
      · simpa using hc0
      · rw [List.getD_cons_succ, show i + (t + 1) = i + 1 + t by omega]
        exact hcs t (by omega)

/-! ## A position's store and pointer -/

omit hT hlow in
theorem qwPos_eq {P cut d : ℕ} (hP : P < 2 ^ d) (hc : cut < d) (hd26 : d ≤ 28) :
    eOfNat (P % 2 ^ cut) + cbWord cut * eOfNat (P / 2 ^ cut) = eOfNat P := by
  have hY : P / 2 ^ cut < 2 ^ (d - cut) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← Nat.pow_add, Nat.sub_add_cancel hc.le]
    exact hP
  have hX : P % 2 ^ cut < 2 ^ cut := Nat.mod_lt _ (by positivity)
  rw [mul_comm, eOfNat_mul_cbWord hY (by omega) (by omega), add_comm, eOfNat_add_of_lt hX,
    Nat.div_add_mod]

omit hT hlow in
theorem qwPr_complete {l : List E} {k : ℕ} (hl : l.length = k) {j base cut d : ℕ} {lo hi : V}
    {recon : Option V} {P : ℕ} {R : E} (hrec : recon = none → base = 0) (hP : P < 2 ^ d)
    (hd : 1 ≤ d) (hd26 : d ≤ 28) (hbase : base + d ≤ 128) (hcut : cut = 64 - base % 64)
    (hj : j < Q.np) (hpos : LoadHolds rd Q.queries j (eOfNat P))
    (hpre : QwStab l fun σ ↦ σ lo = eOfNat (P % 2 ^ cut) ∧ (cut < d → σ hi = eOfNat (P / 2 ^ cut)) ∧
      σ (.n (valf% «decode_query_windows» "queries")) = Q.queries ∧ qwOpt σ recon = R) :
    QwExt l (qwPr j base cut d k lo hi recon).2.1 fun σ ↦
      qwAK rd Q σ (qwPr j base cut d k lo hi recon).1 ∧
      qwOpt σ (qwPr j base cut d k lo hi recon).2.2 = R + eOfNat128 (2 ^ base * P) := by
  suffices h : QwExt l (qwPr j base cut d k lo hi recon).2.1 fun σ ↦
      qwAK rd Q σ (qwPr j base cut d k lo hi recon).1 by
    refine (h.and_stab hpre).mono fun σ ⟨hA, hlo, hhi, _, hR⟩ ↦ ⟨hA, ?_⟩
    rw [(qwPr_sound hA.ah hrec hP hd hd26 hbase hcut hlo hhi).2, hR]
  unfold qwPr
  by_cases hc : cut < d
  · rw [ite_pos' hc]
    have hb0 : base ≠ 0 := by intro h0; rw [h0] at hcut; omega
    obtain ⟨rc, rfl⟩ : ∃ rc, recon = some rc := by
      cases recon with
      | none => exact absurd (hrec rfl) hb0
      | some rc => exact ⟨rc, rfl⟩
    have hpE := qwPos_eq hP hc hd26
    refine ⟨[cbWord cut, cbWord cut * eOfNat (P / 2 ^ cut),
      eOfNat (P % 2 ^ cut) + cbWord cut * eOfNat (P / 2 ^ cut), cbWord base,
      cbWord base * eOfNat (P % 2 ^ cut), cbWord (base + cut),
      cbWord (base + cut) * eOfNat (P / 2 ^ cut),
      cbWord base * eOfNat (P % 2 ^ cut) + cbWord (base + cut) * eOfNat (P / 2 ^ cut),
      R + (cbWord base * eOfNat (P % 2 ^ cut) + cbWord (base + cut) * eOfNat (P / 2 ^ cut))],
      by simp [hl], fun t ↦ ?_⟩
    obtain ⟨hlo, hhi, h1, hR⟩ := hpre ([cbWord cut, cbWord cut * eOfNat (P / 2 ^ cut),
      eOfNat (P % 2 ^ cut) + cbWord cut * eOfNat (P / 2 ^ cut), cbWord base,
      cbWord base * eOfNat (P % 2 ^ cut), cbWord (base + cut),
      cbWord (base + cut) * eOfNat (P / 2 ^ cut),
      cbWord base * eOfNat (P % 2 ^ cut) + cbWord (base + cut) * eOfNat (P / 2 ^ cut),
      R + (cbWord base * eOfNat (P % 2 ^ cut) + cbWord (base + cut) * eOfNat (P / 2 ^ cut))] ++ t)
    rw [← List.append_assoc] at hlo hhi h1 hR
    have hm : List.length [cbWord cut, cbWord cut * eOfNat (P / 2 ^ cut),
      eOfNat (P % 2 ^ cut) + cbWord cut * eOfNat (P / 2 ^ cut), cbWord base,
      cbWord base * eOfNat (P % 2 ^ cut), cbWord (base + cut),
      cbWord (base + cut) * eOfNat (P / 2 ^ cut),
      cbWord base * eOfNat (P % 2 ^ cut) + cbWord (base + cut) * eOfNat (P / 2 ^ cut),
      R + (cbWord base * eOfNat (P % 2 ^ cut) + cbWord (base + cut) * eOfNat (P / 2 ^ cut))] = 9 := rfl
    simp only [qwOpt] at hR
    simp only [qwAK_cons, qwAK_nil, Atom.Holds, QwEnv.Ok, and_true, Option.getD_some]
    simp (disch := omega) only [qwOaN hl hm, Nat.add_sub_cancel_left, Nat.sub_self,
      List.getD_cons_zero, List.getD_cons_succ]
    rw [hlo, hhi hc, h1, hR, hpE]
    repeat' first
      | exact hpos
      | exact Or.inl ⟨rfl, hj⟩
      | trivial
      | refine ⟨?_, ?_⟩
  · rw [ite_neg' hc]
    have hPc : P < 2 ^ cut := lt_of_lt_of_le hP (Nat.pow_le_pow_right (by decide) (by omega))
    cases recon with
    | none =>
      refine QwExt.nil (by simp [hl]) (hpre.mono fun σ ⟨hlo, _, h1, _⟩ ↦ ?_)
      simp only [qwAK_cons, qwAK_nil, Atom.Holds, QwEnv.Ok, and_true]
      rw [hlo, h1, Nat.mod_eq_of_lt hPc]
      exact ⟨hpos, Or.inl ⟨rfl, hj⟩⟩
    | some rc =>
      refine ⟨[cbWord base, cbWord base * eOfNat (P % 2 ^ cut),
        R + cbWord base * eOfNat (P % 2 ^ cut)], by simp [hl], fun t ↦ ?_⟩
      obtain ⟨hlo, _, h1, hR⟩ := hpre ([cbWord base, cbWord base * eOfNat (P % 2 ^ cut),
        R + cbWord base * eOfNat (P % 2 ^ cut)] ++ t)
      rw [← List.append_assoc] at hlo h1 hR
      have hm : List.length [cbWord base, cbWord base * eOfNat (P % 2 ^ cut),
        R + cbWord base * eOfNat (P % 2 ^ cut)] = 3 := rfl
      simp only [qwOpt] at hR
      simp only [qwAK_cons, qwAK_nil, Atom.Holds, QwEnv.Ok, and_true]
      simp (disch := omega) only [qwOaN hl hm, Nat.add_sub_cancel_left, Nat.sub_self,
        List.getD_cons_zero, List.getD_cons_succ]
      rw [hlo, h1, hR]
      rw [Nat.mod_eq_of_lt hPc] at *
      repeat' first
        | exact hpos
        | exact Or.inl ⟨rfl, hj⟩
        | trivial
        | refine ⟨?_, ?_⟩

/-- What every position reads of the arguments. -/
def QwBase (Q : QwEnv) (σ : Val) : Prop :=
  σ (.n (valf% «decode_query_windows» "queries")) = Q.queries ∧ σ (.n (valf% «decode_query_windows» "tabs")) = Q.tabs

omit hT hlow in
theorem qw_limb_shift (run : E) (a x : ℕ) :
    (run * gen ^ a).limb 0 * Common.Parameters.addressOfIndex x = run.limb 0 * Common.Parameters.addressOfIndex (a + x) := by
  rw [gen_pow_eq_ofK, limb0_mul_ofK, mul_assoc, Common.Parameters.addressOfIndex, Common.Parameters.addressOfIndex,
    ← pow_add, ← Common.Parameters.addressOfIndex]

omit hT hlow in
/-- **Position `0`'s pointer**: the run's address taken, the tail's cells after it take the words `f`. -/
theorem qwPtr0_complete {l : List E} {k : ℕ} (hl : l.length = k) {n : ℕ} (hn : n ≤ lit% qwCap)
    {cells : List V} (hcl : cells.length = n) (hQc : Q.cells = cells ++ qwTail none 0 n k)
    (hnp : 0 < Q.np) (hrunK : IsInK Q.run) (hptr : LoadHolds rd Q.queries (qWins + 0) Q.run)
    {f : ℕ → E} (hf : ∀ x, n ≤ x → x < lit% qwCap → ∀ v,
      rd (Q.run.limb 0 * Common.Parameters.addressOfIndex x) = some v → v = f x)
    (hpre : QwStab l fun σ ↦ σ (.n (valf% «decode_query_windows» "queries")) = Q.queries ∧
      ∀ x < n, ∀ v, rd (Q.run.limb 0 * Common.Parameters.addressOfIndex x) = some v →
        v = σ (cells.getD x (.n 0))) :
    QwExt l (k + 1 + (lit% qwCap - n)) fun σ ↦ qwAK rd Q σ (qwPtr 0 k (cells ++ qwTail none 0 n k)).1 ∧
      ∀ x, n ≤ x → x < lit% qwCap → σ (.n (k + 1 + (x - n))) = f x := by
  set m := Q.run :: (List.range (lit% qwCap - n)).map fun i ↦ f (n + i)
  have hm : m.length = 1 + (lit% qwCap - n) := by simp [m]; omega
  refine ⟨m, by simp [hl, hm]; omega, fun t ↦ ?_⟩
  obtain ⟨h1, hc⟩ := hpre (m ++ t)
  rw [← List.append_assoc] at h1 hc
  have ek : Val.ofArgs (l ++ m ++ t) (.n k) = Q.run := by
    rw [qwOaN hl hm le_rfl (by omega)]; simp [m]
  have ex : ∀ x, n ≤ x → x < lit% qwCap → Val.ofArgs (l ++ m ++ t) (.n (k + 1 + (x - n))) = f x :=
    fun x h1 h2 ↦ by
      rw [qwOaN hl hm (by omega) (by omega), show k + 1 + (x - n) - k = (x - n) + 1 by omega]
      simp only [m, List.getD_cons_succ]
      rw [List.getD_eq_getElem _ _ (by simp; omega)]
      simp only [List.getElem_map, List.getElem_range]
      congr 1; omega
  refine ⟨?_, ex⟩
  simp only [qwPtr, qwAK_cons, qwAK_nil, Atom.Holds, QwEnv.Ok, and_true, ek, h1]
  refine ⟨⟨⟨hrunK, fun x hx v hv ↦ ?_⟩, 0, by decide, by rw [hQc, List.head?_eq_getElem?], by simp⟩,
    hptr, Or.inr (Or.inl ⟨trivial, 0, hnp, rfl⟩)⟩
  have hxc : x < lit% qwCap := by
    simp only [List.length_append, hcl, qwTail, List.length_map, List.length_range] at hx; omega
  by_cases hxn : x < n
  · rw [hc x hxn v hv, List.getElem_append_left (by omega), List.getD_eq_getElem _ _ (by omega)]
  · rw [List.getElem_append_right (by omega)]
    simp only [qwTail, List.getElem_map, List.getElem_range, hcl]
    rw [hf x (by omega) hxc v hv, ex x (by omega) hxc]

omit hT hlow in
/-- **Position `j ≥ 1`'s pointer**: `addr` of the run's tail from its first window. -/
theorem qwPtrS_complete {l : List E} {k : ℕ} (hl : l.length = k) {j n b : ℕ} (hj1 : 1 ≤ j)
    (hn : 1 ≤ n) (hjn : j * n + n ≤ lit% qwCap) (hj : j < Q.np) {run : List V}
    (hrun : run = (List.range (lit% qwCap - j * n)).map fun i ↦ V.n (b + j * n + i))
    (hQc : Q.cells[j * n]? = some (.n (b + j * n)))
    (hptr : LoadHolds rd Q.queries (qWins + j) (Q.run * gen ^ (j * n)))
    (hpre : QwStab l fun σ ↦ σ (.n (valf% «decode_query_windows» "queries")) = Q.queries ∧ IsInK Q.run ∧
      ∀ x, n ≤ x → x < lit% qwCap → ∀ v,
        rd (Q.run.limb 0 * Common.Parameters.addressOfIndex x) = some v → v = σ (.n (b + x))) :
    QwExt l (k + 1) fun σ ↦ qwAK rd Q σ (qwPtr j k run).1 := by
  subst hrun
  obtain ⟨r, hr⟩ : ∃ r, lit% qwCap - j * n = r + 1 := ⟨lit% qwCap - j * n - 1, by omega⟩
  refine ⟨[Q.run * gen ^ (j * n)], by simp [hl], fun t ↦ ?_⟩
  obtain ⟨h1, hrunK, hfr⟩ := hpre ([Q.run * gen ^ (j * n)] ++ t)
  rw [← List.append_assoc] at h1 hfr
  have e : Val.ofArgs (l ++ [Q.run * gen ^ (j * n)] ++ t) (.n k) = Q.run * gen ^ (j * n) := by
    rw [qwOaN hl (m := [Q.run * gen ^ (j * n)]) (N := 1) rfl le_rfl (by omega)]; simp
  simp only [qwPtr, qwAK_cons, qwAK_nil, Atom.Holds, QwEnv.Ok, and_true, e, h1]
  refine ⟨⟨⟨isInK_mul hrunK (gen_pow_isInK _), fun x hx v hv ↦ ?_⟩, j * n, by omega, ?_, rfl⟩, hptr,
    Or.inr (Or.inl ⟨trivial, j, hj, rfl⟩)⟩
  · have hx' : x < lit% qwCap - j * n := by simpa using hx
    rw [qw_limb_shift] at hv
    rw [hfr (j * n + x) (by
      have : n ≤ j * n := Nat.le_mul_of_pos_left n hj1
      omega) (by omega) v hv]
    simp [Nat.add_assoc]
  · rw [hQc, hr, List.range_succ_eq_map]
    simp

/-! ## A position -/

theorem qwPosPr_complete {l : List E} {k : ℕ} (hl : l.length = k) {d cd : ℕ} (hs : QwShape d cd)
    {w0 : Option ℕ} {j : ℕ} (hj : j < 128 / d) {recon : Option V} {R : E} (hrec : recon = none → j = 0)
    {P : ℕ} (hP : P < 2 ^ d) (hPW : P = qwPosOf d Q.word j) (hnp : Q.np = 128 / d)
    (hpos : LoadHolds rd Q.queries j (eOfNat P))
    (hpre : QwStab l fun σ ↦ (∀ i < qwN d cd, ∀ k', w0.isSome = true →
        σ (qwCell w0 (j * qwN d cd) i k') = gen ^ qwVal d cd P i) ∧
      QwBase Q σ ∧ qwOpt σ recon = R) :
    QwExt l (qwPosPr d cd w0 j k recon).2.1 fun σ ↦ qwAK rd Q σ (qwPosPr d cd w0 j k recon).1 ∧
      qwOpt σ (qwPosPr d cd w0 j k recon).2.2 = R + eOfNat128 (2 ^ (j * d) * P) ∧
      (qwPosPr d cd w0 j k recon).2.2.isSome = true ∧
      ∀ i < qwN d cd, σ ((qwCells d cd (j * d) (64 - j * d % 64) (j * qwN d cd) w0 0 (qwN d cd) k none
        none).getD i (.n 0)) = gen ^ qwVal d cd P i := by
  have hd14 := hs.1
  have hd26 := hs.2.1
  have hwin := hs.2.2.2.2.2.1
  have hN1 : 1 ≤ qwN d cd := by unfold qwN; omega
  have hbase : j * d + d ≤ 128 := by
    have := Nat.div_mul_le_self 128 d
    have : (j + 1) * d ≤ 128 / d * d := Nat.mul_le_mul_right _ hj
    nlinarith
  simp only [qwPosPr]
  set cut := 64 - j * d % 64 with hcut
  have hcut64 : cut ≤ 64 := by omega
  have hns : ∀ t < qwN d cd, qwVal d cd P t < 2 ^ (qwWin d cd t).2 := fun t _ ↦ qwVal_lt _ _ _ _
  obtain ⟨sl, sh⟩ := qwSums hs hcut64 hns (qwN d cd) le_rfl
  rw [qw_pos_tS hs hP] at sl sh
  have hlos := (qwWindows_isSome (d := d) (cd := cd) (base := j * d) (cut := cut)
    (at0 := j * qwN d cd) (w0 := w0) 0 (qwN d cd) k none none).1 (Or.inr ⟨0, hN1, by
      rw [Nat.zero_add, ← qwOff_lt (by omega), hs.2.2.2.1]; omega⟩)
  have hhis : cut < d → _ := fun hc ↦ (qwWindows_isSome (d := d) (cd := cd) (base := j * d)
    (cut := cut) (at0 := j * qwN d cd) (w0 := w0) 0 (qwN d cd) k none none).2 (Or.inr ⟨qwN d cd - 1,
      by omega, by
        obtain ⟨-, -, he, -⟩ := hwin (qwN d cd - 1) (by omega)
        rw [Nat.zero_add, ← qwOff_lt (by omega), he, Nat.sub_add_cancel hN1, qwOff_top]
        exact hc⟩)
  have hW := qwWindows_complete hT hlow (ns := qwVal d cd P) (base := j * d) (cut := cut)
    (at0 := j * qwN d cd) (w0 := w0) 0 (qwN d cd) hl (lo := none) (hi := none) (LO := 0) (HI := 0)
    (fun t ht ↦ by
      rw [Nat.zero_add]; exact ⟨(hwin t ht).2.1, hns t ht, by rw [hPW]; exact qwVal_posOf hs Q.word ht⟩)
    (hpre.mono fun σ ⟨hc, hb, _⟩ ↦ ⟨fun t ht k' hs ↦ by rw [Nat.zero_add]; exact hc t ht k' hs,
      hb.2, rfl, rfl⟩)
  have h := hW.bind fun m1 hm1 hs1 ↦
    (qwPr_complete hm1 (j := j) (base := j * d) (cut := cut) (d := d) (recon := recon) (P := P)
      (R := R)
      (lo := ((qwWindows d cd (j * d) cut (j * qwN d cd) w0 0 (qwN d cd) k none none).2.2.1.getD (.n (valf% «decode_query_windows» "squeezed_word"))))
      (hi := ((qwWindows d cd (j * d) cut (j * qwN d cd) w0 0 (qwN d cd) k none none).2.2.2.getD (.n (valf% «decode_query_windows» "squeezed_word"))))
      (fun h0 ↦ by rw [hrec h0, Nat.zero_mul]) hP (by omega) hd26 hbase rfl (by omega) hpos
      (((hpre.ext m1).and hs1).mono fun σ ⟨⟨_, hb, hR⟩, _, elo, ehi, _⟩ ↦
        ⟨?_, fun hc ↦ ?_, hb.1, hR⟩))
  · refine h.mono fun σ ⟨⟨hw, _, _, hcs⟩, hp, hpv⟩ ↦ ⟨qwAK_append.mpr ⟨hw, hp⟩, hpv, ?_,
      fun i hi ↦ by have := hcs i hi; rwa [Nat.zero_add] at this⟩
    unfold qwPr; split
    · rfl
    · split <;> rfl
  · rw [qwOpt_getD (σ := σ) hlos, elo]
    simp only [zero_add] at sl ⊢
    rw [sl]
  · rw [qwOpt_getD (σ := σ) (hhis hc), ehi]
    simp only [zero_add] at sh ⊢
    rw [sh]

omit hT hlow in
theorem qwPos_eq_split (d cd : ℕ) (w0 : Option ℕ) (j k : ℕ) (recon : Option V) :
    qwPos d cd w0 j k recon = ((qwPosPr d cd w0 j k recon).1 ++
      (qwPtr j (qwPosPr d cd w0 j k recon).2.1
        (qwPosRun d cd w0 j k (qwPosPr d cd w0 j k recon).2.1)).1,
      (qwPosPr d cd w0 j k recon).2.1 + 1 + qwFresh w0 (qwN d cd),
      (qwPosPr d cd w0 j k recon).2.2) := rfl

omit hT hlow in
theorem qwCells_some (d cd base cut at0 b : ℕ) : ∀ i m k lo hi,
    qwCells d cd base cut at0 (some b) i m k lo hi = (List.range m).map fun t ↦ V.n (b + at0 + (i + t))
  | _, 0, _, _, _ => rfl
  | i, m + 1, k, lo, hi => by
    rw [qwCells, qwCells_some d cd base cut at0 b (i + 1) m, List.range_succ_eq_map]
    simp only [qwCell, List.map_cons, List.map_map, Nat.add_zero]
    congr 1
    exact List.map_congr_left fun t _ ↦ by
      simp only [Function.comp_apply]
      congr 1; omega

omit hT hlow in
/-- Position `j ≥ 1`'s run: the run's cells from `j·qwN`, past the base. -/
theorem qwPosRun_some (d cd b j k kp : ℕ) (h : j * qwN d cd + qwN d cd ≤ lit% qwCap) :
    qwPosRun d cd (some b) j k kp =
      (List.range (lit% qwCap - j * qwN d cd)).map fun i ↦ V.n (b + j * qwN d cd + i) := by
  apply List.ext_getElem
  · simp only [qwPosRun, List.length_append, length_qwCells, qwTail, List.length_map, List.length_range]
    rw [Nat.add_mul, Nat.one_mul]; omega
  · intro i h1 h2
    simp only [qwPosRun, qwCells_some, qwTail] at h1 ⊢
    rw [List.getElem_append]
    split_ifs with hi
    · simp
    · simp only [List.length_map, List.length_range] at hi
      simp only [List.getElem_map, List.getElem_range, List.length_map, List.length_range]
      congr 1; rw [Nat.add_mul, Nat.one_mul]; omega

theorem qwPosS_complete {l : List E} {k : ℕ} (hl : l.length = k) {d cd : ℕ} (hs : QwShape d cd)
    {b j : ℕ} (hj1 : 1 ≤ j) (hj : j < 128 / d) {recon : Option V} {R : E} (hrec : recon.isSome = true)
    {P : ℕ} (hP : P < 2 ^ d) (hPW : P = qwPosOf d Q.word j) (hnp : Q.np = 128 / d)
    (hpos : LoadHolds rd Q.queries j (eOfNat P))
    (hptr : LoadHolds rd Q.queries (qWins + j) (Q.run * gen ^ (j * qwN d cd)))
    (hQc : Q.cells[j * qwN d cd]? = some (.n (b + j * qwN d cd)))
    (hpre : QwStab l fun σ ↦ (∀ i < qwN d cd, σ (.n (b + j * qwN d cd + i)) = gen ^ qwVal d cd P i) ∧
      QwBase Q σ ∧ IsInK Q.run ∧ (∀ x, qwN d cd ≤ x → x < lit% qwCap → ∀ v,
        rd (Q.run.limb 0 * Common.Parameters.addressOfIndex x) = some v → v = σ (.n (b + x))) ∧
      qwOpt σ recon = R) :
    QwExt l (qwPos d cd (some b) j k recon).2.1 fun σ ↦ qwAK rd Q σ (qwPos d cd (some b) j k recon).1 ∧
      qwOpt σ (qwPos d cd (some b) j k recon).2.2 = R + eOfNat128 (2 ^ (j * d) * P) ∧
      (qwPos d cd (some b) j k recon).2.2.isSome = true := by
  have hjn : j * qwN d cd + qwN d cd ≤ lit% qwCap := by
    have := hs.2.2.1
    have : (j + 1) * qwN d cd ≤ 128 / d * qwN d cd := Nat.mul_le_mul_right _ hj
    nlinarith
  rw [qwPos_eq_split]
  have h := (qwPosPr_complete hT hlow hl hs (w0 := some b) hj (fun h0 ↦ by rw [h0] at hrec; simp at hrec)
    hP hPW hnp hpos (hpre.mono fun σ ⟨hc, hb, _, _, hR⟩ ↦ ⟨fun i hi _ _ ↦ hc i hi, hb, hR⟩)).bind
    fun m1 hm1 hs1 ↦ qwPtrS_complete hm1 hj1 (by unfold qwN; omega) hjn (by omega)
      (qwPosRun_some d cd b j k (qwPosPr d cd (some b) j k recon).2.1 hjn) hQc hptr
      ((hpre.ext m1).mono fun σ ⟨_, hb, hK, hf, _⟩ ↦ ⟨hb.1, hK, hf⟩)
  simp only [qwFresh, Nat.add_zero]
  exact h.mono fun σ ⟨⟨hp, hpv, hsome, _⟩, hq⟩ ↦ ⟨qwAK_append.mpr ⟨hp, hq⟩, hpv, hsome⟩

/-! ## The positions past the first -/

theorem qwPositions_complete {d cd : ℕ} (hs : QwShape d cd) {b : ℕ} {Ps : ℕ → ℕ}
    (hPs : ∀ j < 128 / d, Ps j < 2 ^ d) (hnp : Q.np = 128 / d)
    (hPsW : ∀ j < 128 / d, Ps j = qwPosOf d Q.word j)
    (hrd : ∀ j < 128 / d, LoadHolds rd Q.queries j (eOfNat (Ps j)) ∧
      LoadHolds rd Q.queries (qWins + j) (Q.run * gen ^ (j * qwN d cd)))
    (hQc : ∀ j < 128 / d, 1 ≤ j → Q.cells[j * qwN d cd]? = some (.n (b + j * qwN d cd))) :
    ∀ (j m : ℕ) {l : List E} {k : ℕ}, l.length = k → ∀ {recon : Option V} {R : E},
    1 ≤ j → j + m ≤ 128 / d → recon.isSome = true →
    QwStab l (fun σ ↦ (∀ j' < 128 / d, 1 ≤ j' → ∀ i < qwN d cd,
        σ (.n (b + j' * qwN d cd + i)) = gen ^ qwVal d cd (Ps j') i) ∧
      QwBase Q σ ∧ IsInK Q.run ∧ (∀ x, qwN d cd ≤ x → x < lit% qwCap → ∀ v,
        rd (Q.run.limb 0 * Common.Parameters.addressOfIndex x) = some v → v = σ (.n (b + x))) ∧
      qwOpt σ recon = R) →
    QwExt l (qwPositions d cd (some b) j m k recon).2.1 fun σ ↦
      qwAK rd Q σ (qwPositions d cd (some b) j m k recon).1 ∧
      qwOpt σ (qwPositions d cd (some b) j m k recon).2.2 =
        R + ∑ t ∈ Finset.range m, eOfNat128 (2 ^ ((j + t) * d) * Ps (j + t)) ∧
      (qwPositions d cd (some b) j m k recon).2.2.isSome = true
  | _, 0, l, k, hl, recon, R, _, _, hrec, h => QwExt.nil (by simp [qwPositions, hl]) (h.mono fun σ h ↦
      ⟨by simp [qwPositions, qwAK_nil], by simp [qwPositions, h.2.2.2.2], by simpa [qwPositions] using hrec⟩)
  | j, m + 1, l, k, hl, recon, R, hj1, hjm, hrec, h => by
    simp only [qwPositions]
    have h1 := qwPosS_complete hT hlow hl hs (b := b) hj1 (j := j) (by omega) hrec (hPs j (by omega))
      (hPsW j (by omega)) hnp (hrd j (by omega)).1 (hrd j (by omega)).2 (hQc j (by omega) hj1)
      (h.mono fun σ ⟨hc, hb, hK, hf, hR⟩ ↦ ⟨hc j (by omega) hj1, hb, hK, hf, hR⟩)
    have e : ∀ t, j + 1 + t = j + (t + 1) := fun t ↦ by omega
    have h2 := h1.bind fun m1 hm1 hs1 ↦ qwPositions_complete hs hPs hnp hPsW hrd hQc (j + 1) m hm1
      (by omega) (by omega) (hs1 []).2.2
      (((h.ext m1).and hs1).mono fun σ ⟨⟨hc, hb, hK, hf, _⟩, _, hv, _⟩ ↦ ⟨hc, hb, hK, hf, hv⟩)
    refine h2.mono fun σ ⟨⟨hp, _, _⟩, hr, ev, esome⟩ ↦ ⟨qwAK_append.mpr ⟨hp, hr⟩, ?_, esome⟩
    simp only [e] at ev
    rw [ev, Finset.sum_range_succ', Nat.add_zero]; ring

/-! ## The rest windows -/

theorem qwRest_complete {d cd : ℕ} (hs : QwShape d cd) {rs : ℕ → ℕ}
    (hrs : ∀ r < qwRestN d, rs r < 2 ^ (qwRestWin d r).2)
    (hrsW : ∀ r < qwRestN d, rs r = (eToNat Q.word >>> (qwRestWin d r).1) % 2 ^ (qwRestWin d r).2) :
    ∀ (i m : ℕ) {l : List E} {k : ℕ}, l.length = k → ∀ {recon : Option V} {R : E},
    i + m ≤ qwRestN d → QwStab l (fun σ ↦ σ (.n (valf% «decode_query_windows» "tabs")) = Q.tabs ∧ qwOpt σ recon = R) →
    QwExt l (qwRest d i m k recon).2.1 fun σ ↦ qwAK rd Q σ (qwRest d i m k recon).1 ∧
      qwOpt σ (qwRest d i m k recon).2.2 =
        R + ∑ t ∈ Finset.range m, eOfNat128 (2 ^ (qwRestWin d (i + t)).1 * rs (i + t)) ∧
      (recon.isSome = true → (qwRest d i m k recon).2.2.isSome = true)
  | _, 0, l, k, hl, recon, R, _, h => QwExt.nil (by simp [qwRest, hl]) (h.mono fun σ h ↦
      ⟨by simp [qwRest, qwAK_nil], by simp [qwRest, h.2], fun h' ↦ h'⟩)
  | i, m + 1, l, k, hl, recon, R, him, h => by
    simp only [qwRest]
    obtain ⟨-, -, hw1, hw7, h192, h64⟩ := hs.2.2.2.2.2.2.1 i (by omega)
    have h0 : QwExt l (k + 1) fun σ ↦ σ (.n k) = gen ^ rs i :=
      ⟨[gen ^ rs i], by simp [hl], fun t ↦ by
        beta_reduce
        rw [qwOaN hl (m := [gen ^ rs i]) (N := 1) rfl le_rfl (by omega)]; simp⟩
    have e : ∀ t, i + 1 + t = i + (t + 1) := fun t ↦ by omega
    have h2 := h0.bind fun m0 hm0 hs0 ↦
      (qwRead_complete hT hlow hm0 (c := .n k) (start := (qwRestWin d i).1) (hw7.trans (by decide)) (hrs i (by omega)) (hrsW i (by omega))
        (((h.ext m0).and hs0).mono fun σ ⟨⟨h3, _⟩, hk⟩ ↦ ⟨hk, h3⟩)).bind fun m1 hm1 hs1 ↦
        (qwScale_complete (rd := rd) (Q := Q) hm1 (qwRestWin d i).1 (hs1.mono fun σ h ↦ h.2)).bind
          fun m2 hm2 hs2 ↦
          (qwAcc_complete (rd := rd) (Q := Q) hm2 (acc := recon)
            ((((h.ext m0).ext m1).ext m2).and hs2 |>.mono fun σ h ↦ ⟨h.1.2, h.2.2⟩)).bind
            fun m3 hm3 hs3 ↦ qwRest_complete hs hrs hrsW (i + 1) m hm3 (by omega)
              ((((h.ext m0).ext m1).ext m2).ext m3 |>.and hs3 |>.mono fun σ h ↦ ⟨h.1.1, h.2.2⟩)
    refine h2.mono fun σ ⟨_, ⟨hr, _⟩, ⟨hsc, _⟩, ⟨ha, _⟩, hrest, ev, esome⟩ ↦
      ⟨qwAK_append.mpr ⟨qwAK_append.mpr ⟨qwAK_append.mpr ⟨hr, hsc⟩, ha⟩, hrest⟩, ?_,
        fun _ ↦ esome (qwAcc_isSome _ _ _)⟩
    have hst : (qwRestWin d i).1 < 128 := by omega
    have hm : 2 ^ ((qwRestWin d i).1 % 64) * rs i < 2 ^ 64 :=
      calc 2 ^ ((qwRestWin d i).1 % 64) * rs i < 2 ^ ((qwRestWin d i).1 % 64) * 2 ^ (qwRestWin d i).2 :=
            Nat.mul_lt_mul_of_pos_left (hrs i (by omega)) (by positivity)
        _ = 2 ^ ((qwRestWin d i).1 % 64 + (qwRestWin d i).2) := (Nat.pow_add _ _ _).symm
        _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) h64
    simp only [e] at ev
    rw [ev, mul_comm (eOfNat (rs i)), cbWord_eq', coordBasis_mul_eOfNat hst hm, Finset.sum_range_succ',
      Nat.add_zero]
    ring

end reads

/-! ## The body -/

/-! ## Values only grow -/

theorem qwScale_k (x : V) (c k : ℕ) : k ≤ (qwScale x c k).2.1 := by
  unfold qwScale; split <;> simp

theorem qwAcc_k (acc : Option V) (t : V) (k : ℕ) : k ≤ (qwAcc acc t k).2.1 := by
  cases acc <;> simp [qwAcc]

theorem qwWindow_k (d cd base cut at0 : ℕ) (w0 : Option ℕ) (i k : ℕ) (lo hi : Option V) :
    qwNext w0 k ≤ (qwWindow d cd base cut at0 w0 i k lo hi).2.1 := by
  unfold qwWindow
  simp only
  split_ifs
  · exact le_trans (le_trans (by simp [qwRead]) (qwScale_k _ _ _)) (qwAcc_k _ _ _)
  · exact le_trans (le_trans (le_trans (by simp only [qwSplit]; omega) (qwScale_k _ _ _)) (qwAcc_k _ _ _))
      (qwAcc_k _ _ _)
  · exact le_trans (le_trans (by simp [qwRead]) (qwScale_k _ _ _)) (qwAcc_k _ _ _)

theorem qwWindows_k_none (d cd base cut at0 : ℕ) : ∀ i m k lo hi,
    k + m ≤ (qwWindows d cd base cut at0 none i m k lo hi).2.1
  | _, 0, _, _, _ => by simp [qwWindows]
  | i, m + 1, k, lo, hi => by
    simp only [qwWindows]
    have h1 := qwWindow_k d cd base cut at0 none i k lo hi
    have h2 := qwWindows_k_none d cd base cut at0 (i + 1) m (qwWindow d cd base cut at0 none i k lo hi).2.1
      (qwWindow d cd base cut at0 none i k lo hi).2.2.1 (qwWindow d cd base cut at0 none i k lo hi).2.2.2
    simp only [qwNext] at h1
    omega

theorem qwPr_k (j base cut d k : ℕ) (lo hi : V) (recon : Option V) :
    k ≤ (qwPr j base cut d k lo hi recon).2.1 := by
  unfold qwPr; split
  · simp
  · split <;> simp

/-- Position `0`'s pointer is past its windows' cells. -/
theorem qwN_le_kp0 (d cd : ℕ) : qwN d cd ≤ (qwPosPr d cd none 0 lit% qwK0 none).2.1 := by
  simp only [qwPosPr]
  exact le_trans (le_trans (by omega) (qwWindows_k_none ..)) (qwPr_k ..)

/-- Position `0`'s pointer value: past its windows, store and reconstruction term. -/
def qwKp0 (d cd : ℕ) : ℕ := (qwPosPr d cd none 0 lit% qwK0 none).2.1

/-- **The `wins` run**, as position `0`'s pointer takes its address: position `0`'s window cells, then
the values after the pointer. -/
def qwRun0 (d cd : ℕ) : List V := qwPosRun d cd none 0 lit% qwK0 (qwKp0 d cd)

theorem length_qwRun0 {d cd : ℕ} (hs : QwShape d cd) : (qwRun0 d cd).length = lit% qwCap := by
  have hN : qwN d cd ≤ lit% qwCap := by
    have := hs.2.2.1
    have : 1 ≤ 128 / d := (Nat.le_div_iff_mul_le (by have := hs.1; omega)).mpr (by have := hs.2.1; omega)
    nlinarith
  simp only [qwRun0, qwPosRun, List.length_append, length_qwCells, qwTail, List.length_map,
    List.length_range]
  omega

theorem qwRun0_zero (d cd : ℕ) :
    (qwRun0 d cd)[0]? = some (.n (valf% «decode_query_windows» "wins[0]")) := by
  obtain ⟨n, hn⟩ : ∃ n, qwN d cd = n + 1 := ⟨qwN d cd - 1, by unfold qwN; omega⟩
  simp only [qwRun0, qwPosRun, hn, qwCells, List.cons_append, List.getElem?_cons_zero, qwCell]

theorem qwRun0_cons {d cd : ℕ} (hs : QwShape d cd) :
    ∃ rs, qwRun0 d cd = .n (valf% «decode_query_windows» "wins[0]") :: rs ∧ rs.length + 1 = lit% qwCap := by
  have h0 := qwRun0_zero d cd
  have hl := length_qwRun0 hs
  cases h : qwRun0 d cd with
  | nil => rw [h] at hl; simp at hl
  | cons r rs =>
    rw [h] at h0 hl
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h0
    exact ⟨rs, by rw [h0], by simpa using hl⟩

/-- Position `0`'s `frameAddr`, of the run, is a statement of the body. -/
theorem qwRun0_mem (d cd : ℕ) :
    Stmt.atom (.frameAddr (.n (qwKp0 d cd)) (qwRun0 d cd)) ∈ (qwPos d cd none 0 lit% qwK0 none).1 := by
  rw [qwPos_eq_split]
  exact List.mem_append_right _ (List.mem_cons.mpr (Or.inl rfl))

/-- **`decode_query_windows` is complete, at a shape of its template**: on a reader defined below
`2^8`, holding the window table at `tabs`, the honest windows in the run at `run` where it holds a
word, and in the records at `queries` the positions and the pointers `run·g^(j·qwN)`, the honest
valuation takes the parameters to `[w, queries, tabs]`, every atom of the body holds and is of a
covered kind, and the body returns `[]`. -/
theorem qw_holds {d cd : ℕ} (hs : QwShape d cd) {rd : Reader} {w queries tabs run : E}
    (hlow : ∀ i < 256, (rd (Common.Parameters.addressOfIndex i)).isSome) (hT : WinTabs rd tabs)
    (hrun : FrameRun rd run (128 / d * qwN d cd) (qwRunW d cd w))
    (hrd : ∀ j < 128 / d, LoadHolds rd queries j (eOfNat (qwPosOf d w j)) ∧
      LoadHolds rd queries (qWins + j) (run * gen ^ (j * qwN d cd))) :
    ∃ σ : Val, [V.n (valf% «decode_query_windows» "squeezed_word"), .n (valf% «decode_query_windows» "queries"),
        .n (valf% «decode_query_windows» "tabs")].map σ = [w, queries, tabs] ∧
      qwAK rd ⟨queries, tabs, run, 128 / d, w, qwRun0 d cd⟩ σ (qwBody d cd) ∧
      ∀ C : CallRel, Stmt.HoldsList C rd σ (qwBody d cd) False (fun rs ↦ rs = []) := by
  set Q : QwEnv := ⟨queries, tabs, run, 128 / d, w, qwRun0 d cd⟩ with hQ
  have hT' : WinTabs rd Q.tabs := hT
  have hd14 := hs.1
  have hper : 128 / d * d ≤ 128 := Nat.div_mul_le_self 128 d
  have hper1 : 1 ≤ 128 / d := (Nat.le_div_iff_mul_le (by omega)).mpr (by have := hs.2.1; omega)
  have hM : 128 / d * qwN d cd ≤ lit% qwCap := hs.2.2.1
  set N := 128 / d
  have hN1 : 1 ≤ qwN d cd := by unfold qwN; omega
  have hnN : qwN d cd ≤ N * qwN d cd := Nat.le_mul_of_pos_left _ (by omega)
  set l0 : List E := [w, queries, tabs]
  have hl0 : l0.length = lit% qwK0 := rfl
  have hbase : QwStab l0 (QwBase Q) := fun t ↦ ⟨rfl, rfl⟩
  have hw0 : QwStab l0 fun σ ↦ σ (.n (valf% «decode_query_windows» "squeezed_word")) = w := fun _ ↦ rfl
  -- the tail's words: the honest windows, then what the memory holds
  set f : ℕ → E := fun x ↦ if x < N * qwN d cd then qwRunW d cd w x
    else (rd (run.limb 0 * Common.Parameters.addressOfIndex x)).getD 0
  have hf : ∀ x, qwN d cd ≤ x → x < lit% qwCap → ∀ v,
      rd (run.limb 0 * Common.Parameters.addressOfIndex x) = some v → v = f x := fun x _ _ v hv ↦ by
    simp only [f]
    split_ifs with h
    · exact hrun.2 x h v hv
    · rw [hv]; rfl
  -- position 0
  have h0 := (qwPosPr_complete (Q := Q) hT' hlow hl0 hs (w0 := none) (j := 0) (by omega) (recon := none)
    (R := 0) (fun _ ↦ rfl) (qwPosOf_lt d w 0) rfl rfl (hrd 0 (by omega)).1
    ((hbase.and hw0).mono fun σ h ↦ ⟨fun _ _ _ h ↦ by simp at h, h.1, rfl⟩)).bind fun m1 hm1 hs1 ↦
    qwPtr0_complete (Q := Q) hm1 (n := qwN d cd) (by omega)
      (cells := qwCells d cd (0 * d) (64 - 0 * d % 64) (0 * qwN d cd) none 0 (qwN d cd) (lit% qwK0) none
        none) (length_qwCells ..) rfl
      (by show 0 < N; omega) hrun.1 (by simpa using (hrd 0 (by omega)).2) hf
      (((hbase.ext m1).and hs1).mono fun σ ⟨hb, _, _, _, hcs⟩ ↦ ⟨hb.1, fun x hx v hv ↦ by
        have e3 : qwRunW d cd w x = gen ^ qwVal d cd (qwPosOf d w 0) x := by
          simpa using qwRunW_at w (j := 0) hx
        rw [hrun.2 x (by omega) v hv, e3]
        exact (hcs x hx).symm⟩)
  -- the base of the run's cells past position 0's
  set k1 := (qwPos d cd none 0 lit% qwK0 none).2.1
  set b := qwBase k1
  have hk1 : k1 = (qwPosPr d cd none 0 lit% qwK0 none).2.1 + 1 + (lit% qwCap - qwN d cd) := rfl
  have hbx : ∀ x, qwN d cd ≤ x → x < lit% qwCap →
      b + x = (qwPosPr d cd none 0 lit% qwK0 none).2.1 + 1 + (x - qwN d cd) := fun x h1 h2 ↦ by
    have := qwN_le_kp0 d cd
    show qwBase k1 + x = _
    rw [qwBase, hk1]; omega
  have hQc : ∀ j < N, 1 ≤ j → Q.cells[j * qwN d cd]? = some (.n (b + j * qwN d cd)) := fun j hj hj1 ↦ by
    have hjn : qwN d cd ≤ j * qwN d cd := Nat.le_mul_of_pos_left _ hj1
    have hjN : j * qwN d cd + qwN d cd ≤ lit% qwCap := by
      have : (j + 1) * qwN d cd ≤ N * qwN d cd := Nat.mul_le_mul_right _ hj
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    show (qwRun0 d cd)[j * qwN d cd]? = _
    simp only [qwRun0, qwPosRun, qwKp0]
    rw [List.getElem?_append_right (by rw [length_qwCells]; omega), length_qwCells]
    rw [hbx (j * qwN d cd) hjn (by omega)]
    simp only [qwTail, List.getElem?_map,
      List.getElem?_range (show j * qwN d cd - qwN d cd < lit% qwCap - qwN d cd by omega), Option.map_some]
  -- the positions past the first, the rest
  have hall := (h0.bind fun m2 hm2 hs2 ↦
    (qwPositions_complete (Q := Q) hT' hlow hs (b := b) (Ps := qwPosOf d w)
      (fun j _ ↦ qwPosOf_lt d w j) rfl (fun _ _ ↦ rfl) hrd hQc 1 (N - 1) hm2
      (recon := (qwPos d cd none 0 lit% qwK0 none).2.2) (R := 0 + eOfNat128 (2 ^ (0 * d) * qwPosOf d w 0))
      le_rfl (by omega) (hs2 []).1.2.2.1
      ((((hbase.ext m2)).and hs2).mono fun σ ⟨hb, ⟨_, hv, _⟩, _, htl⟩ ↦
        ⟨fun j' hj' hj1 i hi ↦ by
          have hjn : qwN d cd ≤ j' * qwN d cd := Nat.le_mul_of_pos_left _ hj1
          have hx : j' * qwN d cd + i < N * qwN d cd := by
            have : (j' + 1) * qwN d cd ≤ N * qwN d cd := Nat.mul_le_mul_right _ hj'
            rw [Nat.add_mul, Nat.one_mul] at this; omega
          rw [Nat.add_assoc, hbx _ (by omega) (by omega), htl _ (by omega) (by omega)]
          simp only [f, hx, ↓reduceIte]
          exact qwRunW_at w hi,
         hb, hrun.1, fun x h1 h2 v hv ↦ by rw [hbx x h1 h2, htl x h1 h2]; exact hf x h1 h2 v hv,
         hv⟩)).bind fun m3 hm3 hs3 ↦
    qwRest_complete (Q := Q) hT' hlow hs (rs := qwRestOf d w) (fun r _ ↦ qwRestOf_lt d w r)
      (fun _ _ ↦ rfl) 0 (qwRestN d) hm3
      (recon := (qwPositions d cd (some b) 1 (N - 1) k1 (qwPos d cd none 0 lit% qwK0 none).2.2).2.2)
      (by omega) ((((hbase.ext m2).ext m3).and hs3).mono fun σ h ↦ ⟨h.1.2, h.2.2.1⟩)).and_stab
    (hw0.and hbase)
  obtain ⟨m, -, hst⟩ := hall
  have H := hst []
  rw [List.append_nil] at H
  set σ := Val.ofArgs (l0 ++ m)
  obtain ⟨⟨⟨⟨hp0A, hv0, hsome0, -⟩, hptA, -⟩, ⟨hpA, hpv, hpsome⟩, hrA, hrv, hrsome⟩, hσ0, hb⟩ := H
  -- the reconstruction is the word
  set Vd := qwDigit d w
  have htop : ∀ t ≤ N, qwTop d t = t * d := fun t ht ↦ by
    unfold qwTop
    split_ifs with h
    · rfl
    · rw [show t = N by omega, Nat.sub_self, Nat.mul_zero, Nat.add_zero]
      exact Nat.min_eq_right hper
  have hrw := hs.2.2.2.2.2.2.1
  have ht : Tiled (qwTop d) Vd (N + qwRestN d) := fun t ht ↦ by
    by_cases h : t < N
    · rw [htop t h.le, htop (t + 1) h]
      refine ⟨Nat.mul_le_mul_right _ (by omega), ?_⟩
      simp only [Vd, qwDigit, show t < 128 / d from h, ↓reduceIte]
      rw [show (t + 1) * d - t * d = d by rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]]
      exact qwPosOf_lt d w t
    · obtain ⟨e1, e2, -, -, -, -⟩ := hrw (t - N) (by omega)
      rw [show N + (t - N) = t by omega] at e1 e2
      rw [← e1, ← e2]
      refine ⟨by omega, ?_⟩
      simp only [Vd, qwDigit, show ¬ t < 128 / d from h, ↓reduceIte]
      rw [Nat.add_sub_cancel_left]
      exact qwRestOf_lt d w _
  set pp := qwPositions d cd (some b) 1 (N - 1) k1 (qwPos d cd none 0 lit% qwK0 none).2.2
  set rr := qwRest d 0 (qwRestN d) pp.2.1 pp.2.2
  have hsum : 0 + eOfNat128 (2 ^ (0 * d) * qwPosOf d w 0) + ∑ t ∈ Finset.range (N - 1),
      eOfNat128 (2 ^ ((1 + t) * d) * qwPosOf d w (1 + t)) =
        ∑ t ∈ Finset.range N, eOfNat128 (2 ^ (t * d) * qwPosOf d w t) := by
    obtain ⟨N', hN'⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    rw [hN', Nat.add_sub_cancel, Finset.sum_range_succ', zero_add, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun t _ ↦ by rw [show 1 + t = t + 1 by omega]
  have htot : qwOpt σ rr.2.2 = w := by
    have hrec : eOfNat128 (tS (qwTop d) Vd (N + qwRestN d)) = w := by
      rw [qw_recon hs w, eOfNat128_eToNat]
    have e := hrv
    rw [hsum] at e
    refine e.trans ?_
    conv_rhs => rw [← hrec]
    rw [← eOfNat128_tS ht _ le_rfl, Finset.sum_range_add]
    simp only [Nat.zero_add]
    congr 1
    · exact Finset.sum_congr rfl fun t htt ↦ by
        have := Finset.mem_range.mp htt
        simp only [Vd, qwDigit, show t < 128 / d from this, ↓reduceIte, htop t this.le]
    · exact Finset.sum_congr rfl fun t htt ↦ by
        have := Finset.mem_range.mp htt
        obtain ⟨e1, -⟩ := hrw t this
        simp only [Vd, qwDigit, show ¬ N + t < 128 / d by omega, ↓reduceIte]
        rw [show N + t - 128 / d = t from Nat.add_sub_cancel_left N t, e1]
  have hsome := hrsome hpsome
  have hg : σ (rr.2.2.getD (.n (valf% «decode_query_windows» "squeezed_word"))) = w :=
    (qwOpt_getD (σ := σ) hsome _).trans htot
  have hassert : σ (rr.2.2.getD (.n (valf% «decode_query_windows» "squeezed_word"))) +
      σ (.n (valf% «decode_query_windows» "squeezed_word")) = 0 := by
    rw [hg, hσ0]
    exact e_add_eq_zero_iff.mpr rfl
  have hp0 : qwAK rd Q σ (qwPos d cd none 0 lit% qwK0 none).1 := by
    rw [qwPos_eq_split]; exact qwAK_append.mpr ⟨hp0A, hptA⟩
  have hAK : qwAK rd Q σ (qwBody d cd) := by
    unfold qwBody
    simp only
    rw [qwAK_append, qwAK_append, qwAK_append]
    refine ⟨⟨⟨hp0, hpA⟩, hrA⟩, fun a ha ↦ ?_⟩
    simp only [List.mem_cons, Stmt.atom.injEq, List.mem_nil_iff, or_false, reduceCtorEq] at ha
    subst ha
    exact ⟨hassert, trivial⟩
  refine ⟨σ, ?_, hAK, fun C ↦ ?_⟩
  · simp only [List.map_cons, List.map_nil, hσ0, hb.1, hb.2]
    rfl
  · have hA := hAK
    unfold qwBody at hA ⊢
    simp only at hA ⊢
    rw [holdsList_append, holdsList_atoms (allAtoms_of_all (qwBody_atoms d cd _ _ _ _ _ _ _ _))]
    rw [qwAK_append] at hA
    refine ⟨fun a ha ↦ (hA.1 a ha).1, ?_⟩
    simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_nil]
    exact ⟨hassert, trivial⟩


/-! ## The relation -/

/-- **`decode_query_windows__L{d}_L{cd}` is complete**: on every reader defined below `2^8` (its
range checks), holding the window table at `tabs`, the honest windows in the run at `run` (where it
holds a word), and in the records at `queries` the word's positions and the pointers
`run·g^(j·qwN)`, the function relates `[w, queries, tabs]` to `[]`. -/
def decode_query_windows_complete_SpecP (P : Program) (name : FnId) (d cd : ℕ) : Prop :=
  ∀ (rd : Reader) (w queries tabs run : E),
    (∀ i < 256, (rd (Common.Parameters.addressOfIndex i)).isSome) → WinTabs rd tabs →
    FrameRun rd run (128 / d * qwN d cd) (qwRunW d cd w) →
    (∀ j < 128 / d, LoadHolds rd queries j (eOfNat (qwPosOf d w j)) ∧
      LoadHolds rd queries (qWins + j) (run * gen ^ (j * qwN d cd))) →
    P.Rel rd name [w, queries, tabs] []

end
end LeanVM.Guest.Functions
