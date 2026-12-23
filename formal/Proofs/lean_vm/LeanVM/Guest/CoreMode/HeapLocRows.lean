/-
  LeanVM.Guest.CoreMode.HeapLocRows

  Every row of the lean heap walk's tables holds on its scope: by strong induction on the order the rows are
  established in.
-/

module

public import LeanVM.Guest.CoreMode.HeapLocStep
import LeanVM.Guest.CoreMode.HeapLocSpec
public import LeanVM.Guest.CoreMode.HeapLocItem
import Mathlib.Tactic.NormNum

/-!
# The rows hold on their scopes

A walk of a body (`Wk`) defines each row of `W`, `R`, `F`, `E`, `A`, `PF`, `Q` once (`walk_row_all`); its **origin**
(`Org`) is an entry run, a base, a fact, a join, a row a statement defines (`DefAt`), a frame run cell at a return,
a zero arm's equation or a selector's word, with a **key**: `0` for an entry run, a base or a selector's word, which
rest on no row, and, `N = 2^20`, `q·3N + N` for a fact or a
frame run cell at `q`, `q·3N + N - 1 - b` for a join at `q` of a branch in the block from `b`, `q·3N + 2N` for a row
defined at `q`, `q·3N + r` for an equation at `q`, row `r` of `E`. A row's key bounds its scope (`org_bound`), so what
a row is established from has a smaller key: a defined row from the rows live at `q`, a fact or a frame run cell from
the `E` rows live at `q`, an equation from the `E` rows before it and the `A` rows live at `q`, a join from its
sources, rows of its falling arms (each of a block starting past `b` and ending by `q`). `rows_ok`: so every row holds
on its scope (`Sem.RowOk`), given what each defined row, fact, frame run cell, equation and selector's word is
established from (`hdef`, `hfact`, `hfret`, `heq`, `hsel`).
-/

namespace LeanVM.Guest.CoreMode.HLoc

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.CoreMode
open LeanVM.Guest.Local
open LeanVM.Guest.Exec (natSeq_eq)

@[expose] public noncomputable section

/-! ## The certificate's lists by index -/

/-- A frame run cell `fasAt` finds is the certificate's. -/
theorem fasAt_mem {g : G} {i : ℕ} {p : ℕ × ℕ} (h : fasAt g i = some p) : p ∈ g.fas := by
  have h' : Trie.get (trieFrom g.fas 0 .nil) i = some p := by rw [← g.fasT_eq]; exact h
  exact (get_trieFrom g.fas 0 .nil h').resolve_right (by simp [Trie.get_nil])

/-- A residual `resAt` finds is the certificate's. -/
theorem resAt_mem {g : G} {i : ℕ} {r : CRes} (h : resAt g i = some r) : r ∈ g.res := by
  have h' : Trie.get (trieFrom g.res 0 .nil) i = some r := by rw [← g.resT_eq]; exact h
  exact (get_trieFrom g.res 0 .nil h').resolve_right (by simp [Trie.get_nil])

/-! ## Items' checks by kind -/

section

variable {T : Tabs} {x p r1 c : ℕ}

theorem def_load (h : defItem T x 7 p r1 c = true) :
    dLoad T x p r1 c (fld x 109 1048576) (fld x 129 1048576) (fld x 233 18446744073709551616) = true := by
  simp only [defItem, natSeq_eq] at h; exact h

theorem def_mul (h : defItem T x 8 p r1 c = true) :
    dMul T x p r1 c (fld x 109 1048576) (fld x 129 1048576) (fld x 233 18446744073709551616) = true := by
  simp only [defItem, natSeq_eq] at h; exact h

theorem def_copy (h : defItem T x 9 p r1 c = true) :
    dCopy T x p r1 c (fld x 109 1048576) (fld x 129 1048576) (fld x 233 18446744073709551616) = true := by
  simp only [defItem, natSeq_eq] at h; exact h

theorem def_const (h : defItem T x 10 p r1 c = true) :
    dConst T x p r1 c (fld x 109 1048576) (fld x 129 1048576) (fld x 233 18446744073709551616) = true := by
  simp only [defItem, natSeq_eq] at h; exact h

theorem def_fact (h : defItem T x 11 p r1 c = true) :
    dFact T x p r1 c (fld x 109 1048576) (fld x 129 1048576) (fld x 233 18446744073709551616) = true := by
  simp only [defItem, natSeq_eq] at h; exact h

theorem def_div (h : defItem T x 14 p r1 c = true) :
    dDiv T x p r1 c (fld x 109 1048576) (fld x 129 1048576) (fld x 233 18446744073709551616) = true := by
  simp only [defItem, natSeq_eq] at h; exact h

theorem def_hint (h : defItem T x 15 p r1 c = true) :
    dHint T x p r1 c (fld x 109 1048576) (fld x 129 1048576) (fld x 233 18446744073709551616) = true := by
  simp only [defItem, natSeq_eq] at h; exact h

theorem def_join (h : defItem T x 16 p r1 c = true) :
    dJoin T x p r1 c (fld x 109 1048576) (fld x 129 1048576) (fld x 233 18446744073709551616) = true := by
  simp only [defItem, natSeq_eq] at h; exact h

theorem def_src (h : defItem T x 17 p r1 c = true) :
    dSrc T x p r1 c (fld x 109 1048576) (fld x 129 1048576) (fld x 233 18446744073709551616) = true := by
  simp only [defItem, natSeq_eq] at h; exact h

theorem def_iret (h : defItem T x 20 p r1 c = true) :
    dRet T x p r1 c (fld x 109 1048576) (fld x 129 1048576) (fld x 233 18446744073709551616) = true := by
  simp only [defItem, natSeq_eq] at h; exact h

theorem def_rdef (h : defItem T x 21 p r1 c = true) :
    dRdef T x p r1 c (fld x 109 1048576) (fld x 129 1048576) (fld x 233 18446744073709551616) = true := by
  simp only [defItem, natSeq_eq] at h; exact h

theorem def_pf (h : defItem T x 12 p r1 c = true) :
    dPf T x p r1 c (fld x 109 1048576) (fld x 129 1048576) (fld x 233 18446744073709551616) = true := by
  simp only [defItem, natSeq_eq] at h; exact h

theorem def_prep (h : defItem T x 31 p r1 c = true) (hv : fld x 301 16 ≠ 3) :
    dPrep T x p r1 c (fld x 109 1048576) (fld x 129 1048576) (fld x 233 18446744073709551616) = true := by
  simp only [defItem, natSeq_eq, beq_ne hv] at h; exact h

theorem def_app (h : defItem T x 31 p r1 c = true) (hv : fld x 301 16 = 3) :
    dApp T x p r1 c (fld x 109 1048576) (fld x 129 1048576) (fld x 233 18446744073709551616) = true := by
  simp only [defItem, natSeq_eq, hv, show Nat.beq 3 3 = true from rfl] at h; exact h

theorem def_empty (h : defItem T x 27 p r1 c = true) (hlv : fld x 297 16 = 1) :
    dEmpty T x p r1 c (fld x 109 1048576) (fld x 129 1048576) (fld x 233 18446744073709551616) = true := by
  simp only [defItem, natSeq_eq, hlv, show Nat.beq 1 1 = true from rfl, Bool.not_true, Bool.false_or] at h; exact h

theorem def_pfd (h : defItem T x 28 p r1 c = true) (hv : fld x 301 16 ≠ 1) :
    dPfd T x p r1 c (fld x 109 1048576) (fld x 129 1048576) (fld x 233 18446744073709551616) = true := by
  simp only [defItem, natSeq_eq, beq_ne hv] at h; exact h

theorem def_eqd (h : defItem T x 28 p r1 c = true) (hv : fld x 301 16 = 1) :
    dEqd T x p r1 c (fld x 109 1048576) (fld x 129 1048576) (fld x 233 18446744073709551616) = true := by
  simp only [defItem, natSeq_eq, hv, show Nat.beq 1 1 = true from rfl] at h; exact h

theorem def_qd (h : defItem T x 29 p r1 c = true) :
    dQd T x p r1 c (fld x 109 1048576) (fld x 129 1048576) (fld x 233 18446744073709551616) = true := by
  simp only [defItem, natSeq_eq] at h; exact h

theorem def_add (h : defItem T x 24 p r1 c = true) :
    dAdd T x p r1 c (fld x 109 1048576) (fld x 129 1048576) (fld x 233 18446744073709551616) = true := by
  simp only [defItem, natSeq_eq] at h; exact h

/-- An item of kind `k` at least `7` passes its kind's check. -/
theorem item_k {x k : ℕ} (h : item T x = true) (hk : x % 32 = k) (h7 : 7 ≤ k) :
    defItem T x k (fld x 5 1048576) (fld x 89 1048576) (fld x 25 18446744073709551616) = true :=
  hk ▸ item_def h (hk ▸ h7)

end

/-! ## Walks -/

/-- **A walk of the body `ss`** (`walk_spec`): the state before each position, the steps, the exit's items, every
item checked, the counters at the tables' counts, the entry rows live everywhere. -/
structure Wk (g : G) (ss : List Stmt) where
  F : ℕ → WS
  I0 : List ℕ
  wX : WS
  hn : sizeL ss < 1048575
  hfr0 : (F 0).fr = []
  hI0 : (F 0).I = I0
  hs : ∀ q s c, AtB ss q s c → step g (F q) q s c = some (F (q + 1))
  hx : stepWith g (sizeL ss) 0 (root (sizeL ss)) noItem Cur.e (fun _ _ => true) (fun _ => []) (F (sizeL ss)) =
    some wX
  hI : ∀ x ∈ I0, item g.T x = true
  hc : ∀ i ≤ 7, ctr i (cs wX) = cnt g.T i
  hE : ∀ i ≤ 7, ∀ r < ctr i (cs (F 0)), scOf g.T i r = FULL

variable {g : G} {ss : List Stmt}

/-- **Row `r` of table `i` defined by the statement `s` at `q`**: the item moving the counter, the position's items
before it and after it. -/
def DefAt (W : Wk g ss) (i r q : ℕ) (s : Stmt) (c : Ctx) : Prop :=
  AtB ss q s c ∧ ∃ fs cn1 cu1 ex1 x cn2 cu2 ex2 L1 L2 cnE cuE, InOk ss q fs ∧ x ∈ W.I0 ∧
    (∀ y ∈ L1, y ∈ W.I0 ∧ fld y 5 1048576 = q) ∧ (∀ y ∈ L2, y ∈ W.I0 ∧ fld y 5 1048576 = q) ∧ fld x 5 1048576 = q ∧
    Path g q (some s) c (popF c.t (W.F q).fr).1 fs (cs (W.F q)) (curOf g s) .none L1 cn1 cu1 ex1 ∧
    one g q (guardAt (some s)) (siOf g q c (some s)) c (popF c.t (W.F q).fr).1 fs cn1 cu1 ex1 x = some (cn2, cu2, ex2) ∧
    ctr i cn1 = r ∧ ctr i cn2 = r + 1 ∧ Steps g q (some s) c (popF c.t (W.F q).fr).1 fs L2 cn2 cu2 ex2 cnE cuE ∧
    x % 32 ≠ 11 ∧ x % 32 ≠ 13 ∧ x % 32 ≠ 16 ∧ (x % 32 = 9 → fld x 297 16 ≠ 1) ∧ (x % 32 = 10 → fld x 297 16 ≠ 1)

/-- **Fact row `r` at the site `q`**: its item (kind 11) and justification. -/
def FactAt (W : Wk g ss) (r q : ℕ) (so : Option Stmt) (c : Ctx) (pp fs : List Fr) (x : ℕ) : Prop :=
  Site ss W.F q so c pp fs ∧ x ∈ W.I0 ∧ x % 32 = 11 ∧ fld x 5 1048576 = q ∧ fld x 89 1048576 = r ∧
    factJ g (pathY g fs x) x = true

/-- **`E` row `r`, a zero arm's equation at the site `q`** (kind 9, `lv = 1`, `eqOne`): its item, citing an `E` row
before it, the path having `zero J`. -/
def EqAt (W : Wk g ss) (r q : ℕ) (so : Option Stmt) (c : Ctx) (pp fs : List Fr) (x : ℕ) : Prop :=
  Site ss W.F q so c pp fs ∧ x ∈ W.I0 ∧ x % 32 = 9 ∧ fld x 297 16 = 1 ∧ fld x 5 1048576 = q ∧
    fld x 89 1048576 = r ∧ fld x 109 1048576 < r ∧
    (pathG g fs).any (CCond.beq (.zero (fld x 169 18446744073709551616))) = true

/-- **`E` row `r`, a selector's word at the site `q`** (kind 10, `lv = 1`, `selOne`): its item, the path having
`arm J c`. -/
def SelAt (W : Wk g ss) (r q : ℕ) (so : Option Stmt) (c : Ctx) (pp fs : List Fr) (x : ℕ) : Prop :=
  Site ss W.F q so c pp fs ∧ x ∈ W.I0 ∧ x % 32 = 10 ∧ fld x 297 16 = 1 ∧ fld x 5 1048576 = q ∧
    fld x 89 1048576 = r ∧
    (pathG g fs).any (CCond.beq (.arm (fld x 169 18446744073709551616) (fld x 25 18446744073709551616))) = true

/-- **The origin of row `r` of table `i`, with its key.** -/
inductive Org (W : Wk g ss) : ℕ → ℕ → ℕ → Prop
  | entry {i r : ℕ} : i ≤ 7 → r < ctr i (cs (W.F 0)) → Org W i r 0
  | base {r : ℕ} : scOf g.T 3 r = FULL → (∀ rd V σ, (envOf g.T r).Holds rd V σ) → Org W 3 r 0
  | fact {r q : ℕ} {so : Option Stmt} {c : Ctx} {pp fs : List Fr} {x : ℕ} : FactAt W r q so c pp fs x →
      scOf g.T 2 r = factSc q c → Org W 2 r (q * 3145728 + 1048576)
  | join {i r q : ℕ} {so : Option Stmt} {c : Ctx} {pp fs : List Fr} {f : Fr} {L : List ℕ} {cn : Cn} {cu : Cur}
      {cnE : Cn} {cuE : Cur} : i ≤ 1 → (i = 0 → lane g.T.W (3 * r + 2) = 0) → Site ss W.F q so c pp fs → f ∈ pp →
      f.rest = [] → f.emp = false →
      scOf g.T i r = f.fe + f.pe * 1048576 + f.pa * 1099511627776 → (∀ y ∈ L, y ∈ W.I0 ∧ fld y 5 1048576 = q) →
      Steps g q so c pp fs L cn cu (srcEx r i f.arms) cnE cuE → Org W i r (q * 3145728 + 1048575 - f.pa)
  | dflt {i r q : ℕ} {s : Stmt} {c : Ctx} : DefAt W i r q s c → scOf g.T i r = defSc q c →
      Org W i r (q * 3145728 + 2097152)
  | fret {r q : ℕ} {vs : List V} {c : Ctx} : DefAt W 0 r q (.ret vs) c → scOf g.T 0 r = factSc q c →
      Org W 0 r (q * 3145728 + 1048576)
  | eqn {r q : ℕ} {so : Option Stmt} {c : Ctx} {pp fs : List Fr} {x : ℕ} : EqAt W r q so c pp fs x →
      scOf g.T 3 r = factSc q c → Org W 3 r (q * 3145728 + r)
  | sel {r q : ℕ} {so : Option Stmt} {c : Ctx} {pp fs : List Fr} {x : ℕ} : SelAt W r q so c pp fs x →
      scOf g.T 3 r = factSc q c → Org W 3 r 0

/-! ## Origins -/

theorem bump_idx {cn cn' : Cn} {j i : ℕ} (h : Bump cn cn' j) (hi : i ≤ 7) (he : ctr i cn' = ctr i cn + 1) :
    i = j := by
  have := h i hi
  split at this
  · assumption
  · omega

theorem frAt_mem {t : ℕ} : ∀ {fs : List Fr} {f : Fr}, frAt t fs = some f → f ∈ fs
  | [], _, h => by cases h
  | f' :: fs, f, h => by
    have e : frAt t (f' :: fs) = kif (Nat.beq f'.t t) (some f') (frAt t fs) := rfl
    rw [e] at h
    cases hb : Nat.beq f'.t t
    · rw [hb] at h; exact List.mem_cons_of_mem _ (frAt_mem h)
    · rw [hb] at h; cases h; exact List.mem_cons_self ..

theorem srcEx_cases (r lv : ℕ) (l : List (ℕ × ℕ × Bool)) : srcEx r lv l = .none ∨ ∃ r' lv' l', srcEx r lv l = .src r'
    lv' l' := by
  unfold srcEx; split
  · exact .inl rfl
  · exact .inr ⟨_, _, _, rfl⟩

/-- **At the exit** only facts, bases, joins and sources are taken: nothing or a source is expected. -/
theorem path_exit {q : ℕ} {c : Ctx} {pp fs : List Fr} {cn0 : Cn} {cu0 : Cur} {cn : Cn} {cu : Cur} {ex : Ex}
    {L : List ℕ} (h : Path g q none c pp fs cn0 cu0 .none L cn cu ex) : ex = .none ∨ ∃ r lv l, ex = .src r lv l := by
  induction h with
  | refl => exact .inl rfl
  | tail _ ho ih =>
    rcases ih with rfl | ⟨r, lv, l, rfl⟩
    · cases one_view ho with
      | fact => exact .inl rfl
      | base => exact .inl rfl
      | eqn => exact .inl rfl
      | sel => exact .inl rfl
      | joinW => exact srcEx_cases ..
      | joinR => exact srcEx_cases ..
      | stmt _ _ _ hs => cases hs
    · cases one_view ho with
      | src => exact srcEx_cases ..

/-- A position's block. -/
theorem AtB.blk {q : ℕ} {s : Stmt} {c : Ctx} (h : AtB ss q s c) : c.a ≤ q ∧ q < c.e ∧ c.e ≤ sizeL ss := by
  have he := atL_e (Nat.zero_add _).symm h
  rw [Nat.zero_add] at he
  rcases atL_ctx h with rfl | h'
  · exact ⟨Nat.zero_le _, he⟩
  · exact ⟨h'.2.2.1, he⟩

/-- A site's position and block. -/
theorem Site.bounds {F : ℕ → WS} {q : ℕ} {so : Option Stmt} {c : Ctx} {pp fs : List Fr}
    (h : Site ss F q so c pp fs) : q ≤ sizeL ss ∧ c.e ≤ sizeL ss ∧ c.a ≤ q ∧ (so.isSome → q < c.e) := by
  rcases h with ⟨s, rfl, hat, -⟩ | ⟨rfl, rfl, rfl, -⟩
  · have := hat.blk
    exact ⟨by omega, by omega, this.1, fun _ ↦ this.2.1⟩
  · exact ⟨le_rfl, le_rfl, Nat.zero_le _, fun h ↦ by cases h⟩

theorem Site.popOk {F : ℕ → WS} {q : ℕ} {so : Option Stmt} {c : Ctx} {pp fs : List Fr}
    (h : Site ss F q so c pp fs) : PopOk ss q pp := by
  rcases h with ⟨-, -, -, -, h, -⟩ | ⟨-, -, -, -, h, -⟩ <;> exact h

theorem dLoad_sc {T : Tabs} {x p r1 c r2 r3 X : ℕ} (h : dLoad T x p r1 c r2 r3 X = true)
    (hn : fld x 149 1048576 ≠ 1048575) : lane T.W (3 * fld x 149 1048576 + 1) = X := by
  simp only [dLoad, natSeq_eq, Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.1.1.2 with h | h
  · exact absurd (beq_t h) hn
  · exact beq_t h.1.2

/-- **A read naming a ghost's row** (kind 7, `hv = 2`, `ghostRow`): `E[Vl]` is the value `Y - 1`'s, its cell ghost
`Vh`'s base, of scope `X`. -/
theorem dLoad_ghost {T : Tabs} {x p r1 c r2 r3 X : ℕ} (h : dLoad T x p r1 c r2 r3 X = true) (hv : fld x 301 16 = 2) :
    0 < fld x 305 18446744073709551616 ∧ fld x 389 4294967296 < T.nE ∧
      lane T.E (3 * fld x 389 4294967296) = fld x 305 18446744073709551616 - 1 ∧
      isBase T (lane T.E (3 * fld x 389 4294967296 + 1)) (GB + fld x 421 4294967296) 0 = true ∧
      lane T.E (3 * fld x 389 4294967296 + 2) = X := by
  simp only [dLoad, natSeq_eq, Bool.and_eq_true] at h
  have h2 := h.1.2
  rw [hv, show Nat.beq 2 2 = true from rfl, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h2
  simp only [ghostRow, Nat.add_eq, Bool.and_eq_true] at h2
  exact ⟨blt_t h2.1, blt_t h2.2.1.1.1, beq_t h2.2.1.1.2, h2.2.1.2, beq_t h2.2.2⟩

/-- **A read taking the word stored at its cell** (kind 7, `hv = 3`, `storedRow`): `W[Vh]` live at `p` at the cell
`c`, of the word of value `u`, `E[Z]` live of value `u`; `E[Vl]` is the value `Y - 1`'s, of `E[Z]`'s cell, of scope
`X`. -/
theorem dLoad_stored {T : Tabs} {x p r1 c r2 r3 X : ℕ} (h : dLoad T x p r1 c r2 r3 X = true) (hv : fld x 301 16 = 3) :
    0 < fld x 305 18446744073709551616 ∧ fld x 421 4294967296 < T.nW ∧ lane T.W (3 * fld x 421 4294967296) = c ∧
      live (lane T.W (3 * fld x 421 4294967296 + 1)) p = true ∧ 0 < lane T.W (3 * fld x 421 4294967296 + 2) ∧
      isE T (fld x 369 1048576) p (lane T.W (3 * fld x 421 4294967296 + 2) - 1) = true ∧
      lane T.E (3 * fld x 389 4294967296) = fld x 305 18446744073709551616 - 1 ∧
      lane T.E (3 * fld x 389 4294967296 + 1) = lane T.E (3 * fld x 369 1048576 + 1) ∧
      lane T.E (3 * fld x 389 4294967296 + 2) = X := by
  simp only [dLoad, natSeq_eq, Bool.and_eq_true] at h
  have h3 := h.2
  rw [hv, show Nat.beq 3 3 = true from rfl, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h3
  simp only [storedRow, natSeq_eq, Bool.and_eq_true] at h3
  obtain ⟨hY, ⟨⟨⟨⟨⟨⟨⟨⟨hw, hc⟩, hl⟩, hu⟩, hz⟩, -⟩, hd⟩, hb⟩, hX⟩⟩ := h3
  exact ⟨blt_t hY, blt_t hw, beq_t hc, hl, blt_t hu, hz, beq_t hd, beq_t hb, beq_t hX⟩

/-- **What `gwOk` checks**: the read's cell is own parameter word `gw[Z] = (cc, Vh)`'s, its row the next `E` row. -/
theorem gwOk_spec {g : G} {cn : Cn} {x : ℕ} (h : gwOk g cn x = true) :
    fld x 389 4294967296 = cn.nE ∧ ∃ cc, nth g.own.gw (fld x 369 1048576) = some (cc, fld x 421 4294967296) ∧
      cellV g.T (fld x 25 18446744073709551616) cc = true := by
  unfold gwOk at h
  split at h
  · rename_i cc j hz
    simp only [Bool.and_eq_true] at h
    rw [← beq_t h.1.1] at hz
    exact ⟨beq_t h.1.2, cc, hz, h.2⟩
  · cases h

/-- **A row a statement's item defines** has the scope `defSc`, or, a frame run cell at a return, `factSc`. -/
theorem stmt_sc {q : ℕ} {s : Stmt} {c : Ctx} {cn : Cn} {cu : Cur} {x : ℕ} {cn' : Cn} {cu' : Cur} {e : Ex}
    (hI : item g.T x = true) (hq : fld x 5 1048576 = q) (hv : stmtItem g q s c cn cu x (x % 32) = some (cn', cu', e))
    {i : ℕ} (hi : i ≤ 7) (he : ctr i cn' = ctr i cn + 1) (hr : ctr i cn < cnt g.T i) (hnW : g.T.nW ≤ 1048575) :
    scOf g.T i (ctr i cn) = defSc q c ∨ ((∃ vs, s = .ret vs) ∧ i = 0 ∧ scOf g.T i (ctr i cn) = factSc q c) := by
  subst hq
  cases stmtItem_view hv with
  | load => have := bump_idx (bump_k cn _) hi he; omega
  | loadW _ hk _ _ _ _ _ hn h85 hX _ =>
    obtain rfl := bump_idx (bump_wk cn) hi he
    have := dLoad_sc (def_load (item_k hI hk (by omega))) hn
    rw [h85, hX] at this
    exact .inl this
  | loadE _ hk _ _ _ _ _ hrow hE hn h85 hX _ =>
    have hd := def_load (item_k hI hk (by omega))
    have h2 := loadE_ctr cn hi
    rw [he] at h2
    rcases (by split at h2 <;> omega : i = 0 ∨ i = 3) with rfl | rfl
    · have := dLoad_sc hd hn
      rw [h85, hX] at this
      exact .inl this
    · have h5 : lane g.T.E (3 * fld x 389 4294967296 + 2) = fld x 233 18446744073709551616 := by
        rcases hrow with ⟨h2, -⟩ | h3
        · exact (dLoad_ghost hd h2).2.2.2.2
        · exact (dLoad_stored hd h3).2.2.2.2.2.2.2.2
      rw [hE, hX] at h5
      exact .inl h5
  | log2 => have := bump_idx (bump_k cn _) hi he; omega
  | mul _ h25 hX hk =>
    refine .inl ?_
    obtain rfl := bump_idx (bump_e cn) hi he
    show lane g.T.E (3 * cn.nE + 2) = _
    rw [← h25, ← hX]
    rcases hk with ⟨hk, -⟩ | ⟨hk, -⟩
    · have h := def_mul (item_k hI hk (by omega))
      simp only [dMul, natSeq_eq, Bool.and_eq_true] at h
      exact beq_t h.1.1.1.1.1.2
    · have h := def_div (item_k hI hk (by omega))
      simp only [dDiv, natSeq_eq, Bool.and_eq_true] at h
      exact beq_t h.1.1.1.1.1.2
  | copy _ hk h25 hX =>
    refine .inl ?_
    obtain rfl := bump_idx (bump_e cn) hi he
    show lane g.T.E (3 * cn.nE + 2) = _
    rw [← h25, ← hX]
    have h := def_copy (item_k hI hk (by omega))
    simp only [dCopy, Bool.and_eq_true] at h
    exact beq_t h.1.1.1.1.2
  | const _ hk h25 hX =>
    refine .inl ?_
    obtain rfl := bump_idx (bump_e cn) hi he
    show lane g.T.E (3 * cn.nE + 2) = _
    rw [← h25, ← hX]
    have h := def_const (item_k hI hk (by omega))
    simp only [dConst, Bool.and_eq_true] at h
    exact beq_t h.1.1.1.2
  | add _ hk _ h25 hX =>
    refine .inl ?_
    obtain rfl := bump_idx (bump_a cn) hi he
    show lane g.T.A (2 * cn.nA + 1) = _
    rw [← h25, ← hX]
    have h := def_add (item_k hI hk (by omega))
    simp only [dAdd, Bool.and_eq_true] at h
    exact beq_t h.2
  | hint _ _ hk h25 hX =>
    refine .inl ?_
    obtain rfl := bump_idx (bump_r cn) hi he
    show lane g.T.R (5 * cn.nR + 4) = _
    rw [← h25, ← hX]
    have h := def_hint (item_k hI hk (by omega))
    simp only [dHint, Bool.and_eq_true] at h
    exact beq_t h.2
  | call _ hc =>
    cases hc with
    | pre h => rw [preV_cn h] at he; omega
    | post _ hk _ _ h85 hX _ =>
      refine .inl ?_
      obtain rfl := bump_idx (bump_w cn) hi he
      have := dLoad_sc (def_load (item_k hI hk (by omega))) (by have : cn.nW < g.T.nW := hr; omega)
      rw [h85, hX] at this
      exact this
    | postR => omega
    | postQ => omega
    | postP _ hk _ _ h85 hX _ hv1 =>
      refine .inl ?_
      obtain rfl := bump_idx (bump_pf cn) hi he
      show lane g.T.PF (3 * cn.nPF + 2) = _
      have h := def_pfd (item_k hI hk (by omega)) hv1
      simp only [dPfd, natSeq_eq, Bool.and_eq_true] at h
      rw [← h85, ← hX, beq_t h.2]
    | eqd _ hk hv1 _ _ _ h85 hX =>
      refine .inl ?_
      obtain rfl := bump_idx (bump_eq cn) hi he
      show lane g.T.EQ (3 * cn.nEQ + 2) = _
      have h := def_eqd (item_k hI hk (by omega)) hv1
      simp only [dEqd, natSeq_eq, Bool.and_eq_true] at h
      rw [← h85, ← hX, beq_t h.2]
    | retM _ hk _ _ h25 hX =>
      refine .inl ?_
      obtain rfl := bump_idx (bump_e cn) hi he
      show lane g.T.E (3 * cn.nE + 2) = _
      rw [← h25, ← hX]
      have h := def_iret (item_k hI hk (by omega))
      simp only [dRet, natSeq_eq, Bool.and_eq_true, nmod, hk] at h
      have h4 : Nat.beq (lane g.T.E (3 * fld x 89 1048576 + 2)) (fld x 233 18446744073709551616) = true := h.2
      exact beq_t h4
    | deadW hk hlv hX hv0 h85 =>
      refine .inl ?_
      obtain rfl := bump_idx (bump_w cn) hi he
      show lane g.T.W (3 * cn.nW + 1) = _
      rw [← h85, ← hX]
      exact ((dDead_parts (def_dead (item_k hI hk (by omega)) (by omega))).2.1 hlv hv0).2
    | deadR hk hlv hX hv1 h85 =>
      refine .inl ?_
      obtain rfl := bump_idx (bump_r cn) hi he
      show lane g.T.R (5 * cn.nR + 4) = _
      rw [← h85, ← hX]
      exact ((dDead_parts (def_dead (item_k hI hk (by omega)) (by omega))).2.2 hlv hv1).2
    | drun hk _ h89 hY =>
      refine .inl ?_
      obtain rfl := bump_idx (bump_r cn) hi he
      show lane g.T.R (5 * cn.nR + 4) = _
      have h := def_rdef (item_k hI hk (by omega))
      simp only [dRdef, Bool.and_eq_true] at h
      rw [← h89, beq_t h.2, hY]
  | callIf _ hc =>
    cases hc with
    | pre h => rw [preV_cn h] at he; omega
    | sum => have := bump_idx (bump_s cn _) hi he; omega
    | run => omega
    | runQ => omega
  | ret hs _ hr =>
    cases hr with
    | fas hk _ _ _ _ _ h85 hX =>
      obtain rfl := bump_idx (bump_w cn) hi he
      have := dLoad_sc (def_load (item_k hI hk (by omega))) (by have : cn.nW < g.T.nW := hr; omega)
      rw [h85, hX] at this
      exact .inr ⟨⟨_, hs⟩, rfl, this⟩
    | pre h => rw [preV_cn h] at he; omega
    | eq => have := bump_idx (bump_k cn _) hi he; omega
    | _ => omega
  | loopRet _ _ h => rw [loopRetV_cn h] at he; omega

/-- **Every row of a walk has an origin.** -/
theorem org_of (W : Wk g ss) (hnW : g.T.nW ≤ 1048575) {i r : ℕ} (hi : i ≤ 7) (hr : r < cnt g.T i) :
    ∃ k, Org W i r k := by
  have h0 := W.hfr0
  have hI0 := W.hI0
  by_cases hlt : r < ctr i (cs (W.F 0))
  · exact ⟨0, .entry hi hlt⟩
  have h2 : r < ctr i (cs W.wX) := by rw [W.hc i hi]; exact hr
  obtain ⟨q, so, c, pp, fs, hsite, cn1, cu1, ex1, x, cn2, cu2, ex2, L1, L2, cnE, cuE, hx, hL1, hL2, hxq, hpa, ho, e1,
    e2, hst⟩ := walk_row_all W.hn h0 W.hs W.hx hi (by omega) h2
  rw [hI0] at hx hL1 hL2
  have hIx := W.hI x hx
  cases one_view ho with
  | wit => omega
  | witR => omega
  | runs => omega
  | pts => omega
  | ptsP => omega
  | ptsQ => omega
  | mem => omega
  | cells => omega
  | facEnd => omega
  | facMid => omega
  | src => omega
  | rdef hk h25 _ _ _ _ h305 =>
    obtain rfl := bump_idx (bump_r cn1) hi (by rw [e1, e2])
    rcases hsite with ⟨s, rfl, hat, rfl, -, hin⟩ | ⟨-, rfl, -⟩
    · refine ⟨_, .dflt ⟨hat, fs, cn1, cu1, _, x, _, _, _, L1, L2, cnE, cuE, hin, hx, hL1, hL2, hxq, hpa, ho, e1, e2,
        hst,
        by omega, by omega, by omega⟩ ?_⟩
      obtain rfl : fld x 89 1048576 = r := h25.trans e1
      have h := def_rdef (item_k hIx hk (by omega))
      simp only [dRdef, Bool.and_eq_true] at h
      show lane g.T.R (5 * fld x 89 1048576 + 4) = _
      rw [beq_t h.2, h305]
    · rcases path_exit hpa with h | ⟨_, _, _, h⟩ <;> cases h
  | witQ => omega
  | qdef hk h25 _ _ _ _ _ h305 =>
    obtain rfl := bump_idx (bump_q cn1) hi (by rw [e1, e2])
    rcases hsite with ⟨s, rfl, hat, rfl, -, hin⟩ | ⟨-, rfl, -⟩
    · refine ⟨_, .dflt ⟨hat, fs, cn1, cu1, _, x, _, _, _, L1, L2, cnE, cuE, hin, hx, hL1, hL2, hxq, hpa, ho, e1, e2,
        hst,
        by omega, by omega, by omega⟩ ?_⟩
      obtain rfl : fld x 89 1048576 = r := h25.trans e1
      have h := def_qd (item_k hIx hk (by omega))
      simp only [dQd, Bool.and_eq_true] at h
      show lane g.T.Q (6 * fld x 89 1048576 + 5) = _
      rw [beq_t h.2, h305]
    · rcases path_exit hpa with h | ⟨_, _, _, h⟩ <;> cases h
  | fact hk h25 hX hJ =>
    obtain rfl := bump_idx (bump_f cn1) hi (by rw [e1, e2])
    obtain rfl : fld x 89 1048576 = r := h25.trans e1
    refine ⟨_, .fact ⟨hsite, hx, hk, hxq, rfl, hJ⟩ ?_⟩
    have h := def_fact (item_k hIx hk (by omega))
    simp only [dFact, natSeq_eq, Bool.and_eq_true] at h
    show lane g.T.F (4 * fld x 89 1048576 + 2) = _
    rw [beq_t h.1.1.2, hX]
  | base hk h25 =>
    obtain rfl := bump_idx (bump_e cn1) hi (by rw [e1, e2])
    obtain rfl : fld x 89 1048576 = r := h25.trans e1
    obtain ⟨-, h1, h2⟩ := defE_base (item_k hIx hk (by omega))
    exact ⟨0, .base h1 h2⟩
  | eqn hk hlv h25 h109 hX hz =>
    obtain rfl := bump_idx (bump_e cn1) hi (by rw [e1, e2])
    obtain rfl : fld x 89 1048576 = r := h25.trans e1
    refine ⟨_, .eqn ⟨hsite, hx, hk, hlv, hxq, rfl, by omega, hz⟩ ?_⟩
    have h := def_copy (item_k hIx hk (by omega))
    simp only [dCopy, Bool.and_eq_true] at h
    show lane g.T.E (3 * fld x 89 1048576 + 2) = _
    rw [beq_t h.1.1.1.1.2, hX]
  | sel hk hlv h25 hX hJ =>
    obtain rfl := bump_idx (bump_e cn1) hi (by rw [e1, e2])
    obtain rfl : fld x 89 1048576 = r := h25.trans e1
    refine ⟨_, .sel ⟨hsite, hx, hk, hlv, hxq, rfl, hJ⟩ ?_⟩
    have h := def_const (item_k hIx hk (by omega))
    simp only [dConst, Bool.and_eq_true] at h
    show lane g.T.E (3 * fld x 89 1048576 + 2) = _
    rw [beq_t h.1.1.1.2, hX]
  | joinW hk hf hemp hrest hX hlv h25 =>
    obtain rfl := bump_idx (bump_w cn1) hi (by rw [e1, e2])
    subst e1
    have h := def_join (item_k hIx hk (by omega))
    unfold dJoin at h
    rw [hlv] at h
    have h' : (Nat.blt (fld x 89 1048576) g.T.nW && Nat.beq (lane g.T.W (3 * fld x 89 1048576 + 1))
      (fld x 233 18446744073709551616) && Nat.beq (lane g.T.W (3 * fld x 89 1048576 + 2)) 0) = true := h
    simp only [Bool.and_eq_true] at h'
    refine ⟨_, .join (by omega) (fun _ ↦ by show lane g.T.W (3 * cn1.nW + 2) = 0; rw [← h25]; exact beq_t h'.2) hsite
        (frAt_mem hf) hrest hemp ?_ hL2 hst⟩
    show lane g.T.W (3 * cn1.nW + 1) = _
    rw [← h25, beq_t h'.1.2, hX]
  | joinR hk hf hemp hrest hX hlv h25 =>
    obtain rfl := bump_idx (bump_r cn1) hi (by rw [e1, e2])
    subst e1
    refine ⟨_, .join (by omega) (fun h ↦ by omega) hsite (frAt_mem hf) hrest hemp ?_ hL2 hst⟩
    have h := def_join (item_k hIx hk (by omega))
    unfold dJoin at h
    rw [hlv] at h
    have h' : (Nat.blt (fld x 89 1048576) g.T.nR && Nat.beq (lane g.T.R (5 * fld x 89 1048576 + 4))
      (fld x 233 18446744073709551616)) = true := h
    simp only [Bool.and_eq_true] at h'
    show lane g.T.R (5 * cn1.nR + 4) = _
    rw [← h25, beq_t h'.2, hX]
  | stmt h11 h13 h16 hs hst' h9 h10 =>
    rcases hsite with ⟨s, rfl, hat, rfl, -, hin⟩ | ⟨-, rfl, -⟩
    · cases hs
      subst e1
      have hd : DefAt W i (ctr i cn1) q _ c := ⟨hat, fs, cn1, cu1, _, x, cn2, cu2, ex2, L1, L2, cnE, cuE, hin, hx, hL1,
        hL2, hxq, hpa, ho, rfl, e2, hst, h11, h13, h16, h9, h10⟩
      rcases stmt_sc hIx hxq hst' hi e2 hr hnW with hsc | ⟨⟨vs, rfl⟩, rfl, hsc⟩
      · exact ⟨_, .dflt hd hsc⟩
      · exact ⟨_, .fret hd hsc⟩
    · cases hs

/-- **A row's key bounds its scope**: by its first live position; an `E` or `A` row's from below, but an equation's,
by its row; a `W` or `R` row ending in the body by its end and block. -/
theorem org_bound (W : Wk g ss) {i r k : ℕ} (h : Org W i r k) :
    k ≤ sLo (scOf g.T i r) * 3145728 + 1048576 ∧ ((i = 3 ∨ i = 4) → k = 0 ∨
      k + 1048576 ≤ sLo (scOf g.T i r) * 3145728 ∨
        (i = 3 ∧ k = sLo (scOf g.T i r) * 3145728 + r ∧ r < 1048576)) ∧
      (i ≤ 1 → sHi (scOf g.T i r) ≤ sizeL ss →
        k + sBlk (scOf g.T i r) + 1 ≤ sHi (scOf g.T i r) * 3145728 + 1048576) := by
  have hn := W.hn
  have hf := full_lanes
  cases h with
  | entry hi hr =>
    rw [W.hE _ hi r hr]
    exact ⟨by omega, fun h ↦ by omega, fun _ _ ↦ by omega⟩
  | base hsc _ =>
    rw [hsc]
    exact ⟨by omega, fun _ ↦ .inl rfl, fun h ↦ by omega⟩
  | sel => exact ⟨by omega, fun _ ↦ .inl rfl, fun h ↦ by omega⟩
  | @fact _ q _ c _ _ _ hfa hsc =>
    obtain ⟨hq, he, -, -⟩ := hfa.1.bounds
    obtain ⟨h1, -, -⟩ := scope_lanes (lo := q) (hi := c.e) (b := c.a) (by omega) (by omega)
    rw [hsc, factSc, h1]
    exact ⟨by omega, fun h ↦ by omega, fun h ↦ by omega⟩
  | @join _ _ q _ _ _ _ f _ _ _ _ _ hi _ hsite hfp hrest hemp hsc _ _ =>
    obtain ⟨br, ct, hat, -, hq, hpa, hpe, hfe, -, -⟩ := hsite.popOk.join hfp hrest hemp
    have hs := atL_sub_e hat (Nat.zero_add _).symm
    have hb := hat.blk
    obtain ⟨h1, h2, h3⟩ := scope_lanes (lo := q) (hi := ct.e) (b := ct.a) (by omega) (by omega)
    rw [hsc, hfe, hpe, hpa, h1, h2, h3]
    have := size_pos br
    exact ⟨by omega, fun h ↦ by omega, fun _ _ ↦ by omega⟩
  | @dflt _ _ q _ c hd hsc =>
    have hb := hd.1.blk
    obtain ⟨h1, h2, h3⟩ := scope_lanes (lo := q + 1) (hi := c.e) (b := c.a) (by omega) (by omega)
    rw [hsc, defSc, h1, h2, h3]
    exact ⟨by omega, fun _ ↦ by omega, fun _ _ ↦ by omega⟩
  | @fret _ q _ c hd hsc =>
    have hb := hd.1.blk
    obtain ⟨h1, h2, h3⟩ := scope_lanes (lo := q) (hi := c.e) (b := c.a) (by omega) (by omega)
    rw [hsc, factSc, h1, h2, h3]
    exact ⟨by omega, fun h ↦ by omega, fun _ _ ↦ by omega⟩
  | @eqn _ q _ c _ _ x hea hsc =>
    obtain ⟨hsite, -, -, -, -, h89, -⟩ := hea
    obtain ⟨hq, he, -, -⟩ := hsite.bounds
    have hr : r < 1048576 := h89 ▸ Nat.mod_lt _ (by norm_num)
    obtain ⟨h1, -, -⟩ := scope_lanes (lo := q) (hi := c.e) (b := c.a) (by omega) (by omega)
    rw [hsc, factSc, h1]
    exact ⟨by omega, fun _ ↦ by omega, fun h ↦ by omega⟩

/-- **A join's source** (kind 17, `lv = i`): a row of the join's table whose fact gives the join row's (a cell with no
word for `W`), of the scope ending `c`. -/
theorem src_row {T : Tabs} {x p r1 c r2 r3 X i : ℕ} (h : dSrc T x p r1 c r2 r3 X = true) (hlv : fld x 297 16 = i)
    (hi : i ≤ 1) (hz : i = 0 → lane T.W (3 * r1 + 2) = 0) (hv : i = 1 → fld x 301 16 = 0) : r2 < cnt T i ∧
      (∀ rd W σ, (rowF T i r2).Holds rd W σ → (rowF T i r1).Holds rd W σ) ∧ scOf T i r2 / 1048576 = c := by
  unfold dSrc at h
  rw [hlv] at h
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · have h' : (Nat.blt r1 T.nW && Nat.blt r2 T.nW && Nat.beq (lane T.W (3 * r2)) (lane T.W (3 * r1)) &&
        Nat.beq (Nat.div (lane T.W (3 * r2 + 1)) 1048576) c) = true := h
    simp only [Bool.and_eq_true] at h'
    refine ⟨blt_t h'.1.1.2, fun rd W σ hf ↦ ?_, beq_t h'.2⟩
    simp only [rowF, HFact.Holds] at hf ⊢
    rw [← beq_t h'.1.2, hz rfl]
    exact ⟨hf.1, fun k hk ↦ absurd hk (by omega)⟩
  · rw [hv rfl] at h
    have h' : (Nat.blt r1 T.nR && Nat.blt r2 T.nR && Nat.beq (lane T.R (5 * r2)) (lane T.R (5 * r1)) &&
        Nat.beq (lane T.R (5 * r2 + 1)) (lane T.R (5 * r1 + 1)) && Nat.beq (lane T.R (5 * r2 + 2)) (lane T.R (5 * r1 +
            2)) &&
        Nat.beq (lane T.R (5 * r2 + 3)) (lane T.R (5 * r1 + 3)) &&
        Nat.beq (Nat.div (lane T.R (5 * r2 + 4)) 1048576) c) = true := h
    simp only [Bool.and_eq_true] at h'
    refine ⟨blt_t h'.1.1.1.1.1.2, ?_, beq_t h'.2⟩
    simp only [rowF, runOf]
    rw [beq_t h'.1.1.1.1.2, beq_t h'.1.1.1.2, beq_t h'.1.1.2, beq_t h'.1.2]
    exact fun _ _ _ h ↦ h

/-- **A join after a branch**: a fact each falling arm has at its end, where it runs to its end. -/
theorem joinD {S : Sem} {t : ℕ} {br : Stmt} {ct : Ctx} (hat : S.At t br ct) (hbr : IsBr br)
    (hne : ∀ (j : ℕ) (b : List Stmt), (armsOf br)[j]? = some b → b ≠ []) {φ : HFact}
    (ha : ∀ (j : ℕ) (b : List Stmt), (armsOf br)[j]? = some b → endsRetR b = false →
      S.Runs (armSt t (armsOf br) j) →
      S.ArmF (armSt t (armsOf br) j) (armSt t (armsOf br) j + sizeL b) → S.HM (armSt t (armsOf br) j + sizeL b) →
      S.Hd φ (armSt t (armsOf br) j + sizeL b)) :
    S.Runs t → Falls (walk1 S.σ br) → S.HM (t + size br) → S.Hd φ (t + size br) := by
  cases br with
  | ite x z n =>
    refine Sem.joinD_ite hat (hne 0 z rfl) (hne 1 n rfl) (ha 0 z rfl) ?_
    have := ha 1 n rfl
    simp only [armSt, armsOf, List.take, sizeA, Nat.add_zero] at this
    exact this
  | match_ x arms => exact Sem.joinD_match hat (fun i b hb ↦ sizeL_pos (hne i b hb)) (fun i b hb ↦ ha i b hb)
  | _ => exact (show False from hbr).elim

/-- **A row of the exit's scope** holds there if its fact does. -/
theorem rowOk_exit {S : Sem} {φ : HFact} (hn : sizeL S.ss < 1048576) (h : S.Hd φ (sizeL S.ss)) :
    S.RowOk φ (factSc (sizeL S.ss) ⟨sizeL S.ss, 1048575, 0⟩) := by
  obtain ⟨h1, h2, -⟩ := scope_lanes (lo := sizeL S.ss) (hi := sizeL S.ss) (b := 0) (by omega) (by omega)
  unfold Sem.RowOk
  rw [show factSc (sizeL S.ss) ⟨sizeL S.ss, 1048575, 0⟩ = sizeL S.ss + sizeL S.ss * 1048576 + 0 * 1099511627776
    from rfl, h1, h2]
  exact ⟨fun q' h1 h2 _ _ ↦ by omega, fun _ _ ↦ h⟩

/-- **Every row holds on its scope** (`Sem.RowOk`), given what holds everywhere (the preconditions' rows, the entry
runs), what a fact is established from (`hfact`: the `E` rows live at its site, and the site run if it is a
statement's), what a defined row is (`hdef`: the rows live at its statement) and what a frame run cell at a return
is (`hfret`: the `E` rows live at the return, which runs), an equation (`heq`: the `E` rows before it and the
`A` rows live at its site, which runs) and a selector's word (`hsel`: its site, if a statement's, run), the root
holding no zero arm (`hz0`). -/
theorem rows_ok {S : Sem} (W : Wk g S.ss) (hnW : g.T.nW ≤ 1048575) (h0 : B0 g.T)
    (hP : ∀ k < g.T.nP, ∀ q, S.Hd (.w (dec g.T (lane g.T.P k))) q)
    (hQR : ∀ r < g.T.nQR, ∀ q, S.Hd (qrngOf g.T r) q)
    (hE : ∀ i ≤ 7, ∀ r < ctr i (cs (W.F 0)), ∀ q, S.Hd (rowF g.T i r) q)
    (hfact : ∀ r q so c pp fs x, FactAt W r q so c pp fs x →
      (∀ r' < g.T.nE, live (lane g.T.E (3 * r' + 2)) q = true → S.Hd (envOf g.T r') q) → (so.isSome → S.Runs q) →
      S.Hd (factOf g.T r) q)
    (hdef : ∀ i r q s c, i ≤ 7 → r < cnt g.T i → DefAt W i r q s c → GoodAt g.T S q → S.Runs q → S.HM (q + 1) →
      S.Hd (rowF g.T i r) (q + 1))
    (hfret : ∀ r q vs c, r < cnt g.T 0 → DefAt W 0 r q (.ret vs) c → GoodE g.T S q → S.Runs q → S.HM q →
      S.Hd (rowF g.T 0 r) q)
    (heq : ∀ r q so c pp fs x, EqAt W r q so c pp fs x →
      (∀ r' < r, live (lane g.T.E (3 * r' + 2)) q = true → S.Hd (envOf g.T r') q) →
      (∀ r' < g.T.nA, live (lane g.T.A (2 * r' + 1)) q = true → S.Hd (sumOf g.T r') q) → S.Runs q →
      S.Hd (envOf g.T r) q)
    (hsel : ∀ r q so c pp fs x, SelAt W r q so c pp fs x → (so.isSome → S.Runs q) → S.Hd (envOf g.T r) q)
    (hz0 : ∀ v, CCond.zero v ∉ g.root) :
    ∀ i ≤ 7, ∀ r < cnt g.T i, S.RowOk (rowF g.T i r) (scOf g.T i r) := by
  have hn : sizeL S.ss < 1048576 := by have := W.hn; omega
  suffices h : ∀ k i r, i ≤ 7 → r < cnt g.T i → Org W i r k → S.RowOk (rowF g.T i r) (scOf g.T i r) by
    intro i hi r hr
    obtain ⟨k, hk⟩ := org_of W hnW hi hr
    exact h k i r hi hr hk
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro i r hi hr ho
  have below : ∀ i' r', i' ≤ 7 → r' < cnt g.T i' → (∀ k', Org W i' r' k' → k' < k) →
      S.RowOk (rowF g.T i' r') (scOf g.T i' r') := fun i' r' hi' hr' hlt ↦ by
    obtain ⟨k', hk'⟩ := org_of W hnW hi' hr'
    exact ih k' (hlt k' hk') i' r' hi' hr' hk'
  have liveAt : ∀ q, q * 3145728 + 1048576 < k → S.Runs q → S.HM q → ∀ i' ≤ 7, ∀ r' < cnt g.T i',
      live (scOf g.T i' r') q = true → S.Hd (rowF g.T i' r') q := fun q hk hrq hm i' hi' r' hr' hl ↦ by
    have hl' := live_iff.mp hl
    refine (below i' r' hi' hr' fun k' hk' ↦ ?_).1 q hl'.1 hl'.2 hrq hm
    have := (org_bound W hk').1
    have : sLo (scOf g.T i' r') * 3145728 ≤ q * 3145728 := Nat.mul_le_mul_right _ hl'.1
    omega
  have liveE : ∀ q, q * 3145728 + 1048576 ≤ k → S.Runs q → S.HM q → ∀ r' < g.T.nE,
      live (lane g.T.E (3 * r' + 2)) q = true → S.Hd (envOf g.T r') q := fun q hk hrq hm r' hr' hl ↦ by
    have hl' := live_iff.mp hl
    refine (below 3 r' (by omega) hr' fun k' hk' ↦ ?_).1 q hl'.1 hl'.2 hrq hm
    have := (org_bound W hk').2.1 (.inl rfl)
    have : sLo (scOf g.T 3 r') * 3145728 ≤ q * 3145728 := Nat.mul_le_mul_right _ hl'.1
    omega
  cases ho with
  | entry hi hr0 => exact Sem.rowOk_all (hE _ hi r hr0) _
  | base _ hall => exact Sem.rowOk_all (fun _ ↦ hall _ _ _) _
  | @fact _ q so c pp fs x hfa hsc =>
    rw [hsc]
    rcases hfa.1 with ⟨s, rfl, hat, -⟩ | ⟨rfl, rfl, rfl, -⟩
    · exact Sem.rowOk_fact hn hat fun hrq hm ↦ hfact _ _ _ _ _ _ _ hfa (liveE q le_rfl hrq hm) fun _ ↦ hrq
    · refine rowOk_exit hn (hfact _ _ _ _ _ _ _ hfa (fun r' hr' hl ↦ ?_) fun h ↦ by cases h)
      obtain ⟨k', hk'⟩ := org_of W hnW (i := 3) (by omega) hr'
      cases hk' with
      | entry _ he => exact hE 3 (by omega) r' he _
      | base _ hall => exact hall _ _ _
      | join hi => omega
      | @dflt _ _ q' _ c' hd hsc' =>
        have := (live_iff.mp hl).2
        have hb := hd.1.blk
        obtain ⟨-, h2, -⟩ := scope_lanes (lo := q' + 1) (hi := c'.e) (b := c'.a) (by omega) (by omega)
        rw [show lane g.T.E (3 * r' + 2) = _ from hsc', defSc, h2] at this
        omega
      | @eqn _ q' _ c' _ _ _ hea hsc' =>
        have := (live_iff.mp hl).2
        obtain ⟨hq', he', -, -⟩ := hea.1.bounds
        obtain ⟨-, h2, -⟩ := scope_lanes (lo := q') (hi := c'.e) (b := c'.a) (by omega) (by omega)
        rw [show lane g.T.E (3 * r' + 2) = _ from hsc', factSc, h2] at this
        omega
      | @sel _ q' _ c' _ _ _ hsa hsc' =>
        have := (live_iff.mp hl).2
        obtain ⟨hq', he', -, -⟩ := hsa.1.bounds
        obtain ⟨-, h2, -⟩ := scope_lanes (lo := q') (hi := c'.e) (b := c'.a) (by omega) (by omega)
        rw [show lane g.T.E (3 * r' + 2) = _ from hsc', factSc, h2] at this
        omega
  | @join _ _ q _ _ _ _ f L _ _ _ _ hi1 hz hsite hfp hrest hemp hsc hL hst =>
    obtain ⟨br, ct, hat, hbr, hq, hpa, hpe, hfe, hne, harms⟩ := hsite.popOk.join hfp hrest hemp
    have hq' := hsite.bounds.1
    have hb := hat.blk
    rw [hsc, hfe, hpe, hpa, ← hq]
    refine Sem.rowOk_join hn hat (joinD hat hbr hne fun j b hb' hb0 hra harm hm ↦ ?_)
    have hmem : (armSt f.t (armsOf br) j, armSt f.t (armsOf br) j + sizeL b, true) ∈ f.arms := by
      have := mem_entd (f.t + 1) hb' (hne j b hb')
      rw [hb0, ← harms] at this
      exact this
    obtain ⟨y, hy, hk, h25, h297, h105⟩ := steps_src hst _ hmem rfl
    dsimp only at h105
    have hd := def_src (item_k (W.hI y (hL y hy).1) hk (by omega))
    have hend := armSt_end (t := f.t) hb'
    have hsz := size_br hbr
    have hst1 : f.t + 1 ≤ armSt f.t (armsOf br) j := by unfold armSt; omega
    have hkk : armSt f.t (armsOf br) j * 3145728 + 1048576 < q * 3145728 + 1048575 - f.pa := by
      have := sizeL_pos (hne j b hb')
      omega
    -- a row of `W` or `R` of scope ending at the arm holds at its end
    have hsrc : ∀ i' r', i' ≤ 1 → r' < cnt g.T i' → scOf g.T i' r' / 1048576 =
        armSt f.t (armsOf br) j + sizeL b + armSt f.t (armsOf br) j * 1048576 →
        S.Hd (rowF g.T i' r') (armSt f.t (armsOf br) j + sizeL b) := fun i' r' hi' hr' hsc' ↦ by
      obtain ⟨e1, e2⟩ := src_lanes hsc' (by omega)
      have hok := (below i' r' (by omega) hr' fun k' hk' ↦ ?_).2
      · rw [e1, e2] at hok
        exact hok harm hm
      · have := (org_bound W hk').2.2 hi' (by rw [e1]; omega)
        rw [e1, e2] at this
        omega
    -- an `E` row live at the arm's start, of scope ending at the arm, holds at its end
    have hsel : ∀ r', r' < g.T.nE → lane g.T.E (3 * r' + 2) / 1048576 =
        armSt f.t (armsOf br) j + sizeL b + armSt f.t (armsOf br) j * 1048576 →
        live (lane g.T.E (3 * r' + 2)) (armSt f.t (armsOf br) j) = true →
        S.Hd (envOf g.T r') (armSt f.t (armsOf br) j + sizeL b) := fun r' hr' hsc' hl ↦ by
      obtain ⟨e1, e2⟩ := src_lanes hsc' (by omega)
      have hl' := (live_iff.mp hl).1
      have hok := (below 3 r' (by omega) hr' fun k' hk' ↦ ?_).2
      · simp only [scOf] at hok
        rw [e1, e2] at hok
        exact hok harm hm
      · have := (org_bound W hk').1
        simp only [scOf] at this
        have : sLo (lane g.T.E (3 * r' + 2)) * 3145728 ≤ armSt f.t (armsOf br) j * 3145728 :=
          Nat.mul_le_mul_right _ hl'
        omega
    have hca : (armSt f.t (armsOf br) j + sizeL b + armSt f.t (armsOf br) j * 1048576) / 1048576 =
        armSt f.t (armsOf br) j := by omega
    by_cases hv0 : i = 0 ∨ fld y 301 16 = 0
    · obtain ⟨hr2, hrow, hsc2⟩ := src_row hd h297 hi1 (fun h ↦ by rw [h25]; exact hz h) fun h ↦ by omega
      rw [h25] at hrow
      exact hrow _ _ _ (hsrc i _ hi1 hr2 (hsc2.trans h105))
    obtain rfl : i = 1 := by omega
    -- a source by an arm's selector is a match's (`srcEx` at a `dispL` arm): its start runs, x's row there holds
    have hx4 : ∀ r', r' < g.T.nE → live (lane g.T.E (3 * r' + 2)) (armSt f.t (armsOf br) j) = true →
        (envOf g.T r').Holds S.rd (S.W (armSt f.t (armsOf br) j)) S.σ := fun r' hr' hl ↦ by
      have hl' := live_iff.mp hl
      refine (below 3 r' (by omega) hr' fun k' hk' ↦ ?_).1 _ hl'.1 hl'.2 hra (hm.mono (by omega))
      have := (org_bound W hk').1
      simp only [scOf] at this
      have : sLo (lane g.T.E (3 * r' + 2)) * 3145728 ≤ armSt f.t (armsOf br) j * 3145728 :=
        Nat.mul_le_mul_right _ hl'.1
      omega
    unfold dSrc at hd
    rw [h297] at hd
    by_cases hv1 : fld y 301 16 = 1
    · rw [hv1] at hd
      have hd' : srcSub g.T y (fld y 89 1048576) (fld y 25 18446744073709551616) (fld y 109 1048576)
          (fld y 129 1048576) = true := hd
      obtain ⟨hr2, hr3, he3, hl3, hsc2, hr4, hl4, hsem⟩ := srcSub_parts h0 hd'
      rw [h25] at hsem
      rw [h105, hca] at hl3 hl4
      exact hsem _ _ _ (hsel _ hr3 (he3.trans h105) hl3) (hx4 _ hr4 hl4) (hsrc 1 _ le_rfl hr2 (hsc2.trans h105))
    · have hd' : srcPts g.T y (fld y 89 1048576) (fld y 25 18446744073709551616) (fld y 109 1048576)
          (fld y 129 1048576) = true := by
        have hb0 : Nat.beq (fld y 301 16) 0 = false := beq_ne (by omega)
        have hb1 : Nat.beq (fld y 301 16) 1 = false := beq_ne hv1
        rw [hb0, hb1] at hd
        exact hd
      obtain ⟨hr3, he3, hl3, hr4, hl4, hws, hsem⟩ := srcPts_parts h0 hd'
      rw [h25] at hsem
      rw [h105, hca] at hl3 hl4
      exact hsem _ _ _ (hsel _ hr3 (he3.trans h105) hl3) (hx4 _ hr4 hl4) fun i' hi' ↦
        hsrc 0 _ (by omega) (hws i' hi').1 ((hws i' hi').2.trans h105)
  | @dflt _ _ q s c hd hsc =>
    rw [hsc]
    exact Sem.rowOk_def hn hd.1 fun hrq hm ↦ hdef _ _ _ _ _ hi hr hd
      (goodAt_of (liveAt q (by omega) hrq (hm.mono (by omega))) (fun k hk ↦ hP k hk q) fun k hk ↦ hQR k hk q) hrq hm
  | @fret _ q _ c hd hsc =>
    rw [hsc]
    exact Sem.rowOk_fact hn hd.1 fun hrq hm ↦ hfret _ _ _ _ hr hd (liveE q le_rfl hrq hm) hrq hm
  | @eqn _ q so c pp fs x hea hsc =>
    rw [hsc]
    have h109 := hea.2.2.2.2.2.2.1
    rcases hea.1 with ⟨s, rfl, hat, -⟩ | ⟨rfl, rfl, rfl, -, -, rfl⟩
    · refine Sem.rowOk_fact hn hat fun hrq hm ↦ heq _ _ _ _ _ _ _ hea (fun r' hr' hl ↦ ?_) (fun r' hr' hl ↦ ?_) hrq
      · have hl' := live_iff.mp hl
        refine (below 3 r' (by omega) (by have : r < g.T.nE := hr; omega) fun k' hk' ↦ ?_).1 q hl'.1 hl'.2 hrq hm
        have := (org_bound W hk').2.1 (.inl rfl)
        have : sLo (scOf g.T 3 r') * 3145728 ≤ q * 3145728 := Nat.mul_le_mul_right _ hl'.1
        omega
      · have hl' := live_iff.mp hl
        refine (below 4 r' (by omega) hr' fun k' hk' ↦ ?_).1 q hl'.1 hl'.2 hrq hm
        have := (org_bound W hk').2.1 (.inr rfl)
        have : sLo (scOf g.T 4 r') * 3145728 ≤ q * 3145728 := Nat.mul_le_mul_right _ hl'.1
        omega
    · obtain ⟨cd, hcd, hcb⟩ := List.any_eq_true.mp hea.2.2.2.2.2.2.2
      obtain rfl := CCond.beq_eq hcb
      exact absurd (by simpa [pathG, pathOf] using hcd) (hz0 _)
  | @sel _ q so c pp fs x hsa hsc =>
    rw [hsc]
    rcases hsa.1 with ⟨s, rfl, hat, -⟩ | ⟨rfl, rfl, rfl, -⟩
    · exact Sem.rowOk_fact hn hat fun hrq _ ↦ hsel _ _ _ _ _ _ _ hsa fun _ ↦ hrq
    · exact rowOk_exit hn (hsel _ _ _ _ _ _ _ hsa fun h ↦ by cases h)

end

end LeanVM.Guest.CoreMode.HLoc
