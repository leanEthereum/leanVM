/-
  LeanVM.Guest.B1.Opening.Level0Placed

  `level0_row` and `level0_rows` placed with their pops (`RelAtInP`): each row pops its words past
  its zero lanes.
-/

module

public import LeanVM.Guest.B1.Opening.Level0Fns
public import LeanVM.Guest.B1.Opening.LeafPops
public import LeanVM.Guest.B1.Main.RelAtInP
public import LeanVM.Guest.B1.Main.RelAtInE
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.PartialEquiv

/-!
# The level-0 rows, placed

* `relAtInP_of_run`: a leaf run (`runOk`) placed on its frame alone, at a free reader, at a
  valuation satisfying its atoms from the words `h` of its hints and its `KECCAK` outputs, its loads
  and stores in the caller's region, its stores holding once its other atoms do; its tree satisfies `Every Q` for
  any `Q` holding at its node's valuation;
* `l0RowA_noStore`, `l0RowsA_noStore`: the atoms before a body's stores are no stores;
* `l0Row_relAtInP`, `l0Rows_relAtInP`: a specialization on an honest row (`64` words, `z` leading
  zeros), its point at its query's cell `0` and its fold at the query's cell `qFold`, returns the
  row's leaf digest, popping its words past the zeros (`l0RowPop`). The words `h` are the row's
  past its zeros (`l0Hint`) and, at the leaf hash's last `KECCAK`'s outputs, the row's leaf digest
  (`l0HD`): only the row's words are read in `K`. Every node satisfies a node predicate `Q` given at the rows'
  and leaf digests' values (`RelAtInPE`).
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

/-- A list literal of atoms. -/
local macro "l0_atoms" : tactic => `(tactic| (repeat' apply allAtoms_cons) <;> exact allAtoms_nil)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ} {rd : Reader} {σ : Val}

/-! ## A leaf run, placed -/

/-- **A leaf run, placed** on its frame, at a free reader: on arguments whose pointers `spec` names
are in `K` and readable in the region `R`, the cells `sts` names in `R`, a valuation satisfies its
atoms, its hinted cells and its `KECCAK` outputs holding `h`'s words, when its stores hold at every
valuation on those arguments and hints that satisfies its other atoms; for any `Q` holding at the valuation, every
node satisfies `Q`. -/
theorem relAtInP_of_run (hfree : rd.free = true) {P : Program} (hP : P.Wf) {f : FnId} {fn : Fn}
    (hf : P.find? f = some fn)
    {spec : List (ℕ × ℕ × ℕ)} {sts : List (ℕ × ℕ)} {k : ℕ}
    (hpar : fn.params = (List.range k).map V.n) (hok : runOk spec sts fn.body k [] = true)
    (hspk : ∀ q ∈ spec, q.1 < k) (hstk : ∀ s ∈ sts, s.1 < k) {R : ℕ → Prop}
    {args : List E} (hargs : args.length = k) {h : Val}
    (hK : ∀ x y, Stmt.atom (.assertInK x y) ∈ fn.body → IsInK (h x) ∧ IsInK (h y))
    (hptr : ∀ q ∈ spec, IsInK (args.getD q.1 0) ∧ ∀ off, q.2.1 ≤ off → off < q.2.2 →
      (rd ((args.getD q.1 0).limb 0 * addressOfIndex off)).isSome ∧
        ∃ i, (args.getD q.1 0).limb 0 * addressOfIndex off = addressOfIndex i ∧ R i)
    (hsreg : ∀ s ∈ sts, ∃ i, (args.getD s.1 0).limb 0 * addressOfIndex s.2 = addressOfIndex i ∧ R i)
    (hst : ∀ τ : Val, fn.params.map τ = args →
      (∀ a, Stmt.atom a ∈ fn.body → isStore sts a = false → a.Holds rd τ) →
      (∀ s cells, Stmt.atom (.hint (.witness s (.stack cells))) ∈ fn.body →
        ∀ v ∈ cells, τ v = h v) →
      ∀ a, Stmt.atom a ∈ fn.body → isStore sts a = true → a.Holds rd τ) (fp : ℕ) :
    ∃ (τ : Val) (es : List Ev) (vs : List V), fn.params.map τ = args ∧
      walk τ fn.body = .ret es vs ∧ (∀ a, Stmt.atom a ∈ fn.body → a.Holds rd τ) ∧
      (∀ s cells, Stmt.atom (.hint (.witness s (.stack cells))) ∈ fn.body → ∀ v ∈ cells, τ v = h v) ∧
      (∀ ins tok outs i fl, Stmt.atom (.keccak ins tok outs i fl) ∈ fn.body → ∀ v ∈ outs, τ v = h v) ∧
      ∀ Q : FnId → Val → Prop, Q f τ →
        RelAtInPE P fs cert rd Q R (fun _ ↦ False) fp (fs f) f args (vs.map τ) (evPops rd τ es) := by
  obtain ⟨A, vs, hbody, hA⟩ := runOk_atoms _ _ _ hok
  have hI : RunInv rd h spec sts [] k (fun v ↦ args.getD v.idx 0) :=
    ⟨hspk, hstk, fun q hq ↦ ⟨(hptr q hq).1, fun off hlo hhi ↦ ((hptr q hq).2 off hlo hhi).1⟩,
      fun r hr ↦ absurd hr (by simp)⟩
  obtain ⟨τ, h1, h2, h3, h4⟩ := exists_run hfree fn.body k [] _ hK hok hI
  have hp : fn.params.map τ = args := by
    rw [hpar, List.map_map]
    refine List.ext_getElem (by simp [hargs]) fun i hi1 hi2 ↦ ?_
    simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
    rw [h1 i (by simpa using hi1)]
    exact List.getD_eq_getElem _ _ hi2
  have hall : ∀ a, Stmt.atom a ∈ fn.body → a.Holds rd τ := fun a ha ↦ by
    cases hs : isStore sts a
    · exact h2 a ha hs
    · exact hst τ hp h2 h3 a ha hs
  have hw : walk τ fn.body = .ret (A.map Ev.atom) vs := by rw [hbody]; exact walk_atoms τ A vs
  have hno : A.all (fun a ↦ !atomAllocB a) = true := List.all_eq_true.mpr fun a ha ↦ by
    obtain ⟨k', hs', hk⟩ := hA a ha
    rw [(atomOk_kind hk).1]; rfl
  have hal : allocs τ (A.map Ev.atom) = [] := allocs_atoms τ hno
  have hrel := fun (Q : FnId → Val → Prop) (hq : Q f τ) ↦ relAtInPE_of_walk (P := P) (fs := fs) (cert := cert)
    (σ := τ) (rd := rd) (Q := Q) hP (R := R)
    (D := fun _ ↦ False) (Dk := fun _ ↦ False) (fp := fp) (N := 0) (pss := [])
    (ps := evPops rd τ (A.map Ev.atom)) hf (Or.inr (calls_atoms A)) hp hw rfl
    (holds_atoms fun a ha ↦ hall a (by rw [hbody]; simp [ha]))
    (by rw [allocDsts_atoms hno, hal]; rfl)
    (fun q hq ↦ by
      rw [addrs_atoms] at hq
      obtain ⟨a, ha, he⟩ := List.mem_filterMap.mp hq
      obtain ⟨k', hs', hk⟩ := hA a ha
      rw [(atomOk_kind hk).2.1] at he
      cases he)
    (by rw [calls_atoms]; exact ⟨rfl, fun _ h ↦ h⟩)
    (fun B hB ↦ by
      rw [loadAddrs_atoms] at hB
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hB
      obtain ⟨a, ha, he⟩ := List.mem_filterMap.mp hq
      obtain ⟨k', hs', hk⟩ := hA a ha
      rcases (atomOk_kind hk).2.2 q he with ⟨r, hr, e1, e2, e3⟩ | ⟨s, hs, e1, e2⟩
      · rw [e1, h1 r.1 (hspk r hr)]
        obtain ⟨i, hi, hR⟩ := ((hptr r hr).2 q.2 e2 e3).2
        exact ⟨i, hi, Or.inr (Or.inl hR)⟩
      · rw [e1, e2, h1 s.1 (hstk s hs)]
        obtain ⟨i, hi, hR⟩ := hsreg s hs
        exact ⟨i, hi, Or.inr (Or.inl hR)⟩)
    (fun _ h ↦ h.elim) (splice_nil_of_calls _ (calls_atoms A)) hq
  refine ⟨τ, _, vs, hp, hw, hall, h3, h4, fun Q hq ↦ ?_⟩
  have h := hrel Q hq
  rw [hal] at h
  simpa using h

/-! ## The rows' pops -/

/-- **A row's entry**: its words past its `z` zeros, one `merkle_leaf_rows` entry. -/
def l0RowPop (z : ℕ) (row : List K) : Pop := ("merkle_leaf_rows", (row.drop z).map ofK)

theorem l0PrepT_fallPops (z b : ℕ) : FallPops rd σ (l0PrepT z b) [rowPop σ b (l0N z)] := by
  unfold l0PrepT
  refine fallPops_eq ((((FallPops.atom _).append (fallPops_noWit σ ?_)).append
    (fallPops_noWit σ ?_)).append (fallPops_noWit σ (noWit_flatten_map fun _ _ ↦ rfl))) ?_
  · exact noWit_iff.mpr fun s hs ↦ by obtain ⟨c, -, rfl⟩ := List.mem_map.mp hs; rfl
  · split <;> rfl
  · simp [Atom.pops, Hint.pops, Dest.words, rowPop]

theorem l0HalfT_noWit (z R F : ℕ) (x : V) (b j r : ℕ) : noWit (l0HalfT z R F x b j r) = true := by
  unfold l0HalfT
  dsimp only
  rw [noWit_append, noWit_append, noWit_flatten_map fun _ _ ↦ rfl]
  split <;> rfl

theorem l0RowA_fallPops (z : ℕ) : FallPops rd σ (l0RowA z) [rowPop σ 2 (l0N z)] := by
  unfold l0RowA
  dsimp only
  exact fallPops_eq ((((l0PrepT_fallPops z 2).append
    (fallPops_noWit σ (oqLeafT_noWit _ _ _))).append (fallPops_noWit σ (ss := [_]) rfl)).append
    (fallPops_noWit σ (noWit_flatten_map fun j _ ↦ by rw [noWit_append, l0HalfT_noWit]; rfl)))
    (by simp)

theorem l0RowsA_fallPops (z : ℕ) :
    FallPops rd σ (l0RowsA z) [rowPop σ 3 (l0N z), rowPop σ (l0B1 z) (l0N z)] := by
  unfold l0RowsA
  dsimp only
  exact fallPops_eq ((((((l0PrepT_fallPops z 3).append
    (fallPops_noWit σ (oqLeafT_noWit _ _ _))).append (l0PrepT_fallPops z (l0B1 z))).append
    (fallPops_noWit σ (oqLeafT_noWit _ _ _))).append (fallPops_noWit σ (ss := [_, _]) rfl)).append
    (fallPops_noWit σ (noWit_flatten_map fun j _ ↦ by
      rw [noWit_append, noWit_append, l0HalfT_noWit, l0HalfT_noWit]; rfl))) (by simp)

/-- The row's hint is a statement of its preparation. -/
theorem mem_l0PrepT_row (z b : ℕ) : Stmt.atom (.hint (.witness "merkle_leaf_rows"
    (.stack ((List.range (l0N z)).map fun j ↦ .n (b + j))))) ∈ l0PrepT z b := by
  unfold l0PrepT oqRowT
  simp

/-! ## The atoms before the stores -/

theorem l0PrepT_noLoad (z b : ℕ) : noLoad (l0PrepT z b) = true := by
  unfold l0PrepT
  rw [noLoad_append, noLoad_append, noLoad_append, noLoad_flatten_map fun _ _ ↦ rfl,
    Bool.and_true, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨rfl, List.all_eq_true.mpr fun s hs ↦ ?_⟩, ?_⟩
  · obtain ⟨c, -, rfl⟩ := List.mem_map.mp hs; rfl
  · split <;> rfl

theorem oqLeafT_noLoad (s : Oq) (pk : ℕ → ℕ) (kL : ℕ) : noLoad (oqLeafT s pk kL) = true := by
  unfold oqLeafT oqLastT
  rw [noLoad_append, noLoad_flatten_map fun _ _ ↦ rfl]
  dsimp only
  split <;> rfl

theorem l0HalfT_noLoad (z R F : ℕ) (x : V) (b j r : ℕ) : noLoad (l0HalfT z R F x b j r) = true := by
  unfold l0HalfT
  dsimp only
  rw [noLoad_append, noLoad_append, noLoad_flatten_map fun _ _ ↦ rfl]
  split <;> rfl

/-- A round's reads through `coefs` are no stores of a query's cell. -/
theorem l0LoadsT_noStore {z R F j : ℕ} {sts : List (ℕ × ℕ)} (hsts : ∀ s ∈ sts, s.1 ≠ 0) {a : Atom}
    (ha : Stmt.atom a ∈ l0LoadsT z R F (.n 0) j) : isStore sts a = false := by
  have h0 : ∀ off, storeAt sts (.n 0) off = false := fun off ↦
    List.any_eq_false.mpr fun s hs ↦ by
      have : Nat.beq 0 s.1 = false := by
        cases h : s.1 with
        | zero => exact absurd h (hsts s hs)
        | succ => rfl
      show (Nat.beq 0 s.1 && _) = true → False
      rw [this]; exact Bool.false_ne_true
  simp only [l0LoadsT, List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq] at ha
  rcases ha with rfl | rfl <;> exact h0 _

/-- **`level0_row`'s atoms before its store are no stores.** -/
theorem l0RowA_noStore {z : ℕ} {a : Atom} (ha : Stmt.atom a ∈ l0RowA z) :
    isStore l0RowSts a = false := by
  simp only [l0RowA, List.mem_append, List.mem_singleton, Stmt.atom.injEq] at ha
  rcases ha with ((h | h) | rfl) | h
  · exact not_store_of_noLoad (l0PrepT_noLoad z 2) _ h
  · exact not_store_of_noLoad (oqLeafT_noLoad _ _ _) _ h
  · rfl
  · obtain ⟨_, hl, h⟩ := List.mem_flatten.mp h
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hl
    rcases List.mem_append.mp h with h | h
    · exact l0LoadsT_noStore (by decide) h
    · exact not_store_of_noLoad (l0HalfT_noLoad _ _ _ _ _ _ _) _ h

/-- **`level0_rows`' atoms before its stores are no stores.** -/
theorem l0RowsA_noStore {z : ℕ} {a : Atom} (ha : Stmt.atom a ∈ l0RowsA z) :
    isStore l0RowsSts a = false := by
  simp only [l0RowsA, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    Stmt.atom.injEq] at ha
  rcases ha with ((((h | h) | h) | h) | rfl | rfl) | h
  · exact not_store_of_noLoad (l0PrepT_noLoad z 3) _ h
  · exact not_store_of_noLoad (oqLeafT_noLoad _ _ _) _ h
  · exact not_store_of_noLoad (l0PrepT_noLoad z _) _ h
  · exact not_store_of_noLoad (oqLeafT_noLoad _ _ _) _ h
  · rfl
  · rfl
  · obtain ⟨_, hl, h⟩ := List.mem_flatten.mp h
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hl
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · exact l0LoadsT_noStore (by decide) h
      · exact not_store_of_noLoad (l0HalfT_noLoad _ _ _ _ _ _ _) _ h
    · exact not_store_of_noLoad (l0HalfT_noLoad _ _ _ _ _ _ _) _ h

/-! ## An honest row in the frame -/

/-- The words a row's hint gives the cells from `b`: the row's words past its `z` zeros. -/
def l0Hint (z b : ℕ) (row : List K) : Val := fun v ↦ ofK (row.getD (z + (v.idx - b)) 0)

/-- **The row a frame holds** is the row its hint gave. -/
theorem l0Row_of_hint {z b : ℕ} {row : List K} (hlen : row.length = 64)
    (hzero : row.take z = List.replicate z 0)
    (hσ : ∀ j < l0N z, σ (.n (b + j)) = ofK (row.getD (z + j) 0)) : l0Row z b σ = row := by
  unfold l0Row
  conv_rhs => rw [← List.take_append_drop z row, hzero]
  congr 1
  refine List.ext_getElem (by simp [l0N, hlen]) fun j h1 h2 ↦ ?_
  simp only [List.getElem_map, List.getElem_range, List.getElem_drop]
  rw [hσ j (by simpa using h1), List.getD_eq_getElem _ _ (by simp at h2; omega)]
  simp

/-- **The entry a frame's row pops** is the row's. -/
theorem rowPop_of_hint {z b : ℕ} {row : List K} (hlen : row.length = 64)
    (hσ : ∀ j < l0N z, σ (.n (b + j)) = ofK (row.getD (z + j) 0)) :
    rowPop σ b (l0N z) = l0RowPop z row := by
  unfold rowPop l0RowPop
  congr 1
  refine List.ext_getElem (by simp [l0N, hlen]) fun j h1 h2 ↦ ?_
  simp only [List.getElem_map, List.getElem_range, List.getElem_drop]
  rw [hσ j (by simpa using h1), List.getD_eq_getElem _ _ (by simp at h2; omega)]

/-- **An honest row's fold**: at a row's atoms (its preparation, its rounds' loads and halves),
the row the frame holds `rw` and the rounds `coefs` holds, its fold at `x` is the honest one. Free
of the leaf hash. -/
theorem l0Fold_honest {z R F b r : ℕ} (hz : z < 32) {coefs x : V} {rw : List K}
    {rounds : List FoldRound} (hP : ∀ a, Stmt.atom a ∈ l0PrepT z b → a.Holds rd σ)
    (hLd : ∀ j < 6, ∀ a, Stmt.atom a ∈ l0LoadsT z R F coefs j → a.Holds rd σ)
    (hH : ∀ j < 6, ∀ a, Stmt.atom a ∈ l0HalfT z R F x b j r → a.Holds rd σ)
    (hrow : l0Row z b σ = rw) (hR : RoundsAt rd (σ coefs) rounds) (hrl : rounds.length = 6) :
    σ (.n (l0Val z R F r)) = foldRowE (lanesOf 1 rw) (σ x) rounds := by
  obtain ⟨hRA, hv⟩ := l0Fold_sound hz hLd hH (l0Prep_sound hz hP).1
  rw [hv, hrow, roundsAt_unique hRA hR (by simp [l0Rounds, hrl])]

/-! ## The words of the hints and the `KECCAK` outputs -/

/-- The words a row's leaf run is given: the row's past its zeros (`l0Hint`), and at the leaf
hash's last `KECCAK`'s outputs, from `kL`, the row's leaf digest. -/
def l0HD (z b : ℕ) (row : List K) (kL : ℕ) : Val := fun v ↦
  if v.idx = l0Dig kL then (digestHalves (merkleLeafDigest row)).1
  else if v.idx = l0Dig kL + 1 then (digestHalves (merkleLeafDigest row)).2
  else l0Hint z b row v

theorem l0Dig_eq (kL : ℕ) : l0Dig kL = kL + 8 := rfl

theorem l0Oq_chainLen : l0Oq.chainLen = 10 := rfl

theorem l0HD_lt {z b kL : ℕ} {row : List K} {v : V} (h : v.idx < kL) :
    l0HD z b row kL v = l0Hint z b row v := by
  rw [l0HD, ite_neg' (by rw [l0Dig_eq]; omega), ite_neg' (by rw [l0Dig_eq]; omega)]

theorem l0HD_dig {z b kL : ℕ} {row : List K} :
    l0HD z b row kL (.n (l0Dig kL)) = (digestHalves (merkleLeafDigest row)).1 ∧
      l0HD z b row kL (.n (l0Dig kL + 1)) = (digestHalves (merkleLeafDigest row)).2 := by
  refine ⟨ite_pos' rfl, ?_⟩
  rw [l0HD, ite_neg' (by show ¬ l0Dig kL + 1 = l0Dig kL; omega), ite_pos' rfl]

theorem l0Hint_inK (z b : ℕ) (row : List K) (v : V) : IsInK (l0Hint z b row v) :=
  (isInK_iff _).mpr ⟨_, rfl⟩

/-- **The leaf hash's last `KECCAK` outputs the digest's two cells** (the current `KECCAK` row:
the last block writes them). -/
theorem l0Leaf_outs (pk : ℕ → ℕ) (kL : ℕ) : ∃ ins tok i fl,
    Stmt.atom (.keccak ins tok [.n (l0Dig kL), .n (l0Dig kL + 1)] i fl) ∈ oqLeafT l0Oq pk kL := by
  unfold oqLeafT oqLastT
  rw [ite_neg' (by decide)]
  exact ⟨_, _, _, _, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))))⟩

/-- A block without `assert_in_k`. -/
def noInK (ss : List Stmt) : Bool := ss.all fun s ↦ match s with
  | .atom (.assertInK ..) => false
  | _ => true

theorem noInK_append (xs ys : List Stmt) : noInK (xs ++ ys) = (noInK xs && noInK ys) :=
  List.all_append

theorem noInK_flatten_map {α : Type} {f : α → List Stmt} : ∀ {l : List α},
    (∀ a ∈ l, noInK (f a) = true) → noInK (l.map f).flatten = true
  | [], _ => rfl
  | a :: l, h => by
    rw [List.map_cons, List.flatten_cons, noInK_append, h a (by simp),
      noInK_flatten_map fun b hb ↦ h b (by simp [hb])]
    rfl

theorem not_inK {ss : List Stmt} (h : noInK ss = true) {x y : V} :
    Stmt.atom (.assertInK x y) ∉ ss := fun hm ↦ by
  have := List.all_eq_true.mp h _ hm
  simp at this

theorem oqLeafT_noInK (s : Oq) (pk : ℕ → ℕ) (kL : ℕ) : noInK (oqLeafT s pk kL) = true := by
  unfold oqLeafT oqLastT
  rw [noInK_append, noInK_flatten_map fun _ _ ↦ rfl]
  dsimp only
  split <;> rfl

theorem l0HalfT_noInK (z R F : ℕ) (x : V) (b j r : ℕ) : noInK (l0HalfT z R F x b j r) = true := by
  unfold l0HalfT
  dsimp only
  rw [noInK_append, noInK_append, noInK_flatten_map fun _ _ ↦ rfl]
  split <;> rfl

/-- An `assert_in_k` of a row's preparation from `b` reads two of its hinted words. -/
def InPrep (z b : ℕ) (v : V) : Prop := b ≤ v.idx ∧ v.idx < l0P z b

theorem l0PrepT_inK {z b : ℕ} (hz : z < 32) {x y : V}
    (h : Stmt.atom (.assertInK x y) ∈ l0PrepT z b) : InPrep z b x ∧ InPrep z b y := by
  unfold l0PrepT at h
  simp only [List.mem_append] at h
  rcases h with ((h | h) | h) | h
  · simp [oqRowT] at h
  · obtain ⟨c, -, e⟩ := List.mem_map.mp h
    cases e
  · split at h
    · simp only [l0HalfPackT, List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq,
        reduceCtorEq, Atom.assertInK.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [InPrep, l0W, l0P, l0N]
      omega
    · simp at h
  · obtain ⟨_, hl, h⟩ := List.mem_flatten.mp h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
    have hi := List.mem_range.mp hi
    simp only [l0PackT, List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq,
      reduceCtorEq, Atom.assertInK.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [InPrep, l0W, l0P, l0N]
    omega

theorem l0RowT_inK {z : ℕ} (hz : z < 32) {x y : V} (h : Stmt.atom (.assertInK x y) ∈ l0RowT z) :
    InPrep z 2 x ∧ InPrep z 2 y := by
  simp only [l0RowT, l0RowA, List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · exact l0PrepT_inK hz h
  · exact absurd h (not_inK (oqLeafT_noInK _ _ _))
  · simp at h
  · obtain ⟨_, hl, h⟩ := List.mem_flatten.mp h
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hl
    rcases List.mem_append.mp h with h | h
    · simp [l0LoadsT] at h
    · exact absurd h (not_inK (l0HalfT_noInK _ _ _ _ _ _ _))
  · simp [l0RowE] at h

theorem l0RowsT_inK {z : ℕ} (hz : z < 32) {x y : V} (h : Stmt.atom (.assertInK x y) ∈ l0RowsT z) :
    (InPrep z 3 x ∧ InPrep z 3 y) ∨ (InPrep z (l0B1 z) x ∧ InPrep z (l0B1 z) y) := by
  simp only [l0RowsT, l0RowsA, List.mem_append] at h
  rcases h with (((((h | h) | h) | h) | h) | h) | h
  · exact Or.inl (l0PrepT_inK hz h)
  · exact absurd h (not_inK (oqLeafT_noInK _ _ _))
  · exact Or.inr (l0PrepT_inK hz h)
  · exact absurd h (not_inK (oqLeafT_noInK _ _ _))
  · simp at h
  · obtain ⟨_, hl, h⟩ := List.mem_flatten.mp h
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hl
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · simp [l0LoadsT] at h
      · exact absurd h (not_inK (l0HalfT_noInK _ _ _ _ _ _ _))
    · exact absurd h (not_inK (l0HalfT_noInK _ _ _ _ _ _ _))
  · simp [l0RowsE] at h

/-- The challenges' pointer of a row: in `K`, its twelve words readable in the region. -/
theorem l0_ptr {R : ℕ → Prop} {coefs : E} {rounds : List FoldRound}
    (hR : RoundsAt rd coefs rounds) (hrl : rounds.length = 6)
    (hreg : ∀ off < 12, ∃ i, coefs.limb 0 * addressOfIndex off = addressOfIndex i ∧ R i) :
    IsInK coefs ∧ ∀ off, 0 ≤ off → off < 12 → (rd (coefs.limb 0 * addressOfIndex off)).isSome ∧
      ∃ i, coefs.limb 0 * addressOfIndex off = addressOfIndex i ∧ R i := by
  refine ⟨(hR 0 (by omega)).1.1, fun off _ ho ↦ ⟨?_, hreg off ho⟩⟩
  obtain ⟨ha, hb⟩ := hR (off / 2) (by omega)
  rcases Nat.mod_two_eq_zero_or_one off with h | h
  · rw [show off = 2 * (off / 2) by omega, ha.2]; rfl
  · rw [show off = 2 * (off / 2) + 1 by omega, hb.2]; rfl

/-- A query's pointer of a row: in `K`, its point readable in the region. -/
theorem l0_qptr {R : ℕ → Prop} {query x : E} (hx : LoadHolds rd query 0 x)
    (hreg : ∃ i, query.limb 0 * addressOfIndex 0 = addressOfIndex i ∧ R i) :
    IsInK query ∧ ∀ off, 0 ≤ off → off < 1 → (rd (query.limb 0 * addressOfIndex off)).isSome ∧
      ∃ i, query.limb 0 * addressOfIndex off = addressOfIndex i ∧ R i := by
  refine ⟨hx.1, fun off _ ho ↦ ?_⟩
  obtain rfl : off = 0 := by omega
  exact ⟨by rw [hx.2]; rfl, hreg⟩

/-! ## The rows' functions -/

variable {row rows : List FnId} {R : ℕ → Prop} {z : ℕ} {coefs : E} {rounds : List FoldRound}

/-- `level0_row`'s body: its atoms, its store and two copies, the return. -/
theorem l0RowT_eq (z : ℕ) : ∃ tl vs0, l0RowT z = (l0RowA z ++ tl) ++ [.ret vs0] ∧
    noWit tl = true ∧ AllAtoms tl := by
  unfold l0RowT l0RowE
  dsimp only
  exact ⟨[_, _, _], _, by rw [List.append_assoc]; rfl, rfl, by l0_atoms⟩

/-- `level0_rows`' body: its atoms, its two stores and four copies, the return. -/
theorem l0RowsT_eq (z : ℕ) : ∃ tl vs0, l0RowsT z = (l0RowsA z ++ tl) ++ [.ret vs0] ∧
    noWit tl = true ∧ AllAtoms tl := by
  unfold l0RowsT l0RowsE
  dsimp only
  exact ⟨[_, _, _, _, _, _], _, by rw [List.append_assoc]; rfl, rfl, by l0_atoms⟩

/-- **`level0_row`'s specialization at `z`, placed, popping its row**: on an honest row, its point
at its query's cell `0` and its fold at the query's cell `qFold`, both cells in the region, it
returns the row's leaf digest; every node satisfies `Q` given at its row and leaf digest. -/
theorem l0Row_relAtInP (hfree : rd.free = true) (hP : coreProgram.Wf) (hrun : L0RunOk)
    (hz : z < l0Zeros) (hfn : L0FnsP coreProgram row rows z) {query x : E} {rw : List K}
    (hlen : rw.length = 64) (hzero : rw.take z = List.replicate z 0) (hR : RoundsAt rd coefs rounds)
    (hrl : rounds.length = 6)
    (hreg : ∀ off < 12, ∃ i, coefs.limb 0 * addressOfIndex off = addressOfIndex i ∧ R i)
    (hx : LoadHolds rd query 0 x) (hv : LoadHolds rd query qFold (foldRowE (lanesOf 1 rw) x rounds))
    (hqreg : ∀ off, off = 0 ∨ off = qFold →
      ∃ i, query.limb 0 * addressOfIndex off = addressOfIndex i ∧ R i) {Q : FnId → Val → Prop}
    (hQ : ∀ τ : Val, l0Row z 2 τ = rw →
      (τ (.n (l0Dig (l0K1 z 2))), τ (.n (l0Dig (l0K1 z 2) + 1))) = digestHalves (merkleLeafDigest rw) →
      Q (row.getD z 1) τ) (fp : ℕ) :
    RelAtInPE coreProgram fs cert rd Q R (fun _ ↦ False) fp (fs (row.getD z 1)) (row.getD z 1)
      [coefs, query] [(digestHalves (merkleLeafDigest rw)).1, (digestHalves (merkleLeafDigest rw)).2]
      [l0RowPop z rw] := by
  obtain ⟨fr, -, hfr, hpr, hbr, -⟩ := hfn
  have hz32 : z < 32 := hz
  have hPK : l0P z 2 ≤ l0K1 z 2 := by unfold l0K1 l0Q; omega
  -- the frame's row is the honest one, at a valuation whose hints are the row's
  have hcells : ∀ τ : Val, (∀ s cells, Stmt.atom (.hint (.witness s (.stack cells))) ∈ l0RowT z →
      ∀ v ∈ cells, τ v = l0HD z 2 rw (l0K1 z 2) v) →
      ∀ j < l0N z, τ (.n (2 + j)) = ofK (rw.getD (z + j) 0) := fun τ hH j hj ↦ by
    rw [hH _ _ (List.mem_append_left _ (mem_l0RowA_prep (mem_l0PrepT_row z 2))) (.n (2 + j))
      (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩),
      l0HD_lt (show 2 + j < l0K1 z 2 by unfold l0P at hPK; omega)]
    show ofK (rw.getD (z + (2 + j - 2)) 0) = _
    rw [Nat.add_sub_cancel_left]
  -- the fold, from the atoms before the store
  have hfold : ∀ τ : Val, τ (.n 0) = coefs → τ (.n 1) = query →
      (∀ a, Stmt.atom a ∈ l0RowA z → a.Holds rd τ) →
      (∀ j < l0N z, τ (.n (2 + j)) = ofK (rw.getD (z + j) 0)) →
      τ (.n (l0Val z 1 (l0F1 z) 0)) = foldRowE (lanesOf 1 rw) x rounds := fun τ h0 h1 hA hc ↦ by
    have hxτ : LoadHolds rd query 0 (τ (.n (l0X1 z))) := h1 ▸ hA _ (mem_l0RowA_point z)
    rw [l0Fold_honest hz32 (fun a ha ↦ hA a (mem_l0RowA_prep ha))
      (fun j hj a ha ↦ hA a (mem_l0RowA_round hj (List.mem_append_left _ ha)))
      (fun j hj a ha ↦ hA a (mem_l0RowA_round hj (List.mem_append_right _ ha)))
      (l0Row_of_hint hlen hzero hc) (by rw [h0]; exact hR) hrl, loadHolds_unique hxτ hx]
  obtain ⟨τ, es, vs, hp, hw, hA, hH, hO, hrel⟩ := relAtInP_of_run (fs := fs) (cert := cert)
    (rd := rd) hfree hP hfr (spec := l0RowSpec) (sts := l0RowSts) (k := 2) (by rw [hpr]; rfl)
    (by rw [hbr]; exact (hrun z hz).1) (by decide) (by decide) (R := R) (args := [coefs, query])
    rfl (h := l0HD z 2 rw (l0K1 z 2))
    (fun x y hm ↦ by
      rw [hbr] at hm
      obtain ⟨⟨-, hx1⟩, ⟨-, hy1⟩⟩ := l0RowT_inK hz32 hm
      rw [l0HD_lt (by omega), l0HD_lt (by omega)]
      exact ⟨l0Hint_inK _ _ _ _, l0Hint_inK _ _ _ _⟩)
    (fun q hq ↦ by
      simp only [l0RowSpec, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact l0_ptr hR hrl hreg
      · exact l0_qptr hx (hqreg 0 (Or.inl rfl)))
    (fun s hs ↦ by
      obtain rfl : s = (1, qFold) := by simpa [l0RowSts] using hs
      exact hqreg qFold (Or.inr rfl))
    (fun τ hp hns hH a ha hs ↦ by
      rw [hpr] at hp
      simp only [l0RowParams, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp
      rw [hbr] at ha hns hH
      rcases List.mem_append.mp ha with ha | ha
      · rw [l0RowA_noStore ha] at hs; cases hs
      · simp only [l0RowE, List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq,
          reduceCtorEq] at ha
        rcases ha with rfl | rfl | rfl
        · show LoadHolds rd (τ (.n 1)) qFold (τ (.n (l0Val z 1 (l0F1 z) 0)))
          rw [hp.2, hfold τ hp.1 hp.2 (fun b hb ↦ hns b (List.mem_append_left _ hb)
            (l0RowA_noStore hb)) (hcells τ hH)]
          exact hv
        · cases hs
        · cases hs) fp
  rw [hpr] at hp
  simp only [l0RowParams, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp
  rw [hbr] at hw hA hH hO
  have hc := hcells τ hH
  -- the leaf digest: the last `KECCAK`'s outputs
  obtain ⟨ins, tok, i, fl, hk⟩ := l0Leaf_outs (l0Pk z 2) (l0K1 z 2)
  have hk' := List.mem_append_left (l0RowE z) (mem_l0RowA_leaf hk)
  have hd0 : τ (.n (l0Dig (l0K1 z 2))) = (digestHalves (merkleLeafDigest rw)).1 := by
    rw [hO _ _ _ _ _ hk' _ (by simp)]; exact l0HD_dig.1
  have hd1 : τ (.n (l0Dig (l0K1 z 2) + 1)) = (digestHalves (merkleLeafDigest rw)).2 := by
    rw [hO _ _ _ _ _ hk' _ (by simp)]; exact l0HD_dig.2
  replace hrel := hrel Q (hQ τ (l0Row_of_hint hlen hzero hc) (by rw [hd0, hd1]))
  -- the pops and the returned values
  obtain ⟨tl, vs0, hbody, hnw, hat⟩ := l0RowT_eq z
  obtain ⟨es', hw', -, hps⟩ := retPops_of_fallPops (rd := rd) (σ := τ) (vs := vs0)
    ((l0RowA_fallPops z).append (fallPops_noWit τ hnw))
  rw [← hbody, hw] at hw'
  obtain ⟨rfl, rfl⟩ : es = es' ∧ vs = vs0 := by simpa using hw'
  have hH' : Stmt.HoldsList (fun _ _ _ ↦ True) rd τ (l0RowT z) False (fun rs ↦ rs = vs.map τ) := by
    rw [hbody, holdsList_append, holdsList_atoms (allAtoms_append (l0RowA_atoms z) hat)]
    exact ⟨fun a ha ↦ hA a (by rw [hbody]; exact List.mem_append_left _ ha), rfl⟩
  unfold l0RowT at hH'
  rw [holdsList_append, holdsList_atoms (l0RowA_atoms z)] at hH'
  simp only [l0RowE, Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons, List.map_nil] at hH'
  obtain ⟨-, -, c0, c1, hret⟩ := hH'
  rw [← hret, c0, c1, hd0, hd1, hps, List.append_nil, rowPop_of_hint hlen hc] at hrel
  exact hrel

/-- The words `level0_rows`' leaf runs are given: the first row's below `l0B1 z`, the second's
from it. -/
def l0HD2 (z : ℕ) (r0 r1 : List K) : Val :=
  fun v ↦ if v.idx < l0B1 z then l0HD z 3 r0 (l0K1 z 3) v else l0HD z (l0B1 z) r1 (l0K1 z (l0B1 z)) v

/-- **`level0_rows`' specialization at `z`, placed, popping its two rows**: on honest rows, each
one's point at its query's cell `0` and its fold at that query's cell `qFold`, the cells in the
region, it returns the rows' leaf digests; every node satisfies `Q` given at its rows and leaf digests. -/
theorem l0Rows_relAtInP (hfree : rd.free = true) (hP : coreProgram.Wf) (hrun : L0RunOk)
    (hz : z < l0Zeros) (hfn : L0FnsP coreProgram row rows z) {qa qb x0 x1 : E} {r0 r1 : List K}
    (hl0 : r0.length = 64) (hz0 : r0.take z = List.replicate z 0) (hl1 : r1.length = 64)
    (hz1 : r1.take z = List.replicate z 0) (hR : RoundsAt rd coefs rounds)
    (hrl : rounds.length = 6)
    (hreg : ∀ off < 12, ∃ i, coefs.limb 0 * addressOfIndex off = addressOfIndex i ∧ R i)
    (hx0 : LoadHolds rd qa 0 x0) (hv0 : LoadHolds rd qa qFold (foldRowE (lanesOf 1 r0) x0 rounds))
    (hx1 : LoadHolds rd qb 0 x1) (hv1 : LoadHolds rd qb qFold (foldRowE (lanesOf 1 r1) x1 rounds))
    (hqa : ∀ off, off = 0 ∨ off = qFold →
      ∃ i, qa.limb 0 * addressOfIndex off = addressOfIndex i ∧ R i)
    (hqb : ∀ off, off = 0 ∨ off = qFold →
      ∃ i, qb.limb 0 * addressOfIndex off = addressOfIndex i ∧ R i) {Q : FnId → Val → Prop}
    (hQ : ∀ τ : Val, l0Row z 3 τ = r0 →
      (τ (.n (l0Dig (l0K1 z 3))), τ (.n (l0Dig (l0K1 z 3) + 1))) = digestHalves (merkleLeafDigest r0) →
      l0Row z (l0B1 z) τ = r1 →
      (τ (.n (l0Dig (l0K1 z (l0B1 z)))), τ (.n (l0Dig (l0K1 z (l0B1 z)) + 1))) =
        digestHalves (merkleLeafDigest r1) → Q (rows.getD z 1) τ) (fp : ℕ) :
    RelAtInPE coreProgram fs cert rd Q R (fun _ ↦ False) fp (fs (rows.getD z 1)) (rows.getD z 1)
      [coefs, qa, qb] [(digestHalves (merkleLeafDigest r0)).1,
        (digestHalves (merkleLeafDigest r0)).2, (digestHalves (merkleLeafDigest r1)).1,
        (digestHalves (merkleLeafDigest r1)).2] [l0RowPop z r0, l0RowPop z r1] := by
  obtain ⟨-, frs, -, -, -, hfr, hpr, hbr⟩ := hfn
  have hz32 : z < 32 := hz
  have hPK : ∀ b, l0P z b ≤ l0K1 z b := fun b ↦ by unfold l0K1 l0Q; omega
  have hb1 : l0B1 z = l0K1 z 3 + 10 := rfl
  have hK3 := hPK 3
  have hKB := hPK (l0B1 z)
  unfold l0P l0N at hK3 hKB
  -- the frame's rows are the honest ones, at a valuation whose hints are the rows'
  have hcells : ∀ τ : Val, (∀ s cells, Stmt.atom (.hint (.witness s (.stack cells))) ∈ l0RowsT z →
      ∀ v ∈ cells, τ v = l0HD2 z r0 r1 v) →
      (∀ j < l0N z, τ (.n (3 + j)) = ofK (r0.getD (z + j) 0)) ∧
        ∀ j < l0N z, τ (.n (l0B1 z + j)) = ofK (r1.getD (z + j) 0) := fun τ hH ↦ by
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · rw [hH _ _ (List.mem_append_left _ (mem_l0RowsA_prep0 (mem_l0PrepT_row z 3))) (.n (3 + j))
        (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)]
      unfold l0N at hj
      show (if 3 + j < l0B1 z then _ else _) = _
      rw [ite_pos' (by omega), l0HD_lt (show 3 + j < l0K1 z 3 by omega)]
      show ofK (r0.getD (z + (3 + j - 3)) 0) = _
      rw [Nat.add_sub_cancel_left]
    · rw [hH _ _ (List.mem_append_left _ (mem_l0RowsA_prep1 (mem_l0PrepT_row z (l0B1 z))))
        (.n (l0B1 z + j)) (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)]
      unfold l0N at hj
      show (if l0B1 z + j < l0B1 z then _ else _) = _
      rw [ite_neg' (by omega), l0HD_lt (show l0B1 z + j < l0K1 z (l0B1 z) by omega)]
      show ofK (r1.getD (z + (l0B1 z + j - l0B1 z)) 0) = _
      rw [Nat.add_sub_cancel_left]
  -- the folds, from the atoms before the stores
  have hfold : ∀ τ : Val, τ (.n 0) = coefs → τ (.n 1) = qa → τ (.n 2) = qb →
      (∀ a, Stmt.atom a ∈ l0RowsA z → a.Holds rd τ) →
      (∀ j < l0N z, τ (.n (3 + j)) = ofK (r0.getD (z + j) 0)) →
      (∀ j < l0N z, τ (.n (l0B1 z + j)) = ofK (r1.getD (z + j) 0)) →
      τ (.n (l0Val z 2 (l0F2 z) 0)) = foldRowE (lanesOf 1 r0) x0 rounds ∧
        τ (.n (l0Val z 2 (l0F2 z) 1)) = foldRowE (lanesOf 1 r1) x1 rounds :=
    fun τ h0 h1 h2 hA hc0 hc1 ↦ by
      have hxa : LoadHolds rd qa 0 (τ (.n (l0X2 z))) :=
        h1 ▸ hA _ (mem_l0RowsA_points (List.mem_cons_self ..))
      have hxb : LoadHolds rd qb 0 (τ (.n (l0X2 z + 1))) :=
        h2 ▸ hA _ (mem_l0RowsA_points (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      have hRτ : RoundsAt rd (τ (.n 0)) rounds := by rw [h0]; exact hR
      refine ⟨?_, ?_⟩
      · rw [l0Fold_honest hz32 (fun a ha ↦ hA a (mem_l0RowsA_prep0 ha))
          (fun j hj a ha ↦ hA a (mem_l0RowsA_round hj
            (List.mem_append_left _ (List.mem_append_left _ ha))))
          (fun j hj a ha ↦ hA a (mem_l0RowsA_round hj
            (List.mem_append_left _ (List.mem_append_right _ ha))))
          (l0Row_of_hint hl0 hz0 hc0) hRτ hrl, loadHolds_unique hxa hx0]
      · rw [l0Fold_honest hz32 (fun a ha ↦ hA a (mem_l0RowsA_prep1 ha))
          (fun j hj a ha ↦ hA a (mem_l0RowsA_round hj
            (List.mem_append_left _ (List.mem_append_left _ ha))))
          (fun j hj a ha ↦ hA a (mem_l0RowsA_round hj (List.mem_append_right _ ha)))
          (l0Row_of_hint hl1 hz1 hc1) hRτ hrl, loadHolds_unique hxb hx1]
  obtain ⟨τ, es, vs, hp, hw, hA, hH, hO, hrel⟩ := relAtInP_of_run (fs := fs) (cert := cert)
    (rd := rd) hfree hP hfr (spec := l0RowsSpec) (sts := l0RowsSts) (k := 3) (by rw [hpr]; rfl)
    (by rw [hbr]; exact (hrun z hz).2) (by decide) (by decide) (R := R) (args := [coefs, qa, qb])
    rfl (h := l0HD2 z r0 r1)
    (fun x y hm ↦ by
      rw [hbr] at hm
      have one : ∀ v : V, InPrep z 3 v ∨ InPrep z (l0B1 z) v → IsInK (l0HD2 z r0 r1 v) :=
        fun v hv ↦ by
          unfold l0HD2
          unfold InPrep l0P l0N at hv
          rcases hv with ⟨-, h⟩ | ⟨h1, h2⟩
          · rw [ite_pos' (by omega), l0HD_lt (by omega)]; exact l0Hint_inK _ _ _ _
          · rw [ite_neg' (by omega), l0HD_lt (by omega)]; exact l0Hint_inK _ _ _ _
      rcases l0RowsT_inK hz32 hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨one x (Or.inl h1), one y (Or.inl h2)⟩
      · exact ⟨one x (Or.inr h1), one y (Or.inr h2)⟩)
    (fun q hq ↦ by
      simp only [l0RowsSpec, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact l0_ptr hR hrl hreg
      · exact l0_qptr hx0 (hqa 0 (Or.inl rfl))
      · exact l0_qptr hx1 (hqb 0 (Or.inl rfl)))
    (fun s hs ↦ by
      simp only [l0RowsSts, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact hqa qFold (Or.inr rfl)
      · exact hqb qFold (Or.inr rfl))
    (fun τ hp hns hH a ha hs ↦ by
      rw [hpr] at hp
      simp only [l0RowsParams, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp
      rw [hbr] at ha hns hH
      rcases List.mem_append.mp ha with ha | ha
      · rw [l0RowsA_noStore ha] at hs; cases hs
      · have hvals := hfold τ hp.1 hp.2.1 hp.2.2 (fun b hb ↦ hns b (List.mem_append_left _ hb)
          (l0RowsA_noStore hb)) (hcells τ hH).1 (hcells τ hH).2
        simp only [l0RowsE, List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq,
          reduceCtorEq] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
        · show LoadHolds rd (τ (.n 1)) qFold (τ (.n (l0Val z 2 (l0F2 z) 0)))
          rw [hp.2.1, hvals.1]
          exact hv0
        · show LoadHolds rd (τ (.n 2)) qFold (τ (.n (l0Val z 2 (l0F2 z) 1)))
          rw [hp.2.2, hvals.2]
          exact hv1
        all_goals cases hs) fp
  rw [hpr] at hp
  simp only [l0RowsParams, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp
  rw [hbr] at hw hA hH hO
  obtain ⟨hc0, hc1⟩ := hcells τ hH
  -- the leaf digests: each leaf hash's last `KECCAK`'s outputs
  obtain ⟨_, _, _, _, hk0⟩ := l0Leaf_outs (l0Pk z 3) (l0K1 z 3)
  obtain ⟨_, _, _, _, hk1⟩ := l0Leaf_outs (l0Pk z (l0B1 z)) (l0K1 z (l0B1 z))
  have hk0' := List.mem_append_left (l0RowsE z) (mem_l0RowsA_leaf0 hk0)
  have hk1' := List.mem_append_left (l0RowsE z) (mem_l0RowsA_leaf1 hk1)
  have hD0 : l0Dig (l0K1 z 3) + 1 < l0B1 z := by rw [l0Dig_eq, hb1]; omega
  have ha0 : τ (.n (l0Dig (l0K1 z 3))) = (digestHalves (merkleLeafDigest r0)).1 := by
    rw [hO _ _ _ _ _ hk0' _ (by simp)]
    show (if l0Dig (l0K1 z 3) < l0B1 z then _ else _) = _
    rw [ite_pos' (by omega)]; exact l0HD_dig.1
  have ha1 : τ (.n (l0Dig (l0K1 z 3) + 1)) = (digestHalves (merkleLeafDigest r0)).2 := by
    rw [hO _ _ _ _ _ hk0' _ (by simp)]
    show (if l0Dig (l0K1 z 3) + 1 < l0B1 z then _ else _) = _
    rw [ite_pos' hD0]; exact l0HD_dig.2
  have hb0 : τ (.n (l0Dig (l0K1 z (l0B1 z)))) = (digestHalves (merkleLeafDigest r1)).1 := by
    rw [hO _ _ _ _ _ hk1' _ (by simp)]
    show (if l0Dig (l0K1 z (l0B1 z)) < l0B1 z then _ else _) = _
    rw [ite_neg' (by rw [l0Dig_eq]; omega)]; exact l0HD_dig.1
  have hb1' : τ (.n (l0Dig (l0K1 z (l0B1 z)) + 1)) = (digestHalves (merkleLeafDigest r1)).2 := by
    rw [hO _ _ _ _ _ hk1' _ (by simp)]
    show (if l0Dig (l0K1 z (l0B1 z)) + 1 < l0B1 z then _ else _) = _
    rw [ite_neg' (by rw [l0Dig_eq]; omega)]; exact l0HD_dig.2
  replace hrel := hrel Q (hQ τ (l0Row_of_hint hl0 hz0 hc0) (by rw [ha0, ha1]) (l0Row_of_hint hl1 hz1 hc1)
    (by rw [hb0, hb1']))
  -- the pops and the returned values
  obtain ⟨tl, vs0, hbody, hnw, hat⟩ := l0RowsT_eq z
  obtain ⟨es', hw', -, hps⟩ := retPops_of_fallPops (rd := rd) (σ := τ) (vs := vs0)
    ((l0RowsA_fallPops z).append (fallPops_noWit τ hnw))
  rw [← hbody, hw] at hw'
  obtain ⟨rfl, rfl⟩ : es = es' ∧ vs = vs0 := by simpa using hw'
  have hH' : Stmt.HoldsList (fun _ _ _ ↦ True) rd τ (l0RowsT z) False (fun rs ↦ rs = vs.map τ) := by
    rw [hbody, holdsList_append, holdsList_atoms (allAtoms_append (l0RowsA_atoms z) hat)]
    exact ⟨fun a ha ↦ hA a (by rw [hbody]; exact List.mem_append_left _ ha), rfl⟩
  unfold l0RowsT at hH'
  rw [holdsList_append, holdsList_atoms (l0RowsA_atoms z)] at hH'
  simp only [l0RowsE, Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons, List.map_nil] at hH'
  obtain ⟨-, -, -, c0, c1, c2, c3, hret⟩ := hH'
  rw [← hret, c0, c1, c2, c3, ha0, ha1, hb0, hb1', hps, List.append_nil, rowPop_of_hint hl0 hc0,
    rowPop_of_hint hl1 hc1] at hrel
  exact hrel

/-! ## A callee's frame -/

/-- One entered callee, placed, every node satisfying `Q`, is its caller's callees. -/
theorem kidsFromInPE_one {P : Program} {Q : FnId → Val → Prop} {R Rk : ℕ → Prop} {c : Call} {b m : ℕ}
    {p : List Pop} (hR : ∀ i, Rk i → R i) (ht : c.taken = true)
    (h : RelAtInPE P fs cert rd Q Rk (fun _ ↦ False) b m c.f (c.args.map σ) (c.rets.map σ) p) :
    KidsFromInPE P fs cert rd σ Q R (fun _ ↦ False) [c] [p] b m (fun _ ↦ False) := by
  refine ⟨m, 0, Rk, fun _ ↦ False, rfl, fun i hi ↦ Or.inl (hR i hi), ?_, rfl, fun _ h ↦ h.elim⟩
  rw [ite_eq_left ht]
  exact h

end
end LeanVM.Guest.B1
