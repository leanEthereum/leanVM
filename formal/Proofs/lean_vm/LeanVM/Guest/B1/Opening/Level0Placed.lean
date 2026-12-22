/-
  LeanVM.Guest.B1.Opening.Level0Placed

  `level0_row` and `level0_rows` placed with their pops (`RelAtInP`): each row pops its words past
  its zero lanes.
-/

module

public import LeanVM.Guest.B1.Opening.Level0Fns
public import LeanVM.Guest.B1.Opening.LeafPops
public import LeanVM.Guest.B1.Main.RelAtInP
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.PartialEquiv
import LeanVM.Guest.B1.Sig.BlockPops

/-!
# The level-0 rows, placed

* `relAtInP_of_run`: a leaf run (`runOk`) placed on its frame alone, at a valuation satisfying its
  atoms from the hints' words, its loads and stores in the caller's region, its stores holding
  once its other atoms do;
* `l0RowA_noStore`, `l0RowsA_noStore`: a body's atoms but its stores are no stores;
* `l0Row_relAtInP`, `l0Rows_relAtInP`: a specialization on an honest row (`64` words, `z` leading
  zeros), the eq table at `eqw` and its fold at the query's cell `qFold`, returns the row's leaf
  digest, popping its words past the zeros (`l0RowPop`).
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

/-- A list literal of atoms. -/
local macro "l0_atoms" : tactic => `(tactic| (repeat' apply allAtoms_cons) <;> exact allAtoms_nil)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ} {rd : Reader} {σ : Val}

/-! ## A leaf run, placed -/

/-- **A leaf run, placed** on its frame: on arguments whose pointers `spec` names are in `K` and
readable in the region `R`, the cells `sts` names in `R`, a valuation satisfies its atoms, its
hinted cells holding `h`'s words, when its stores hold at every valuation on those arguments and
hints that satisfies its other atoms. -/
theorem relAtInP_of_run {P : Program} (hP : P.Wf) {f : FnId} {fn : Fn} (hf : P.find? f = some fn)
    {spec : List (ℕ × ℕ × ℕ)} {sts : List (ℕ × ℕ)} {k : ℕ}
    (hpar : fn.params = (List.range k).map V.n) (hok : runOk spec sts fn.body k [] [] [] = true)
    (hspk : ∀ q ∈ spec, q.1 < k) (hstk : ∀ s ∈ sts, s.1 < k) {R : ℕ → Prop}
    {args : List E} (hargs : args.length = k) {h : Val} (hK : ∀ v, IsInK (h v))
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
      RelAtInP P fs cert rd R (fun _ ↦ False) fp (fs f) f args (vs.map τ) (evPops rd τ es) := by
  obtain ⟨A, vs, hbody, hA⟩ := runOk_atoms _ _ _ _ _ hok
  have hI : RunInv rd spec sts [] [] [] k (fun v ↦ args.getD v.idx 0) :=
    ⟨hspk, hstk, fun q hq ↦ ⟨(hptr q hq).1, fun off hlo hhi ↦ ((hptr q hq).2 off hlo hhi).1⟩,
      fun r hr ↦ absurd hr (by simp), fun j hj ↦ absurd hj (by simp), fun r hr ↦ absurd hr (by simp)⟩
  obtain ⟨τ, h1, h2, h3⟩ := exists_run hK fn.body k [] [] [] _ hok hI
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
    obtain ⟨k', hs', zs', ts', hk⟩ := hA a ha
    rw [(atomOk_kind hk).1]; rfl
  have hal : allocs τ (A.map Ev.atom) = [] := allocs_atoms τ hno
  have hrel := relAtInP_of_walk (P := P) (fs := fs) (cert := cert) (σ := τ) (rd := rd) hP (R := R)
    (D := fun _ ↦ False) (Dk := fun _ ↦ False) (fp := fp) (N := 0) (pss := [])
    (ps := evPops rd τ (A.map Ev.atom)) hf (Or.inr (calls_atoms A)) hp hw rfl
    (holds_atoms fun a ha ↦ hall a (by rw [hbody]; simp [ha]))
    (by rw [allocDsts_atoms hno, hal]; rfl)
    (fun q hq ↦ by
      rw [addrs_atoms] at hq
      obtain ⟨a, ha, he⟩ := List.mem_filterMap.mp hq
      obtain ⟨k', hs', zs', ts', hk⟩ := hA a ha
      rw [(atomOk_kind hk).2.1] at he
      cases he)
    (by rw [calls_atoms]; exact ⟨rfl, fun _ h ↦ h⟩)
    (fun B hB ↦ by
      rw [loadAddrs_atoms] at hB
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hB
      obtain ⟨a, ha, he⟩ := List.mem_filterMap.mp hq
      obtain ⟨k', hs', zs', ts', hk⟩ := hA a ha
      rcases (atomOk_kind hk).2.2 q he with ⟨r, hr, e1, e2, e3⟩ | ⟨s, hs, e1, e2⟩
      · rw [e1, h1 r.1 (hspk r hr)]
        obtain ⟨i, hi, hR⟩ := ((hptr r hr).2 q.2 e2 e3).2
        exact ⟨i, hi, Or.inr (Or.inl hR)⟩
      · rw [e1, e2, h1 s.1 (hstk s hs)]
        obtain ⟨i, hi, hR⟩ := hsreg s hs
        exact ⟨i, hi, Or.inr (Or.inl hR)⟩)
    (fun _ h ↦ h.elim) (splice_nil_of_calls _ (calls_atoms A))
  rw [hal] at hrel
  exact ⟨τ, _, vs, hp, hw, hall, h3, by simpa using hrel⟩

/-! ## The rows' pops -/

/-- **A row's entry**: its words past its `z` zeros, one `merkle_leaf_rows` entry. -/
def l0RowPop (z : ℕ) (row : List K) : Pop := ("merkle_leaf_rows", (row.drop z).map ofK)

theorem l0PrepT_fallPops (z b : ℕ) : FallPops rd σ (l0PrepT z b) [rowPop σ b (l0N z)] := by
  unfold l0PrepT
  refine Sig.FallPops.congr_pops ((((FallPops.atom _).append (fallPops_noWit σ ?_)).append
    (fallPops_noWit σ ?_)).append (fallPops_noWit σ (noWit_flatten_map fun _ _ ↦ rfl))) ?_
  · exact noWit_iff.mpr fun s hs ↦ by obtain ⟨c, -, rfl⟩ := List.mem_map.mp hs; rfl
  · split <;> rfl
  · simp [Atom.pops, Hint.pops, Dest.words, rowPop]

theorem l0RowA_fallPops (z : ℕ) : FallPops rd σ (l0RowA z) [rowPop σ 2 (l0N z)] := by
  unfold l0RowA l0DotT
  dsimp only
  exact Sig.FallPops.congr_pops (((((l0PrepT_fallPops z 2).append (fallPops_noWit σ (ss := oqPadT _) rfl)).append
    (fallPops_noWit σ (oqLeafT_noWit _ _ _ _))).append (fallPops_noWit σ (dotT_noWit _ _ _ _))).append
    (fallPops_noWit σ (ss := [_]) rfl)) (by simp)

theorem l0RowsA_fallPops (z : ℕ) :
    FallPops rd σ (l0RowsA z) [rowPop σ 3 (l0N z), rowPop σ (l0B1 z) (l0N z)] := by
  unfold l0RowsA l0DotT
  dsimp only
  exact Sig.FallPops.congr_pops (((((((((l0PrepT_fallPops z 3).append
    (fallPops_noWit σ (ss := oqPadT _) rfl)).append
    (fallPops_noWit σ (oqLeafT_noWit _ _ _ _))).append (l0PrepT_fallPops z (l0B1 z))).append
    (fallPops_noWit σ (oqLeafT_noWit _ _ _ _))).append (fallPops_noWit σ (dotT_noWit _ _ _ _))).append
    (fallPops_noWit σ (ss := [_]) rfl)).append (fallPops_noWit σ (dotT_noWit _ _ _ _))).append
    (fallPops_noWit σ (ss := [_]) rfl)) (by simp)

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

theorem oqXorT_noLoad (s : Oq) (pk : ℕ → ℕ) (pr kL k c : ℕ) :
    noLoad (oqXorT s pk pr kL k c) = true := by
  unfold oqXorT; dsimp only; split_ifs <;> rfl

theorem oqLeafT_noLoad (s : Oq) (pk : ℕ → ℕ) (pr kL : ℕ) : noLoad (oqLeafT s pk pr kL) = true :=
  noLoad_flatten_map fun k _ ↦ by
    unfold oqBlockT
    split_ifs
    · rfl
    · rw [noLoad_append, noLoad_flatten_map fun c _ ↦ oqXorT_noLoad s pk pr kL k c]; rfl

/-- A read through the eq table's pointer, parameter `0`, is no store of a query's cell. -/
theorem eqw_noStore {sts : List (ℕ × ℕ)} (hsts : ∀ s ∈ sts, s.1 ≠ 0) {d : V} {off : ℕ} :
    isStore sts (.load d (.n 0) off) = false :=
  List.any_eq_false.mpr fun s hs ↦ by
    have : Nat.beq 0 s.1 = false := by
      cases h : s.1 with
      | zero => exact absurd h (hsts s hs)
      | succ => rfl
    show (Nat.beq 0 s.1 && _) = true → False
    rw [this]; exact Bool.false_ne_true

/-- A dot product's atoms are no stores of a query's cell. -/
theorem dotT_noStore {D : ℕ} {v : ℕ → ℕ} {n : ℕ} {sts : List (ℕ × ℕ)} (hsts : ∀ s ∈ sts, s.1 ≠ 0)
    {a : Atom} (ha : Stmt.atom a ∈ dotT (.n 0) D v n) : isStore sts a = false := by
  obtain ⟨_, hl, h⟩ := List.mem_flatten.mp ha
  obtain ⟨l, -, rfl⟩ := List.mem_map.mp hl
  unfold dotStepT at h
  split at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq] at h <;>
    rcases h with rfl | rfl | rfl <;> first | rfl | exact eqw_noStore hsts

/-- **`level0_row`'s atoms but its store are no stores.** -/
theorem l0RowA_noStore {z : ℕ} {a : Atom} (ha : Stmt.atom a ∈ l0RowA z)
    (hne : a ≠ .load (.n (l0Val z (l0F1 z))) (.n 1) qFold) : isStore l0RowSts a = false := by
  simp only [l0RowA, List.mem_append, List.mem_singleton, Stmt.atom.injEq] at ha
  rcases ha with (((h | h) | h) | h) | rfl
  · exact not_store_of_noLoad (l0PrepT_noLoad z 2) _ h
  · exact not_store_of_noLoad (ss := oqPadT _) rfl _ h
  · exact not_store_of_noLoad (oqLeafT_noLoad _ _ _ _) _ h
  · exact dotT_noStore (by native_decide) h
  · exact absurd rfl hne

/-- **`level0_rows`' atoms but its stores are no stores.** -/
theorem l0RowsA_noStore {z : ℕ} {a : Atom} (ha : Stmt.atom a ∈ l0RowsA z)
    (hne0 : a ≠ .load (.n (l0Val z (l0F2 z))) (.n 1) qFold)
    (hne1 : a ≠ .load (.n (l0Val z (l0F3 z))) (.n 2) qFold) : isStore l0RowsSts a = false := by
  simp only [l0RowsA, List.mem_append, List.mem_singleton, Stmt.atom.injEq] at ha
  rcases ha with (((((((h | h) | h) | h) | h) | h) | rfl) | h) | rfl
  · exact not_store_of_noLoad (l0PrepT_noLoad z 3) _ h
  · exact not_store_of_noLoad (ss := oqPadT _) rfl _ h
  · exact not_store_of_noLoad (oqLeafT_noLoad _ _ _ _) _ h
  · exact not_store_of_noLoad (l0PrepT_noLoad z _) _ h
  · exact not_store_of_noLoad (oqLeafT_noLoad _ _ _ _) _ h
  · exact dotT_noStore (by native_decide) h
  · exact absurd rfl hne0
  · exact dotT_noStore (by native_decide) h
  · exact absurd rfl hne1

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

/-- **An honest row's digest and fold**: `L0RowOk` of the honest row, at challenges whose eq table
`eqw` holds, gives the row's leaf digest and its fold. -/
theorem L0RowOk.honest {z : ℕ} {eqw d0 d1 v : E} {row rw : List K} {alphas : List E}
    (h : L0RowOk rd z eqw row d0 d1 v) (hrow : row = rw) (hE : EqwAt rd eqw alphas)
    (hal : alphas.length = 6) :
    d0 = (digestHalves (merkleLeafDigest rw)).1 ∧ d1 = (digestHalves (merkleLeafDigest rw)).2 ∧
      v = foldRow (lanesOf 1 rw) alphas := by
  obtain rfl := hrow
  obtain ⟨-, -, hdig, hv⟩ := h
  exact ⟨congrArg Prod.fst hdig, congrArg Prod.snd hdig, hv alphas hal hE⟩

/-- The eq table's pointer of a row: in `K`, its `64` words readable in the region. -/
theorem l0_ptr {R : ℕ → Prop} {eqw : E} {alphas : List E} (hE : EqwAt rd eqw alphas)
    (hal : alphas.length = 6)
    (hreg : ∀ off < 64, ∃ i, eqw.limb 0 * addressOfIndex off = addressOfIndex i ∧ R i) :
    IsInK eqw ∧ ∀ off, 0 ≤ off → off < 64 → (rd (eqw.limb 0 * addressOfIndex off)).isSome ∧
      ∃ i, eqw.limb 0 * addressOfIndex off = addressOfIndex i ∧ R i := by
  refine ⟨(hE 0 (by rw [hal]; native_decide)).1, fun off _ ho ↦ ⟨?_, hreg off ho⟩⟩
  rw [(hE off (by rw [hal]; simpa using ho)).2]
  rfl

/-! ## The rows' functions -/

variable {row rows : List FnId} {R : ℕ → Prop} {z : ℕ} {eqw : E} {alphas : List E}

/-- `level0_row`'s body: its atoms, two copies, the return. -/
theorem l0RowT_eq (z : ℕ) : ∃ tl vs0, l0RowT z = (l0RowA z ++ tl) ++ [.ret vs0] ∧
    noWit tl = true ∧ AllAtoms tl := by
  unfold l0RowT l0RowE
  dsimp only
  exact ⟨[_, _], _, by rw [List.append_assoc]; rfl, rfl, by l0_atoms⟩

/-- `level0_rows`' body: its atoms, four copies, the return. -/
theorem l0RowsT_eq (z : ℕ) : ∃ tl vs0, l0RowsT z = (l0RowsA z ++ tl) ++ [.ret vs0] ∧
    noWit tl = true ∧ AllAtoms tl := by
  unfold l0RowsT l0RowsE
  dsimp only
  exact ⟨[_, _, _, _], _, by rw [List.append_assoc]; rfl, rfl, by l0_atoms⟩

/-- **`level0_row`'s specialization at `z`, placed, popping its row**: on an honest row, the eq
table of the level's challenges at `eqw` and the row's fold at its query's cell `qFold`, the cells
in the region, it returns the row's leaf digest. -/
theorem l0Row_relAtInP (hP : coreProgram.Wf) (hrun : L0RunOk) (hz : z < l0Zeros)
    (hfn : L0FnsP coreProgram row rows z) {query : E} {rw : List K} (hlen : rw.length = 64)
    (hzero : rw.take z = List.replicate z 0) (hE : EqwAt rd eqw alphas) (hal : alphas.length = 6)
    (hreg : ∀ off < 64, ∃ i, eqw.limb 0 * addressOfIndex off = addressOfIndex i ∧ R i)
    (hv : LoadHolds rd query qFold (foldRow (lanesOf 1 rw) alphas))
    (hqreg : ∃ i, query.limb 0 * addressOfIndex qFold = addressOfIndex i ∧ R i) (fp : ℕ) :
    RelAtInP coreProgram fs cert rd R (fun _ ↦ False) fp (fs (row.getD z 1)) (row.getD z 1)
      [eqw, query] [(digestHalves (merkleLeafDigest rw)).1, (digestHalves (merkleLeafDigest rw)).2]
      [l0RowPop z rw] := by
  obtain ⟨fr, -, hfr, hpr, hbr, -⟩ := hfn
  have hz32 : z < 32 := hz
  have hmem : ∀ {s}, s ∈ l0RowA z → s ∈ l0RowT z := fun h ↦ List.mem_append_left _ h
  -- the frame's row is the honest one, at a valuation whose hints are the row's
  have hcells : ∀ τ : Val, (∀ s cells, Stmt.atom (.hint (.witness s (.stack cells))) ∈ l0RowT z →
      ∀ v ∈ cells, τ v = l0Hint z 2 rw v) → ∀ j < l0N z, τ (.n (2 + j)) = ofK (rw.getD (z + j) 0) :=
    fun τ hH j hj ↦ by
      rw [hH _ _ (hmem (mem_l0RowA_prep (mem_l0PrepT_row z 2))) (.n (2 + j))
        (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)]
      show ofK (rw.getD (z + (2 + j - 2)) 0) = _
      rw [Nat.add_sub_cancel_left]
  -- what the atoms but the store give
  have hval : ∀ τ : Val, τ (.n 0) = eqw →
      (∀ a, Stmt.atom a ∈ l0RowT z → isStore l0RowSts a = false → a.Holds rd τ) →
      (∀ j < l0N z, τ (.n (2 + j)) = ofK (rw.getD (z + j) 0)) →
      τ (.n (l0Dig (l0K1 z 2 + 5))) = (digestHalves (merkleLeafDigest rw)).1 ∧
        τ (.n (l0Dig (l0K1 z 2 + 5) + 1)) = (digestHalves (merkleLeafDigest rw)).2 ∧
        τ (.n (l0Val z (l0F1 z))) = foldRow (lanesOf 1 rw) alphas := fun τ h0 hns hc ↦ by
    have hpadA := oqPad_values (rd := rd) (σ := τ) (pr := l0K1 z 2) fun a ha ↦
      hns a (hmem (mem_l0RowA_pad ha)) (not_store_of_noLoad (ss := oqPadT _) rfl _ ha)
    have hok := l0RowOk_of (rd := rd) (σ := τ) hz32 (eqw := .n 0) (b := 2) (D := l0F1 z)
      (fun a ha ↦ hns a (hmem (mem_l0RowA_prep ha)) (not_store_of_noLoad (l0PrepT_noLoad z 2) _ ha))
      (fun a ha ↦ hns a (hmem (mem_l0RowA_leaf ha))
        (not_store_of_noLoad (oqLeafT_noLoad _ _ _ _) _ ha)) hpadA.1 hpadA.2
      (fun a ha ↦ hns a (hmem (mem_l0RowA_dot ha)) (dotT_noStore (by native_decide) ha))
    rw [h0] at hok
    exact hok.honest (l0Row_of_hint hlen hzero hc) hE hal
  obtain ⟨τ, es, vs, hp, hw, hA, hH, hrel⟩ := relAtInP_of_run (fs := fs) (cert := cert) (rd := rd)
    hP hfr (spec := l0RowSpec) (sts := l0RowSts) (k := 2) (by rw [hpr]; rfl)
    (by rw [hbr]; exact (hrun z hz).1) (by native_decide) (by native_decide) (R := R) (args := [eqw, query])
    rfl (h := l0Hint z 2 rw) (fun _ ↦ (isInK_iff _).mpr ⟨_, rfl⟩)
    (fun q hq ↦ by
      obtain rfl : q = (0, 0, 64) := by simpa [l0RowSpec] using hq
      exact l0_ptr hE hal hreg)
    (fun s hs ↦ by
      obtain rfl : s = (1, qFold) := by simpa [l0RowSts] using hs
      exact hqreg)
    (fun τ hp hns hH a ha hs ↦ by
      rw [hpr] at hp
      simp only [l0RowParams, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp
      rw [hbr] at ha hns hH
      rcases List.mem_append.mp ha with ha | ha
      · by_cases hne : a = .load (.n (l0Val z (l0F1 z))) (.n 1) qFold
        · subst hne
          show LoadHolds rd (τ (.n 1)) qFold (τ (.n (l0Val z (l0F1 z))))
          rw [hp.2, (hval τ hp.1 hns (hcells τ hH)).2.2]
          exact hv
        · rw [l0RowA_noStore ha hne] at hs; cases hs
      · simp only [l0RowE, List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq,
          reduceCtorEq] at ha
        rcases ha with rfl | rfl <;> cases hs) fp
  rw [hpr] at hp
  simp only [l0RowParams, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp
  rw [hbr] at hw hA hH
  have hc := hcells τ hH
  obtain ⟨hd0, hd1, -⟩ := hval τ hp.1 (fun b hb _ ↦ hA b hb) hc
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
  obtain ⟨-, c0, c1, hret⟩ := hH'
  rw [← hret, c0, c1, hd0, hd1, hps, List.append_nil, rowPop_of_hint hlen hc] at hrel
  exact hrel

/-- The words `level0_rows`' hints give: the first row's below `l0B1 z`, the second's from it. -/
def l0Hint2 (z : ℕ) (r0 r1 : List K) : Val :=
  fun v ↦ if v.idx < l0B1 z then l0Hint z 3 r0 v else l0Hint z (l0B1 z) r1 v

/-- **`level0_rows`' specialization at `z`, placed, popping its two rows**: on honest rows, the eq
table at `eqw` and each row's fold at its query's cell `qFold`, the cells in the region, it returns
the rows' leaf digests. -/
theorem l0Rows_relAtInP (hP : coreProgram.Wf) (hrun : L0RunOk) (hz : z < l0Zeros)
    (hfn : L0FnsP coreProgram row rows z) {qa qb : E} {r0 r1 : List K}
    (hl0 : r0.length = 64) (hz0 : r0.take z = List.replicate z 0) (hl1 : r1.length = 64)
    (hz1 : r1.take z = List.replicate z 0) (hE : EqwAt rd eqw alphas) (hal : alphas.length = 6)
    (hreg : ∀ off < 64, ∃ i, eqw.limb 0 * addressOfIndex off = addressOfIndex i ∧ R i)
    (hv0 : LoadHolds rd qa qFold (foldRow (lanesOf 1 r0) alphas))
    (hv1 : LoadHolds rd qb qFold (foldRow (lanesOf 1 r1) alphas))
    (hqa : ∃ i, qa.limb 0 * addressOfIndex qFold = addressOfIndex i ∧ R i)
    (hqb : ∃ i, qb.limb 0 * addressOfIndex qFold = addressOfIndex i ∧ R i) (fp : ℕ) :
    RelAtInP coreProgram fs cert rd R (fun _ ↦ False) fp (fs (rows.getD z 1)) (rows.getD z 1)
      [eqw, qa, qb] [(digestHalves (merkleLeafDigest r0)).1,
        (digestHalves (merkleLeafDigest r0)).2, (digestHalves (merkleLeafDigest r1)).1,
        (digestHalves (merkleLeafDigest r1)).2] [l0RowPop z r0, l0RowPop z r1] := by
  obtain ⟨-, frs, -, -, -, hfr, hpr, hbr⟩ := hfn
  have hz32 : z < 32 := hz
  have hb1 : 3 + l0N z ≤ l0B1 z := by unfold l0B1 l0K1 l0Q l0P; omega
  have hmem : ∀ {s}, s ∈ l0RowsA z → s ∈ l0RowsT z := fun h ↦ List.mem_append_left _ h
  -- the frame's rows are the honest ones, at a valuation whose hints are the rows'
  have hcells : ∀ τ : Val, (∀ s cells, Stmt.atom (.hint (.witness s (.stack cells))) ∈ l0RowsT z →
      ∀ v ∈ cells, τ v = l0Hint2 z r0 r1 v) →
      (∀ j < l0N z, τ (.n (3 + j)) = ofK (r0.getD (z + j) 0)) ∧
        ∀ j < l0N z, τ (.n (l0B1 z + j)) = ofK (r1.getD (z + j) 0) := fun τ hH ↦ by
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · rw [hH _ _ (hmem (mem_l0RowsA_prep0 (mem_l0PrepT_row z 3))) (.n (3 + j))
        (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)]
      show (if 3 + j < l0B1 z then ofK (r0.getD (z + (3 + j - 3)) 0) else _) = _
      rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]
    · rw [hH _ _ (hmem (mem_l0RowsA_prep1 (mem_l0PrepT_row z (l0B1 z))))
        (.n (l0B1 z + j)) (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)]
      show (if l0B1 z + j < l0B1 z then _ else ofK (r1.getD (z + (l0B1 z + j - l0B1 z)) 0)) = _
      rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
  -- what the atoms but the stores give
  have hval : ∀ τ : Val, τ (.n 0) = eqw →
      (∀ a, Stmt.atom a ∈ l0RowsT z → isStore l0RowsSts a = false → a.Holds rd τ) →
      (∀ j < l0N z, τ (.n (3 + j)) = ofK (r0.getD (z + j) 0)) →
      (∀ j < l0N z, τ (.n (l0B1 z + j)) = ofK (r1.getD (z + j) 0)) →
      (τ (.n (l0Dig (l0K1 z 3 + 5))) = (digestHalves (merkleLeafDigest r0)).1 ∧
        τ (.n (l0Dig (l0K1 z 3 + 5) + 1)) = (digestHalves (merkleLeafDigest r0)).2 ∧
        τ (.n (l0Val z (l0F2 z))) = foldRow (lanesOf 1 r0) alphas) ∧
      τ (.n (l0Dig (l0K1 z (l0B1 z)))) = (digestHalves (merkleLeafDigest r1)).1 ∧
        τ (.n (l0Dig (l0K1 z (l0B1 z)) + 1)) = (digestHalves (merkleLeafDigest r1)).2 ∧
        τ (.n (l0Val z (l0F3 z))) = foldRow (lanesOf 1 r1) alphas :=
    fun τ h0 hns hc0 hc1 ↦ by
      have hpadA := oqPad_values (rd := rd) (σ := τ) (pr := l0K1 z 3) fun a ha ↦
        hns a (hmem (mem_l0RowsA_pad ha)) (not_store_of_noLoad (ss := oqPadT _) rfl _ ha)
      have hok0 := l0RowOk_of (rd := rd) (σ := τ) hz32 (eqw := .n 0) (b := 3) (D := l0F2 z)
        (fun a ha ↦ hns a (hmem (mem_l0RowsA_prep0 ha))
          (not_store_of_noLoad (l0PrepT_noLoad z 3) _ ha))
        (fun a ha ↦ hns a (hmem (mem_l0RowsA_leaf0 ha))
          (not_store_of_noLoad (oqLeafT_noLoad _ _ _ _) _ ha)) hpadA.1 hpadA.2
        (fun a ha ↦ hns a (hmem (mem_l0RowsA_dot0 ha)) (dotT_noStore (by native_decide) ha))
      have hok1 := l0RowOk_of (rd := rd) (σ := τ) hz32 (eqw := .n 0) (b := l0B1 z) (D := l0F3 z)
        (fun a ha ↦ hns a (hmem (mem_l0RowsA_prep1 ha))
          (not_store_of_noLoad (l0PrepT_noLoad z _) _ ha))
        (fun a ha ↦ hns a (hmem (mem_l0RowsA_leaf1 ha))
          (not_store_of_noLoad (oqLeafT_noLoad _ _ _ _) _ ha)) hpadA.1 hpadA.2
        (fun a ha ↦ hns a (hmem (mem_l0RowsA_dot1 ha)) (dotT_noStore (by native_decide) ha))
      rw [h0] at hok0 hok1
      exact ⟨hok0.honest (l0Row_of_hint hl0 hz0 hc0) hE hal,
        hok1.honest (l0Row_of_hint hl1 hz1 hc1) hE hal⟩
  obtain ⟨τ, es, vs, hp, hw, hA, hH, hrel⟩ := relAtInP_of_run (fs := fs) (cert := cert) (rd := rd)
    hP hfr (spec := l0RowsSpec) (sts := l0RowsSts) (k := 3) (by rw [hpr]; rfl)
    (by rw [hbr]; exact (hrun z hz).2) (by native_decide) (by native_decide) (R := R) (args := [eqw, qa, qb])
    rfl (h := l0Hint2 z r0 r1)
    (fun v ↦ by unfold l0Hint2; split <;> exact (isInK_iff _).mpr ⟨_, rfl⟩)
    (fun q hq ↦ by
      obtain rfl : q = (0, 0, 64) := by simpa [l0RowsSpec] using hq
      exact l0_ptr hE hal hreg)
    (fun s hs ↦ by
      simp only [l0RowsSts, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact hqa
      · exact hqb)
    (fun τ hp hns hH a ha hs ↦ by
      rw [hpr] at hp
      simp only [l0RowsParams, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp
      rw [hbr] at ha hns hH
      have hvals := hval τ hp.1 hns (hcells τ hH).1 (hcells τ hH).2
      rcases List.mem_append.mp ha with ha | ha
      · by_cases hne0 : a = .load (.n (l0Val z (l0F2 z))) (.n 1) qFold
        · subst hne0
          show LoadHolds rd (τ (.n 1)) qFold (τ (.n (l0Val z (l0F2 z))))
          rw [hp.2.1, hvals.1.2.2]
          exact hv0
        by_cases hne1 : a = .load (.n (l0Val z (l0F3 z))) (.n 2) qFold
        · subst hne1
          show LoadHolds rd (τ (.n 2)) qFold (τ (.n (l0Val z (l0F3 z))))
          rw [hp.2.2, hvals.2.2.2]
          exact hv1
        rw [l0RowsA_noStore ha hne0 hne1] at hs; cases hs
      · simp only [l0RowsE, List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq,
          reduceCtorEq] at ha
        rcases ha with rfl | rfl | rfl | rfl <;> cases hs) fp
  rw [hpr] at hp
  simp only [l0RowsParams, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp
  rw [hbr] at hw hA hH
  obtain ⟨hc0, hc1⟩ := hcells τ hH
  obtain ⟨⟨ha0, ha1, -⟩, hb0, hb1', -⟩ := hval τ hp.1 (fun b hb _ ↦ hA b hb) hc0 hc1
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
  obtain ⟨-, c0, c1, c2, c3, hret⟩ := hH'
  rw [← hret, c0, c1, c2, c3, ha0, ha1, hb0, hb1', hps, List.append_nil, rowPop_of_hint hl0 hc0,
    rowPop_of_hint hl1 hc1] at hrel
  exact hrel

/-! ## A callee's frame -/

/-- One entered callee, placed, is its caller's callees. -/
theorem kidsFromInP_one {P : Program} {R Rk : ℕ → Prop} {c : Call} {b m : ℕ} {p : List Pop}
    (hR : ∀ i, Rk i → R i) (ht : c.taken = true)
    (h : RelAtInP P fs cert rd Rk (fun _ ↦ False) b m c.f (c.args.map σ) (c.rets.map σ) p) :
    KidsFromInP P fs cert rd σ R (fun _ ↦ False) [c] [p] b m (fun _ ↦ False) := by
  refine ⟨m, 0, Rk, fun _ ↦ False, rfl, fun i hi ↦ Or.inl (hR i hi), ?_, rfl, fun _ h ↦ h.elim⟩
  rw [ite_eq_left ht]
  exact h

end
end LeanVM.Guest.B1
