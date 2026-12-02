module

public import X86Bridge.PinChildHintsOrd
public import X86Bridge.PinAnnLayout

/-!
# C11: `col_group_order`'s cells are `formal/`'s `colGroupOrder` (`col_pin : ColPin hV`)

`colMs kbc (placements ks)` lists the 94 committed columns (those with a kappa source), each at `(0, offset)` with its
start flag. Its places are the model's `stack_offsets` offsets of the committed kappas (`colMs_fst`), which are
`formal/`'s `blockOffset`s of the same sizes (`offsets_eq`), and its flags are fixed (`colMs_snd`, `flagsN`: the
source changes, the model comparing sources by value, `sv_inj`). `formal/`'s `colGroupOrder L` reads the committed
columns' placements in `L`, at the same offsets (`placement_blockCols`), and numbers their groups by `colKey`, the same
numbers (`groups_eq`, decided). Both sort by offset along `stackOrder` (`grpOrd_eq`, `mergeSort_off`).
-/

@[expose] public section

namespace X86Bridge.Pin

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Guest.Prover
open LeanVM.Protocol.EndToEnd.Complete (stackOrder blockOffset perm_stackOrder)
open X86Bridge.BatchAD (vE)
open X86.Pilot.ColKappa (Adj adjV colKappaSources)
open X86.Pilot.NewCall0CModel (Sm grpOrd colMs srcV ksL tauL)
open X86.Pilot.NewCall0XModel (cnt)

/-! ## The model's members -/

/-- A source's value as the model compares it. -/
def sv (kbc : BitVec 64) (x : Nat × Adj) : BitVec 64 × BitVec 64 := (BitVec.ofNat 64 x.1, adjV kbc x.2)

/-- `col_group_order`'s fold step (as `colMs` writes it). -/
def colStep (kbc : BitVec 64) : List ((BitVec 64 × BitVec 64) × Bool) × Option (BitVec 64 × BitVec 64) →
    (BitVec 64 × BitVec 64) × Option (Nat × Adj) →
    List ((BitVec 64 × BitVec 64) × Bool) × Option (BitVec 64 × BitVec 64) :=
  fun (acc : List ((BitVec 64 × BitVec 64) × Bool) × Option (BitVec 64 × BitVec 64)) pc =>
    match srcV kbc pc.2 with
    | some s => (acc.1 ++ [((0, pc.1.2), some s != acc.2)], some s)
    | none => acc

theorem colMs_eq (kbc : BitVec 64) (ps : List (BitVec 64 × BitVec 64)) :
    colMs kbc ps = ((ps.zip colKappaSources).foldl (colStep kbc) ([], none)).1 := rfl

/-- The members from the `i`-th committed column on: its offset and whether its source differs from `p`. -/
def membersN (offs : Nat → BitVec 64) : Nat → List (Option (Nat × Adj)) → Option (Nat × Adj) →
    List ((BitVec 64 × BitVec 64) × Bool)
  | _, [], _ => []
  | i, none :: r, p => membersN offs i r p
  | i, some x :: r, p => ((0, offs i), decide (some x ≠ p)) :: membersN offs (i + 1) r (some x)

/-- The flags alone. -/
def flagsN : List (Option (Nat × Adj)) → Option (Nat × Adj) → List Bool
  | [], _ => []
  | none :: r, p => flagsN r p
  | some x :: r, p => decide (some x ≠ p) :: flagsN r (some x)

/-- Two sources the model tells apart for every `log_bytecode`: different sources, or different constants. -/
def apart (x y : Nat × Adj) : Bool :=
  decide (x.1 ≠ y.1 ∧ x.1 < 2 ^ 64 ∧ y.1 < 2 ^ 64) ||
    match x.2, y.2 with
    | .k m, .k n => decide (m ≠ n ∧ m < 2 ^ 64 ∧ n < 2 ^ 64)
    | _, _ => false

theorem apart_srcList : ∀ x ∈ srcList, ∀ y ∈ srcList, x ≠ y → apart x y = true := by decide +kernel

theorem sv_ne {kbc : BitVec 64} {x y : Nat × Adj} (h : apart x y = true) : sv kbc x ≠ sv kbc y := by
  obtain ⟨a, u⟩ := x
  obtain ⟨b, v⟩ := y
  intro e
  simp only [sv, Prod.mk.injEq] at e
  have e1 := congrArg BitVec.toNat e.1
  have e2 := congrArg BitVec.toNat e.2
  simp only [BitVec.toNat_ofNat] at e1
  have fst : ∀ (_ : a ≠ b ∧ a < 2 ^ 64 ∧ b < 2 ^ 64), False := fun h' => by
    rw [Nat.mod_eq_of_lt h'.2.1, Nat.mod_eq_of_lt h'.2.2] at e1
    exact h'.1 e1
  cases u <;> cases v <;> simp only [apart, Bool.or_eq_true, decide_eq_true_eq, Bool.false_eq_true, or_false] at h
  · rcases h with h | h
    · exact fst h
    · simp only [adjV, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h.2.1, Nat.mod_eq_of_lt h.2.2] at e2
      exact h.1 e2
  all_goals exact fst h

/-- **The model compares the sources by value**, which on `col_kappa_sources`' sources is comparing the sources. -/
theorem sv_inj (kbc : BitVec 64) {x y : Nat × Adj} (hx : x ∈ srcList) (hy : y ∈ srcList) :
    sv kbc x = sv kbc y ↔ x = y := by
  constructor
  · intro e
    by_contra hne
    exact sv_ne (apart_srcList x hx y hy hne) e
  · intro e; rw [e]

theorem bne_sv (kbc : BitVec 64) {x : Nat × Adj} (hx : x ∈ srcList) {p : Option (Nat × Adj)}
    (hp : ∀ y, p = some y → y ∈ srcList) : (some (sv kbc x) != p.map (sv kbc)) = decide (some x ≠ p) := by
  rcases p with _ | y
  · rfl
  · have hy := hp y rfl
    by_cases e : x = y
    · subst e; simp
    · have : sv kbc x ≠ sv kbc y := fun h => e ((sv_inj kbc hx hy).mp h)
      simp [e, this]

theorem colFold (kbc : BitVec 64) (offs : Nat → BitVec 64) (h : Nat × Adj → BitVec 64) :
    ∀ (srcs : List (Option (Nat × Adj))) (i : Nat) (acc : List ((BitVec 64 × BitVec 64) × Bool))
      (p : Option (Nat × Adj)), (∀ y, some y ∈ srcs → y ∈ srcList) → (∀ y, p = some y → y ∈ srcList) →
      (((X86.Pilot.LayoutOf.placeFrom offs (srcs.map (Option.map h)) i).zip srcs).foldl (colStep kbc)
        (acc, p.map (sv kbc))).1 = acc ++ membersN offs i srcs p
  | [], _, acc, _, _, _ => by simp [X86.Pilot.LayoutOf.placeFrom, membersN]
  | none :: r, i, acc, p, hs, hp => by
    simp only [List.map_cons, Option.map_none, X86.Pilot.LayoutOf.placeFrom, List.zip_cons_cons, List.foldl_cons]
    exact colFold kbc offs h r i acc p (fun y hy => hs y (by simp [hy])) hp
  | some x :: r, i, acc, p, hs, hp => by
    simp only [List.map_cons, Option.map_some, X86.Pilot.LayoutOf.placeFrom, List.zip_cons_cons, List.foldl_cons]
    have hx := hs x (by simp)
    have e : colStep kbc (acc, p.map (sv kbc)) ((h x, offs i), some x) =
        (acc ++ [((0, offs i), decide (some x ≠ p))], (some x).map (sv kbc)) := by
      show (acc ++ [((0, offs i), some (sv kbc x) != p.map (sv kbc))], some (sv kbc x)) = _
      rw [bne_sv kbc hx hp]
      rfl
    rw [e, colFold kbc offs h r (i + 1) _ (some x) (fun y hy => hs y (by simp [hy])) (fun y hy => by
      cases hy; exact hx)]
    simp [membersN]

theorem membersN_fst (offs : Nat → BitVec 64) : ∀ (srcs : List (Option (Nat × Adj))) (i : Nat) (p),
    (membersN offs i srcs p).map (·.1) = (List.range (srcs.filterMap id).length).map fun j => (0, offs (i + j))
  | [], _, _ => rfl
  | none :: r, i, p => by simpa [membersN] using membersN_fst offs r i p
  | some x :: r, i, p => by
    simp only [membersN, List.map_cons, membersN_fst offs r (i + 1) (some x), List.filterMap_cons, id,
      List.length_cons, List.range_succ_eq_map, List.map_map]
    simp only [Nat.add_zero, List.cons.injEq, true_and]
    refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp_apply, Nat.succ_eq_add_one]
    congr 2
    omega

theorem membersN_snd (offs : Nat → BitVec 64) : ∀ (srcs : List (Option (Nat × Adj))) (i : Nat) (p),
    (membersN offs i srcs p).map (·.2) = flagsN srcs p
  | [], _, _ => rfl
  | none :: r, i, p => membersN_snd offs r i p
  | some x :: r, i, p => by simp [membersN, flagsN, membersN_snd offs r (i + 1) (some x)]

theorem srcs_mem : ∀ y, some y ∈ colKappaSources → y ∈ srcList := fun y hy => by
  rw [← sources_filterMap]
  exact List.mem_filterMap.mpr ⟨some y, hy, rfl⟩

/-- **`colMs` at the model's placements**: the committed columns' members. -/
theorem colMs_placements (kbc lm : BitVec 64) (τ : Nat → Nat) :
    colMs kbc (X86.Pilot.LayoutOf.placements (X86.Pilot.LayoutOf.kappas kbc lm τ)) =
      membersN (X86.Pilot.LayoutOf.offsets (X86.Pilot.LayoutOf.committed
        (X86.Pilot.LayoutOf.kappas kbc lm τ))).offs 0 colKappaSources none := by
  rw [colMs_eq]
  unfold X86.Pilot.LayoutOf.placements
  exact colFold kbc _ _ colKappaSources 0 [] none srcs_mem (fun _ h => by cases h)

/-! ## `formal/`'s side -/

/-- The committed columns' kappa codes in `columnKappas`' order and in `kN`'s: `lm`, `lb`, the six heights, then
`q_keccak`'s. -/
def vK (lm lb h0 h1 h2 h3 h4 h5 : Nat) : List Nat := [lm, lb, h0, h1, h2, h3, h4, h5, h5 + 6]
def codesC : List Nat := [0, 0, 0, 1, 8] ++ List.replicate 13 2 ++ List.replicate 13 3 ++ List.replicate 7 4 ++
  List.replicate 14 5 ++ List.replicate 14 6 ++ List.replicate 92 7
def codesK : List Nat := [0, 0, 0, 1, 8] ++ List.replicate 13 2 ++ List.replicate 13 3 ++ List.replicate 7 4 ++
  List.replicate 14 5 ++ List.replicate 14 6 ++ List.replicate 28 7

theorem codes_cols : blockCols.map (codesC.getD · 0) = codesK := by decide +kernel
theorem codesC_lt : ∀ c ∈ codesC, c < 9 := by decide +kernel
theorem blockCols_lt : ∀ c ∈ blockCols, c < codesC.length := by decide +kernel

theorem columnKappas_codes (lm lb h0 h1 h2 h3 h4 h5 : Nat) :
    columnKappas lm lb [h0, h1, h2, h3, h4, h5] = codesC.map ((vK lm lb h0 h1 h2 h3 h4 h5).getD · 0) := by
  have hK : columnKappas lm lb [h0, h1, h2, h3, h4, h5] = [lm, lm, lm, lb, h5 + qkeccakSlotBits] ++
      List.replicate 13 h0 ++ List.replicate 13 h1 ++ List.replicate 7 h2 ++ List.replicate 14 h3 ++
        List.replicate 14 h4 ++ List.replicate 92 h5 := by
    simp only [List.append_assoc]; rfl
  rw [hK]
  simp [codesC, vK, qkeccakSlotBits]
  rfl

theorem kN_codes (lb lm : Nat) (τ : Nat → Nat) :
    kN lb lm τ = codesK.map ((vK lm lb (τ 0) (τ 1) (τ 2) (τ 3) (τ 4) (τ 5)).getD · 0) := by
  simp [kN, codesK, vK]

/-- **The committed columns' sizes** in `formal/`'s order are `kN`. -/
theorem blockCols_kappas (lm lb : Nat) (τ : Nat → Nat) :
    blockCols.map ((columnKappas lm lb [τ 0, τ 1, τ 2, τ 3, τ 4, τ 5]).getD · 0) = kN lb lm τ := by
  rw [columnKappas_codes, kN_codes, ← codes_cols, List.map_map]
  refine List.map_congr_left fun c hc => ?_
  have := blockCols_lt c hc
  simp [List.getD_eq_getElem?_getD, this]

theorem blockCols_idx : ∀ i < 94, blockCols.idxOf (blockCols.getD i 0) = i := by decide +kernel
theorem blockCols_length : blockCols.length = 94 := by decide +kernel

/-- **A committed column's placement** in `placementsOf`: its index is its block's offset. -/
theorem placement_blockCols (K : List Nat) (hK : K.length = 158) (i : Nat) (hi : i < 94) :
    (((placementsOf K).1.getD (blockCols.getD i 0) none).getD default).index =
      blockOffset (blockCols.map (K.getD · 0)) i := by
  have hc : blockCols.getD i 0 ∈ blockCols := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [blockCols_length]; exact hi)]
    exact List.getElem_mem _
  have hlt := blockCols_lt _ hc
  have hf := (List.mem_filter.mp (show blockCols.getD i 0 ∈ blockCols from hc)).2
  simp only [Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at hf
  have hcl : blockCols.getD i 0 < K.length := by rw [hK]; simpa [codesC] using hlt
  unfold placementsOf
  have hb : (List.range K.length).filter (fun c => (keccakSlot c).isNone ∧ c ∉ keccakOutputColumns) = blockCols := by
    rw [hK]; rfl
  simp only [hb]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_zipIdx, List.getElem?_eq_getElem hcl]
  simp only [Option.map_some, Option.getD_some, Nat.zero_add, hf.1, hf.2, ite_false, blockCols_idx i hi]
  rfl

/-! ## The bounds -/

theorem sum_pow_le36 (ns : List Nat) (h : ∀ n ∈ ns, n ≤ 36) : (ns.map (2 ^ ·)).sum ≤ ns.length * 2 ^ 36 := by
  induction ns with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 : 2 ^ a ≤ 2 ^ 36 := Nat.pow_le_pow_right (by decide) (h a (by simp))
    have h2 := ih fun n hn => h n (by simp [hn])
    rw [Nat.succ_mul]
    omega

theorem kN_length (lb lm : Nat) (τ : Nat → Nat) : (kN lb lm τ).length = 94 := by simp [kN]

theorem kN_le {lb lm : Nat} {τ : Nat → Nat} (hlb : lb ≤ 30) (hlm : lm ≤ 30) (hτ : ∀ t < 6, τ t ≤ 30) :
    ∀ k ∈ kN lb lm τ, k ≤ 36 := by
  intro k hk
  have := hτ 0 (by decide); have := hτ 1 (by decide); have := hτ 2 (by decide); have := hτ 3 (by decide)
  have := hτ 4 (by decide); have := hτ 5 (by decide)
  rcases mem_kN hk with h | h | h | h | h | h | h | h | h <;> omega

end X86Bridge.Pin

end
