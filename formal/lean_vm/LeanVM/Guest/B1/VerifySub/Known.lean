/-
  LeanVM.Guest.B1.VerifySub.Known

  `kappa_base` is in range after `verify_sub`'s placement and the stack's log check
 : the facts of `VsKnown`.
-/

module

import LeanVM.Guest.B1.VerifySub.Mid
import LeanVM.Guest.B1.Common.MemSize
import LeanVM.Guest.B1.VerifySub.Body
public import LeanVM.Guest.B1.Placement.Interface
import LeanVM.Guest.B1.Placement.Kappas
public import LeanVM.Guest.VsAt
public import LeanVM.Guest.B1.VerifySub.Template
import LeanVM.Guest.B1.Bits.Log2
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# The columns' logs, from the placement and the stack's log

`vsPlaceT_known`: from `kappa_base = [1, g^logMem, d_0, …, d_5]` (`logMem ≤ 32`, the `d_t` hinted
words) and the exponent table, `vsPlaceT`'s statements give `m ≤ 30`: `certify_placement` (its range checks make
the `d_t` powers `g^τ_t`, `τ_t < 34`), `m = max 16 (log2Ceil total)` in the exponent, and
`g^(m - 20)` range-checked below `g^11`. So every committed column's log is below
`31` (`hypKappa_holds`): the memory's `logMem ≤ 30`, each table's `τ_t ≤ 30` and the Keccak
table's `τ_5 + 6 ≤ 30` (`q_keccak`). `kb_bounds`: `kappa_base`'s entries are then below `kbBound`,
what `check_opening_terminal`'s dispatches on `kb[i]`, `kb[0]·g^19` and `kb[7]·g^6` need.
`vsKnown_of`: the same from the body's first `vsKbAt` statements, on a table's reader.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val} {next : Prop} {kret : List E → Prop}

/-- `LIG_MIN_SHIFT_INV = g^-20`. -/
theorem vsGinv20_mul : vsGinv20 * gen ^ 20 = 1 := by
  rw [show vsGinv20 = ofK (K.ofBits 14347465658197868555) by rw [vsGinv20, word_eOfNat]; rfl,
    gen_pow_eq_ofK, ← ofK_mul,
    show K.ofBits 14347465658197868555 * Parameters.addressOfIndex 20 = 1 by decide +kernel]
  exact map_one (algebraMap K E)

theorem kn_hs_lt {hs : List ℕ} (hh : ∀ x ∈ hs, x < 34) (i : ℕ) : hs.getD i 0 < 34 := by
  rw [List.getD_eq_getElem?_getD]
  rcases hx : hs[i]? with _ | x
  · simp
  · exact hh x (List.mem_of_getElem? hx)

theorem kn_columnKappas_le {logMem : ℕ} {hs : List ℕ} (hh : ∀ x ∈ hs, x < 34) (hm : logMem ≤ 32) :
    ∀ x ∈ columnKappas logMem Tables.guestLogBytecode hs, x ≤ 40 := by
  intro x hx
  unfold columnKappas at hx
  rw [List.mem_append] at hx
  have hq : qkeccakSlotBits = 6 := by decide
  rcases hx with hx | hx
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · omega
    · omega
    · decide
    · have := kn_hs_lt hh opKeccak; rw [hq]; omega
  · rw [List.mem_flatMap] at hx
    obtain ⟨t, -, ht⟩ := hx
    rw [(List.mem_replicate.1 ht).2]
    have := kn_hs_lt hh t.opcode; omega

theorem kn_stackTotal_lt {kappas : List ℕ} (hl : kappas.length = Tables.nGlobalCols) (hk : ∀ x ∈ kappas, x ≤ 40) :
    Tables.stackTotal kappas < 2 ^ 60 := by
  have hle := List.sum_le_length_nsmul ((Tables.committedKappas kappas).map (2 ^ ·)) (2 ^ 40) (by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    refine Nat.pow_le_pow_right (by norm_num) ?_
    simp only [Tables.committedKappas, List.mem_map] at hx
    obtain ⟨c, -, rfl⟩ := hx
    rw [List.getD_eq_getElem?_getD]
    rcases hc : kappas[c]? with _ | z
    · simp
    · simp only [Option.getD_some]; exact hk z (List.mem_of_getElem? hc))
  have hlen : (Tables.committedKappas kappas).length ≤ 225 := by
    simp only [Tables.committedKappas, Tables.committedCols, List.length_map]
    exact (List.length_filter_le _ _).trans (by simp only [List.length_range, hl]; decide +kernel)
  simp only [List.length_map, smul_eq_mul] at hle
  unfold Tables.stackTotal
  calc _ ≤ _ := hle
    _ ≤ 225 * 2 ^ 40 := Nat.mul_le_mul_right _ hlen
    _ < 2 ^ 60 := by norm_num

/-- The bound `check_opening_terminal`'s dispatches need of `kappa_base`'s entry `i`: `kb[0] = g^0`
(dispatched as `kb[0]·g^19`), the memory's and the tables' logs below `31`, and the Keccak table's
below `25` (dispatched as `kb[7]·g^6`). -/
def kbBound (i : ℕ) : ℕ := [1, 31, 31, 31, 31, 31, 31, 25].getD i 0

/-- What the placement and the size check give of the base: the table logs `hs`, the memory's log
at most `30`, every table's below `31` and the Keccak table's at most `24`; `g_total` (`334`),
`col_offsets` (`335`) and `g^m` (`336`). -/
def PlaceKnown (rd : Reader) (σ : Val) (logMem : ℕ) (ds : List E) : Prop :=
  ∃ hs : List ℕ, hs.length = Tables.nTables ∧ ds = hs.map (gen ^ ·) ∧ logMem ≤ 30 ∧ (∀ x ∈ hs, x < 31) ∧
    hs.getD 5 0 ≤ 24 ∧
    ∃ off, σ (.n 334) = gen ^ Tables.stackTotal (columnKappas logMem Tables.guestLogBytecode hs) ∧
      σ (.n 335) = off ∧ Tables.PCtx rd (columnKappas logMem Tables.guestLogBytecode hs) off ∧
      σ (.n 336) = gen ^ max 16 (log2Ceil
        (Tables.stackTotal (columnKappas logMem Tables.guestLogBytecode hs))) ∧
      max 16 (log2Ceil (Tables.stackTotal (columnKappas logMem Tables.guestLogBytecode hs))) ≤ 30

/-- The committed columns whose logs bound the memory's, each table's and `q_keccak`'s. -/
theorem colKappa_probe :
    Tables.colKappaSrc 0 = 1 ∧ Tables.colKappaAdj 0 = 0 ∧ Tables.colKappaSrc 5 = 7 ∧
      Tables.colKappaAdj 5 = 6 ∧ Tables.colKappaSrc 6 = 2 ∧ Tables.colKappaAdj 6 = 0 ∧
      Tables.colKappaSrc 21 = 3 ∧ Tables.colKappaAdj 21 = 0 ∧ Tables.colKappaSrc 36 = 4 ∧
      Tables.colKappaAdj 36 = 0 ∧ Tables.colKappaSrc 44 = 5 ∧ Tables.colKappaAdj 44 = 0 ∧
      Tables.colKappaSrc 59 = 6 ∧ Tables.colKappaAdj 59 = 0 ∧ Tables.colKappaSrc 73 = 7 ∧
      Tables.colKappaAdj 73 = 0 := by
  decide +kernel

/-- **The placement and the stack's log**: the base's table entries are powers
`g^τ_t`, and the stack at most `2^30` puts every committed column's log below `31`. -/
theorem vsPlaceT_known {κ : ℕ} (hκ : κ ≤ 32) (hκ6 : 6 ≤ κ) (L : MemoryImage κ) (hrd : rd = L.read)
    (hC : CallRel.Le C (coreProgram.Rel rd)) (hcp : Tables.certify_placement_Spec rd)
    (hexp : ExpTables rd (σ (.n 4)))
    {logMem : ℕ} {ds : List E} (hm : logMem ≤ 32) (hl : ds.length = Tables.nTables)
    (hkb : ReadsAt rd (σ (.n 131)) (1 :: gen ^ logMem :: ds))
    (h : Stmt.HoldsList C rd σ vsPlaceT next kret) :
    PlaceKnown rd σ logMem ds ∧ next := by
  simp only [vsPlaceT, Stmt.HoldsList, Stmt.Holds, vsCall, vsConst, vsMul, vsRange,
    List.map_cons, List.map_nil, Atom.Holds] at h
  obtain ⟨c1, c2, e289, m290, e291, r290, hn⟩ := h
  refine ⟨?_, hn⟩
  -- the placement
  have hsq : ReadsAt rd (σ (.n 4)) Tables.gSquaresList := fun k hk ↦ by
    simp only [Tables.gSquaresList, List.length_map, List.length_range] at hk
    simpa [Tables.gSquaresList] using hexp.1 k hk
  have hrk : ReadsAt rd (σ (.n 4) * gen ^ 178) Tables.rankKeysList := fun k hk ↦ by
    simp only [Tables.rankKeysList, List.length_map, List.length_range] at hk
    rw [loadHolds_mul_gen_pow]
    simpa [Tables.rankKeysList] using hexp.2.2.1 k hk
  obtain ⟨hs, hsl, hds, hh34, off, hr, hP⟩ := hcp logMem ds _ _ _ hm hl hkb hsq hrk (hC _ _ _ c1)
  simp only [List.cons.injEq, and_true] at hr
  obtain ⟨h286, h287⟩ := hr
  -- the stack's log
  have hST0 := kn_stackTotal_lt (Tables.columnKappas_length logMem Tables.guestLogBytecode hs)
    (kn_columnKappas_le hh34 hm)
  have hr2 := (log2_holds.2 hκ hκ6 L _ _ (hrd ▸ hexp) rd hrd _).1 (hC _ _ _ c2)
  rw [h286, meaningLog2CeilExp_pow (by norm_num) hST0] at hr2
  simp only [List.cons.injEq, and_true] at hr2
  obtain ⟨hlt34, hr2⟩ := hr2
  obtain ⟨e, he, h290⟩ := rc_pow hκ L hrd (a := 10) (by norm_num)
    (by rw [e291, show (1024 : ℕ) = 2 ^ 10 from rfl, word_two_pow (by norm_num)]) r290
  have hm30 : max 16 (log2Ceil (Tables.stackTotal (columnKappas logMem Tables.guestLogBytecode hs)))
      = e + 20 := by
    have := congrArg (· * gen ^ 20) (m290.symm.trans h290)
    simp only [hr2, e289, mul_assoc, vsGinv20_mul, mul_one, ← pow_add] at this
    exact gen_pow_inj (by omega) (by omega) this
  have h30 : log2Ceil (Tables.stackTotal (columnKappas logMem Tables.guestLogBytecode hs)) ≤ 30 := by
    omega
  have hK := Tables.hypKappa_holds _ (Tables.columnKappas_length _ _ _) h30
  have hck := Tables.committedKappas_columnKappas logMem hs hsl
  have kc : ∀ c < Tables.nCommittedCols,
      ((0 :: logMem :: hs).getD (Tables.colKappaSrc c) 0 + Tables.colKappaAdj c) < 31 :=
    fun c hc ↦ by
      have := hK c hc
      rwa [hck, List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; omega),
        List.getElem_map, List.getElem_range] at this
  obtain ⟨h0, h1, h2, h3, h4, h5, rfl⟩ : ∃ h0 h1 h2 h3 h4 h5, hs = [h0, h1, h2, h3, h4, h5] := by
    match hs, (hsl : hs.length = 6) with
    | [h0, h1, h2, h3, h4, h5], _ => exact ⟨_, _, _, _, _, _, rfl⟩
  have k0 := kc 0 (by decide)
  have k4 := kc 5 (by decide)
  have k5 := kc 6 (by decide)
  have k18 := kc 21 (by decide)
  have k31 := kc 36 (by decide)
  have k38 := kc 44 (by decide)
  have k52 := kc 59 (by decide)
  have k66 := kc 73 (by decide)
  obtain ⟨s0, a0, s4, a4, s5, a5, s18, a18, s31, a31, s38, a38, s52, a52, s66, a66⟩ := colKappa_probe
  simp only [s0, a0, s4, a4, s5, a5, s18, a18, s31, a31, s38, a38, s52, a52, s66, a66,
    List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero] at k0 k4 k5 k18 k31 k38 k52 k66
  refine ⟨_, hsl, hds, by omega, ?_, by simp only [List.getD_cons_succ, List.getD_cons_zero]; omega,
    off, h286, h287, hP, hr2, by omega⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl | rfl | rfl | rfl | rfl | rfl) <;> omega

/-- `kappa_base`'s entries below `kbBound`, from the memory's log at most `30`, the heights below
`31` and the Keccak table's at most `24`. -/
theorem kb_bounds {p : E} {logMem : ℕ} {hs : List ℕ} (hl : hs.length = Tables.nTables)
    (hh : ∀ x ∈ hs, x < 31) (hm : logMem ≤ 30) (h5 : hs.getD 5 0 ≤ 24)
    (hkb : ReadsAt rd p (1 :: gen ^ logMem :: hs.map (gen ^ ·))) :
    ∀ i < Tables.nTables + 2, ∃ e < kbBound i, LoadHolds rd p i (ofK (addressOfIndex e)) := by
  match hs, (hl : hs.length = 6) with
  | [h0, h1, h2, h3, h4, h5'], _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hh
    simp only [List.getD_cons_succ, List.getD_cons_zero] at h5
    intro i hi
    change i < 8 at hi
    have hr := hkb i (by simp; omega)
    simp only [← gen_pow_eq_ofK]
    interval_cases i
    · exact ⟨0, by decide, by simpa using hr⟩
    · exact ⟨logMem, by show logMem < 31; omega, by simpa using hr⟩
    · exact ⟨h0, by show h0 < 31; omega, by simpa using hr⟩
    · exact ⟨h1, by show h1 < 31; omega, by simpa using hr⟩
    · exact ⟨h2, by show h2 < 31; omega, by simpa using hr⟩
    · exact ⟨h3, by show h3 < 31; omega, by simpa using hr⟩
    · exact ⟨h4, by show h4 < 31; omega, by simpa using hr⟩
    · exact ⟨h5', by show h5' < 25; omega, by simpa using hr⟩

theorem vsHeadT_noRet : Stmt.noRetList vsHeadT = true := by decide +kernel

theorem vsReadsT_noRet : Stmt.noRetList vsReadsT = true := by decide +kernel

theorem vsPushT_noRet : Stmt.noRetList vsPushT = true := by decide +kernel

theorem vsRootsT_noRet : Stmt.noRetList vsRootsT = true := by decide +kernel

theorem vsPre_length : (vsHeadT ++ vsReadsT ++ vsSizesT ++ vsPushT ++ vsRootsT ++ vsPlaceT).length ≤
    End.vsKbAt := by decide +kernel

theorem vsT_pre : vsT = (vsHeadT ++ vsReadsT ++ vsSizesT ++ vsPushT ++ vsRootsT ++ vsPlaceT) ++
    (vsOodT ++ vsDepthT ++ vsFpwT ++ vsCallsT ++ vsMapsT ++ vsCtabT ++ vsLamT ++ vsTailT) := by
  simp only [vsT, List.append_assoc]

/-- **`VsKnown`** from `certify_placement`'s specification, on a reader of the memory:
`kappa_base`'s entries below `kbBound`, from the body's first `vsKbAt` statements. -/
theorem vsKnown_of {κ : ℕ} (L : MemoryImage κ) (_hmin : minLogMem ≤ κ) (h32 : κ ≤ maxLogMem)
    (hrd : rd = L.read) (hcp : Tables.certify_placement_Spec rd)
    (σ : Val) (hexp : ExpTables rd (σ (.n 4)))
    (h : Stmt.HoldsList (coreProgram.Rel rd) rd σ ((Fn.body fn% «verify_sub»).take End.vsKbAt)
        True (fun _ ↦ True)) :
    ∀ i < Tables.nTables + 2, ∃ e < kbBound i, LoadHolds rd (σ (.n 131)) i (ofK (addressOfIndex e)) := by
  have hκ : κ ≤ 32 := h32.trans (by decide)
  have hκ6 : 6 ≤ κ := by
    have hm := mem_size hκ L (n := 34) (by norm_num) fun j hj ↦ ⟨_, hrd ▸ hexp.1 j hj⟩
    by_contra hlt
    have : 2 ^ κ ≤ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hle : CallRel.Le (coreProgram.Rel rd) (coreProgram.Rel rd) := fun _ _ _ h ↦ h
  rw [show Fn.body fn% «verify_sub» = vsT from vs_body, vsT_pre, List.take_append,
    List.take_of_length_le vsPre_length] at h
  simp only [holdsList_append] at h
  have h := ((holdsList_noRet _ vsHeadT_noRet _ _).1 h).2
  have h := ((holdsList_noRet _ vsReadsT_noRet _ _).1 h).2
  obtain ⟨-, logMem, -, -, -, -, -, hm32, -, -, ds, hdl, -, hkb, -, h⟩ := vsSizesT_holds hκ L hrd hle h
  have h := ((holdsList_noRet _ vsPushT_noRet _ _).1 h).2
  have h := ((holdsList_noRet _ vsRootsT_noRet _ _).1 h).2
  obtain ⟨⟨hs, hsl, rfl, hm30, hh, h5, -⟩, -⟩ :=
    vsPlaceT_known hκ hκ6 L hrd hle hcp hexp (hm32.trans (by norm_num)) hdl hkb h
  exact kb_bounds hsl hh hm30 h5 hkb

end
end LeanVM.Guest.B1.VerifySub
