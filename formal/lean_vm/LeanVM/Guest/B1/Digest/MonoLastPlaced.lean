/-
  LeanVM.Guest.B1.Digest.MonoLastPlaced

  `child_claim_list_mono_last__L{k}_L{f}` complete, placed, within its frame, on a child's claim list held by the
  caller's memory (`ChildMem`), by a tree popping its claims' gaps.
-/

module

public import LeanVM.Guest.B1.Digest.MonoLast
public import LeanVM.Guest.B1.Digest.ChildMem
public import LeanVM.Guest.B1.Digest.RefLoads
public import LeanVM.Guest.B1.Digest.PlacedPops
public import LeanVM.Guest.B1.Digest.ValidPops
public import LeanVM.Guest.Budget.Bounded
import LeanVM.Guest.B1.Digest.CompleteSmall
import LeanVM.Guest.B1.Digest.Chain
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.Value.Bits
import Mathlib.Tactic.Ring

/-!
# The last claims of a gap walk, placed

On the honest memory (`ChildMem`: claim `j` at slot `o j` marked `base`, its cells in the caller's table), claims
`s ..< s + k` walked from the slot after claim `s - 1` (`mStart o s`) by the gaps `gapsW o s k` hold
`MonoLastAt` (`monoLastAt_honest`, any digest on a free reader). `mlast_completeAtBP`: each of the `34`
specializations (`ml_tab`: its map's loads `mlLoads`, its gap hints' owners) is complete, placed, within its frame,
by a tree popping `gapPops o s k`.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Ref
open LeanVM.Guest.Value
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1 (LowDef CompleteAtDTBR Returns)
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

variable {rd : Reader}

/-! ## The honest memory -/

theorem loadHolds_gpow {a off a' off' : ℕ} {v : E} (h : a + off = a' + off') :
    LoadHolds rd (gen ^ a) off v ↔ LoadHolds rd (gen ^ a') off' v := by
  unfold LoadHolds
  rw [Da.limb0_gen_pow_mul, Da.limb0_gen_pow_mul, h]
  exact ⟨fun h => ⟨gen_pow_isInK _, h.2⟩, fun h => ⟨gen_pow_isInK _, h.2⟩⟩

/-- A word of a memory defined below `2^κ`. -/
theorem load_low {κ a : ℕ} (hlow : LowDef κ rd) (ha : a < 2 ^ κ) : ∃ t, LoadHolds rd (gen ^ a) 0 t := by
  rw [gen_pow_eq_ofK]; exact memOK_load hlow.low ha

/-- A word of a memory holding a layout, in its region. -/
theorem load_region {L : Layout} (hm : MemL rd L) {i : ℕ} (hi : RegionL L i) : ∃ t, LoadHolds rd (gen ^ i) 0 t := by
  obtain ⟨q, hq, h1, h2⟩ := hi
  have := hm q hq (i - q.1) (by omega)
  rw [← gen_pow_eq_ofK] at this
  exact ⟨_, (loadHolds_gpow (by omega)).mp this⟩

/-- **Claims `s ..< s + k`'s gaps.** -/
noncomputable def gapsW (o : ℕ → ℕ) (s k : ℕ) : List E := (List.range k).map fun i => gen ^ mGap o (s + i)

theorem gapsW_getD {o : ℕ → ℕ} {s k i : ℕ} (hi : i < k) : (gapsW o s k).getD i 0 = gen ^ mGap o (s + i) := by
  simp [gapsW, List.getD_eq_getElem?_getD, hi]

theorem gapsW_length {o : ℕ → ℕ} {s k : ℕ} : (gapsW o s k).length = k := by simp [gapsW]

/-- **The walk's slot after `j` of claims `s ..< s + k`**: `g^x`, `x + j` the slot after claim `s + j - 1`. -/
theorem covW_gapsW {o : ℕ → ℕ} {s k : ℕ} (hinc : ∀ i < k, mStart o (s + i) ≤ o (s + i)) (r : ℕ) :
    ∀ j ≤ k, ∃ x, covW (gen ^ (r + mStart o s)) (gapsW o s k) j = gen ^ x ∧ x + j = r + mStart o (s + j)
  | 0, _ => ⟨r + mStart o s, rfl, by simp⟩
  | j + 1, hj => by
    obtain ⟨x, hx, he⟩ := covW_gapsW hinc r j (by omega)
    refine ⟨x + mGap o (s + j), ?_, ?_⟩
    · show covW _ _ j * _ = _
      rw [hx, gapsW_getD (by omega), pow_add]
    · have h1 := hinc j (by omega)
      rw [show s + (j + 1) = s + j + 1 by omega, mStart_succ]
      simp only [mGap]; omega

/-- **The walk's table entry after `j` of claims `s ..< s + k`**, as `covW_gapsW`. -/
theorem entW_gapsW {o : ℕ → ℕ} {s k : ℕ} (hinc : ∀ i < k, mStart o (s + i) ≤ o (s + i)) (r : ℕ) :
    ∀ j ≤ k, ∃ y, entW (gen ^ (r + claimCells * mStart o s)) (gapsW o s k) j = gen ^ y ∧
      y + claimCells * j = r + claimCells * mStart o (s + j)
  | 0, _ => ⟨r + claimCells * mStart o s, rfl, by simp⟩
  | j + 1, hj => by
    obtain ⟨y, hy, he⟩ := entW_gapsW hinc r j (by omega)
    refine ⟨y + (mGap o (s + j) + mGap o (s + j)), ?_, ?_⟩
    · show entW _ _ j * _ = _
      rw [hy, gapsW_getD (by omega), pow_add, pow_add]
    · have h1 := hinc j (by omega)
      rw [show s + (j + 1) = s + j + 1 by omega, mStart_succ]
      simp only [mGap, claimCells] at he ⊢; omega

/-- The claims' cells from claim `s`. -/
noncomputable def cellsFrom (cells : List E) (s k : ℕ) : List E :=
  (List.range (claimCells * k)).map fun i => cells.getD (claimCells * s + i) 0

/-- **Claims `s ..< s + k` of a child's list on the honest memory are the walk's.** -/
theorem monoClaims_honest {κ rg eP L n s k : ℕ} {o : ℕ → ℕ} {cells : List E} {base : E}
    (hlow : LowDef κ rd) (hκ : 23 ≤ κ) (hL : L < 2 ^ 23) (hm : ChildMem rd rg eP L n o cells (fun _ => base))
    (hinc : ∀ i < k, mStart o (s + i) ≤ o (s + i)) (hsk : s + k ≤ n) :
    ∀ j < k, MonoClaimAt rd (gen ^ (rg + mStart o s)) (gen ^ (eP + claimCells * mStart o s)) base (gapsW o s k) j
      (cellsFrom cells s k) := by
  intro j hj
  obtain ⟨hoL, hmk, hc⟩ := hm (s + j) (by omega)
  obtain ⟨x, hx, hxe⟩ := covW_gapsW hinc rg (j + 1) hj
  obtain ⟨y, hy, hye⟩ := entW_gapsW hinc eP (j + 1) hj
  rw [show s + (j + 1) = s + j + 1 by omega, mStart_succ] at hxe hye
  have h23 : 2 ^ 23 ≤ 2 ^ κ := Nat.pow_le_pow_right (by norm_num) hκ
  have hgap : mGap o (s + j) < 2 ^ κ := by simp only [mGap]; omega
  refine ⟨?_, ?_, fun c hc' => ?_⟩
  · rw [gapsW_getD hj]; exact load_low hlow hgap
  · rw [hx]
    rw [← pow_add] at hmk
    exact (loadHolds_gpow (by omega)).mp hmk
  · rw [hy]
    have h := hc c hc'
    have hlt : claimCells * j + c < claimCells * k := by simp only [claimCells] at hc' ⊢; omega
    have hv : (cellsFrom cells s k).getD (claimCells * j + c) 0 = cells.getD (claimCells * (s + j) + c) 0 := by
      simp only [cellsFrom, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt, Option.map_some,
        Option.getD_some, Nat.mul_add, Nat.add_assoc]
    rw [hv]
    exact (loadHolds_gpow (by simp only [claimCells] at hye ⊢; omega)).mp h

/-- **The walk's end on the honest memory**: the slot after claim `s + k - 1`, `q · g^rg`, `q` range checked
against `g^L`. -/
theorem monoEnd_honest {κ rg L s k : ℕ} {o : ℕ → ℕ} (hlow : LowDef κ rd) (hκ : 23 ≤ κ) (hL : L < 2 ^ 23)
    (hinc : ∀ i < k, mStart o (s + i) ≤ o (s + i)) (hend : mStart o (s + k) ≤ L) (hk : k < 64) :
    ∃ q, covW (gen ^ (rg + mStart o s)) (gapsW o s k) k * word (2 ^ k) 0 = q * gen ^ rg ∧
      RangeChecked rd q (gen ^ L) := by
  obtain ⟨x, hx, hxe⟩ := covW_gapsW hinc rg k le_rfl
  have h23 : 2 ^ 23 ≤ 2 ^ κ := Nat.pow_le_pow_right (by norm_num) hκ
  obtain ⟨t1, h1⟩ := load_low hlow (show mStart o (s + k) < 2 ^ κ by omega)
  obtain ⟨t2, h2⟩ := load_low hlow (show L - mStart o (s + k) < 2 ^ κ by omega)
  refine ⟨gen ^ mStart o (s + k), ?_, gen ^ (L - mStart o (s + k)), t1, t2, h1, ?_, h2⟩
  · rw [hx, word_two_pow hk, ← pow_add, ← pow_add, hxe, Nat.add_comm]
  · rw [← pow_add]; congr 1; omega

/-- **The last claims on the honest memory**: claims `s ..< s + k` from the slot and entry after claim `s - 1`,
the record `rec`'s token unless fresh, any digest (a free reader). -/
theorem monoLastAt_honest {κ k f rg eP L n s : ℕ} {o : ℕ → ℕ} {cells : List E} {rec base : E}
    (hlow : LowDef κ rd) (hκ : 23 ≤ κ) (hL : L < 2 ^ 23) (hm : ChildMem rd rg eP L n o cells (fun _ => base))
    (hinc : ∀ i < k, mStart o (s + i) ≤ o (s + i)) (hsk : s + k ≤ n) (hend : mStart o (s + k) ≤ L)
    (hk : k < 64) (htok : f ≠ 1 → ∃ t, LoadHolds rd rec fsToken t) (d0 d1 : E) :
    MonoLastAt k f rd (gapsW o s k)
      [rec, gen ^ (rg + mStart o s), gen ^ (eP + claimCells * mStart o s), gen ^ rg, base, gen ^ L] [d0, d1] := by
  have hf := hlow.free_eq
  have ht0 : ∃ t0, TokOk rd f rec t0 := by
    by_cases h1 : f = 1
    · exact ⟨none, by rw [TokOk, ite_eq_left h1]⟩
    · obtain ⟨t, ht⟩ := htok h1
      exact ⟨some t, by rw [TokOk, ite_eq_right h1]; exact ⟨t, rfl, ht⟩⟩
  obtain ⟨t0, ht0⟩ := ht0
  obtain ⟨q, hq, hr⟩ := monoEnd_honest (rg := rg) hlow hκ hL hinc hend hk
  refine ⟨t0, ht0, ?_⟩
  split
  · rename_i hk0
    subst hk0
    refine ⟨ChainR.free hf _ _ _ _ _, q, ?_, hr⟩
    rw [← hq]; simp [covW, word_one]
  · exact ⟨cellsFrom cells s k, gapsW_length, by simp [cellsFrom],
      monoClaims_honest hlow hκ hL hm hinc hsk, ChainR.free hf _ _ _ _ _, q, hq, hr⟩


/-! ## The specializations -/

/-- `child_claim_list_mono_last__L{k}_L{f}`'s loads, in order: claim `j`'s slot and cells, then the record's token
unless fresh. -/
def mlLoads (k f : ℕ) : List (Tm CmName × ℕ) :=
  (List.range k).flatMap (fun j => (cmlCov (j + 1), j) ::
    (List.range claimCells).map fun c => (cmlEnt (j + 1), claimCells * j + c)) ++
    if f = 1 then [] else [(.v .rcd, fsToken)]

/-- `child_claim_list_mono_last__L{k}_L{f}`'s gap hints: claim `j`'s at value `6 + 7 j`. -/
def mlGapPos (k : ℕ) : List (ℕ × CmName) := (List.range k).map fun j => (6 + 7 * j, .gap j)

/-- The checks of `child_claim_list_mono_last__L{k}_L{f}`'s core function `fn` against its map `m`: atoms then a
return, none placing a buffer or an address, its loads `mlLoads k f`, its hints the gaps at `mlGapPos k`. -/
def mlOk (k f : ℕ) (fn : Fn) (m : Map CmName) : Bool :=
  match atomsRet fn.body with
  | some (as, _) => as.all (fun a => !atomAllocB a) && decide (as.filterMap atomAddr? = []) &&
      ownersAt m (mlGapPos k) && mapLoadsOk m (as.filterMap atomLoad?) (mlLoads k f) &&
      decide (as.flatMap atomWit = (mlGapPos k).map fun p => ("child_claim_gap", .stack [.n p.1]))
  | none => false

/-- **Each specialization, its map and its checks.** -/
theorem ml_tab : ∀ k f, k < 17 → f < 2 → ∃ (fn : Fn) (m : Map CmName),
    coreProgram.find? (mlNames.getD (17 * f + k) 0) = some fn ∧
      coreProgram.loop (mlNames.getD (17 * f + k) 0) = false ∧ m.check fn (cmlRef k f) = true ∧
      mlOk k f fn m = true
  | 0, 0, _, _ => ⟨_, cmlMap0_0,
    coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L0_L0») rfl, by decide +kernel, cml_linked0_0,
    by decide +kernel⟩
  | 1, 0, _, _ => ⟨_, cmlMap1_0,
    coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L1_L0») rfl, by decide +kernel, cml_linked1_0,
    by decide +kernel⟩
  | 2, 0, _, _ => ⟨_, cmlMap2_0,
    coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L2_L0») rfl, by decide +kernel, cml_linked2_0,
    by decide +kernel⟩
  | 3, 0, _, _ => ⟨_, cmlMap3_0,
    coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L3_L0») rfl, by decide +kernel, cml_linked3_0,
    by decide +kernel⟩
  | 4, 0, _, _ => ⟨_, cmlMap4_0,
    coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L4_L0») rfl, by decide +kernel, cml_linked4_0,
    by decide +kernel⟩
  | 5, 0, _, _ => ⟨_, cmlMap5_0,
    coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L5_L0») rfl, by decide +kernel, cml_linked5_0,
    by decide +kernel⟩
  | 6, 0, _, _ => ⟨_, cmlMap6_0,
    coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L6_L0») rfl, by decide +kernel, cml_linked6_0,
    by decide +kernel⟩
  | 7, 0, _, _ => ⟨_, cmlMap7_0,
    coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L7_L0») rfl, by decide +kernel, cml_linked7_0,
    by decide +kernel⟩
  | 8, 0, _, _ => ⟨_, cmlMap8_0,
    coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L8_L0») rfl, by decide +kernel, cml_linked8_0,
    by decide +kernel⟩
  | 9, 0, _, _ => ⟨_, cmlMap9_0,
    coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L9_L0») rfl, by decide +kernel, cml_linked9_0,
    by decide +kernel⟩
  | 10, 0, _, _ => ⟨_, cmlMap10_0,
    coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L10_L0») rfl, by decide +kernel, cml_linked10_0,
    by decide +kernel⟩
  | 11, 0, _, _ => ⟨_, cmlMap11_0,
    coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L11_L0») rfl, by decide +kernel, cml_linked11_0,
    by decide +kernel⟩
  | 12, 0, _, _ => ⟨_, cmlMap12_0,
    coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L12_L0») rfl, by decide +kernel, cml_linked12_0,
    by decide +kernel⟩
  | 13, 0, _, _ => ⟨_, cmlMap13_0,
    coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L13_L0») rfl, by decide +kernel, cml_linked13_0,
    by decide +kernel⟩
  | 14, 0, _, _ => ⟨_, cmlMap14_0,
    coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L14_L0») rfl, by decide +kernel, cml_linked14_0,
    by decide +kernel⟩
  | 15, 0, _, _ => ⟨_, cmlMap15_0,
    coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L15_L0») rfl, by decide +kernel, cml_linked15_0,
    by decide +kernel⟩
  | 16, 0, _, _ => ⟨_, cmlMap16_0,
    coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L16_L0») rfl, by decide +kernel, cml_linked16_0,
    by decide +kernel⟩
  | 0, 1, _, _ => ⟨_, cmlMap0_1,
    coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L0_L1») rfl, by decide +kernel, cml_linked0_1,
    by decide +kernel⟩
  | 1, 1, _, _ => ⟨_, cmlMap1_1,
    coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L1_L1») rfl, by decide +kernel, cml_linked1_1,
    by decide +kernel⟩
  | 2, 1, _, _ => ⟨_, cmlMap2_1,
    coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L2_L1») rfl, by decide +kernel, cml_linked2_1,
    by decide +kernel⟩
  | 3, 1, _, _ => ⟨_, cmlMap3_1,
    coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L3_L1») rfl, by decide +kernel, cml_linked3_1,
    by decide +kernel⟩
  | 4, 1, _, _ => ⟨_, cmlMap4_1,
    coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L4_L1») rfl, by decide +kernel, cml_linked4_1,
    by decide +kernel⟩
  | 5, 1, _, _ => ⟨_, cmlMap5_1,
    coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L5_L1») rfl, by decide +kernel, cml_linked5_1,
    by decide +kernel⟩
  | 6, 1, _, _ => ⟨_, cmlMap6_1,
    coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L6_L1») rfl, by decide +kernel, cml_linked6_1,
    by decide +kernel⟩
  | 7, 1, _, _ => ⟨_, cmlMap7_1,
    coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L7_L1») rfl, by decide +kernel, cml_linked7_1,
    by decide +kernel⟩
  | 8, 1, _, _ => ⟨_, cmlMap8_1,
    coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L8_L1») rfl, by decide +kernel, cml_linked8_1,
    by decide +kernel⟩
  | 9, 1, _, _ => ⟨_, cmlMap9_1,
    coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L9_L1») rfl, by decide +kernel, cml_linked9_1,
    by decide +kernel⟩
  | 10, 1, _, _ => ⟨_, cmlMap10_1,
    coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L10_L1») rfl, by decide +kernel, cml_linked10_1,
    by decide +kernel⟩
  | 11, 1, _, _ => ⟨_, cmlMap11_1,
    coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L11_L1») rfl, by decide +kernel, cml_linked11_1,
    by decide +kernel⟩
  | 12, 1, _, _ => ⟨_, cmlMap12_1,
    coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L12_L1») rfl, by decide +kernel, cml_linked12_1,
    by decide +kernel⟩
  | 13, 1, _, _ => ⟨_, cmlMap13_1,
    coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L13_L1») rfl, by decide +kernel, cml_linked13_1,
    by decide +kernel⟩
  | 14, 1, _, _ => ⟨_, cmlMap14_1,
    coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L14_L1») rfl, by decide +kernel, cml_linked14_1,
    by decide +kernel⟩
  | 15, 1, _, _ => ⟨_, cmlMap15_1,
    coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L15_L1») rfl, by decide +kernel, cml_linked15_1,
    by decide +kernel⟩
  | 16, 1, _, _ => ⟨_, cmlMap16_1,
    coreProgram_find?_at (j := idx% «child_claim_list_mono_last__L16_L1») rfl, by decide +kernel, cml_linked16_1,
    by decide +kernel⟩
  | k + 17, _, hk, _ => absurd hk (by omega)
  | _, f + 2, _, hf => absurd hf (by omega)

/-! ## Placed -/

/-- **`child_claim_list_mono_last__L{k}_L{f}` is complete, placed, within its frame, by a tree popping its claims'
gaps**: claims `s ..< s + k` of a child's list held by the caller's words (`ChildMem`), from the slot and entry
after claim `s - 1`, the record `rec`'s token among the caller's words unless fresh, any digest. -/
theorem mlast_completeAtBP (fs : FnId → ℕ) (cert : FnId → V → ℕ) {k f κ : ℕ} (hk : k < 17) (hf : f < 2)
    (hκ : 23 ≤ κ) {Lin : Layout} {rec base : E} {rg eP L n s : ℕ} {o : ℕ → ℕ} {cells : List E} (hL : L < 2 ^ 23)
    (hmem : ∀ rd, MemL rd Lin → ChildMem rd rg eP L n o cells (fun _ => base))
    (hinc : ∀ i < k, mStart o (s + i) ≤ o (s + i)) (hsk : s + k ≤ n) (hend : mStart o (s + k) ≤ L)
    (hR2 : ∀ j < n, RegionL Lin (rg + o j)) (hR3 : ∀ j < n, ∀ c < claimCells, RegionL Lin (eP + claimCells * o j + c))
    (hrec : f ≠ 1 → ∃ rP, rec = gen ^ rP ∧ RegionL Lin (rP + fsToken)) (d0 d1 : E) :
    CompleteAtDTBR fs cert κ (mlNames.getD (17 * f + k) 0) Lin
      [rec, gen ^ (rg + mStart o s), gen ^ (eP + claimCells * mStart o s), gen ^ rg, base, gen ^ L]
      (Returns [d0, d1]) (fun rd t => t.pops coreProgram rd = gapPops o s k) (fs (mlNames.getD (17 * f + k) 0)) := by
  obtain ⟨fn, m, hfind, hloop, hchk, hok⟩ := ml_tab k f hk hf
  unfold mlOk at hok
  split at hok
  swap
  · exact absurd hok (by simp)
  rename_i as vs has
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨hna, hadr⟩, hown⟩, hld⟩, hwit⟩ := hok
  have hb := atomsRet_eq has
  intro fp
  refine ⟨fs _, [], [d0, d1], [], le_rfl, ⟨rfl, rfl⟩, fun q hq => by simp at hq, B1.disj_nil,
    fun rd hlow hm => ?_⟩
  simp only [List.append_nil, List.nil_append] at hm
  have hcm := hmem rd hm
  have htok : f ≠ 1 → ∃ t, LoadHolds rd rec fsToken t := fun h1 => by
    obtain ⟨rP, rfl, hr⟩ := hrec h1
    obtain ⟨t, ht⟩ := load_region hm hr
    exact ⟨t, (loadHolds_gpow (by omega)).mp ht⟩
  obtain ⟨ρ, hp, hsat, hr, hg⟩ := cmlRef_bwdAt
    (monoLastAt_honest hlow hκ hL hcm hinc hsk hend (by omega) htok d0 d1)
  obtain ⟨hp', hpos, hh⟩ := Map.check_bwd_at (C := coreProgram.Rel rd) (kret := fun r => r = [d0, d1]) hchk hown
    hsat hr
  rw [hb] at hh
  obtain ⟨hat, hret⟩ := holdsList_atomsRet as vs hh
  have hpp := hp
  simp only [cmlRef, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hpp
  obtain ⟨hρ0, hρ1, hρ2, -, -, -⟩ := hpp
  refine relAtInP_leaf hfind hb hloop hna (hp'.trans hp) hat hret
    (fun q hq => by rw [hadr] at hq; exact absurd hq List.not_mem_nil) (fun q hq => ?_)
    (fun i hi => by obtain ⟨q, hq, -⟩ := hi; simp at hq) ?_
  · obtain ⟨e, he, hq1, hq2⟩ := mapLoadsOk_mem hld ρ q hq
    rw [hq1, hq2]
    simp only [mlLoads, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_map] at he
    rcases he with ⟨j, hj, rfl | ⟨c, hc, rfl⟩⟩ | he
    · obtain ⟨x, hx, hxe⟩ := covW_gapsW hinc rg (j + 1) hj
      rw [show s + (j + 1) = s + j + 1 by omega, mStart_succ] at hxe
      refine ⟨x + j, ?_, Or.inl ?_⟩
      · rw [cmlCov_eval ρ _ hg, hρ1, hx, Da.limb0_gen_pow_mul]
      · rw [show x + j = rg + o (s + j) by omega]; exact hR2 _ (by omega)
    · obtain ⟨y, hy, hye⟩ := entW_gapsW hinc eP (j + 1) hj
      rw [show s + (j + 1) = s + j + 1 by omega, mStart_succ] at hye
      refine ⟨y + (claimCells * j + c), ?_, Or.inl ?_⟩
      · rw [cmlEnt_eval ρ _ hg, hρ2, hy, Da.limb0_gen_pow_mul]
      · rw [show y + (claimCells * j + c) = eP + claimCells * o (s + j) + c by
          simp only [claimCells] at hye ⊢; omega]
        exact hR3 _ (by omega) c hc
    · split at he
      · simp at he
      · rename_i h1
        simp only [List.mem_singleton] at he
        subst he
        obtain ⟨rP, rfl, hreg⟩ := hrec h1
        exact ⟨rP + fsToken, by simp only [Tm.eval, hρ0, Da.limb0_gen_pow_mul], Or.inl hreg⟩
  · rw [flatMap_atom_pops, hwit, gapPops, mlGapPos, List.map_map, List.map_map]
    refine List.map_congr_left fun j hj => ?_
    rw [List.mem_range] at hj
    have := hpos (6 + 7 * j, .gap j) (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
    simp only [Function.comp_apply, Dest.words, List.map_cons, List.map_nil, this, hg, gapsW_getD hj]

end
end LeanVM.Guest.B1.Digest
