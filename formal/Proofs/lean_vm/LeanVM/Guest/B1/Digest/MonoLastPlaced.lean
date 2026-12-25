/-
  LeanVM.Guest.B1.Digest.MonoLastPlaced

  `child_claim_list_mono_last__L{k}` complete, placed, within its frame, on a child's claim list held by the
  caller's memory (`ChildMem`) and the honest record before its claims, by a tree popping its claims' gaps.
-/

module

public import LeanVM.Guest.B1.Digest.MonoLast
public import LeanVM.Guest.B1.Digest.ChildMem
public import LeanVM.Guest.B1.Digest.RefLoads
public import LeanVM.Guest.B1.Digest.PlacedPops
public import LeanVM.Guest.B1.Digest.ValidPops
public import LeanVM.Guest.Budget.Bounded
public import LeanVM.Guest.B1.Digest.ChainKids
public import LeanVM.Guest.CoreMode.Fn.child_claim_list_mono_last.Data
import LeanVM.Guest.B1.Digest.CompleteSmall
import LeanVM.Guest.B1.Digest.Chain
import LeanVM.Guest.B1.Common.Find
import LeanVM.Core.Value.Bits
import Mathlib.Tactic.Ring

/-!
# The last claims of a gap walk, placed

On the honest memory (`ChildMem W.cells`: claim `j` at slot `o j` marked `base`, its cells in the caller's table), claims
`s ..< s + k` walked from the slot after claim `s - 1` (`mStart o s`) by the gaps `gapsW o s k` hold
`MonoLastAt W.cells` from the record holding the state after the first `s` claims, the slot and entry (`monoLastAt_honest`,
the list's digest). `mlast_completeAtBP`: each of the `17` specializations (`ml_tab`: its map's loads `mlLoads W.cells`, its
gap hints' owners) is complete, placed, within its frame, by a tree popping `gapPops o s k`.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.Ref
open LeanVM.Core.Value LeanVM.Core.Value.Keccak LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1 (LowDef CompleteAtDTBR Returns)
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Guest.CoreMode.Own.child_claim_list_mono_last (mlGap mlStride)

@[expose] public section

variable {nc : ℕ} {W : ListFns}

variable {rd : Reader}

/-! ## The honest memory -/

theorem loadHolds_gpow {a off a' off' : ℕ} {v : E} (h : a + off = a' + off') :
    LoadHolds rd (gen ^ a) off v ↔ LoadHolds rd (gen ^ a') off' v := by
  unfold LoadHolds
  rw [Da.limb0_gen_pow_mul, Da.limb0_gen_pow_mul, h]
  exact ⟨fun h => ⟨gen_pow_isInK _, h.2⟩, fun h => ⟨gen_pow_isInK _, h.2⟩⟩

/-- A word of a memory defined below `2^κ`. -/
theorem load_low {κ a : ℕ} (hlow : LowDef κ rd) (ha : a < 2 ^ κ) : ∃ t, LoadHolds rd (gen ^ a) 0 t := by
  rw [gen_pow_eq_ofK]; exact memOK_load hlow ha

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
    ∀ j ≤ k, ∃ y, entW nc (gen ^ (r + nc * mStart o s)) (gapsW o s k) j = gen ^ y ∧
      y + nc * j = r + nc * mStart o (s + j)
  | 0, _ => ⟨r + nc * mStart o s, rfl, by simp⟩
  | j + 1, hj => by
    obtain ⟨y, hy, he⟩ := entW_gapsW hinc r j (by omega)
    refine ⟨y + nc * mGap o (s + j), ?_, ?_⟩
    · show entW nc _ _ j * _ = _
      rw [hy, gapsW_getD (by omega), pow_add, pow_mul']
    · have h1 := hinc j (by omega)
      rw [show s + (j + 1) = s + j + 1 by omega, mStart_succ]
      have e1 : nc * mGap o (s + j) + nc * mStart o (s + j) = nc * o (s + j) := by
        rw [← Nat.mul_add]; congr 1; simp only [mGap]; omega
      rw [Nat.mul_add nc j 1, Nat.mul_add nc (o (s + j)) 1]; omega

/-- The claims' cells from claim `s`. -/
noncomputable def cellsFrom (nc : ℕ) (cells : List E) (s k : ℕ) : List E :=
  (List.range (nc * k)).map fun i => cells.getD (nc * s + i) 0

/-- **Claims `s ..< s + k` of a child's list on the honest memory are the walk's.** -/
theorem monoClaims_honest {κ rg eP L n s k : ℕ} {o : ℕ → ℕ} {cells : List E} {base : E}
    (hlow : LowDef κ rd) (hκ : 23 ≤ κ) (hL : L < 2 ^ 23) (hm : ChildMem nc rd rg eP L n o cells (fun _ => base))
    (hinc : ∀ i < k, mStart o (s + i) ≤ o (s + i)) (hsk : s + k ≤ n) :
    ∀ j < k, MonoClaimAt nc rd (gen ^ (rg + mStart o s)) (gen ^ (eP + nc * mStart o s)) base (gapsW o s k) j
      (cellsFrom nc cells s k) := by
  intro j hj
  obtain ⟨hoL, hmk, hc, -⟩ := hm (s + j) (by omega)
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
    have hlt : nc * j + c < nc * k := cell_lt hj hc'
    have hv : (cellsFrom nc cells s k).getD (nc * j + c) 0 = cells.getD (nc * (s + j) + c) 0 := by
      simp only [cellsFrom, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt, Option.map_some,
        Option.getD_some, Nat.mul_add, Nat.add_assoc]
    rw [hv]
    rw [Nat.mul_add nc j 1, Nat.mul_add nc (o (s + j)) 1] at hye
    exact (loadHolds_gpow (by omega)).mp h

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

/-- **The last claims on the honest memory**: claims `s ..< s + k`, the last of a child's list, from the record at
`g^rP` holding the state after the first `s` (`B` blocks), then the slot and entry after claim `s - 1`; the digest
the list's. -/
theorem monoLastAt_honest {κ k rg eP L n s B rP : ℕ} {o : ℕ → ℕ} {cells : List E} {base : E}
    (hlow : LowDef κ rd) (hκ : 23 ≤ κ) (hL : L < 2 ^ 23) (hm : ChildMem nc rd rg eP L n o cells (fun _ => base))
    (hinc : ∀ i < k, mStart o (s + i) ≤ o (s + i)) (hsk : s + k = n) (hl : cells.length = nc * n)
    (hend : mStart o (s + k) ≤ L) (hk : k < 64)
    (hcs : ∀ x ∈ cells, x.limb 2 = 0) (hSB : 16 * (nc * s) = rate * B)
    (hin : RecState rd (gen ^ rP) (absorbChunks B zeroState (cellsBytes (cells.take (nc * s)))))
    (hc0 : LoadHolds rd (gen ^ rP) keccakState (gen ^ (rg + mStart o s)))
    (he0 : LoadHolds rd (gen ^ rP) (keccakState + 1) (gen ^ (eP + nc * mStart o s))) {d0 d1 : E}
    (hd : [d0, d1] = digestCells (keccak256 (cellsBytes cells))) :
    MonoLastAt nc k rd (gapsW o s k) [gen ^ rP, gen ^ rg, base, gen ^ L] [d0, d1] := by
  obtain ⟨q, hq, hr⟩ := monoEnd_honest (rg := rg) hlow hκ hL hinc hend hk
  have hl' : cells.length = nc * s + nc * k := by rw [hl, ← hsk, Nat.mul_add]
  have hp : (cellsBytes (cells.take (nc * s))).length = rate * B := by
    rw [length_cellsBytes, List.length_take, Nat.min_eq_left (by omega), hSB]
  have hdl : (cells.drop (nc * s)).length ≤ nc * k := by simp only [List.length_drop]; omega
  have hd' : [d0, d1] = digestCells (keccak256 (cellsBytes (cells.take (nc * s)) ++
      cellsBytes (cells.drop (nc * s)))) := by
    rw [← cellsBytes_append, List.take_append_drop]; exact hd
  refine ⟨_, hin, _, _, hc0, fun _ => he0, ?_⟩
  split
  · rename_i hk0
    subst hk0
    refine ⟨?_, q, ?_, hr⟩
    · have hnil : cells.drop (nc * s) = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [hnil] at hd'
      exact chain_zero.mpr (lastChain_honest (nc := nc) (k := 0) (cells := []) hp (InitR.stateCells _) rfl (by simp) hd')
    · rw [← hq]; simp [covW, word_one]
  · refine ⟨cellsFrom nc cells s k, gapsW_length, by simp [cellsFrom],
      monoClaims_honest hlow hκ hL hm hinc (by omega), hm.pad_from (by omega), ?_, q, hq, hr⟩
    rw [cellsFrom, map_getD_slice (by omega), List.take_of_length_le hdl]
    exact lastChain_honest hp (InitR.stateCells _) (by simp only [List.length_drop]; omega)
      (fun x hx => hcs x (List.mem_of_mem_drop hx)) hd'

/-- A command of a satisfied list is satisfied. -/
theorem sat_of_mem {X : Type} {ρ : X → E} {c : Cmd X} :
    ∀ {l : List (Cmd X)}, c ∈ l → Cmd.SatList rd ρ l → Cmd.Sat rd ρ c
  | [], hm, _ => absurd hm List.not_mem_nil
  | _ :: _, hm, h => by
    rw [Cmd.satList_cons] at h
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h.1
    · exact sat_of_mem hm h.2

/-! ## The specializations -/

/-- The record's cells' loads. -/
def mlRecLoads : List (Tm CmName × ℕ) := (List.range keccakState).map fun c => (.v .rcd, c)

/-- The claims' loads: claim `j`'s slot and cells. -/
def mlClaimLoads (nc k : ℕ) : List (Tm CmName × ℕ) :=
  (List.range k).flatMap fun j => (cmlCov (j + 1), j) ::
    (List.range nc).map fun c => (cmlEnt nc (j + 1), nc * j + c)

/-- `child_claim_list_mono_last__L{k}`'s loads, in order: for no claims the record's cells then its slot; else its
slot and entry, the claims' slots and cells, the record's cells. -/
def mlLoads (nc k : ℕ) : List (Tm CmName × ℕ) :=
  if k = 0 then mlRecLoads ++ [(.v .rcd, keccakState)]
  else [(.v .rcd, keccakState), (.v .rcd, keccakState + 1)] ++ mlClaimLoads nc k ++ mlRecLoads

theorem mem_mlLoads {k : ℕ} {e : Tm CmName × ℕ} (h : e ∈ mlLoads nc k) :
    (∃ i < monoRec, e = (.v .rcd, i)) ∨ e ∈ mlClaimLoads nc k := by
  have hr : e ∈ mlRecLoads → ∃ i < monoRec, e = (.v .rcd, i) := fun h => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    exact ⟨i, by simp only [List.mem_range, keccakState, monoRec] at hi ⊢; omega, rfl⟩
  unfold mlLoads at h
  split at h
  · rcases List.mem_append.mp h with h | h
    · exact Or.inl (hr h)
    · exact Or.inl ⟨keccakState, by decide, List.mem_singleton.mp h⟩
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with ((rfl | rfl) | h) | h
    · exact Or.inl ⟨keccakState, by decide, rfl⟩
    · exact Or.inl ⟨keccakState + 1, by decide, rfl⟩
    · exact Or.inr h
    · exact Or.inl (hr h)

/-- `child_claim_list_mono_last__L{k}`'s gap hints: claim `j`'s at value `mlGap + mlStride j`. -/
def mlGapPos (nc k : ℕ) : List (ℕ × CmName) := (List.range k).map fun j => (mlGap + mlStride nc * j, .gap j)

/-- The checks of `child_claim_list_mono_last__L{k}`'s core function `fn` against its map `m`: atoms then a return,
none placing a buffer or an address, its loads `mlLoads k`, its hints the gaps at `mlGapPos k`. -/
def mlOk (nc k : ℕ) (fn : Fn) (m : Map CmName) : Bool :=
  match atomsRet fn.body with
  | some (as, _) => as.all (fun a => !atomAllocB a) && decide (as.filterMap atomAddr? = []) &&
      ownersAt m (mlGapPos nc k) && mapLoadsOk m (as.filterMap atomLoad?) (mlLoads nc k) &&
      decide (as.flatMap atomWit = (mlGapPos nc k).map fun p => ("child_claim_gap", .stack [.n p.1]))
  | none => false

private theorem ml_tab5 : ∀ k, k < 17 → ∃ (fn : Fn) (m : Map CmName),
    coreProgram.find? (listFns5.monoLast.getD k 0) = some fn ∧ coreProgram.loop (listFns5.monoLast.getD k 0) = false ∧
      m.check fn (cmlRef listFns5.cells k) = true ∧ mlOk listFns5.cells k fn m = true
  | 0, _ => ⟨_, cmlMap5_0, find% «child_claim_list_mono_last__L0_L5», by decide +kernel, cml_linked5_0,
      by decide +kernel⟩
  | 1, _ => ⟨_, cmlMap5_1, find% «child_claim_list_mono_last__L1_L5», by decide +kernel, cml_linked5_1,
      by decide +kernel⟩
  | 2, _ => ⟨_, cmlMap5_2, find% «child_claim_list_mono_last__L2_L5», by decide +kernel, cml_linked5_2,
      by decide +kernel⟩
  | 3, _ => ⟨_, cmlMap5_3, find% «child_claim_list_mono_last__L3_L5», by decide +kernel, cml_linked5_3,
      by decide +kernel⟩
  | 4, _ => ⟨_, cmlMap5_4, find% «child_claim_list_mono_last__L4_L5», by decide +kernel, cml_linked5_4,
      by decide +kernel⟩
  | 5, _ => ⟨_, cmlMap5_5, find% «child_claim_list_mono_last__L5_L5», by decide +kernel, cml_linked5_5,
      by decide +kernel⟩
  | 6, _ => ⟨_, cmlMap5_6, find% «child_claim_list_mono_last__L6_L5», by decide +kernel, cml_linked5_6,
      by decide +kernel⟩
  | 7, _ => ⟨_, cmlMap5_7, find% «child_claim_list_mono_last__L7_L5», by decide +kernel, cml_linked5_7,
      by decide +kernel⟩
  | 8, _ => ⟨_, cmlMap5_8, find% «child_claim_list_mono_last__L8_L5», by decide +kernel, cml_linked5_8,
      by decide +kernel⟩
  | 9, _ => ⟨_, cmlMap5_9, find% «child_claim_list_mono_last__L9_L5», by decide +kernel, cml_linked5_9,
      by decide +kernel⟩
  | 10, _ => ⟨_, cmlMap5_10, find% «child_claim_list_mono_last__L10_L5», by decide +kernel, cml_linked5_10,
      by decide +kernel⟩
  | 11, _ => ⟨_, cmlMap5_11, find% «child_claim_list_mono_last__L11_L5», by decide +kernel, cml_linked5_11,
      by decide +kernel⟩
  | 12, _ => ⟨_, cmlMap5_12, find% «child_claim_list_mono_last__L12_L5», by decide +kernel, cml_linked5_12,
      by decide +kernel⟩
  | 13, _ => ⟨_, cmlMap5_13, find% «child_claim_list_mono_last__L13_L5», by decide +kernel, cml_linked5_13,
      by decide +kernel⟩
  | 14, _ => ⟨_, cmlMap5_14, find% «child_claim_list_mono_last__L14_L5», by decide +kernel, cml_linked5_14,
      by decide +kernel⟩
  | 15, _ => ⟨_, cmlMap5_15, find% «child_claim_list_mono_last__L15_L5», by decide +kernel, cml_linked5_15,
      by decide +kernel⟩
  | 16, _ => ⟨_, cmlMap5_16, find% «child_claim_list_mono_last__L16_L5», by decide +kernel, cml_linked5_16,
      by decide +kernel⟩
  | k + 17, hk => absurd hk (by omega)

private theorem ml_tab3 : ∀ k, k < 17 → ∃ (fn : Fn) (m : Map CmName),
    coreProgram.find? (listFns3.monoLast.getD k 0) = some fn ∧ coreProgram.loop (listFns3.monoLast.getD k 0) = false ∧
      m.check fn (cmlRef listFns3.cells k) = true ∧ mlOk listFns3.cells k fn m = true
  | 0, _ => ⟨_, cmlMap3_0, find% «child_claim_list_mono_last__L0_L3», by decide +kernel, cml_linked3_0,
      by decide +kernel⟩
  | 1, _ => ⟨_, cmlMap3_1, find% «child_claim_list_mono_last__L1_L3», by decide +kernel, cml_linked3_1,
      by decide +kernel⟩
  | 2, _ => ⟨_, cmlMap3_2, find% «child_claim_list_mono_last__L2_L3», by decide +kernel, cml_linked3_2,
      by decide +kernel⟩
  | 3, _ => ⟨_, cmlMap3_3, find% «child_claim_list_mono_last__L3_L3», by decide +kernel, cml_linked3_3,
      by decide +kernel⟩
  | 4, _ => ⟨_, cmlMap3_4, find% «child_claim_list_mono_last__L4_L3», by decide +kernel, cml_linked3_4,
      by decide +kernel⟩
  | 5, _ => ⟨_, cmlMap3_5, find% «child_claim_list_mono_last__L5_L3», by decide +kernel, cml_linked3_5,
      by decide +kernel⟩
  | 6, _ => ⟨_, cmlMap3_6, find% «child_claim_list_mono_last__L6_L3», by decide +kernel, cml_linked3_6,
      by decide +kernel⟩
  | 7, _ => ⟨_, cmlMap3_7, find% «child_claim_list_mono_last__L7_L3», by decide +kernel, cml_linked3_7,
      by decide +kernel⟩
  | 8, _ => ⟨_, cmlMap3_8, find% «child_claim_list_mono_last__L8_L3», by decide +kernel, cml_linked3_8,
      by decide +kernel⟩
  | 9, _ => ⟨_, cmlMap3_9, find% «child_claim_list_mono_last__L9_L3», by decide +kernel, cml_linked3_9,
      by decide +kernel⟩
  | 10, _ => ⟨_, cmlMap3_10, find% «child_claim_list_mono_last__L10_L3», by decide +kernel, cml_linked3_10,
      by decide +kernel⟩
  | 11, _ => ⟨_, cmlMap3_11, find% «child_claim_list_mono_last__L11_L3», by decide +kernel, cml_linked3_11,
      by decide +kernel⟩
  | 12, _ => ⟨_, cmlMap3_12, find% «child_claim_list_mono_last__L12_L3», by decide +kernel, cml_linked3_12,
      by decide +kernel⟩
  | 13, _ => ⟨_, cmlMap3_13, find% «child_claim_list_mono_last__L13_L3», by decide +kernel, cml_linked3_13,
      by decide +kernel⟩
  | 14, _ => ⟨_, cmlMap3_14, find% «child_claim_list_mono_last__L14_L3», by decide +kernel, cml_linked3_14,
      by decide +kernel⟩
  | 15, _ => ⟨_, cmlMap3_15, find% «child_claim_list_mono_last__L15_L3», by decide +kernel, cml_linked3_15,
      by decide +kernel⟩
  | 16, _ => ⟨_, cmlMap3_16, find% «child_claim_list_mono_last__L16_L3», by decide +kernel, cml_linked3_16,
      by decide +kernel⟩
  | k + 17, hk => absurd hk (by omega)

/-- **Each specialization, its map and its checks**, at a compiled size. -/
theorem ml_tab (hW : W ∈ listFnsAll) : ∀ k, k < 17 → ∃ (fn : Fn) (m : Map CmName),
    coreProgram.find? (W.monoLast.getD k 0) = some fn ∧ coreProgram.loop (W.monoLast.getD k 0) = false ∧
      m.check fn (cmlRef W.cells k) = true ∧ mlOk W.cells k fn m = true := by
  rcases W.eq_of_mem hW with rfl | rfl
  · exact ml_tab5
  · exact ml_tab3

/-! ## Placed -/

/-- **`child_claim_list_mono_last__L{k}` is complete, placed, within its frame, by a tree popping its claims'
gaps**: claims `s ..< s + k`, the last of a child's list held by the caller's words (`ChildMem`), from the record
at `g^rP` among them holding the state after the first `s` claims, then the slot and entry after claim `s - 1`;
the digest the list's. -/
theorem mlast_completeAtBP (hW : W ∈ listFnsAll) (fs : FnId → ℕ) (cert : FnId → V → ℕ) {k κ : ℕ} (hk : k < 17)
    (hκ : 23 ≤ κ) {Lin : Layout} {base : E} {rg eP L n s B rP : ℕ} {o : ℕ → ℕ} {cells : List E} (hL : L < 2 ^ 23)
    (hinc : ∀ i < k, mStart o (s + i) ≤ o (s + i)) (hsk : s + k = n) (hl : cells.length = W.cells * n)
    (hend : mStart o (s + k) ≤ L) (hcs : ∀ x ∈ cells, x.limb 2 = 0)
    (hSB : 16 * (W.cells * s) = rate * B)
    (hmem : ∀ rd, MemL rd Lin → ChildMem W.cells rd rg eP L n o cells (fun _ => base) ∧
      RecState rd (gen ^ rP) (absorbChunks B zeroState (cellsBytes (cells.take (W.cells * s)))) ∧
      LoadHolds rd (gen ^ rP) keccakState (gen ^ (rg + mStart o s)) ∧
      LoadHolds rd (gen ^ rP) (keccakState + 1) (gen ^ (eP + W.cells * mStart o s)))
    (hR1 : ∀ i < monoRec, RegionL Lin (rP + i))
    (hR2 : ∀ j < n, RegionL Lin (rg + o j)) (hR3 : ∀ j < n, ∀ c < W.cells, RegionL Lin (eP + W.cells * o j + c))
    {d0 d1 : E} (hd : [d0, d1] = digestCells (keccak256 (cellsBytes cells))) :
    CompleteAtDTBR fs cert κ (W.monoLast.getD k 0) Lin [gen ^ rP, gen ^ rg, base, gen ^ L]
      (Returns [d0, d1]) (fun rd t => t.pops coreProgram rd = gapPops o s k) (fs (W.monoLast.getD k 0)) := by
  obtain ⟨fn, m, hfind, hloop, hchk, hok⟩ := ml_tab hW k hk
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
  obtain ⟨hcm, hin, hc0, he0⟩ := hmem rd hm
  obtain ⟨ρ, hp, hsat, hr, hg⟩ := cmlRef_bwdAt (ListFns.cells_pos W hW)
    (monoLastAt_honest hlow hκ hL hcm hinc hsk hl hend (by omega) hcs hSB hin hc0 he0 hd)
  obtain ⟨hp', hpos, hh⟩ := Map.check_bwd_at (C := coreProgram.Rel rd) (kret := fun r => r = [d0, d1]) hchk hown
    hsat hr
  rw [hb] at hh
  obtain ⟨hat, hret⟩ := holdsList_atomsRet as vs hh
  have hpp := hp
  simp only [cmlRef, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hpp
  obtain ⟨hρ0, -, -, -⟩ := hpp
  have hρc : ρ .cov0 = gen ^ (rg + mStart o s) ∧ (k ≠ 0 → ρ .ent0 = gen ^ (eP + W.cells * mStart o s)) := by
    have h1 := sat_of_mem (c := .load (.v .cov0) (.v .rcd) keccakState) (by unfold cmlRef; split_ifs <;> simp) hsat
    simp only [Cmd.Sat, Tm.eval, hρ0] at h1
    refine ⟨loadHolds_unique h1 hc0, fun hk0 => ?_⟩
    have h2 := sat_of_mem (c := .load (.v .ent0) (.v .rcd) (keccakState + 1))
      (by simp [cmlRef, hk0]) hsat
    simp only [Cmd.Sat, Tm.eval, hρ0] at h2
    exact loadHolds_unique h2 he0
  refine relAtInP_leaf hfind hb hloop hna (hp'.trans hp) hat hret
    (fun q hq => by rw [hadr] at hq; exact absurd hq List.not_mem_nil) (fun q hq => ?_)
    (fun i hi => by obtain ⟨q, hq, -⟩ := hi; simp at hq) ?_
  · obtain ⟨e, he, hq1, hq2⟩ := mapLoadsOk_mem hld ρ q hq
    rw [hq1, hq2]
    rcases mem_mlLoads he with ⟨i, hi, rfl⟩ | he
    · exact ⟨rP + i, by simp only [Tm.eval, hρ0, Da.limb0_gen_pow_mul], Or.inl (hR1 i hi)⟩
    simp only [mlClaimLoads, List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_map] at he
    rcases he with ⟨j, hj, rfl | ⟨c, hc, rfl⟩⟩
    · obtain ⟨x, hx, hxe⟩ := covW_gapsW hinc rg (j + 1) hj
      rw [show s + (j + 1) = s + j + 1 by omega, mStart_succ] at hxe
      refine ⟨x + j, ?_, Or.inl ?_⟩
      · rw [cmlCov_eval ρ _ hg, hρc.1, hx, Da.limb0_gen_pow_mul]
      · rw [show x + j = rg + o (s + j) by omega]; exact hR2 _ (by omega)
    · obtain ⟨y, hy, hye⟩ := entW_gapsW hinc eP (j + 1) hj
      rw [show s + (j + 1) = s + j + 1 by omega, mStart_succ] at hye
      refine ⟨y + (W.cells * j + c), ?_, Or.inl ?_⟩
      · rw [cmlEnt_eval (ListFns.cells_pos W hW) ρ _ hg, hρc.2 (by omega), hy, Da.limb0_gen_pow_mul]
      · rw [show y + (W.cells * j + c) = eP + W.cells * o (s + j) + c by
          rw [Nat.mul_add W.cells j 1, Nat.mul_add W.cells (o (s + j)) 1] at hye; omega]
        exact hR3 _ (by omega) c hc
  · rw [flatMap_atom_pops, hwit, gapPops, mlGapPos, List.map_map, List.map_map]
    refine List.map_congr_left fun j hj => ?_
    rw [List.mem_range] at hj
    have := hpos (mlGap + mlStride W.cells * j, .gap j) (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
    simp only [Function.comp_apply, Dest.words, List.map_cons, List.map_nil, this, hg, gapsW_getD hj]

end
end LeanVM.Guest.B1.Digest
