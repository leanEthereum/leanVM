/-
  LeanVM.Guest.B1.Digest.ChildLastPlaced

  `child_claim_list_last__L{k}` complete, placed, a leaf within its frame, by a tree popping its
  claims' indices.
-/

module

public import LeanVM.Guest.B1.Digest.ChildLast
public import LeanVM.Guest.B1.Digest.ChildMem
public import LeanVM.Guest.B1.Digest.PlacedPops
import LeanVM.Guest.B1.Digest.Basic
public import LeanVM.Guest.B1.Digest.ValidPops
public import LeanVM.Guest.B1.Digest.ChainKids
import LeanVM.Guest.B1.Common.Find
import LeanVM.Core.Value.Bits
import LeanVM.KernelRfl
import Mathlib.Tactic.Ring

/-!
# The last claims of the walk by hinted indices, placed

Each `child_claim_list_last__L{k}` is a leaf of atoms (`cclShapeOk W.cells`, by the kernel for each): its loads are its
claims' coverage slots and cells and the record's cells, its witness hints its claims' indices. `ccl_completeAtBP`: on a memory holding claims `S ..< S + k`, the last of a child's list
(`ChildMem W.cells`), and the honest record before them, the leaf is complete, placed, within its frame, by a tree popping
their indices, returning the list's digest (`childLastAt_honest`).
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.Ref LeanVM.Core.Value
open LeanVM.Core.Value.Keccak LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1 (LowDef CompleteAtDTBR Returns)
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

variable {nc : ℕ} {W : ListFns}

/-- An index hint list: `k` hints, hint `j` claim `j`'s offset (`idxHintB`). -/
noncomputable def idxWitsB {X : Type} [DecidableEq X] (m : Map X) (off : ℕ → X) (k : ℕ)
    (ws : List (String × Dest)) : Bool :=
  decide (ws.length = k) && (List.range k).all fun j => idxHintB m (off j) ws[j]?

theorem idxWitsB_pops {X : Type} [DecidableEq X] {m : Map X} {off : ℕ → X} {k : ℕ} {ws : List (String × Dest)}
    (h : idxWitsB m off k ws = true) (rd : Reader) (ρ : X → E) :
    ws.map (fun p => (p.1, p.2.words rd (m.sig ρ))) =
      (List.range k).map fun j => ("child_claim_index", [ρ (off j)]) := by
  simp only [idxWitsB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨hl, hh⟩ := h
  refine List.ext_getElem (by simp [hl]) fun j h1 h2 => ?_
  have hj : j < k := by simpa using h2
  obtain ⟨v, hv, hs⟩ := idxHintB_sound (hh j hj)
  rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hv
  simp only [List.getElem_map, hv, List.getElem_range, Dest.words, List.map_cons, List.map_nil, hs]

/-- **`child_claim_list_last__L{k}` is a leaf of atoms**: no frame address, no allocation, its loads its `k`
claims' and the record `st`'s, its witness hints its claims' indices. -/
noncomputable def cclShapeOk (nc : ℕ) (m : Map CcName) (fn : Fn) (k : ℕ) : Bool :=
  match atomsRet fn.body with
  | some (as, _) => as.all (fun a => !atomAllocB a) && (as.filterMap atomAddr?).isEmpty &&
      loadsB nc m .reg .ent CcName.off k ((List.range keccakState).map fun i => (.v .st, i))
        (as.filterMap atomLoad?) &&
      idxWitsB m CcName.off k (as.flatMap atomWit)
  | none => false

private theorem ccl_fns5 : ∀ k, k < 17 → ∃ fn m, coreProgram.find? (listFns5.childLast.getD k 0) = some fn ∧
    coreProgram.loop (listFns5.childLast.getD k 0) = false ∧ m.check fn (cclRef listFns5.cells k) = true ∧
    cclShapeOk listFns5.cells m fn k = true
  | 0, _ => ⟨_, cclMap5_0, find% «child_claim_list_last__L0_L5», by decide +kernel, ccl_linked5_0,
      by decide +kernel⟩
  | 1, _ => ⟨_, cclMap5_1, find% «child_claim_list_last__L1_L5», by decide +kernel, ccl_linked5_1,
      by decide +kernel⟩
  | 2, _ => ⟨_, cclMap5_2, find% «child_claim_list_last__L2_L5», by decide +kernel, ccl_linked5_2,
      by decide +kernel⟩
  | 3, _ => ⟨_, cclMap5_3, find% «child_claim_list_last__L3_L5», by decide +kernel, ccl_linked5_3,
      by decide +kernel⟩
  | 4, _ => ⟨_, cclMap5_4, find% «child_claim_list_last__L4_L5», by decide +kernel, ccl_linked5_4,
      by decide +kernel⟩
  | 5, _ => ⟨_, cclMap5_5, find% «child_claim_list_last__L5_L5», by decide +kernel, ccl_linked5_5,
      by decide +kernel⟩
  | 6, _ => ⟨_, cclMap5_6, find% «child_claim_list_last__L6_L5», by decide +kernel, ccl_linked5_6,
      by decide +kernel⟩
  | 7, _ => ⟨_, cclMap5_7, find% «child_claim_list_last__L7_L5», by decide +kernel, ccl_linked5_7,
      by decide +kernel⟩
  | 8, _ => ⟨_, cclMap5_8, find% «child_claim_list_last__L8_L5», by decide +kernel, ccl_linked5_8,
      by decide +kernel⟩
  | 9, _ => ⟨_, cclMap5_9, find% «child_claim_list_last__L9_L5», by decide +kernel, ccl_linked5_9,
      by decide +kernel⟩
  | 10, _ => ⟨_, cclMap5_10, find% «child_claim_list_last__L10_L5», by decide +kernel, ccl_linked5_10,
      by decide +kernel⟩
  | 11, _ => ⟨_, cclMap5_11, find% «child_claim_list_last__L11_L5», by decide +kernel, ccl_linked5_11,
      by decide +kernel⟩
  | 12, _ => ⟨_, cclMap5_12, find% «child_claim_list_last__L12_L5», by decide +kernel, ccl_linked5_12,
      by decide +kernel⟩
  | 13, _ => ⟨_, cclMap5_13, find% «child_claim_list_last__L13_L5», by decide +kernel, ccl_linked5_13,
      by decide +kernel⟩
  | 14, _ => ⟨_, cclMap5_14, find% «child_claim_list_last__L14_L5», by decide +kernel, ccl_linked5_14,
      by decide +kernel⟩
  | 15, _ => ⟨_, cclMap5_15, find% «child_claim_list_last__L15_L5», by decide +kernel, ccl_linked5_15,
      by decide +kernel⟩
  | 16, _ => ⟨_, cclMap5_16, find% «child_claim_list_last__L16_L5», by decide +kernel, ccl_linked5_16,
      by decide +kernel⟩
  | k + 17, hk => absurd hk (by omega)

private theorem ccl_fns3 : ∀ k, k < 17 → ∃ fn m, coreProgram.find? (listFns3.childLast.getD k 0) = some fn ∧
    coreProgram.loop (listFns3.childLast.getD k 0) = false ∧ m.check fn (cclRef listFns3.cells k) = true ∧
    cclShapeOk listFns3.cells m fn k = true
  | 0, _ => ⟨_, cclMap3_0, find% «child_claim_list_last__L0_L3», by decide +kernel, ccl_linked3_0,
      by decide +kernel⟩
  | 1, _ => ⟨_, cclMap3_1, find% «child_claim_list_last__L1_L3», by decide +kernel, ccl_linked3_1,
      by decide +kernel⟩
  | 2, _ => ⟨_, cclMap3_2, find% «child_claim_list_last__L2_L3», by decide +kernel, ccl_linked3_2,
      by decide +kernel⟩
  | 3, _ => ⟨_, cclMap3_3, find% «child_claim_list_last__L3_L3», by decide +kernel, ccl_linked3_3,
      by decide +kernel⟩
  | 4, _ => ⟨_, cclMap3_4, find% «child_claim_list_last__L4_L3», by decide +kernel, ccl_linked3_4,
      by decide +kernel⟩
  | 5, _ => ⟨_, cclMap3_5, find% «child_claim_list_last__L5_L3», by decide +kernel, ccl_linked3_5,
      by decide +kernel⟩
  | 6, _ => ⟨_, cclMap3_6, find% «child_claim_list_last__L6_L3», by decide +kernel, ccl_linked3_6,
      by decide +kernel⟩
  | 7, _ => ⟨_, cclMap3_7, find% «child_claim_list_last__L7_L3», by decide +kernel, ccl_linked3_7,
      by decide +kernel⟩
  | 8, _ => ⟨_, cclMap3_8, find% «child_claim_list_last__L8_L3», by decide +kernel, ccl_linked3_8,
      by decide +kernel⟩
  | 9, _ => ⟨_, cclMap3_9, find% «child_claim_list_last__L9_L3», by decide +kernel, ccl_linked3_9,
      by decide +kernel⟩
  | 10, _ => ⟨_, cclMap3_10, find% «child_claim_list_last__L10_L3», by decide +kernel, ccl_linked3_10,
      by decide +kernel⟩
  | 11, _ => ⟨_, cclMap3_11, find% «child_claim_list_last__L11_L3», by decide +kernel, ccl_linked3_11,
      by decide +kernel⟩
  | 12, _ => ⟨_, cclMap3_12, find% «child_claim_list_last__L12_L3», by decide +kernel, ccl_linked3_12,
      by decide +kernel⟩
  | 13, _ => ⟨_, cclMap3_13, find% «child_claim_list_last__L13_L3», by decide +kernel, ccl_linked3_13,
      by decide +kernel⟩
  | 14, _ => ⟨_, cclMap3_14, find% «child_claim_list_last__L14_L3», by decide +kernel, ccl_linked3_14,
      by decide +kernel⟩
  | 15, _ => ⟨_, cclMap3_15, find% «child_claim_list_last__L15_L3», by decide +kernel, ccl_linked3_15,
      by decide +kernel⟩
  | 16, _ => ⟨_, cclMap3_16, find% «child_claim_list_last__L16_L3», by decide +kernel, ccl_linked3_16,
      by decide +kernel⟩
  | k + 17, hk => absurd hk (by omega)

/-- **Each last claims' function**, at a compiled size: found, no loop, linked to `cclRef`, a leaf of atoms. -/
theorem ccl_fns (hW : W ∈ listFnsAll) : ∀ k, k < 17 → ∃ fn m, coreProgram.find? (W.childLast.getD k 0) = some fn ∧
    coreProgram.loop (W.childLast.getD k 0) = false ∧ m.check fn (cclRef W.cells k) = true ∧
    cclShapeOk W.cells m fn k = true := by
  rcases W.eq_of_mem hW with rfl | rfl
  · exact ccl_fns5
  · exact ccl_fns3

/-- **Claim `S + j`'s range check** against `last_g = g^(L-1)`, its offset below `L`. -/
theorem rc_gpow {κ : ℕ} {rd : Reader} (hlow : LowDef κ rd) {L x : ℕ} (hL : L ≤ 2 ^ κ) (hx : x < L) :
    RangeChecked rd (gen ^ x) (gen ^ (L - 1)) := by
  obtain ⟨h1, h2, h3⟩ := rc_complete_low hlow hL hx
  rw [← gen_pow_eq_ofK, ← gen_pow_eq_ofK] at h2
  exact ⟨_, _, _, by rw [gen_pow_eq_ofK]; exact h1, h2, h3⟩

/-- **The claims `S ..< S + k` of a child's list read at hinted indices** (`ChildClaimAt`), marked
from `base · g^S`. -/
theorem childClaimAt_of {κ : ℕ} {rd : Reader} (hlow : LowDef κ rd) {rg eP L N S k : ℕ} {o : ℕ → ℕ}
    {cells : List E} {base : E} (hmem : ChildMem nc rd rg eP L N o cells (fun j => base * gen ^ j))
    (hSk : S + k ≤ N) (hL : L ≤ 2 ^ κ) :
    ∀ j < k, ChildClaimAt nc rd (gen ^ eP) (gen ^ rg) (base * gen ^ S) (gen ^ (L - 1)) j
      (((List.range k).map fun j => gen ^ o (S + j)).getD j 0)
      ((List.range (nc * k)).map fun i => cells.getD (nc * S + i) 0) := by
  intro j hj
  obtain ⟨hlt, hm, hc, -⟩ := hmem (S + j) (by omega)
  have ho : ((List.range k).map fun j => gen ^ o (S + j)).getD j 0 = gen ^ o (S + j) := by
    simp [List.getD_eq_getElem?_getD, hj]
  rw [ho]
  refine ⟨rc_gpow hlow hL hlt, by
    rw [show base * gen ^ S * gen ^ j = base * gen ^ (S + j) by rw [pow_add, mul_assoc]]; exact hm,
    fun c hc4 => ?_, hmem.pad_from hSk j hj⟩
  have hlt' : nc * j + c < nc * k := by
    have : nc * (j + 1) ≤ nc * k := Nat.mul_le_mul_left _ hj
    rw [Nat.mul_succ] at this; omega
  have e : ((List.range (nc * k)).map fun i => cells.getD (nc * S + i) 0).getD
      (nc * j + c) 0 = cells.getD (nc * (S + j) + c) 0 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt', Option.map_some,
      Option.getD_some]
    congr 2; ring
  rw [e, ← pow_mul, loadHolds_mul_gen_pow, show o (S + j) * nc + c = nc * o (S + j) + c by ring]
  exact hc c hc4

/-- **The last claims on the honest memory**: claims `S ..< S + k`, the last of a child's list, at their offsets,
from the record at `g^stP` holding the state after the first `S` (`B` blocks); the digest is the list's. -/
theorem childLastAt_honest {κ : ℕ} {rd : Reader} (hlow : LowDef κ rd) {stP eP rg L N S B k : ℕ} {o : ℕ → ℕ}
    {cells : List E} {base : E} (hSB : 16 * (nc * S) = rate * B)
    (hin : RecState rd (gen ^ stP) (absorbChunks B zeroState (cellsBytes (cells.take (nc * S)))))
    (hmem : ChildMem nc rd rg eP L N o cells (fun j => base * gen ^ j)) (hSk : S + k ≤ N)
    (hl : cells.length = nc * (S + k)) (hL : L ≤ 2 ^ κ)
    (hcs : ∀ x ∈ cells, x.limb 2 = 0) {d0 d1 : E} (hd : [d0, d1] = digestCells (keccak256 (cellsBytes cells))) :
    ChildLastAt nc k rd ((List.range k).map fun j => gen ^ o (S + j))
      ((List.range (nc * k)).map fun i => cells.getD (nc * S + i) 0)
      [gen ^ stP, gen ^ eP, gen ^ rg, base * gen ^ S, gen ^ (L - 1)] [d0, d1] := by
  have hl' : cells.length = nc * S + nc * k := by rw [hl, Nat.mul_add]
  have hle : nc * S + nc * k ≤ cells.length := hl'.ge
  refine ⟨_, hin, by simp, by simp, childClaimAt_of hlow hmem hSk hL, ?_⟩
  have hdl : (cells.drop (nc * S)).length ≤ nc * k := by simp only [List.length_drop]; omega
  rw [map_getD_slice hle, List.take_of_length_le hdl]
  refine lastChain_honest (n := B) (pre := cellsBytes (cells.take (nc * S))) ?_ (InitR.stateCells _)
    (by simp only [List.length_drop]; omega) (fun x hx => hcs x (List.mem_of_mem_drop hx)) ?_
  · rw [length_cellsBytes, List.length_take, Nat.min_eq_left (by omega), hSB]
  · rw [← cellsBytes_append, List.take_append_drop]; exact hd

/-- **`child_claim_list_last__L{k}` is complete, placed, a leaf within its frame, popping its claims' indices**:
claims `S ..< S + k`, the last of a child's list held by the memory (`ChildMem`, marks `base · g^j`, slots below
`L ≤ 2^κ`), the record at `g^stP` holding the state after the first `S`; the digest is the list's. -/
theorem ccl_completeAtBP (hW : W ∈ listFnsAll) (fs : FnId → ℕ) (cert : FnId → V → ℕ) {κ k : ℕ} (hk : k < claimGroup)
    {Lin : Layout} {stP eP rg L N S B : ℕ} {base : E} {o : ℕ → ℕ} {cells : List E}
    (hSB : 16 * (W.cells * S) = rate * B) (hSk : S + k ≤ N) (hl : cells.length = W.cells * (S + k))
    (hL : L ≤ 2 ^ κ) (hcs : ∀ x ∈ cells, x.limb 2 = 0)
    (hmem : ∀ rd, MemL rd Lin →
      RecState rd (gen ^ stP) (absorbChunks B zeroState (cellsBytes (cells.take (W.cells * S)))) ∧
      ChildMem W.cells rd rg eP L N o cells (fun j => base * gen ^ j))
    (hR1 : ∀ i < keccakState, RegionL Lin (stP + i)) (hR2 : ∀ j < k, RegionL Lin (rg + o (S + j)))
    (hR3 : ∀ j < k, ∀ c < W.cells, RegionL Lin (eP + W.cells * o (S + j) + c)) {d0 d1 : E}
    (hd : [d0, d1] = digestCells (keccak256 (cellsBytes cells))) :
    CompleteAtDTBR fs cert κ (W.childLast.getD k 0) Lin
      [gen ^ stP, gen ^ eP, gen ^ rg, base * gen ^ S, gen ^ (L - 1)] (Returns [d0, d1])
      (fun rd t => t.pops coreProgram rd = idxPops o S k) (fs (W.childLast.getD k 0)) := by
  obtain ⟨fn, m, hfd, hlp, hck, hsh⟩ := ccl_fns hW k hk
  unfold cclShapeOk at hsh
  split at hsh
  · rename_i as vs has
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hsh
    obtain ⟨⟨⟨hna, had⟩, hld⟩, hwit⟩ := hsh
    intro fp
    refine ⟨fs (W.childLast.getD k 0), [], _, [], le_rfl, ⟨rfl, rfl⟩, fun q hq => by simp at hq,
      B1.disj_nil, fun rd hlow hm => ?_⟩
    simp only [List.append_nil, List.nil_append] at hm
    obtain ⟨hin, hcm⟩ := hmem rd hm
    have hat := childLastAt_honest hlow hSB hin hcm hSk hl hL hcs hd
    obtain ⟨ρ, hoff, hp, hsat, hret⟩ := cclRef_bwdAt (ListFns.cells_pos W hW) hat
    have hp0 := hp
    obtain ⟨hp', -, hh⟩ := Map.check_bwd_at (C := coreProgram.Rel rd) (pos := [])
      (kret := fun r => r = [d0, d1]) hck rfl hsat hret
    rw [atomsRet_eq has] at hh
    obtain ⟨hh, hr⟩ := (holdsList_atoms_ret as vs _ _).mp hh
    have hρ : ∀ j < k, ρ (.off j) = gen ^ o (S + j) := fun j hj => by
      rw [hoff]; simp [List.getD_eq_getElem?_getD, hj]
    have hpar : (cclRef W.cells k).params.map ρ = [ρ .st, ρ .ent, ρ .reg, ρ .marks, ρ .lastg] := rfl
    rw [hpar] at hp
    simp only [List.cons.injEq, and_true] at hp
    obtain ⟨hst, hent, hreg, -, -⟩ := hp
    refine relAtInP_leaf hfd (atomsRet_eq has) hlp hna (hp'.trans hp0) hh hr
      (fun q hq => by rw [had] at hq; exact absurd hq List.not_mem_nil) (fun q hq => ?_)
      (fun i hi => by obtain ⟨q, hq, -⟩ := hi; simp at hq) ?_
    · rcases loadsB_sound (ListFns.cells_pos W hW) hld hreg hent hρ hq with ⟨j, hj, h⟩ | ⟨j, hj, c, hc, h⟩ | ⟨b, hb, h, h2⟩
      · exact ⟨_, h, Or.inl (hR2 j hj)⟩
      · exact ⟨_, h, Or.inl (hR3 j hj c hc)⟩
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
        refine ⟨stP + i, ?_, Or.inl (hR1 i (List.mem_range.mp hi))⟩
        rw [h, h2, Tm.eval, hst, Da.limb0_gen_pow_mul]
    · rw [flatMap_atom_pops, idxWitsB_pops hwit rd ρ, idxPops]
      exact List.map_congr_left fun j hj => by rw [hρ j (List.mem_range.mp hj)]
  · exact absurd hsh (by simp)

end
end LeanVM.Guest.B1.Digest
