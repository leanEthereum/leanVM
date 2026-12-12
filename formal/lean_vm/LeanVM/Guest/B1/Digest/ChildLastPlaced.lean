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
import LeanVM.Guest.Value.Bits
import LeanVM.KernelRfl
import Mathlib.Tactic.Ring

/-!
# The last claims of the walk by hinted indices, placed

Each `child_claim_list_last__L{k}` is a leaf of atoms (`cclShapeOk`, by the kernel for each): its loads are its
claims' coverage slots and cells and the record's cells, its witness hints its claims' indices. `ccl_completeAtBP`: on a memory holding claims `S ..< S + k`, the last of a child's list
(`ChildMem`), and the honest record before them, the leaf is complete, placed, within its frame, by a tree popping
their indices, returning the list's digest (`childLastAt_honest`).
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Ref LeanVM.Guest.Value
open LeanVM.Guest.Value.Keccak LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1 (LowDef CompleteAtDTBR Returns)
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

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
noncomputable def cclShapeOk (m : Map CcName) (fn : Fn) (k : ℕ) : Bool :=
  match atomsRet fn.body with
  | some (as, _) => as.all (fun a => !atomAllocB a) && (as.filterMap atomAddr?).isEmpty &&
      loadsB m .reg .ent CcName.off k ((List.range keccakState).map fun i => (.v .st, i))
        (as.filterMap atomLoad?) &&
      idxWitsB m CcName.off k (as.flatMap atomWit)
  | none => false

/-- **Each last claims' function**: found, no loop, linked to `cclRef k`, a leaf of atoms. -/
theorem ccl_fns : ∀ k, k < 17 → ∃ fn m, coreProgram.find? (cclNames.getD k 0) = some fn ∧
    coreProgram.loop (cclNames.getD k 0) = false ∧ m.check fn (cclRef k) = true ∧ cclShapeOk m fn k = true
  | 0, _ => ⟨_, cclMap0, coreProgram_find?_nth (j := idx% «child_claim_list_last__L0») (f := fn% «child_claim_list_last__L0»)
      (by kernel_rfl), by decide +kernel, ccl_linked0, by decide +kernel⟩
  | 1, _ => ⟨_, cclMap1, coreProgram_find?_nth (j := idx% «child_claim_list_last__L1») (f := fn% «child_claim_list_last__L1»)
      (by kernel_rfl), by decide +kernel, ccl_linked1, by decide +kernel⟩
  | 2, _ => ⟨_, cclMap2, coreProgram_find?_nth (j := idx% «child_claim_list_last__L2») (f := fn% «child_claim_list_last__L2»)
      (by kernel_rfl), by decide +kernel, ccl_linked2, by decide +kernel⟩
  | 3, _ => ⟨_, cclMap3, coreProgram_find?_nth (j := idx% «child_claim_list_last__L3») (f := fn% «child_claim_list_last__L3»)
      (by kernel_rfl), by decide +kernel, ccl_linked3, by decide +kernel⟩
  | 4, _ => ⟨_, cclMap4, coreProgram_find?_nth (j := idx% «child_claim_list_last__L4») (f := fn% «child_claim_list_last__L4»)
      (by kernel_rfl), by decide +kernel, ccl_linked4, by decide +kernel⟩
  | 5, _ => ⟨_, cclMap5, coreProgram_find?_nth (j := idx% «child_claim_list_last__L5») (f := fn% «child_claim_list_last__L5»)
      (by kernel_rfl), by decide +kernel, ccl_linked5, by decide +kernel⟩
  | 6, _ => ⟨_, cclMap6, coreProgram_find?_nth (j := idx% «child_claim_list_last__L6») (f := fn% «child_claim_list_last__L6»)
      (by kernel_rfl), by decide +kernel, ccl_linked6, by decide +kernel⟩
  | 7, _ => ⟨_, cclMap7, coreProgram_find?_nth (j := idx% «child_claim_list_last__L7») (f := fn% «child_claim_list_last__L7»)
      (by kernel_rfl), by decide +kernel, ccl_linked7, by decide +kernel⟩
  | 8, _ => ⟨_, cclMap8, coreProgram_find?_nth (j := idx% «child_claim_list_last__L8») (f := fn% «child_claim_list_last__L8»)
      (by kernel_rfl), by decide +kernel, ccl_linked8, by decide +kernel⟩
  | 9, _ => ⟨_, cclMap9, coreProgram_find?_nth (j := idx% «child_claim_list_last__L9») (f := fn% «child_claim_list_last__L9»)
      (by kernel_rfl), by decide +kernel, ccl_linked9, by decide +kernel⟩
  | 10, _ => ⟨_, cclMap10, coreProgram_find?_nth (j := idx% «child_claim_list_last__L10») (f := fn% «child_claim_list_last__L10»)
      (by kernel_rfl), by decide +kernel, ccl_linked10, by decide +kernel⟩
  | 11, _ => ⟨_, cclMap11, coreProgram_find?_nth (j := idx% «child_claim_list_last__L11») (f := fn% «child_claim_list_last__L11»)
      (by kernel_rfl), by decide +kernel, ccl_linked11, by decide +kernel⟩
  | 12, _ => ⟨_, cclMap12, coreProgram_find?_nth (j := idx% «child_claim_list_last__L12») (f := fn% «child_claim_list_last__L12»)
      (by kernel_rfl), by decide +kernel, ccl_linked12, by decide +kernel⟩
  | 13, _ => ⟨_, cclMap13, coreProgram_find?_nth (j := idx% «child_claim_list_last__L13») (f := fn% «child_claim_list_last__L13»)
      (by kernel_rfl), by decide +kernel, ccl_linked13, by decide +kernel⟩
  | 14, _ => ⟨_, cclMap14, coreProgram_find?_nth (j := idx% «child_claim_list_last__L14») (f := fn% «child_claim_list_last__L14»)
      (by kernel_rfl), by decide +kernel, ccl_linked14, by decide +kernel⟩
  | 15, _ => ⟨_, cclMap15, coreProgram_find?_nth (j := idx% «child_claim_list_last__L15») (f := fn% «child_claim_list_last__L15»)
      (by kernel_rfl), by decide +kernel, ccl_linked15, by decide +kernel⟩
  | 16, _ => ⟨_, cclMap16, coreProgram_find?_nth (j := idx% «child_claim_list_last__L16») (f := fn% «child_claim_list_last__L16»)
      (by kernel_rfl), by decide +kernel, ccl_linked16, by decide +kernel⟩
  | k + 17, hk => absurd hk (by omega)

/-- **Claim `S + j`'s range check** against `last_g = g^(L-1)`, its offset below `L`. -/
theorem rc_gpow {κ : ℕ} {rd : Reader} (hlow : LowDef κ rd) {L x : ℕ} (hL : L ≤ 2 ^ κ) (hx : x < L) :
    RangeChecked rd (gen ^ x) (gen ^ (L - 1)) := by
  obtain ⟨h1, h2, h3⟩ := rc_complete_low hlow hL hx
  rw [← gen_pow_eq_ofK, ← gen_pow_eq_ofK] at h2
  exact ⟨_, _, _, by rw [gen_pow_eq_ofK]; exact h1, h2, h3⟩

/-- **The claims `S ..< S + k` of a child's list read at hinted indices** (`ChildClaimAt`), marked
from `base · g^S`. -/
theorem childClaimAt_of {κ : ℕ} {rd : Reader} (hlow : LowDef κ rd) {rg eP L N S k : ℕ} {o : ℕ → ℕ}
    {cells : List E} {base : E} (hmem : ChildMem rd rg eP L N o cells (fun j => base * gen ^ j))
    (hSk : S + k ≤ N) (hL : L ≤ 2 ^ κ) :
    ∀ j < k, ChildClaimAt rd (gen ^ eP) (gen ^ rg) (base * gen ^ S) (gen ^ (L - 1)) j
      (((List.range k).map fun j => gen ^ o (S + j)).getD j 0)
      ((List.range (claimCells * k)).map fun i => cells.getD (claimCells * S + i) 0) := by
  intro j hj
  obtain ⟨hlt, hm, hc⟩ := hmem (S + j) (by omega)
  have ho : ((List.range k).map fun j => gen ^ o (S + j)).getD j 0 = gen ^ o (S + j) := by
    simp [List.getD_eq_getElem?_getD, hj]
  rw [ho]
  refine ⟨rc_gpow hlow hL hlt, by
    rw [show base * gen ^ S * gen ^ j = base * gen ^ (S + j) by rw [pow_add, mul_assoc]]; exact hm,
    fun c hc4 => ?_⟩
  have hlt' : claimCells * j + c < claimCells * k := by
    have : claimCells * (j + 1) ≤ claimCells * k := Nat.mul_le_mul_left _ hj
    rw [Nat.mul_succ] at this; omega
  have e : ((List.range (claimCells * k)).map fun i => cells.getD (claimCells * S + i) 0).getD
      (claimCells * j + c) 0 = cells.getD (claimCells * (S + j) + c) 0 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt', Option.map_some,
      Option.getD_some]
    congr 2; ring
  rw [e, ← pow_mul, loadHolds_mul_gen_pow, show o (S + j) * claimCells + c = claimCells * o (S + j) + c by ring]
  exact hc c hc4

/-- **The last claims on the honest memory**: claims `S ..< S + k`, the last of a child's list, at their offsets,
from the record at `g^stP` holding the state after the first `S` (`B` blocks); the digest is the list's. -/
theorem childLastAt_honest {κ : ℕ} {rd : Reader} (hlow : LowDef κ rd) {stP eP rg L N S B k : ℕ} {o : ℕ → ℕ}
    {cells : List E} {base : E} (hSB : 16 * (claimCells * S) = rate * B)
    (hin : RecState rd (gen ^ stP) (absorbChunks B zeroState (cellsBytes (cells.take (claimCells * S)))))
    (hmem : ChildMem rd rg eP L N o cells (fun j => base * gen ^ j)) (hSk : S + k ≤ N)
    (hl : cells.length = claimCells * (S + k)) (hL : L ≤ 2 ^ κ) (hcan : CellsCanonical cells N)
    (hcs : ∀ x ∈ cells, x.limb 2 = 0) {d0 d1 : E} (hd : [d0, d1] = digestCells (keccak256 (cellsBytes cells))) :
    ChildLastAt k rd ((List.range k).map fun j => gen ^ o (S + j))
      ((List.range (claimCells * k)).map fun i => cells.getD (claimCells * S + i) 0)
      [gen ^ stP, gen ^ eP, gen ^ rg, base * gen ^ S, gen ^ (L - 1)] [d0, d1] := by
  have hl' : cells.length = claimCells * S + claimCells * k := by rw [hl, Nat.mul_add]
  have hle : claimCells * S + claimCells * k ≤ cells.length := hl'.ge
  refine ⟨_, hin, by simp, by simp, childClaimAt_of hlow hmem hSk hL, cellsCanonical_slice hcan hSk, ?_⟩
  have hdl : (cells.drop (claimCells * S)).length ≤ claimCells * k := by simp only [List.length_drop]; omega
  rw [map_getD_slice hle, List.take_of_length_le hdl]
  refine lastChain_honest (n := B) (pre := cellsBytes (cells.take (claimCells * S))) ?_ (InitR.stateCells _)
    (by simp only [List.length_drop]; omega) (fun x hx => hcs x (List.mem_of_mem_drop hx)) ?_
  · rw [length_cellsBytes, List.length_take, Nat.min_eq_left (by omega), hSB]
  · rw [← cellsBytes_append, List.take_append_drop]; exact hd

/-- **`child_claim_list_last__L{k}` is complete, placed, a leaf within its frame, popping its claims' indices**:
claims `S ..< S + k`, the last of a child's list held by the memory (`ChildMem`, marks `base · g^j`, slots below
`L ≤ 2^κ`), the record at `g^stP` holding the state after the first `S`; the digest is the list's. -/
theorem ccl_completeAtBP (fs : FnId → ℕ) (cert : FnId → V → ℕ) {κ k : ℕ} (hk : k < claimGroup)
    {Lin : Layout} {stP eP rg L N S B : ℕ} {base : E} {o : ℕ → ℕ} {cells : List E}
    (hSB : 16 * (claimCells * S) = rate * B) (hSk : S + k ≤ N) (hl : cells.length = claimCells * (S + k))
    (hL : L ≤ 2 ^ κ) (hcan : CellsCanonical cells N) (hcs : ∀ x ∈ cells, x.limb 2 = 0)
    (hmem : ∀ rd, MemL rd Lin →
      RecState rd (gen ^ stP) (absorbChunks B zeroState (cellsBytes (cells.take (claimCells * S)))) ∧
      ChildMem rd rg eP L N o cells (fun j => base * gen ^ j))
    (hR1 : ∀ i < keccakState, RegionL Lin (stP + i)) (hR2 : ∀ j < k, RegionL Lin (rg + o (S + j)))
    (hR3 : ∀ j < k, ∀ c < claimCells, RegionL Lin (eP + claimCells * o (S + j) + c)) {d0 d1 : E}
    (hd : [d0, d1] = digestCells (keccak256 (cellsBytes cells))) :
    CompleteAtDTBR fs cert κ (cclNames.getD k 0) Lin
      [gen ^ stP, gen ^ eP, gen ^ rg, base * gen ^ S, gen ^ (L - 1)] (Returns [d0, d1])
      (fun rd t => t.pops coreProgram rd = idxPops o S k) (fs (cclNames.getD k 0)) := by
  obtain ⟨fn, m, hfd, hlp, hck, hsh⟩ := ccl_fns k hk
  unfold cclShapeOk at hsh
  split at hsh
  · rename_i as vs has
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hsh
    obtain ⟨⟨⟨hna, had⟩, hld⟩, hwit⟩ := hsh
    intro fp
    refine ⟨fs (cclNames.getD k 0), [], _, [], le_rfl, ⟨rfl, rfl⟩, fun q hq => by simp at hq,
      B1.disj_nil, fun rd hlow hm => ?_⟩
    simp only [List.append_nil, List.nil_append] at hm
    obtain ⟨hin, hcm⟩ := hmem rd hm
    have hat := childLastAt_honest hlow hSB hin hcm hSk hl hL hcan hcs hd
    obtain ⟨ρ, hoff, hp, hsat, hret⟩ := cclRef_bwdAt hat
    have hp0 := hp
    obtain ⟨hp', -, hh⟩ := Map.check_bwd_at (C := coreProgram.Rel rd) (pos := [])
      (kret := fun r => r = [d0, d1]) hck rfl hsat hret
    rw [atomsRet_eq has] at hh
    obtain ⟨hh, hr⟩ := (holdsList_atoms_ret as vs _ _).mp hh
    have hρ : ∀ j < k, ρ (.off j) = gen ^ o (S + j) := fun j hj => by
      rw [hoff]; simp [List.getD_eq_getElem?_getD, hj]
    have hpar : (cclRef k).params.map ρ = [ρ .st, ρ .ent, ρ .reg, ρ .marks, ρ .lastg] := rfl
    rw [hpar] at hp
    simp only [List.cons.injEq, and_true] at hp
    obtain ⟨hst, hent, hreg, -, -⟩ := hp
    refine relAtInP_leaf hfd (atomsRet_eq has) hlp hna (hp'.trans hp0) hh hr
      (fun q hq => by rw [had] at hq; exact absurd hq List.not_mem_nil) (fun q hq => ?_)
      (fun i hi => by obtain ⟨q, hq, -⟩ := hi; simp at hq) ?_
    · rcases loadsB_sound hld hreg hent hρ hq with ⟨j, hj, h⟩ | ⟨j, hj, c, hc, h⟩ | ⟨b, hb, h, h2⟩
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
