/-
  LeanVM.Guest.B1.Digest.ChildLastPlaced

  `child_claim_list_last__L{k}_L{f}` complete, placed, a leaf within its frame, by a tree popping its
  claims' indices.
-/

module

public import LeanVM.Guest.B1.Digest.ChildLast
public import LeanVM.Guest.B1.Digest.ChildMem
public import LeanVM.Guest.B1.Digest.PlacedPops
import LeanVM.Guest.B1.Digest.Basic
public import LeanVM.Guest.B1.Digest.ValidPops
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.Value.Bits
import LeanVM.KernelRfl
import Mathlib.Tactic.Ring

/-!
# The last claims of the walk by hinted indices, placed

Each `child_claim_list_last__L{k}_L{f}` is a leaf of atoms (`cclShapeOk`, by the kernel for each):
its loads are its claims' coverage slots and cells and the record's token, its witness hints its
claims' indices. `ccl_completeAtBP`: on a memory holding claims `S ..< S + k` of a child's list
(`ChildMem`), the leaf is complete, placed, within its frame, by a tree popping their indices.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Ref LeanVM.Guest.Value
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

/-- **`child_claim_list_last__L{k}_L{f}` is a leaf of atoms**: no frame address, no allocation, its loads
its `k` claims' and the record's token (`st`), its witness hints its claims' indices. -/
noncomputable def cclShapeOk (m : Map CcName) (fn : Fn) (k : ℕ) : Bool :=
  match atomsRet fn.body with
  | some (as, _) => as.all (fun a => !atomAllocB a) && (as.filterMap atomAddr?).isEmpty &&
      loadsB m .reg .ent CcName.off k [(.v .st, fsToken)] (as.filterMap atomLoad?) &&
      idxWitsB m CcName.off k (as.flatMap atomWit)
  | none => false

/-- **Each last claims' function**: found, no loop, linked to `cclRef k f`, a leaf of atoms. -/
theorem ccl_fns : ∀ k f, k < 17 → f < 2 → ∃ fn m, coreProgram.find? (cclNames.getD (17 * f + k) 0) = some fn ∧
    coreProgram.loop (cclNames.getD (17 * f + k) 0) = false ∧ m.check fn (cclRef k f) = true ∧
    cclShapeOk m fn k = true
  | 0, 0, _, _ => ⟨_, cclMap0_0, coreProgram_find?_nth (j := idx% «child_claim_list_last__L0_L0») (f := fn% «child_claim_list_last__L0_L0»)
      (by kernel_rfl), by decide +kernel, ccl_linked0_0, by decide +kernel⟩
  | 1, 0, _, _ => ⟨_, cclMap1_0, coreProgram_find?_nth (j := idx% «child_claim_list_last__L1_L0») (f := fn% «child_claim_list_last__L1_L0»)
      (by kernel_rfl), by decide +kernel, ccl_linked1_0, by decide +kernel⟩
  | 2, 0, _, _ => ⟨_, cclMap2_0, coreProgram_find?_nth (j := idx% «child_claim_list_last__L2_L0») (f := fn% «child_claim_list_last__L2_L0»)
      (by kernel_rfl), by decide +kernel, ccl_linked2_0, by decide +kernel⟩
  | 3, 0, _, _ => ⟨_, cclMap3_0, coreProgram_find?_nth (j := idx% «child_claim_list_last__L3_L0») (f := fn% «child_claim_list_last__L3_L0»)
      (by kernel_rfl), by decide +kernel, ccl_linked3_0, by decide +kernel⟩
  | 4, 0, _, _ => ⟨_, cclMap4_0, coreProgram_find?_nth (j := idx% «child_claim_list_last__L4_L0») (f := fn% «child_claim_list_last__L4_L0»)
      (by kernel_rfl), by decide +kernel, ccl_linked4_0, by decide +kernel⟩
  | 5, 0, _, _ => ⟨_, cclMap5_0, coreProgram_find?_nth (j := idx% «child_claim_list_last__L5_L0») (f := fn% «child_claim_list_last__L5_L0»)
      (by kernel_rfl), by decide +kernel, ccl_linked5_0, by decide +kernel⟩
  | 6, 0, _, _ => ⟨_, cclMap6_0, coreProgram_find?_nth (j := idx% «child_claim_list_last__L6_L0») (f := fn% «child_claim_list_last__L6_L0»)
      (by kernel_rfl), by decide +kernel, ccl_linked6_0, by decide +kernel⟩
  | 7, 0, _, _ => ⟨_, cclMap7_0, coreProgram_find?_nth (j := idx% «child_claim_list_last__L7_L0») (f := fn% «child_claim_list_last__L7_L0»)
      (by kernel_rfl), by decide +kernel, ccl_linked7_0, by decide +kernel⟩
  | 8, 0, _, _ => ⟨_, cclMap8_0, coreProgram_find?_nth (j := idx% «child_claim_list_last__L8_L0») (f := fn% «child_claim_list_last__L8_L0»)
      (by kernel_rfl), by decide +kernel, ccl_linked8_0, by decide +kernel⟩
  | 9, 0, _, _ => ⟨_, cclMap9_0, coreProgram_find?_nth (j := idx% «child_claim_list_last__L9_L0») (f := fn% «child_claim_list_last__L9_L0»)
      (by kernel_rfl), by decide +kernel, ccl_linked9_0, by decide +kernel⟩
  | 10, 0, _, _ => ⟨_, cclMap10_0, coreProgram_find?_nth (j := idx% «child_claim_list_last__L10_L0») (f := fn% «child_claim_list_last__L10_L0»)
      (by kernel_rfl), by decide +kernel, ccl_linked10_0, by decide +kernel⟩
  | 11, 0, _, _ => ⟨_, cclMap11_0, coreProgram_find?_nth (j := idx% «child_claim_list_last__L11_L0») (f := fn% «child_claim_list_last__L11_L0»)
      (by kernel_rfl), by decide +kernel, ccl_linked11_0, by decide +kernel⟩
  | 12, 0, _, _ => ⟨_, cclMap12_0, coreProgram_find?_nth (j := idx% «child_claim_list_last__L12_L0») (f := fn% «child_claim_list_last__L12_L0»)
      (by kernel_rfl), by decide +kernel, ccl_linked12_0, by decide +kernel⟩
  | 13, 0, _, _ => ⟨_, cclMap13_0, coreProgram_find?_nth (j := idx% «child_claim_list_last__L13_L0») (f := fn% «child_claim_list_last__L13_L0»)
      (by kernel_rfl), by decide +kernel, ccl_linked13_0, by decide +kernel⟩
  | 14, 0, _, _ => ⟨_, cclMap14_0, coreProgram_find?_nth (j := idx% «child_claim_list_last__L14_L0») (f := fn% «child_claim_list_last__L14_L0»)
      (by kernel_rfl), by decide +kernel, ccl_linked14_0, by decide +kernel⟩
  | 15, 0, _, _ => ⟨_, cclMap15_0, coreProgram_find?_nth (j := idx% «child_claim_list_last__L15_L0») (f := fn% «child_claim_list_last__L15_L0»)
      (by kernel_rfl), by decide +kernel, ccl_linked15_0, by decide +kernel⟩
  | 16, 0, _, _ => ⟨_, cclMap16_0, coreProgram_find?_nth (j := idx% «child_claim_list_last__L16_L0») (f := fn% «child_claim_list_last__L16_L0»)
      (by kernel_rfl), by decide +kernel, ccl_linked16_0, by decide +kernel⟩
  | 0, 1, _, _ => ⟨_, cclMap0_1, coreProgram_find?_nth (j := idx% «child_claim_list_last__L0_L1») (f := fn% «child_claim_list_last__L0_L1»)
      (by kernel_rfl), by decide +kernel, ccl_linked0_1, by decide +kernel⟩
  | 1, 1, _, _ => ⟨_, cclMap1_1, coreProgram_find?_nth (j := idx% «child_claim_list_last__L1_L1») (f := fn% «child_claim_list_last__L1_L1»)
      (by kernel_rfl), by decide +kernel, ccl_linked1_1, by decide +kernel⟩
  | 2, 1, _, _ => ⟨_, cclMap2_1, coreProgram_find?_nth (j := idx% «child_claim_list_last__L2_L1») (f := fn% «child_claim_list_last__L2_L1»)
      (by kernel_rfl), by decide +kernel, ccl_linked2_1, by decide +kernel⟩
  | 3, 1, _, _ => ⟨_, cclMap3_1, coreProgram_find?_nth (j := idx% «child_claim_list_last__L3_L1») (f := fn% «child_claim_list_last__L3_L1»)
      (by kernel_rfl), by decide +kernel, ccl_linked3_1, by decide +kernel⟩
  | 4, 1, _, _ => ⟨_, cclMap4_1, coreProgram_find?_nth (j := idx% «child_claim_list_last__L4_L1») (f := fn% «child_claim_list_last__L4_L1»)
      (by kernel_rfl), by decide +kernel, ccl_linked4_1, by decide +kernel⟩
  | 5, 1, _, _ => ⟨_, cclMap5_1, coreProgram_find?_nth (j := idx% «child_claim_list_last__L5_L1») (f := fn% «child_claim_list_last__L5_L1»)
      (by kernel_rfl), by decide +kernel, ccl_linked5_1, by decide +kernel⟩
  | 6, 1, _, _ => ⟨_, cclMap6_1, coreProgram_find?_nth (j := idx% «child_claim_list_last__L6_L1») (f := fn% «child_claim_list_last__L6_L1»)
      (by kernel_rfl), by decide +kernel, ccl_linked6_1, by decide +kernel⟩
  | 7, 1, _, _ => ⟨_, cclMap7_1, coreProgram_find?_nth (j := idx% «child_claim_list_last__L7_L1») (f := fn% «child_claim_list_last__L7_L1»)
      (by kernel_rfl), by decide +kernel, ccl_linked7_1, by decide +kernel⟩
  | 8, 1, _, _ => ⟨_, cclMap8_1, coreProgram_find?_nth (j := idx% «child_claim_list_last__L8_L1») (f := fn% «child_claim_list_last__L8_L1»)
      (by kernel_rfl), by decide +kernel, ccl_linked8_1, by decide +kernel⟩
  | 9, 1, _, _ => ⟨_, cclMap9_1, coreProgram_find?_nth (j := idx% «child_claim_list_last__L9_L1») (f := fn% «child_claim_list_last__L9_L1»)
      (by kernel_rfl), by decide +kernel, ccl_linked9_1, by decide +kernel⟩
  | 10, 1, _, _ => ⟨_, cclMap10_1, coreProgram_find?_nth (j := idx% «child_claim_list_last__L10_L1») (f := fn% «child_claim_list_last__L10_L1»)
      (by kernel_rfl), by decide +kernel, ccl_linked10_1, by decide +kernel⟩
  | 11, 1, _, _ => ⟨_, cclMap11_1, coreProgram_find?_nth (j := idx% «child_claim_list_last__L11_L1») (f := fn% «child_claim_list_last__L11_L1»)
      (by kernel_rfl), by decide +kernel, ccl_linked11_1, by decide +kernel⟩
  | 12, 1, _, _ => ⟨_, cclMap12_1, coreProgram_find?_nth (j := idx% «child_claim_list_last__L12_L1») (f := fn% «child_claim_list_last__L12_L1»)
      (by kernel_rfl), by decide +kernel, ccl_linked12_1, by decide +kernel⟩
  | 13, 1, _, _ => ⟨_, cclMap13_1, coreProgram_find?_nth (j := idx% «child_claim_list_last__L13_L1») (f := fn% «child_claim_list_last__L13_L1»)
      (by kernel_rfl), by decide +kernel, ccl_linked13_1, by decide +kernel⟩
  | 14, 1, _, _ => ⟨_, cclMap14_1, coreProgram_find?_nth (j := idx% «child_claim_list_last__L14_L1») (f := fn% «child_claim_list_last__L14_L1»)
      (by kernel_rfl), by decide +kernel, ccl_linked14_1, by decide +kernel⟩
  | 15, 1, _, _ => ⟨_, cclMap15_1, coreProgram_find?_nth (j := idx% «child_claim_list_last__L15_L1») (f := fn% «child_claim_list_last__L15_L1»)
      (by kernel_rfl), by decide +kernel, ccl_linked15_1, by decide +kernel⟩
  | 16, 1, _, _ => ⟨_, cclMap16_1, coreProgram_find?_nth (j := idx% «child_claim_list_last__L16_L1») (f := fn% «child_claim_list_last__L16_L1»)
      (by kernel_rfl), by decide +kernel, ccl_linked16_1, by decide +kernel⟩
  | k + 17, _, hk, _ => absurd hk (by omega)
  | _, f + 2, _, hf => absurd hf (by omega)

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

/-- **`child_claim_list_last__L{k}_L{f}` is complete, placed, a leaf within its frame, popping its
claims' indices**: claims `S ..< S + k` of a child's list held by the memory (`ChildMem`, marks
`base · g^j`, slots below `L ≤ 2^κ`), the record's token at `g^stP` read when not fresh, any digest
(a free reader). -/
theorem ccl_completeAtBP (fs : FnId → ℕ) (cert : FnId → V → ℕ) {κ k f : ℕ} (hk : k < claimGroup)
    (hf : f < 2) {Lin : Layout} {stP eP rg L N S : ℕ} {base : E} {o : ℕ → ℕ} {cells : List E}
    (hSk : S + k ≤ N) (hL : L ≤ 2 ^ κ)
    (hmem : ∀ rd, MemL rd Lin → (∃ t, LoadHolds rd (gen ^ stP) fsToken t) ∧
      ChildMem rd rg eP L N o cells (fun j => base * gen ^ j))
    (hR1 : RegionL Lin (stP + fsToken)) (hR2 : ∀ j < k, RegionL Lin (rg + o (S + j)))
    (hR3 : ∀ j < k, ∀ c < claimCells, RegionL Lin (eP + claimCells * o (S + j) + c)) (d0 d1 : E) :
    CompleteAtDTBR fs cert κ (cclNames.getD (claimGroup * f + k) 0) Lin
      [gen ^ stP, gen ^ eP, gen ^ rg, base * gen ^ S, gen ^ (L - 1)] (Returns [d0, d1])
      (fun rd t => t.pops coreProgram rd = idxPops o S k) (fs (cclNames.getD (claimGroup * f + k) 0)) := by
  obtain ⟨fn, m, hfd, hlp, hck, hsh⟩ := ccl_fns k f hk hf
  unfold cclShapeOk at hsh
  split at hsh
  · rename_i as vs has
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hsh
    obtain ⟨⟨⟨hna, had⟩, hld⟩, hwit⟩ := hsh
    intro fp
    refine ⟨fs (cclNames.getD (claimGroup * f + k) 0), [], _, [], le_rfl, ⟨rfl, rfl⟩, fun q hq => by simp at hq,
      B1.disj_nil, fun rd hlow hm => ?_⟩
    simp only [List.append_nil, List.nil_append] at hm
    obtain ⟨⟨tok, htok⟩, hcm⟩ := hmem rd hm
    have hfree := hlow.free_eq
    have hat : ChildLastAt k f rd ((List.range k).map fun j => gen ^ o (S + j))
        ((List.range (claimCells * k)).map fun i => cells.getD (claimCells * S + i) 0)
        [gen ^ stP, gen ^ eP, gen ^ rg, base * gen ^ S, gen ^ (L - 1)] [d0, d1] :=
      ⟨if f = 1 then none else some tok, by
        unfold TokOk
        split_ifs with h1
        · rfl
        · exact ⟨tok, rfl, htok⟩, by simp, by simp, childClaimAt_of hlow hcm hSk hL,
        ChainR.free hfree _ _ _ _ _⟩
    obtain ⟨ρ, hoff, hp, hsat, hret⟩ := cclRef_bwdAt hat
    have hp0 := hp
    obtain ⟨hp', -, hh⟩ := Map.check_bwd_at (C := coreProgram.Rel rd) (pos := []) (kret := fun r => r = [d0, d1])
      hck rfl hsat hret
    rw [atomsRet_eq has] at hh
    obtain ⟨hh, hr⟩ := (holdsList_atoms_ret as vs _ _).mp hh
    have hρ : ∀ j < k, ρ (.off j) = gen ^ o (S + j) := fun j hj => by
      rw [hoff]; simp [List.getD_eq_getElem?_getD, hj]
    have hpar : (cclRef k f).params.map ρ = [ρ .st, ρ .ent, ρ .reg, ρ .marks, ρ .lastg] := rfl
    rw [hpar] at hp
    simp only [List.cons.injEq, and_true] at hp
    obtain ⟨hst, hent, hreg, -, -⟩ := hp
    refine relAtInP_leaf hfd (atomsRet_eq has) hlp hna (hp'.trans hp0) hh hr
      (fun q hq => by rw [had] at hq; exact absurd hq List.not_mem_nil) (fun q hq => ?_)
      (fun i hi => by obtain ⟨q, hq, -⟩ := hi; simp at hq) ?_
    · rcases loadsB_sound hld hreg hent hρ hq with ⟨j, hj, h⟩ | ⟨j, hj, c, hc, h⟩ | ⟨b, hb, h, h2⟩
      · exact ⟨_, h, Or.inl (hR2 j hj)⟩
      · exact ⟨_, h, Or.inl (hR3 j hj c hc)⟩
      · simp only [List.mem_singleton] at hb
        subst hb
        refine ⟨stP + fsToken, ?_, Or.inl hR1⟩
        rw [h, h2, Tm.eval, hst, Da.limb0_gen_pow_mul]
    · rw [flatMap_atom_pops, idxWitsB_pops hwit rd ρ, idxPops]
      exact List.map_congr_left fun j hj => by rw [hρ j (List.mem_range.mp hj)]
  · exact absurd hsh (by simp)

end
end LeanVM.Guest.B1.Digest
