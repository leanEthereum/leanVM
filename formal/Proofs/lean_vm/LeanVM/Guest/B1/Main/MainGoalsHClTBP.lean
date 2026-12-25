/-
  LeanVM.Guest.B1.Main.MainGoalsHClTBP

  Each child's three claim lists' digests on `main`'s honest run by trees of honest shape popping the child's slots' pushes (`Hints.childSlotPushes`), on either walk.
-/

module

public import LeanVM.Guest.B1.Digest.ChildDigestStmt
import LeanVM.Guest.B1.Main.MainPushes
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.B1.Main.MainGoalsHKidStTB
public import LeanVM.Guest.B1.Main.MainGoalsKidStTBR
public import LeanVM.Guest.Budget.BoundedL
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main_loop7
public import LeanVM.Guest.B1.Main.MainGoalsHKidStT
public import LeanVM.Guest.B1.Main.MainHonestT
public import LeanVM.Guest.B1.Main.MainGoalsClT
import LeanVM.Guest.B1.Main.KidCoverAtB
import LeanVM.Guest.Budget.BoundedR
import LeanVM.Guest.B1.Da.LevelsComplete
import LeanVM.Guest.Memory.GuestWf
import LeanVM.Guest.B1.Digest.Range
import LeanVM.Core.Value.FieldBits
import Mathlib.Data.List.GetD
import Mathlib.Tactic.NormNum

/-!
# The children's claim lists, with their pops

* `increasing_mStart`, `mStart_le_of`: a list's slots that strictly increase are what the gap walk asks;
* `slotGaps_eq`: the gaps between slots, by index; `ccPops_mono_eq`, `ccPops_any_eq`: a list's entries on either walk are its slots' pushes;
* `ChildDigestAnyX`, `ChildDigestMonoX`: `ChildDigestAny`, `ChildDigestMono`, the digest's tree also satisfying `X`;
* `kidListTBPX`: a list of `n` entries at the slots `os` of a table is complete on the walk its slots choose, by a tree of honest shape popping the slots' pushes; `kidPlanTBPX`: the same for child `c`'s list of a coverage plan, its region's table and coverage words on the memory;
* `kidTB_hXPX`, `kidTB_hSPX`, `kidTB_hPPX`: child `c`'s three claim lists' digests on `main`'s honest words, the leanPCS list at a statement's cells; `kidTB_hXP`, `kidTB_hSP`, `kidTB_hPP` without `X`;
* `childListGoalsTBR_honest`: `ChildListGoalsTBR` with those predicates and bounds.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Core.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node
open LeanVM.Guest (GuestLimits)
open LeanVM.Guest.Coverage (planSlots)
open LeanVM.Guest.Coverage (coveragePlan CoverageRegion)
open LeanVM.Guest.B1 (CompleteAtDTB CompleteAtDTBR Returns bufL)
open LeanVM.Guest.B1.Digest (claimCells slotCells markE ccBM mStart mStart_succ mGap gapPops idxPops ccPopsW ChildDigestAny
  ChildDigestMono)

@[expose] public section

variable {fs : FnId → ℕ} {fp : ℕ} {iv : Digest256} {s : NodeStatement} {w : NodeWitness}

theorem increasing_getD : ∀ {l : List ℕ}, Hints.increasing l = true → ∀ j, j + 1 < l.length →
    l.getD j 0 < l.getD (j + 1) 0
  | [], _, _, hj => by simp at hj
  | [_], _, _, hj => by simp at hj
  | _ :: _ :: _, h, 0, _ => by
    simp only [Hints.increasing, Bool.and_eq_true, decide_eq_true_eq] at h; simpa using h.1
  | _ :: b :: l, h, j + 1, hj => by
    simp only [Hints.increasing, Bool.and_eq_true] at h
    have := increasing_getD h.2 j (by simp at hj ⊢; omega)
    simpa using this

/-- **Slots that strictly increase** are at or after where the gap walk stands. -/
theorem increasing_mStart {os : List ℕ} (h : Hints.increasing os = true) :
    ∀ j < os.length, mStart (fun j => os.getD j 0) j ≤ os.getD j 0 := by
  intro j hj
  rcases j with _ | j
  · simp [mStart]
  · simp only [mStart_succ]
    have := increasing_getD h j hj
    omega

theorem mStart_le_of {o : ℕ → ℕ} {n L : ℕ} (h : ∀ j < n, o j < L) : mStart o n ≤ L := by
  rcases n with _ | n
  · simp [mStart]
  · rw [mStart_succ]; have := h n (by omega); omega

theorem slotGaps_eq : ∀ (l : List ℕ) (nx : ℕ), Hints.slotGaps nx l =
    (List.range l.length).map fun j => l.getD j 0 - (if j = 0 then nx else l.getD (j - 1) 0 + 1)
  | [], _ => rfl
  | x :: l, nx => by
    rw [Hints.slotGaps, slotGaps_eq l (x + 1), List.length_cons, List.range_succ_eq_map, List.map_cons,
      List.map_map]
    simp only [List.getD_cons_zero, ↓reduceIte, List.cons.injEq, true_and]
    refine List.map_congr_left fun j _ => ?_
    rcases j with _ | j <;> simp

theorem listSplit_eq {n : ℕ} (hn : n < 2 ^ 63) :
    Hints.listSplit n = [gen ^ (n / 136), gen ^ (n % 136 / 17), gen ^ (n % 17)] := by
  rw [Hints.listSplit, show Hints.claimBig = 136 from rfl, show Hints.claimGroup = 17 from rfl,
    Nat.mod_mod_of_dvd _ (by norm_num : 17 ∣ 136), gen_pow_count (by omega), gen_pow_count (by omega),
    gen_pow_count (by omega)]

/-- **A list on the gap walk pops its slots' pushes.** -/
theorem ccPops_mono_eq {os : List ℕ} (hinc : Hints.increasing os = true) (hn : os.length < 2 ^ 63)
    (hb : ∀ j < os.length, os.getD j 0 < 2 ^ 32) :
    ccPopsW os.length gen (gapPops (fun j => os.getD j 0) 0 os.length) = Hints.childSlotPushes os := by
  unfold ccPopsW Hints.childSlotPushes
  by_cases h0 : os = []
  · subst h0; rfl
  have hl : os.length ≠ 0 := fun h => h0 (List.eq_nil_of_length_eq_zero h)
  have h1 : (gen : E) = Hints.count 1 := by rw [← gen_pow_count (by norm_num), pow_one]
  simp only [hl, h0, hinc, ↓reduceIte]
  rw [listSplit_eq hn, slotGaps_eq, gapPops, List.map_map,
    show (("child_mono", [gen]) : String × List E) = ("child_mono", [Hints.count 1]) by rw [h1]]
  refine congrArg (List.cons _) (congrArg (List.cons _) (List.map_congr_left fun j hj => ?_))
  have hj' := List.mem_range.mp hj
  simp only [Function.comp_apply, Nat.zero_add, mGap, mStart]
  rw [gen_pow_count (by have := hb j hj'; simp only [B1.Digest.slotCells]; omega)]
  rfl

/-- **A list on the walk by hinted indices pops its slots' pushes.** -/
theorem ccPops_any_eq {os : List ℕ} (hinc : Hints.increasing os = false) (hn : os.length < 2 ^ 63)
    (hb : ∀ j < os.length, os.getD j 0 < 2 ^ 32) :
    ccPopsW os.length (ccHint false) (idxPops (fun j => os.getD j 0) 0 os.length) =
      Hints.childSlotPushes os := by
  unfold ccPopsW Hints.childSlotPushes
  by_cases h0 : os = []
  · subst h0; rfl
  have hl : os.length ≠ 0 := fun h => h0 (List.eq_nil_of_length_eq_zero h)
  have h1 : ccHint false = Hints.count 0 := by rw [← gen_pow_count (by norm_num), pow_zero]; rfl
  simp only [hl, h0, hinc, ↓reduceIte, Bool.false_eq_true]
  rw [listSplit_eq hn, h1]
  refine congrArg (List.cons _) (congrArg (List.cons _) (List.ext_getElem (by simp [idxPops]) fun j h1 h2 => ?_))
  have hj : j < os.length := by simpa [idxPops] using h1
  simp only [idxPops, List.getElem_map, List.getElem_range, Nat.zero_add]
  rw [List.getD_eq_getElem _ _ hj, gen_pow_count (by have := hb j hj; rw [List.getD_eq_getElem _ _ hj] at this; simp only [B1.Digest.slotCells]; omega)]
  rfl

/-- **`ChildDigestAny`, the tree also satisfying `X`.** -/
def ChildDigestAnyX (fs : FnId → ℕ) (cert : FnId → V → ℕ) (X : Tree → Prop) : Prop :=
  ∀ {κ : ℕ} {Lin : Layout} {eP L n : ℕ} {base : E} {o : ℕ → ℕ} {cells : List E} {SB : FnId → ℕ},
    23 ≤ κ → n < 2 ^ 23 → cells.length = claimCells * n →
    (∀ x ∈ cells, x.limb 2 = 0) → slotCells * L < 2 ^ 23 →
    (∀ rd, MemL rd Lin → B1.Digest.ChildMem rd eP L n o cells (fun j => base * gen ^ j)) →
    (∀ j < n, ∀ c < slotCells, RegionL Lin (eP + slotCells * o j + c)) →
    TotalLe coreProgram fs fn_idx% «list_split» (fun _ => SB fn_idx% «list_split») → ∀ d0 d1 : E,
    [d0, d1] = digestCells (keccak256 (cellsBytes cells)) →
    CompleteAtDTBR fs cert κ fn_idx% «child_claim_list_digest» Lin [gen ^ eP, base, gen ^ L, gen ^ n]
      (Returns [d0, d1])
      (fun rd t => (ccHonest n false t ∧ t.pops coreProgram rd = ccPopsW n (ccHint false) (idxPops o 0 n)) ∧ X t)
      (ccBM fs SB false n)

/-- **`ChildDigestMono`, the tree also satisfying `X`.** -/
def ChildDigestMonoX (fs : FnId → ℕ) (cert : FnId → V → ℕ) (X : Tree → Prop) : Prop :=
  ∀ {κ : ℕ} {Lin : Layout} {eP L n : ℕ} {base : E} {o : ℕ → ℕ} {cells : List E} {SB : FnId → ℕ},
    23 ≤ κ → n < 2 ^ 23 → cells.length = claimCells * n →
    (∀ x ∈ cells, x.limb 2 = 0) → slotCells * L < 2 ^ 23 →
    (∀ j < n, mStart o j ≤ o j) → mStart o n ≤ L →
    (∀ rd, MemL rd Lin → B1.Digest.ChildMem rd eP L n o cells (fun _ => base)) →
    (∀ j < n, ∀ c < slotCells, RegionL Lin (eP + slotCells * o j + c)) →
    TotalLe coreProgram fs fn_idx% «list_split» (fun _ => SB fn_idx% «list_split») → ∀ d0 d1 : E,
    [d0, d1] = digestCells (keccak256 (cellsBytes cells)) →
    CompleteAtDTBR fs cert κ fn_idx% «child_claim_list_digest» Lin [gen ^ eP, base, gen ^ L, gen ^ n]
      (Returns [d0, d1])
      (fun rd t => (ccHonest n true t ∧ t.pops coreProgram rd = ccPopsW n (ccHint true) (gapPops o 0 n)) ∧ X t)
      (ccBM fs SB true n)

theorem _root_.LeanVM.Guest.B1.Digest.ChildDigestAny.toX {cert : FnId → V → ℕ}
    (h : ChildDigestAny fs cert) :
    ChildDigestAnyX fs cert fun _ => True :=
  fun hκ hn hl hcs hL hmem hR3 hLS d0 d1 hd =>
    (h hκ hn hl hcs hL hmem hR3 hLS d0 d1 hd).mono le_rfl fun _ _ h => ⟨h, trivial⟩

theorem _root_.LeanVM.Guest.B1.Digest.ChildDigestMono.toX {cert : FnId → V → ℕ}
    (h : ChildDigestMono fs cert) :
    ChildDigestMonoX fs cert fun _ => True :=
  fun hκ hn hl hcs hL hinc hend hmem hR3 hLS d0 d1 hd =>
    (h hκ hn hl hcs hL hinc hend hmem hR3 hLS d0 d1 hd).mono le_rfl fun _ _ h => ⟨h, trivial⟩

/-! ## A list at its slots -/

/-- **A list of `n` entries at the slots `os` of a table is complete**, on the walk its slots choose (the gap walk when they strictly increase), by a tree of honest shape popping the slots' pushes and satisfying `X`. The table is at `g^eP`, entry `j`'s cells in slot `os[j]`, then the slot's mark, `base` on the gap walk and `base · g^j` on the other. -/
theorem kidListTBPX (cert : FnId → V → ℕ) {X : Tree → Prop} (hA : ChildDigestAnyX fs cert X)
    (hMo : ChildDigestMonoX fs cert X) {Lin : Layout} {eP L n : ℕ} {base : E} {os : List ℕ} {cells : List E}
    {SB : FnId → ℕ} {d : E × E} (hos : os.length = n) (hn : n < 2 ^ 23) (hcells : cells.length = claimCells * n)
    (htop : ∀ x ∈ cells, x.limb 2 = 0) (hL : slotCells * L < 2 ^ 23)
    (hlt : ∀ j < n, os.getD j 0 < L)
    (hmk : ∀ rd, MemL rd Lin → ∀ j < n, LoadHolds rd (gen ^ eP) (slotCells * os.getD j 0 + claimCells)
      (base * gen ^ (if Hints.increasing os then 0 else j)))
    (hcl : ∀ rd, MemL rd Lin → ∀ j < n, ∀ i < claimCells,
      LoadHolds rd (gen ^ eP) (slotCells * os.getD j 0 + i) (cells.getD (claimCells * j + i) 0))
    (hR3 : ∀ j < n, ∀ i < slotCells, RegionL Lin (eP + slotCells * os.getD j 0 + i))
    (hLS : TotalLe coreProgram fs fn_idx% «list_split» (fun _ => SB fn_idx% «list_split»))
    (hd : [d.1, d.2] = digestCells (keccak256 (cellsBytes cells))) :
    CompleteAtDTBR fs cert 23 fn_idx% «child_claim_list_digest» Lin [gen ^ eP, base, gen ^ L, gen ^ n] (Returns [d.1, d.2])
      (fun rd t => (ccHonest n (Hints.increasing os) t ∧ t.pops coreProgram rd = Hints.childSlotPushes os) ∧ X t)
      (ccBM fs SB (Hints.increasing os) n) := by
  have hbnd : ∀ j < os.length, os.getD j 0 < 2 ^ 32 := fun j hj =>
    lt_of_lt_of_le (hlt j (by omega)) (by simp only [slotCells] at hL; omega)
  have hn63 : os.length < 2 ^ 63 := by omega
  cases hmono : Hints.increasing os
  · have := hA (κ := 23) (Lin := Lin) (eP := eP) (L := L) (n := n) (base := base)
      (o := fun j => os.getD j 0) (by norm_num) hn hcells htop hL
      (fun rd hM j hj => ⟨hlt j hj, by
        have := hmk rd hM j hj
        simp only [hmono, Bool.false_eq_true, ↓reduceIte] at this
        exact this, hcl rd hM j hj⟩) hR3 hLS d.1 d.2 hd
    refine this.mono le_rfl fun _ _ h => ⟨⟨h.1.1, h.1.2.trans ?_⟩, h.2⟩
    rw [← hos]
    exact ccPops_any_eq hmono hn63 hbnd
  · have hinc : ∀ j < n, mStart (fun j => os.getD j 0) j ≤ os.getD j 0 :=
      fun j hj => increasing_mStart hmono j (by omega)
    have := hMo (κ := 23) (Lin := Lin) (eP := eP) (L := L) (n := n) (base := base)
      (o := fun j => os.getD j 0) (by norm_num) hn hcells htop hL hinc (mStart_le_of hlt)
      (fun rd hM j hj => ⟨hlt j hj, by
        have := hmk rd hM j hj
        simp only [hmono, ↓reduceIte, pow_zero, mul_one] at this
        exact this, hcl rd hM j hj⟩) hR3 hLS d.1 d.2 hd
    refine this.mono le_rfl fun _ _ h => ⟨⟨h.1.1, h.1.2.trans ?_⟩, h.2⟩
    rw [← hos]
    exact ccPops_mono_eq hmono hn63 hbnd

/-- **Child `c`'s list of a coverage plan is complete**, by a tree of honest shape popping its slots' pushes and satisfying `X`. The plan is of the declared entries `D`, the raw ones `R` and the children's `Cs`, an entry `f`'s cells. The memory holds the region's table at `g^eP`, a slot its entry's cells then `MARK · g` to the mark of its taker (`slotRows`). The child's entry `j` is marked `b` on the gap walk and `b + j` on the other. -/
theorem kidPlanTBPX (cert : FnId → V → ℕ) {X : Tree → Prop} (hA : ChildDigestAnyX fs cert X)
    (hMo : ChildDigestMonoX fs cert X) {α : Type} [BEq α] [LawfulBEq α] (D R : List α) (Cs : List (List α))
    {f : α → List E} (hf : ∀ a, (f a).length = claimCells) (htop : ∀ a, ∀ x ∈ f a, x.limb 2 = 0)
    {Lin : Layout} {eP b L n : ℕ} {mono : Bool} {mark : ℕ → ℕ} {c : ℕ} (hc : c < Cs.length) {SB : FnId → ℕ}
    {d : E × E} (hn : (Cs[c]).length = n) (hL : (D ++ (coveragePlan D R Cs).duplicates).length = L)
    (hmono : Hints.increasing ((coveragePlan D R Cs).childSlots.getD c []) = mono)
    (hn23 : n < 2 ^ 23) (hL23 : slotCells * L < 2 ^ 23)
    (htab : ∀ rd, MemL rd Lin → ReadsAt rd (gen ^ eP)
      (slotRows f (fun t => markE * gen ^ mark ((slotsOf (coveragePlan D R Cs)).idxOf t))
        (D ++ (coveragePlan D R Cs).duplicates)))
    (hmark : ∀ j < n, mark (base R Cs c + j) = b + if mono then 0 else j)
    (hRt : ∀ k < slotCells * L, RegionL Lin (eP + k))
    (hLS : TotalLe coreProgram fs fn_idx% «list_split» (fun _ => SB fn_idx% «list_split»))
    (hd : [d.1, d.2] = digestCells (keccak256 (cellsBytes ((Cs[c]).flatMap f)))) :
    CompleteAtDTBR fs cert 23 fn_idx% «child_claim_list_digest» Lin [gen ^ eP, markE * gen ^ b, gen ^ L, gen ^ n] (Returns [d.1, d.2])
      (fun rd t => (ccHonest n mono t ∧
        t.pops coreProgram rd = Hints.childSlotPushes ((coveragePlan D R Cs).childSlots.getD c [])) ∧ X t)
      (ccBM fs SB mono n) := by
  subst hn hL hmono
  set os := (coveragePlan D R Cs).childSlots.getD c [] with hos
  have slot := fun j (hj : j < (Cs[c]).length) => plan_slot D R Cs hc hj
  have hlenO : os.length = (Cs[c]).length := by
    have hcl := congrArg List.length (plan_children_lengths D R Cs)
    simp only [List.length_map] at hcl
    have e := congrArg (fun l => l.getD c 0) (plan_children_lengths D R Cs)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map] at e
    rw [List.getElem?_eq_getElem hc, List.getElem?_eq_getElem (by rw [hcl]; exact hc)] at e
    rw [hos, List.getD_eq_getElem _ _ (by rw [hcl]; exact hc)]
    simpa using e
  refine kidListTBPX cert hA hMo hlenO hn23 (kid_length_flatMap_const _ fun a _ => hf a)
    (fun x hx => by obtain ⟨a, -, hx⟩ := List.mem_flatMap.mp hx; exact htop a x hx)
    hL23 (fun j hj => (slot j hj).1) (fun rd hM j hj => ?_) (fun rd hM j hj i hi => ?_)
    (fun j hj i hi => ?_) hLS hd
  · obtain ⟨-, hidx, hget⟩ := slot j hj
    have h := (slotRows_slot hf (htab rd hM) hget).2
    rw [hidx, hmark j hj, pow_add, ← mul_assoc] at h
    exact h
  · obtain ⟨-, -, hget⟩ := slot j hj
    rw [getD_flatMap_uniform (f := f) _ (fun a _ => hf a) j hj i hi]
    exact (slotRows_slot hf (htab rd hM) hget).1 i hi
  · have hlt := (slot j hj).1
    rw [Nat.add_assoc]
    exact hRt _ (lt_of_lt_of_le (Nat.add_lt_add_left hi _) (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hlt))

/-! ## The three lists of a child -/

/-- Child `c`'s leanXMSS list digest is its claims' cells'. -/
theorem hKid_cx_cells {c : ℕ} (hc : c < w.children.length) :
    [(hKid s w c).cx.1, (hKid s w c).cx.2] = digestCells (Protocol.KeccakHash.keccak256
      (Value.Keccak.cellsBytes (w.children[c].statement.claims.xmss.flatMap (·.toClaim.toList)))) := by
  rw [hKid_cx hc, xmssList_cells]
  rfl

/-- Child `c`'s leanSPHINCS list digest is its claims' cells'. -/
theorem hKid_cs_cells {c : ℕ} (hc : c < w.children.length) :
    [(hKid s w c).cs.1, (hKid s w c).cs.2] = digestCells (Protocol.KeccakHash.keccak256
      (Value.Keccak.cellsBytes (w.children[c].statement.claims.sphincs.flatMap (·.toClaim.toList)))) := by
  rw [hKid_cs hc, sphincsList_cells]
  rfl

/-- Child `c`'s leanPCS list digest is its statements' cells'. -/
theorem hKid_cp_cells {c : ℕ} (hc : c < w.children.length) :
    [(hKid s w c).cp.1, (hKid s w c).cp.2] = digestCells (Protocol.KeccakHash.keccak256
      (Value.Keccak.cellsBytes (w.children[c].statement.claims.pcs.flatMap pCells))) := by
  rw [hKid_cp hc, pcsList_cells]
  rfl

/-- **Child `c`'s leanXMSS list is complete**, on the walk the honest prover takes, by a tree popping its slots' pushes and satisfying `X`. -/
theorem kidTB_hXPX (cert : FnId → V → ℕ) {X : Tree → Prop} (hA : ChildDigestAnyX fs cert X)
    (hMo : ChildDigestMonoX fs cert X)
    (hl : GuestLimits s w) {c : ℕ} (hc : c < w.children.length) {SB : FnId → ℕ}
    (hLS : TotalLe coreProgram fs fn_idx% «list_split» (fun _ => SB fn_idx% «list_split»)) :
    CompleteAtDTBR fs cert 23 fn_idx% «child_claim_list_digest» (hLmain fs fp iv s w)
      [(hm fs fp iv s w).a77, (hKid s w c).base,
        gen ^ ((hm fs fp iv s w).nlx + (hm fs fp iv s w).nxd), gen ^ (hKid s w c).ex]
      (Returns [(hKid s w c).cx.1, (hKid s w c).cx.2])
      (fun rd t => (ccHonest (hKid s w c).ex (hMonoX s w c) t ∧
        t.pops coreProgram rd = Hints.childSlotPushes ((xPlan s w).childSlots.getD c [])) ∧ X t)
      (ccBM fs SB (hMonoX s w c) (hKid s w c).ex) := by
  have hcov := cover_bound hl
  have eX : rX s w = s.claims.xmss.length + (xPlan s w).duplicates.length := rfl
  have hlen := (hl.childClaimListsBelow2Pow23 _ (List.getElem_mem hc)).1
  have hc' : c < (w.children.map fun ch : Child ↦ ch.statement.claims.xmss).length := by
    rw [List.length_map]; exact hc
  have hn : ((w.children.map fun ch : Child ↦ ch.statement.claims.xmss)[c]'hc').length = (hKid s w c).ex := by
    rw [List.getElem_map, hKid_ex hc]
  have hL : (s.claims.xmss ++ (xPlan s w).duplicates).length = rX s w := List.length_append ..
  have hT : (slotRows (fun c : LeanXmssClaim ↦ c.toClaim.toList) (hSlotX s w)
      (s.claims.xmss ++ (xPlan s w).duplicates)).length = slotCells * rX s w := by
    rw [length_slotRows fun c : LeanXmssClaim ↦ claimCells_length c.toClaim, hL]
  have hn23 : (hKid s w c).ex < 2 ^ 23 := by rw [hKid_ex hc]; exact hlen
  have hL23 : slotCells * rX s w < 2 ^ 23 := by simp only [slotCells]; omega
  have htab : ∀ rd, MemL rd (hLmain fs fp iv s w) → ReadsAt rd (gen ^ hP fs fp iv s w 0)
      (slotRows (fun c : LeanXmssClaim ↦ c.toClaim.toList) (hSlotX s w)
        (s.claims.xmss ++ (xPlan s w).duplicates)) :=
    fun rd hM => (reads_buf fs fp iv s w hM).1
  have hmark : ∀ j < (hKid s w c).ex, hMarkX s w (base (w.xmssSignatures.map Prod.fst) (w.children.map fun ch : Child ↦ ch.statement.claims.xmss) c + j) =
      hW s w c + if hMonoX s w c then 0 else j :=
    fun j hj => kid_hMarkX_child hc (by rw [← hKid_ex hc]; exact hj)
  have hRt : ∀ k < slotCells * rX s w, RegionL (hLmain fs fp iv s w) (hP fs fp iv s w 0 + k) :=
    fun k hk => region_buf fs fp iv s w (i := 0) (by omega) (lt_of_lt_of_eq hk hT.symm)
  have hd : [(hKid s w c).cx.1, (hKid s w c).cx.2] = digestCells (keccak256 (cellsBytes
      (((w.children.map fun ch : Child ↦ ch.statement.claims.xmss)[c]'hc').flatMap (fun c : LeanXmssClaim ↦ c.toClaim.toList)))) := by
    rw [List.getElem_map]; exact hKid_cx_cells hc
  have h := kidPlanTBPX (fs := fs) (α := LeanXmssClaim) cert hA hMo s.claims.xmss (w.xmssSignatures.map Prod.fst)
    (w.children.map fun ch : Child ↦ ch.statement.claims.xmss) (f := (fun c : LeanXmssClaim ↦ c.toClaim.toList))
    (fun a => claimCells_length a.toClaim)
    (fun a x hx => claimCells_top LeanXmssClaim.canonical_toClaim [a] x (by rw [List.flatMap_singleton]; exact hx))
    (Lin := hLmain fs fp iv s w) (eP := hP fs fp iv s w 0) (b := hW s w c)
    (L := rX s w) (n := (hKid s w c).ex) (mono := hMonoX s w c) (mark := hMarkX s w) (c := c) hc' (SB := SB)
    (d := (hKid s w c).cx) hn hL rfl hn23 hL23 htab hmark hRt hLS hd
  exact h

/-- **Child `c`'s leanSPHINCS list is complete**, on the walk the honest prover takes, by a tree popping its slots' pushes and satisfying `X`. -/
theorem kidTB_hSPX (cert : FnId → V → ℕ) {X : Tree → Prop} (hA : ChildDigestAnyX fs cert X)
    (hMo : ChildDigestMonoX fs cert X)
    (hl : GuestLimits s w) {c : ℕ} (hc : c < w.children.length) {SB : FnId → ℕ}
    (hLS : TotalLe coreProgram fs fn_idx% «list_split» (fun _ => SB fn_idx% «list_split»)) :
    CompleteAtDTBR fs cert 23 fn_idx% «child_claim_list_digest» (hLmain fs fp iv s w)
      [(hm fs fp iv s w).a80, (hKid s w c).base * gen ^ (hKid s w c).ex,
        gen ^ ((hm fs fp iv s w).nls + (hm fs fp iv s w).nsd), gen ^ (hKid s w c).es]
      (Returns [(hKid s w c).cs.1, (hKid s w c).cs.2])
      (fun rd t => (ccHonest (hKid s w c).es (hMonoS s w c) t ∧
        t.pops coreProgram rd = Hints.childSlotPushes ((sPlan s w).childSlots.getD c [])) ∧ X t)
      (ccBM fs SB (hMonoS s w c) (hKid s w c).es) := by
  have hcov := cover_bound hl
  have eY : rY s w = s.claims.sphincs.length + (sPlan s w).duplicates.length := rfl
  have hlen := (hl.childClaimListsBelow2Pow23 _ (List.getElem_mem hc)).2.1
  have hc' : c < (w.children.map fun ch : Child ↦ ch.statement.claims.sphincs).length := by
    rw [List.length_map]; exact hc
  have hn : ((w.children.map fun ch : Child ↦ ch.statement.claims.sphincs)[c]'hc').length = (hKid s w c).es := by
    rw [List.getElem_map, hKid_es hc]
  have hL : (s.claims.sphincs ++ (sPlan s w).duplicates).length = rY s w := List.length_append ..
  have hT : (slotRows (fun c : LeanSphincsClaim ↦ c.toClaim.toList) (hSlotS s w)
      (s.claims.sphincs ++ (sPlan s w).duplicates)).length = slotCells * rY s w := by
    rw [length_slotRows fun c : LeanSphincsClaim ↦ claimCells_length c.toClaim, hL]
  have hn23 : (hKid s w c).es < 2 ^ 23 := by rw [hKid_es hc]; exact hlen
  have hL23 : slotCells * rY s w < 2 ^ 23 := by simp only [slotCells]; omega
  have htab : ∀ rd, MemL rd (hLmain fs fp iv s w) → ReadsAt rd (gen ^ hP fs fp iv s w 1)
      (slotRows (fun c : LeanSphincsClaim ↦ c.toClaim.toList) (hSlotS s w)
        (s.claims.sphincs ++ (sPlan s w).duplicates)) :=
    fun rd hM => (reads_buf fs fp iv s w hM).2.1
  have hmark : ∀ j < (hKid s w c).es, hMarkS s w (base (w.sphincsSignatures.map Prod.fst) (w.children.map fun ch : Child ↦ ch.statement.claims.sphincs) c + j) =
      (hW s w c + hEx w c) + if hMonoS s w c then 0 else j :=
    fun j hj => kid_hMarkS_child hc (by rw [← hKid_es hc]; exact hj)
  have hRt : ∀ k < slotCells * rY s w, RegionL (hLmain fs fp iv s w) (hP fs fp iv s w 1 + k) :=
    fun k hk => region_buf fs fp iv s w (i := 1) (by omega) (lt_of_lt_of_eq hk hT.symm)
  have hd : [(hKid s w c).cs.1, (hKid s w c).cs.2] = digestCells (keccak256 (cellsBytes
      (((w.children.map fun ch : Child ↦ ch.statement.claims.sphincs)[c]'hc').flatMap (fun c : LeanSphincsClaim ↦ c.toClaim.toList)))) := by
    rw [List.getElem_map]; exact hKid_cs_cells hc
  have h := kidPlanTBPX (fs := fs) (α := LeanSphincsClaim) cert hA hMo s.claims.sphincs (w.sphincsSignatures.map Prod.fst)
    (w.children.map fun ch : Child ↦ ch.statement.claims.sphincs) (f := (fun c : LeanSphincsClaim ↦ c.toClaim.toList))
    (fun a => claimCells_length a.toClaim)
    (fun a x hx => claimCells_top LeanSphincsClaim.canonical_toClaim [a] x (by rw [List.flatMap_singleton]; exact hx))
    (Lin := hLmain fs fp iv s w) (eP := hP fs fp iv s w 1) (b := (hW s w c + hEx w c))
    (L := rY s w) (n := (hKid s w c).es) (mono := hMonoS s w c) (mark := hMarkS s w) (c := c) hc' (SB := SB)
    (d := (hKid s w c).cs) hn hL rfl hn23 hL23 htab hmark hRt hLS hd
  have eb : (hKid s w c).base * gen ^ (hKid s w c).ex = markE * gen ^ (hW s w c + hEx w c) := by
    rw [pow_add, ← mul_assoc]; rfl
  rw [eb]
  exact h

/-- **Child `c`'s leanPCS list is complete**, at a statement's cells, on the walk the honest prover takes, by a tree popping its slots' pushes and satisfying `X`. -/
theorem kidTB_hPPX (cert : FnId → V → ℕ) {X : Tree → Prop} (hA : ChildDigestAnyX fs cert X)
    (hMo : ChildDigestMonoX fs cert X)
    (hl : GuestLimits s w) {c : ℕ} (hc : c < w.children.length) {SB : FnId → ℕ}
    (hLS : TotalLe coreProgram fs fn_idx% «list_split» (fun _ => SB fn_idx% «list_split»)) :
    CompleteAtDTBR fs cert 23 fn_idx% «child_claim_list_digest» (hLmain fs fp iv s w)
      [(hm fs fp iv s w).aPc, (hKid s w c).base * gen ^ (hKid s w c).ex * gen ^ (hKid s w c).es,
        gen ^ ((hm fs fp iv s w).npc + (hm fs fp iv s w).npd), gen ^ (hKid s w c).ep]
      (Returns [(hKid s w c).cp.1, (hKid s w c).cp.2])
      (fun rd t => (ccHonest (hKid s w c).ep (hMonoP s w c) t ∧
        t.pops coreProgram rd = Hints.childSlotPushes ((pPlan s w).childSlots.getD c [])) ∧ X t)
      (ccBM fs SB (hMonoP s w c) (hKid s w c).ep) := by
  have hcov := cover_bound hl
  have eP : rP s w = s.claims.pcs.length + (pPlan s w).duplicates.length := rfl
  have hlen := (hl.childClaimListsBelow2Pow23 _ (List.getElem_mem hc)).2.2
  have hc' : c < (w.children.map fun ch : Child ↦ ch.statement.claims.pcs).length := by
    rw [List.length_map]; exact hc
  have hn : ((w.children.map fun ch : Child ↦ ch.statement.claims.pcs)[c]'hc').length = (hKid s w c).ep := by
    rw [List.getElem_map, hKid_ep hc]
  have hL : (s.claims.pcs ++ (pPlan s w).duplicates).length = rP s w := List.length_append ..
  have hT : (slotRows pCells (hSlotP s w) (s.claims.pcs ++ (pPlan s w).duplicates)).length = slotCells * rP s w := by
    rw [length_slotRows pcsStatementCells_length, hL]
  have hn23 : (hKid s w c).ep < 2 ^ 23 := by rw [hKid_ep hc]; exact hlen
  have hL23 : slotCells * rP s w < 2 ^ 23 := by simp only [slotCells]; omega
  have htab : ∀ rd, MemL rd (hLmain fs fp iv s w) → ReadsAt rd (gen ^ hP fs fp iv s w 2)
      (slotRows pCells (hSlotP s w) (s.claims.pcs ++ (pPlan s w).duplicates)) :=
    fun rd hM => (reads_buf fs fp iv s w hM).2.2.1
  have hmark : ∀ j < (hKid s w c).ep, hMarkP s w (base (w.pcsStatements.map Prod.fst) (w.children.map fun ch : Child ↦ ch.statement.claims.pcs) c + j) =
      (hW s w c + hEx w c + hEs w c) + if hMonoP s w c then 0 else j :=
    fun j hj => kid_hMarkP_child hc (by rw [← hKid_ep hc]; exact hj)
  have hRt : ∀ k < slotCells * rP s w, RegionL (hLmain fs fp iv s w) (hP fs fp iv s w 2 + k) :=
    fun k hk => region_buf fs fp iv s w (i := 2) (by omega) (lt_of_lt_of_eq hk hT.symm)
  have hd : [(hKid s w c).cp.1, (hKid s w c).cp.2] = digestCells (keccak256 (cellsBytes
      (((w.children.map fun ch : Child ↦ ch.statement.claims.pcs)[c]'hc').flatMap pCells))) := by
    rw [List.getElem_map]; exact hKid_cp_cells hc
  have h := kidPlanTBPX (fs := fs) (α := LeanPcs.Statement) cert hA hMo s.claims.pcs (w.pcsStatements.map Prod.fst)
    (w.children.map fun ch : Child ↦ ch.statement.claims.pcs) (f := pCells)
    pcsStatementCells_length
    (fun a x hx => pCells_top [a] x (by rw [List.flatMap_singleton]; exact hx))
    (Lin := hLmain fs fp iv s w) (eP := hP fs fp iv s w 2) (b := (hW s w c + hEx w c + hEs w c))
    (L := rP s w) (n := (hKid s w c).ep) (mono := hMonoP s w c) (mark := hMarkP s w) (c := c) hc' (SB := SB)
    (d := (hKid s w c).cp) hn hL rfl hn23 hL23 htab hmark hRt hLS hd
  have eb : (hKid s w c).base * gen ^ (hKid s w c).ex * gen ^ (hKid s w c).es =
      markE * gen ^ (hW s w c + hEx w c + hEs w c) := by
    rw [pow_add, pow_add, ← mul_assoc, ← mul_assoc]; rfl
  rw [eb]
  exact h

/-- **Child `c`'s leanXMSS list is complete**, on the walk the honest prover takes, by a tree popping its slots' pushes. -/
theorem kidTB_hXP (cert : FnId → V → ℕ) (hA : ChildDigestAny fs cert) (hMo : ChildDigestMono fs cert)
    (hl : GuestLimits s w) {c : ℕ} (hc : c < w.children.length) {SB : FnId → ℕ}
    (hLS : TotalLe coreProgram fs fn_idx% «list_split» (fun _ => SB fn_idx% «list_split»)) :
    CompleteAtDTBR fs cert 23 fn_idx% «child_claim_list_digest» (hLmain fs fp iv s w)
      [(hm fs fp iv s w).a77, (hKid s w c).base,
        gen ^ ((hm fs fp iv s w).nlx + (hm fs fp iv s w).nxd), gen ^ (hKid s w c).ex]
      (Returns [(hKid s w c).cx.1, (hKid s w c).cx.2])
      (fun rd t => ccHonest (hKid s w c).ex (hMonoX s w c) t ∧
        t.pops coreProgram rd = Hints.childSlotPushes ((xPlan s w).childSlots.getD c []))
      (ccBM fs SB (hMonoX s w c) (hKid s w c).ex) :=
  (kidTB_hXPX cert hA.toX hMo.toX hl hc hLS).mono le_rfl fun _ _ h => h.1

/-- **Child `c`'s leanSPHINCS list is complete**, on the walk the honest prover takes, by a tree popping its slots' pushes. -/
theorem kidTB_hSP (cert : FnId → V → ℕ) (hA : ChildDigestAny fs cert) (hMo : ChildDigestMono fs cert)
    (hl : GuestLimits s w) {c : ℕ} (hc : c < w.children.length) {SB : FnId → ℕ}
    (hLS : TotalLe coreProgram fs fn_idx% «list_split» (fun _ => SB fn_idx% «list_split»)) :
    CompleteAtDTBR fs cert 23 fn_idx% «child_claim_list_digest» (hLmain fs fp iv s w)
      [(hm fs fp iv s w).a80, (hKid s w c).base * gen ^ (hKid s w c).ex,
        gen ^ ((hm fs fp iv s w).nls + (hm fs fp iv s w).nsd), gen ^ (hKid s w c).es]
      (Returns [(hKid s w c).cs.1, (hKid s w c).cs.2])
      (fun rd t => ccHonest (hKid s w c).es (hMonoS s w c) t ∧
        t.pops coreProgram rd = Hints.childSlotPushes ((sPlan s w).childSlots.getD c []))
      (ccBM fs SB (hMonoS s w c) (hKid s w c).es) :=
  (kidTB_hSPX cert hA.toX hMo.toX hl hc hLS).mono le_rfl fun _ _ h => h.1

/-- **Child `c`'s leanPCS list is complete**, on the walk the honest prover takes, by a tree popping its slots' pushes. -/
theorem kidTB_hPP (cert : FnId → V → ℕ) (hA : ChildDigestAny fs cert) (hMo : ChildDigestMono fs cert)
    (hl : GuestLimits s w) {c : ℕ} (hc : c < w.children.length) {SB : FnId → ℕ}
    (hLS : TotalLe coreProgram fs fn_idx% «list_split» (fun _ => SB fn_idx% «list_split»)) :
    CompleteAtDTBR fs cert 23 fn_idx% «child_claim_list_digest» (hLmain fs fp iv s w)
      [(hm fs fp iv s w).aPc, (hKid s w c).base * gen ^ (hKid s w c).ex * gen ^ (hKid s w c).es,
        gen ^ ((hm fs fp iv s w).npc + (hm fs fp iv s w).npd), gen ^ (hKid s w c).ep]
      (Returns [(hKid s w c).cp.1, (hKid s w c).cp.2])
      (fun rd t => ccHonest (hKid s w c).ep (hMonoP s w c) t ∧
        t.pops coreProgram rd = Hints.childSlotPushes ((pPlan s w).childSlots.getD c []))
      (ccBM fs SB (hMonoP s w c) (hKid s w c).ep) :=
  (kidTB_hPPX cert hA.toX hMo.toX hl hc hLS).mono le_rfl fun _ _ h => h.1

/-- **The children's claim lists' digests on the honest run, by trees of honest shape popping their slots' pushes, within `ccBM`.** -/
theorem childListGoalsTBR_honest (cert : FnId → V → ℕ)
    (hA : ChildDigestAny fs cert) (hMo : ChildDigestMono fs cert) (hl : GuestLimits s w) {SB : FnId → ℕ}
    (hLS : TotalLe coreProgram fs fn_idx% «list_split» (fun _ => SB fn_idx% «list_split»)) :
    ChildListGoalsTBR fs cert fp iv s w
      (fun rd c t => ccHonest (hKid s w c).ex (hMonoX s w c) t ∧
        t.pops coreProgram rd = Hints.childSlotPushes ((xPlan s w).childSlots.getD c []))
      (fun rd c t => ccHonest (hKid s w c).es (hMonoS s w c) t ∧
        t.pops coreProgram rd = Hints.childSlotPushes ((sPlan s w).childSlots.getD c []))
      (fun rd c t => ccHonest (hKid s w c).ep (hMonoP s w c) t ∧
        t.pops coreProgram rd = Hints.childSlotPushes ((pPlan s w).childSlots.getD c []))
      (fun c => ccBM fs SB (hMonoX s w c) (hKid s w c).ex)
      (fun c => ccBM fs SB (hMonoS s w c) (hKid s w c).es)
      (fun c => ccBM fs SB (hMonoP s w c) (hKid s w c).ep) := fun _ hc =>
  ⟨kidTB_hXP cert hA hMo hl hc hLS, kidTB_hSP cert hA hMo hl hc hLS, kidTB_hPP cert hA hMo hl hc hLS⟩

end
end LeanVM.Guest.B1.Main
