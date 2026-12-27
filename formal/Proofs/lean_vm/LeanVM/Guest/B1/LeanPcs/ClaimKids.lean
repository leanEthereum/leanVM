/-
  LeanVM.Guest.B1.LeanPcs.ClaimKids

  What `lean_pcs_claim`'s placed lemma takes of its callees: the two loops' statements, the callees'
  lemmas as predicates with their shapes and pops, and the two leaves' words within their bounds.
-/

module

public import LeanVM.Guest.B1.LeanPcs.ObsNode
public import LeanVM.Guest.B1.LeanPcs.Placed
public import LeanVM.Guest.B1.LeanPcs.PairFns
public import LeanVM.Guest.B1.LeanPcs.Ood
public import LeanVM.Guest.B1.KeccakGkr.WinTab
public import LeanVM.Guest.Budget.LeanPcsShape
public import LeanVM.Guest.Count.StaticV
public import LeanVM.Guest.Count.Fast
public import LeanVM.Guest.Budget.LeanPcsLeafWords
import Mathlib.Data.List.GetD

/-!
# `lean_pcs_claim`'s callees

* `ClaimLoop0Placed`, `ClaimLoop1Placed`: the placed lemmas of `lean_pcs_claim`'s two loops, as
  `lean_pcs_claim`'s assembly takes them: the pairs' loop on the elements, the cells and the carries it
  lays out, popping the elements in order; the points' loop on the point, the elements and the
  out-of-domain point;
* `CompleteAtDTBR.leafEq`, `CompleteAtDTBR.ofPlacedT`: a callee's lemma as a predicate of
  `node_complete`: its shape, its pops as a list, its exactness;
* `sameStreams_single`: pops of one stream that agree stream by stream are equal;
* `lane_words_le`, `odd_words_le`: the exact words of `lean_pcs_lane` and `lean_pcs_odd_value` are within
  their leaves' bounds, by one kernel comparison with their words certificates;
* `slice_map_range`: a slice of a list given by its entries.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.B1 LeanVM.Guest.Budget LeanVM.Guest.Count
open LeanVM.Core.Value.Keccak LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Guest.B1.VerifySub (ptr)
open _root_.LeanPcs

@[expose] public section

variable {cert : FnId → V → ℕ}

/-! ## The loops -/

/-- **`lean_pcs_claim_loop0`, placed**: `p` pairs of elements `xs` at `el`, laid out in the cells `ws`
from `cells[2]` with the carries `cs`, each pair's three cells and next carry as `lean_pcs_pair` writes
them; the loop pops the elements in order. -/
def ClaimLoop0Placed (cert : FnId → V → ℕ) : Prop :=
  ∀ (p : ℕ) (xs ws cs : List E) (sqE elE cellsE carryE : ℕ) (Lin : Layout), 1 ≤ p → p ≤ 17 →
    xs.length = 2 * p → ws.length = 3 * p → cs.length = p + 1 →
    (∀ j < p,
      ws.getD (3 * j) 0 =
        cs.getD j 0 + word 0 1 * word (2 ^ 16 * pNat (xs.getD (2 * j) 0)) 0 ∧
      ws.getD (3 * j + 1) 0 = Sig.cellOf (qNat (xs.getD (2 * j) 0)) (rNat (xs.getD (2 * j) 0)) ∧
      ws.getD (3 * j + 2) 0 =
        Sig.cellOf (sNat (xs.getD (2 * j) 0) + 2 ^ 16 * pNat (xs.getD (2 * j + 1) 0))
          (qNat (xs.getD (2 * j + 1) 0)) ∧
      cs.getD (j + 1) 0 =
        Sig.cellOf (rNat (xs.getD (2 * j + 1) 0)) (sNat (xs.getD (2 * j + 1) 0))) →
    (sqE, expTabAllWords) ∈ Lin → (elE, xs) ∈ Lin → (cellsE + 2, ws) ∈ Lin → (carryE, cs) ∈ Lin →
    PlacedAt cert fn_idx% lean_pcs_claim_loop0 Lin
      [gen ^ 0, gen ^ p, ptr sqE * gen ^ winTabAt, ptr elE, ptr cellsE, ptr carryE] (Returns [])
      (.loop fn_idx% lean_pcs_claim_loop0 0 p) (xs.map fun x ↦ ("lean_pcs_elem", [x]))

/-- **`lean_pcs_claim_loop1`, placed**: the point's `n` coordinates `xs`, the elements from the second
at `el`, copied to `point`, and the out-of-domain point of the root computed into `oodp` from the
four words of its hashes' input. -/
def ClaimLoop1Placed (cert : FnId → V → ℕ) : Prop :=
  ∀ (n : ℕ) (root : Digest320) (xs : List E) (c0 c1 c2 rend : E) (sqE pointE elE oodpE : ℕ)
    (Lin : Layout), 1 ≤ n → n ≤ 32 → xs.length = n →
    cellsBytes [c0, c1, c2, rend] = oodInput n root ++ List.replicate 11 0 →
    (c0.limb 2 = 0 ∧ c1.limb 2 = 0 ∧ c2.limb 2 = 0 ∧ rend.limb 2 = 0) →
    (sqE, expTabAllWords) ∈ Lin → (elE + 1, xs) ∈ Lin → (pointE, xs) ∈ Lin →
    (oodpE, oodPointWith (M := Id) keccakF1600 n root) ∈ Lin →
    PlacedAt cert fn_idx% lean_pcs_claim_loop1 Lin
      [gen ^ 0, gen ^ n, ptr pointE, ptr elE, ptr oodpE, ptr sqE * gen ^ winTabAt, c0, c1, c2,
        rend] (Returns []) (.loop fn_idx% lean_pcs_claim_loop1 0 n) []

/-! ## Callees' lemmas as predicates -/

/-- **Pops of one stream that agree stream by stream are equal.** -/
theorem sameStreams_single {a b : List Pop} {s : String} (hb : ∀ q ∈ b, q.1 = s)
    (h : SameStreams a b) : a = b := by
  have ha : ∀ q ∈ a, q.1 = s := by
    intro q hq
    have hm : q ∈ a.filter (·.1 == q.1) := List.mem_filter.mpr ⟨hq, by simp⟩
    rw [h q.1] at hm
    exact hb q (List.mem_filter.mp hm).1
  have ea : a.filter (·.1 == s) = a := List.filter_eq_self.mpr fun q hq ↦ by simp [ha q hq]
  have eb : b.filter (·.1 == s) = b := List.filter_eq_self.mpr fun q hq ↦ by simp [hb q hq]
  rw [← ea, ← eb]
  exact h s

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **A leaf's lemma with its shape**: its valid trees are leaves at the arguments' exponents. -/
theorem CompleteAtDTBR.leafEq {κ : ℕ} {f : FnId} {Lin : Layout} {args : List E}
    {Out : List E → Layout → Prop} {B : ℕ} {X : Tree → Prop} {ps : List Pop}
    (h : CompleteAtDTBR fs cert κ f Lin args Out (fun rd t ↦ (X t ∧ t.pops coreProgram rd = ps) ∧
      t.Every (ExactAt coreProgram rd)) B) (es : List (ℕ × ℕ))
    (ha : ∀ q ∈ es, args.getD q.1 0 = ofK (addressOfIndex q.2)) :
    CompleteAtDTBR fs cert κ f Lin args Out (fun rd t ↦
      ((Shp.leaf f es).Holds coreProgram t ∧ t.pops coreProgram rd = ps) ∧
        t.Every (ExactAt coreProgram rd)) B := fun fp ↦
  let ⟨n, Lown, rets, Lout, hn, ho, hw, hd, hr⟩ := h fp
  ⟨n, Lown, rets, Lout, hn, ho, hw, hd, fun rd hl hm ↦
    let ⟨t, ht, hT⟩ := hr rd hl hm
    ⟨t, ht, ⟨⟨ht.1, ArgsAt.of_valid ht.2.1 ha⟩, hT.1.2⟩, hT.2⟩⟩

/-- **A placed lemma as a callee's predicate**: its shape, its pops as a list where agreement
stream by stream gives equality, its exactness. -/
theorem CompleteAtDTBR.ofPlacedT {κ : ℕ} {f : FnId} {Lin : Layout} {args : List E}
    {Out : List E → Layout → Prop} {B : ℕ} {S : Shp} {ps : List Pop}
    (h : CompleteAtDTBR fs cert κ f Lin args Out (PlacedT S ps) B)
    (heq : ∀ a, SameStreams a ps → a = ps) :
    CompleteAtDTBR fs cert κ f Lin args Out (fun rd t ↦
      (S.Holds coreProgram t ∧ t.pops coreProgram rd = ps) ∧ t.Every (ExactAt coreProgram rd)) B :=
  h.mono le_rfl fun _ _ hT ↦ ⟨⟨hT.1.1, heq _ hT.1.2⟩, hT.2⟩

/-! ## The two leaves' words -/

/-- The exact words of `lean_pcs_claim`'s two leaves placed by hand: `lean_pcs_lane`'s frame, and
`lean_pcs_odd_value`'s with `lean_pcs_element`'s. -/
noncomputable def claimLeafWords (fs : FnId → ℕ) : List LeafWords :=
  [⟨fn_idx% «lean_pcs_lane», none, 0, fs fn_idx% «lean_pcs_lane», 0⟩,
    ⟨fn_idx% «lean_pcs_odd_value», none, 0, fs fn_idx% «lean_pcs_odd_value» + fs fn_idx% «lean_pcs_element», 0⟩]

/-- Both are at most their words certificates'. -/
theorem claimLeafWords_ok : (claimLeafWords fsFast).all (LeafWords.ok wcertFast) = true := by
  decide +kernel

/-- **`lean_pcs_lane`'s frame within its leaf's bound.** -/
theorem lane_words_le {v : ℕ}
    (hv : (Shp.leaf fn_idx% «lean_pcs_lane» []).eval true wcertOf LeanVM.Guest.Deployed.fs = some v) :
    LeanVM.Guest.Deployed.fs fn_idx% «lean_pcs_lane» ≤ v := by
  have h := claimLeafWords_ok
  rw [fsFast_eq, wcertFast_eq] at h
  obtain ⟨v', hv', hle⟩ := LeafWords.le (List.all_eq_true.mp h _ List.mem_cons_self) true
    LeanVM.Guest.Deployed.fs (n := 0) (Nat.le_refl _) (by decide)
  rw [show (LeafWords.shp ⟨fn_idx% «lean_pcs_lane», none, 0,
    LeanVM.Guest.Deployed.fs fn_idx% «lean_pcs_lane», 0⟩ 0) = Shp.leaf fn_idx% «lean_pcs_lane» [] from rfl,
    hv] at hv'
  obtain rfl := Option.some.inj hv'
  simpa using hle

/-- **`lean_pcs_odd_value`'s frame and `lean_pcs_element`'s within its leaf's bound.** -/
theorem odd_words_le {v : ℕ}
    (hv : (Shp.leaf fn_idx% «lean_pcs_odd_value» []).eval true wcertOf LeanVM.Guest.Deployed.fs = some v) :
    LeanVM.Guest.Deployed.fs fn_idx% «lean_pcs_odd_value» +
        LeanVM.Guest.Deployed.fs fn_idx% «lean_pcs_element» ≤ v := by
  have h := claimLeafWords_ok
  rw [fsFast_eq, wcertFast_eq] at h
  obtain ⟨v', hv', hle⟩ := LeafWords.le (List.all_eq_true.mp h _
    (List.mem_cons_of_mem _ List.mem_cons_self)) true LeanVM.Guest.Deployed.fs (n := 0)
    (Nat.le_refl _) (by decide)
  rw [show (LeafWords.shp ⟨fn_idx% «lean_pcs_odd_value», none, 0,
    LeanVM.Guest.Deployed.fs fn_idx% «lean_pcs_odd_value» + LeanVM.Guest.Deployed.fs fn_idx% «lean_pcs_element», 0⟩ 0) =
      Shp.leaf fn_idx% «lean_pcs_odd_value» [] from rfl, hv] at hv'
  obtain rfl := Option.some.inj hv'
  simpa using hle

/-! ## Slices -/

/-- A slice of a list given by its entries. -/
theorem slice_map_range (f : ℕ → E) {len a k : ℕ} (h : a + k ≤ len) :
    (((List.range len).map f).drop a).take k = (List.range k).map fun i ↦ f (a + i) := by
  refine List.ext_getElem (by simp; omega) fun i h1 h2 ↦ ?_
  simp

end
end LeanVM.Guest.B1.LeanPcs
