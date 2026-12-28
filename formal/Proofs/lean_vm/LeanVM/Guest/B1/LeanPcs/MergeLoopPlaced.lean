/-
  LeanVM.Guest.B1.LeanPcs.MergeLoopPlaced

  `merge_lean_pcs_statements`' loop over the claim hashes, placed.
-/

module

public import LeanVM.Guest.B1.LeanPcs.MergeInterface
public import LeanVM.Guest.B1.LeanPcs.Placed
public import LeanVM.Guest.B1.Digest.LoopAtP
import LeanVM.Guest.B1.LeanPcs.Roles
import LeanVM.Guest.B1.Da.AtBase
import LeanVM.Guest.B1.Common.Find
public import LeanVM.Guest.Exact.Ok
import LeanVM.Guest.B1.Common.Layout
import LeanVM.Guest.Exact.Free
import LeanVM.Facts.Lanes
import LeanVM.Core.Value.Bits
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# The merge's loop over the claim hashes, placed

At the counter `g^k` the loop pops claim hash `k`'s five lanes, each a word of `K` (`mergeLanes`),
and stores them at `hl · g^(5 k)`. Its block is atoms placing nothing, so it is complete by
`loopA_completeAtBP` on a layout that holds the lanes at `hl` (`mergeHashWords`), and exact
(`ExactFreeG`): `mergeLoop_placed`.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Memory
open LeanVM.Guest LeanVM.Guest.Memory LeanVM.Guest.B1 LeanVM.Guest.Budget
open LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Guest.B1.Digest (loopShapeF loopPre isAtomS blockPops LoopBlockInP)
open _root_.LeanPcs (ClaimHash digestOfBytes)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-! ## A claim hash's lanes -/

/-- **A claim hash's five lanes**, each in a word's low limb, as `Prover.leanPcsMergeHints` pushes
them. -/
def mergeLanes (h : ClaimHash) : List E :=
  (List.range 5).map fun i ↦ LeanVM.Guest.Prover.lowBytesWord ((h.toList.drop (8 * i)).take 8)

/-- **The words of the merge's buffer `hl`**: each claim hash's five lanes, in order. -/
def mergeHashWords (hs : List ClaimHash) : List E := hs.flatMap mergeLanes

theorem length_mergeLanes (h : ClaimHash) : (mergeLanes h).length = 5 := by simp [mergeLanes]

theorem length_mergeHashWords : ∀ hs : List ClaimHash, (mergeHashWords hs).length = 5 * hs.length
  | [] => rfl
  | h :: hs => by
    rw [mergeHashWords, List.flatMap_cons, List.length_append, length_mergeLanes, ← mergeHashWords,
      length_mergeHashWords hs, List.length_cons]
    ring

theorem mergeHashWords_append (h₁ h₂ : List ClaimHash) :
    mergeHashWords (h₁ ++ h₂) = mergeHashWords h₁ ++ mergeHashWords h₂ := List.flatMap_append

/-- **A claim hash's lanes are the words of its digest** (`digestLanes`). -/
theorem mergeLanes_eq (h : ClaimHash) : mergeLanes h = digestLanes (digestOfBytes h.toList) := by
  refine List.ext_getElem (by simp [mergeLanes, digestLanes]) fun i h1 _ ↦ ?_
  have hi : i < 5 := by simpa [mergeLanes] using h1
  simp only [mergeLanes, digestLanes, List.getElem_map, List.getElem_range, Vector.getElem_toList,
    digestOfBytes, Vector.getElem_ofFn, LeanVM.Guest.Prover.lowBytesWord]
  rw [littleEndianLane_eq_drop h.toList i]
  congr 2
  refine LeanVM.Node.leLane_congr fun k hk ↦ ?_
  simp only [Nat.mul_zero, Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_take, hk,
    ↓reduceIte]

/-- A claim hash's lanes are words of `K`. -/
theorem isInK_mergeLanes {h : ClaimHash} : ∀ x ∈ mergeLanes h, IsInK x := by
  intro x hx
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
  exact ofK_isInK _

/-- **The buffer's words are its hashes' digests' words.** -/
theorem mergeHashWords_eq (hs : List ClaimHash) :
    mergeHashWords hs = (hs.map (·.toList)).flatMap fun x ↦ digestLanes (digestOfBytes x) := by
  rw [mergeHashWords, List.flatMap_map]
  exact congrArg (List.flatMap · hs) (funext mergeLanes_eq)

/-- Hash `k`'s lanes lie five words a hash into the buffer. -/
theorem readsAt_mergeHashWords {rd : Reader} {p : E} : ∀ {hs : List ClaimHash},
    ReadsAt rd p (mergeHashWords hs) → ∀ k (hk : k < hs.length),
      ReadsAt rd (p * gen ^ (5 * k)) (mergeLanes hs[k])
  | [], _, _, hk => absurd hk (by simp)
  | h :: hs, hr, k, hk => by
    rw [mergeHashWords, List.flatMap_cons, readsAt_append, length_mergeLanes, ← mergeHashWords] at hr
    rcases k with _ | k
    · simpa using hr.1
    · have := readsAt_mergeHashWords hr.2 k (by simpa using hk)
      rw [mul_assoc, ← pow_add, show 5 + 5 * k = 5 * (k + 1) by ring] at this
      simpa using this

/-! ## The loop's block -/

theorem mergeLoop_ok :
    loopShapeF (fn% «merge_lean_pcs_statements_loop0») fn_idx% «merge_lean_pcs_statements_loop0» = true ∧
      (loopPre (fn% «merge_lean_pcs_statements_loop0»)).all isAtomS = true ∧
      (Digest.atomsIn (loopPre (fn% «merge_lean_pcs_statements_loop0»))).all atomUnplaced = true := by
  decide +kernel

/-- The loop's block: `mergeLoopBody` without its tail call and `ret`. -/
theorem mergeLoop_pre :
    loopPre (fn% «merge_lean_pcs_statements_loop0») = mergeLoopBody.dropLast.dropLast := by
  kernel_rfl

/-- The loop is exact on every valid tree: it computes no hint. -/
theorem mergeLoop_exact : ExactOk fn_idx% «merge_lean_pcs_statements_loop0» :=
  .free (exactFreeG_of (j := idx% «merge_lean_pcs_statements_loop0») (by decide +kernel))

/-- The block's entries at hash `k`. -/
def mergeLoopPops (hs : List ClaimHash) (k : ℕ) : List Pop :=
  [("lean_pcs_merge_hashes", mergeLanes (hs.getD k default))]

/-- **The loop's honest values** at hash `k` of `m`, the buffer at `g^hlE`, the hash's lanes `ls`. -/
noncomputable def mergeLoopVals (k m hlE : ℕ) (ls : List E) : List E :=
  [gen ^ k, gen ^ m, VerifySub.ptr hlE, ls.getD 0 0, ls.getD 1 0, ls.getD 2 0, ls.getD 3 0,
    ls.getD 4 0, gen ^ k * gen ^ k, gen ^ k * gen ^ k * (gen ^ k * gen ^ k),
    gen ^ k * gen ^ k * (gen ^ k * gen ^ k) * gen ^ k, VerifySub.ptr (hlE + 5 * k), word 2 0,
    gen ^ k * word 2 0, gen ^ k * word 2 0 + gen ^ m, word 2 0, gen ^ k * word 2 0]

/-- **The loop's block at hash `k`**, on a layout holding the lanes at `g^hlE`: its honest values
hold, it loads only the buffer and pops hash `k`'s lanes. -/
theorem mergeLoop_block {κ : ℕ} {hs : List ClaimHash} {hlE k : ℕ} (hk : k < hs.length) :
    LoopBlockInP κ (fn% «merge_lean_pcs_statements_loop0») [(hlE, mergeHashWords hs)] k
      (gen ^ hs.length) [VerifySub.ptr hlE] (mergeLoopPops hs k) := by
  intro rd _ hM
  have hr : ReadsAt rd (VerifySub.ptr hlE * gen ^ (5 * k)) (mergeLanes hs[k]) :=
    readsAt_mergeHashWords (hM _ List.mem_cons_self) k hk
  rw [ofK_addr_mul_gen_pow] at hr
  set ls := mergeLanes hs[k] with hls
  have hl5 : ls.length = 5 := length_mergeLanes _
  have hld : ∀ i < 5, LoadHolds rd (VerifySub.ptr (hlE + 5 * k)) i (ls.getD i 0) := fun i hi ↦ by
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact hr i (by omega)
  have hK : ∀ i < 5, IsInK (ls.getD i 0) := fun i hi ↦ by
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact isInK_mergeLanes _ (List.getElem_mem _)
  obtain ⟨k0, k1, k2, k3, k4⟩ := And.intro (hK 0 (by decide)) <| And.intro (hK 1 (by decide)) <|
    And.intro (hK 2 (by decide)) <| And.intro (hK 3 (by decide)) (hK 4 (by decide))
  obtain ⟨l0, l1, l2, l3, l4⟩ := And.intro (hld 0 (by decide)) <| And.intro (hld 1 (by decide)) <|
    And.intro (hld 2 (by decide)) <| And.intro (hld 3 (by decide)) (hld 4 (by decide))
  have hp11 : VerifySub.ptr (hlE + 5 * k) =
      VerifySub.ptr hlE * (gen ^ k * gen ^ k * (gen ^ k * gen ^ k) * gen ^ k) := by
    rw [← gen_pow_five, ofK_addr_mul_gen_pow]
  refine ⟨B1.Val.ofArgs (mergeLoopVals k hs.length hlE ls), by
    rw [show (fn% «merge_lean_pcs_statements_loop0»).params = Whir.osParams 3 by kernel_rfl]; rfl,
    fun a ha ↦ ?_, fun q hq ↦ ?_, ?_⟩
  · rw [mergeLoop_pre] at ha
    simp only [mergeLoopBody, List.dropLast, Digest.atomsIn, List.filterMap_cons,
      List.filterMap_nil, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
    · exact True.intro
    · exact ⟨k0, k1⟩
    · exact ⟨k2, k3⟩
    · exact ⟨k4, k4⟩
    · rfl
    · rfl
    · rfl
    · exact hp11
    · exact l0
    · exact l1
    · exact l2
    · exact l3
    · exact l4
    all_goals rfl
  · rw [mergeLoop_pre] at hq
    simp only [mergeLoopBody, List.dropLast, List.filterMap_cons, List.filterMap_nil,
      B1.Stmt.loadS, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    all_goals
      refine ⟨hlE + 5 * k + _, by
        simp only [B1.ofArgs_n, mergeLoopVals, List.getD_cons_succ, List.getD_cons_zero]
        exact Main.addr_ofK _ _, B1.regionL_of_mem List.mem_cons_self (by omega) ?_⟩
      rw [length_mergeHashWords]
      omega
  · rw [mergeLoop_pre]
    simp only [blockPops, mergeLoopPops, mergeLoopBody, List.dropLast, List.filterMap_cons,
      List.filterMap_nil, Main.Stmt.popS, Main.spliceS, Dest.words, List.map_cons, List.map_nil,
      B1.ofArgs_n, mergeLoopVals, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
      Option.getD_some]
    refine congrArg (fun l ↦ [("lean_pcs_merge_hashes", l)])
      (List.ext_getElem (by simp [length_mergeLanes]) ?_)
    intro i h1 h2
    have hi : i < 5 := by simpa using h1
    interval_cases i <;> rfl

/-! ## The loop -/

/-- **The loop's entries**: each claim hash's lanes, in order. -/
theorem mergeLoop_pops (hs : List ClaimHash) :
    (List.range' 0 hs.length).flatMap (mergeLoopPops hs) =
      hs.map fun h ↦ ("lean_pcs_merge_hashes", mergeLanes h) := by
  have hsingle : ∀ l : List ℕ, l.flatMap (mergeLoopPops hs) =
      l.map fun k ↦ ("lean_pcs_merge_hashes", mergeLanes (hs.getD k default)) := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih => rw [List.flatMap_cons, ih, List.map_cons]; rfl
  rw [hsingle, ← List.range_eq_range']
  refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
  have hi : i < hs.length := by simpa using h2
  simp [List.getElem?_eq_getElem hi]

/-- **The merge's loop over the claim hashes is complete, placed**: from `g^0` to `g^m`, `m` the
hashes `hs`, on a layout holding their lanes at `g^hlE`, by a tree of the shape
`.loop merge_lean_pcs_statements_loop0 0 m` that pops each hash's lanes and is exact, within a
frame an iteration and the tail of the call not entered. -/
theorem mergeLoop_placed {κ : ℕ} {hs : List ClaimHash} (h1 : 1 ≤ hs.length) (hm : hs.length < 2 ^ 34)
    (hlE : ℕ) :
    CompleteAtDTBR fs cert κ fn_idx% «merge_lean_pcs_statements_loop0» [(hlE, mergeHashWords hs)]
      [gen ^ 0, gen ^ hs.length, VerifySub.ptr hlE] (Returns [])
      (PlacedT (.loop fn_idx% «merge_lean_pcs_statements_loop0» 0 hs.length)
        (hs.map fun h ↦ ("lean_pcs_merge_hashes", mergeLanes h)))
      (hs.length * fs fn_idx% «merge_lean_pcs_statements_loop0» +
        fs (tailKey fn_idx% «merge_lean_pcs_statements_loop0»)) := by
  have hf := find% «merge_lean_pcs_statements_loop0»
  have h := Digest.loopA_completeAtBP fs cert hf mergeLoop_ok.1 mergeLoop_ok.2.1 mergeLoop_ok.2.2
    (κ := κ) (Lin := [(hlE, mergeHashWords hs)]) (N := gen ^ hs.length) (rest := [VerifySub.ptr hlE])
    rfl hm (bp := mergeLoopPops hs) (fun k hk ↦ mergeLoop_block hk) 0 (by omega)
  rw [Nat.sub_zero, mergeLoop_pops] at h
  refine CompleteAtDTBR.placedLoop (fun fp ↦ ?_) 0 hs.length (gen_pow_eq_ofK 0) (gen_pow_eq_ofK _)
  obtain ⟨n, Lown, rets, Lout, hn, ho, hw, hd, hr⟩ := h fp
  exact ⟨n, Lown, rets, Lout, hn, ho, hw, hd, fun rd hl hm ↦
    let ⟨t, ht, hT⟩ := hr rd hl hm
    ⟨t, ht, by rw [hT]; exact SameStreams.refl _, every_exact_of_ok mergeLoop_exact ht.2.1 ht.1⟩⟩

end
end LeanVM.Guest.B1.LeanPcs
