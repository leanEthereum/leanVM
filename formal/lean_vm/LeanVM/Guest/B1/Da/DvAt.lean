/-
  LeanVM.Guest.B1.Da.DvAt

  `da_verify` on its honest buffers, placed: complete within its words bound.

  `da_verify` checks Benedikt Wagner's LeanDA witnesses (`Da.MatrixWitness.Opens`), as ported here.
-/

module

public import LeanVM.Guest.CoreRef
public import LeanVM.Guest.B1.Da.BlobLAt
public import LeanVM.Guest.B1.Da.VecAt
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.GuestConst
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.da_verify
import LeanVM.Guest.StmtsAppend
public import LeanVM.Guest.B1.Da.CellLAt
import LeanVM.Guest.B1.Da.PadAt
import LeanVM.Guest.Data.ValNames.da_verify_blob
public import LeanVM.Guest.B1.Da.DvShape
public import LeanVM.Guest.B1.Terminal.KidsDepBP
public import LeanVM.Guest.B1.Da.BlobDefs
public import LeanVM.Guest.B1.Common.HashPair
import LeanVM.Guest.B1.Da.FlatOut
import LeanVM.Guest.B1.Da.LevelsComplete
import LeanVM.Guest.B1.Da.VerifyChk
import LeanVM.Guest.B1.Da.BlobChk
import LeanVM.Guest.B1.Da.Help
import LeanVM.Guest.Value.Bits
import Mathlib.Data.List.GetD

/-!
# `da_verify`, placed

Its `HeapBuf`, the roots' tree at `bb = fp + fs da_verify` (`rootsCells`). Its callees in call order: the padding
rows' count (`padding_completeAtB`), the dual codeword (`vec_completeAtB`), the weights (`ws_completeAtB`, on
`da_vector`'s buffers read off its result, `dvVb`), the blob loop (`blobL_completeAtTB` of `blob_completeAtB`, on the
weights read off their result, `dvW`), the padding blobs (`pad_completeAtB`), the tree over the roots (`dl_rel`); then
the count's word, read off the caller's table, and the tree's root hashed with it (`dvRoot`).
`dvNHzC r L z Tb`: its honest shape exposing the hinted words, its blob loop by a tree of `Tb`; `dv_completeAtB_z`:
complete within `dvB`, returning the root's cells and the challenge.
-/

/-!
# A blob, placed

On a layout holding the weights at `g^bw` (`wtsCells q`, column `h`'s expansion at `g^(q h)`): blob `i`'s region at
`bb = fp + fs da_verify_blob` (`regionCells syms z i`), its cell loop (`cellL_completeAtTB`) and its tree
(`da_levels__L128_L7`). `blobNH`: its honest shape; `blob_completeAtB`: complete within its frame, its region and its
callees' static bounds, returning the blob's root.
-/

namespace LeanVM.Guest.B1.Da

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.Value.Keccak LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (gen eOfNat)
open LeanVM.Guest.B1.Fwd LeanVM.Guest.B1.Digest
open LeanVM.Guest.B1 (CompleteAtDTB Kid KidD kidsAt outsL KidsDepBP OutsOk RegionsOk CallsMatch
  Returns completeAt_flatDepRet flatCalls namedP)
open LeanVM.Guest.Budget (NodeHonest)
open LeanVM.Guest.B1.Main (Layout MemL RegionL iterK)

@[expose] public section

/-- `da_verify_blob`'s body before its `ret`. -/
def blobPre : List Stmt := blobBody.dropLast

theorem blob_body : (fn% «da_verify_blob»).body = blobPre ⧺ [.ret [.n (val% «da_verify_blob» "s5#0"), .n (val% «da_verify_blob» "s5#0[1]")]] := by
  have hok := blob_ok
  unfold blobOk at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rw [stmtsEqb_sound hok.2]
  rfl

theorem blob_params : (fn% «da_verify_blob»).params = [.n (val% «da_verify_blob» "weights")] := by
  have hok := blob_ok
  unfold blobOk at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  exact hok.1

theorem blob_allocs : blobPre.filterMap Main.Stmt.allocSz = [(.n (val% «da_verify_blob» "base"), .inl 641)] := rfl

theorem blob_loads : blobPre.filterMap B1.Stmt.loadS = [(.n (val% «da_verify_blob» "base"), 512), (.n (val% «da_verify_blob» "base"), 640)] := rfl

theorem blob_flatCalls (σ : Val) : flatCalls blobPre σ =
    [Main.mkCall σ (none, fn_idx% «da_verify_blob_loop0», [.n (val% «da_verify_blob» "s2#0"), .n (val% «da_verify_blob» "weights"), .n (val% «da_verify_blob» "base")], []),
      Main.mkCall σ (none, fn_idx% «da_levels__L128_L7», [.n (val% «da_verify_blob» "base")], [.n (val% «da_verify_blob» "b0"), .n (val% «da_verify_blob» "b1")])] := rfl

/-- `da_verify_blob`'s callees, its region at `bb`. -/
noncomputable def blobKids (r : ℕ) (syms : ℕ → ℕ → List E) (z : E) (i bw : ℕ) (Lin : Layout) (bb : ℕ) :
    List KidD :=
  [fun _ => ⟨fn_idx% «da_verify_blob_loop0», true, [1, gen ^ bw, gen ^ bb],
      (bb, regionCells syms z i) :: Lin, Returns []⟩,
    fun _ => ⟨fn_idx% «da_levels__L128_L7», true, [gen ^ bb], [(bb, regionCells syms z i)],
      Returns (digestCells (blobLeaf r syms i))⟩]

/-- The predicates on `da_verify_blob`'s callees' trees: its cells holding `syms i k`. -/
def blobTs (syms : ℕ → ℕ → List E) (i : ℕ) : List (Tree → Prop) :=
  [cellLFrom (fun k => cellNH (syms i k)) 128 0, fun _ => True]

variable (fs : FnId → ℕ) (cert : FnId → V → ℕ)

/-- **`da_verify_blob`'s honest shape** on blob `i`'s cells. -/
def blobNH (SB SK : FnId → ℕ) (syms : ℕ → ℕ → List E) (i : ℕ) : Tree → Prop :=
  NodeHonest coreProgram fn_idx% «da_verify_blob» (fun _ => True) (flatCalls blobPre) (fun _ => [641])
    (namedP fs [fn_idx% «da_verify_blob_loop0», fn_idx% «da_levels__L128_L7»]
      [cellB fs SK, SB fn_idx% «da_levels__L128_L7»] (blobTs syms i))

/-- **`da_verify_blob` is complete, placed, by a tree of its honest shape, within its frame, its region and its
callees' bounds**, its cell loop and its tree complete on its region by trees of `Tc` and `Tl`: blob `i` of cells
`syms i` orthogonal to the dual codeword of `z`, the weights at `g^bw`; it returns the blob's root. -/
theorem blob_completeAtBT {SB : FnId → ℕ} {SK : FnId → ℕ} {r i : ℕ} {syms : ℕ → ℕ → List E} {z : E}
    (hdot : ∑ h ∈ Finset.range 128, ∑ e ∈ Finset.range 128,
      dualAt z (128 * h + e) * (syms i h).getD e 0 = 0) {bw : ℕ} {Lin : Layout} {Tc Tl : Tree → Prop}
    (hC : ∀ bb, CompleteAtDTB fs cert 16 fn_idx% «da_verify_blob_loop0» ((bb, regionCells syms z i) :: Lin)
      [1, gen ^ bw, gen ^ bb] (Returns []) Tc (cellB fs SK))
    (hL : ∀ bb, CompleteAtDTB fs cert 16 fn_idx% «da_levels__L128_L7» [(bb, regionCells syms z i)] [gen ^ bb]
      (Returns (digestCells (blobLeaf r syms i))) Tl (SB fn_idx% «da_levels__L128_L7»)) :
    CompleteAtDTB fs cert 16 fn_idx% «da_verify_blob» Lin [gen ^ bw]
      (Returns (digestCells (blobLeaf r syms i)))
      (NodeHonest coreProgram fn_idx% «da_verify_blob» (fun _ => True) (flatCalls blobPre) (fun _ => [641])
        (namedP fs [fn_idx% «da_verify_blob_loop0», fn_idx% «da_levels__L128_L7»]
          [cellB fs SK, SB fn_idx% «da_levels__L128_L7»] [Tc, Tl]))
      (fs fn_idx% «da_verify_blob» + 641 + (cellB fs SK + SB fn_idx% «da_levels__L128_L7»)) := by
  refine ((completeAt_flatDepRet (fs := fs) (cert := cert) find_da_verify_blob
    (by rw [Program.loop_of_find? find_da_verify_blob]; decide +kernel) 16 Lin [gen ^ bw]
    (fun _ _ => digestCells (blobLeaf r syms i)) _ blob_body (by decide) (by decide) (by decide) [641]
    (fun _ => [regionCells syms z i]) (fun _ => .cons (by rw [length_regionCells]) .nil)
    (fun fp => blobKids r syms z i bw Lin (fp + fs fn_idx% «da_verify_blob»))
    [fn_idx% «da_verify_blob_loop0», fn_idx% «da_levels__L128_L7»]
    [cellB fs SK, SB fn_idx% «da_levels__L128_L7»] [Tc, Tl] (fun _ => True)
    (fun _ => .cons (fun _ => rfl) (.cons (fun _ => rfl) .nil))
    (fun fp => ⟨fun _ => ⟨fun _ => hC _, fun h => absurd h (by simp)⟩,
      fun _ => ⟨fun _ => hL _, fun h => absurd h (by simp)⟩, trivial⟩)
    (fun _ _ _ _ => rfl) (fun fp outs ho => ?_) (fun fp outs ho rd _ hB hLin _ => ?_)
    (fun fp outs hlen ho rd _ hB _ _ => ?_)).mono ?_ (fun _ h => h))
  · -- the callees' regions
    have hown : ∀ j, RegionL [(fp + fs fn_idx% «da_verify_blob», regionCells syms z i)] j →
        RegionL (bufL (fp + fs fn_idx% «da_verify_blob») [641] [regionCells syms z i]) j := fun j hj => by
      simpa [bufL, bases] using hj
    match outs with
    | [] => trivial
    | o :: os =>
    refine ⟨fun _ j hj => ?_, ?_⟩
    · obtain ⟨p, hp, h1, h2⟩ := hj
      rcases List.mem_cons.mp hp with rfl | hp
      · exact Or.inl (Or.inr (hown j ⟨_, List.mem_cons_self, h1, h2⟩))
      · exact Or.inl (Or.inl ⟨p, hp, h1, h2⟩)
    match os with
    | [] => trivial
    | o2 :: os => exact ⟨fun _ j hj => Or.inl (Or.inr (hown j hj)), by cases os <;> trivial⟩
  · -- what the callees read
    have hB' : MemL rd [(fp + fs fn_idx% «da_verify_blob», regionCells syms z i)] := by simpa [bufL, bases] using hB
    intro p hp
    match outs with
    | [] => simp [kidsAt, Kid.lins] at hp
    | [o] =>
      simp only [kidsAt, blobKids, Kid.lins, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact hB' _ List.mem_cons_self
      · exact hLin _ hp
    | o :: o2 :: os =>
      simp only [kidsAt, blobKids, Kid.lins, List.flatMap_cons, List.mem_append, List.mem_cons] at hp
      rcases hp with (rfl | hp) | (rfl | hp) | hp
      · exact hB' _ List.mem_cons_self
      · exact hLin _ hp
      · exact hB' _ List.mem_cons_self
      · simp at hp
      · cases os <;> simp at hp
  · -- the valuation
    set bb := fp + fs fn_idx% «da_verify_blob»
    have hB' : ReadsAt rd (gen ^ bb) (regionCells syms z i) :=
      reads_of_memL (L := [(bb, regionCells syms z i)]) (by simpa [bufL, bases] using hB) List.mem_cons_self
    match outs, hlen with
    | [o1, o2], _ =>
    have h2 : o2.1 = digestCells (blobLeaf r syms i) := (show OutsOk [_, _] [o1, o2] from ho).2.1 rfl |>.1
    have h1 : o1.1 = [] := (show OutsOk [_, _] [o1, o2] from ho).1 rfl |>.1
    have l512 : LoadHolds rd (gen ^ bb) 512 (word 0 0) := loadHolds_of_reads hB'
      (by rw [length_regionCells]; norm_num) (by
        rw [word_zero, show (512 : ℕ) = 512 + 0 from rfl, regionCells_sum (by norm_num), runSum_zero])
    have l640 : LoadHolds rd (gen ^ bb) 640 (word 0 0) := loadHolds_of_reads hB'
      (by rw [length_regionCells]; norm_num) (by
        rw [word_zero, show (640 : ℕ) = 512 + 128 from rfl, regionCells_sum le_rfl, runSum_full hdot])
    refine ⟨Val.ofArgs [gen ^ bw, gen ^ bb, word 0 0, word 1 0, word 0 0, word 0 0,
      (digestHalves (blobLeaf r syms i)).1, (digestHalves (blobLeaf r syms i)).2,
      (digestHalves (blobLeaf r syms i)).1, (digestHalves (blobLeaf r syms i)).2],
      by rw [blob_params]; rfl, fun s hs => ?_, ?_, rfl, ?_, ?_, fun p hp => ?_, trivial⟩
    · simp only [blobPre, blobBody, List.dropLast, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact True.intro
    · rw [blob_body]
      refine holdsList_straight _ _ _ _ (fun s hs => ?_) (by simp [digestCells, ofArgs_n])
      simp only [blobPre, blobBody, List.dropLast, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp only [SHolds, Atom.Holds, ofArgs_n, List.getD_cons_succ, List.getD_cons_zero]
      exacts [l512, l640, by rw [word_zero, add_zero]]
    · rw [blob_allocs]
      simp [ofArgs_n, bases, gen_pow_eq_ofK]
    · rw [blob_flatCalls]
      simp only [List.map_cons, List.map_nil, Main.mkCall, kidsAt, blobKids, CallsMatch, ofArgs_n,
        List.getD_cons_succ, List.getD_cons_zero, h1, h2, digestCells, word_one]
      exact ⟨trivial, trivial, fun _ => ⟨trivial, trivial⟩, trivial, trivial, fun _ => ⟨trivial, trivial⟩,
        trivial⟩
    · rw [blob_loads] at hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      have hr : ∀ j, j < 641 → RegionL (bufL bb [641] [regionCells syms z i]) (bb + j) := fun j hj =>
        regionL_of_mem (xs := regionCells syms z i) (by simp [bufL, bases]) (by rw [length_regionCells]; exact hj)
      rcases hp with rfl | rfl
      · exact ⟨bb + 512, by simp only [ofArgs_n, List.getD_cons_succ, List.getD_cons_zero]; rw [limb0_gen_pow_mul],
          Or.inr (Or.inl (hr _ (by norm_num)))⟩
      · exact ⟨bb + 640, by simp only [ofArgs_n, List.getD_cons_succ, List.getD_cons_zero]; rw [limb0_gen_pow_mul],
          Or.inr (Or.inl (hr _ (by norm_num)))⟩
  · simp only [List.sum_cons, List.sum_nil]
    omega

/-- **The blob's tree over its region**, by trees of any predicate `Tl` they meet: complete within its static bound,
on its region. -/
theorem blobTree_completeAtB {SB : FnId → ℕ}
    (hdl : TotalLe coreProgram fs fn_idx% «da_levels__L128_L7» (fun _ => SB fn_idx% «da_levels__L128_L7»))
    {r i : ℕ} (hi : i < r) {syms : ℕ → ℕ → List E} {z : E} (bb : ℕ) :
    CompleteAtDTB fs cert 16 fn_idx% «da_levels__L128_L7» [(bb, regionCells syms z i)] [gen ^ bb]
      (Returns (digestCells (blobLeaf r syms i))) (fun _ => True) (SB fn_idx% «da_levels__L128_L7») := by
  have hlen := length_blobLeaves syms i
  have hroot : cellRoot 7 (blobLeaves syms i) = digestHalves (blobLeaf r syms i) := by
    rw [blobLeaf, ite_pos' hi, blobLeaves, ← cellRoot_mRoot]
    rfl
  refine pureB_static daPure (List.mem_append_left _ (List.mem_append_right _ (by decide)))
    (fun rd hfr hm => ?_) hdl
  have hregR := reads_of_memL hm List.mem_cons_self
  rw [regionCells, List.append_assoc, readsAt_append] at hregR
  have hc := da_levels_complete 7 (Or.inr rfl) rd hfr _ (blobLeaves syms i) (by rw [hlen]; norm_num)
    (treeMem_of_reads (by rw [hlen]; norm_num) hregR.1)
  rw [hroot] at hc
  exact hc

/-- **`da_verify_blob` is complete, placed, by a tree of its honest shape, within its frame, its region and its
callees' static bounds**: blob `i < r` of cells `syms i` orthogonal to the dual codeword of `z`, the weights at
`g^bw`; it returns the blob's root. -/
theorem blob_completeAtB {SB : FnId → ℕ}
    {SK : FnId → ℕ} (hcl : TotalLeOn coreProgram fs fn_idx% «da_verify_blob_loop0» (fun a => a.getD 0 0 = 1)
      (fun _ => cellB fs SK))
    (hdl : TotalLe coreProgram fs fn_idx% «da_levels__L128_L7» (fun _ => SB fn_idx% «da_levels__L128_L7»))
    {r i : ℕ} (hi : i < r) {syms : ℕ → ℕ → List E} (hsl : ∀ k, (syms i k).length = 128) {z : E}
    (hdot : ∑ h ∈ Finset.range 128, ∑ e ∈ Finset.range 128,
      dualAt z (128 * h + e) * (syms i h).getD e 0 = 0) {bw : ℕ} {q : ℕ → ℕ} {Lin : Layout}
    (hWm : (bw, wtsCells q) ∈ Lin) (hCm : ∀ k < 128, (q k, colRun z k) ∈ Lin) :
    CompleteAtDTB fs cert 16 fn_idx% «da_verify_blob» Lin [gen ^ bw]
      (Returns (digestCells (blobLeaf r syms i))) (blobNH fs SB SK syms i)
      (fs fn_idx% «da_verify_blob» + 641 + (cellB fs SK + SB fn_idx% «da_levels__L128_L7»)) :=
  blob_completeAtBT fs cert hdot
    (fun _ => cellL_completeAtTB hcl hsl List.mem_cons_self (List.mem_cons_of_mem _ hWm)
      (fun k hk => List.mem_cons_of_mem _ (hCm k hk)))
    (blobTree_completeAtB fs cert hdl hi)

end
end LeanVM.Guest.B1.Da

namespace LeanVM.Guest.B1.Da

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.Value.Keccak LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (gen eOfNat)
open LeanVM.Guest.B1.Fwd LeanVM.Guest.B1.Digest
open LeanVM.Guest.B1 (CompleteAtDTB Kid KidD kidsAt outsL KidsDepBP OutsOk RegionsOk CallsMatch
  Returns completeAt_flatDepRet flatCalls namedP)
open LeanVM.Guest.Budget (NodeHonest)
open LeanVM.Guest.B1.Main (Layout MemL RegionL iterK)

@[expose] public section

/-- **`da_verify`'s block, its shape** (kernel evaluation). -/
noncomputable def dvCOk : Bool :=
  dvP.all Core.Stmt.flat && dvP.all B1.notIteB && decide (dvP.filterMap Stmt.addrS = []) &&
  decide (dvP.filterMap Stmt.allocSz = [(.n (val% «da_verify» "roots"), .inr (.n (val% «da_verify» "roots~0")))]) && decide (dvP.filterMap Stmt.loadS = [(.n (val% «da_verify» "s10#0"), 0)])

theorem dv_cok : dvCOk = true := by decide +kernel

/-- The dual codeword's buffers' bases, read off `da_vector`'s result. -/
noncomputable def dvVb (z : E) (pv : List (List E × Layout)) : ℕ × ℕ × ℕ × ℕ :=
  outB (fun (q : ℕ × ℕ × ℕ × ℕ) rets Lo => rets = [gen ^ q.1, gen ^ (q.2.1 + 2 ^ 7), gen ^ q.2.2.1,
    gen ^ q.2.2.2] ∧ (q.1, zsCells z) ∈ Lo ∧ (q.2.1, topRun z) ∈ Lo ∧
    (q.2.2.1, facCells (zsVal z) 6 7) ∈ Lo ∧ (q.2.2.2, offCells (zsVal z)) ∈ Lo) (pv.getD 1 ([], []))

theorem dvVb_spec {z : E} {pv : List (List E × Layout)} (h : vecOut z (pv.getD 1 ([], [])).1 (pv.getD 1 ([], [])).2) :
    (pv.getD 1 ([], [])).1 = [gen ^ (dvVb z pv).1, gen ^ ((dvVb z pv).2.1 + 2 ^ 7),
      gen ^ (dvVb z pv).2.2.1, gen ^ (dvVb z pv).2.2.2] ∧
    ((dvVb z pv).1, zsCells z) ∈ (pv.getD 1 ([], [])).2 ∧ ((dvVb z pv).2.1, topRun z) ∈ (pv.getD 1 ([], [])).2 ∧
    ((dvVb z pv).2.2.1, facCells (zsVal z) 6 7) ∈ (pv.getD 1 ([], [])).2 ∧
    ((dvVb z pv).2.2.2, offCells (zsVal z)) ∈ (pv.getD 1 ([], [])).2 := by
  obtain ⟨bz, bt, bc, bo, h1, h2, h3, h4, h5⟩ := h
  exact outB_spec (P := fun (q : ℕ × ℕ × ℕ × ℕ) rets Lo => rets = [gen ^ q.1, gen ^ (q.2.1 + 2 ^ 7),
    gen ^ q.2.2.1, gen ^ q.2.2.2] ∧ (q.1, zsCells z) ∈ Lo ∧ (q.2.1, topRun z) ∈ Lo ∧
    (q.2.2.1, facCells (zsVal z) 6 7) ∈ Lo ∧ (q.2.2.2, offCells (zsVal z)) ∈ Lo)
    ⟨(bz, bt, bc, bo), h1, h2, h3, h4, h5⟩

/-- The weights' base and their columns' expansions' bases, read off `da_weights`' result. -/
noncomputable def dvW (z : E) (pv : List (List E × Layout)) : ℕ × (ℕ → ℕ) :=
  outB (fun (q : ℕ × (ℕ → ℕ)) rets Lo => rets = [gen ^ q.1] ∧ (q.1, wtsCells q.2) ∈ Lo ∧
    ∀ h < 128, (q.2 h, colRun z h) ∈ Lo) (pv.getD 2 ([], []))

theorem dvW_spec {z : E} {pv : List (List E × Layout)} (h : wOut z (pv.getD 2 ([], [])).1 (pv.getD 2 ([], [])).2) :
    (pv.getD 2 ([], [])).1 = [gen ^ (dvW z pv).1] ∧ ((dvW z pv).1, wtsCells (dvW z pv).2) ∈ (pv.getD 2 ([], [])).2 ∧
      ∀ h < 128, ((dvW z pv).2 h, colRun z h) ∈ (pv.getD 2 ([], [])).2 := by
  obtain ⟨b, q, h1, h2, h3⟩ := h
  exact outB_spec (P := fun (q : ℕ × (ℕ → ℕ)) rets Lo => rets = [gen ^ q.1] ∧ (q.1, wtsCells q.2) ∈ Lo ∧
    ∀ h < 128, (q.2 h, colRun z h) ∈ Lo) ⟨(b, q), h1, h2, h3⟩

/-- The blob loop's layout: the weights, the roots' tree at `bb`. -/
def dvBlobLin (z : E) (bw : ℕ) (q : ℕ → ℕ) (bb : ℕ) (roots : List E) : Layout :=
  (bw, wtsCells q) :: ((List.range 128).map fun h => (q h, colRun z h)) ++ [(bb, roots)]

/-- `da_verify`'s callees, on its roots' tree at `bb`. -/
noncomputable def dvKids (r L : ℕ) (syms : ℕ → ℕ → List E) (z : E) (bb : ℕ) : List KidD :=
  [fun _ => ⟨fn_idx% «da_padding», true, [gen ^ r], [], Returns [gen ^ (2 ^ L - r)]⟩,
    fun _ => ⟨fn_idx% «da_vector», true, [z], [], vecOut z⟩,
    fun pv => ⟨fn_idx% «da_weights», true, [gen ^ ((dvVb z pv).2.1 + 2 ^ 7), gen ^ (dvVb z pv).2.2.1,
      gen ^ (dvVb z pv).1, gen ^ (dvVb z pv).2.2.2],
      wsLin z (dvVb z pv).1 (dvVb z pv).2.1 (dvVb z pv).2.2.1 (dvVb z pv).2.2.2, wOut z⟩,
    fun pv => ⟨fn_idx% «da_verify_loop0», true, [1, gen ^ r, gen ^ (dvW z pv).1, gen ^ bb],
      dvBlobLin z (dvW z pv).1 (dvW z pv).2 bb (rootsCells r L syms), Returns []⟩,
    fun _ => ⟨fn_idx% «da_pad», true, [gen ^ bb, gen ^ r, gen ^ (2 ^ L - r)], [(bb, rootsCells r L syms)],
      Returns []⟩,
    fun _ => ⟨daLevelsName L, true, [gen ^ bb], [(bb, rootsCells r L syms)],
      Returns (digestCells (daTree r L syms))⟩]

/-- The cells `da_verify`'s last `KECCAK` returns: the digest of the tree's root's cells, the count's
word and a zero. -/
def dvRoot (r : ℕ) (c0 c1 : E) : E × E := digestHalves (keccak256 (cellsBytes [c0, c1, word r 0, 0]))

/-- `da_verify`'s valuation, its count table at `g^tb`, its `KECCAK`'s outputs `dvRoot`. -/
def dvVals (r L : ℕ) (z : E) (q : ℕ × ℕ × ℕ × ℕ) (bw bb : ℕ) (c0 c1 : E) (tb : ℕ) : List E :=
  [gen ^ tb, gen ^ r, gen ^ (2 ^ L - r), z, gen ^ q.1, gen ^ (q.2.1 + 2 ^ 7), gen ^ q.2.2.1, gen ^ q.2.2.2,
    gen ^ bw, word 325 0, gen ^ bb, word 1 0, word 1 0 + gen ^ r, word 1 0, c0, c1, gen ^ tb * gen ^ r,
    word r 0, word 1 0, word 0 0, word 0 0, word 9223372036854775808 0,
    (dvRoot r c0 c1).1, (dvRoot r c0 c1).2, (dvRoot r c0 c1).1, (dvRoot r c0 c1).2, z]

/-- **The honest valuation's pair hash writes the digest** of the tree's root, the count's word and the zero. -/
theorem dvVals_pair (r L : ℕ) (z : E) (q : ℕ × ℕ × ℕ × ℕ) (bw bb : ℕ) (c0 c1 : E) (tb : ℕ) :
    HashesPair (Val.ofArgs (dvVals r L z q bw bb c0 c1 tb) (.n (val% «da_verify» "s8#0")))
      (Val.ofArgs (dvVals r L z q bw bb c0 c1 tb) (.n (val% «da_verify» "s8#1")))
      (Val.ofArgs (dvVals r L z q bw bb c0 c1 tb) (.n (val% «da_verify» "s10#1")))
      (Val.ofArgs (dvVals r L z q bw bb c0 c1 tb) (.n (val% «da_verify» "s10#2[1]")))
      (Val.ofArgs (dvVals r L z q bw bb c0 c1 tb) (.n (val% «da_verify» "commitment[0]")))
      (Val.ofArgs (dvVals r L z q bw bb c0 c1 tb) (.n (val% «da_verify» "commitment[1]"))) := by
  show HashesPair c0 c1 (word r 0) (word 0 0) (dvRoot r c0 c1).1 (dvRoot r c0 c1).2
  rfl

/-- **`da_verify`'s honest valuation exposing its challenge `z`**, its pair hash writing the digest of its message
words. -/
def dvQz (r L : ℕ) (z : E) (σ : Val) : Prop :=
  (dvQ r L σ ∧ σ (.n (val% «da_verify» "z")) = z) ∧
    HashesPair (σ (.n (val% «da_verify» "s8#0"))) (σ (.n (val% «da_verify» "s8#1")))
      (σ (.n (val% «da_verify» "s10#1"))) (σ (.n (val% «da_verify» "s10#2[1]"))) (σ (.n (val% «da_verify» "commitment[0]")))
      (σ (.n (val% «da_verify» "commitment[1]")))

/-- The predicates on `da_verify`'s callees' trees, its blob loop by a tree of `Tb`. -/
def dvTsC (r L : ℕ) (Tb : Tree → Prop) : List (Tree → Prop) :=
  [fun _ => True, fun _ => True, fun _ => True, Tb, padNH (2 ^ L - r), fun _ => True]

/-- **`da_verify`'s honest shape**, its challenge `z`, its blob loop by a tree of `Tb`. -/
def dvNHzC (r L : ℕ) (z : E) (Tb : Tree → Prop) : Tree → Prop :=
  NodeHonest coreProgram fn_idx% «da_verify» (dvQz r L z) (flatCalls dvP) (fun _ => dvSizes r L) (dvTsC r L Tb)

theorem dvNH_of_zC {r L : ℕ} {z : E} {Tb : Tree → Prop} {t : Tree} (h : dvNHzC r L z Tb t) : dvNH r L t :=
  let ⟨σ, ks, e, hQ, hw, hl, hk⟩ := h
  nodeHonest_mono (Ts := dvTsC r L Tb) ⟨σ, ks, e, hQ.1.1, hw, hl, hk⟩
    (.cons (fun _ h => h) (.cons (fun _ h => h) (.cons (fun _ h => h) (.cons (fun _ _ => trivial)
      (.cons (fun _ h => h) (.cons (fun _ h => h) .nil))))))

/-- **`da_verify`'s statements hold** on its valuation, on a free reader, the count table read. -/
theorem dv_sholds {rd : Reader} (hfr : rd.free = true) (r L : ℕ) (z : E) (q : ℕ × ℕ × ℕ × ℕ) (bw bb : ℕ)
    (c0 c1 : E) (tb : ℕ) (hload : LoadHolds rd (gen ^ tb * gen ^ r) 0 (word r 0)) :
    ∀ st ∈ dvP, SHolds (fun _ _ _ => True) rd (Val.ofArgs (dvVals r L z q bw bb c0 c1 tb)) st := by
  intro st hs
  simp only [dvP, core_eq% «da_verify», core_eq% «da_verify» body, List.dropLast_cons_cons,
      List.dropLast_singleton, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [SHolds, Atom.Holds, ofArgs_n, dvVals, List.getD_cons_succ, List.getD_cons_zero]
  all_goals first
    | exact hload
    | exact ⟨rfl, by decide, Or.inl hfr⟩
    | exact ⟨by rw [word_one]; exact one_add_gen_isInK _, fun _ => True.intro⟩

/-- `da_verify` dispatches nothing. -/
theorem dv_dispOk (r L : ℕ) (z : E) (q : ℕ × ℕ × ℕ × ℕ) (bw bb : ℕ) (c0 c1 : E) (tb : ℕ) :
    ∀ st ∈ dvP, B1.DispOk (Val.ofArgs (dvVals r L z q bw bb c0 c1 tb)) st := by
  intro st hs
  simp only [dvP, core_eq% «da_verify», core_eq% «da_verify» body, List.dropLast_cons_cons,
      List.dropLast_singleton, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact True.intro

theorem kidsAt_lins : ∀ (ks : List KidD) (prev outs : List (List E × Layout)) (q : ℕ × List E),
    q ∈ B1.Kid.lins (kidsAt ks prev outs) →
      ∃ j, ∃ hj : j < ks.length, ∃ _ : j < outs.length, q ∈ (ks[j] (prev ++ outs.take j)).Lin
  | k :: ks, prev, o :: os, q, hq => by
    simp only [kidsAt, B1.Kid.lins, List.flatMap_cons, List.mem_append] at hq
    rcases hq with hq | hq
    · exact ⟨0, by simp, by simp, by simpa using hq⟩
    · obtain ⟨j, hj, ho, hq⟩ := kidsAt_lins ks (prev ++ [o]) os q hq
      exact ⟨j + 1, by simpa using hj, by simpa using ho, by simpa [List.take_succ_cons] using hq⟩
  | [], _, _, _, hq => by simp [kidsAt, B1.Kid.lins] at hq
  | _ :: _, _, [], _, hq => by simp [kidsAt, B1.Kid.lins] at hq

theorem kidsAt_outsOk : ∀ (ks : List KidD) (prev outs : List (List E × Layout)),
    OutsOk (kidsAt ks prev outs) outs → ∀ j (hj : j < ks.length) (ho : j < outs.length),
      (ks[j] (prev ++ outs.take j)).taken = true →
        (ks[j] (prev ++ outs.take j)).Out outs[j].1 outs[j].2
  | k :: ks, prev, o :: os, ⟨h, hs⟩, j, hj, ho, ht => by
    cases j with
    | zero => simpa using h (by simpa using ht)
    | succ j =>
      have := kidsAt_outsOk ks (prev ++ [o]) os hs j (by simpa using hj) (by simpa using ho)
        (by simpa [List.take_succ_cons] using ht)
      simpa [List.take_succ_cons] using this
  | [], _, _, _, _, hj, _, _ => absurd hj (by simp)
  | _ :: _, _, [], _, _, _, ho, _ => absurd ho (by simp)

theorem kidsAt_outsL : ∀ (ks : List KidD) (prev outs : List (List E × Layout)) (j : ℕ)
    (hj : j < ks.length) (ho : j < outs.length), (ks[j] (prev ++ outs.take j)).taken = true →
      ∀ q ∈ outs[j].2, q ∈ outsL (kidsAt ks prev outs) outs
  | k :: ks, prev, o :: os, j, hj, ho, ht, q, hq => by
    simp only [kidsAt, outsL, List.mem_append]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero, List.take_zero, List.append_nil] at ht hq
      exact Or.inl (by rw [ite_pos' ht]; exact hq)
    | succ j =>
      exact Or.inr (kidsAt_outsL ks (prev ++ [o]) os j (by simpa using hj) (by simpa using ho)
        (by simpa [List.take_succ_cons] using ht) q (by simpa using hq))
  | [], _, _, _, hj, _, _, _, _ => absurd hj (by simp)
  | _ :: _, _, [], _, _, ho, _, _, _ => absurd ho (by simp)

variable (fs : FnId → ℕ) (cert : FnId → V → ℕ)

/-- The predicates on `da_verify`'s callees' trees, its blob loop by a tree of `Tb`, its tree over the roots by one
of `Tl`. -/
def dvTsCT (r L : ℕ) (Tb Tl : Tree → Prop) : List (Tree → Prop) :=
  [fun _ => True, fun _ => True, fun _ => True, Tb, padNH (2 ^ L - r), Tl]

/-- **`da_verify` is complete, placed, by a tree of its honest shape exposing the hinted words, within `dvB`**, on
`r` blobs of cells `syms` orthogonal to the dual codeword of `z`, padded to `2^L = LeanDa.maxRows`, its count table at
`g^tb` in the layout `Lin` it reads; its blobs complete by trees of `Tb`, its tree over the roots by trees of
`Tl`. -/
theorem dv_completeAtB_zT (hrf : Lift.RunsFit fs cert) {SB SK : FnId → ℕ} (hS : DvStaticB fs SB SK)
    {r L : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ LeanDa.maxRows) (hL : 2 ^ L = LeanDa.maxRows)
    {syms : ℕ → ℕ → List E} {z : E}
    {Lin : Layout} {tb : ℕ} (hbt : ∀ rd, MemL rd Lin → CountWords rd (gen ^ tb))
    (hbr : ∀ v ≤ LeanDa.maxRows, RegionL Lin (tb + v)) {Tb : ℕ → Tree → Prop} {Tl : Tree → Prop}
    (hblob : ∀ i < r, ∀ {bw : ℕ} {q : ℕ → ℕ} {Lin' : Layout}, (bw, wtsCells q) ∈ Lin' →
      (∀ k < 128, (q k, colRun z k) ∈ Lin') → CompleteAtDTB fs cert 16 fn_idx% «da_verify_blob» Lin' [gen ^ bw]
        (Returns (digestCells (blobLeaf r syms i))) (Tb i)
        (fs fn_idx% «da_verify_blob» + 641 + (cellB fs SK + SB fn_idx% «da_levels__L128_L7»)))
    (hl : ∀ bb, CompleteAtDTB fs cert 16 (daLevelsName L) [(bb, rootsCells r L syms)] [gen ^ bb]
      (Returns (digestCells (daTree r L syms))) Tl (SB (daLevelsName L))) :
    CompleteAtDTB fs cert 16 fn_idx% «da_verify» Lin [gen ^ tb]
      (Returns (digestCells (daRoot r L syms) ++ [z]))
      (NodeHonest coreProgram fn_idx% «da_verify» (dvQz r L z) (flatCalls dvP) (fun _ => dvSizes r L)
        (namedP fs [fn_idx% «da_padding», fn_idx% «da_vector», fn_idx% «da_weights», fn_idx% «da_verify_loop0»,
          fn_idx% «da_pad», daLevelsName L] (dvKBs fs SB SK r L) (dvTsCT r L (blobLFrom r Tb r 0) Tl)))
      (dvB fs SB SK r L) := by
  -- the shape
  -- `LeanDa.maxRows` is the guest's `DA_MAX_ROWS`, by definition.
  have hr' : r ≤ guest_const% DA_MAX_ROWS := hr
  have hN : 2 ^ L = guest_const% DA_MAX_ROWS := hL.trans maxRows_eq
  have hrL : r ≤ 2 ^ L := by omega
  have hLm : L = guest_const% DA_LOG_MAX_ROWS :=
    Nat.pow_right_injective le_rfl (hN.trans (by norm_num))
  have hL10 : L ≤ 10 := by rw [hLm]; norm_num
  have hcok := dv_cok
  unfold dvCOk at hcok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcok
  obtain ⟨⟨⟨⟨hflat, hni⟩, haddr⟩, halloc⟩, hloads⟩ := hcok
  have hb : Fn.body fn% «da_verify» = dvP ⧺ [.ret [.n (val% «da_verify» "s11#0"), .n (val% «da_verify» "s11#0[1]"), .n (val% «da_verify» "s11#0[2]")]] := rfl
  have hbufL : ∀ bb, bufL bb (dvSizes r L) [rootsCells r L syms] = [(bb, rootsCells r L syms)] :=
    fun bb => by simp [bufL, bases, dvSizes]
  refine ((completeAt_flatDepRet (fs := fs) (cert := cert) find_da_verify
    (by rw [Program.loop_of_find? find_da_verify]; decide +kernel) 16 Lin [gen ^ tb]
    (fun _ _ => digestCells (daRoot r L syms) ++ [z]) _ hb hflat haddr hni (dvSizes r L)
    (fun _ => [rootsCells r L syms]) (fun _ => by simp [dvSizes, length_rootsCells])
    (fun fp => dvKids r L syms z (fp + fs fn_idx% «da_verify»))
    [fn_idx% «da_padding», fn_idx% «da_vector», fn_idx% «da_weights», fn_idx% «da_verify_loop0», fn_idx% «da_pad», daLevelsName L]
    (dvKBs fs SB SK r L) (dvTsCT r L (blobLFrom r Tb r 0) Tl) (dvQz r L z)
    (fun _ => .cons (fun _ => rfl) (.cons (fun _ => rfl) (.cons (fun _ => rfl) (.cons (fun _ => rfl)
      (.cons (fun _ => rfl) (.cons (fun _ => rfl) .nil))))))
    (fun fp => ?_) (fun _ _ _ _ => rfl) (fun fp outs ho => ?_) (fun fp outs ho rd _ hB hLin hO => ?_)
    (fun fp outs hlen ho rd hlow _ hLin _ => ?_)).mono ?_ (fun _ h => h))
  · -- the callees, within their bounds
    set bb := fp + fs fn_idx% «da_verify»
    refine ⟨fun pv => ⟨fun _ => ?_, fun h => absurd h (by simp)⟩,
      fun pv => ⟨fun _ => ?_, fun h => absurd h (by simp)⟩,
      fun pv => ⟨fun _ => ?_, fun h => absurd h (by simp)⟩,
      fun pv => ⟨fun _ => ?_, fun h => absurd h (by simp)⟩,
      fun pv => ⟨fun _ => ?_, fun h => absurd h (by simp)⟩,
      fun pv => ⟨fun _ => ?_, fun h => absurd h (by simp)⟩, trivial⟩
    · have := padding_completeAtB fs cert hr1 hr
      rwa [← hL] at this
    · refine (vec_completeAtB fs cert hrf hS.off [] z).mono ?_ fun _ h => h
      have := hS.vec
      simp only [vecB, vecBs, offKB, List.sum_cons, List.sum_nil] at this ⊢
      omega
    · exact ((ws_completeAtB (fs := fs) (cert := cert) hrf z _ _ _ _).toDTB).mono hS.ws fun _ h => h
    · exact blobL_completeAtTB fs cert hr1 hrL hL10 (List.mem_append_right _ (List.mem_singleton_self _))
        (fun i hi => hblob i hi (List.mem_append_left _ List.mem_cons_self)
          (fun k hk => List.mem_append_left _ (List.mem_cons_of_mem _
            (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)))) hS.blob (hS.tk _)
    · exact pad_completeAtB fs cert hS.pad hS.tk hrL hL10
    · exact hl _
  · -- the callees' regions
    set bb := fp + fs fn_idx% «da_verify»
    have hown : ∀ i, RegionL [(bb, rootsCells r L syms)] i →
        RegionL (bufL bb (dvSizes r L) [rootsCells r L syms]) i := fun i hi => by rw [hbufL]; exact hi
    match outs, ho with
    | [], _ => trivial
    | o1 :: os, ho =>
    refine ⟨fun _ i hi => by obtain ⟨q, hq, -⟩ := hi; simp at hq, ?_⟩
    match os, ho with
    | [], _ => trivial
    | o2 :: os, ho =>
    obtain ⟨-, h2, h3o⟩ := ho
    have hv := dvVb_spec (z := z) (pv := [o1, o2]) (h2 rfl)
    simp only [List.getD_cons_succ, List.getD_cons_zero] at hv
    refine ⟨fun _ i hi => by obtain ⟨q, hq, -⟩ := hi; simp at hq, ?_⟩
    match os, h3o with
    | [], _ => trivial
    | o3 :: os, h3o =>
    refine ⟨fun _ i hi => ?_, ?_⟩
    · obtain ⟨q, hq, h1, h2⟩ := hi
      simp only [List.nil_append, wsLin, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr ⟨rfl, _, hv.2.1, h1, h2⟩)
      · exact Or.inr (Or.inr ⟨rfl, _, hv.2.2.1, h1, h2⟩)
      · exact Or.inr (Or.inr ⟨rfl, _, hv.2.2.2.1, h1, h2⟩)
      · exact Or.inr (Or.inr ⟨rfl, _, hv.2.2.2.2, h1, h2⟩)
    match os, h3o with
    | [], _ => trivial
    | o4 :: os, h3o =>
    have hw := dvW_spec (z := z) (pv := [o1, o2, o3]) (h3o.1 rfl)
    simp only [List.getD_cons_succ, List.getD_cons_zero] at hw
    refine ⟨fun _ i hi => ?_, ?_⟩
    · obtain ⟨q, hq, h1, h2⟩ := hi
      simp only [List.nil_append, List.cons_append, dvBlobLin, List.mem_cons, List.mem_append,
        List.mem_map, List.mem_range, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | ⟨k, hk, rfl⟩ | rfl
      · exact Or.inr (Or.inr ⟨rfl, _, hw.2.1, h1, h2⟩)
      · exact Or.inr (Or.inr ⟨rfl, _, hw.2.2 k hk, h1, h2⟩)
      · exact Or.inl (Or.inr (hown i ⟨_, List.mem_cons_self, h1, h2⟩))
    match os with
    | [] => trivial
    | o5 :: os =>
    refine ⟨fun _ i hi => Or.inl (Or.inr (hown i hi)), ?_⟩
    match os with
    | [] => trivial
    | o6 :: os =>
    exact ⟨fun _ i hi => Or.inl (Or.inr (hown i hi)), by cases os <;> trivial⟩
  · -- what the callees read
    set bb := fp + fs fn_idx% «da_verify»
    rw [hbufL] at hB
    intro q hq
    obtain ⟨j, hj, hjo, hq⟩ := kidsAt_lins _ [] outs q hq
    simp only [dvKids, List.length_cons, List.length_nil] at hj
    interval_cases j
    · simp [dvKids] at hq
    · simp [dvKids] at hq
    · have h2 : vecOut z outs[1].1 outs[1].2 :=
        kidsAt_outsOk _ [] outs ho 1 (by simp [dvKids]) (by omega) rfl
      have hg : (outs.take 2).getD 1 ([], []) = outs[1] := by
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_take]
      have hv := dvVb_spec (z := z) (pv := outs.take 2) (by rw [hg]; exact h2)
      rw [hg] at hv
      have hO1 : ∀ q ∈ outs[1].2, q ∈ outsL (kidsAt (dvKids r L syms z bb) [] outs) outs :=
        kidsAt_outsL _ [] outs 1 (by simp [dvKids]) (by omega) rfl
      simp only [dvKids, List.getElem_cons_succ, List.getElem_cons_zero, List.nil_append, wsLin,
        List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact hO _ (hO1 _ hv.2.1)
      · exact hO _ (hO1 _ hv.2.2.1)
      · exact hO _ (hO1 _ hv.2.2.2.1)
      · exact hO _ (hO1 _ hv.2.2.2.2)
    · have h3 : wOut z outs[2].1 outs[2].2 :=
        kidsAt_outsOk _ [] outs ho 2 (by simp [dvKids]) (by omega) rfl
      have hg : (outs.take 3).getD 2 ([], []) = outs[2] := by
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_take]
      have hw := dvW_spec (z := z) (pv := outs.take 3) (by rw [hg]; exact h3)
      rw [hg] at hw
      have hO2 : ∀ q ∈ outs[2].2, q ∈ outsL (kidsAt (dvKids r L syms z bb) [] outs) outs :=
        kidsAt_outsL _ [] outs 2 (by simp [dvKids]) (by omega) rfl
      simp only [dvKids, List.getElem_cons_succ, List.getElem_cons_zero, List.nil_append, dvBlobLin,
        List.mem_cons, List.mem_append, List.mem_map, List.mem_range, List.not_mem_nil, or_false, or_assoc] at hq
      rcases hq with rfl | ⟨k, hk, rfl⟩ | rfl
      · exact hO _ (hO2 _ hw.2.1)
      · exact hO _ (hO2 _ (hw.2.2 k hk))
      · exact hB _ List.mem_cons_self
    · simp only [dvKids, List.getElem_cons_succ, List.getElem_cons_zero, List.mem_singleton] at hq
      subst hq; exact hB _ List.mem_cons_self
    · simp only [dvKids, List.getElem_cons_succ, List.getElem_cons_zero, List.mem_singleton] at hq
      subst hq; exact hB _ List.mem_cons_self
  · -- the valuation
    set bb := fp + fs fn_idx% «da_verify»
    match outs, hlen, ho with
    | [o1, o2, o3, o4, o5, o6], _, ho =>
    have h1 : o1.1 = [gen ^ (2 ^ L - r)] :=
      (kidsAt_outsOk _ [] _ ho 0 (by simp [dvKids]) (by simp) rfl).1
    have h2 : vecOut z o2.1 o2.2 := kidsAt_outsOk _ [] _ ho 1 (by simp [dvKids]) (by simp) rfl
    have h3 : wOut z o3.1 o3.2 := kidsAt_outsOk _ [] _ ho 2 (by simp [dvKids]) (by simp) rfl
    have h4 : o4.1 = [] := (kidsAt_outsOk _ [] _ ho 3 (by simp [dvKids]) (by simp) rfl).1
    have h5 : o5.1 = [] := (kidsAt_outsOk _ [] _ ho 4 (by simp [dvKids]) (by simp) rfl).1
    have h6 : o6.1 = digestCells (daTree r L syms) :=
      (kidsAt_outsOk _ [] _ ho 5 (by simp [dvKids]) (by simp) rfl).1
    have hv := dvVb_spec (z := z) (pv := [o1, o2]) (by simpa using h2)
    simp only [List.getD_cons_succ, List.getD_cons_zero] at hv
    have hw := dvW_spec (z := z) (pv := [o1, o2, o3]) (by simpa using h3)
    simp only [List.getD_cons_succ, List.getD_cons_zero] at hw
    obtain ⟨σ, hσ⟩ : ∃ σ : Val, σ = Val.ofArgs (dvVals r L z (dvVb z [o1, o2]) (dvW z [o1, o2, o3]).1 bb
        (digestHalves (daTree r L syms)).1 (digestHalves (daTree r L syms)).2 tb) := ⟨_, rfl⟩
    have hload : LoadHolds rd (gen ^ tb * gen ^ r) 0 (word r 0) := by
      rw [loadHolds_mul_gen_pow, Nat.add_zero]; exact hbt rd hLin r hr
    have hall := dv_sholds (rd := rd) hlow.free_eq r L z (dvVb z [o1, o2]) (dvW z [o1, o2, o3]).1 bb
      (digestHalves (daTree r L syms)).1 (digestHalves (daTree r L syms)).2 tb hload
    have hdisp := dv_dispOk r L z (dvVb z [o1, o2]) (dvW z [o1, o2, o3]).1 bb
      (digestHalves (daTree r L syms)).1 (digestHalves (daTree r L syms)).2 tb
    rw [← hσ] at hall hdisp
    -- the last `KECCAK`'s outputs: the root's cells
    have hkr : (σ (.n (val% «da_verify» "commitment[0]")), σ (.n (val% «da_verify» "commitment[1]"))) = digestHalves (daRoot r L syms) := by
      rw [hσ]
      simp only [ofArgs_n, dvVals, dvRoot, List.getD_cons_succ, List.getD_cons_zero]
      rw [daRoot_cells hr]
    have hne : (1 : E) + gen ^ r ≠ 0 := one_add_gen_pow_ne_zero (by omega) (by unfold ordG; omega)
    refine ⟨σ, by rw [hσ]; rfl, hdisp, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hb]
      refine holdsList_straight _ _ _ _ hall ?_
      simp only [Prod.ext_iff] at hkr
      simp [digestCells, ← hkr.1, ← hkr.2, hσ, ofArgs_n, dvVals]
    · rw [halloc]
      simp only [List.map_cons, List.map_nil, Sum.elim_inr, hσ, ofArgs_n, dvVals, dvSizes,
        List.getD_cons_succ, List.getD_cons_zero]
      rw [word_g128, logG_gen_pow (by norm_num), hN]
    · rw [halloc]
      simp [hσ, ofArgs_n, dvVals, bases, dvSizes, gen_pow_eq_ofK]
    · have hname : dlTop = daLevelsName L := by rw [hLm]; rfl
      simp only [flatCalls, dv_callsSF, dvCallsS, hname, List.map_cons, List.map_nil, Main.mkCall, kidsAt,
        dvKids, List.nil_append, List.cons_append]
      refine ⟨rfl, rfl, fun _ => ⟨?_, ?_⟩, rfl, rfl, fun _ => ⟨?_, ?_⟩, rfl, rfl, fun _ => ⟨?_, ?_⟩, rfl, ?_,
        fun _ => ⟨?_, ?_⟩, rfl, rfl, fun _ => ⟨?_, ?_⟩, rfl, rfl, fun _ => ⟨?_, ?_⟩, trivial⟩
      all_goals simp [hσ, ofArgs_n, dvVals, h1, hv.1, hw.1, h4, h5, h6, word_one, hne, digestCells]
    · rw [hloads]
      intro q hq
      simp only [List.mem_singleton] at hq
      subst hq
      refine ⟨tb + r, ?_, Or.inl (hbr r hr)⟩
      rw [show σ (.n (val% «da_verify» "s10#0")) = gen ^ (tb + r) by rw [hσ, pow_add]; rfl, limb0_gen_pow_mul, Nat.add_zero]
    · exact ⟨⟨⟨by rw [hσ]; rfl, by rw [hσ]; rfl, by rw [hσ]; show word 1 0 + _ = _; rw [word_one],
        by rw [hσ]; exact word_one⟩, by rw [hσ]; rfl⟩, by rw [hσ]; exact dvVals_pair ..⟩
  · simp only [dvB, dvKB, dvKBs, List.sum_cons, List.sum_nil]
    omega

/-- **The tree over the roots**, by trees of any predicate it meets: complete within its static bound, on the roots'
tree. -/
theorem dlRoots_completeAtB {SB SK : FnId → ℕ} (hS : DvStaticB fs SB SK) {r L : ℕ}
    (hL : 2 ^ L = LeanDa.maxRows) {syms : ℕ → ℕ → List E} (bb : ℕ) :
    CompleteAtDTB fs cert 16 (daLevelsName L) [(bb, rootsCells r L syms)] [gen ^ bb]
      (Returns (digestCells (daTree r L syms))) (fun _ => True) (SB (daLevelsName L)) := by
  have hN : 2 ^ L = guest_const% DA_MAX_ROWS := hL.trans maxRows_eq
  have hLm : L = guest_const% DA_LOG_MAX_ROWS :=
    Nat.pow_right_injective le_rfl (hN.trans (by norm_num))
  have hdl : TotalLe coreProgram fs (daLevelsName L) (fun _ => SB (daLevelsName L)) := by
    have := hS.dl; rwa [dlTop, ← hLm] at this
  exact pureB_static daPure (List.mem_append_left _ (List.mem_append_right _
    (by subst hLm; decide)))
    (fun rd hfr hm => dl_rel hfr hLm (reads_of_memL hm List.mem_cons_self)) hdl

/-- **`da_verify` is complete, placed, by a tree of its honest shape exposing the hinted words, within `dvB`**, on
`r` blobs of cells `syms` orthogonal to the dual codeword of `z`, padded to `2^L = LeanDa.maxRows`, its count table at
`g^tb` in the layout `Lin` it reads; its blobs by trees of their honest shape. -/
theorem dv_completeAtB_z (hrf : Lift.RunsFit fs cert) {SB SK : FnId → ℕ} (hS : DvStaticB fs SB SK)
    {r L : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ LeanDa.maxRows) (hL : 2 ^ L = LeanDa.maxRows)
    {syms : ℕ → ℕ → List E} (hsl : ∀ i j, (syms i j).length = 128)
    {z : E} (hdot : ∀ i < r, ∑ h ∈ Finset.range 128, ∑ e ∈ Finset.range 128,
      dualAt z (128 * h + e) * (syms i h).getD e 0 = 0)
    {Lin : Layout} {tb : ℕ} (hbt : ∀ rd, MemL rd Lin → CountWords rd (gen ^ tb))
    (hbr : ∀ v ≤ LeanDa.maxRows, RegionL Lin (tb + v)) :
    CompleteAtDTB fs cert 16 fn_idx% «da_verify» Lin [gen ^ tb]
      (Returns (digestCells (daRoot r L syms) ++ [z]))
      (dvNHzC r L z (blobLFrom r (fun i => blobNH fs SB SK syms i) r 0)) (dvB fs SB SK r L) :=
  (dv_completeAtB_zT fs cert hrf hS hr1 hr hL hbt hbr
    (fun i hi _ _ _ hW hC => blob_completeAtB fs cert hS.cell hS.dl7 hi (hsl i) (hdot i hi) hW hC)
    (dlRoots_completeAtB fs cert hS hL)).mono le_rfl fun _ ht => nodeHonest_mono ht (namedP_forall₂ _ _ _ rfl rfl)

end
end LeanVM.Guest.B1.Da
