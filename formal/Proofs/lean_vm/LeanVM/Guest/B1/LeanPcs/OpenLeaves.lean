/-
  LeanVM.Guest.B1.LeanPcs.OpenLeaves

  `lean_pcs_open`'s two helpers of leanVM, placed as leaves of its shape: `eq_prefix_chain` and
  `plus_one_run`.
-/

module

public import LeanVM.Guest.B1.LeanPcs.ShapePlaced
public import LeanVM.Guest.B1.LeanPcs.OpenBody
public import LeanVM.Guest.B1.Terminal.TermCompleteB
public import LeanVM.Guest.B1.Tables.Kids.Families
public import LeanVM.Guest.Budget.BoundedR
import LeanVM.Guest.B1.Eq.PlusOne
import LeanVM.Guest.B1.Fwd.PureIn
import LeanVM.Guest.B1.Common.NoWitMute
import LeanVM.Guest.Exact.Ok

/-!
# `lean_pcs_open`'s leaves of leanVM

`lean_pcs_open` calls two helpers leanVM's own verifier has: `plus_one_run`, on the closing point, by a
dispatch on the size, and `eq_prefix_chain`, four times, on the claim's point and the
out-of-domain point against the closing point. Both are pure and load their caller's words alone.

* **`eq_prefix_chain_placed`**: `PlacedAt` on a layout that holds the chain's cells, on words that
  hold the two runs it multiplies along;
* **`plus_one_run_placed`**: `PlacedAt` at the arm `n - LEAN_PCS_MIN_VARIABLES` of `lean_pcs_open`'s
  dispatch, on a layout that holds the `n` coordinates and each plus one.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.B1 LeanVM.Guest.Budget LeanVM.Guest.Count
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Guest.B1.VerifySub (ptr eqPrefixW eqChain_length eqc_kid_completeB)
open _root_.LeanPcs

public section

variable {cert : FnId → V → ℕ}

/-! ## The leaves' words -/

/-- The kids of an opening's shape have bounds, at every size. -/
theorem openKids_words {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) :
    ∃ v, Shp.evalL true wcertOf LeanVM.Guest.Deployed.fs
      [armShp leanPcsShapeArms (n - leanPcsMinVars) [], levelShp n 0,
        levelsShp n (levelCount n - 2) 1, finalShp n (levelCount n - 1),
        armShp leanPcsPlusOneArms (n - leanPcsMinVars) [], gluedsShp n (levelCount n - 1) 0,
        .leaf fn_idx% «eq_prefix_chain» [], .leaf fn_idx% «eq_prefix_chain» [],
        .leaf fn_idx% «eq_prefix_chain» [], .leaf fn_idx% «eq_prefix_chain» []] = some v := by
  have h := openingProofShp_words h16 h32
  rw [openingProofShp] at h
  obtain ⟨_, h, -⟩ := Shp.eval_node_some h
  obtain ⟨_, _, -, h, -⟩ := Shp.evalL_cons_some h
  obtain ⟨_, _, h, -, -⟩ := Shp.evalL_cons_some h
  rw [openShp] at h
  obtain ⟨v, h, -⟩ := Shp.eval_node_some h
  exact ⟨v, h⟩

/-- `eq_prefix_chain`'s leaf has a bound. -/
theorem eqChain_words :
    ∃ v, (Shp.leaf fn_idx% «eq_prefix_chain» []).eval true wcertOf LeanVM.Guest.Deployed.fs =
      some v := by
  obtain ⟨_, h⟩ := openKids_words (n := 16) le_rfl (by norm_num)
  obtain ⟨_, _, -, h, -⟩ := Shp.evalL_cons_some h
  obtain ⟨_, _, -, h, -⟩ := Shp.evalL_cons_some h
  obtain ⟨_, _, -, h, -⟩ := Shp.evalL_cons_some h
  obtain ⟨_, _, -, h, -⟩ := Shp.evalL_cons_some h
  obtain ⟨_, _, -, h, -⟩ := Shp.evalL_cons_some h
  obtain ⟨_, _, -, h, -⟩ := Shp.evalL_cons_some h
  obtain ⟨v, _, h, -, -⟩ := Shp.evalL_cons_some h
  exact ⟨v, h⟩

/-- The arm of `plus_one_run` has a bound, at every size. -/
theorem plusOneArm_words {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) :
    ∃ v, (armShp leanPcsPlusOneArms (n - leanPcsMinVars) []).eval true wcertOf LeanVM.Guest.Deployed.fs =
      some v := by
  obtain ⟨_, h⟩ := openKids_words h16 h32
  obtain ⟨_, _, -, h, -⟩ := Shp.evalL_cons_some h
  obtain ⟨_, _, -, h, -⟩ := Shp.evalL_cons_some h
  obtain ⟨_, _, -, h, -⟩ := Shp.evalL_cons_some h
  obtain ⟨_, _, -, h, -⟩ := Shp.evalL_cons_some h
  obtain ⟨v, _, h, -, -⟩ := Shp.evalL_cons_some h
  exact ⟨v, h⟩

/-! ## `eq_prefix_chain` -/

/-- **`eq_prefix_chain` pops nothing.** -/
theorem eqChain_noWit : NoWitG fn_idx% «eq_prefix_chain» :=
  noWitG_of_callee (j := idx% «lean_pcs_open») (by decide +kernel)

/-- **`eq_prefix_chain` is exact on every valid tree.** -/
theorem eqChain_exactOk : ExactOk fn_idx% «eq_prefix_chain» :=
  .free (exactFreeG_of_callee (j := idx% «lean_pcs_open») (by decide +kernel))

/-- **`eq_prefix_chain(chain, seed, as, bs, g^len)`, placed**, as a leaf of the shapes: on a layout
that holds the chain's `len + 1` cells at `b`, the prefix products from `seed` of the runs `as` at
`ba` and `bs` at `bb`, which its words hold. -/
theorem eq_prefix_chain_placed {b ba bb : ℕ} {s : E} {as bs : List E} {Lin : Layout}
    (hn : as.length ≤ 40) (hbs : bs.length = as.length)
    (hw : (b, eqPrefixW s as bs) ∈ Lin)
    (hrd : ∀ rd, LowDef 16 rd → MemL rd Lin → ReadsAt rd (ptr ba) as ∧ ReadsAt rd (ptr bb) bs)
    (hR : ∀ i, (ba ≤ i ∧ i < ba + as.length) ∨ (bb ≤ i ∧ i < bb + as.length) → RegionL Lin i) :
    PlacedAt cert fn_idx% «eq_prefix_chain» Lin [ptr b, s, ptr ba, ptr bb, gen ^ as.length]
      (Returns []) (.leaf fn_idx% «eq_prefix_chain» []) [] := by
  obtain ⟨v, hv⟩ := eqChain_words
  refine placedAt_of_leaf hv le_rfl (fun _ h ↦ absurd h List.not_mem_nil) ?_
  have h : CompleteAtDTBR LeanVM.Guest.Deployed.fs cert 16 fn_idx% «eq_prefix_chain»
      ((b, eqPrefixW s as bs) :: Lin) [ptr b, s, ptr ba, ptr bb, gen ^ as.length] (Returns [])
      (fun _ _ ↦ True) v :=
    (eqc_kid_completeB (fs := LeanVM.Guest.Deployed.fs) (cert := cert) 16
      (by norm_num) (b := b) (s := s) hn hbs rfl hrd hR
      (fun rd t args rets hnm hvd hb ↦ Shp.leaf_total_le LeanVM.Guest.Deployed.fs_tailKey_le w_checked
        w_handOk hv hnm hvd hb fun _ h ↦ absurd h List.not_mem_nil)).toDTB.toR
  refine CompleteAtDTBR.static eqChain_noWit eqChain_exactOk
    (CompleteAtDTBR.linMono h (fun rd hm q hq ↦ ?_) fun i hi ↦ ?_)
  · rcases List.mem_cons.mp hq with rfl | hq
    · exact hm _ hw
    · exact hm q hq
  · obtain ⟨q, hq, h1, h2⟩ := hi
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨_, hw, h1, h2⟩
    · exact ⟨q, hq, h1, h2⟩

/-! ## `plus_one_run` -/

/-- The arms of `lean_pcs_open`'s dispatch of `plus_one_run`, as the count's data lists them. -/
theorem leanPcsPlusOneArms_eq : leanPcsPlusOneArms = plusOneArms := by decide

/-- The arm at a size is `plus_one_run`'s specialization on that many coordinates. -/
theorem plusOneArms_getD {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) :
    plusOneArms.getD (n - leanPcsMinVars) 0 = plusOneRunNames.getD n 0 := by
  have h : ∀ i < 17, plusOneArms.getD i 0 = plusOneRunNames.getD (16 + i) 0 := by decide
  have e := h (n - 16) (by omega)
  rwa [Nat.add_sub_cancel' h16] at e

/-- **`plus_one_run` places nothing.** -/
theorem plusOne_pure : coreProgram.PureIn plusOneArms :=
  Tables.pureIn_of_pureInB (by decide +kernel)

/-- **`plus_one_run` pops nothing**, at every arm. -/
theorem plusOne_noWit : ∀ g ∈ plusOneArms, NoWitG g := by
  have h : (plusOneArms.all fun g ↦ noWitCallee (idx% «lean_pcs_open») g) = true := by decide +kernel
  exact fun g hg ↦ noWitG_of_callee (List.all_eq_true.mp h g hg)

/-- **`plus_one_run` is exact on every valid tree.** -/
theorem plusOne_exactOk : ∀ g ∈ plusOneArms, ExactOk g := by
  have h : (plusOneArms.all fun g ↦ exactCallee (idx% «lean_pcs_open») g) = true := by decide +kernel
  exact fun g hg ↦ .free (exactFreeG_of_callee (List.all_eq_true.mp h g hg))

theorem plusOneArms_getD_mem {i : ℕ} (hi : i < plusOneArms.length) :
    plusOneArms.getD i 0 ∈ plusOneArms := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

/-- **`plus_one_run(out, src)`, placed**: the arm of `lean_pcs_open`'s dispatch at a size
`16 ≤ n ≤ 32`, on a layout that holds the `n` coordinates `xs` at `srcE` and each plus one at
`outE`. It returns `0`. -/
theorem plus_one_run_placed {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) {xs : List E}
    (hx : xs.length = n) {outE srcE : ℕ} {Lin : Layout} (hsrc : (srcE, xs) ∈ Lin)
    (hout : (outE, xs.map (1 + ·)) ∈ Lin) :
    PlacedAt cert (leanPcsPlusOneArms.getD (n - leanPcsMinVars) 0) Lin [ptr outE, ptr srcE] (Returns [0])
      (armShp leanPcsPlusOneArms (n - leanPcsMinVars) []) [] := by
  obtain ⟨v, hv⟩ := plusOneArm_words h16 h32
  have hi : n - leanPcsMinVars < plusOneArms.length := by
    rw [show plusOneArms.length = 17 from by decide, show leanPcsMinVars = 16 from rfl]
    omega
  rw [armShp] at hv ⊢
  refine placedAt_of_leaf hv le_rfl (fun _ h ↦ absurd h List.not_mem_nil) ?_
  rw [leanPcsPlusOneArms_eq] at hv ⊢
  have hmem := plusOneArms_getD_mem hi
  refine CompleteAtDTBR.static (plusOne_noWit _ hmem) (plusOne_exactOk _ hmem)
    (completeAtDTB_of_relIn plusOne_pure hmem
      (fun rd t rets' hnm hvd hb ↦ Shp.leaf_total_le LeanVM.Guest.Deployed.fs_tailKey_le w_checked
        w_handOk hv hnm hvd hb fun _ h ↦ absurd h List.not_mem_nil) fun rd hl hm ↦ ?_).toR
  rw [plusOneArms_getD h16 h32]
  refine Tables.plus_one_run_relIn (by omega)
    (Tables.ptrIn_ofK fun k hk ↦ ⟨_, hout, Nat.le_add_right _ _, by
      show outE + k < outE + (xs.map (1 + ·)).length
      rw [List.length_map, hx]
      omega⟩)
    (Tables.ptrIn_ofK fun k hk ↦ ⟨_, hsrc, Nat.le_add_right _ _, by
      show srcE + k < srcE + xs.length
      rw [hx]
      omega⟩)
    ((plus_one_run_holds n (by omega) rd _ _).mpr ⟨⟨xs, hx, hm _ hsrc, hm _ hout⟩, rfl⟩)

end
end LeanVM.Guest.B1.LeanPcs
