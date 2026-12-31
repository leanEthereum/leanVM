/-
  LeanVM.Guest.B1.Da.AtTB

  Helpers for `da_verify`'s bounded honest shapes (`CompleteAtDTB`, the words bounded before the
  memory): the pure callees within their static bounds and the static bounds `da_verify` rests on
  (`DvStaticB`).

  `da_verify` checks Benedikt Wagner's LeanDA witnesses (`Da.MatrixWitness.Opens`), as ported here.
-/

module

import LeanVM.Guest.B1.Da.PaddingAt
public import LeanVM.Guest.Budget.Bounded
public import LeanVM.Core.Memory.LoopPre
public import LeanVM.Guest.B1.Da.Offsets
public import LeanVM.Guest.B1.Main.IterK
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.da_padding
import LeanVM.Guest.B1.Da.AtBase
public import LeanVM.Guest.Memory.Uniform
public import LeanVM.Guest.B1.Da.VerifyDefs
public import LeanVM.Guest.B1.Da.LevelsTab
public import LeanVM.Core.Memory.Size
import LeanVM.Guest.B1.Da.PaddingComplete
import LeanVM.Guest.Budget.Kids
public import LeanVM.Guest.GuestConst
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts

/-!
# Bounded helpers

`pureB_static`, `pureB_loop`: a pure callee complete within the words its static bound gives
(`TotalLe`; for a loop helper from `1` to `g^m`, `TotalLeOn … LoopPre` of `m` iterations and its
run's phantom frame). `DvStaticB fs SB SK`: the static bounds `da_verify`'s completeness rests on,
`SB g` the words of `g`, `SK g` a loop helper's words per iteration with its run's phantom frame,
which a run charges once (`iterK fs SK g` per iteration and `fs g`). `padding_completeAtB`:
`da_padding` complete within its frame.
-/

/-!
# The pure callees

`daPureSet`: the cell check, a blob's cell loop, the padding and its loop, the column offsets'
doubling loops, the trees' `da_levels` and their level loops. `daPure`: it places
nothing and calls only its own members (kernel evaluation).
-/

namespace LeanVM.Guest.B1.Da

open LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory

@[expose] public section

/-- **The pure callees of `da_verify`**: the cell check, a blob's cell loop
(`da_verify_blob_loop0`), the padding (`da_pad`, `da_pad_loop0`), the offsets' doubling loops
(`da_column_offsets_loop0` to `da_column_offsets_loop6`), the DA levels and their loops (`dlTab`). -/
def daPureSet : List FnId :=
  [fn_idx% «da_verify_cell», fn_idx% «da_verify_blob_loop0», fn_idx% «da_pad», fn_idx% «da_pad_loop0»,
      fn_idx% «da_column_offsets_loop0», fn_idx% «da_column_offsets_loop1»,
    fn_idx% «da_column_offsets_loop2», fn_idx% «da_column_offsets_loop3»,
        fn_idx% «da_column_offsets_loop4», fn_idx% «da_column_offsets_loop5»,
        fn_idx% «da_column_offsets_loop6»] ++ dlTab.map (·.2.1) ++ dlTab.flatMap (·.2.2.2)

/-- Every member's body places nothing and calls members only. -/
noncomputable def daPureOk : Bool :=
  daPureSet.all fun g => match coreProgram.find? g with
    | some fn => Stmt.pureList daPureSet fn.body
    | none => true

theorem daPure_ok : daPureOk = true := by decide +kernel

theorem daPure : coreProgram.PureIn daPureSet := by
  intro g hg fn hf
  have h := List.all_eq_true.mp daPure_ok g hg
  rw [hf] at h
  exact h

end
end LeanVM.Guest.B1.Da

/-!
# Helpers for honest shapes

`relAtInT_dmono`: as `relAtIn_dmono`.
-/

namespace LeanVM.Guest.B1.Da

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.Budget (NodeHonest)
open LeanVM.Guest.B1.Main (Layout MemL RegionL memL_append)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

theorem relAtInT_dmono {rd : Reader} {R D D' : ℕ → Prop} {fp n : ℕ} {f : FnId}
    {args rets : List E} {T : Tree → Prop}
    (h : RelAtInT coreProgram fs cert rd R D fp n f args rets T) (hD : ∀ i, D' i → D i) :
    RelAtInT coreProgram fs cert rd R D' fp n f args rets T :=
  let ⟨t, ⟨hn, hv, hb, hp, ht, hl, hd⟩, hT⟩ := h
  ⟨t, ⟨hn, hv, hb, hp, ht, hl, fun i hi => hd i (hD i hi)⟩, hT⟩

end
end LeanVM.Guest.B1.Da

namespace LeanVM.Guest.B1.Da

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1.Digest LeanVM.Guest.B1.Fwd
open LeanVM.Guest.B1 (LowDef CompleteAtDTB Returns disj_nil completeAt_of_rel_pureBat)
open LeanVM.Guest.B1.Main (Layout MemL RegionL iterK)

@[expose] public section

/-- **A blob's cell loop's words** from its first cell: `128` iterations and its run's phantom frame. -/
def cellB (fs SK : FnId → ℕ) : ℕ :=
  128 * iterK fs SK fn_idx% «da_verify_blob_loop0» + fs fn_idx% «da_verify_blob_loop0»

/-- **The static bounds `da_verify` rests on**: its pure loop helpers' runs, `iterK fs SK g` words
per iteration and the run's phantom frame `fs g` once (`TotalLeOn … LoopPre`: the padding, the
column offsets' doublings), a blob's cell loop and the DA levels' words (`TotalLe`: the tree over the
blob roots and a blob's own tree), a blob loop's iteration within `iterK` (its frame, the blob's
frame and region, its cell loop and tree), and the statically bounded callees `da_vector`,
`da_expand__L6_L7` and `da_weights` within their static words. -/
structure DvStaticB (fs : FnId → ℕ) (SB SK : FnId → ℕ) : Prop where
  pad : TotalLeOn coreProgram fs fn_idx% «da_pad_loop0» LoopPre
    (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «da_pad_loop0» + fs fn_idx% «da_pad_loop0»)
  cell : TotalLeOn coreProgram fs fn_idx% «da_verify_blob_loop0» (fun a => a.getD 0 0 = 1)
    (fun _ => cellB fs SK)
  blob : fs fn_idx% «da_verify_loop0» + (fs fn_idx% «da_verify_blob» + guest_const% DA_REGION +
    (cellB fs SK + SB fn_idx% «da_levels__L128_L7»)) ≤
      iterK fs SK fn_idx% «da_verify_loop0»
  off : ∀ b < 7, TotalLeOn coreProgram fs (offLoopName b) LoopPre
    (fun a => logG (a.getD 1 0) * iterK fs SK (offLoopName b) + fs (offLoopName b))
  dl : TotalLe coreProgram fs dlTop (fun _ => SB dlTop)
  dl7 : TotalLe coreProgram fs fn_idx% «da_levels__L128_L7» (fun _ => SB fn_idx% «da_levels__L128_L7»)
  vec : fs fn_idx% «da_vector» + 28 + (fs fn_idx% «da_factors__L13_L7_L0» + 128 + (fs fn_idx% «da_expand__L13_L7» +
    (fs fn_idx% «da_factors__L6_L7_L128» + 128 + (fs fn_idx% «da_column_offsets» + 945 +
      ((List.range 7).map fun b => 2 ^ b * iterK fs SK (offLoopName b) + fs (offLoopName b)).sum +
        0)))) ≤ SB fn_idx% «da_vector»
  exp : fs fn_idx% «da_expand__L6_L7» ≤ SB fn_idx% «da_expand__L6_L7»
  ws : fs fn_idx% «da_weights» + 128 + 128 * fs fn_idx% «da_expand__L6_L7» ≤ SB fn_idx% «da_weights»
  /-- A skipped loop's phantom tail is at most its frame. -/
  tk : ∀ f, fs (tailKey f) ≤ fs f

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **A pure callee within its static bound.** -/
theorem pureB_static {S : List FnId} (hS : coreProgram.PureIn S) {g : FnId} (hg : g ∈ S)
    {κ : ℕ} {Lin : Layout} {args rets : List E} {B : List E → ℕ}
    (h : ∀ rd, MemL rd Lin → coreProgram.Rel rd g args rets) (hT : TotalLe coreProgram fs g B) :
    CompleteAtDTB fs cert κ g Lin args (Returns rets) (fun _ => True) (B args) :=
  (completeAt_of_rel_pureBat hS hg h κ fun rd t hn hv hb => hT rd t args rets hn hv hb).toDTB

/-- **A pure loop helper from `1` to `g^m` within `m` iterations** and a constant (its run's
phantom frame). -/
theorem pureB_loop {S : List FnId} (hS : coreProgram.PureIn S) {g : FnId} (hg : g ∈ S)
    {κ : ℕ} {Lin : Layout} {m K F : ℕ} {rest rets : List E}
    (h : ∀ rd, MemL rd Lin → coreProgram.Rel rd g (1 :: gen ^ m :: rest) rets)
    (hT : TotalLeOn coreProgram fs g LoopPre (fun a => logG (a.getD 1 0) * K + F)) (h0 : 0 < m)
    (hm : m < 2 ^ 64 - 1) :
    CompleteAtDTB fs cert κ g Lin (1 :: gen ^ m :: rest) (Returns rets) (fun _ => True)
      (m * K + F) :=
  (completeAt_of_rel_pureBat hS hg h κ fun rd t hn hv hb => by
    have := hT rd t _ rets hn (loopPre_gen h0 hm rest) hv hb
    simpa [logG_gen_pow hm] using this).toDTB

/-- **`da_padding` is complete, placed, within its frame.** -/
theorem padding_completeAtB (fs : FnId → ℕ) (cert : FnId → V → ℕ) {r : ℕ} (hr1 : 1 ≤ r)
    (hr : r ≤ LeanDa.maxRows) :
    CompleteAtDTB fs cert 16 fn_idx% «da_padding» [] [gen ^ r] (Returns [gen ^ (LeanDa.maxRows - r)])
      (fun _ => True) (fs fn_idx% «da_padding») := by
  intro fp
  refine ⟨fs fn_idx% «da_padding», [], _, [], le_rfl, ⟨rfl, rfl⟩, fun q hq => by simp at hq, disj_nil,
    fun rd hlow _ => RelAtIn.relAtInT ?_⟩
  have hrel := da_padding_complete rd hlow r hr1 hr
  obtain ⟨σ, hp, hh⟩ := (rel_iff_sem find_da_padding _ _).mp hrel
  rw [pad_split, holdsList_atoms_ret] at hh
  obtain ⟨hat, hr⟩ := hh
  have hpar : (fn% «da_padding»).params = [.n (val% «da_padding» "n_blob_g")] := rfl
  rw [hpar] at hp
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp
  refine relAtIn_atoms find_da_padding pad_split pad_loop (by decide) (by rw [hpar]; simp [hp])
    hat hr (fun q hq => by
      rw [show padAs.filterMap atomAddr? = [] by decide] at hq; exact absurd hq List.not_mem_nil)
    (fun q hq => by
      rw [show padAs.filterMap atomLoad? = [] by decide] at hq; exact absurd hq List.not_mem_nil)
    (fun i hi => ?_)
  · obtain ⟨q, hq, -⟩ := hi; simp at hq

end
end LeanVM.Guest.B1.Da
