/-
  Guest.Functions.VerifySub.BoundsB

  `verify_sub`'s bounds over its fifteen callees, apart from its completeness: the callees' bounds
  in call order (`vsBsWith`, `vsBsAt`), its bound (`vsBoundAt`), the callees' ids and trees
  (`vsNames`, `vsTs`).
-/

module

public import Guest.Functions.VerifySub.WordsB
public import Guest.Functions.Place.OsSpec
public import Guest.Functions.Place.OsWithin
public import Guest.Functions.Place.LqWords
public import Guest.Functions.Terminal.KidsDepBP
public import Guest.Functions.Placement.CertifyAt
public import Guest.Functions.Bits.BusGrind
public import Guest.Data.NameStrings
public import Guest.CompletenessBounds.Weighs

/-!
# `verify_sub`'s bounds

The definitions `VerifySub/CompleteB` proves `verify_sub`'s completeness within, apart from its
proof's imports, for the budget (`CompletenessBounds/VsCount`).

`VsWordsOs`: `VsWords` with `open_stacked`'s leaves' and residual loops' facts. `vsBsWith W Bvk os`:
the sixteen callees' bounds, `os` `open_stacked`'s, in call order (`fn% «verify_sub»`): two `g_power_of_word`s,
`log2_ceil_in_the_exponent__L0_L34`, `certify_placement`, `log2_ceil_in_the_exponent__L16_L34`,
the `squeeze_point_from` dispatch, `opening_message__L1_L1`, the
`bus_grind_check` dispatch, `verify_bus_gkr`, `verify_tables`, the point-copy loop (`32` iterations at
most), `keccak_claims`, `verify_keccak`,
`ring_switch_target`, the `open_stacked` dispatch and the terminal; the maxima over the honest
children's depths (`Tables.vbgMax`, `Tables.vtMax`) or a dispatch's arms (`armMax`, `busGrindMax`) where a callee's bound depends on them; `vsBsAt W Bvk μ r`: `open_stacked`'s at the arm of the stack
log `μ`. `vsBoundAt W Bvk μ r = fs fn_idx% «verify_sub» + vsOwnBufs + (vsBsAt W Bvk μ r).sum`: the frame,
the own buffers (`vsOwnBufs`) and the callees. `vsNames μ r d`, `vsTs`: the
callees' ids (the squeeze's arm at the stack log `μ`, the bus grind's at the depth `d`,
`open_stacked`'s candidate) and trees, within their bounds, `verify_tables`' and the terminal's
within their weights, `open_stacked`'s callees within their bounds (`vsPs`).
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Guest.Memory

@[expose] public section

/-! ## The bounds -/

/-- The `bus_grind_check` dispatch's bound over its arms' frames. -/
def busGrindMax (fs : FnId → ℕ) : ℕ :=
  lmax ((List.range 14).map fun j ↦ fs (busGrindName j))

/-- **`verify_sub`'s callees' words facts with `open_stacked`'s**: its arms' callees' (`Bnd`),
`level_queries`' at any count of distinct positions. -/
structure VsWordsOs (fs : FnId → ℕ) extends VsWords fs where
  Bnd : FnId → ℕ
  hleaf : OsLeafBounds fs Bnd
  hlq : OsLqBounds fs Bnd
  /-- Every frame below `2^32`, so `open_stacked`'s helpers' fresh instances fit (`helperBounds`). -/
  hfs : ∀ f, fs f < 2 ^ 32
  /-- A skipped call's tail frame within its frame. -/
  htl : ∀ f, fs (Memory.tailKey f) ≤ fs f

/-- `verify_sub`'s own buffers' words, `vsSizes`' sum. -/
abbrev vsOwnBufs : ℕ := 8883

/-- The buffers `verify_sub` hands `ring_switch_target`, beside its frame. -/
abbrev rstBufs : ℕ := 72

/-- **The callees' bounds**, in call order, `open_stacked`'s `os`. -/
noncomputable def vsBsWith {fs : FnId → ℕ} (W : VsWordsOs fs) (Bvk os : ℕ) : List ℕ :=
  [W.Bg, W.Bg, fs fn_idx% «log2_ceil_in_the_exponent__L0_L34» + 2 * fs fn_idx% «assert_small_g_power»,
    fs fn_idx% «certify_placement» + Tables.cpSizes.sum,
    fs fn_idx% «log2_ceil_in_the_exponent__L16_L34» + 2 * fs fn_idx% «assert_small_g_power»,
    armMax W.Kst squeezeNames, W.Kst fn_idx% «opening_message__L1_L1»,
    busGrindMax fs, Tables.vbgMax fs W.vbg, Tables.vtMax fs W.vt,
    32 * W.Krho + fs fn_idx% «verify_sub_loop0», W.Kst fn_idx% «keccak_claims», Bvk,
    fs fn_idx% «ring_switch_target» + rstBufs + W.B14, os,
    termBound fs W.Beqc W.K15 W.Bcs W.Brs]

/-- **The callees' bounds at one stack log**: `open_stacked`'s at the arm of `μ`, whatever the
rate `r`. -/
noncomputable def vsBsAt {fs : FnId → ℕ} (W : VsWordsOs fs) (Bvk μ _r : ℕ) : List ℕ :=
  vsBsWith W Bvk (osBosAt fs W.Bnd μ)

/-- **`verify_sub`'s bound at one stack log.** -/
noncomputable def vsBoundAt {fs : FnId → ℕ} (W : VsWordsOs fs) (Bvk μ r : ℕ) : ℕ :=
  fs fn_idx% «verify_sub» + vsOwnBufs + (vsBsAt W Bvk μ r).sum

/-! ## The callees' trees -/

/-- **`verify_sub`'s callees' ids**, in call order: the squeeze's arm at the stack log `μ`, the
bus grind's at the depth `d`, `open_stacked`'s arm `openName μ`. -/
def vsNames (μ _r d : ℕ) : List FnId :=
  [fn_idx% «g_power_of_word», fn_idx% «g_power_of_word», fn_idx% «log2_ceil_in_the_exponent__L0_L34», fn_idx% «certify_placement»,
    fn_idx% «log2_ceil_in_the_exponent__L16_L34», squeezeNames.getD (μ - 20) 0,
    fn_idx% «opening_message__L1_L1», busGrindNames.getD d 0, fn_idx% «verify_bus_gkr», fn_idx% «verify_tables»,
    fn_idx% «verify_sub_loop0», fn_idx% «keccak_claims», fn_idx% «verify_keccak», fn_idx% «ring_switch_target», Functions.Whir.openName μ,
    fn_idx% «check_opening_terminal»]

/-- **`verify_sub`'s callees' predicates**: `verify_tables`' tree within `vtWB`, the terminal's
within `termWB`, at each opcode's weights; `open_stacked`'s arm of the stack log `μ` a node whose
callees are within their bounds (`OsWithin`). -/
noncomputable def vsPs {fs : FnId → ℕ} (W : VsWordsOs fs) (μ : ℕ) : List (Tree → Prop) :=
  List.replicate 9 (fun _ ↦ True) ++
    [fun t ↦ ∀ op, Budget.WeighsLe coreProgram (W.ωv op) (vtWB W.toVsWords op) t] ++
    List.replicate 4 (fun _ ↦ True) ++ [OsWithin fs W.Bnd (μ - Whir.minOpenLog)] ++
    [fun t ↦ ∀ op, Budget.WeighsLe coreProgram (W.ωv op) (termWB W.toVsWords op) t]

/-- **`verify_sub`'s callees' trees**: callee `j` a call of its name within its bound satisfying
its predicate; `vsTsAny`, a flat node of them at some bus grind arm. -/
noncomputable def vsTs (fs : FnId → ℕ) (W : VsWordsOs fs) (Bvk μ r d : ℕ) : List (Tree → Prop) :=
  namedP fs (vsNames μ r d) (vsBsAt W Bvk μ r) (vsPs W μ)

/-- **`verify_sub`'s trees at the stack log `μ` and the rate `r`**: a flat node whose callees are
`vsTs` at some bus grind arm `d < 14` (the child's bus depth less `20`). -/
noncomputable def vsTsAny (fs : FnId → ℕ) (W : VsWordsOs fs) (Bvk μ r : ℕ) (t : Tree) : Prop :=
  ∃ d < 14, Budget.FlatShape coreProgram fn_idx% «verify_sub» (vsTs fs W Bvk μ r d) t

end
end LeanVM.Guest.Functions.VerifySub
