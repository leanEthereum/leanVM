/-
  LeanVM.Guest.B1.VerifySub.SubKPlain

  `verify_sub`'s callees without tokens: decorated at any states and covered.
-/

module

public import LeanVM.Guest.B1.Common.KSlot
public import LeanVM.Guest.B1.VerifySub.WordsB
import LeanVM.Guest.CoreIds

/-!
# `verify_sub`'s plain callees

`vsPlainRoots`: `g_power_of_word`, the two `log2_ceil_in_the_exponent`s, `certify_placement`, `ring_switch_target`,
`check_opening_terminal` and the bus grind's arms (`vsPlainFns`); `vsPlainReach` with the functions they reach. No
function of it has a `KECCAK` atom, a token value or a token load, so its valid trees are `KSlot` at any states
(`vs_kslot_plain`). `squeeze_point_from`'s arms and `opening_message__L1_L1` (`vsLeafFns`) load no token and call
nothing: their valid trees are covered (`vs_cover_leaf`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec

@[expose] public section

/-- `verify_sub`'s callees without tokens. -/
def vsPlainFns : List FnId :=
  [fn_idx% «g_power_of_word», fn_idx% «log2_ceil_in_the_exponent__L0_L34», fn_idx% «certify_placement»,
    fn_idx% «log2_ceil_in_the_exponent__L16_L34», fn_idx% «ring_switch_target», fn_idx% «check_opening_terminal»] ++
    busGrindNames

/-- Their indices. -/
noncomputable def vsPlainRoots : List ℕ := vsPlainFns.map (· - 1)

/-- They and the functions they reach. -/
noncomputable def vsPlainReach : List ℕ := vsPlainRoots ++ reachIdx 12 vsPlainRoots 0 []

theorem vsPlain_cover : coverIn vsPlainReach = true := by decide +kernel

theorem vsPlain_sub : subIn vsPlainReach vsPlainReach = true := by decide +kernel

theorem vsPlain_plain : plainIn vsPlainReach = true := by decide +kernel

theorem vsPlain_noLoad : noLoadIn vsPlainReach = true := by decide +kernel

theorem vsPlain_fns : ∀ f ∈ vsPlainFns, f - 1 ∈ vsPlainReach ∧ f - 1 < coreProgram.length ∧ f = f - 1 + 1 := by
  rw [coreProgram_length]; decide +kernel

/-- **A valid tree of a plain callee of `verify_sub` is decorated at any states and covered.** -/
theorem vs_kslot_plain {t : Tree} {rd : Reader} {args rets : List E} (hv : t.Valid coreProgram rd args rets)
    {f : FnId} (hf : f ∈ vsPlainFns) (hn : t.name = f)
    (IO : (ℕ → KeccakState) → (ℕ → KeccakState) → Prop) : KSlot IO t :=
  KSlot.of_plain vsPlain_cover vsPlain_sub vsPlain_plain vsPlain_noLoad hv
    ⟨f - 1, (vsPlain_fns f hf).1, (vsPlain_fns f hf).2.1, hn.trans (vsPlain_fns f hf).2.2⟩ IO

/-- `squeeze_point_from`'s arms and `opening_message__L1_L1`: no token load, no callee. -/
def vsLeafFns : List FnId := squeezeNames ++ [fn_idx% «opening_message__L1_L1»]

/-- Their indices. -/
noncomputable def vsLeafIdx : List ℕ := vsLeafFns.map (· - 1)

theorem vsLeaf_cover : coverIn vsLeafIdx = true := by decide +kernel

theorem vsLeaf_sub : subIn vsLeafIdx vsLeafIdx = true := by decide +kernel

theorem vsLeaf_noLoad : noLoadIn vsLeafIdx = true := by decide +kernel

theorem vsLeaf_fns : ∀ f ∈ vsLeafFns, f - 1 ∈ vsLeafIdx ∧ f - 1 < coreProgram.length ∧ f = f - 1 + 1 := by
  rw [coreProgram_length]; decide +kernel

/-- **A valid tree of `squeeze_point_from` or `opening_message__L1_L1` is covered.** -/
theorem vs_cover_leaf {t : Tree} {rd : Reader} {args rets : List E} (hv : t.Valid coreProgram rd args rets)
    {f : FnId} (hf : f ∈ vsLeafFns) (hn : t.name = f) : t.TokCover coreProgram guestTk :=
  Tree.TokCover.of_noLoad vsLeaf_cover vsLeaf_sub vsLeaf_noLoad hv
    ⟨f - 1, (vsLeaf_fns f hf).1, (vsLeaf_fns f hf).2.1, hn.trans (vsLeaf_fns f hf).2.2⟩

end
end LeanVM.Guest.B1.VerifySub
