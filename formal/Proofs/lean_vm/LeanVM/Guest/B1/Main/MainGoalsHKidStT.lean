/-
  LeanVM.Guest.B1.Main.MainGoalsHKidStT

  `main`'s honest children's statements' loop (`main_loop6`), its trees exposed: each iteration's node
  and its hinted counts (`KidStHinted w`).
-/

module

public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main_loop6
public import LeanVM.Guest.B1.Main.MainGoalsHKid
public import LeanVM.Guest.B1.Main.KidsT
import LeanVM.Guest.B1.Da.AtBase

/-!
# The children's statements' loop's trees

`kidStTailArgs`, `kidStCallsS`, `kidStCallsB`: the tail call's arguments and the body's calls (`kidSt_callS`, `kidSt_calls`). `KidStNode k Px Ps Pp Tt`: a `main_loop6` node whose valuation holds child `k`'s hinted counts (`child_meta`), its three claim lists' digests' trees satisfying `Px`, `Ps`, `Pp` and its last child (the tail call's tree) `Tt`. `KidStFrom ex es ep Pxs Pss Pps m c`: the `m` iterations from child `c`, each such a node. `KidStHinted w`: the honest run's, child `c`'s counts its statement's lists' lengths.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Value.Keccak
open LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Node
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1.Digest LeanVM.Guest.B1.Fwd
open LeanVM.Guest (GuestLimits)
open LeanVM.Guest.B1.Da (SlOk slEvs_holds regionL_of_mem limb0_gen_pow_mul exists_of_length_succ)
open LeanVM.Guest.B1 (CompleteAtL completeAtL_tail Returns Kid OutsOk CallsMatch RegionsOk
  outRegion DisjL Within disj_append disj_nil regionsOk_of within_append bufL bufL_within bufL_disj
  bufL_region LowDef)

@[expose] public section

/-- `main_loop6`'s events at `σ`: its block's, then its tail call's. -/
noncomputable def kidStEvs (σ : Val) : List Ev := (kidStPre ++ [kidStTail]).flatMap (Main.slEvs σ)

/-- The arguments of `main_loop6`'s tail call. -/
def kidStTailArgs : List V :=
  [.n (val% «main_loop6» "s23#4"), .n (val% «main_loop6» "bound"), .n (val% «main_loop6» "written"), .n (val% «main_loop6» "lx_table"), .n (val% «main_loop6» "cover"), .n (val% «main_loop6» "lx_slots_g"), .n (val% «main_loop6» "lean_sphincs_table"), .n (val% «main_loop6» "sp_cover"), .n (val% «main_loop6» "lean_sphincs_slots_g"), .n (val% «main_loop6» "pc_table"), .n (val% «main_loop6» "pc_cover"), .n (val% «main_loop6» "pc_slots_g"), .n (val% «main_loop6» "child_carried"), .n (val% «main_loop6» "da_digests"), .n (val% «main_loop6» "iv_0"), .n (val% «main_loop6» "iv_1"), .n (val% «main_loop6» "child_pi")]

/-- **`main_loop6`'s calls**, in order, each with its guard: the three claim lists' digests, the statement's digest, the tail call. -/
def kidStCallsS : List (Option V × FnId × List V × List V) :=
  [(none, listFns5.childDigest, [.n (val% «main_loop6» "lx_table"), .n (val% «main_loop6» "cover"), .n (val% «main_loop6» "base"), .n (val% «main_loop6» "lx_slots_g"), .n (val% «main_loop6» "child_meta[0]")], [.n (val% «main_loop6» "cx_0"), .n (val% «main_loop6» "cx_1")]),
    (none, listFns5.childDigest, [.n (val% «main_loop6» "lean_sphincs_table"), .n (val% «main_loop6» "sp_cover"), .n (val% «main_loop6» "cs_0~2"), .n (val% «main_loop6» "lean_sphincs_slots_g"), .n (val% «main_loop6» "child_meta[1]")], [.n (val% «main_loop6» "cs_0"), .n (val% «main_loop6» "cs_1")]),
    (none, listFns3.childDigest, [.n (val% «main_loop6» "pc_table"), .n (val% «main_loop6» "pc_cover"), .n (val% «main_loop6» "cp_0~3"), .n (val% «main_loop6» "pc_slots_g"), .n (val% «main_loop6» "child_meta[2]")], [.n (val% «main_loop6» "cp_0"), .n (val% «main_loop6» "cp_1")]),
    (none, fn_idx% «statement_digest», [.n (val% «main_loop6» "iv_0"), .n (val% «main_loop6» "iv_1"), .n (val% «main_loop6» "cx_0"), .n (val% «main_loop6» "cx_1"), .n (val% «main_loop6» "cs_0"), .n (val% «main_loop6» "cs_1"), .n (val% «main_loop6» "cp_0"), .n (val% «main_loop6» "cp_1"), .n (val% «main_loop6» "pi_0~2"), .n (val% «main_loop6» "pi_0~3"), .n (val% «main_loop6» "carried")],
      [.n (val% «main_loop6» "pi_0"), .n (val% «main_loop6» "pi_1")]),
    (some (.n (val% «main_loop6» "s23#2")), fn_idx% «main_loop6», kidStTailArgs, [])]

theorem kidSt_callS : (kidStPre ++ [kidStTail]).filterMap Main.Stmt.callS = kidStCallsS := rfl

/-- **The block's calls**, in order: the three claim lists' digests and the statement's digest. -/
def kidStCallsB : List Call :=
  [⟨listFns5.childDigest, [.n (val% «main_loop6» "lx_table"), .n (val% «main_loop6» "cover"), .n (val% «main_loop6» "base"), .n (val% «main_loop6» "lx_slots_g"), .n (val% «main_loop6» "child_meta[0]")], [.n (val% «main_loop6» "cx_0"), .n (val% «main_loop6» "cx_1")], true⟩,
    ⟨listFns5.childDigest, [.n (val% «main_loop6» "lean_sphincs_table"), .n (val% «main_loop6» "sp_cover"), .n (val% «main_loop6» "cs_0~2"), .n (val% «main_loop6» "lean_sphincs_slots_g"), .n (val% «main_loop6» "child_meta[1]")], [.n (val% «main_loop6» "cs_0"), .n (val% «main_loop6» "cs_1")], true⟩,
    ⟨listFns3.childDigest, [.n (val% «main_loop6» "pc_table"), .n (val% «main_loop6» "pc_cover"), .n (val% «main_loop6» "cp_0~3"), .n (val% «main_loop6» "pc_slots_g"), .n (val% «main_loop6» "child_meta[2]")], [.n (val% «main_loop6» "cp_0"), .n (val% «main_loop6» "cp_1")], true⟩,
    ⟨fn_idx% «statement_digest», [.n (val% «main_loop6» "iv_0"), .n (val% «main_loop6» "iv_1"), .n (val% «main_loop6» "cx_0"), .n (val% «main_loop6» "cx_1"), .n (val% «main_loop6» "cs_0"), .n (val% «main_loop6» "cs_1"), .n (val% «main_loop6» "cp_0"), .n (val% «main_loop6» "cp_1"), .n (val% «main_loop6» "pi_0~2"), .n (val% «main_loop6» "pi_0~3"), .n (val% «main_loop6» "carried")],
      [.n (val% «main_loop6» "pi_0"), .n (val% «main_loop6» "pi_1")], true⟩]

/-- **`main_loop6`'s calls at `σ`**, in order: the block's, then the tail call (taken when its guard is nonzero). -/
noncomputable def kidStCallList (σ : Val) : List Call :=
  kidStCallsB ++ [⟨fn_idx% «main_loop6», kidStTailArgs, [], decide (σ (.n (val% «main_loop6» "s23#2")) ≠ 0)⟩]

theorem kidSt_calls (σ : Val) : calls (kidStEvs σ) = kidStCallList σ := by
  obtain ⟨-, -, -, hpc⟩ := Main.straight_parts σ _ kidStPre_straight
  rw [kidStEvs, hpc, kidSt_callS]
  rfl

/-- The predicates on the block's four calls' trees: `Px`, `Ps`, `Pp` on the claim lists' digests', none on the statement digest's. -/
def kidStTsB (Px Ps Pp : Tree → Prop) : List (Tree → Prop) :=
  [Px, Ps, Pp, fun _ => True]

/-- **The predicates on `main_loop6`'s calls' trees**, aligned with `kidStCallList`: `Px`, `Ps`, `Pp` on the claim lists' digests', `Tt` on the tail call's, none on the statement digest's. -/
def kidStTs (Px Ps Pp Tt : Tree → Prop) : List (Tree → Prop) := kidStTsB Px Ps Pp ++ [Tt]

/-- **A `main_loop6` node for child `k`**: at a valuation `σ` holding `k`'s hinted counts (`child_meta`'s `g^ex`, `g^es`, `g^ep`), its children satisfying `KidsT (kidStCallList σ) (kidStTs Px Ps Pp Tt)` (its walk's calls, `kidSt_calls`). -/
def KidStNode (k : KidH) (Px Ps Pp Tt : Tree → Prop) (t : Tree) : Prop :=
  ∃ σ bufs ks, t = .node fn_idx% «main_loop6» σ bufs ks ∧ σ (.n (val% «main_loop6» "child_meta[0]")) = gen ^ k.ex ∧
    σ (.n (val% «main_loop6» "child_meta[1]")) = gen ^ k.es ∧ σ (.n (val% «main_loop6» "child_meta[2]")) = gen ^ k.ep ∧
    KidsT (kidStCallList σ) (kidStTs Px Ps Pp Tt) ks

/-- **The `m` iterations from child `c`**: each a `main_loop6` node at a valuation holding its child's hinted counts (`ex c`, `es c`, `ep c`), its claim lists' calls' trees satisfying `Pxs c`, `Pss c`, `Pps c` and its tail call's the next iteration's. -/
def KidStFrom (ex es ep : ℕ → ℕ) (Pxs Pss Pps : ℕ → Tree → Prop) : ℕ → ℕ → Tree → Prop
  | 0, _, _ => False
  | m + 1, c, t => ∃ σ bufs ks, t = .node fn_idx% «main_loop6» σ bufs ks ∧ σ (.n (val% «main_loop6» "child_meta[0]")) = gen ^ ex c ∧
      σ (.n (val% «main_loop6» "child_meta[1]")) = gen ^ es c ∧ σ (.n (val% «main_loop6» "child_meta[2]")) = gen ^ ep c ∧
      KidsT (kidStCallList σ) (kidStTs (Pxs c) (Pss c) (Pps c) (KidStFrom ex es ep Pxs Pss Pps m (c + 1))) ks

/-- **The honest children's statements' loop's trees**: iteration `c < nc` is a `main_loop6` node whose hinted counts are child `c`'s statement's lists' lengths, in the exponent, its calls' trees satisfying `Pxs c`, `Pss c`, `Pps c`, its tail call's the next iteration's. -/
def KidStHinted (w : NodeWitness) (Pxs Pss Pps : ℕ → Tree → Prop) : Tree → Prop :=
  KidStFrom (hEx w) (hEs w) (hEp w) Pxs Pss Pps w.children.length 0

end
end LeanVM.Guest.B1.Main
