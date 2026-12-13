/-
  Guest.Functions.Exact.VerifyTables

  `verify_tables` exact at every node at its honest valuation, given its own buffers in memory: its
  callees are exact on every valid tree.
-/

module

public import Guest.Functions.Exact.VtOwn
import Guest.Functions.Exact.Padding
import Guest.Functions.Exact.SharedTables
public import Guest.Exact.Ok
import Guest.Memory.SizeTotal
import Guest.CoreRef

/-!
# `verify_tables`, every node exact

Every callee of `verify_tables` is in `ExactOk`: its `padding_weight`s (`pw_exactOk`),
`shared_selector_tables` (`sst_exactOk`), the others exact for free (`vt_callees_ok`). So a valid
`verify_tables` node is exact at every node once its own events are (`everyKids_of_callees_ok`):
`vt_every_exact` at its honest valuation, its own computed hints by `Tables.vt_own_exact`.
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  Common
open LeanVM.Node LeanVM.Guest.Memory
open LeanVM.Guest.Functions.Main (MemL)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **The callees of a valid node whose function's callees are in `ExactOk` are exact.** -/
theorem everyKids_of_callees_ok {rd : Reader} {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    (hc : ∀ g ∈ Stmt.blockCallees fn.body, ExactOk g) {σ : Val} {bufs : List ℕ} {ks : List Tree}
    {args rets : List E} (hv : (Memory.Tree.node f σ bufs ks).Valid coreProgram rd args rets) :
    Tree.EveryKids (ExactAt coreProgram rd) ks := by
  obtain ⟨fn', hf', -, es, vs, hw, -, -, hkv⟩ := hv
  rw [hf] at hf'
  cases hf'
  exact everyKids_of_everyIn (coreProgram_exactOkIn rd) ks σ (calls es) hkv fun c hc' =>
    hc c.f (walk_callees (σ := σ) fn.body (by rw [hw]; exact hc'))

/-- `verify_tables`' callees: its `padding_weight`s, `shared_selector_tables`, or exact for free. -/
noncomputable def vtCalleeOk (g : FnId) : Bool :=
  exactCallee idx% «verify_tables» g || g == fn_idx% «shared_selector_tables» ||
    (List.range 31).any fun τ => g == Tables.lName paddingWeightS τ

theorem vt_callees_check : (Stmt.blockCallees (core% «verify_tables» body)).all vtCalleeOk = true := by
  decide +kernel

/-- **Every callee of `verify_tables` is in `ExactOk`.** -/
theorem vt_callees_ok : ∀ g ∈ Stmt.blockCallees (core% «verify_tables» body), ExactOk g := by
  intro g hg
  have h := List.all_eq_true.mp vt_callees_check g hg
  simp only [vtCalleeOk, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, List.mem_range] at h
  rcases h with (h | rfl) | ⟨τ, hτ, rfl⟩
  · exact .free (exactFreeG_of_callee h)
  · exact sst_exactOk
  · exact Tables.pw_exactOk hτ

/-- **A valid `verify_tables` node at its honest valuation is exact at every node**, on a memory
holding its caller's buffers and its own at the oracle's words. -/
theorem vt_every_exact {H : Tables.VtHonest} (hs : Tables.VtShape H) (B : Tables.VtBases) {S₀ : KeccakState}
    {rd : Reader} {w : ℕ → E} {bufs : List ℕ} {ks : List Tree} {args rets : List E} (hlow : LowDef 14 rd)
    (hlin : MemL rd (H.linLAt B S₀)) (ho : Tables.VtOwnReads H rd w)
    (hv : (Memory.Tree.node fn_idx% «verify_tables» (Tables.vtσ rd w (H.args B)) bufs ks).Valid coreProgram rd
      args rets) :
    (Memory.Tree.node fn_idx% «verify_tables» (Tables.vtσ rd w (H.args B)) bufs ks).Every
      (ExactAt coreProgram rd) := by
  obtain ⟨fn, hf, -, hb⟩ := Tables.vtFound
  refine Tree.every_node.mpr ⟨Tables.vt_own_exact hs B hlow hlin ho hv, everyKids_of_callees_ok hf ?_ hv⟩
  rw [hb, ← Tables.verify_tables_body]
  exact vt_callees_ok

end
end LeanVM.Guest.Functions.VerifySub
