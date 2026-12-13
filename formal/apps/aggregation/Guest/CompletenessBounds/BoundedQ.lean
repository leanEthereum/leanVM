/-
  Guest.CompletenessBounds.BoundedQ

  A pure function complete within a bound by a tree satisfying a node predicate at every node,
  from its `Program.RelQ`.
-/

module

public import Guest.Memory.RelQ
public import Guest.CompletenessBounds.Bounded
public import Guest.Memory.Retemp
import Guest.Memory.GuestFresh
import Guest.Memory.Restrict
import Guest.Memory.Uniform
import Guest.Memory.Placed
import Guest.Memory.GuestWf

/-!
# Bounded completeness with a node predicate

`completeAt_of_rel_pureBat` builds a callee's tree from `Program.Rel` on a restricted reader, then
moves it to every memory by re-choosing its temporaries (`transfer`). From `Program.RelQ` the tree
satisfies `Tree.Every Q` (`Program.RelQ.tree`), and re-choosing keeps it when `Q` does not read the
temporaries (`QOffTemps`, `every_retemp`).

* `relAtInT_transfer_every`: `relAtIn_transfer` by a tree satisfying `Tree.Every Q`;
* `completeAt_of_relQ_pureBat`: `completeAt_of_rel_pureBat` with `Tree.Every Q` of its trees.
-/

namespace LeanVM.Guest.Memory

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core
open Common.Parameters

@[expose] public section

/-- **`Q` does not read the temporaries**: it holds of a valuation agreeing off `P.temps f` with one
it holds of. -/
def QOffTemps (P : Core.Program) (Q : FnId → Val → Prop) : Prop :=
  ∀ f σ σ', (∀ v, v ∉ P.temps f → σ' v = σ v) → Q f σ → Q f σ'

variable {P : Core.Program} {fs : FnId → ℕ} {ν : ℕ → FnId → Val → V → E} {Q : FnId → Val → Prop}

mutual
/-- **A predicate reading no temporary survives their re-choice.** -/
theorem every_retemp (hQ : QOffTemps P Q) :
    ∀ (t : Tree) (pos : ℕ × ℕ), t.Every Q → (t.retemp P fs ν pos).Every Q
  | .node f σ bufs kids, pos, h => by
    rw [Tree.every_node] at h
    rw [retemp_node, Tree.every_node]
    exact ⟨hQ f σ _ (fun v hv => by rw [retempVal, ite_eq_right hv]) h.1,
      everyKids_retemp hQ _ kids h.2⟩
  | .phantom f σ, pos, _ => by rw [retemp_phantom]; exact Tree.every_phantom

/-- `every_retemp` for the callees. -/
theorem everyKids_retemp (hQ : QOffTemps P Q) :
    ∀ (ps : List (ℕ × ℕ)) (ks : List Tree), Tree.EveryKids Q ks →
      Tree.EveryKids Q (Tree.retempKids P fs ν ps ks)
  | _, [], h => by rw [retempKids_nil]; exact h
  | [], k :: ks, h => by rw [Tree.retempKids]; exact h
  | p :: ps, k :: ks, h => by
    rw [Tree.EveryKids] at h
    rw [retempKids_cons, Tree.EveryKids]
    exact ⟨every_retemp hQ k p h.1, everyKids_retemp hQ ps ks h.2⟩
end

variable {cert : FnId → V → ℕ} {rd rd0 : Reader}

/-- **`relAtIn_transfer` by a tree satisfying `Tree.Every Q`**, `Q` off the temporaries. -/
theorem relAtInT_transfer_every (hF : P.Fresh) (hQ : QOffTemps P Q) {t : Tree} {R D : ℕ → Prop} {fp : ℕ}
    {f : FnId} {args rets : List E} (hn : t.name = f) (hv : t.Valid P rd0 args rets) (hb : t.BufsOk P)
    (hp : t.Placed P fs cert (fp, fp + t.block fs P.loop))
    (hl : t.LoadsIn P fs cert R (fp, fp + t.block fs P.loop))
    (hD : ∀ i, D i → t.Data P fs cert (fp, fp + t.block fs P.loop) i) (hE : t.Every Q) (rd : Reader)
    (hag : ∀ i, R i ∨ t.Data P fs cert (fp, fp + t.block fs P.loop) i →
      rd (addressOfIndex i) = rd0 (addressOfIndex i))
    (hdef : ∀ A, (rd0 A).isSome → (rd A).isSome) :
    RelAtInT P fs cert rd R D fp (t.total fs) f args rets fun t => t.Every Q := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := transfer (rd := rd) hF hdef hv hp hl hag
  refine ⟨_, ⟨h1.trans hn, h2, h3 hb, ?_, h5, ?_, fun i hi => ?_⟩, every_retemp hQ t _ hE⟩ <;>
    rw [block_retemp]
  · exact h4
  · exact h6
  · exact (h7 i).mpr (hD i hi)

end
end LeanVM.Guest.Memory

namespace LeanVM.Guest.Functions

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.Functions.Main (Layout MemL RegionL)
open Common.Parameters

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **`completeAt_of_rel_pureBat` by a tree satisfying `Q` at every node**: the callee's
`Program.RelQ` on the memories that hold the caller's words, `Q` off the temporaries. -/
theorem completeAt_of_relQ_pureBat {S : List FnId} (hS : coreProgram.PureIn S) {g : FnId}
    (hg : g ∈ S) {Q : FnId → Val → Prop} (hQ : QOffTemps coreProgram Q) {Lin : Layout} {args rets : List E}
    (h : ∀ rd : Reader, MemL rd Lin → coreProgram.RelQ rd Q g args rets) (k : ℕ) {B : ℕ}
    (hB : ∀ rd (t : Tree), t.name = g → t.Valid coreProgram rd args rets →
      t.BufsOk coreProgram → t.total fs ≤ B) :
    CompleteAtDTB fs cert k g Lin args (Returns rets) (fun t => t.Every Q) B := by
  intro fp
  classical
  by_cases hex : ∃ rd1, MemL rd1 Lin
  swap
  · exact ⟨0, [], rets, [], Nat.zero_le _, ⟨rfl, rfl⟩, by simp [Within], disj_nil,
      fun rd _ hL => absurd ⟨rd, by simpa using hL⟩ hex⟩
  obtain ⟨rd1, h1⟩ := hex
  set rd0 := Main.restrict rd1 (RegionL Lin)
  have h0 : MemL rd0 Lin := Main.memL_restrict h1 fun i hi => hi
  have hsupp := Main.restrict_supp' rd1 (RegionL Lin)
  obtain ⟨t, hn, hv, hb, hE⟩ := (h rd0 h0).tree coreProgram_wf
  have hlr := Main.loadsR_of_supp hsupp t hv
  refine ⟨t.total fs, [], rets, [], hB rd0 t hn hv hb, ⟨rfl, rfl⟩, by simp [Within], disj_nil,
    fun rd _ hL => ?_⟩
  have hL' : MemL rd Lin := by simpa using hL
  refine relAtInT_transfer_every (fs := fs) (cert := cert) (fp := fp) coreProgram_fresh hQ hn hv hb
    (placed_of_pure hS t hv hb (hn ▸ hg) _) (loadsIn_of_loadsR t _ _ hlr)
    (fun i hi => by obtain ⟨q, hq, _⟩ := hi; simp at hq) hE rd
    (fun i hi => hi.elim (fun hi => ?_) fun hd => (not_data_of_pure hS t hv hb (hn ▸ hg) _ i hd).elim)
    (fun A hA => ?_)
  · rw [Main.memL_agree hL' h1 i hi]; exact (Main.restrict_of ⟨i, rfl, hi⟩).symm
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hA
    obtain ⟨i, rfl, hi⟩ := hsupp _ _ hv
    rw [Main.memL_agree hL' h1 i hi,
      ((Main.restrict_of (rd := rd1) (S := RegionL Lin) ⟨i, rfl, hi⟩).symm.trans hv :)]
    rfl

end
end LeanVM.Guest.Functions
