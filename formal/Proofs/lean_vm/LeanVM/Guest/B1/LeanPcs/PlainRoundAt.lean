/-
  LeanVM.Guest.B1.LeanPcs.PlainRoundAt

  `plain_round` complete, placed, its returned run at its exact position `fp + cert (.n 31)`
  in its frame, by a tree exact at every node.
-/

module

public import LeanVM.Guest.B1.Fs.PlainRoundC
public import LeanVM.Guest.B1.KeccakGkr.LoopRuns
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.Memory.GuestWf

/-!
# `plain_round` at its exact position

`Fs/PlainRoundC` places `plain_round`'s returned run somewhere in its frame. leanPCS's round loops
(`lean_pcs_closing`'s rounds and `lean_pcs_fold_rounds`' loop at zero bits) pass that run to their next round,
whose words then depend on the frame pointer, so here the run lies at `fp + cert (.n 31)`
(`PlainRoundOutAt`).

* `completeAtFBT_of_runLeaf`: a straight leaf with frame runs complete, placed, within its frame, its results
  depending on the frame pointer.
* `plain_round_completeAtFBT`: `plain_round` complete, its run at `fp + cert (.n 31)`,
  by a tree exact at every node (`pr_exactFree`).
* `plain_round_completeAtDem`: the same as a callee with an empty demand, its words and
  results given pointwise.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Main (MemL RegionL)
open LeanVM.Guest.B1.VerifySub (ptr)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **A straight leaf with frame runs, its results depending on the frame pointer**: complete,
placed, within its frame. -/
theorem completeAtFBT_of_runLeaf {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    {as : List Atom} {vs : List V} (hs : straightBody fn.body = some (as, vs))
    (hna : as.all Atom.noAlloc = true) (κ : ℕ) {B : ℕ} (hB : fs f ≤ B) {Lin : ℕ → Main.Layout} {args : List E}
    {Out : ℕ → List E → Main.Layout → Prop}
    (h : ∀ fp, ∃ rets Lout, Out fp rets Lout ∧ Within Lout fp (fs f) ∧ DisjL Lout ∧
      (∀ i, RegionL Lout i → ∃ q ∈ runs (as.map Ev.atom), fp + cert f q.1 ≤ i ∧ i < fp + cert f q.1 + q.2) ∧
      ∀ rd, LowDef κ rd → MemL rd (Lout ++ Lin fp) → coreProgram.Rel rd f args rets ∧
        ∀ σ : Val, fn.params.map σ = args → vs.map σ = rets → (∀ a ∈ as, a.Holds rd σ) →
          (∀ q ∈ addrs (as.map Ev.atom), σ q.1 = ofK (addressOfIndex (fp + cert f q.2))) ∧
          ∀ A ∈ loadAddrs σ (as.map Ev.atom), ∃ i, A = addressOfIndex i ∧ RegionL (Lin fp) i) :
    CompleteAtFBT fs cert κ f Lin args Out (fun _ _ ↦ True) B := by
  intro fp
  obtain ⟨rets, Lout, ho, hw, hd, hrun, hm⟩ := h fp
  refine ⟨fs f, [], rets, Lout, hB, ho, by rwa [List.append_nil], by rwa [List.append_nil],
    fun rd hl hL => ?_⟩
  rw [List.append_nil] at hL
  obtain ⟨hrel, hσ⟩ := hm rd hl hL
  obtain ⟨t, hn, hv, -⟩ := Program.Rel.tree coreProgram_wf hrel
  cases t with
  | phantom => exact hv.elim
  | node g σ bufs kids =>
    obtain ⟨fn', hf', hp, es, vs', hwk, hr, hes, -⟩ := hv
    simp only [Tree.name] at hn
    subst hn
    rw [hf, Option.some.injEq] at hf'
    subst hf'
    rw [walk_straightBody σ hs, LeanVM.Core.Memory.Out.ret.injEq] at hwk
    obtain ⟨rfl, rfl⟩ := hwk
    obtain ⟨haddr, hld⟩ := hσ σ hp hr fun a ha => hes (.atom a) (List.mem_map_of_mem ha)
    obtain ⟨t, ht, -⟩ := relAtInWT_of_walk (R := RegionL (Lin fp)) (D := RegionL Lout) (Dk := fun _ => False)
      (N := 0) coreProgram_wf hf (Or.inr (calls_atoms as)) hp (walk_straightBody σ hs) hr hes
      (by rw [allocDsts_atoms hna, allocs_atoms hna]; rfl) haddr []
      (by rw [calls_atoms]; exact ⟨rfl, fun _ h => h⟩)
      (fun A hA => (hld A hA).imp fun i hi => ⟨hi.1, Or.inr (Or.inl hi.2)⟩)
      (fun i hi => Or.inl (Or.inr (hrun i hi)))
    rw [allocs_atoms hna, List.sum_nil, Nat.add_zero, Nat.add_zero] at ht
    exact ⟨t, ht, trivial⟩

/-- **What `plain_round` returns at its frame `fp`** after the squeeze `s`: a pointer
to the run of `s.2.state` at `fp + cert (.n 31)`, the cursor two words on, the round's value and `s.1`. -/
def PlainRoundOutAt (cert : FnId → V → ℕ) (s : E × Fs) (cur claim c0 c2 : E) (fp : ℕ) :
    List E → Main.Layout → Prop := fun rets L =>
  rets = [ptr (fp + cert fn_idx% «plain_round» (.n 31)), cur * gen ^ 2,
      c0 + s.1 * (claim + (1 + s.1) * c2), s.1] ∧
    L = [(fp + cert fn_idx% «plain_round» (.n 31), cellsList s.2.state)]

/-- `plain_round` has no computed hint and no callee. -/
theorem pr_exactFree : ExactFreeG fn_idx% «plain_round» :=
  exactFreeG_of (j := idx% «plain_round») (by decide +kernel)

/-- **`plain_round` complete, placed, its run at `fp + cert (.n 31)`**, by a tree exact at
every node: on a memory holding the run of `S`'s cells at `g^fsE` and the round's words `c0`, `c2`
at `g^curE`. -/
theorem plain_round_completeAtFBT (hfit : Lift.RunsFit fs cert) (κ : ℕ) (S : KeccakState)
    (c0 c2 claim : E) (fsE curE : ℕ) :
    CompleteAtFBT fs cert κ fn_idx% «plain_round» (fun _ ↦ [(fsE, cellsList S), (curE, [c0, c2])])
      [ptr fsE, ptr curE, claim]
      (PlainRoundOutAt cert (((⟨S, []⟩ : Fs).absorbAll [c0, c2] dsObserve).squeeze) (ptr curE) claim c0 c2)
      exT (fs fn_idx% «plain_round») := by
  refine VerifySub.CompleteAtFBT.toE (T := fun _ _ ↦ True) ?_ (.free pr_exactFree)
  have hf := hfit _ _ find_plain_round _ _ _ pr_frame
  simp only [List.length_cons, List.length_nil] at hf
  have hsim := ((sim_ofWords S).absorbAll [c0, c2] dsObserve).squeeze
  refine completeAtFBT_of_runLeaf find_plain_round pr_straight rfl κ le_rfl fun fp => ?_
  have hreg : ∀ b xs k, (b, xs) ∈ [(fsE, cellsList S), (curE, [c0, c2])] → k < xs.length →
      RegionL [(fsE, cellsList S), (curE, [c0, c2])] (b + k) :=
    fun b xs k hm hk => ⟨(b, xs), hm, by simp, by simp [hk]⟩
  refine ⟨_, _, ⟨rfl, rfl⟩, fun q hq => ?_, List.pairwise_singleton _ _, fun i hi => ?_, fun rd _ hm => ⟨?_, ?_⟩⟩
  · rw [List.mem_singleton] at hq
    subst hq
    simp only [cellsList, List.length_cons, List.length_nil]
    omega
  · obtain ⟨q, hq, h1, h2⟩ := hi
    rw [List.mem_singleton] at hq
    subst hq
    rw [pr_runs]
    exact ⟨_, List.mem_singleton_self _, h1, by simpa [cellsList] using h2⟩
  · refine (plain_round_holds rd _ _).mpr ?_
    simp only [MeaningPlainRound]
    refine ⟨c0, c2, hm (curE, [c0, c2]) (by simp), capOf S,
      (ptrAt_of_reads (hm (fsE, cellsList S) (by simp))).capAt, ?_⟩
    rw [hsim]
    exact ⟨_, stateAt_of_readsAt (hm (_, _) (List.mem_cons_self ..)), rfl⟩
  · intro σ hp hr has
    rw [pr_params] at hp
    simp only [List.map_cons, List.map_nil, List.cons.injEq] at hp hr
    have hc : σ (.n 48) = σ (.n 47) := has _ (List.mem_of_getElem? pr_copy)
    refine ⟨fun q hq => ?_, fun A hA => ?_⟩
    · rw [pr_addrs, List.mem_singleton] at hq
      subst hq
      show σ (.n 47) = _
      rw [← hc]
      exact hr.1
    · rw [pr_loads, hp.1, hp.2.1] at hA
      simp only [Main.addr_ofK, List.mem_cons, List.not_mem_nil, or_false] at hA
      rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨_, rfl, hreg curE [c0, c2] 0 (by simp) (by simp)⟩
      · exact ⟨_, rfl, hreg curE [c0, c2] 1 (by simp) (by simp)⟩
      all_goals exact ⟨_, rfl, hreg fsE (cellsList S) _ (by simp) (by simp [cellsList])⟩

/-- **`plain_round` as a callee with an empty demand**: `plain_round_completeAtFBT` for
any words `Lin` equal to its own at each frame pointer and any results `Out` that `PlainRoundOutAt` implies. -/
theorem plain_round_completeAtDem (hfit : Lift.RunsFit fs cert) (κ : ℕ) (S : KeccakState)
    (c0 c2 claim : E) (fsE curE : ℕ) {Lin : ℕ → Main.Layout}
    (hL : ∀ fp, Lin fp = [(fsE, cellsList S), (curE, [c0, c2])])
    {Out : ℕ → List E → Main.Layout → Main.Layout → Prop}
    (hO : ∀ fp rets L, PlainRoundOutAt cert (((⟨S, []⟩ : Fs).absorbAll [c0, c2] dsObserve).squeeze) (ptr curE)
      claim c0 c2 fp rets L → Out fp rets L []) :
    CompleteAtDem fs cert κ fn_idx% «plain_round» Lin [ptr fsE, ptr curE, claim] Out exT
      (fs fn_idx% «plain_round») := by
  obtain rfl : Lin = fun _ ↦ [(fsE, cellsList S), (curE, [c0, c2])] := funext hL
  intro fp
  obtain ⟨n, Lown, rets, Lout, Ldem, hn, ⟨ho, rfl⟩, hw, hd, hr⟩ :=
    CompleteAtDem.ofFBT (plain_round_completeAtFBT hfit κ S c0 c2 claim fsE curE) fp
  exact ⟨n, Lown, rets, Lout, [], hn, hO _ _ _ ho, hw, hd, hr⟩

end
end LeanVM.Guest.B1.LeanPcs
