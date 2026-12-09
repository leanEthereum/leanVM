/-
  LeanVM.Guest.B1.Gkr.VbgPlacedQ

  `verify_bus_gkr` complete, placed, within `vbgBound`, every combiner of its tree the walk's: its
  own (`VbgQ`) and each radix-four layer's (`glQ`) at every node of its layers' dispatch.
-/

module

public import LeanVM.Guest.B1.Gkr.VbgPlaced
public import LeanVM.Guest.B1.Gkr.VbgKDefs
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_bus_gkr

/-!
# `verify_bus_gkr`, its combiners pinned

A radix-four layer's combiner (`.n 20`) is a challenge it keeps and stores nowhere, so B1's
completeness pins it: `gl_completeQ` proves layer `j`'s relation with `glQ` at every call
(`Program.RelQ`) from the valuation its pinned body gives at the walk's combiner (`gl_completeW`,
`glLayerW_iff`, `pinLam_val`), its loop's calls lifted from `Program.Rel` (`rel_relQ`: the loop calls only
itself, and `glQ` holds there of any valuation). `glQ` reads only a parameter and the combiner,
which are no temporaries (`glQ_offTemps`), so the dispatch's tree satisfies it at every node
(`completeAt_of_relQ_pureBatF`).

* `verify_bus_gkr_completeAtTRQ`: `verify_bus_gkr_completeAtTRG` at `glQ`;
* `vbg_lam_chain`, `gl_lam_chain`: the pinned values are the first permutations' challenge cells of
  the functions' chains.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1 (CompleteAtDTBR)
open LeanVM.Guest.Budget (NodeHonest)

@[expose] public section

/-! ## The layers' predicate -/

/-- `glQ` holds at every function but the radix-four layers. -/
theorem glcQ_glQ (S : KeccakState) (xs : List E) (sh : ℕ) : GlcQ (glQ S xs sh) :=
  fun _ _ hg p hp o ho heq => absurd heq (hg p hp o ho)

/-- **`glQ` reads no temporary**: a layer's `x_j` and combiner are none. -/
theorem glQ_offTemps (S : KeccakState) (xs : List E) (sh : ℕ) : QOffTemps coreProgram (glQ S xs sh) := by
  intro f σ σ' hag h p hp o ho hf
  subst hf
  have ht : coreProgram.temps (glLayerName p o) = Stmt.tmpsList (glLayerFn p o).body := by
    rw [Program.temps, glLayerFn_find p o hp ho]
  obtain ⟨-, h4, h20⟩ := glLayerFn_vals p hp o ho
  have hn : ∀ v, (Stmt.tmpsList (glLayerFn p o).body).contains v = false → σ' v = σ v := fun v hv =>
    hag v fun hm => by
      rw [ht] at hm
      have := List.contains_iff_mem.mpr hm
      rw [hv] at this
      exact absurd this (by decide)
  rw [hn _ h20, hn _ h4]
  exact h p hp o ho rfl

/-- The layers' loops are no radix-four layer. -/
theorem glLoop_not_layer : ∀ p < 4, ∀ o < 2, ∀ p' < 4, ∀ o' < 2, glLoopName p o ≠ glLayerName p' o' := by
  decide

/-- Each layer's loop calls only itself. -/
theorem glLoop_callees : ∀ i < 8, callsOnly (glLoopMemFn i) [glLoopName (i % 4) (i / 4)] = true := by
  decide +kernel

/-- **A layer's loop with `glQ` at every call**, from its relation. -/
theorem glLoop_relQ {S : KeccakState} {xs : List E} {sh p o : ℕ} (hp : p < 4) (ho : o < 2) {rd : Reader}
    {args : List E} (h : coreProgram.Rel rd (glLoopName p o) args []) :
    coreProgram.RelQ rd (glQ S xs sh) (glLoopName p o) args [] := by
  have hi : (p + 4 * o) % 4 = p ∧ (p + 4 * o) / 4 = o := ⟨by omega, by omega⟩
  refine rel_relQ (S := [glLoopName p o]) (fun g hg fn hf => ?_) (fun g hg σ p' hp' o' ho' heq => ?_)
    List.mem_cons_self h
  · rw [List.mem_singleton] at hg
    subst hg
    have hf' := glLoopMemFn_find (i := p + 4 * o) (by omega)
    rw [hi.1, hi.2, hf, Option.some.injEq] at hf'
    subst hf'
    have := glLoop_callees (p + 4 * o) (by omega)
    rwa [hi.1, hi.2] at this
  · rw [List.mem_singleton] at hg
    exact absurd (hg.symm.trans heq) (glLoop_not_layer p hp o ho p' hp' o' ho')

/-- **A radix-four layer, completely, its combiner the walk's**: at the free reader, layer `j`'s
memory on the walk's slot `j + 1 - o` gives `gkr_layer__L{j % 4}_L{o}` with `glQ` at every call. -/
theorem gl_completeQ {rd : Reader} (hf : rd.free = true) {o j : ℕ} (ho : o < 2) (hj : j < 2 ^ 64 - 1)
    {S : KeccakState} {xs : List E} {layers rounds pts cur gmu tabs stream : E} {st : GkrState} {D : GkStepD}
    {P : ℕ} {tl tr : ℕ → E} (h : GlM rd o j layers rounds pts cur (gkSl S xs o (j + 1 - o)).1 st D P tl tr) :
    GlLayQ rd (glQ S xs o) o layers rounds pts (gen ^ (2 - o)) gmu tabs stream j := by
  have hp : j % 4 < 4 := Nat.mod_lt _ (by norm_num)
  obtain ⟨σ, hpar, hlam, hb⟩ := pinLam_val ((glLayerW_iff (j % 4) o hp ho (coreProgram.RelQ rd (glQ S xs o)) rd
    layers rounds pts (gen ^ (j / 4)) (gen ^ j) (gen ^ (2 - o)) gmu tabs stream _).mpr
    (gl_completeW hf ho h fun _ h => glLoop_relQ hp ho h))
  have h4 : σ (.n 4) = gen ^ j := by
    have e := hpar
    rw [(glLayerFn_vals (j % 4) hp o ho).1] at e
    simp only [List.map_cons, List.map_nil, List.cons.injEq] at e
    exact e.2.2.2.2.1
  unfold GlLayQ
  refine (relQ_iff_sem (glLayerFn_find (j % 4) o hp ho) _ _).mpr ⟨σ, hpar, hb, fun _ _ _ _ _ => ?_⟩
  rw [hlam, h4, gen_pow_eq_ofK, logG_spec hj]

/-! ## `verify_bus_gkr` -/

/-- **`verify_bus_gkr` is complete, placed, by a node of honest shape, within `vbgBound`, every
combiner the walk's**: `verify_bus_gkr_completeAtTB`'s hypotheses; its node's valuation holds the walk's
combiner and the honest pins, its buffers their words (`VbgQ`), and every node of its radix-four layers'
dispatch satisfies `glQ`. -/
theorem verify_bus_gkr_completeAtTRQ {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ depth : ℕ}
    (hd1 : 1 ≤ depth) (hd : depth ≤ 32) (hκ : 6 ≤ κ) {S : KeccakState} {xs : List E}
    {r : E × List E × List E} {sF : Fs} (hrun : RunsTo (gkrPhase depth) ⟨S, []⟩ xs r sF)
    (fs0 tabs stream : E) (ec ez : ℕ) (tl tr : ℕ → E) {KL K8 : ℕ}
    (hL : ∀ o < 2, TotalLeOn coreProgram fs (glcLsN o)
      (fun a ↦ ∃ n ≤ 3, ∃ r < 4, a.getD 3 0 = gen ^ n ∧ a.getD 4 0 = gen ^ r) (fun _ ↦ KL))
    (h8 : TotalLeOn coreProgram fs vbgLoopName LoopPre
      (fun a ↦ logG (a.getD 1 0) * K8 + fs vbgLoopName)) :
    CompleteAtDTBR fs cert κ fn_idx% «verify_bus_gkr» [(ec, xs), (ez, r.2.1)]
      [fs0, ofK (addressOfIndex ec), gen ^ depth, ofK (addressOfIndex ez), tabs, stream]
      (VbgOut (tl depth) (ofK (addressOfIndex ec) * gen ^ xs.length) r.2.2)
      (fun rd ↦ NodeHonest coreProgram fn_idx% «verify_bus_gkr»
        (VbgQ depth S xs (ofK (addressOfIndex ec)) tl tr rd) (fun σ ↦ calls (retEvs (fn% «verify_bus_gkr») σ))
        (fun _ ↦ vbgSizes depth) [fun t ↦ t.Every (glQ S xs (depth % 2)), fun _ ↦ True])
      (vbgBound fs KL K8 depth) :=
  verify_bus_gkr_completeAtTRG hd1 hd hκ hrun fs0 tabs stream ec ez tl tr hL h8 (glQ_offTemps S xs _)
    fun _ hf _ hx hm => gls_completeQ (glcQ_glQ S xs _) (o := depth % 2) (n := (depth - 1) / 8)
      (r := (depth - 1) / 2 % 4) (by omega) (by omega) (by omega)
      fun j hj => gl_completeQ hf (by omega) (by omega) (vbgLay_glM hrun hx hm (by omega))

/-! ## The pinned values in the chains -/

/-- `verify_bus_gkr`'s pinned combiner is its first permutation's challenge cell. -/
theorem vbg_lam_chain :
    (vbgChains.getD 0 []).head?.map PermSpec.c =
      some (.n (val% «verify_bus_gkr» "s15.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s0#0")) := by
  decide +kernel

/-- A layer's pinned combiner `.n 20` is its first permutation's challenge cell. -/
theorem gl_lam_chain : ∀ i < 8, ((glChains i).getD 0 []).head?.map PermSpec.c = some (.n 20) := by
  decide +kernel

end
end LeanVM.Guest.B1.Tables
