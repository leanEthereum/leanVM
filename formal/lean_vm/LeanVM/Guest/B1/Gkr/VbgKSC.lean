/-
  LeanVM.Guest.B1.Gkr.VbgKSC

  `verify_bus_gkr` complete by re-chosen trees decorated on its slots and round records (`VbgKS`).
-/

module

public import LeanVM.Guest.B1.Gkr.VbgKS
public import LeanVM.Guest.B1.Gkr.VbgPlacedQ
public import LeanVM.Guest.B1.Gkr.VbgAccs
public import LeanVM.Guest.CoreMode.Fam.RefKindsDefs
import LeanVM.Guest.B1.Gkr.GlKS
import LeanVM.Guest.B1.VerifySub.CompleteBTE
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_bus_gkr»
import Mathlib.Data.List.GetD

/-!
# `verify_bus_gkr`, complete and decorated

`vbgF_of_q`, `vbgTok_of_q`: the node facts of `verify_bus_gkr_completeAtTRQ` (`VbgQ`: the combiner, the pins, the
buffers' words) give the decoration's (`VbgF`) and the token ownership's (`VbgTokPins`).

* `verify_bus_gkr_completeAtTBKS`: `verify_bus_gkr_completeAtTRQ`'s conclusion by trees re-chosen at `gkU`, exact and
  decorated on their slots and round records (`VbgKS`) at the walk's last state, given that a radix-four layer's
  re-chosen subtree is decorated node by node (`GlEveryKH`);
* `glEveryKH`: that statement (`gl_everyKH`);
* `verify_bus_gkr_completeAtTBKSO`: the same, unconditional, its trees also owning their token accesses.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.EndExec
open LeanVM.Guest.B1 (CompleteAtDTBR)
open LeanVM.Guest.Budget (NodeHonest)

@[expose] public section

/-- **The completeness' node facts give the decoration's.** -/
theorem vbgF_of_q {depth : ℕ} {S : KeccakState} {xs : List E} {cur : E} {tl tr : ℕ → E} {rd : Reader}
    {σ : Val} (h : VbgQ depth S xs cur tl tr rd σ) : ∃ b, VbgF depth S xs cur tl tr rd b σ := by
  obtain ⟨hlam, hx, b, hp, hm⟩ := h
  have v : ∀ i < 28, σ (vpv i) = (vbgPinsAt depth b (vbgER depth b) (vbgEP depth b) (vbgEO depth b)
      (vbgEB depth b) (vbgEM depth b) (vbgEV depth b) (vbgES depth b) (gkRootS S xs).squeeze.1).vals.getD i 0 :=
    fun i hi => by
      have hl : i < vbgPinVs.length := by rw [vbgPinVs_length]; exact hi
      rw [← hp, List.getD_eq_getElem _ _ (by simpa using hl), List.getElem_map, vpv, List.getD_eq_getElem _ _ hl]
  exact ⟨b, hlam, hx, v 1 (by norm_num), v 5 (by norm_num), v 8 (by norm_num), v 13 (by norm_num),
    v 14 (by norm_num), v 15 (by norm_num), v 16 (by norm_num), v 18 (by norm_num), v 20 (by norm_num),
    v 22 (by norm_num), hm⟩

/-- **The completeness' node facts give the token ownership's.** -/
theorem vbgTok_of_q {depth : ℕ} {S : KeccakState} {xs : List E} {cur : E} {tl tr : ℕ → E} {rd : Reader}
    {σ : Val} (h : VbgQ depth S xs cur tl tr rd σ) : ∃ b, VbgTokPins depth b σ ∧
      MemLay rd (vbgLay depth S xs cur tl tr b (vbgER depth b) (vbgEP depth b) (vbgEO depth b) (vbgEB depth b)
        (vbgEM depth b) (vbgEV depth b) (vbgES depth b)) := by
  obtain ⟨-, -, b, hp, hm⟩ := h
  exact ⟨b, vbgTokPins_of hp, hm⟩

/-- **The layers' callee of a valid node satisfies its predicate**: the dispatch is entered. -/
theorem vbg_kid0 {rd : Reader} {depth : ℕ} {σ : Val} {ks : List Memory.Tree} {args rets : List E}
    {T : Memory.Tree → Prop} {cs : List Call} (h13 : σ (vpv 13) = gen ^ (depth % 2))
    (h16 : σ (vpv 16) = gen ^ (depth % 2) + 1)
    (hv : (Memory.Tree.node fn_idx% «verify_bus_gkr» σ (vbgSizes depth) ks).Valid coreProgram rd args rets)
    (hc : calls (vbgEvs σ (depth % 2)) = cs) (hK : KidsT cs [T, fun _ ↦ True] ks) : ∀ k ∈ ks.head?, T k := by
  intro k hk
  obtain ⟨fn, hf, -, es, vs, hw, -, -, hkv⟩ := hv
  rw [vbg_findK, Option.some.injEq] at hf
  subst hf
  rw [vbg_walk h13 h16, Memory.Out.ret.injEq] at hw
  obtain ⟨rfl, -⟩ := hw
  rw [← hc] at hK
  have hc0 : (calls (vbgEvs σ (depth % 2)))[0]? = some ⟨glcLsN (depth % 2), vbgDArgs, [vpv 21], true⟩ := by
    rw [vbg_callsE]; rfl
  obtain ⟨k', hk', -, -, hT0⟩ := kids_get _ _ ks 0 _ _ hkv hK hc0 rfl rfl
  rw [List.head?_eq_getElem?, hk', Option.mem_def, Option.some.injEq] at hk
  rw [← hk]
  exact hT0

-- The linter reduces the callees' list `calls (retEvs ..)` of `hK`'s type, a walk of the whole body.
set_option linter.constructorNameAsVariable false in
/-- **An honest node's re-chosen tree is exact and decorated**: valid on a free reader at `verify_bus_gkr`'s
arguments, its node facts `VbgQ`, its layers' callee of pinned combiners. -/
theorem vbg_honest_ks {rd : Reader} (hfree : rd.free = true) {depth : ℕ} (hd1 : 1 ≤ depth) (hd : depth ≤ 32)
    {S : KeccakState} {xs : List E} {r : E × List E × List E} {sF : Fs}
    (hrun : RunsTo (gkrPhase depth) ⟨S, []⟩ xs r sF) {cur : E} {tl tr : ℕ → E} {fs0 ez tabs stream : E}
    {t : Memory.Tree} {rets : List E}
    (hv : t.Valid coreProgram rd [fs0, cur, gen ^ depth, ez, tabs, stream] rets)
    (hT : NodeHonest coreProgram fn_idx% «verify_bus_gkr» (VbgQ depth S xs cur tl tr rd)
      (fun σ ↦ calls (retEvs (fn% «verify_bus_gkr») σ)) (fun _ ↦ vbgSizes depth)
      [fun t ↦ t.Every (glQ S xs (depth % 2)), fun _ ↦ True] t) (hlyr : GlEveryKH) :
    (t.reout gkU (gkNu S xs (depth % 2))).Every (ExactAt coreProgram rd) ∧
      VbgKS S sF.state (t.reout gkU (gkNu S xs (depth % 2))) ∧
      (t.reout gkU (gkNu S xs (depth % 2))).TokOwn coreProgram guestTk := by
  obtain ⟨σ, ks, rfl, hQ, -, -, hK⟩ := hT
  obtain ⟨b', hp, hm⟩ := vbgTok_of_q hQ
  refine ⟨every_exact_of_free VerifySub.vbg_exactFree (valid_reout gkU_outOnly hfree _ hv) (name_reout _) rd, ?_,
    vbg_tokOwn_reout hd1 hd hv hp hm _⟩
  obtain ⟨b, hF⟩ := vbgF_of_q hQ
  have hF' := hF
  obtain ⟨-, -, -, -, -, h13, -, -, h16, -⟩ := hF'
  beta_reduce at hK
  rw [retEvs_of_walk (vbg_walk h13 h16)] at hK
  exact vbg_ks hfree hd1 hd hrun hF hv (vbg_kid0 h13 h16 hv rfl hK) hlyr

/-- **`verify_bus_gkr_completeAtTRQ` by trees re-chosen at `gkU`, decorated on their slots and round records**:
exact, their token parameter of state `S`, their returned token of the walk's last state. -/
theorem verify_bus_gkr_completeAtTBKS {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ depth : ℕ}
    (hd1 : 1 ≤ depth) (hd : depth ≤ 32) (hκ : 6 ≤ κ) {S : KeccakState} {xs : List E}
    {r : E × List E × List E} {sF : Fs} (hrun : RunsTo (gkrPhase depth) ⟨S, []⟩ xs r sF)
    (fs0 tabs stream : E) (ec ez : ℕ) (tl tr : ℕ → E) {KL K8 : ℕ}
    (hL : ∀ o < 2, TotalLeOn coreProgram fs (glcLsN o)
      (fun a ↦ ∃ n ≤ 3, ∃ r < 4, a.getD 3 0 = gen ^ n ∧ a.getD 4 0 = gen ^ r) (fun _ ↦ KL))
    (h8 : TotalLeOn coreProgram fs vbgLoopName LoopPre
      (fun a ↦ logG (a.getD 1 0) * K8 + fs vbgLoopName)) (hlyr : GlEveryKH) :
    CompleteAtDTBR fs cert κ fn_idx% «verify_bus_gkr» [(ec, xs), (ez, r.2.1)]
      [fs0, ofK (addressOfIndex ec), gen ^ depth, ofK (addressOfIndex ez), tabs, stream]
      (VbgOut (tl depth) (ofK (addressOfIndex ec) * gen ^ xs.length) r.2.2)
      (fun rd t ↦ t.Every (ExactAt coreProgram rd) ∧ VbgKS S sF.state t)
      (vbgBound fs KL K8 depth) :=
  (verify_bus_gkr_completeAtTRQ hd1 hd hκ hrun fs0 tabs stream ec ez tl tr hL h8).reout gkU_outOnly
    (ν := gkNu S xs (depth % 2)) fun _ _ _ hlow _ _ hv hT =>
      (vbg_honest_ks hlow.free_eq hd1 hd hrun hv hT hlyr).imp_right And.left

/-- **The layers' statement holds** (`gl_everyKH`). -/
theorem glEveryKH : GlEveryKH :=
  fun {_ _ _} hsh {_} hj {_ _ _ _ _ _ _ _ _ _} hM hpend {_} hH0 hHr hH1 {_ _} hn hv hQ =>
    gl_everyKH hsh hj hM hpend hH0 hHr hH1 hn hv hQ

/-- **`verify_bus_gkr_completeAtTRQ` by trees re-chosen at `gkU`, decorated on their slots and round records and
owning their token accesses**. -/
theorem verify_bus_gkr_completeAtTBKSO {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ depth : ℕ}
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
      (fun rd t ↦ t.Every (ExactAt coreProgram rd) ∧ VbgKS S sF.state t ∧ t.TokOwn coreProgram guestTk)
      (vbgBound fs KL K8 depth) :=
  (verify_bus_gkr_completeAtTRQ hd1 hd hκ hrun fs0 tabs stream ec ez tl tr hL h8).reout gkU_outOnly
    (ν := gkNu S xs (depth % 2)) fun _ _ _ hlow _ _ hv hT =>
      vbg_honest_ks hlow.free_eq hd1 hd hrun hv hT glEveryKH

end
end LeanVM.Guest.B1.Tables
