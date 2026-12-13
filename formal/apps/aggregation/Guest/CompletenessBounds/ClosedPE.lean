/-
  Guest.CompletenessBounds.ClosedPE

  `main` within the deployed budget with its tree's pops and every node exact (`MainCompletePE`), given the E forms
  of the families still open.

  `MainCompleteP` with every node of `main`'s tree exact on the memory.
-/

module

import Guest.CompletenessBounds.ClosedP
import Guest.Functions.Main.MainLoop3E
import Guest.Exact.MainLoop2
import Guest.Functions.Main.L5E
import Guest.Functions.Main.VsDeployedE
import Guest.BytecodeLevel.RunsInj
public import Guest.Data.NameStrings
public import Guest.CompletenessBounds.DeployedBudget
public import Guest.CompletenessBounds.ClosedDefs
public import Guest.Functions.Main.MainGoalsL5TBR
import Guest.Functions.Main.MainGoalsClR
import Guest.Count.Instances
import Guest.BytecodeLevel.RunsFit
import Guest.CompletenessBounds.BoundedE
import Guest.Start
public import Guest.CompletenessBounds.FinalP
public import Guest.Functions.Main.MainHonestE
public import Guest.CompletenessBounds.Final
import Clean.Circuit.Basic

/-!
# `main` within the budget, with its pops, every node exact

`MainCompletePE`: `MainCompleteP`, the tree also `Every (ExactAt …)` on the memory; `MainCompletePE.toP`.
`mainComplete_of_boundsPE`: `MainCompletePE` from `main`'s completeness within a words bound, its tree's counts, pops
and exactness. `mainComplete_of_mainPE`: from `main_honest_budgetBRE` (route S `MainPopsS`, route R `MainGoalsRR`, the
callees with computed hints also in their E forms, `MainGoalsRE` and `aggregate_claims`'), the callees' entries
against their segments (`MainSegs`), `main`'s node exact by `main_every`. `mainComplete_budgetPE`: within
`mainBudget`.
-/

namespace LeanVM.Guest.Budget

open LeanVM.Guest.Completeness
open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Node LeanVM.Protocol Common.KeccakHash
open LeanVM.Guest.End (MainComplete Budget work hdrOf bytecode bytecode_length words_le_of_size)
open LeanVM.Guest.Functions (LowDef DisjL Within CompleteAtDTBR)
open LeanVM.Guest.Functions.Main (Bmain mainBsH hm hData mainPredsH hDvNH MainStatics hData_bounds childBv
  MainPops MainPopsS MainGoalsRR MainGoalsRE mainPredsHP main_honest_budgetBRE main_tree_popsR kidsT_imp mTsR_imp mTsR
  main_pops_honest childSeg daSeg LConsistent Layout MemL)
open Common.Parameters (gen)
open Common

@[expose] public section

/-- **`MainCompleteP`, every node exact**: the tree also exact at every node on the memory. -/
def MainCompletePE (fs : FnId → ℕ) (cert : FnId → V → ℕ) (cnt : Tree → Opcode → ℕ) (b : Budget) : Prop :=
  ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w → ChildrenOk bytecode iv w →
    b.size (work s w) ≤ 2 ^ 30 →
    ∃ (N : ℕ) (L : Layout), LConsistent L ∧ (∀ q ∈ L, 2 ≤ q.1 ∧ q.1 + q.2.length ≤ N) ∧
      N ≤ 2 ^ 30 ∧ N ≤ b.words.eval (work s w) ∧
      ∀ rd, LowDef (logMem N) rd → MemL rd L → rd 1 = some (hdrOf (statementDigest iv s)).1 →
        rd g = some (hdrOf (statementDigest iv s)).2 →
          ∃ t : Tree, t.name = fn_idx% «main» ∧ t.Valid coreProgram rd [] [] ∧ t.BufsOk coreProgram ∧
            t.Placed coreProgram fs cert (0, t.block fs coreProgram.loop) ∧ t.total fs = N ∧
            t.LoadsIn coreProgram fs cert (fun i => i < 2) (0, t.block fs coreProgram.loop) ∧
            (∀ op, cnt t op ≤ (b.instrs op).eval (work s w)) ∧
            SameStreams (t.pops coreProgram rd)
              (Hints.honestPushes bytecode iv s w) ∧
            t.Every (ExactAt coreProgram rd)

theorem MainCompletePE.toP {fs : FnId → ℕ} {cert : FnId → V → ℕ} {cnt : Tree → Opcode → ℕ}
    {b : Budget} (h : MainCompletePE fs cert cnt b) : MainCompleteP fs cert cnt b := fun iv s w h1 h2 h3 h4 =>
  let ⟨N, L, a1, a2, a3, a4, hr⟩ := h iv s w h1 h2 h3 h4
  ⟨N, L, a1, a2, a3, a4, fun rd hl hL h0 h1 =>
    let ⟨t, b1, b2, b3, b4, b5, b6, b7, b8, _⟩ := hr rd hl hL h0 h1
    ⟨t, b1, b2, b3, b4, b5, b6, b7, b8⟩⟩

theorem loadHolds_one {rd : Reader} {x : E} (h : rd 1 = some x) : LoadHolds rd 1 0 x := by
  rw [one_eq_ofK]
  refine ⟨(isInK_iff _).mpr ⟨_, rfl⟩, ?_⟩
  rw [Functions.Main.addr_ofK]
  simpa [Common.Parameters.addressOfIndex] using h

theorem loadHolds_gen {rd : Reader} {x : E} (h : rd g = some x) : LoadHolds rd gen 0 x := by
  have e : gen = ofK (addressOfIndex 1) := by rw [← Value.gen_pow_eq_ofK, pow_one]
  rw [e]
  refine ⟨(isInK_iff _).mpr ⟨_, rfl⟩, ?_⟩
  rw [Functions.Main.addr_ofK]
  simpa [Common.Parameters.addressOfIndex] using h

/-- **`MainCompletePE` from `main`'s completeness within a words bound, its tree's counts, pops and exactness.** -/
theorem mainComplete_of_boundsPE (fs : FnId → ℕ) (cert : FnId → V → ℕ)
    (cnt : Tree → Opcode → ℕ) (b : Budget)
    (T : Digest256 → NodeStatement → NodeWitness → Reader → Tree → Prop) (Bm : Digest256 → NodeStatement → NodeWitness → ℕ)
    (hfs : 2 ≤ fs fn_idx% «main»)
    (hmain : ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w → ChildrenOk bytecode iv w →
      ∃ (n : ℕ) (L : Functions.Main.Layout), n ≤ Bm iv s w ∧ Within L 0 n ∧ (∀ q ∈ L, fs fn_idx% «main» ≤ q.1) ∧
        DisjL L ∧ ∀ rd, LowDef 23 rd → Functions.Main.MemL rd L →
          LoadHolds rd 1 0 (digestHalves (statementDigest iv s)).1 →
          LoadHolds rd gen 0 (digestHalves (statementDigest iv s)).2 →
          RelAtInT coreProgram fs cert rd (fun i => i < 2) (fun _ => False) 0 n fn_idx% «main» [] []
            (T iv s w rd))
    (hcnt : ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w →
      ∀ (rd : Reader) (t : Tree), T iv s w rd t → t.Valid coreProgram rd [] [] →
        t.BufsOk coreProgram → ∀ op, cnt t op ≤ (b.instrs op).eval (work s w))
    (hpops : ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w →
      ∀ (rd : Reader) (t : Tree), T iv s w rd t → t.Valid coreProgram rd [] [] →
        SameStreams (t.pops coreProgram rd) (Hints.honestPushes bytecode iv s w))
    (hexact : ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w →
      ∀ (rd : Reader) (t : Tree), T iv s w rd t → t.Valid coreProgram rd [] [] → t.Every (ExactAt coreProgram rd))
    (hwords : ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w →
      Bm iv s w ≤ b.words.eval (work s w)) :
    MainCompletePE fs cert cnt b := by
  intro iv s w hrel hlim hok hbs
  obtain ⟨n, L, hnB, hW, hab, hD, hR⟩ := hmain iv s w hrel hlim hok
  have hw := hwords iv s w hrel hlim
  have h28 := words_le_of_size hbs
  refine ⟨n, L, Functions.Main.lConsistent_of_pairwise hD, fun q hq => ?_, by omega, by omega,
    fun rd hl hL h0 h1 => ?_⟩
  · have := hW q hq
    have := hab q hq
    omega
  · obtain ⟨t, ⟨hn, hv, hb, hp, ht, hli, -⟩, hT⟩ :=
      hR rd (hl.mono (Memory.twentyThree_le_logMem n)) hL (loadHolds_one h0) (loadHolds_gen h1)
    rw [Nat.zero_add] at hp hli
    exact ⟨t, hn, hv, hb, hp, ht, hli, hcnt iv s w hrel hlim rd t hT hv hb, hpops iv s w hrel hlim rd t hT hv,
      hexact iv s w hrel hlim rd t hT hv⟩

/-- **`main`'s node pops the honest pushes**, its callees' trees popping `q`'s entries, `q` agreeing with the
honest pushes' segments (`MainSegs`). Stated of a tree `t`: elaborating against `main`'s node itself would evaluate
its pops (`SameStreams` unfolds to a `∀`). -/
theorem main_pops_sameStreams {fs SB SK : FnId → ℕ} {Bv : ℕ → ℕ} {Pvs : ℕ → Tree → Prop} {q : MainPops}
    {iv : Digest256} {s : NodeStatement} {w : NodeWitness} {rd : Reader} {σ : Val} {bufs : List ℕ}
    {ks : List Tree} {t : Tree} (ht : t = Memory.Tree.node fn_idx% «main» σ bufs ks) (hlim : GuestLimits s w)
    (hv : t.Valid coreProgram rd [] [])
    (hMV : Functions.Main.MVals rd σ (hm fs 0 iv s w))
    (hT : KidsT (Functions.Main.mCalls σ (hm fs 0 iv s w))
      ((fun _ => True) :: mTsR (hm fs 0 iv s w) (mainPredsHP fs SB SK Bv Pvs iv s w q).withExact rd) ks)
    (hc : calls (Functions.Main.mEvs σ) = Functions.Main.mCalls σ (hm fs 0 iv s w)) (hg : MainSegs fs iv s w q rd) :
    SameStreams (t.pops coreProgram rd) (Hints.honestPushes bytecode iv s w) := by
  subst ht
  have e := @main_tree_popsR rd σ (hm fs 0 iv s w) (hData_bounds hlim fs 0) bufs ks hv hMV
    ((mainPredsH iv s w (hDvNH w) Pvs).withTotal fs (mainBsH fs SB SK Bv s w)) q (Functions.Main.kidsT_dropExact hT) hc
  have e2 := main_pops_honest fs 0 hlim rfl rfl hg.cx hg.cs hg.d0 hg.d1 hg.r2 hg.r3 hg.da hg.kids hg.agg
  -- `SameStreams` unfolds to a `∀`: kept opaque here, `trans` would otherwise evaluate `main`'s pops.
  revert e e2
  generalize (Memory.Tree.node fn_idx% «main» σ bufs ks).pops coreProgram rd = P
  generalize Hints.honestPushes bytecode iv s w = H
  exact fun e e2 => e.trans e2

/-- **`main` is complete within the budget `b`, with its pops, every node exact**: route S's callees in `MainPopsS`,
route R's in `MainGoalsRR` and those with computed hints also in `MainGoalsRE`. -/
theorem mainComplete_of_mainPE (fs : FnId → ℕ) (cert : FnId → V → ℕ) (cnt : Tree → Opcode → ℕ)
    (b : Budget) {SB SK : FnId → ℕ} {Pvs : NodeWitness → ℕ → Tree → Prop} {Bvf : ℕ → ℕ → ℕ}
    {Q : Digest256 → NodeStatement → NodeWitness → MainPops}
    (ω : Opcode → FnId → ℕ) (jt : Opcode → ℕ) (H : ∀ op, MainCounts (ω op) fs)
    (hfs : 2 ≤ fs fn_idx% «main») (hS : MainStatics fs SB SK)
    (hPS : ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w → ChildrenOk bytecode iv w →
      MainPopsS fs 0 iv s w (Q iv s w))
    (hR : ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w → ChildrenOk bytecode iv w →
      MainGoalsRR fs cert 0 iv s w SK (mainPredsHP fs SB SK (childBv Bvf w) (Pvs w) iv s w (Q iv s w))
        (mainBsH fs SB SK (childBv Bvf w) s w))
    (hRE : ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w → ChildrenOk bytecode iv w →
      MainGoalsRE fs cert 0 iv s w SK (mainPredsHP fs SB SK (childBv Bvf w) (Pvs w) iv s w (Q iv s w))
        (mainBsH fs SB SK (childBv Bvf w) s w))
    (hag : ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w → (hm fs 0 iv s w).nc ≠ 0 →
      CompleteAtDTBR fs cert 20 fn_idx% «aggregate_claims» (Functions.Main.hLmain fs 0 iv s w)
        [gen ^ (hm fs 0 iv s w).nc, (hm fs 0 iv s w).a394, (hm fs 0 iv s w).a400,
          (hm fs 0 iv s w).a406, (hm fs 0 iv s w).a417, (hm fs 0 iv s w).et * LeanVM.Guest.word 133823759239872512 0]
        (Functions.Returns []) (mainPredsHP fs SB SK (childBv Bvf w) (Pvs w) iv s w (Q iv s w)).withExact.Pa
        (mainBsH fs SB SK (childBv Bvf w) s w).Ba)
    (hseg : ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w → ∀ rd, MainSegs fs iv s w (Q iv s w) rd)
    (hcnt : ∀ (rd : Reader) (t : Tree), t.Valid coreProgram rd [] [] → ∀ op,
      cnt t op ≤ t.weight (ω op) + jt op)
    (Kx Ks Kd K5 : Opcode → NodeStatement → NodeWitness → ℕ)
    (hx : ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w → ∀ op (rd : Reader)
      (t : Tree) (args rets : List E), t.name = fn_idx% «claim_list_digest» →
      t.Valid coreProgram rd args rets → t.BufsOk coreProgram →
      (mainPredsH iv s w (hDvNH w) (Pvs w)).Px t → t.weight (ω op) ≤ Kx op s w)
    (hs : ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w → ∀ op (rd : Reader)
      (t : Tree) (args rets : List E), t.name = fn_idx% «claim_list_digest» →
      t.Valid coreProgram rd args rets → t.BufsOk coreProgram →
      (mainPredsH iv s w (hDvNH w) (Pvs w)).Ps t → t.weight (ω op) ≤ Ks op s w)
    (hd : ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w → (hm fs 0 iv s w).nd = 1 →
      ∀ op (rd : Reader) (t : Tree) (args rets : List E), t.name = fn_idx% «da_verify» →
      t.Valid coreProgram rd args rets → t.BufsOk coreProgram →
      (mainPredsH iv s w (hDvNH w) (Pvs w)).Pd t → t.weight (ω op) ≤ Kd op s w)
    (h5 : ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w → ∀ op (rd : Reader)
      (t : Tree) (args rets : List E), t.name = (fn_idx% main_loop4) → t.Valid coreProgram rd args rets →
      t.BufsOk coreProgram → (mainPredsH iv s w (hDvNH w) (Pvs w)).T5 t →
        t.weight (ω op) ≤ K5 op s w)
    (hwords : ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w →
      Bmain fs SB SK (childBv Bvf w) 0 iv s w ≤ b.words.eval (work s w))
    (hinstrs : ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w → ∀ op,
      mainCount (H op) (hm fs 0 iv s w) (Kx op s w) (Ks op s w) (Kd op s w) (K5 op s w) +
        jt op ≤ (b.instrs op).eval (work s w)) :
    MainCompletePE fs cert cnt b := by
  refine mainComplete_of_boundsPE fs cert cnt b
    (fun iv s w rd t => ∃ σ bufs ks, t = .node fn_idx% «main» σ bufs ks ∧
      Functions.Main.MVals rd σ (hm fs 0 iv s w) ∧
      KidsT (Functions.Main.mCalls σ (hm fs 0 iv s w))
        ((fun _ => True) :: mTsR (hm fs 0 iv s w)
          (mainPredsHP fs SB SK (childBv Bvf w) (Pvs w) iv s w (Q iv s w)).withExact rd) ks ∧
      calls (Functions.Main.mEvs σ) = Functions.Main.mCalls σ (hm fs 0 iv s w) ∧ bufs = Functions.Main.mSizes (hData iv s w))
    (fun iv s w => Bmain fs SB SK (childBv Bvf w) 0 iv s w) hfs ?_ ?_ ?_ ?_ hwords
  · intro iv s w hrel hlim hok
    obtain ⟨n, L, hn, hW, hab, hD, -, hR⟩ := main_honest_budgetBRE bytecode_length hrel hlim
      hS (hPS iv s w hrel hlim hok) ((hR iv s w hrel hlim hok).withExact (hRE iv s w hrel hlim hok) (hag iv s w hrel hlim))
    exact ⟨n, L, hn, hW, fun q hq => by simpa using hab q hq, hD, hR⟩
  · intro iv s w hrel hlim rd t hTt hv hb op
    obtain ⟨σ, bufs, ks, ht, hMV, hT, hc, -⟩ := hTt
    subst ht
    have hw := main_weight_count (H op) (Kx op s w) (Ks op s w) (Kd op s w) (K5 op s w)
      (hx iv s w hrel hlim op) (hs iv s w hrel hlim op)
      (fun h1 => hd iv s w hrel hlim h1 op) (h5 iv s w hrel hlim op) hv hb hc hMV
      (hData_bounds hlim fs 0) (kidsT_imp (Functions.Main.kidsT_dropExact hT) (mTsR_imp _ _ _ rd))
    have := hcnt rd _ hv op
    have := hinstrs iv s w hrel hlim op
    omega
  · intro iv s w hrel hlim rd t hTt hv
    obtain ⟨σ, bufs, ks, ht, hMV, hT, hc, -⟩ := hTt
    exact main_pops_sameStreams ht hlim hv hMV hT hc (hseg iv s w hrel hlim rd)
  · intro iv s w hrel hlim rd t hTt hv
    obtain ⟨σ, bufs, ks, rfl, -, hT, hc, -⟩ := hTt
    exact Functions.Main.main_every hv hT hc

/-- **`main` is complete within `mainBudget`, with its pops, every node exact.** -/
theorem mainComplete_budgetPE (fs : FnId → ℕ) (cert : FnId → V → ℕ) (cnt : Tree → Opcode → ℕ)
    {SB SK : FnId → ℕ} {Pvs : NodeWitness → ℕ → Tree → Prop} {Bvf : ℕ → ℕ → ℕ}
    {Q : Digest256 → NodeStatement → NodeWitness → MainPops}
    (ω : Opcode → FnId → ℕ) (jt : Opcode → ℕ) (H : ∀ op, MainCounts (ω op) fs)
    (hfs : 2 ≤ fs fn_idx% «main») (hS : MainStatics fs SB SK)
    (hPS : ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w → ChildrenOk bytecode iv w →
      MainPopsS fs 0 iv s w (Q iv s w))
    (hR : ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w → ChildrenOk bytecode iv w →
      MainGoalsRR fs cert 0 iv s w SK (mainPredsHP fs SB SK (childBv Bvf w) (Pvs w) iv s w (Q iv s w))
        (mainBsH fs SB SK (childBv Bvf w) s w))
    (hRE : ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w → ChildrenOk bytecode iv w →
      MainGoalsRE fs cert 0 iv s w SK (mainPredsHP fs SB SK (childBv Bvf w) (Pvs w) iv s w (Q iv s w))
        (mainBsH fs SB SK (childBv Bvf w) s w))
    (hag : ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w → (hm fs 0 iv s w).nc ≠ 0 →
      CompleteAtDTBR fs cert 20 fn_idx% «aggregate_claims» (Functions.Main.hLmain fs 0 iv s w)
        [gen ^ (hm fs 0 iv s w).nc, (hm fs 0 iv s w).a394, (hm fs 0 iv s w).a400,
          (hm fs 0 iv s w).a406, (hm fs 0 iv s w).a417, (hm fs 0 iv s w).et * LeanVM.Guest.word 133823759239872512 0]
        (Functions.Returns []) (mainPredsHP fs SB SK (childBv Bvf w) (Pvs w) iv s w (Q iv s w)).withExact.Pa
        (mainBsH fs SB SK (childBv Bvf w) s w).Ba)
    (hseg : ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w → ∀ rd, MainSegs fs iv s w (Q iv s w) rd)
    (hcnt : ∀ (rd : Reader) (t : Tree), t.Valid coreProgram rd [] [] → ∀ op,
      cnt t op ≤ t.weight (ω op) + jt op) (c5 s5 : Opcode → ℕ) (v5 : Opcode → ℕ → ℕ → ℕ)
    (h5 : ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w → ∀ op (rd : Reader)
      (t : Tree) (args rets : List E), t.name = (fn_idx% main_loop4) → t.Valid coreProgram rd args rets →
      t.BufsOk coreProgram → (mainPredsH iv s w (hDvNH w) (Pvs w)).T5 t →
        t.weight (ω op) ≤ l5Lin (c5 op) (s5 op) (v5 op) (work s w)) :
    MainCompletePE fs cert cnt (mainBudget fs SB SK Bvf ω H c5 s5 v5 jt) :=
  mainComplete_of_mainPE fs cert cnt _ ω jt H hfs hS hPS hR hRE hag hseg hcnt
    (fun op s _ => (H op).clA + (H op).clS * s.claims.xmss.length)
    (fun op s _ => (H op).clA + (H op).clS * s.claims.sphincs.length)
    (fun op s w => (H op).dvA + (H op).dvR * (work s w).rawDaRows +
      (H op).dvP * (work s w).rawDaPad)
    (fun op s w => l5Lin (c5 op) (s5 op) (v5 op) (work s w))
    (fun _ s _ _ hl op rd t args rets hn hv hb hT =>
      clHonest_weight (H op) (n := s.claims.xmss.length) (claims_lt hl).1 rd t args rets
        hn hv hb hT)
    (fun _ s _ _ hl op rd t args rets hn hv hb hT =>
      clHonest_weight (H op) (n := s.claims.sphincs.length) (claims_lt hl).2 rd t args
        rets hn hv hb hT)
    (fun _ _ _ hr _ hnd op rd t args rets hn hv hb hT =>
      dvNH_weight (H op) hr hnd rd t args rets hn hv hb hT) h5
    (fun _ _ _ hr hl => Functions.Main.Bmain_le fs SB SK Bvf hS.dv.tk hr hl)
    (fun _ _ _ _ hl op => mainCount_le (H op) (c5 op) (s5 op) (v5 op) (jt op) hl)

end
end LeanVM.Guest.Budget

/-!
# `main` within the deployed budget, every node exact

`MainExactHyp` (`ClosedDefs.lean`): at the deployed instance, `main_loop2`, `main_loop3` and the children's loop complete by
trees of their predicates whose every node is exact (`MainGoalsRE`).
`mainCompletePE_deployed`: `MainCompletePE` within the deployed budget, from it; `aggregate_claims` by `mainGoalsRR_agE`, the other callees exact for free, the children's
loop's route R form its E form's.

`MainExactHypL5`: `MainExactHyp`'s children's loop alone. `mainExactHyp_of_l5`: `main_loop2` is exact for free
(`main_loop2_exactFree`, checked by chunks) and `main_loop3` by `mainGoalsRE_l4`, so `MainExactHyp` follows.

`VsExactHyp`: each child's `verify_sub` call at the deployed instance by a tree also exact; `mainExactHypL5_of_vs`:
`MainExactHypL5` from it (`mainGoalsRR_l5E`); `vsExactHyp`: `VsExactHyp` holds (`verifySubGoalsTBR_deployedE`);
`mainExactHypL5`: so `MainExactHypL5` holds.
-/

namespace LeanVM.Guest.Budget

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Node LeanVM.Protocol LeanVM.Protocol.KeccakHash Common.KeccakHash
open Common.Parameters
open Common.Parameters (gen)
open LeanVM.Guest.End (bytecode bytecode_length)
open LeanVM.Guest.Functions.Main (VerifySubGoalsTBR ChildListGoalsTBR hKid hMonoX hMonoS xPlan sPlan MainPops pvH
  verifySubGoalsTBR_deployedE)
open LeanVM.Guest.Functions.VerifySub (vsBoundAt vkBound)
open Common

@[expose] public section

/-- **`main` is complete within the deployed budget with its pops, every node exact**, given the E forms of
`main_loop2`, `main_loop3` and the children's loop (`MainExactHyp`). -/
theorem mainCompletePE_deployed (hE : MainExactHyp) :
    MainCompletePE BytecodeLevel.fs BytecodeLevel.cert BytecodeLevel.cnt (deployedBudget (vsBoundAt Count.vsWordsOs vkBound)) :=
  mainComplete_budgetPE BytecodeLevel.fs BytecodeLevel.cert BytecodeLevel.cnt (Pvs := deployedVsT) (Q := mainPopsD)
    (BytecodeLevel.ωArm BytecodeLevel.xmssArmC) BytecodeLevel.jtSets Count.mainCounts (BytecodeLevel.two_le_fs _)
    Count.mainStatics
    (fun _ _ _ _ hl _ => ⟨Functions.Main.mainPopsS_l1 hl fun _ => rfl, Functions.Main.mainPopsS_l2 hl fun _ => rfl⟩)
    (fun _ _ _ hr hl hok =>
      { clx := Functions.Main.mainGoalClXR hl Count.mainStatics fun _ => rfl
        cls := Functions.Main.mainGoalClSR hl Count.mainStatics fun _ => rfl
        l3 := Functions.Main.mainGoalsRR_l3 hr hl Count.mainStatics.main fun _ => rfl
        l4 := Functions.Main.mainGoalsRR_l4 hr hl Count.mainStatics.main fun _ => rfl
        dv := Functions.Main.mainGoalsRR_dv BytecodeLevel.fs BytecodeLevel.cert 0 hr BytecodeLevel.runsFit Count.mainStatics fun _ => rfl
        l5 := fun h0 => ((hE _ _ _ hr hl hok).l5 h0).mono le_rfl fun _ _ h => h.1
        ag := Functions.Main.mainGoalsRR_ag BytecodeLevel.fs BytecodeLevel.cert 0 bytecode_length hr hl BytecodeLevel.runsFit BytecodeLevel.runsInj Count.mainStatics fun _ => rfl })
    hE (fun _ _ _ hr hl => Functions.Main.mainGoalsRR_agE BytecodeLevel.fs BytecodeLevel.cert 0 bytecode_length hr hl BytecodeLevel.runsFit BytecodeLevel.runsInj Count.mainStatics fun _ => rfl)
    (fun _ _ _ hr hl rd =>
      ⟨Functions.Main.mainSegs_cx (fun _ => rfl) rd, Functions.Main.mainSegs_cs (fun _ => rfl) rd,
        Functions.Main.mainSegs_d0 (fun _ => rfl) rd, Functions.Main.mainSegs_d1 (fun _ => rfl) rd,
        Functions.Main.mainSegs_r2 hr (fun _ => rfl) rd, Functions.Main.mainSegs_r3 hr (fun _ => rfl) rd,
        Functions.Main.mainSegs_da hr (fun _ => rfl) rd, Functions.Main.mainSegs_kids hl (fun _ => rfl) rd,
        Functions.Main.mainSegs_agg (fun _ => rfl) rd⟩)
    (BytecodeLevel.cnt_le_weight_arm BytecodeLevel.xmssArmC BytecodeLevel.xmssArmC_spec) l5C ccS vsCnt
    fun _ _ _ _ hl op _ _ _ _ _ hv hb hT =>
      l5_honest_weight_le op hl (fun _ hc _ _ _ _ hP hv hb => by
        obtain ⟨-, h20, h30, d, hd, hF⟩ := hP hc
        exact vs_weight_le_deployed op h20 h30 hd hF hv hb) hv hb hT

/-- **The children's loop, every node exact**: `MainExactHyp`'s field still open, at the deployed instance. -/
def MainExactHypL5 : Prop :=
  ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w → ChildrenOk bytecode iv w →
    (Functions.Main.hm BytecodeLevel.fs 0 iv s w).nc ≠ 0 →
    Functions.CompleteAtDTBR BytecodeLevel.fs BytecodeLevel.cert 23 fn_idx% «main_loop4» (Functions.Main.hLmain BytecodeLevel.fs 0 iv s w)
      [1, gen ^ (Functions.Main.hm BytecodeLevel.fs 0 iv s w).nc, (Functions.Main.hm BytecodeLevel.fs 0 iv s w).a409,
        (Functions.Main.hm BytecodeLevel.fs 0 iv s w).a77, (Functions.Main.hm BytecodeLevel.fs 0 iv s w).a117,
        gen ^ ((Functions.Main.hm BytecodeLevel.fs 0 iv s w).nlx + (Functions.Main.hm BytecodeLevel.fs 0 iv s w).nxd),
        (Functions.Main.hm BytecodeLevel.fs 0 iv s w).a80,
        (Functions.Main.hm BytecodeLevel.fs 0 iv s w).a117 *
          gen ^ ((Functions.Main.hm BytecodeLevel.fs 0 iv s w).nlx + (Functions.Main.hm BytecodeLevel.fs 0 iv s w).nxd),
        gen ^ ((Functions.Main.hm BytecodeLevel.fs 0 iv s w).nls + (Functions.Main.hm BytecodeLevel.fs 0 iv s w).nsd),
        (Functions.Main.hm BytecodeLevel.fs 0 iv s w).a406, (Functions.Main.hm BytecodeLevel.fs 0 iv s w).aDa,
        (digestHalves (Functions.Main.hm BytecodeLevel.fs 0 iv s w).iv).1, (digestHalves (Functions.Main.hm BytecodeLevel.fs 0 iv s w).iv).2,
        (Functions.Main.hm BytecodeLevel.fs 0 iv s w).a394, (Functions.Main.hm BytecodeLevel.fs 0 iv s w).et,
        (Functions.Main.hm BytecodeLevel.fs 0 iv s w).a400] (Functions.Returns [])
      (Functions.Main.mainPredsHP BytecodeLevel.fs Count.wSB Count.wSK (Functions.Main.childBv (vsBoundAt Count.vsWordsOs vkBound) w)
        (deployedVsT w) iv s w (mainPopsD iv s w)).withExact.P5
      (Functions.Main.mainBsH BytecodeLevel.fs Count.wSB Count.wSK (Functions.Main.childBv (vsBoundAt Count.vsWordsOs vkBound) w) s w).B5

/-- **`MainExactHyp` from the children's loop alone**: `main_loop2` exact for free, `main_loop3` by
`mainGoalsRE_l4`. -/
theorem mainExactHyp_of_l5 (h : MainExactHypL5) : MainExactHyp := fun iv s w hr hl hok =>
  { l3 := fun h0 => (Functions.Main.mainGoalsRR_l3 hr hl Count.mainStatics.main (fun _ => rfl) h0).andEvery
      (Functions.everyOn_exact main_loop2_exactFree)
    l4 := Functions.Main.mainGoalsRE_l4 hr hl Count.mainStatics.main fun _ => rfl
    l5 := h iv s w hr hl hok }

/-- **Each child's `verify_sub` call at the deployed instance, every node exact**: `verifySubGoalsTBR_deployedE`'s trees
also exact on the memory. -/
def VsExactHyp : Prop :=
  ∀ iv s w, NodeRelation bytecode iv s w → ChildrenOk bytecode iv w →
    VerifySubGoalsTBR BytecodeLevel.fs BytecodeLevel.cert 0 iv s w
      (fun rd c t ↦ (deployedVsT w c t ∧ SameStreams (t.pops coreProgram rd) (pvH bytecode iv w c)) ∧
        t.Every (ExactAt coreProgram rd))
      (Functions.Main.childBv (vsBoundAt Count.vsWordsOs vkBound) w)

/-- **The children's loop, every node exact**, given each child's `verify_sub` call's trees exact. -/
theorem mainExactHypL5_of_vs (h : VsExactHyp) : MainExactHypL5 := fun iv s w hr hl hok =>
  Functions.Main.mainGoalsRR_l5E bytecode_length hr hl Count.mainStatics (h iv s w hr hok)
    (childListPopsHyp _ _ _ hr hl) fun _ => rfl

/-- **Each child's `verify_sub` call at the deployed instance, every node exact.** -/
theorem vsExactHyp : VsExactHyp :=
  fun _ _ _ hr hok => Functions.Main.verifySubGoalsTBR_deployedE hr hok

/-- **The children's loop, every node exact.** -/
theorem mainExactHypL5 : MainExactHypL5 := mainExactHypL5_of_vs vsExactHyp

end
end LeanVM.Guest.Budget
