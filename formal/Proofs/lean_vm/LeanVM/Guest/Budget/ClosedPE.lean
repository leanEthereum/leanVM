/-
  LeanVM.Guest.Budget.ClosedPE

  `main` within the deployed budget with its tree's pops and every node exact (`MainCompletePE`), given the E forms
  of the families still open.

  `main` within the deployed budget, its tree's pops the honest pushes and every node of it exact on the memory.
-/

module

import LeanVM.Guest.Budget.ClosedP
import LeanVM.Guest.B1.Main.MainRawE
import LeanVM.Guest.B1.Main.MergeGoals
public import LeanVM.Guest.Budget.MergeCount
import LeanVM.Guest.Exact.MainRawX
import LeanVM.Guest.B1.Main.KidLoopsE
import LeanVM.Guest.B1.Main.VsDeployedE
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.Budget.DeployedBudget
public import LeanVM.Guest.Budget.ClosedDefs
public import LeanVM.Guest.B1.VerifySub.DeployedRuns
public import LeanVM.Guest.B1.Main.MainGoalsKidStTBR
import LeanVM.Guest.B1.Main.MainGoalsClR
import LeanVM.Guest.Count.Instances
import LeanVM.Guest.Budget.BoundedE
import LeanVM.Guest.Start
public import LeanVM.Guest.Budget.FinalP
public import LeanVM.Guest.B1.Main.MainHonestE
public import LeanVM.Guest.Budget.Final
import Clean.Circuit.Basic

/-!
# `main` within the budget, with its pops, every node exact

`MainCompletePE`: `main` complete within the budget by a tree popping `Hints.honestPushes`, stream by stream
(`SameStreams`), and `Every (ExactAt …)` on the memory. `mainComplete_of_boundsPE`: `MainCompletePE` from
`main`'s completeness within a words bound, its tree's counts, pops and exactness. `mainComplete_of_mainPE`:
from `main_honest_budgetBRE` (route S `MainPopsS`, route R `MainGoalsRR`, the callees with computed hints also
in their E forms, `MainGoalsRE` and `aggregate_claims`'), the callees' entries against their segments
(`MainSegs`), `main`'s node exact by `main_every`. `mainComplete_budgetPE`: within `mainBudget`.
-/

namespace LeanVM.Guest.Budget

open LeanVM.Core LeanVM.Guest.Completeness
open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Node LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Guest.End (Budget work hdrOf bytecode bytecode_length words_le_of_size)
open LeanVM.Guest.B1 (LowDef DisjL Within CompleteAtDTBR)
open LeanVM.Guest.B1.Main (Bmain mainBsH hm hData mainPredsH hDvNH MainStatics hData_bounds childBv
  MainPops MainPopsS MainGoalsRR MainGoalsRE mainPredsHP main_honest_budgetBRE main_tree_popsR mTsR_imp mTsR
  main_pops_honest childSeg daSeg LConsistent Layout MemL)
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- **`main` complete within the budget**: by a tree that pops the honest pushes, stream by stream, and is
exact at every node on the memory. -/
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

theorem loadHolds_one {rd : Reader} {x : E} (h : rd 1 = some x) : LoadHolds rd 1 0 x := by
  rw [one_eq_ofK]
  refine ⟨(isInK_iff _).mpr ⟨_, rfl⟩, ?_⟩
  rw [B1.Main.addr_ofK]
  simpa [Parameters.addressOfIndex] using h

theorem loadHolds_gen {rd : Reader} {x : E} (h : rd g = some x) : LoadHolds rd gen 0 x := by
  have e : gen = ofK (addressOfIndex 1) := by rw [← Value.gen_pow_eq_ofK, pow_one]
  rw [e]
  refine ⟨(isInK_iff _).mpr ⟨_, rfl⟩, ?_⟩
  rw [B1.Main.addr_ofK]
  simpa [Parameters.addressOfIndex] using h

/-- **`MainCompletePE` from `main`'s completeness within a words bound, its tree's counts, pops and exactness.** -/
theorem mainComplete_of_boundsPE (fs : FnId → ℕ) (cert : FnId → V → ℕ)
    (cnt : Tree → Opcode → ℕ) (b : Budget)
    (T : Digest256 → NodeStatement → NodeWitness → Reader → Tree → Prop) (Bm : Digest256 → NodeStatement → NodeWitness → ℕ)
    (hfs : 2 ≤ fs fn_idx% «main»)
    (hmain : ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w → ChildrenOk bytecode iv w →
      ∃ (n : ℕ) (L : B1.Main.Layout), n ≤ Bm iv s w ∧ Within L 0 n ∧ (∀ q ∈ L, fs fn_idx% «main» ≤ q.1) ∧
        DisjL L ∧ ∀ rd, LowDef 23 rd → B1.Main.MemL rd L →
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
  refine ⟨n, L, B1.Main.lConsistent_of_pairwise hD, fun q hq => ?_, by omega, by omega,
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
theorem main_pops_sameStreams {fs SB SK : FnId → ℕ} {Bw Bv Bm : ℕ → ℕ} {Pws Pvs Pms : ℕ → Tree → Prop} {q : MainPops}
    {iv : Digest256} {s : NodeStatement} {w : NodeWitness} {rd : Reader} {σ : Val} {bufs : List ℕ}
    {ks : List Tree} {t : Tree} (ht : t = Memory.Tree.node fn_idx% «main» σ bufs ks) (hlim : GuestLimits s w)
    (hv : t.Valid coreProgram rd [] [])
    (hMV : B1.Main.MVals rd σ (hm fs 0 iv s w))
    (hT : KidsT (B1.Main.mCalls σ (hm fs 0 iv s w))
      ((fun _ => True) :: mTsR (hm fs 0 iv s w) (mainPredsHP fs SB SK Bw Bv Bm Pws Pvs Pms iv s w q).withExact rd) ks)
    (hc : calls (B1.Main.mEvs σ) = B1.Main.mCalls σ (hm fs 0 iv s w)) (hg : MainSegs fs iv s w q rd) :
    SameStreams (t.pops coreProgram rd) (Hints.honestPushes bytecode iv s w) := by
  subst ht
  have e := main_tree_popsR (m := hm fs 0 iv s w) (hData_bounds hlim fs 0) hv hMV
    ((mainPredsH iv s w (hDvNH w) Pws Pvs Pms).withTotal fs (mainBsH fs SB SK Bw Bv Bm s w)) q (B1.Main.kidsT_dropExact hT) hc
  have e2 := main_pops_honest (bytecode := bytecode) (iv := iv) fs 0 rfl rfl hg.cx hg.cs hg.cp hg.d0 hg.d1 hg.dc
    hg.r2 hg.r3 hg.rp hg.da hg.kids hg.mg hg.agg
  -- `SameStreams` unfolds to a `∀`: kept opaque here, `trans` would otherwise evaluate `main`'s pops.
  revert e e2
  generalize (Memory.Tree.node fn_idx% «main» σ bufs ks).pops coreProgram rd = P
  generalize Hints.honestPushes bytecode iv s w = H
  exact fun e e2 => e.trans e2

/-- **`main` is complete within the budget `b`, with its pops, every node exact**: route S's callees in `MainPopsS`,
route R's in `MainGoalsRR` and those with computed hints also in `MainGoalsRE`. -/
theorem mainComplete_of_mainPE (fs : FnId → ℕ) (cert : FnId → V → ℕ) (cnt : Tree → Opcode → ℕ)
    (b : Budget) {SB SK : FnId → ℕ} {Pws Pms : NodeStatement → NodeWitness → ℕ → Tree → Prop}
    {Bw Bmg : NodeStatement → NodeWitness → ℕ → ℕ} {Pvs : NodeWitness → ℕ → Tree → Prop} {Bvf : ℕ → ℕ → ℕ}
    {Q : Digest256 → NodeStatement → NodeWitness → MainPops}
    (ω : Opcode → FnId → ℕ) (jt : Opcode → ℕ) (H : ∀ op, MainCounts (ω op) fs)
    (hfs : 2 ≤ fs fn_idx% «main»)
    (het : B1.Main.EtPlaced fs cert) (hS : MainStatics fs SB SK)
    (hPS : ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w → ChildrenOk bytecode iv w →
      MainPopsS fs 0 iv s w (Q iv s w))
    (hR : ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w → ChildrenOk bytecode iv w →
      MainGoalsRR fs cert 0 iv s w SK
        (mainPredsHP fs SB SK (Bw s w) (childBv Bvf w) (Bmg s w) (Pws s w) (Pvs w) (Pms s w) iv s w (Q iv s w))
        (mainBsH fs SB SK (Bw s w) (childBv Bvf w) (Bmg s w) s w))
    (hRE : ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w → ChildrenOk bytecode iv w →
      MainGoalsRE fs cert 0 iv s w SK
        (mainPredsHP fs SB SK (Bw s w) (childBv Bvf w) (Bmg s w) (Pws s w) (Pvs w) (Pms s w) iv s w (Q iv s w))
        (mainBsH fs SB SK (Bw s w) (childBv Bvf w) (Bmg s w) s w))
    (hag : ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w → (hm fs 0 iv s w).nc ≠ 0 →
      CompleteAtDTBR fs cert 20 fn_idx% «aggregate_claims» (B1.Main.hLmain fs 0 iv s w)
        [gen ^ (hm fs 0 iv s w).nc, (hm fs 0 iv s w).a394, (hm fs 0 iv s w).a400,
          (hm fs 0 iv s w).a406, (hm fs 0 iv s w).a417]
        (B1.Returns [])
        (mainPredsHP fs SB SK (Bw s w) (childBv Bvf w) (Bmg s w) (Pws s w) (Pvs w) (Pms s w) iv s w (Q iv s w)).withExact.Pa
        (mainBsH fs SB SK (Bw s w) (childBv Bvf w) (Bmg s w) s w).Ba)
    (hseg : ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w → ∀ rd, MainSegs fs iv s w (Q iv s w) rd)
    (hcnt : ∀ (rd : Reader) (t : Tree), t.Valid coreProgram rd [] [] → ∀ op,
      cnt t op ≤ t.weight (ω op) + jt op)
    (Kx Ks Kp Kd Kr K5 K6 Km : Opcode → NodeStatement → NodeWitness → ℕ)
    (hx : ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w → ∀ op (rd : Reader)
      (t : Tree) (args rets : List E), t.name = fn_idx% «claim_list_digest» →
      t.Valid coreProgram rd args rets → t.BufsOk coreProgram →
      (mainPredsH iv s w (hDvNH w) (Pws s w) (Pvs w) (Pms s w)).Px t → t.weight (ω op) ≤ Kx op s w)
    (hs : ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w → ∀ op (rd : Reader)
      (t : Tree) (args rets : List E), t.name = fn_idx% «claim_list_digest» →
      t.Valid coreProgram rd args rets → t.BufsOk coreProgram →
      (mainPredsH iv s w (hDvNH w) (Pws s w) (Pvs w) (Pms s w)).Ps t → t.weight (ω op) ≤ Ks op s w)
    (hp : ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w → ∀ op (rd : Reader)
      (t : Tree) (args rets : List E), t.name = fn_idx% «claim_list_digest» →
      t.Valid coreProgram rd args rets → t.BufsOk coreProgram →
      (mainPredsH iv s w (hDvNH w) (Pws s w) (Pvs w) (Pms s w)).Pp t → t.weight (ω op) ≤ Kp op s w)
    (hd : ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w → (hm fs 0 iv s w).nd = 1 →
      ∀ op (rd : Reader) (t : Tree) (args rets : List E), t.name = fn_idx% «da_verify» →
      t.Valid coreProgram rd args rets → t.BufsOk coreProgram →
      (mainPredsH iv s w (hDvNH w) (Pws s w) (Pvs w) (Pms s w)).Pd t → t.weight (ω op) ≤ Kd op s w)
    (hr : ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w → ∀ op (rd : Reader)
      (t : Tree) (args rets : List E), t.name = (fn_idx% main_loop5) → t.Valid coreProgram rd args rets →
      t.BufsOk coreProgram → (mainPredsH iv s w (hDvNH w) (Pws s w) (Pvs w) (Pms s w)).Tr t →
        t.weight (ω op) ≤ Kr op s w)
    (h5 : ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w → ∀ op (rd : Reader)
      (t : Tree) (args rets : List E), t.name = (fn_idx% main_loop7) → t.Valid coreProgram rd args rets →
      t.BufsOk coreProgram → (mainPredsH iv s w (hDvNH w) (Pws s w) (Pvs w) (Pms s w)).T5 t →
        t.weight (ω op) ≤ K5 op s w)
    (h6 : ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w → ∀ op (rd : Reader)
      (t : Tree) (args rets : List E), t.name = (fn_idx% main_loop8) → t.Valid coreProgram rd args rets →
      t.BufsOk coreProgram → (mainPredsH iv s w (hDvNH w) (Pws s w) (Pvs w) (Pms s w)).T6 t →
        t.weight (ω op) ≤ K6 op s w)
    (hmg : ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w → ∀ op (rd : Reader)
      (t : Tree) (args rets : List E), t.name = (fn_idx% main_loop9) → t.Valid coreProgram rd args rets →
      t.BufsOk coreProgram → (mainPredsH iv s w (hDvNH w) (Pws s w) (Pvs w) (Pms s w)).Tm t →
        t.weight (ω op) ≤ Km op s w)
    (hwords : ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w →
      Bmain fs SB SK (Bw s w) (childBv Bvf w) (Bmg s w) 0 iv s w ≤ b.words.eval (work s w))
    (hinstrs : ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w → ∀ op,
      mainCount (H op) (hm fs 0 iv s w) (Kx op s w) (Ks op s w) (Kp op s w) (Kd op s w) (Kr op s w) (K5 op s w)
        (K6 op s w) (Km op s w) + jt op ≤ (b.instrs op).eval (work s w)) :
    MainCompletePE fs cert cnt b := by
  refine mainComplete_of_boundsPE fs cert cnt b
    (fun iv s w rd t => ∃ σ bufs ks, t = .node fn_idx% «main» σ bufs ks ∧
      B1.Main.MVals rd σ (hm fs 0 iv s w) ∧
      KidsT (B1.Main.mCalls σ (hm fs 0 iv s w))
        ((fun _ => True) :: mTsR (hm fs 0 iv s w)
          (mainPredsHP fs SB SK (Bw s w) (childBv Bvf w) (Bmg s w) (Pws s w) (Pvs w) (Pms s w) iv s w (Q iv s w)).withExact rd) ks ∧
      calls (B1.Main.mEvs σ) = B1.Main.mCalls σ (hm fs 0 iv s w) ∧ bufs = B1.Main.mSizes (hData iv s w))
    (fun iv s w => Bmain fs SB SK (Bw s w) (childBv Bvf w) (Bmg s w) 0 iv s w) hfs ?_ ?_ ?_ ?_ hwords
  · intro iv s w hrel hlim hok
    obtain ⟨n, L, hn, hW, hab, hD, -, hR⟩ := main_honest_budgetBRE bytecode_length hrel hlim het
      hS (hPS iv s w hrel hlim hok) ((hR iv s w hrel hlim hok).withExact (hRE iv s w hrel hlim hok) (hag iv s w hrel hlim))
    exact ⟨n, L, hn, hW, fun q hq => by simpa using hab q hq, hD, hR⟩
  · intro iv s w hrel hlim rd t hTt hv hb op
    obtain ⟨σ, bufs, ks, ht, hMV, hT, hc, -⟩ := hTt
    subst ht
    have hw := main_weight_count (H op) (Kx op s w) (Ks op s w) (Kp op s w) (Kd op s w) (Kr op s w) (K5 op s w)
      (K6 op s w) (Km op s w) (hx iv s w hrel hlim op) (hs iv s w hrel hlim op) (hp iv s w hrel hlim op)
      (fun h1 => hd iv s w hrel hlim h1 op) (hr iv s w hrel hlim op) (h5 iv s w hrel hlim op)
      (h6 iv s w hrel hlim op) (hmg iv s w hrel hlim op) hv hb hc hMV
      (hData_bounds hlim fs 0) (kidsT_imp (B1.Main.kidsT_dropExact hT) (mTsR_imp _ _ _ rd))
    have := hcnt rd _ hv op
    have := hinstrs iv s w hrel hlim op
    omega
  · intro iv s w hrel hlim rd t hTt hv
    obtain ⟨σ, bufs, ks, ht, hMV, hT, hc, -⟩ := hTt
    exact main_pops_sameStreams ht hlim hv hMV hT hc (hseg iv s w hrel hlim rd)
  · intro iv s w hrel hlim rd t hTt hv
    obtain ⟨σ, bufs, ks, rfl, -, hT, hc, -⟩ := hTt
    exact B1.Main.main_every hv hT hc

/-- **`main` is complete within `mainBudget`, with its pops, every node exact**, given each raw
leanPCS statement's words `Bw s w j` within `leanPcsW` and `leanPcsWS` per opening proof, and its
tree of the shape of a statement at its claims' sizes. -/
theorem mainComplete_budgetPE (fs : FnId → ℕ) (cert : FnId → V → ℕ) (cnt : Tree → Opcode → ℕ)
    {SB SK : FnId → ℕ} {Pws Pms : NodeStatement → NodeWitness → ℕ → Tree → Prop}
    {Bw Bmg : NodeStatement → NodeWitness → ℕ → ℕ} {Pvs : NodeWitness → ℕ → Tree → Prop} {Bvf : ℕ → ℕ → ℕ}
    {leanPcsW leanPcsWS mergeW : ℕ} {Q : Digest256 → NodeStatement → NodeWitness → MainPops}
    (ω : Opcode → FnId → ℕ) (jt : Opcode → ℕ) (H : ∀ op, MainCounts (ω op) fs)
    (hfs : 2 ≤ fs fn_idx% «main»)
    (het : B1.Main.EtPlaced fs cert) (hS : MainStatics fs SB SK)
    (hPS : ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w → ChildrenOk bytecode iv w →
      MainPopsS fs 0 iv s w (Q iv s w))
    (hR : ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w → ChildrenOk bytecode iv w →
      MainGoalsRR fs cert 0 iv s w SK
        (mainPredsHP fs SB SK (Bw s w) (childBv Bvf w) (Bmg s w) (Pws s w) (Pvs w) (Pms s w) iv s w (Q iv s w))
        (mainBsH fs SB SK (Bw s w) (childBv Bvf w) (Bmg s w) s w))
    (hRE : ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w → ChildrenOk bytecode iv w →
      MainGoalsRE fs cert 0 iv s w SK
        (mainPredsHP fs SB SK (Bw s w) (childBv Bvf w) (Bmg s w) (Pws s w) (Pvs w) (Pms s w) iv s w (Q iv s w))
        (mainBsH fs SB SK (Bw s w) (childBv Bvf w) (Bmg s w) s w))
    (hag : ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w → (hm fs 0 iv s w).nc ≠ 0 →
      CompleteAtDTBR fs cert 20 fn_idx% «aggregate_claims» (B1.Main.hLmain fs 0 iv s w)
        [gen ^ (hm fs 0 iv s w).nc, (hm fs 0 iv s w).a394, (hm fs 0 iv s w).a400,
          (hm fs 0 iv s w).a406, (hm fs 0 iv s w).a417]
        (B1.Returns [])
        (mainPredsHP fs SB SK (Bw s w) (childBv Bvf w) (Bmg s w) (Pws s w) (Pvs w) (Pms s w) iv s w (Q iv s w)).withExact.Pa
        (mainBsH fs SB SK (Bw s w) (childBv Bvf w) (Bmg s w) s w).Ba)
    (hseg : ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w → ∀ rd, MainSegs fs iv s w (Q iv s w) rd)
    (hcnt : ∀ (rd : Reader) (t : Tree), t.Valid coreProgram rd [] [] → ∀ op,
      cnt t op ≤ t.weight (ω op) + jt op) (c5 s5 : Opcode → ℕ) (v5 : Opcode → ℕ → ℕ → ℕ)
    (hBw : ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w → ∀ j (hj : j < w.rawLeanPcs.length),
      Bw s w j ≤ leanPcsW + leanPcsWS * w.rawLeanPcs[j].2.length)
    (hPw : ∀ s w j (hj : j < w.rawLeanPcs.length) (t : Tree), Pws s w j t →
      (statementShp (claimSizes (w.rawLeanPcs[j].2.map (·.claim)))).Holds coreProgram t)
    (hBm : ∀ iv s w, NodeRelation bytecode iv s w → ∀ j, j < (B1.Main.hMergeP s w).length → Bmg s w j ≤ mergeW)
    (hPm : ∀ s w j, j < (B1.Main.hMergeP s w).length → ∀ t : Tree, Pms s w j t →
      (B1.LeanPcs.mergeShp stmtHashShp (B1.Main.hMergeH s w).1.length (B1.Main.hMergeH s w).2.length).Holds
        coreProgram t)
    (h5 : ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w → ∀ op (rd : Reader)
      (t : Tree) (args rets : List E), t.name = (fn_idx% main_loop7) → t.Valid coreProgram rd args rets →
      t.BufsOk coreProgram → (mainPredsH iv s w (hDvNH w) (Pws s w) (Pvs w) (Pms s w)).T5 t →
        t.weight (ω op) ≤ kidStLin (c5 op) (s5 op) (work s w))
    (h6 : ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w → ∀ op (rd : Reader)
      (t : Tree) (args rets : List E), t.name = (fn_idx% main_loop8) → t.Valid coreProgram rd args rets →
      t.BufsOk coreProgram → (mainPredsH iv s w (hDvNH w) (Pws s w) (Pvs w) (Pms s w)).T6 t →
        t.weight (ω op) ≤ kidPfLin (v5 op) (work s w)) :
    MainCompletePE fs cert cnt (mainBudget fs SB SK Bvf leanPcsW leanPcsWS mergeW ω H c5 s5 v5 jt) :=
  mainComplete_of_mainPE fs cert cnt _ ω jt H hfs het hS hPS hR hRE hag hseg hcnt
    (fun op s _ => (H op).clA + (H op).clS * s.claims.xmss.length)
    (fun op s _ => (H op).clA + (H op).clS * s.claims.sphincs.length)
    (fun op s _ => (H op).clA + (H op).clS * s.claims.leanPcs.length)
    (fun op s w => (H op).dvA + (H op).dvR * (work s w).rawDaRows +
      (H op).dvP * (work s w).rawDaPad)
    (fun op s w => (ω op fn_idx% main_loop5 + (H op).leanPcsA) * (work s w).rawLeanPcs +
      (H op).leanPcsS * (work s w).rawLeanPcsOpeningProofs)
    (fun op s w => kidStLin (c5 op) (s5 op) (work s w)) (fun op s w => kidPfLin (v5 op) (work s w))
    (fun op s w => (ω op fn_idx% main_loop9 + (H op).mergeA) * (work s w).merges)
    (fun _ s _ _ hl op rd t args rets hn hv hb hT =>
      clHonest_weight (H op) (n := s.claims.xmss.length) (claims_lt hl).1
        rd t args rets hn hv hb hT)
    (fun _ s _ _ hl op rd t args rets hn hv hb hT =>
      clHonest_weight (H op) (n := s.claims.sphincs.length)
        (claims_lt hl).2.1 rd t args rets hn hv hb hT)
    (fun _ s _ _ hl op rd t args rets hn hv hb hT =>
      clHonest_weight (H op) (n := s.claims.leanPcs.length)
        (claims_lt hl).2.2 rd t args rets hn hv hb hT)
    (fun _ _ _ hr _ hnd op rd t args rets hn hv hb hT =>
      dvNH_weight (H op) hr hnd rd t args rets hn hv hb hT)
    (fun _ s w hr hl op rd t args rets _ hv hb hT =>
      lpHonest_weight (H op) hr hl (hPw s w) rd t args rets hv hb hT) h5 h6
    (fun _ s w hr _ op rd t args rets _ hv hb hT =>
      mgHonest_weight (H op) hr (hPm s w) rd t args rets hv hb hT)
    (fun _ _ _ hr hl => B1.Main.Bmain_le fs SB SK Bvf hS.dv.tk hr hl (hBw _ _ _ hr hl) (hBm _ _ _ hr))
    (fun _ _ _ _ hl op => mainCount_le (H op) (c5 op) (s5 op) (v5 op) (jt op) hl)

end
end LeanVM.Guest.Budget

/-!
# `main` within the deployed budget, every node exact

`MainExactHyp` (`ClosedDefs.lean`): at the deployed instance, `main_loop3`, `main_loop4`, the raw
leanPCS statement's loop and the children's loops complete by trees of their predicates whose every
node is exact (`MainGoalsRE`). `mainCompletePE_deployed`: `MainCompletePE` within the deployed
budget, from it; `aggregate_claims` by `mainGoalsRR_agE`, the other callees exact for free, the raw
leanPCS statement's loop's and the children's loops' route R forms their E forms'; a raw
statement's words and shape by `deployedLeanPcsB_le` and `deployedLeanPcsT_shape`.

`VsExactHyp`: each child's `verify_sub` call at the deployed instance by a tree also exact;
`mainExactHyp_of_vs`: `MainExactHyp` from it and from `verify_lean_pcs_statement`'s completeness on
a raw statement (`LeanPcs.LeanPcsCompleteW`, a hypothesis), `main_loop3` exact for free
(`rawX_exactFree`, checked by chunks), `main_loop4` by `mainGoalsRE_rawS`, the raw leanPCS
statement's loop by `mainGoalsRE_rawP`, the children's loops by `mainGoalsRR_kidStE` and
`mainGoalsRR_kidPfE`; `vsExactHyp`: `VsExactHyp` holds (`verifySubGoalsTBR_deployedE`).
-/

namespace LeanVM.Guest.Budget

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Node LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.End (bytecode bytecode_length)
open LeanVM.Guest.B1.Main (VerifySubGoalsTBR ChildListGoalsTBR hKid hMonoX hMonoS xPlan sPlan MainPops pvH
  verifySubGoalsTBR_deployedE)
open LeanVM.Protocol.Compile (Bytes Proof)
open LeanVM.Guest.B1.VerifySub (vsBoundAt vkBound)

@[expose] public section

/-- **A raw leanPCS statement's words at the deployed instance**, within `Count.leanPcsStmtW` and
`Count.leanPcsClaimW` per opening proof. -/
theorem deployedLeanPcsB_le {iv : Digest256} {s : NodeStatement} {w : NodeWitness} (hr : NodeRelation bytecode iv s w)
    (hl : GuestLimits s w) {j : ℕ} (hj : j < w.rawLeanPcs.length) :
    deployedLeanPcsB s w j ≤ Count.leanPcsStmtW + Count.leanPcsClaimW * w.rawLeanPcs[j].2.length := by
  have hj' : j < (B1.Main.hRawP s w).length := hj
  have hv : ∀ o ∈ ((B1.Main.hRawP s w)[j]).2, LeanPcs.verify o.1 o.2 = true :=
    hr.leanPcsStatementsHeld.raw_verify (List.getElem_mem hj)
  have hsn : w.rawLeanPcs[j].2 = w.leanPcsClaims := B1.Main.rawLeanPcs_snd (List.getElem_mem hj)
  have h1 := (NodeWitness.rawLeanPcs_length (List.getElem_mem hj)).1
  have h16 : w.rawLeanPcs[j].2.length ≤ B1.LeanPcs.leanPcsMaxRaw := by
    rw [hsn]; exact B1.Main.leanPcsClaims_le hl
  have hlen : (B1.LeanPcs.leanPcsSizes ((B1.Main.hRawP s w)[j]).2).length = w.rawLeanPcs[j].2.length := by
    show (claimSizes (((B1.Main.hRawP s w)[j]).2.map (·.claim))).length = _
    rw [claimSizes, List.length_map, List.length_map]
    rfl
  obtain ⟨v, hev, hle⟩ := Count.statement_words_le (by rw [hlen]; exact h1) (by rw [hlen]; exact h16)
    (B1.LeanPcs.leanPcsSizes_bounds hv)
  show B1.LeanPcs.leanPcsB (B1.Main.hWj s w j) ≤ _
  rw [B1.Main.hWj_of_lt hj', B1.LeanPcs.leanPcsB, hev, Option.getD_some]
  simp only [B1.LeanPcs.leanPcsSizes, claimSizes, List.length_map] at hle
  exact hle

/-- **The merge's words at the deployed instance**, within `Count.mergeW`. -/
theorem deployedMergeB_le {iv : Digest256} {s : NodeStatement} {w : NodeWitness} (hr : NodeRelation bytecode iv s w)
    {j : ℕ} (hj : j < (B1.Main.hMergeP s w).length) : deployedMergeB s w j ≤ Count.mergeW := by
  obtain ⟨l₁, l₂, l⟩ := hMergeH_lengths hr (by omega)
  exact Count.merge_words_le l₁ l₂ l

/-- **A raw leanPCS statement's tree at the deployed instance** is of the shape of a statement at
its claims' sizes. -/
theorem deployedLeanPcsT_shape {s : NodeStatement} {w : NodeWitness} {j : ℕ} (hj : j < w.rawLeanPcs.length)
    {t : Tree} (h : deployedLeanPcsT s w j t) :
    (statementShp (claimSizes (w.rawLeanPcs[j].2.map (·.claim)))).Holds coreProgram t := by
  have hj' : j < (B1.Main.hRawP s w).length := hj
  have h' : B1.LeanPcs.leanPcsT (B1.Main.hWj s w j) t := h
  rw [B1.Main.hWj_of_lt hj'] at h'
  exact h'

/-- **`main` is complete within the deployed budget with its pops, every node exact**, given the E forms of
`main_loop3`, `main_loop4`, the raw leanPCS statement's loop and the children's loops (`MainExactHyp`). -/
theorem mainCompletePE_deployed {cert : FnId → V → ℕ} (hR : B1.VerifySub.DeployedRuns cert)
    (hE : MainExactHyp cert) :
    MainCompletePE Deployed.fs cert Deployed.cnt (deployedBudget (vsBoundAt Count.vsWordsOs vkBound)) :=
  mainComplete_budgetPE Deployed.fs cert Deployed.cnt (Pws := deployedLeanPcsT) (Bw := deployedLeanPcsB) (Pvs := deployedVsT)
    (Pms := deployedMergeT) (Bmg := deployedMergeB)
    (Q := mainPopsD) (Deployed.ωArm Deployed.xmssArmC) Deployed.jtSets Count.mainCounts (Deployed.two_le_fs _)
    hR.expTab
    Count.mainStatics
    (fun _ _ _ _ hl _ => ⟨B1.Main.mainPopsS_dupX hl fun _ => rfl, B1.Main.mainPopsS_dupS hl fun _ => rfl,
      B1.Main.mainPopsS_dupP hl fun _ => rfl⟩)
    (fun _ _ _ hr hl hok =>
      { clx := B1.Main.mainGoalClXR hl Count.mainStatics fun _ => rfl
        cls := B1.Main.mainGoalClSR hl Count.mainStatics fun _ => rfl
        clp := B1.Main.mainGoalClPR hl Count.mainStatics fun _ => rfl
        rawX := B1.Main.mainGoalsRR_rawX hr hl Count.mainStatics.main fun _ => rfl
        rawS := B1.Main.mainGoalsRR_rawS hr hl Count.mainStatics.main fun _ => rfl
        rawP := fun h0 => ((hE _ _ _ hr hl hok).rawP h0).mono le_rfl fun _ _ h => h.1
        dv := B1.Main.mainGoalsRR_dv Deployed.fs cert 0 hr hR.fit Count.mainStatics fun _ => rfl
        kidSt := fun h0 => ((hE _ _ _ hr hl hok).kidSt h0).mono le_rfl fun _ _ h => h.1
        kidPf := fun h0 => ((hE _ _ _ hr hl hok).kidPf h0).mono le_rfl fun _ _ h => h.1
        merge := fun h0 => ((hE _ _ _ hr hl hok).merge h0).mono le_rfl fun _ _ h => h.1
        ag := B1.Main.mainGoalsRR_ag Deployed.fs cert 0 bytecode_length hr hl hR.fit hR.inj Count.mainStatics fun _ => rfl })
    hE (fun _ _ _ hr hl => B1.Main.mainGoalsRR_agE Deployed.fs cert 0 bytecode_length hr hl hR.fit hR.inj Count.mainStatics fun _ => rfl)
    (fun _ _ _ hr hl rd =>
      { cx := B1.Main.mainSegs_cx (fun _ => rfl) rd
        cs := B1.Main.mainSegs_cs (fun _ => rfl) rd
        cp := B1.Main.mainSegs_cp (fun _ => rfl) rd
        d0 := B1.Main.mainSegs_dupX (fun _ => rfl) rd
        d1 := B1.Main.mainSegs_dupS (fun _ => rfl) rd
        dc := B1.Main.mainSegs_dupP (fun _ => rfl) rd
        r2 := B1.Main.mainSegs_rawX hr (fun _ => rfl) rd
        r3 := B1.Main.mainSegs_rawS hr (fun _ => rfl) rd
        rp := B1.Main.mainSegs_rawP (fun _ => rfl) rd
        da := B1.Main.mainSegs_da hr (fun _ => rfl) rd
        kids := B1.Main.mainSegs_kids hl (fun _ => rfl) (fun _ => rfl) rd
        mg := B1.Main.mainSegs_merge hr (fun _ => rfl) rd
        agg := B1.Main.mainSegs_agg (fun _ => rfl) rd })
    (Deployed.cnt_le_weight_arm Deployed.xmssArmC Deployed.xmssArmC_spec) kidStC ccS kidPfV
    (fun _ _ _ hr hl _ hj => deployedLeanPcsB_le hr hl hj) (fun _ _ _ hj _ h => deployedLeanPcsT_shape hj h)
    (fun _ _ _ hr _ hj => deployedMergeB_le hr hj) (fun _ _ _ _ _ h => h)
    (fun _ _ _ _ hl op _ _ _ _ _ hv hb hT => kidSt_honest_weight_le op hl hv hb hT)
    fun _ _ _ _ _ op _ _ _ _ _ hv hb hT =>
      kidPf_honest_weight_le op (fun _ hc _ _ _ _ hP hv hb => by
        obtain ⟨-, h20, h30, hF⟩ := hP hc
        exact vs_weight_le_deployed op h20 h30 hF hv hb) hv hb hT

/-- **Each child's `verify_sub` call at the deployed instance, every node exact**: `verifySubGoalsTBR_deployedE`'s trees
also exact on the memory. -/
def VsExactHyp (cert : FnId → V → ℕ) : Prop :=
  ∀ iv s w, NodeRelation bytecode iv s w → ChildrenOk bytecode iv w →
    VerifySubGoalsTBR Deployed.fs cert 0 iv s w
      (fun rd c t ↦ (deployedVsT w c t ∧ SameStreams (t.pops coreProgram rd) (pvH bytecode iv w c)) ∧
        t.Every (ExactAt coreProgram rd))
      (B1.Main.childBv (vsBoundAt Count.vsWordsOs vkBound) w)

/-- **`MainExactHyp` given `verify_lean_pcs_statement` complete on a raw statement and each child's
`verify_sub` call's trees exact**: `main_loop3` exact for free, `main_loop4` by
`mainGoalsRE_rawS`, the raw leanPCS statement's loop by `mainGoalsRE_rawP`, the children's
statements' loop by `mainGoalsRR_kidStE`, their proofs' loop by `mainGoalsRR_kidPfE`. -/
theorem mainExactHyp_of_vs {cert : FnId → V → ℕ}
    (hLeanPcsC : B1.LeanPcs.LeanPcsCompleteW Deployed.fs cert Prover.leanPcsStatementHints B1.LeanPcs.leanPcsT B1.LeanPcs.leanPcsB)
    (hMergeC : B1.LeanPcs.MergeCompleteW Deployed.fs cert 23 Prover.leanPcsMergeHints
      (fun a b => (B1.LeanPcs.mergeShp stmtHashShp a b).Holds coreProgram) (B1.LeanPcs.mergeStmtsB stmtHashShp))
    (h : VsExactHyp cert) :
    MainExactHyp cert := fun iv s w hr hl hok =>
  { rawX := fun h0 => (B1.Main.mainGoalsRR_rawX hr hl Count.mainStatics.main (fun _ => rfl) h0).andEvery
      (B1.everyOn_exact rawX_exactFree)
    rawS := B1.Main.mainGoalsRE_rawS hr hl Count.mainStatics.main fun _ => rfl
    rawP := B1.Main.mainGoalsRE_rawP (T := B1.LeanPcs.leanPcsT) (B := B1.LeanPcs.leanPcsB) hLeanPcsC hr hl fun _ => rfl
    kidSt := B1.Main.mainGoalsRR_kidStE bytecode_length hr hl Count.mainStatics (childListPopsHyp cert _ _ _ hr hl) fun _ => rfl
    kidPf := B1.Main.mainGoalsRR_kidPfE bytecode_length hr hl (h iv s w hr hok) fun _ => rfl
    merge := B1.Main.mainGoalsRE_merge (T := fun a b => (B1.LeanPcs.mergeShp stmtHashShp a b).Holds coreProgram)
      (B := B1.LeanPcs.mergeStmtsB stmtHashShp) hMergeC hr hl fun _ => rfl }

/-- **Each child's `verify_sub` call at the deployed instance, every node exact.** -/
theorem vsExactHyp {cert : FnId → V → ℕ} (hR : B1.VerifySub.DeployedRuns cert) : VsExactHyp cert :=
  fun _ _ _ hr hok => B1.Main.verifySubGoalsTBR_deployedE hR hr hok

end
end LeanVM.Guest.Budget
