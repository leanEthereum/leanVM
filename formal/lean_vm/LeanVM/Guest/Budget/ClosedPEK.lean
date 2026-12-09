/-
  LeanVM.Guest.Budget.ClosedPEK

  `main` within the deployed budget with its tree's pops, every node exact, the tree decorated on its token-access
  cells, its free entries the honest pushes its hints pop, covered by owners and reading its header or its own data off
  its token cells (`KFreePQ`), given its callees' trees so.
-/

module

public import LeanVM.Guest.Budget.ClosedPE
public import LeanVM.Guest.B1.Main.MainKOP
public import LeanVM.Guest.CoreMode.Fam.RefFreeEnts
import LeanVM.Guest.Budget.ClosedP
import LeanVM.Guest.B1.Main.MainLoop3E
import LeanVM.Guest.Exact.MainLoop2
import LeanVM.Guest.B1.Main.L5E
import LeanVM.Guest.B1.Main.VsDeployedE
import LeanVM.Guest.B2C.RunsInj
import LeanVM.Guest.B1.Main.MainGoalsClR
import LeanVM.Guest.Count.Instances
import LeanVM.Guest.B2C.RunsFit
import LeanVM.Guest.Budget.BoundedE
import LeanVM.Guest.Start
import LeanVM.Guest.B1.Main.MainHonestFit
import LeanVM.Guest.B1.Main.MainHonestT

/-!
# `main` within the budget, its tree decorated with its free entries

`MainCompletePEQ … Q`: `MainCompletePE`, the tree also meeting `Q`. `mainComplete_of_boundsPEQ`: from `main`'s
completeness within a words bound (within the budget's size), `Q` of its placed tree. `KFreeQ`: a decoration whose
free entries are the honest pushes the hints before them pop (`FreeEnts`), the token loads covered; `kFreeQ_of_kof`:
from `KOF` with entries matching the honest pushes. `KFreePQ`: `KFreeQ`, the tree reading its two header words or its
own data off its token cells. `mainComplete_of_mainPEK`: `main`'s callees given in their exact forms (`MainGoalsRR`
at `withExact.withKOF` with the raw signatures' segments, each tree reading in `main`'s words, `statement_digest`'s),
`main`'s tree `KFreePQ` (`main_kofP`). `MainKHyp`: those forms at the deployed instance; `mainCompletePEQ_deployed`:
`MainCompletePEQ` within the deployed budget with `KFreePQ`, from it.
-/

namespace LeanVM.Guest.Budget

open LeanVM.Guest.Completeness
open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Node LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Guest.EndExec (KDec guestTk)
open LeanVM.Guest.End (MainComplete Budget work hdrOf bytecode bytecode_length words_le_of_size)
open LeanVM.Guest.B1 (LowDef DisjL Within CompleteAtDTBR)
open LeanVM.Guest.B1.Main (Bmain mainBsH hm hData mainPredsH hDvNH MainStatics hData_bounds childBv
  MainPops MainPopsS MainGoalsRR mainPredsHP main_tree_popsR kidsT_imp mTsR_imp mTsR KOF xRawSeg sRawSeg
  main_pops_honest LConsistent Layout MemL main_honest_budgetBREKFP kidsT_dropKOF kidsT_dropP main_kofP hLmain hOwn_fit
  log2_of_length freshShaped_of RegionL)
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1.VerifySub (vsBoundAt vkBound)

@[expose] public section

/-- **`MainCompletePE`, the tree also meeting `Q`** on the memory. -/
def MainCompletePEQ (fs : FnId → ℕ) (cert : FnId → V → ℕ) (cnt : Tree → Opcode → ℕ) (b : Budget)
    (Q : Digest256 → NodeStatement → NodeWitness → Tree → Reader → Prop) : Prop :=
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
            SameStreams (t.pops coreProgram rd) (Hints.honestPushes bytecode iv s w) ∧
            t.Every (ExactAt coreProgram rd) ∧ Q iv s w t rd

/-- **`MainCompletePEQ` from `main`'s completeness within a words bound**, within the budget's size, its tree's
counts, pops, exactness and `Q` of its placed tree. -/
theorem mainComplete_of_boundsPEQ (fs : FnId → ℕ) (cert : FnId → V → ℕ)
    (cnt : Tree → Opcode → ℕ) (b : Budget) (Q : Digest256 → NodeStatement → NodeWitness → Tree → Reader → Prop)
    (T : Digest256 → NodeStatement → NodeWitness → Reader → Tree → Prop)
    (Bm : Digest256 → NodeStatement → NodeWitness → ℕ)
    (hfs : 2 ≤ fs fn_idx% «main»)
    (hmain : ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w → ChildrenOk bytecode iv w →
      b.size (work s w) ≤ 2 ^ 30 →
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
    (hQ : ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w →
      ∀ (rd : Reader) (t : Tree), T iv s w rd t → t.Valid coreProgram rd [] [] → t.BufsOk coreProgram →
        t.Placed coreProgram fs cert (0, t.block fs coreProgram.loop) → t.total fs ≤ 2 ^ 30 → Q iv s w t rd)
    (hwords : ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w →
      Bm iv s w ≤ b.words.eval (work s w)) :
    MainCompletePEQ fs cert cnt b Q := by
  intro iv s w hrel hlim hok hbs
  obtain ⟨n, L, hnB, hW, hab, hD, hR⟩ := hmain iv s w hrel hlim hok hbs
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
      hexact iv s w hrel hlim rd t hT hv, hQ iv s w hrel hlim rd t hT hv hb hp (by omega)⟩

/-- **A decoration whose free entries are the honest pushes the hints before them pop**, the token loads covered by
owners. -/
def KFreeQ (iv : Digest256) (s : NodeStatement) (w : NodeWitness) (t : Tree) (rd : Reader) : Prop :=
  (∃ (Hs : K → KeccakState) (d : KDec),
    t.KSpec coreProgram guestTk Hs d (fun _ => zeroState) (fun _ => zeroState) ∧ EndExec.FreeEnts iv s w t rd d) ∧
    t.TokCover coreProgram guestTk

/-- **`KFreeQ` of a `KOF` tree whose entries are the honest pushes**, stream by stream. -/
theorem kFreeQ_of_kof {iv : Digest256} {s : NodeStatement} {w : NodeWitness} {t : Tree} {rd : Reader}
    {L : List Pop} (hK : KOF rd L t) (hL : SameStreams L (Hints.honestPushes bytecode iv s w)) :
    KFreeQ iv s w t rd := by
  obtain ⟨⟨Hp, -, hd⟩, hc⟩ := hK
  obtain ⟨d, hks, hF⟩ := hd (fun A => (Hp A).getD zeroState) fun A s h => by show (Hp A).getD zeroState = s; rw [h]; rfl
  exact ⟨⟨_, d, hks _ _, EndExec.freeEntsH_of_fills hF.1 (hF.2.trans hL)⟩, hc⟩

/-- **`KFreeQ`, the tree reading its two header words or its own data off its token cells.** -/
def KFreePQ (iv : Digest256) (s : NodeStatement) (w : NodeWitness) (t : Tree) (rd : Reader) : Prop :=
  KFreeQ iv s w t rd ∧ t.PlainIn coreProgram guestTk (· < 2)

/-- **`main` is complete within the budget `b`, with its pops, every node exact, its tree `KFreePQ`**: route S's
callees in `MainPopsS`, route R's in `MainGoalsRR` at `withExact.withKOF` with the raw signatures' segments, each
tree reading in `main`'s words, `statement_digest`'s so, within the budget's size, the runs fitting their frames. -/
theorem mainComplete_of_mainPEK (fs : FnId → ℕ) (cert : FnId → V → ℕ) (cnt : Tree → Opcode → ℕ)
    (b : Budget) {SB SK : FnId → ℕ} {Pvs : NodeWitness → ℕ → Tree → Prop} {Bvf : ℕ → ℕ → ℕ}
    {Q : Digest256 → NodeStatement → NodeWitness → MainPops}
    (ω : Opcode → FnId → ℕ) (jt : Opcode → ℕ) (H : ∀ op, MainCounts (ω op) fs) (hrf : Lift.RunsFit fs cert)
    (hfs : 2 ≤ fs fn_idx% «main») (hS : MainStatics fs SB SK)
    (hPS : ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w → ChildrenOk bytecode iv w →
      MainPopsS fs 0 iv s w (Q iv s w))
    (hR : ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w → ChildrenOk bytecode iv w →
      b.size (work s w) ≤ 2 ^ 30 →
      MainGoalsRR fs cert 0 iv s w SK
        (((mainPredsHP fs SB SK (childBv Bvf w) (Pvs w) iv s w (Q iv s w)).withExact.withKOF (xRawSeg s w)
          (sRawSeg s w)).withP (RegionL (hLmain fs 0 iv s w)))
        (mainBsH fs SB SK (childBv Bvf w) s w))
    (hst : ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w → ChildrenOk bytecode iv w →
      b.size (work s w) ≤ 2 ^ 30 → CompleteAtDTBR fs cert 20 fn_idx% «statement_digest» (B1.Main.hLmain fs 0 iv s w)
        [(digestHalves (hm fs 0 iv s w).iv).1, (digestHalves (hm fs 0 iv s w).iv).2,
          (digestHalves (hm fs 0 iv s w).xd).1, (digestHalves (hm fs 0 iv s w).xd).2,
          (digestHalves (hm fs 0 iv s w).sd).1, (digestHalves (hm fs 0 iv s w).sd).2,
          (digestHalves (hm fs 0 iv s w).dap).1, (digestHalves (hm fs 0 iv s w).dap).2,
          (hm fs 0 iv s w).a417] (B1.Returns (digestCells (hm fs 0 iv s w).sdg))
        (((mainPredsHP fs SB SK (childBv Bvf w) (Pvs w) iv s w (Q iv s w)).withExact.withKOF (xRawSeg s w)
          (sRawSeg s w)).withP (RegionL (hLmain fs 0 iv s w))).Pst (SB fn_idx% «statement_digest»))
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
    MainCompletePEQ fs cert cnt b KFreePQ := by
  refine mainComplete_of_boundsPEQ fs cert cnt b _
    (fun iv s w rd t => ∃ σ bufs ks, t = .node fn_idx% «main» σ bufs ks ∧
      B1.Main.MVals rd σ (hm fs 0 iv s w) ∧
      KidsT (B1.Main.mCalls σ (hm fs 0 iv s w))
        ((fun _ => True) :: mTsR (hm fs 0 iv s w)
          (((mainPredsHP fs SB SK (childBv Bvf w) (Pvs w) iv s w (Q iv s w)).withExact.withKOF (xRawSeg s w)
            (sRawSeg s w)).withP (RegionL (hLmain fs 0 iv s w))) rd) ks ∧
      calls (B1.Main.mEvs σ) = B1.Main.mCalls σ (hm fs 0 iv s w) ∧ bufs = B1.Main.mSizes (hData iv s w))
    (fun iv s w => Bmain fs SB SK (childBv Bvf w) 0 iv s w) hfs ?_ ?_ ?_ ?_ ?_ hwords
  · intro iv s w hrel hlim hok hbs
    obtain ⟨n, L, hn, hW, hab, hD, -, hR⟩ := main_honest_budgetBREKFP bytecode_length hrel hlim
      hS (hPS iv s w hrel hlim hok) (hR iv s w hrel hlim hok hbs) (hst iv s w hrel hlim hok hbs)
    exact ⟨n, L, hn, hW, fun q hq => by simpa using hab q hq, hD, hR⟩
  · intro iv s w hrel hlim rd t hTt hv hb op
    obtain ⟨σ, bufs, ks, ht, hMV, hT, hc, -⟩ := hTt
    subst ht
    have hw := main_weight_count (H op) (Kx op s w) (Ks op s w) (Kd op s w) (K5 op s w)
      (hx iv s w hrel hlim op) (hs iv s w hrel hlim op)
      (fun h1 => hd iv s w hrel hlim h1 op) (h5 iv s w hrel hlim op) hv hb hc hMV
      (hData_bounds hlim fs 0)
      (kidsT_imp (B1.Main.kidsT_dropExact (kidsT_dropKOF (kidsT_dropP hT))) (mTsR_imp _ _ _ rd))
    have := hcnt rd _ hv op
    have := hinstrs iv s w hrel hlim op
    omega
  · intro iv s w hrel hlim rd t hTt hv
    obtain ⟨σ, bufs, ks, ht, hMV, hT, hc, -⟩ := hTt
    exact main_pops_sameStreams ht hlim hv hMV (kidsT_dropKOF (kidsT_dropP hT)) hc (hseg iv s w hrel hlim rd)
  · intro iv s w hrel hlim rd t hTt hv
    obtain ⟨σ, bufs, ks, rfl, -, hT, hc, -⟩ := hTt
    exact B1.Main.main_every hv (kidsT_dropKOF (kidsT_dropP hT)) hc
  · intro iv s w hrel hlim rd t hTt hv hb hp htot
    obtain ⟨σ, bufs, ks, rfl, hMV, hT, hc, hbufs⟩ := hTt
    have hbd : (Memory.Tree.node fn_idx% «main» σ bufs ks).block fs coreProgram.loop +
        (Memory.Tree.node fn_idx% «main» σ bufs ks).total fs ≤ 2 ^ 64 - 1 := by
      have := block_le_total (fs := fs) (lp := coreProgram.loop) (Memory.Tree.node fn_idx% «main» σ bufs ks)
      omega
    have hg := hseg iv s w hrel hlim rd
    have hK := main_kofP hrf (hData_bounds hlim fs 0) (hOwn_fit (log2_of_length bytecode_length) hrel
      (freshShaped_of bytecode_length hrel)) hv hb hp hbd hMV hbufs _ (Q iv s w) B1.Main.xRawSeg_nil
      B1.Main.sRawSeg_nil hT hc
    exact ⟨kFreeQ_of_kof hK.1 (main_pops_honest fs 0 hlim rfl rfl hg.cx hg.cs hg.d0 hg.d1 (SameStreams.refl _)
      (SameStreams.refl _) hg.da hg.kids hg.agg), hK.2⟩

/-- **`main` is complete within `mainBudget`, with its pops, every node exact, its tree `KFreePQ`.** -/
theorem mainComplete_budgetPEK (fs : FnId → ℕ) (cert : FnId → V → ℕ) (cnt : Tree → Opcode → ℕ)
    {SB SK : FnId → ℕ} {Pvs : NodeWitness → ℕ → Tree → Prop} {Bvf : ℕ → ℕ → ℕ}
    {Q : Digest256 → NodeStatement → NodeWitness → MainPops}
    (ω : Opcode → FnId → ℕ) (jt : Opcode → ℕ) (H : ∀ op, MainCounts (ω op) fs) (c5 s5 : Opcode → ℕ)
    (v5 : Opcode → ℕ → ℕ → ℕ) (hrf : Lift.RunsFit fs cert)
    (hfs : 2 ≤ fs fn_idx% «main») (hS : MainStatics fs SB SK)
    (hPS : ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w → ChildrenOk bytecode iv w →
      MainPopsS fs 0 iv s w (Q iv s w))
    (hR : ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w → ChildrenOk bytecode iv w →
      (mainBudget fs SB SK Bvf ω H c5 s5 v5 jt).size (work s w) ≤ 2 ^ 30 →
      MainGoalsRR fs cert 0 iv s w SK
        (((mainPredsHP fs SB SK (childBv Bvf w) (Pvs w) iv s w (Q iv s w)).withExact.withKOF (xRawSeg s w)
          (sRawSeg s w)).withP (RegionL (hLmain fs 0 iv s w)))
        (mainBsH fs SB SK (childBv Bvf w) s w))
    (hst : ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w → ChildrenOk bytecode iv w →
      (mainBudget fs SB SK Bvf ω H c5 s5 v5 jt).size (work s w) ≤ 2 ^ 30 →
      CompleteAtDTBR fs cert 20 fn_idx% «statement_digest» (B1.Main.hLmain fs 0 iv s w)
        [(digestHalves (hm fs 0 iv s w).iv).1, (digestHalves (hm fs 0 iv s w).iv).2,
          (digestHalves (hm fs 0 iv s w).xd).1, (digestHalves (hm fs 0 iv s w).xd).2,
          (digestHalves (hm fs 0 iv s w).sd).1, (digestHalves (hm fs 0 iv s w).sd).2,
          (digestHalves (hm fs 0 iv s w).dap).1, (digestHalves (hm fs 0 iv s w).dap).2,
          (hm fs 0 iv s w).a417] (B1.Returns (digestCells (hm fs 0 iv s w).sdg))
        (((mainPredsHP fs SB SK (childBv Bvf w) (Pvs w) iv s w (Q iv s w)).withExact.withKOF (xRawSeg s w)
          (sRawSeg s w)).withP (RegionL (hLmain fs 0 iv s w))).Pst (SB fn_idx% «statement_digest»))
    (hseg : ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w → ∀ rd, MainSegs fs iv s w (Q iv s w) rd)
    (hcnt : ∀ (rd : Reader) (t : Tree), t.Valid coreProgram rd [] [] → ∀ op,
      cnt t op ≤ t.weight (ω op) + jt op)
    (h5 : ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w → ∀ op (rd : Reader)
      (t : Tree) (args rets : List E), t.name = (fn_idx% main_loop4) → t.Valid coreProgram rd args rets →
      t.BufsOk coreProgram → (mainPredsH iv s w (hDvNH w) (Pvs w)).T5 t →
        t.weight (ω op) ≤ l5Lin (c5 op) (s5 op) (v5 op) (work s w)) :
    MainCompletePEQ fs cert cnt (mainBudget fs SB SK Bvf ω H c5 s5 v5 jt) KFreePQ :=
  mainComplete_of_mainPEK fs cert cnt _ ω jt H hrf hfs hS hPS hR hst hseg hcnt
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
    (fun _ _ _ hr hl => B1.Main.Bmain_le fs SB SK Bvf hS.dv.tk hr hl)
    (fun _ _ _ _ hl op => mainCount_le (H op) (c5 op) (s5 op) (v5 op) (jt op) hl)

/-- `main`'s callees' predicates at the deployed instance, every tree exact and `KO`, the signature loops' `KOF`
with their segments of the honest pushes. -/
noncomputable abbrev kPreds (iv : Digest256) (s : NodeStatement) (w : NodeWitness) : B1.Main.MainPredsR :=
  (mainPredsHP B2C.fs Count.wSB Count.wSK (childBv (vsBoundAt Count.vsWordsOs vkBound) w) (deployedVsT w) iv s w
    (mainPopsD iv s w)).withExact.withKOF (xRawSeg s w) (sRawSeg s w)

/-- `kPreds`, each tree also reading in `main`'s words or off its token cells. -/
noncomputable abbrev kPredsP (iv : Digest256) (s : NodeStatement) (w : NodeWitness) : B1.Main.MainPredsR :=
  (kPreds iv s w).withP (RegionL (hLmain B2C.fs 0 iv s w))

/-- **`main`'s callees' exact forms at the deployed instance** within the deployed budget's size: route R's
(`MainGoalsRR` at `kPredsP`) and `statement_digest`'s. -/
def MainKHyp : Prop :=
  ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w → ChildrenOk bytecode iv w →
    (deployedBudget (vsBoundAt Count.vsWordsOs vkBound)).size (work s w) ≤ 2 ^ 30 →
    MainGoalsRR B2C.fs B2C.cert 0 iv s w Count.wSK (kPredsP iv s w)
      (mainBsH B2C.fs Count.wSB Count.wSK (childBv (vsBoundAt Count.vsWordsOs vkBound) w) s w) ∧
    CompleteAtDTBR B2C.fs B2C.cert 20 fn_idx% «statement_digest» (B1.Main.hLmain B2C.fs 0 iv s w)
      [(digestHalves (hm B2C.fs 0 iv s w).iv).1, (digestHalves (hm B2C.fs 0 iv s w).iv).2,
        (digestHalves (hm B2C.fs 0 iv s w).xd).1, (digestHalves (hm B2C.fs 0 iv s w).xd).2,
        (digestHalves (hm B2C.fs 0 iv s w).sd).1, (digestHalves (hm B2C.fs 0 iv s w).sd).2,
        (digestHalves (hm B2C.fs 0 iv s w).dap).1, (digestHalves (hm B2C.fs 0 iv s w).dap).2,
        (hm B2C.fs 0 iv s w).a417] (B1.Returns (digestCells (hm B2C.fs 0 iv s w).sdg))
      (kPredsP iv s w).Pst (Count.wSB fn_idx% «statement_digest»)

/-- **`main` is complete within the deployed budget with its pops, every node exact, its tree `KFreePQ`**, given
its callees' exact forms (`MainKHyp`). -/
theorem mainCompletePEQ_deployed (hK : MainKHyp) :
    MainCompletePEQ B2C.fs B2C.cert B2C.cnt (deployedBudget (vsBoundAt Count.vsWordsOs vkBound)) KFreePQ :=
  mainComplete_budgetPEK B2C.fs B2C.cert B2C.cnt (Pvs := deployedVsT) (Q := mainPopsD)
    (B2C.ωArm B2C.xmssArmC) B2C.jtSets Count.mainCounts l5C ccS vsCnt B2C.runsFit (B2C.two_le_fs _)
    Count.mainStatics
    (fun _ _ _ _ hl _ => ⟨B1.Main.mainPopsS_l1 hl fun _ => rfl, B1.Main.mainPopsS_l2 hl fun _ => rfl⟩)
    (fun _ _ _ hr hl hok hbs => (hK _ _ _ hr hl hok hbs).1)
    (fun _ _ _ hr hl hok hbs => (hK _ _ _ hr hl hok hbs).2)
    (fun _ _ _ hr hl rd =>
      ⟨B1.Main.mainSegs_cx (fun _ => rfl) rd, B1.Main.mainSegs_cs (fun _ => rfl) rd,
        B1.Main.mainSegs_d0 (fun _ => rfl) rd, B1.Main.mainSegs_d1 (fun _ => rfl) rd,
        B1.Main.mainSegs_r2 hr (fun _ => rfl) rd, B1.Main.mainSegs_r3 hr (fun _ => rfl) rd,
        B1.Main.mainSegs_da hr (fun _ => rfl) rd, B1.Main.mainSegs_kids hl (fun _ => rfl) rd,
        B1.Main.mainSegs_agg (fun _ => rfl) rd⟩)
    (B2C.cnt_le_weight_arm B2C.xmssArmC B2C.xmssArmC_spec)
    fun _ _ _ _ hl op _ _ _ _ _ hv hb hT =>
      l5_honest_weight_le op hl (fun _ hc _ _ _ _ hP hv hb => by
        obtain ⟨-, h20, h30, d, hd, hF⟩ := hP hc
        exact vs_weight_le_deployed op h20 h30 hd hF hv hb) hv hb hT

end
end LeanVM.Guest.Budget
