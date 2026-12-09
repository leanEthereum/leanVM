/-
  LeanVM.Guest.B1.Main.MainKOP

  `main`'s route with its callees' plain reads in its words: `main`'s tree `KOF` and reading its header or its own
  data off its token cells.
-/

module

public import LeanVM.Guest.B1.Main.MainPlain
public import LeanVM.Guest.B1.Main.MainKOF
import LeanVM.Guest.B1.Main.MainHonestFit
import LeanVM.Guest.B1.Main.MainHonestT
import LeanVM.Guest.CoreIds

/-!
# `main`'s route with plain reads

`MainPredsR.withP p R`: `p`'s predicates, each tree also reading in `R` or off its token cells (`Tree.PlainIn`).
`mainGoalsTBR_honestEKFP`: `mainGoalsTBR_honestEKF` at `withP` on `main`'s words, the duplicate-claim loops' plain
reads by their writes into `main`'s claim tables (`CompleteAtDTBR.andPlainLoop`). `main_honest_budgetBREKFP`:
`main`'s completeness so. `main_kofP`: `main`'s tree `KOF` and reading its header or its own data off its token
cells.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Guest.Value LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node
open LeanVM.Guest.B1 (LowDef DisjL Within CompleteAtDTBR Returns bufL)

@[expose] public section

/-- **`p`'s predicates, each tree also reading in `R` or off its token cells.** -/
def MainPredsR.withP (p : MainPredsR) (R : ℕ → Prop) : MainPredsR :=
  ⟨fun rd t => p.Px rd t ∧ t.PlainIn coreProgram guestTk R, fun rd t => p.Ps rd t ∧ t.PlainIn coreProgram guestTk R,
    fun rd t => p.P0 rd t ∧ t.PlainIn coreProgram guestTk R, fun rd t => p.P1 rd t ∧ t.PlainIn coreProgram guestTk R,
    fun rd t => p.P2 rd t ∧ t.PlainIn coreProgram guestTk R, fun rd t => p.P3 rd t ∧ t.PlainIn coreProgram guestTk R,
    fun rd t => p.Pd rd t ∧ t.PlainIn coreProgram guestTk R, fun rd t => p.P5 rd t ∧ t.PlainIn coreProgram guestTk R,
    fun rd t => p.Pa rd t ∧ t.PlainIn coreProgram guestTk R,
    fun rd t => p.Pst rd t ∧ t.PlainIn coreProgram guestTk R⟩

theorem mTsR_withP (m : MainIn) (p : MainPredsR) (R : ℕ → Prop) (rd : Reader) :
    mTsR m (p.withP R) rd = (mTsR m p rd).map fun T t => T t ∧ t.PlainIn coreProgram guestTk R := by
  unfold mTsR
  by_cases h1 : m.nd = 1 <;> by_cases h2 : m.nc = 0 <;> simp [h1, h2, MainPredsR.withP]

theorem kidsT_dropP {cs : List Call} {m : MainIn} {p : MainPredsR} {R : ℕ → Prop} {rd : Reader} {ks : List Tree}
    (h : KidsT cs ((fun _ => True) :: mTsR m (p.withP R) rd) ks) : KidsT cs ((fun _ => True) :: mTsR m p rd) ks := by
  refine kidsT_imp h (.cons (fun _ h => h) ?_)
  rw [mTsR_withP]
  generalize mTsR m p rd = Ts
  induction Ts with
  | nil => exact .nil
  | cons T Ts ih => exact .cons (fun _ h => h.1) ih

/-- **`withKOF`'s trees are covered.** -/
theorem mTsR_cover {m : MainIn} {p : MainPredsR} {L2 L3 : List Pop} {rd : Reader} :
    ∀ T ∈ mTsR m (p.withKOF L2 L3) rd, ∀ t, T t → t.TokCover coreProgram guestTk := by
  intro T hT t ht
  unfold mTsR MainPredsR.withKOF at hT
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with ((((rfl | rfl | rfl | rfl | rfl | rfl) | hT) | rfl) | hT) | rfl
  all_goals first
    | exact ht.2.2
    | (split at hT <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hT; subst hT; exact ht.2.2)

/-- **`MainGoalsRR` at `withP` gives it at `p`.** -/
theorem MainGoalsRR.dropP {fs : FnId → ℕ} {cert : FnId → V → ℕ} {fp : ℕ} {iv : Digest256} {s : NodeStatement}
    {w : NodeWitness} {SK : FnId → ℕ} {p : MainPredsR} {R : ℕ → Prop} {b : MainBs}
    (h : MainGoalsRR fs cert fp iv s w SK (p.withP R) b) : MainGoalsRR fs cert fp iv s w SK p b :=
  ⟨h.clx.mono le_rfl fun _ _ h => h.1, h.cls.mono le_rfl fun _ _ h => h.1,
    fun hn => (h.l3 hn).mono le_rfl fun _ _ h => h.1, fun hn => (h.l4 hn).mono le_rfl fun _ _ h => h.1,
    fun hn => (h.dv hn).mono le_rfl fun _ _ h => h.1, fun hn => (h.l5 hn).mono le_rfl fun _ _ h => h.1,
    fun hn => (h.ag hn).mono le_rfl fun _ _ h => h.1⟩

/-! ## `main`'s claim tables -/

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ} {fp : ℕ} {iv : Digest256} {s : NodeStatement} {w : NodeWitness}

/-- **`main`'s leanXMSS claim table is in its words.** -/
theorem hLmain_x {i : ℕ} (h1 : fp + fs fn_idx% «main» ≤ i)
    (h2 : i < fp + fs fn_idx% «main» + Digest.claimCells * ((hm fs fp iv s w).nlx + (hm fs fp iv s w).nxd)) :
    RegionL (hLmain fs fp iv s w) i := by
  refine ⟨(fp + fs fn_idx% «main», (hOwn iv s w).getD 0 []), List.mem_append_left _ ?_, h1, ?_⟩
  · simp [bufL, mSizes, Memory.bases, hOwn]
  · simp only [hm, MainData.toIn, hData] at h2
    simp [hOwn, List.length_flatMap, claimCells_length, Digest.claimCells] at h2 ⊢
    omega

/-- **`main`'s leanSPHINCS claim table is in its words.** -/
theorem hLmain_s {i : ℕ}
    (h1 : fp + fs fn_idx% «main» + Digest.claimCells * ((hm fs fp iv s w).nlx + (hm fs fp iv s w).nxd) ≤ i)
    (h2 : i < fp + fs fn_idx% «main» + Digest.claimCells * ((hm fs fp iv s w).nlx + (hm fs fp iv s w).nxd) +
      Digest.claimCells * ((hm fs fp iv s w).nls + (hm fs fp iv s w).nsd)) :
    RegionL (hLmain fs fp iv s w) i := by
  refine ⟨(fp + fs fn_idx% «main» + Digest.claimCells * ((hm fs fp iv s w).nlx + (hm fs fp iv s w).nxd),
    (hOwn iv s w).getD 1 []), List.mem_append_left _ ?_, h1, ?_⟩
  · simp [bufL, mSizes, Memory.bases, hOwn, hm, MainData.toIn, hData, MainData.X]
  · simp only [hm, MainData.toIn, hData] at h1 h2 ⊢
    simp [hOwn, List.length_flatMap, claimCells_length, Digest.claimCells] at h1 h2 ⊢
    omega

/-- **`main`'s callees on the honest run within their bounds, every node exact, every tree `KO`, the signature
loops' `KOF`, every tree reading in `main`'s words**: route R's and `statement_digest`'s given so. -/
theorem mainGoalsTBR_honestEKFP {bytecode : List K} {SB SK : FnId → ℕ} {Pvs : ℕ → Tree → Prop} {Bv : ℕ → ℕ}
    {q : MainPops} {L2 L3 : List Pop} (hbl : bytecode.length = 2 ^ 23) (hr : NodeRelation bytecode iv s w)
    (hl : GuestLimits s w) (hS : MainStatics fs SB SK) (hPS : MainPopsS fs fp iv s w q)
    (hR : MainGoalsRR fs cert fp iv s w SK
      (((mainPredsHP fs SB SK Bv Pvs iv s w q).withExact.withKOF L2 L3).withP (RegionL (hLmain fs fp iv s w)))
      (mainBsH fs SB SK Bv s w))
    (hst : CompleteAtDTBR fs cert 20 fn_idx% «statement_digest» (hLmain fs fp iv s w)
      [(digestHalves (hm fs fp iv s w).iv).1, (digestHalves (hm fs fp iv s w).iv).2,
        (digestHalves (hm fs fp iv s w).xd).1, (digestHalves (hm fs fp iv s w).xd).2,
        (digestHalves (hm fs fp iv s w).sd).1, (digestHalves (hm fs fp iv s w).sd).2,
        (digestHalves (hm fs fp iv s w).dap).1, (digestHalves (hm fs fp iv s w).dap).2,
        (hm fs fp iv s w).a417] (Returns (digestCells (hm fs fp iv s w).sdg))
      (((mainPredsHP fs SB SK Bv Pvs iv s w q).withExact.withKOF L2 L3).withP (RegionL (hLmain fs fp iv s w))).Pst
      (SB fn_idx% «statement_digest»)) :
    MainGoalsTBR fs cert fp iv s w SB SK
      (((mainPredsHP fs SB SK Bv Pvs iv s w q).withExact.withKOF L2 L3).withP (RegionL (hLmain fs fp iv s w)))
      (mainBsH fs SB SK Bv s w) := by
  have G := mainGoalsTBR_honestEKF hbl hr hl hS hPS hR.dropP (hst.mono le_rfl fun _ _ h => h.1)
  refine ⟨hR.clx, hR.cls, fun hn => ?_, fun hn => ?_, hR.l3, hR.l4, hR.dv, hR.l5, hR.ag, hst⟩
  · refine (G.l1 hn).andPlainLoop loop0_found.1 (hintsX_callees (by simp [hintsX]) loop0_found.1)
      (fun _ => dupLoopStep loop0_found.2) ⟨0, (hm fs fp iv s w).nxd, fp + fs fn_idx% «main»,
        (hm fs fp iv s w).nlx, ?_, Nat.pos_of_ne_zero hn, fun i h1 h2 => hLmain_x h1 h2⟩
      fun _ t _ htn hv => static_accs hv (Or.inr (Or.inl htn))
    simp [hm, MainData.toIn, mPos, Memory.bases, mSizes]
  · refine (G.l2 hn).andPlainLoop loop1_found.1 (hintsX_callees (by simp [hintsX]) loop1_found.1)
      (fun _ => dupLoopStep loop1_found.2) ⟨0, (hm fs fp iv s w).nsd,
        fp + fs fn_idx% «main» + Digest.claimCells * ((hm fs fp iv s w).nlx + (hm fs fp iv s w).nxd),
        (hm fs fp iv s w).nls, ?_, Nat.pos_of_ne_zero hn, fun i h1 h2 => hLmain_s h1 (by omega)⟩
      fun _ t _ htn hv => static_accs hv (Or.inr (Or.inr htn))
    simp [hm, MainData.toIn, mPos, Memory.bases, mSizes, MainData.X, hData]

/-- **`main`'s completeness on the honest run within its words, every node exact, every callee `KO`, the signature
loops `KOF`, every callee reading in `main`'s words.** -/
theorem main_honest_budgetBREKFP {bytecode : List K} {SB SK : FnId → ℕ} {Pvs : ℕ → Tree → Prop} {Bv : ℕ → ℕ}
    {q : MainPops} {L2 L3 : List Pop} (hbl : bytecode.length = 2 ^ 23) (hr : NodeRelation bytecode iv s w)
    (hl : GuestLimits s w) (hS : MainStatics fs SB SK) (hPS : MainPopsS fs fp iv s w q)
    (hR : MainGoalsRR fs cert fp iv s w SK
      (((mainPredsHP fs SB SK Bv Pvs iv s w q).withExact.withKOF L2 L3).withP (RegionL (hLmain fs fp iv s w)))
      (mainBsH fs SB SK Bv s w))
    (hst : CompleteAtDTBR fs cert 20 fn_idx% «statement_digest» (hLmain fs fp iv s w)
      [(digestHalves (hm fs fp iv s w).iv).1, (digestHalves (hm fs fp iv s w).iv).2,
        (digestHalves (hm fs fp iv s w).xd).1, (digestHalves (hm fs fp iv s w).xd).2,
        (digestHalves (hm fs fp iv s w).sd).1, (digestHalves (hm fs fp iv s w).sd).2,
        (digestHalves (hm fs fp iv s w).dap).1, (digestHalves (hm fs fp iv s w).dap).2,
        (hm fs fp iv s w).a417] (Returns (digestCells (hm fs fp iv s w).sdg))
      (((mainPredsHP fs SB SK Bv Pvs iv s w q).withExact.withKOF L2 L3).withP (RegionL (hLmain fs fp iv s w))).Pst
      (SB fn_idx% «statement_digest»)) :
    ∃ (n : ℕ) (L : B1.Main.Layout), n ≤ Bmain fs SB SK Bv fp iv s w ∧
      Within L fp n ∧ (∀ q ∈ L, fp + fs fn_idx% «main» ≤ q.1) ∧ DisjL L ∧
      (∀ q ∈ hLmain fs fp iv s w, q ∈ L) ∧
      ∀ rd, LowDef 23 rd → B1.Main.MemL rd L →
        LoadHolds rd 1 0 (digestHalves (statementDigest iv s)).1 →
        LoadHolds rd gen 0 (digestHalves (statementDigest iv s)).2 →
        RelAtInT coreProgram fs cert rd (fun i => i < 2) (fun _ => False) fp n fn_idx% «main» [] []
          (fun t => ∃ σ bufs ks, t = .node fn_idx% «main» σ bufs ks ∧ MVals rd σ (hm fs fp iv s w) ∧
            KidsT (mCalls σ (hm fs fp iv s w))
              ((fun _ => True) :: mTsR (hm fs fp iv s w)
                (((mainPredsHP fs SB SK Bv Pvs iv s w q).withExact.withKOF L2 L3).withP
                  (RegionL (hLmain fs fp iv s w))) rd) ks ∧
            calls (mEvs σ) = mCalls σ (hm fs fp iv s w) ∧ bufs = mSizes (hData iv s w)) :=
  main_honest_relAtInTBR hbl hr hl (mainGoalsTBR_honestEKFP hbl hr hl hS hPS hR hst)

/-- **`main`'s tree is `KOF` and reads its header or its own data off its token cells**, placed at `(0, block)`
within the first `2^64 - 1` words, its runs fitting their frames, its callees' trees satisfying `withKOF` and reading
in `main`'s words. -/
theorem main_kofP (hrf : Lift.RunsFit fs cert) (hb : MainBounds (2 ^ 23) (hm fs 0 iv s w))
    (hfit : List.Forall₂ (fun c s => c.length ≤ s) (hOwn iv s w) (mSizes (hData iv s w))) {rd : Reader} {σ : Val}
    {bufs : List ℕ} {ks : List Tree}
    (hval : (Memory.Tree.node fn_idx% «main» σ bufs ks).Valid coreProgram rd [] [])
    (hbo : (Memory.Tree.node fn_idx% «main» σ bufs ks).BufsOk coreProgram)
    (hp : (Memory.Tree.node fn_idx% «main» σ bufs ks).Placed coreProgram fs cert
      (0, (Memory.Tree.node fn_idx% «main» σ bufs ks).block fs coreProgram.loop))
    (hbd : (Memory.Tree.node fn_idx% «main» σ bufs ks).block fs coreProgram.loop +
      (Memory.Tree.node fn_idx% «main» σ bufs ks).total fs ≤ 2 ^ 64 - 1)
    (hv : MVals rd σ (hm fs 0 iv s w)) (hbufs : bufs = mSizes (hData iv s w)) (p : MainPreds) (q : MainPops)
    {L2 L3 : List Pop} (h2 : (hm fs 0 iv s w).nrx = 0 → L2 = []) (h3 : (hm fs 0 iv s w).nrs = 0 → L3 = [])
    (hT : KidsT (mCalls σ (hm fs 0 iv s w)) ((fun _ => True) :: mTsR (hm fs 0 iv s w)
      (((p.withPops q).withExact.withKOF L2 L3).withP (RegionL (hLmain fs 0 iv s w))) rd) ks)
    (hc : calls (mEvs σ) = mCalls σ (hm fs 0 iv s w)) :
    KOF rd (mainOwnPops (hm fs 0 iv s w) [] (q.px rd) (q.ps rd)
        (if (hm fs 0 iv s w).nxd = 0 then [] else q.p0 rd) (if (hm fs 0 iv s w).nsd = 0 then [] else q.p1 rd) L2 L3
        (q.pd rd) (if (hm fs 0 iv s w).nc = 0 then [] else q.p5 rd) (q.pa rd) [])
      (Memory.Tree.node fn_idx% «main» σ bufs ks) ∧
    (Memory.Tree.node fn_idx% «main» σ bufs ks).PlainIn coreProgram guestTk (· < 2) :=
  ⟨main_kof hb hval hbo hp hbd hv p q h2 h3 (kidsT_dropP hT) hc,
    main_plainIn hrf hb hfit hval hbo hp hbd hv hbufs hc hT
      (by rw [mTsR_withP, List.length_map]; exact mCalls_length_le σ _ _ rd)
      fun T hT t ht => by
        rw [mTsR_withP] at hT
        obtain ⟨T0, hT0, rfl⟩ := List.mem_map.mp hT
        exact ⟨mTsR_cover T0 hT0 t ht.1, ht.2⟩⟩

end
end LeanVM.Guest.B1.Main
