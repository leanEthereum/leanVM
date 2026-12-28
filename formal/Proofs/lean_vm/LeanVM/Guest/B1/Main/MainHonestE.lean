/-
  LeanVM.Guest.B1.Main.MainHonestE

  `main` on a node's honest run within its words, its callees' trees popping given entries and every node exact on
  the memory: the free callees by kernel check, the others given.
-/

module

public import LeanVM.Guest.B1.Main.MainHonestBudgetBR
import LeanVM.Guest.Budget.BoundedE
import LeanVM.Guest.Exact.Kids
import LeanVM.Guest.Exact.FreeMain
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.B1.Main.RelAtInE

/-!
# `main` on an honest run, every node exact

`MainPredsR.withExact p`: `p`'s predicates, each tree also exact on the memory (`Every (ExactAt …)`);
`mTsR_withExact`. `main_every`: a valid node of `main` whose callees satisfy those predicates satisfies `Every`:
`main`'s own computed hints pass `pinsAll` (`main_pinned`), `exponent_tables` is exact for free.

`MainGoalsRE`: the E forms of `MainGoalsRR`'s fields whose callees hold computed hints (`main_loop4`), of the children's
two loops' (`main_loop7`, exact for free, and `main_loop8`, exact where its `verify_sub` trees are: `KidLoopsE`), of the
raw leanPCS statement's loop's (`main_loop5`, exact where its `verify_lean_pcs_statement` trees are), of the merge's
loop's (`main_loop9`, exact where its `merge_lean_pcs_statements` trees are) and of
`main_loop3`'s (free, but its whole-body kernel check is too heavy for a module); `MainGoalsRR.withExact`: with them and
`aggregate_claims`' (`mainGoalsRR_agE`), the others exact for free (`claim_list_digest`, `da_verify`).
`main_honest_budgetBRE`: `main`'s completeness on the honest run within its words, the callees' trees exact
(`main_loop0`, `main_loop1`, `main_loop2`, `main_loop6`, `statement_digest` for free).
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node
open LeanVM.Guest.B1 (LowDef DisjL Within CompleteAtDTB CompleteAtDTBR Returns everyAll_exact)

@[expose] public section

/-! ## The predicates -/

/-- **`p`'s predicates, every node of each tree exact on the memory.** -/
def MainPredsR.withExact (p : MainPredsR) : MainPredsR where
  Px := fun rd t => p.Px rd t ∧ t.Every (ExactAt coreProgram rd)
  Ps := fun rd t => p.Ps rd t ∧ t.Every (ExactAt coreProgram rd)
  Pp := fun rd t => p.Pp rd t ∧ t.Every (ExactAt coreProgram rd)
  P0 := fun rd t => p.P0 rd t ∧ t.Every (ExactAt coreProgram rd)
  P1 := fun rd t => p.P1 rd t ∧ t.Every (ExactAt coreProgram rd)
  Pc := fun rd t => p.Pc rd t ∧ t.Every (ExactAt coreProgram rd)
  P2 := fun rd t => p.P2 rd t ∧ t.Every (ExactAt coreProgram rd)
  P3 := fun rd t => p.P3 rd t ∧ t.Every (ExactAt coreProgram rd)
  Pr := fun rd t => p.Pr rd t ∧ t.Every (ExactAt coreProgram rd)
  LeanPcsPin := fun rd t => p.LeanPcsPin rd t ∧ t.Every (ExactAt coreProgram rd)
  Pd := fun rd t => p.Pd rd t ∧ t.Every (ExactAt coreProgram rd)
  P5 := fun rd t => p.P5 rd t ∧ t.Every (ExactAt coreProgram rd)
  P6 := fun rd t => p.P6 rd t ∧ t.Every (ExactAt coreProgram rd)
  Pm := fun rd t => p.Pm rd t ∧ t.Every (ExactAt coreProgram rd)
  Pa := fun rd t => p.Pa rd t ∧ t.Every (ExactAt coreProgram rd)
  Pst := fun rd t => p.Pst rd t ∧ t.Every (ExactAt coreProgram rd)

theorem mTsR_withExact (m : MainIn) (p : MainPredsR) (rd : Reader) :
    mTsR m p.withExact rd = (mTsR m p rd).map fun T t => T t ∧ t.Every (ExactAt coreProgram rd) := by
  unfold mTsR
  by_cases h1 : m.nd = 1 <;> by_cases h2 : m.nc = 0 <;> simp [h1, h2, MainPredsR.withExact]

theorem mCalls_length_le (σ : Val) (m : MainIn) (p : MainPredsR) (rd : Reader) :
    (mCalls σ m).tail.length ≤ (mTsR m p rd).length := by
  unfold mCalls mTsR
  by_cases h1 : m.nd = 1 <;> by_cases h2 : m.nc = 0 <;> simp [h1, h2]

theorem kidsT_dropExact {cs : List Call} {m : MainIn} {p : MainPredsR} {rd : Reader} {ks : List Tree}
    (h : KidsT cs ((fun _ => True) :: mTsR m p.withExact rd) ks) : KidsT cs ((fun _ => True) :: mTsR m p rd) ks := by
  refine kidsT_imp h (.cons (fun _ h => h) ?_)
  rw [mTsR_withExact]
  generalize mTsR m p rd = Ts
  induction Ts with
  | nil => exact .nil
  | cons T Ts ih => exact .cons (fun _ h => h.1) ih

/-! ## `main`'s node -/

/-- **A valid node of `main` whose callees' trees satisfy `p.withExact` is exact at every node**, and they satisfy
`p`. -/
theorem main_every {m : MainIn} {p : MainPredsR} {rd : Reader} {σ : Val} {bufs : List ℕ} {ks : List Tree}
    (hval : (Memory.Tree.node fn_idx% «main» σ bufs ks).Valid coreProgram rd [] [])
    (hT : KidsT (mCalls σ m) ((fun _ => True) :: mTsR m p.withExact rd) ks) (hc : calls (mEvs σ) = mCalls σ m) :
    (Memory.Tree.node fn_idx% «main» σ bufs ks).Every (ExactAt coreProgram rd) := by
  have hval' := hval
  obtain ⟨fn, hf, -, es, vs, hw, -, -, hkv⟩ := hval'
  rw [find_main] at hf
  cases hf
  rw [walk_main σ] at hw
  cases hw
  rw [hc] at hkv
  have hl := mCalls_length_le σ m p rd
  unfold mCalls at hkv hT hl
  match ks, hkv, hT with
  | k0 :: ks', ⟨hn0, hv0, hkv'⟩, ⟨_, hT'⟩ =>
    rw [mTsR_withExact] at hT'
    obtain ⟨-, hE⟩ := kidsT_every hkv' hl hT'
    refine Tree.every_node.mpr ⟨exactAt_of_pins find_main main_pinned hval rd, ?_⟩
    rw [Tree.EveryKids]
    refine ⟨?_, hE⟩
    rw [ite_eq_left rfl] at hv0
    exact every_exact_of_free exponent_tables_exactFree hv0 hn0 rd

/-! ## The callees with computed hints -/

variable (fs : FnId → ℕ) (cert : FnId → V → ℕ) (fp : ℕ) (iv : Digest256) (s : NodeStatement)
  (w : NodeWitness)

/-- **`MainGoalsRR`'s fields still given in E form**: `main_loop3` (free, its whole-body check too heavy),
`main_loop4`, the raw leanPCS statement's loop, the children's two loops and the merge's loop (`aggregate_claims`' is
`mainGoalsRR_agE`). -/
structure MainGoalsRE (SK : FnId → ℕ) (p : MainPredsR) (b : MainBs) : Prop where
  rawX : (hm fs fp iv s w).nrx ≠ 0 →
    CompleteAtDTBR fs cert 23 fn_idx% «main_loop3» (hLmain fs fp iv s w)
      ([1, gen ^ (hm fs fp iv s w).nrx, lastG ((hm fs fp iv s w).nlx + (hm fs fp iv s w).nxd),
        (hm fs fp iv s w).a77]) (Returns []) p.withExact.P2
      ((hm fs fp iv s w).nrx * iterK fs SK fn_idx% «main_loop3» + fs fn_idx% «main_loop3»)
  rawS : (hm fs fp iv s w).nrs ≠ 0 →
    CompleteAtDTBR fs cert 23 fn_idx% «main_loop4» (hLmain fs fp iv s w)
      [1, gen ^ (hm fs fp iv s w).nrs, lastG ((hm fs fp iv s w).nls + (hm fs fp iv s w).nsd),
        B1.Digest.markE * gen ^ (hm fs fp iv s w).nrx, (hm fs fp iv s w).a80, (hm fs fp iv s w).tabsW] (Returns [])
      p.withExact.P3 ((hm fs fp iv s w).nrs * iterK fs SK fn_idx% «main_loop4» + fs fn_idx% «main_loop4»)
  rawP : (hm fs fp iv s w).nrp ≠ 0 →
    CompleteAtDTBR fs cert 23 fn_idx% «main_loop5» (hLmain fs fp iv s w)
      ((hm fs fp iv s w).lpArgs 1) (Returns []) p.withExact.Pr b.Br
  kidSt : (hm fs fp iv s w).nc ≠ 0 →
    CompleteAtDTBR fs cert 23 fn_idx% «main_loop7» (hLmain fs fp iv s w)
      ((hm fs fp iv s w).kidStArgs 1) (Returns []) p.withExact.P5 b.B5
  kidPf : (hm fs fp iv s w).nc ≠ 0 →
    CompleteAtDTBR fs cert 23 fn_idx% «main_loop8» (hLmain fs fp iv s w)
      ((hm fs fp iv s w).kidPfArgs 1) (Returns []) p.withExact.P6 b.B6
  merge : (hm fs fp iv s w).nm ≠ 0 →
    CompleteAtDTBR fs cert 23 fn_idx% «main_loop9» (hLmain fs fp iv s w)
      ((hm fs fp iv s w).mgArgs 1) (Returns []) p.withExact.Pm b.Bm

variable {fs cert fp iv s w}

/-- **`MainGoalsRR` with every node exact**: the callees with computed hints' E forms, the others exact for free. -/
theorem MainGoalsRR.withExact {SK : FnId → ℕ} {p : MainPredsR} {b : MainBs}
    (h : MainGoalsRR fs cert fp iv s w SK p b) (hE : MainGoalsRE fs cert fp iv s w SK p b)
    (hag : (hm fs fp iv s w).nc ≠ 0 →
      CompleteAtDTBR fs cert 20 fn_idx% «aggregate_claims» (hLmain fs fp iv s w)
        [gen ^ (hm fs fp iv s w).nc, (hm fs fp iv s w).a394, (hm fs fp iv s w).a400,
          (hm fs fp iv s w).a406, (hm fs fp iv s w).a417] (Returns []) p.withExact.Pa b.Ba) :
    MainGoalsRR fs cert fp iv s w SK p.withExact b where
  clx := h.clx.andEvery (everyAll_exact claim_list_digest_exactFree).everyOn
  cls := h.cls.andEvery (everyAll_exact claim_list_digest_exactFree).everyOn
  clp := h.clp.andEvery (everyAll_exact claim_list_digest_exactFree).everyOn
  rawX := hE.rawX
  rawS := hE.rawS
  rawP := hE.rawP
  dv := fun hn => (h.dv hn).andEvery (everyAll_exact da_verify_exactFree).everyOn
  kidSt := hE.kidSt
  kidPf := hE.kidPf
  merge := hE.merge
  ag := hag

variable {bytecode : List K}

/-- **`main`'s callees on the honest run within their bounds, every node exact**: the route R ones given, the static
and route S ones exact for free. -/
theorem mainGoalsTBR_honestE {SB SK : FnId → ℕ} {Pws Pvs Pms : ℕ → Tree → Prop} {Bw Bv Bm : ℕ → ℕ} {q : MainPops}
    (hbl : bytecode.length = 2 ^ 23) (hr : NodeRelation bytecode iv s w) (hl : GuestLimits s w)
    (hS : MainStatics fs SB SK) (hPS : MainPopsS fs fp iv s w q)
    (hR : MainGoalsRR fs cert fp iv s w SK (mainPredsHP fs SB SK Bw Bv Bm Pws Pvs Pms iv s w q).withExact
      (mainBsH fs SB SK Bw Bv Bm s w)) :
    MainGoalsTBR fs cert fp iv s w SB SK (mainPredsHP fs SB SK Bw Bv Bm Pws Pvs Pms iv s w q).withExact
      (mainBsH fs SB SK Bw Bv Bm s w) := by
  have hg : MainStaticGoalsB fs cert fp iv s w SB SK := mainStaticGoalsB_of hbl hr hl hS.main
  exact {
    clx := hR.clx
    cls := hR.cls
    clp := hR.clp
    dupX := fun hn =>
      (((hg.dupX hn).toR.withPopsN fun rd hl hL t rets htn hv _ => hPS.dupX hn rd hl hL t rets htn hv).andEvery
        (everyAll_exact dupX_exactFree).everyOn).mono le_rfl fun _ _ h => ⟨h.1.2, h.2⟩
    dupS := fun hn =>
      (((hg.dupS hn).toR.withPopsN fun rd hl hL t rets htn hv _ => hPS.dupS hn rd hl hL t rets htn hv).andEvery
        (everyAll_exact dupS_exactFree).everyOn).mono le_rfl fun _ _ h => ⟨h.1.2, h.2⟩
    dupP := fun hn =>
      (((hg.dupP hn).toR.withPopsN fun rd hl hL t rets htn hv _ => hPS.dupP hn rd hl hL t rets htn hv).andEvery
        (everyAll_exact dupP_exactFree).everyOn).mono le_rfl fun _ _ h => ⟨h.1.2, h.2⟩
    rawX := hR.rawX
    rawS := hR.rawS
    rawP := hR.rawP
    leanPcsPin := fun hn => ((hg.leanPcsPin hn).toR.andEvery (everyAll_exact leanPcsPin_exactFree).everyOn).mono le_rfl
      fun _ _ h => ⟨trivial, h.2⟩
    dv := hR.dv
    kidSt := hR.kidSt
    kidPf := hR.kidPf
    merge := hR.merge
    ag := hR.ag
    st := (hg.st.toR.andEvery (everyAll_exact statement_digest_exactFree).everyOn).mono le_rfl
      fun _ _ h => ⟨trivial, h.2⟩ }

/-- **`main`'s completeness on the honest run within its words, every node exact**: the callees' trees
satisfying `(mainPredsHP …).withExact`. -/
theorem main_honest_budgetBRE {SB SK : FnId → ℕ} {Pws Pvs Pms : ℕ → Tree → Prop} {Bw Bv Bm : ℕ → ℕ} {q : MainPops}
    (hbl : bytecode.length = 2 ^ 23) (hr : NodeRelation bytecode iv s w) (hl : GuestLimits s w)
    (het : EtPlaced fs cert)
    (hS : MainStatics fs SB SK) (hPS : MainPopsS fs fp iv s w q)
    (hR : MainGoalsRR fs cert fp iv s w SK (mainPredsHP fs SB SK Bw Bv Bm Pws Pvs Pms iv s w q).withExact
      (mainBsH fs SB SK Bw Bv Bm s w)) :
    ∃ (n : ℕ) (L : B1.Main.Layout), n ≤ Bmain fs SB SK Bw Bv Bm fp iv s w ∧
      Within L fp n ∧ (∀ q ∈ L, fp + fs fn_idx% «main» ≤ q.1) ∧ DisjL L ∧
      (∀ q ∈ hLmain fs fp iv s w, q ∈ L) ∧
      ∀ rd, LowDef 23 rd → B1.Main.MemL rd L →
        LoadHolds rd 1 0 (digestHalves (statementDigest iv s)).1 →
        LoadHolds rd gen 0 (digestHalves (statementDigest iv s)).2 →
        RelAtInT coreProgram fs cert rd (fun i => i < 2) (fun _ => False) fp n fn_idx% «main» [] []
          (fun t => ∃ σ bufs ks, t = .node fn_idx% «main» σ bufs ks ∧ MVals rd σ (hm fs fp iv s w) ∧
            KidsT (mCalls σ (hm fs fp iv s w))
              ((fun _ => True) ::
                mTsR (hm fs fp iv s w) (mainPredsHP fs SB SK Bw Bv Bm Pws Pvs Pms iv s w q).withExact rd) ks ∧
            calls (mEvs σ) = mCalls σ (hm fs fp iv s w) ∧ bufs = mSizes (hData iv s w)) :=
  main_honest_relAtInTBR hbl hr hl het (mainGoalsTBR_honestE hbl hr hl hS hPS hR)

end
end LeanVM.Guest.B1.Main
