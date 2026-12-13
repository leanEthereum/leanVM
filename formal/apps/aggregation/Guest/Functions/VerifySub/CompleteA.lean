/-
  Guest.Functions.VerifySub.CompleteA

  `verify_sub`'s node on the value-slot IR: its three frame runs in its frame, and its completeness
  from its callees' and its honest valuation's lift obligations (`completeAt_flatDepRBPRA`).
-/

module

public import Guest.Functions.VerifySub.Honest.Kids
public import Guest.Functions.VerifySub.Completeness.Flat
public import Guest.Functions.VerifySub.Completeness.Own
public import Guest.Functions.VerifySub.Completeness.Hon
public import Guest.Functions.Terminal.KidsDepBP
public import Guest.Memory.LiftPure
import Guest.Functions.VerifySub.Body

/-!
# `verify_sub`'s node

`verify_sub` hands three sponge states to callees as runs in its frame: the out-of-domain grind's
permutation to `squeeze_point_from` (`frameAddr (.n 370)`, cells from the certificate's cell of `.n 302`),
the bus challenges' state to `verify_bus_gkr` (`.n 602`, from `.n 589`) and the batching squeeze's permutation to
`open_stacked` (`.n 2043`, from `.n 1471`). `vsRunsAt cert fp`: those runs' first cells at frame pointer `fp`;
`ChildSegs.lfr`: the runs on an honest child. They fit the frame by `Lift.RunsFit` (`lfr_within`) and are
disjoint when the certificate places them apart (`VsRunsApart`, `lfr_disj`), and their cells lie in the
path's runs on any valuation (`lfr_runs`).

`VsObl`: `completeAt_flatDepRBPRA`'s obligations on `verify_sub`'s callees `S.kids` at the own buffers' bases,
the runs `lfr` and slots `Q`: the callees' regions and reads, and a valuation of the body with every
fact the lift needs (`Qn` among them). `verify_sub_completeA`: from the callees within their bounds by trees of
their predicates (`KidsDepBPR`) and `VsObl` (the allocations' sizes are static, `vs_allocSizes`; the
allocations' values and the three `frameAddr`s' pointers are `VsObl`'s equations), `verify_sub` is complete within its frame, its buffers and its
callees' bounds, by a node of flat shape on those predicates whose valuation satisfies `Qn`.
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Node LeanVM.Guest.Memory
open LeanVM.Guest.Functions.Main (MemL RegionL)
open Common.Parameters
open Common

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **`verify_sub`'s frame runs' first cells** at frame pointer `fp`: the certificate's cells of `.n 302`,
`.n 589`, `.n 1471`. -/
def vsRunsAt (cert : FnId → V → ℕ) (fp : ℕ) : ℕ × ℕ × ℕ :=
  (fp + cert fn_idx% «verify_sub» (.n 302), fp + cert fn_idx% «verify_sub» (.n 589),
    fp + cert fn_idx% «verify_sub» (.n 1471))

/-- **The certificate places `verify_sub`'s three runs of thirteen cells apart.** -/
def VsRunsApart (cert : FnId → V → ℕ) : Prop :=
  (cert fn_idx% «verify_sub» (.n 302) + 13 ≤ cert fn_idx% «verify_sub» (.n 589) ∨
      cert fn_idx% «verify_sub» (.n 589) + 13 ≤ cert fn_idx% «verify_sub» (.n 302)) ∧
    (cert fn_idx% «verify_sub» (.n 302) + 13 ≤ cert fn_idx% «verify_sub» (.n 1471) ∨
      cert fn_idx% «verify_sub» (.n 1471) + 13 ≤ cert fn_idx% «verify_sub» (.n 302)) ∧
    (cert fn_idx% «verify_sub» (.n 589) + 13 ≤ cert fn_idx% «verify_sub» (.n 1471) ∨
      cert fn_idx% «verify_sub» (.n 1471) + 13 ≤ cert fn_idx% «verify_sub» (.n 589))

private theorem atom_mem_blockAtoms {a : Atom} : ∀ {ss : List Stmt}, Stmt.atom a ∈ ss → a ∈ Lift.blockAtoms ss
  | [], h => by cases h
  | s :: ss, h => by
    rw [Lift.blockAtoms, List.mem_append]
    rcases List.mem_cons.mp h with rfl | h
    · exact Or.inl (by simp [Lift.stmtAtoms])
    · exact Or.inr (atom_mem_blockAtoms h)

/-- The run `frameAddr p (r :: rs)` at position `n` of `verify_sub`'s body fits its frame. -/
private theorem vs_runFit (hfit : Lift.RunsFit fs cert) {p r : V} {rs : List V} {n : ℕ}
    (h : stmtsEqb [.atom (.frameAddr p (r :: rs))] ((vsCPre.drop n).take 1) = true) :
    cert fn_idx% «verify_sub» r + (rs.length + 1) ≤ fs fn_idx% «verify_sub» :=
  hfit _ _ find_vs p r rs (by
    rw [vs_body, vsT_splitPre]
    exact atom_mem_blockAtoms (List.mem_append_left _ (vs_mem_slice h List.mem_cons_self)))

/-- The three runs, by their positions in the body. -/
private theorem vs_run302 : stmtsEqb [.atom (.frameAddr (.n 370) (.n 302 :: (List.range 12).map fun i ↦ .n (303 + i)))]
    ((vsCPre.drop 312).take 1) = true := by decide +kernel

private theorem vs_run589 : stmtsEqb [.atom (.frameAddr (.n 602) (.n 589 :: (List.range 12).map fun i ↦ .n (590 + i)))]
    ((vsCPre.drop 363).take 1) = true := by decide +kernel

private theorem vs_run1471 :
    stmtsEqb [.atom (.frameAddr (.n 2043) (.n 1471 :: (List.range 12).map fun i ↦ .n (1472 + i)))]
      ((vsCPre.drop 1693).take 1) = true := by decide +kernel

/-- A run of `verify_sub`'s body is a run of its path, on any valuation. -/
private theorem vs_run_mem (σ : Val) {p r : V} {rs : List V} {n : ℕ}
    (h : stmtsEqb [.atom (.frameAddr p (r :: rs))] ((vsCPre.drop n).take 1) = true) :
    (r, rs.length + 1) ∈ runs (vsCPre.flatMap (flEvs σ)) := by
  simp only [runs, List.mem_filterMap, List.mem_flatMap]
  exact ⟨.atom (.frameAddr p (r :: rs)), ⟨_, vs_mem_slice h List.mem_cons_self, by simp [flEvs, slEvs]⟩, rfl⟩

namespace ChildSegs

variable {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)

/-- **`verify_sub`'s frame runs on an honest child**: the out-of-domain grind's permutation, the bus
challenges' state, the batching squeeze's permutation. -/
def lfr (cert : FnId → V → ℕ) (fp : ℕ) : Main.Layout :=
  [((vsRunsAt cert fp).1, cellsList S.oodSt), ((vsRunsAt cert fp).2.1, cellsList S.s3.state),
    ((vsRunsAt cert fp).2.2, cellsList S.s7.perm)]

theorem lfr_within (hfit : Lift.RunsFit fs cert) (fp : ℕ) :
    Within (S.lfr cert fp) fp (fs fn_idx% «verify_sub») := by
  have h1 := vs_runFit hfit vs_run302
  have h2 := vs_runFit hfit vs_run589
  have h3 := vs_runFit hfit vs_run1471
  simp only [List.length_map, List.length_range] at h1 h2 h3
  intro q hq
  simp only [lfr, vsRunsAt, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> simp only [cellsList, List.length_cons, List.length_nil] <;> omega

theorem lfr_disj (h : VsRunsApart cert) (fp : ℕ) : DisjL (S.lfr cert fp) := by
  simp only [DisjL, lfr, vsRunsAt, cellsList, List.length_cons, List.length_nil, List.pairwise_cons,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil,
    IsEmpty.forall_iff, implies_true, and_true]
  obtain ⟨h12, h13, h23⟩ := h
  omega

/-- **The frame runs' cells lie in the path's runs**, on any valuation. -/
theorem lfr_runs (σ : Val) (fp : ℕ) : ∀ i, RegionL (S.lfr cert fp) i →
    ∃ q ∈ runs (vsCPre.flatMap (flEvs σ)),
      fp + cert fn_idx% «verify_sub» q.1 ≤ i ∧ i < fp + cert fn_idx% «verify_sub» q.1 + q.2 := by
  rintro i ⟨q, hq, h1, h2⟩
  simp only [lfr, vsRunsAt, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · refine ⟨_, vs_run_mem σ vs_run302, ?_, ?_⟩ <;>
      simp only [cellsList, List.length_cons, List.length_nil, List.length_map, List.length_range] at h1 h2 ⊢ <;> omega
  · refine ⟨_, vs_run_mem σ vs_run589, ?_, ?_⟩ <;>
      simp only [cellsList, List.length_cons, List.length_nil, List.length_map, List.length_range] at h1 h2 ⊢ <;> omega
  · refine ⟨_, vs_run_mem σ vs_run1471, ?_, ?_⟩ <;>
      simp only [cellsList, List.length_cons, List.length_nil, List.length_map, List.length_range] at h1 h2 ⊢ <;> omega

end ChildSegs

/-- `verify_sub`'s allocations are of static sizes, on any valuation. -/
theorem vs_allocSizes (σ : Val) :
    (vsCPre.filterMap Main.Stmt.allocSz).map (fun x => x.2.elim id fun s => logG (σ s)) = vsSizes := by
  rw [vs_allocs]
  simp [vsAllocVars, vsSizes]

/-- The allocations' values, as `vsAllocVars` lists them. -/
theorem vs_allocVals (σ : Val) :
    ((vsCPre.filterMap Main.Stmt.allocSz).map Prod.fst).map σ = vsAllocVars.map fun a => σ (.n a) := by
  rw [vs_allocs]
  simp [vsAllocVars, vsSizes]

/-- **The `frameAddr`s point at their runs** when the three pointers do. -/
theorem vs_addrs_of {σ : Val} {fp : ℕ}
    (h : σ (.n 370) = ofK (addressOfIndex (vsRunsAt cert fp).1) ∧
      σ (.n 602) = ofK (addressOfIndex (vsRunsAt cert fp).2.1) ∧
      σ (.n 2043) = ofK (addressOfIndex (vsRunsAt cert fp).2.2)) :
    ∀ q ∈ vsCPre.filterMap Main.Stmt.addrS, σ q.1 = ofK (addressOfIndex (fp + cert fn_idx% «verify_sub» q.2)) := by
  rw [vs_caddrs]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro q (rfl | rfl | rfl)
  exacts [h.1, h.2.1, h.2.2]

/-- `verify_sub`'s callees at frame pointer `fp`: on the own buffers' bases, the frame runs and the slots
`Q fp`. -/
noncomputable def vsKidsAt {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)
    (fs : FnId → ℕ) (cert : FnId → V → ℕ) (sqE : ℕ) (Q : ℕ → VsKidSlots) (fp : ℕ) : List KidD :=
  S.kids (bases (fp + fs fn_idx% «verify_sub») vsSizes) sqE (vsRunsAt cert fp) (Q fp)

/-- **`verify_sub`'s lift obligations** (`completeAt_flatDepRBPRA`'s `hkr`, `hkm`, `hσ`) on an honest child:
the callees `vsKidsAt`, the frame runs `lfr`, the own buffers' words `own`, the callers' words `Lin`, the
arguments `args`, a property `Qn` of the valuation. -/
def VsObl {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c) (fs : FnId → ℕ)
    (cert : FnId → V → ℕ) (κ : ℕ) (sqE : ℕ) (Q : ℕ → VsKidSlots) (own : ℕ → List (List E)) (Lin : Main.Layout)
    (args : List E) (Qn : Reader → Val → Prop) : Prop :=
  (∀ fp outs, OutsOk (kidsAt (vsKidsAt S fs cert sqE Q fp) [] outs) outs →
    RegionsOk (fun i => RegionL Lin i ∨
        RegionL (S.lfr cert fp ++ bufL (fp + fs fn_idx% «verify_sub») vsSizes (own fp)) i)
      (fun _ => False) (kidsAt (vsKidsAt S fs cert sqE Q fp) [] outs) outs) ∧
  (∀ fp outs, OutsOk (kidsAt (vsKidsAt S fs cert sqE Q fp) [] outs) outs → ∀ rd, LowDef κ rd →
    MemL rd (S.lfr cert fp ++ bufL (fp + fs fn_idx% «verify_sub») vsSizes (own fp)) → MemL rd Lin →
    MemL rd (outsL (kidsAt (vsKidsAt S fs cert sqE Q fp) [] outs) outs) →
    MemL rd (Kid.lins (kidsAt (vsKidsAt S fs cert sqE Q fp) [] outs))) ∧
  ∀ fp (outs : List (List E × Main.Layout)), outs.length = (vsKidsAt S fs cert sqE Q fp).length →
    OutsOk (kidsAt (vsKidsAt S fs cert sqE Q fp) [] outs) outs → ∀ rd,
    LowDef κ rd → MemL rd (S.lfr cert fp ++ bufL (fp + fs fn_idx% «verify_sub») vsSizes (own fp)) →
    MemL rd Lin → MemL rd (outsL (kidsAt (vsKidsAt S fs cert sqE Q fp) [] outs) outs) →
    ∃ σ : Val, Qn rd σ ∧ (fn% «verify_sub»).params.map σ = args ∧ (∀ s ∈ vsCPre, DispOk σ s) ∧
      Stmt.HoldsList (fun _ _ _ => True) rd σ (fn% «verify_sub»).body False (fun r => r = []) ∧
      vsAllocVars.map (fun a => σ (.n a)) =
        (bases (fp + fs fn_idx% «verify_sub») vsSizes).map (fun b => ofK (addressOfIndex b)) ∧
      (σ (.n 370) = ofK (addressOfIndex (vsRunsAt cert fp).1) ∧
        σ (.n 602) = ofK (addressOfIndex (vsRunsAt cert fp).2.1) ∧
        σ (.n 2043) = ofK (addressOfIndex (vsRunsAt cert fp).2.2)) ∧
      CallsMatch σ ((vsCPre.filterMap (Stmt.callSF σ)).map (Main.mkCall σ))
        (kidsAt (vsKidsAt S fs cert sqE Q fp) [] outs) outs ∧
      ∀ q ∈ vsCPre.filterMap Stmt.loadS, ∃ i, (σ q.1).limb 0 * addressOfIndex q.2 = addressOfIndex i ∧
        (RegionL Lin i ∨ RegionL (S.lfr cert fp ++ bufL (fp + fs fn_idx% «verify_sub») vsSizes (own fp)) i ∨
          outRegion (kidsAt (vsKidsAt S fs cert sqE Q fp) [] outs) outs i)

/-- **`verify_sub` is complete on an honest child**, given its callees within their bounds `Bs` by trees of
their predicates `Ps` and its lift obligations: within `fs verify_sub + vsSizes.sum + Bs.sum`, by a node of
flat shape on those predicates whose valuation satisfies `Qn`. -/
theorem verify_sub_completeA {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)
    (hfit : Lift.RunsFit fs cert) (hap : VsRunsApart cert) (κ : ℕ) (sqE : ℕ) (Q : ℕ → VsKidSlots)
    (own : ℕ → List (List E)) (hown : ∀ fp, List.Forall₂ (fun c s => c.length ≤ s) (own fp) vsSizes)
    (Lin : Main.Layout) (args : List E) (names : List FnId) (Bs : List ℕ) (Ps : List (Reader → Tree → Prop))
    (Qn : Reader → Val → Prop)
    (hn : ∀ fp, List.Forall₂ (fun k n ↦ ∀ pv, (k pv).f = n) (vsKidsAt S fs cert sqE Q fp) names)
    (hkc : ∀ fp, KidsDepBPR fs cert κ (vsKidsAt S fs cert sqE Q fp) Bs Ps)
    (hob : VsObl S fs cert κ sqE Q own Lin args Qn) :
    CompleteAtDTBR fs cert κ fn_idx% «verify_sub» Lin args (Returns [])
      (fun rd t => Budget.FlatShape coreProgram fn_idx% «verify_sub» (namedP fs names Bs (Ps.map (· rd))) t ∧
        ∃ σ bufs ks, t = .node fn_idx% «verify_sub» σ bufs ks ∧ Qn rd σ)
      (fs fn_idx% «verify_sub» + vsSizes.sum + Bs.sum) :=
  completeAt_flatDepRBPRA find_vs vs_not_loop κ Lin args [] (vs_body.trans vsT_splitPre) vs_cflat vs_notIte
    vsSizes own hown (S.lfr cert) (S.lfr_within hfit) (S.lfr_disj hap) (vsKidsAt S fs cert sqE Q) names Bs Ps Qn
    hn hkc hob.1 hob.2.1 fun fp outs hlen ho rd hlow hB hLin hLo =>
      let ⟨σ, hQ, hp, hdo, hh, hbuf, haddr, hcm, hld⟩ := hob.2.2 fp outs hlen ho rd hlow hB hLin hLo
      ⟨σ, hQ, hp, hdo, hh, vs_allocSizes σ, (vs_allocVals σ).trans hbuf, vs_addrs_of haddr, S.lfr_runs σ fp, hcm,
        hld⟩

end
end LeanVM.Guest.Functions.VerifySub
