/-
  Guest.Functions.Main.MainGoalsL5TBR

  `main`'s children loop on the honest run within its words, its callees' trees satisfying predicates of the
  memory (`mainGoalL5TBR`), the children's `verify_sub` calls and claim lists given (`VerifySubGoalsTBR`,
  `ChildListGoalsTBR`).
-/

module

import Guest.Functions.Main.MainPushes
public import Guest.Data.NameStrings
public import Guest.Functions.Main.MainGoalsHL5TB
public import Guest.CompletenessBounds.BoundedL
import Guest.ValRef
import Guest.Data.ValNames.main_loop4
public import Guest.Functions.Main.MainGoalsHL5T
public import Guest.Functions.Main.MainHonestT
public import Guest.Functions.Main.MainGoalsClT
import Guest.Functions.Main.KidCoverAtB
import Guest.CompletenessBounds.BoundedR
import Guest.Functions.Da.LevelsComplete
import Guest.Memory.GuestWf
import Guest.Functions.Digest.Range
import Guest.Value.FieldBits
import Mathlib.Data.List.GetD
import Mathlib.Tactic.NormNum

/-!
# The children loop, its callees' predicates of the memory

`l5_stepAtTBR`, `l5_completeAtTBR`: child `c` and the rest of the loop, and the loop from every counter,
within `l5ChainB`, the callees `CompleteAtDTBR`. `VerifySubGoalsTBR`, `ChildListGoalsTBR`: each child's
`verify_sub` call and claim lists' digests so; `mainGoalL5TBR`: the loop from the counter `0` with them.
`L5NodeD`, `L5FromD`, `l5_stepAtTBRD`: the same with a predicate on each statement digest's tree, implied by its
digest of the child's statement (`MeaningStatementDigest`).
-/

namespace LeanVM.Guest.Functions.Main

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Node
open Common.Parameters (gen)
open LeanVM.Guest.Functions.Digest LeanVM.Guest.Functions.ForwardEval
open LeanVM.Guest (GuestLimits)
open LeanVM.Guest.Functions.Da (SlOk slEvs_holds regionL_of_mem limb0_gen_pow_mul exists_of_length_succ)
open LeanVM.Guest.Functions (CompleteAtD CompleteAtDT CompleteAtDTB CompleteAtDTBR CompleteAtL CompleteAtLR completeAtLR_tail KidsDTB KidsDTBR
  kidsBoundL Returns Kid OutsOk CallsMatch RegionsOk outRegion
  DisjL Within disj_append disj_nil kidsFromIn_of_kidsD regionsOk_of within_append bufL bufL_within
  bufL_disj bufL_region LowDef)
open Common
open Common.KeccakHash

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- The predicates on `main_loop4`'s block's four calls' trees, `Pd` on the statement digest's. -/
def l5Ts4D (Px Ps Pd Pv : Tree → Prop) : List (Tree → Prop) := [Px, Ps, Pd, Pv]

/-- `l5Ts` with `Pd` on the statement digest's tree. -/
def l5TsD (Px Ps Pd Pv Tt : Tree → Prop) : List (Tree → Prop) := l5Ts4D Px Ps Pd Pv ++ [Tt]

/-- `L5Node` with `Pd` on the statement digest's tree. -/
def L5NodeD (k : KidH) (Px Ps Pd Pv Tt : Tree → Prop) (t : Tree) : Prop :=
  ∃ σ bufs ks, t = .node fn_idx% «main_loop4» σ bufs ks ∧
    σ (.n (val% «main_loop4» "child_meta[0]")) = gen ^ k.ex ∧ σ (.n (val% «main_loop4» "child_meta[1]")) = gen ^ k.es ∧
    calls (l5Evs σ) = l5CallList σ ∧ KidsT (l5CallList σ) (l5TsD Px Ps Pd Pv Tt) ks

/-- `L5From` with `Pds c` on iteration `c`'s statement digest's tree. -/
def L5FromD (ex es : ℕ → ℕ) (Pxs Pss Pds Pvs : ℕ → Tree → Prop) : ℕ → ℕ → Tree → Prop
  | 0, _, _ => False
  | m + 1, c, t => ∃ σ bufs ks, t = .node fn_idx% «main_loop4» σ bufs ks ∧
      σ (.n (val% «main_loop4» "child_meta[0]")) = gen ^ ex c ∧
      σ (.n (val% «main_loop4» "child_meta[1]")) = gen ^ es c ∧ calls (l5Evs σ) = l5CallList σ ∧
      KidsT (l5CallList σ) (l5TsD (Pxs c) (Pss c) (Pds c) (Pvs c) (L5FromD ex es Pxs Pss Pds Pvs m (c + 1))) ks

/-- **A predicate of a callee's trees from their names, validity and memory.** -/
theorem _root_.LeanVM.Guest.Functions.CompleteAtDTB.toRQ {k : ℕ} {f : FnId} {Lin : Layout} {args : List E}
    {Out : List E → Layout → Prop} {T : Tree → Prop} {Q : Reader → Tree → Prop} {B : ℕ}
    (h : CompleteAtDTB fs cert k f Lin args Out T B)
    (hQ : ∀ rd rets Lout, Out rets Lout → MemL rd Lin → ∀ t, t.name = f → t.Valid coreProgram rd args rets →
      Q rd t) :
    CompleteAtDTBR fs cert k f Lin args Out Q B := fun fp =>
  let ⟨n, Lown, rets, Lout, hn, ho, hw, hd, hr⟩ := h fp
  ⟨n, Lown, rets, Lout, hn, ho, hw, hd, fun rd hl hm =>
    let ⟨t, ⟨hn', hv, hrest⟩, _⟩ := hr rd hl hm
    ⟨t, ⟨hn', hv, hrest⟩, hQ rd rets Lout ho (Main.memL_append.mp hm).2 t hn' hv⟩⟩

variable (fs cert)

/-- **One child of `main_loop4` within its bound, placed, its tree exposed**, its statement digest's tree satisfying
`Pd` (implied by its digest): its callees within their bounds, the tail call within `Bt`, their trees satisfying
predicates of the memory. -/
theorem l5_stepAtTBRD (SB : FnId → ℕ)
    (hSD : TotalLe coreProgram fs fn_idx% «statement_digest» (fun _ => SB fn_idx% «statement_digest»))
    {Bt Bv Bx Bs : ℕ} {Lin : Layout} {W D Pi Cr nk c : ℕ}
    {lxt cover lxs lst spc lss s0 s1 gsq cfresh : E} {k : KidH} {Px Ps Pd Pv Tt : Reader → Tree → Prop}
    (hPd : ∀ rd t args rets, t.name = fn_idx% «statement_digest» → t.Valid coreProgram rd args rets →
      MeaningStatementDigest rd args rets → Pd rd t)
    (hnk : nk < 2 ^ 34) (hc : c + 1 ≤ nk)
    (hk : KidOkC fs cert Lin W D Pi Cr lxt cover lxs lst spc lss s0 s1 gsq cfresh c k)
    (htail : c + 1 < nk → CompleteAtLR fs cert 23 fn_idx% «main_loop4» Lin
      [gen ^ (c + 1), gen ^ nk, gen ^ W, lxt, cover, lxs, lst, spc, lss, gen ^ Cr,
        gen ^ D, s0, s1, gen ^ Pi, gsq, cfresh] (Returns []) Tt (· ≤ Bt))
    (hVT : CompleteAtDTBR fs cert 20 fn_idx% «verify_sub» Lin
      [(k.pi s0 s1).1, (k.pi s0 s1).2, s0, s1, gsq, cfresh * gen ^ (24 * c)] (Returns []) Pv Bv)
    (hXT : CompleteAtDTBR fs cert 23 fn_idx% «child_claim_list_digest» Lin [lxt, cover, k.base, lxs, gen ^ k.ex]
      (Returns [k.cx.1, k.cx.2]) Px Bx)
    (hST : CompleteAtDTBR fs cert 23 fn_idx% «child_claim_list_digest» Lin
      [lst, spc, k.base * gen ^ k.ex, lss, gen ^ k.es] (Returns [k.cs.1, k.cs.2]) Ps Bs) :
    CompleteAtLR fs cert 23 fn_idx% «main_loop4» Lin
      [gen ^ c, gen ^ nk, gen ^ W, lxt, cover, lxs, lst, spc, lss, gen ^ Cr,
        gen ^ D, s0, s1, gen ^ Pi, gsq, cfresh] (Returns [])
      (fun rd => L5NodeD k (Px rd) (Ps rd) (Pd rd) (Pv rd) (Tt rd))
      (· ≤ fs fn_idx% «main_loop4» + (if c + 1 < nk then Bt else fs (tailKey fn_idx% «main_loop4»)) +
        l5K SB Bx Bs Bv) := by
  -- the rest of the loop
  obtain ⟨Bt', hRest⟩ := completeAtLR_tail (fs := fs) (cert := cert) (g := fn_idx% «main_loop4»)
    (last := c + 1 = nk) fun h => htail (by omega)
  refine ⟨fs fn_idx% «main_loop4» + Bt', fun fp cur hcur => ?_⟩
  -- the callees
  let ks : List Kid :=
    [⟨fn_idx% «child_claim_list_digest», true, [lxt, cover, k.base, lxs, gen ^ k.ex], Lin,
        Returns [k.cx.1, k.cx.2]⟩,
      ⟨fn_idx% «child_claim_list_digest», true, [lst, spc, k.base * gen ^ k.ex, lss, gen ^ k.es], Lin,
        Returns [k.cs.1, k.cs.2]⟩,
      ⟨fn_idx% «statement_digest», true, [s0, s1, k.cx.1, k.cx.2, k.cs.1, k.cs.2, k.da.1, k.da.2,
        gen ^ Cr * gen ^ (24 * c)], Lin, Returns [(k.pi s0 s1).1, (k.pi s0 s1).2]⟩,
      ⟨fn_idx% «verify_sub», true, [(k.pi s0 s1).1, (k.pi s0 s1).2, s0, s1, gsq,
        cfresh * gen ^ (24 * c)], Lin, Returns []⟩]
  have ksd := statement_completeAtB fs cert (κ := 23) (Lin := Lin)
      (args := [s0, s1, k.cx.1, k.cx.2, k.cs.1, k.cs.2, k.da.1, k.da.2, gen ^ Cr * gen ^ (24 * c)])
      (rets := [(k.pi s0 s1).1, (k.pi s0 s1).2]) SB hSD fun rd hm => by
    obtain ⟨-, -, -, -, -, -, hdef⟩ := hk.mem rd hm
    exact ⟨k.defer, hk.defer_len, by rw [← pow_add]; exact hdef, rfl⟩
  have ksdD : CompleteAtDTBR fs cert 23 fn_idx% «statement_digest» Lin
      [s0, s1, k.cx.1, k.cx.2, k.cs.1, k.cs.2, k.da.1, k.da.2, gen ^ Cr * gen ^ (24 * c)]
      (Returns [(k.pi s0 s1).1, (k.pi s0 s1).2]) Pd (SB fn_idx% «statement_digest») :=
    ksd.toRQ fun rd rets Lout ho hm t hn hv => by
      obtain ⟨rfl, -⟩ := ho
      obtain ⟨-, -, -, -, -, -, hdef⟩ := hk.mem rd hm
      exact hPd rd t _ _ hn hv ⟨k.defer, hk.defer_len, by rw [← pow_add]; exact hdef, rfl⟩
  have hokB : KidsDTBR fs cert 23 ks (fun rd => l5Ts4D (Px rd) (Ps rd) (Pd rd) (Pv rd))
      [Bx, Bs, SB fn_idx% «statement_digest», Bv] :=
    ⟨fun _ => hXT, fun _ => hST, fun _ => ksdD, fun _ => hVT.lowMono (by norm_num), trivial⟩
  obtain ⟨Nk, Lk, outs, hNB, hoo, hW, hD, -, hKids⟩ :=
    Functions.kidsFromInT_of_kidsDTBR (fs := fs) (cert := cert) 23 ks (fun rd => l5Ts4D (Px rd) (Ps rd) (Pd rd) (Pv rd))
      [Bx, Bs, SB fn_idx% «statement_digest», Bv] hokB cur
  have hNB' : Nk ≤ Bx + Bs + SB fn_idx% «statement_digest» + Bv := by
    refine hNB.trans ?_
    simp [ks, kidsBoundL]; omega
  have hl0 : outs.length = 4 := hoo.length
  obtain ⟨o1, t1, rfl, hl1⟩ := exists_of_length_succ hl0
  obtain ⟨o2, t2, rfl, hl2⟩ := exists_of_length_succ hl1
  obtain ⟨o3, t3, rfl, hl3⟩ := exists_of_length_succ hl2
  obtain ⟨o4, t4, rfl, hl4⟩ := exists_of_length_succ hl3
  obtain rfl := List.eq_nil_of_length_eq_zero hl4
  obtain ⟨h1, h2, h3, h4, -⟩ := hoo
  obtain ⟨nt, Lt, hlt, hBdt, hWt, hDt, hRt⟩ :=
    hRest (fp + fs fn_idx% «main_loop4») (cur + Nk) (by omega)
  -- the layout
  refine ⟨Nk + nt, Lk ++ Lt, [], [], ?_, ⟨rfl, rfl⟩, ?_,
    by rw [List.nil_append]; exact disj_append hD hDt hW hWt le_rfl, fun rd hlow hm => ?_⟩
  · show _ ≤ _
    simp only [l5K]
    by_cases hlast : c + 1 = nk
    · obtain ⟨rfl, rfl⟩ := hlt hlast
      simp only [show ¬ c + 1 < nk by omega, ↓reduceIte]
      omega
    · have := hBdt hlast
      simp only [show c + 1 < nk by omega, ↓reduceIte]
      omega
  · rw [List.nil_append, within_append]
    exact ⟨hW.mono le_rfl (by omega), hWt.mono (by omega) (by omega)⟩
  simp only [List.nil_append] at hm
  obtain ⟨hm1, hLin⟩ := Main.memL_append.mp hm
  obtain ⟨hLk, hmt⟩ := Main.memL_append.mp hm1
  have ht := hRt rd hlow (Main.memL_append.mpr ⟨hmt, hLin⟩)
  obtain ⟨hb0, hb1, hd0, hd1, hpi0, hpi1, -⟩ := hk.mem rd hLin
  obtain ⟨rW0, rW1, rD0, rD1, rPi0, rPi1⟩ := hk.reg
  -- the block
  have hV := l5_core (rd := rd) (c := c) (N := gen ^ nk) (written := gen ^ W) (lxt := lxt)
    (cover := cover) (lxs := lxs) (lst := lst) (spc := spc) (lss := lss) (carried := gen ^ Cr)
    (dadig := gen ^ D) (s0 := s0) (s1 := s1) (cpi := gen ^ Pi) (gsq := gsq)
    (cfresh := cfresh) (cx0 := k.cx.1) (cx1 := k.cx.2) (cs0 := k.cs.1) (cs1 := k.cs.2)
    (d0 := k.da.1) (d1 := k.da.2) (p0 := (k.pi s0 s1).1) (p1 := (k.pi s0 s1).2)
    hlow hk.ex_lt hk.es_lt
    (by rw [loadHolds_mul_gen_pow, Nat.add_zero]; exact hb0)
    (by rw [gen_sq', loadHolds_mul_gen_pow, Nat.add_zero]; exact hd0)
    (by rw [gen_sq', loadHolds_mul_gen_pow]; exact hd1)
    (by rw [gen_sq', loadHolds_mul_gen_pow, Nat.add_zero]; exact hpi0)
    (by rw [gen_sq', loadHolds_mul_gen_pow]; exact hpi1)
    (by rw [loadHolds_mul_gen_pow]; exact hb1)
  set args : List E := [gen ^ c, gen ^ nk, gen ^ W, lxt, cover, lxs, lst, spc, lss, gen ^ Cr,
    gen ^ D, s0, s1, gen ^ Pi, gsq, cfresh] with hargs
  set σ := l5σ rd args (l5W k.ex k.es k.cx.1 k.cx.2 k.cs.1 k.cs.2 (k.pi s0 s1).1 (k.pi s0 s1).2)
    with hσ
  have pr : ∀ i (hi : i < 16), σ (.n i) = args.getD i 0 := hV.par
  -- the path
  have hw' := Main.walk_straight σ [] (l5Pre ++ [l5Tail]) l5Pre_straight
  rw [← l5Body_split, l5Body] at hw'
  rw [← l5_body] at hw'
  obtain ⟨hpd, hpa, hpad, hpc⟩ := Main.straight_parts σ _ l5Pre_straight
  have hal : allocs σ ((l5Pre ++ [l5Tail]).flatMap (Main.slEvs σ)) = [] := by
    rw [hpa, show (l5Pre ++ [l5Tail]).filterMap Main.Stmt.allocSz = [] from rfl]; rfl
  have h59 : decide (σ (.n (val% «main_loop4» "s21#2")) ≠ 0) = decide (c + 1 ≠ nk) := by
    rw [hV.v59]
    refine decide_eq_decide.mpr ⟨fun h he => h (by rw [he]; exact e_add_eq_zero_iff.mpr rfl),
      fun h he => h ?_⟩
    exact gen_pow_inj' (by omega) (by omega) (e_add_eq_zero_iff.mp he)
  have hcalls : calls ((l5Pre ++ [l5Tail]).flatMap (Main.slEvs σ)) =
      [⟨fn_idx% «child_claim_list_digest», [.n (val% «main_loop4» "lx_table"), .n (val% «main_loop4» "cover"), .n (val% «main_loop4» "base"), .n (val% «main_loop4» "lx_slots_g"), .n (val% «main_loop4» "child_meta[0]")], [.n (val% «main_loop4» "cx_0"), .n (val% «main_loop4» "cx_1")], true⟩,
        ⟨fn_idx% «child_claim_list_digest», [.n (val% «main_loop4» "lean_sphincs_table"), .n (val% «main_loop4» "sp_cover"), .n (val% «main_loop4» "cs_0~2"), .n (val% «main_loop4» "lean_sphincs_slots_g"), .n (val% «main_loop4» "child_meta[1]")], [.n (val% «main_loop4» "cs_0"), .n (val% «main_loop4» "cs_1")], true⟩,
        ⟨fn_idx% «statement_digest», [.n (val% «main_loop4» "iv_0"), .n (val% «main_loop4» "iv_1"), .n (val% «main_loop4» "cx_0"), .n (val% «main_loop4» "cx_1"), .n (val% «main_loop4» "cs_0"), .n (val% «main_loop4» "cs_1"), .n (val% «main_loop4» "pi_0~2"), .n (val% «main_loop4» "pi_0~3"), .n (val% «main_loop4» "carried")],
          [.n (val% «main_loop4» "pi_0"), .n (val% «main_loop4» "pi_1")], true⟩,
        ⟨fn_idx% «verify_sub», [.n (val% «main_loop4» "pi_0"), .n (val% «main_loop4» "pi_1"), .n (val% «main_loop4» "iv_0"), .n (val% «main_loop4» "iv_1"), .n (val% «main_loop4» "g_squares"), .n (val% «main_loop4» "s18#5")], [], true⟩] ++
      [⟨fn_idx% «main_loop4», [.n (val% «main_loop4» "s21#4"), .n (val% «main_loop4» "bound"), .n (val% «main_loop4» "written"), .n (val% «main_loop4» "lx_table"), .n (val% «main_loop4» "cover"), .n (val% «main_loop4» "lx_slots_g"), .n (val% «main_loop4» "lean_sphincs_table"), .n (val% «main_loop4» "sp_cover"), .n (val% «main_loop4» "lean_sphincs_slots_g"), .n (val% «main_loop4» "child_carried"), .n (val% «main_loop4» "da_digests"),
          .n (val% «main_loop4» "iv_0"),
        .n (val% «main_loop4» "iv_1"), .n (val% «main_loop4» "child_pi"), .n (val% «main_loop4» "g_squares"), .n (val% «main_loop4» "child_fresh")], [], decide (c + 1 ≠ nk)⟩] := by
    rw [hpc, show (l5Pre ++ [l5Tail]).filterMap Main.Stmt.callS =
      [(none, fn_idx% «child_claim_list_digest», [.n (val% «main_loop4» "lx_table"), .n (val% «main_loop4» "cover"), .n (val% «main_loop4» "base"), .n (val% «main_loop4» "lx_slots_g"), .n (val% «main_loop4» "child_meta[0]")], [.n (val% «main_loop4» "cx_0"), .n (val% «main_loop4» "cx_1")]),
        (none, fn_idx% «child_claim_list_digest», [.n (val% «main_loop4» "lean_sphincs_table"), .n (val% «main_loop4» "sp_cover"), .n (val% «main_loop4» "cs_0~2"), .n (val% «main_loop4» "lean_sphincs_slots_g"), .n (val% «main_loop4» "child_meta[1]")], [.n (val% «main_loop4» "cs_0"), .n (val% «main_loop4» "cs_1")]),
        (none, fn_idx% «statement_digest», [.n (val% «main_loop4» "iv_0"), .n (val% «main_loop4» "iv_1"), .n (val% «main_loop4» "cx_0"), .n (val% «main_loop4» "cx_1"), .n (val% «main_loop4» "cs_0"), .n (val% «main_loop4» "cs_1"), .n (val% «main_loop4» "pi_0~2"), .n (val% «main_loop4» "pi_0~3"), .n (val% «main_loop4» "carried")],
          [.n (val% «main_loop4» "pi_0"), .n (val% «main_loop4» "pi_1")]),
        (none, fn_idx% «verify_sub», [.n (val% «main_loop4» "pi_0"), .n (val% «main_loop4» "pi_1"), .n (val% «main_loop4» "iv_0"), .n (val% «main_loop4» "iv_1"), .n (val% «main_loop4» "g_squares"), .n (val% «main_loop4» "s18#5")], []),
        (some (.n (val% «main_loop4» "s21#2")), fn_idx% «main_loop4», [.n (val% «main_loop4» "s21#4"), .n (val% «main_loop4» "bound"), .n (val% «main_loop4» "written"), .n (val% «main_loop4» "lx_table"), .n (val% «main_loop4» "cover"), .n (val% «main_loop4» "lx_slots_g"), .n (val% «main_loop4» "lean_sphincs_table"), .n (val% «main_loop4» "sp_cover"), .n (val% «main_loop4» "lean_sphincs_slots_g"),
            .n (val% «main_loop4» "child_carried"),
          .n (val% «main_loop4» "da_digests"), .n (val% «main_loop4» "iv_0"), .n (val% «main_loop4» "iv_1"), .n (val% «main_loop4» "child_pi"), .n (val% «main_loop4» "g_squares"), .n (val% «main_loop4» "child_fresh")], [])] from rfl]
    simp only [List.map_cons, List.map_nil, Main.mkCall, h59, List.cons_append, List.nil_append]
  have hev : ∀ e ∈ (l5Pre ++ [l5Tail]).flatMap (Main.slEvs σ), e.Holds rd σ := by
    refine slEvs_holds fun s hs => ?_
    rcases List.mem_append.mp hs with hs | hs
    · have hk' := List.all_eq_true.mp l5_kinds s hs
      match s, hk' with
      | .atom a, _ => exact hV.atoms a (Da.mem_atomsIn hs)
      | .call .., _ => trivial
      | .callIf .., hk' => simp [l5Kind] at hk'
      | .ite .., hk' => simp [l5Kind] at hk'
      | .match_ .., hk' => simp [l5Kind] at hk'
      | .dispatch .., hk' => simp [l5Kind] at hk'
      | .ret _, hk' => simp [l5Kind] at hk'
    · rw [List.mem_singleton] at hs
      subst hs
      show IsInK (σ (.n (val% «main_loop4» "s21#2")))
      rw [hV.v59]; exact gen_pow_add_isInK _ _
  have hparams : (coreProgram.getD idx% «main_loop4» default).params.map σ = args := by
    rw [l5_params]
    refine List.ext_getElem (by simp [hargs]) fun i h1 h2 => ?_
    simp only [List.getElem_map, List.getElem_range]
    rw [pr i (by simpa using h1), List.getD_eq_getElem _ _ h2]
  have h := relAtInWT_of_walk_loop (P := coreProgram) (Tt := Tt rd) (Ts := l5Ts4D (Px rd) (Ps rd) (Pd rd) (Pv rd))
    (fs := fs) (cert := cert) (σ := σ) (rd := rd)
    (R := RegionL Lin) (D := RegionL []) (Rt := RegionL Lin) (Dt := RegionL []) (fp := fp)
    (c := cur) (Bt := Bt') (m := nt) (N := Nk) (args := args)
    (Dk := fun i => (fun _ => False) i ∨ outRegion ks [o1, o2, o3, o4] i)
    coreProgram_wf find_l5 l5_loop hparams hw' rfl hev hcalls
    (by
      rw [hal, List.sum_nil, Nat.add_zero]
      by_cases hlast : c + 1 = nk
      · simpa [hlast] using ht
      · simp only [ne_eq, hlast, not_false_eq_true, decide_true, ↓reduceIte] at ht ⊢
        rw [show [V.n (val% «main_loop4» "s21#4"), .n (val% «main_loop4» "bound"), .n (val% «main_loop4» "written"), .n (val% «main_loop4» "lx_table"), .n (val% «main_loop4» "cover"), .n (val% «main_loop4» "lx_slots_g"), .n (val% «main_loop4» "lean_sphincs_table"), .n (val% «main_loop4» "sp_cover"), .n (val% «main_loop4» "lean_sphincs_slots_g"), .n (val% «main_loop4» "child_carried"), .n (val% «main_loop4» "da_digests"), .n (val% «main_loop4» "iv_0"),
          .n (val% «main_loop4» "iv_1"), .n (val% «main_loop4» "child_pi"), .n (val% «main_loop4» "g_squares"), .n (val% «main_loop4» "child_fresh")].map σ = [σ (.n (val% «main_loop4» "s21#4")), σ (.n (val% «main_loop4» "bound")), σ (.n (val% «main_loop4» "written")),
          σ (.n (val% «main_loop4» "lx_table")), σ (.n (val% «main_loop4» "cover")), σ (.n (val% «main_loop4» "lx_slots_g")), σ (.n (val% «main_loop4» "lean_sphincs_table")), σ (.n (val% «main_loop4» "sp_cover")), σ (.n (val% «main_loop4» "lean_sphincs_slots_g")), σ (.n (val% «main_loop4» "child_carried")), σ (.n (val% «main_loop4» "da_digests")),
          σ (.n (val% «main_loop4» "iv_0")), σ (.n (val% «main_loop4» "iv_1")), σ (.n (val% «main_loop4» "child_pi")), σ (.n (val% «main_loop4» "g_squares")), σ (.n (val% «main_loop4» "child_fresh"))] from rfl,
          hV.v61, pr 1 (by omega), pr 2 (by omega), pr 3 (by omega), pr 4 (by omega),
          pr 5 (by omega), pr 6 (by omega), pr 7 (by omega), pr 8 (by omega), pr 9 (by omega),
          pr 10 (by omega), pr 11 (by omega), pr 12 (by omega), pr 13 (by omega), pr 14 (by omega),
          pr 15 (by omega)]
        exact ht)
    (by rw [hal, hpd, show (l5Pre ++ [l5Tail]).filterMap Main.Stmt.allocSz = [] from rfl]; rfl)
    (fun q hq => by
      rw [hpad, show (l5Pre ++ [l5Tail]).filterMap Main.Stmt.addrS = [] from rfl] at hq
      simp at hq)
    rfl ?_ (fun i hi => Or.inl hi) ?_ (fun i hi => by obtain ⟨q, hq, -⟩ := hi; simp at hq)
  · rw [hal, List.sum_nil, Nat.zero_add] at h
    obtain ⟨t, ht, ks', rfl, hk'⟩ := h
    refine ⟨_, ht, σ, _, ks', rfl, hV.v18, hV.v19, l5_calls σ, ?_⟩
    rw [← l5_calls σ]
    exact hk'
  · rw [hal]
    refine hKids rd σ _ _ _ ?_ hlow hLk ?_ (regionsOk_of fun kd hkd _ i hi => ?_)
    · refine ⟨rfl, rfl, fun _ => ⟨?_, ?_⟩, rfl, rfl, fun _ => ⟨?_, ?_⟩, rfl, rfl,
        fun _ => ⟨?_, ?_⟩, rfl, rfl, fun _ => ⟨?_, ?_⟩, trivial⟩
      · show [σ (.n (val% «main_loop4» "lx_table")), σ (.n (val% «main_loop4» "cover")), σ (.n (val% «main_loop4» "base")), σ (.n (val% «main_loop4» "lx_slots_g")), σ (.n (val% «main_loop4» "child_meta[0]"))] = _
        rw [pr 3 (by omega), pr 4 (by omega), hV.v17, pr 5 (by omega), hV.v18]; rfl
      · rw [(h1 rfl).1]; show [σ (.n (val% «main_loop4» "cx_0")), σ (.n (val% «main_loop4» "cx_1"))] = _; rw [hV.v29, hV.v30]
      · show [σ (.n (val% «main_loop4» "lean_sphincs_table")), σ (.n (val% «main_loop4» "sp_cover")), σ (.n (val% «main_loop4» "cs_0~2")), σ (.n (val% «main_loop4» "lean_sphincs_slots_g")), σ (.n (val% «main_loop4» "child_meta[1]"))] = _
        rw [pr 6 (by omega), pr 7 (by omega), hV.v31, pr 8 (by omega), hV.v19]
        rfl
      · rw [(h2 rfl).1]; show [σ (.n (val% «main_loop4» "cs_0")), σ (.n (val% «main_loop4» "cs_1"))] = _; rw [hV.v32, hV.v33]
      · show [σ (.n (val% «main_loop4» "iv_0")), σ (.n (val% «main_loop4» "iv_1")), σ (.n (val% «main_loop4» "cx_0")), σ (.n (val% «main_loop4» "cx_1")), σ (.n (val% «main_loop4» "cs_0")), σ (.n (val% «main_loop4» "cs_1")), σ (.n (val% «main_loop4» "pi_0~2")),
          σ (.n (val% «main_loop4» "pi_0~3")), σ (.n (val% «main_loop4» "carried"))] = _
        rw [pr 11 (by omega), pr 12 (by omega), hV.v29, hV.v30, hV.v32, hV.v33, hV.v42, hV.v43,
          hV.v39]
        rfl
      · rw [(h3 rfl).1]; show [σ (.n (val% «main_loop4» "pi_0")), σ (.n (val% «main_loop4» "pi_1"))] = _; rw [hV.v44, hV.v45]
      · show [σ (.n (val% «main_loop4» "pi_0")), σ (.n (val% «main_loop4» "pi_1")), σ (.n (val% «main_loop4» "iv_0")), σ (.n (val% «main_loop4» "iv_1")), σ (.n (val% «main_loop4» "g_squares")), σ (.n (val% «main_loop4» "s18#5"))] = _
        rw [hV.v44, hV.v45, pr 11 (by omega), pr 12 (by omega), pr 14 (by omega), hV.v54]
        rfl
      · rw [(h4 rfl).1]; rfl
    · intro q hq
      simp only [Functions.Kid.lins, ks, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_append] at hq
      rcases hq with hq | hq | hq | hq
      all_goals exact hLin q hq
    · simp only [ks, List.mem_cons, List.not_mem_nil, or_false] at hkd
      rcases hkd with rfl | rfl | rfl | rfl
      all_goals exact Or.inl (Or.inl hi)
  · intro A hA
    rw [Functions.loadAddrs_straight σ _ l5Pre_straight,
      show (l5Pre ++ [l5Tail]).filterMap Functions.Stmt.loadS =
        [(.n (val% «main_loop4» "base~0"), 0), (.n (val% «main_loop4» "child_da"), 0), (.n (val% «main_loop4» "child_da"), 1), (.n (val% «main_loop4» "s16#0"), 0), (.n (val% «main_loop4» "s17#0"), 1), (.n (val% «main_loop4» "s19#1"), 1)] from rfl] at hA
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hA
    rw [hal]
    have hW' : ∀ e, (gen ^ W * gen ^ c).limb 0 * addressOfIndex e = addressOfIndex (W + c + e) :=
        fun e => by
      rw [← pow_add, limb0_gen_pow_mul]
    have hsq : ∀ B e, (gen ^ B * (gen ^ c * gen ^ c)).limb 0 * addressOfIndex e = addressOfIndex (B
        + 2 * c + e) :=
      fun B e => by rw [gen_sq', ← pow_add, limb0_gen_pow_mul]
    rcases hA with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨W + c + 0, ?_, Or.inr (Or.inl rW0)⟩
      rw [hV.v16]; exact hW' 0
    · refine ⟨D + 2 * c + 0, ?_, Or.inr (Or.inl rD0)⟩
      rw [hV.v41]; exact hsq D 0
    · refine ⟨D + 2 * c + 1, ?_, Or.inr (Or.inl rD1)⟩
      rw [hV.v41]; exact hsq D 1
    · refine ⟨Pi + 2 * c + 0, ?_, Or.inr (Or.inl rPi0)⟩
      rw [hV.v47]; exact hsq Pi 0
    · refine ⟨Pi + 2 * c + 1, ?_, Or.inr (Or.inl rPi1)⟩
      rw [hV.v48]; exact hsq Pi 1
    · refine ⟨W + c + 1, ?_, Or.inr (Or.inl rW1)⟩
      rw [hV.v56]; exact hW' 1

/-- **One child of `main_loop4` within its bound, placed, its tree exposed**: its callees within their
bounds, the tail call within `Bt`, their trees satisfying predicates of the memory. -/
theorem l5_stepAtTBR (SB : FnId → ℕ)
    (hSD : TotalLe coreProgram fs fn_idx% «statement_digest» (fun _ => SB fn_idx% «statement_digest»))
    {Bt Bv Bx Bs : ℕ} {Lin : Layout} {W D Pi Cr nk c : ℕ}
    {lxt cover lxs lst spc lss s0 s1 gsq cfresh : E} {k : KidH} {Px Ps Pv Tt : Reader → Tree → Prop}
    (hnk : nk < 2 ^ 34) (hc : c + 1 ≤ nk)
    (hk : KidOkC fs cert Lin W D Pi Cr lxt cover lxs lst spc lss s0 s1 gsq cfresh c k)
    (htail : c + 1 < nk → CompleteAtLR fs cert 23 fn_idx% «main_loop4» Lin
      [gen ^ (c + 1), gen ^ nk, gen ^ W, lxt, cover, lxs, lst, spc, lss, gen ^ Cr,
        gen ^ D, s0, s1, gen ^ Pi, gsq, cfresh] (Returns []) Tt (· ≤ Bt))
    (hVT : CompleteAtDTBR fs cert 20 fn_idx% «verify_sub» Lin
      [(k.pi s0 s1).1, (k.pi s0 s1).2, s0, s1, gsq, cfresh * gen ^ (24 * c)] (Returns []) Pv Bv)
    (hXT : CompleteAtDTBR fs cert 23 fn_idx% «child_claim_list_digest» Lin [lxt, cover, k.base, lxs, gen ^ k.ex]
      (Returns [k.cx.1, k.cx.2]) Px Bx)
    (hST : CompleteAtDTBR fs cert 23 fn_idx% «child_claim_list_digest» Lin
      [lst, spc, k.base * gen ^ k.ex, lss, gen ^ k.es] (Returns [k.cs.1, k.cs.2]) Ps Bs) :
    CompleteAtLR fs cert 23 fn_idx% «main_loop4» Lin
      [gen ^ c, gen ^ nk, gen ^ W, lxt, cover, lxs, lst, spc, lss, gen ^ Cr,
        gen ^ D, s0, s1, gen ^ Pi, gsq, cfresh] (Returns []) (fun rd => L5Node k (Px rd) (Ps rd) (Pv rd) (Tt rd))
      (· ≤ fs fn_idx% «main_loop4» + (if c + 1 < nk then Bt else fs (tailKey fn_idx% «main_loop4»)) +
        l5K SB Bx Bs Bv) :=
  l5_stepAtTBRD fs cert SB hSD (Pd := fun _ _ => True) (fun _ _ _ _ _ _ _ => trivial) hnk hc hk htail hVT hXT hST

/-- **`main_loop4` is complete within `l5ChainB`, placed, its trees exposed**: each iteration's callees
within their bounds, their trees satisfying predicates of the memory. -/
theorem l5_completeAtTBR (SB : FnId → ℕ)
    (hSD : TotalLe coreProgram fs fn_idx% «statement_digest» (fun _ => SB fn_idx% «statement_digest»))
    {Bv Bxs Bss : ℕ → ℕ} {Lin : Layout} {W D Pi Cr nk : ℕ}
    {lxt cover lxs lst spc lss s0 s1 gsq cfresh : E} {kid : ℕ → KidH} {Pxs Pss Pvs : Reader → ℕ → Tree → Prop}
    (hnk : nk < 2 ^ 34)
    (hk : ∀ c < nk, KidOkC fs cert Lin W D Pi Cr lxt cover lxs lst spc lss s0 s1 gsq cfresh c
      (kid c))
    (hVT : ∀ c < nk, CompleteAtDTBR fs cert 20 fn_idx% «verify_sub» Lin
      [((kid c).pi s0 s1).1, ((kid c).pi s0 s1).2, s0, s1, gsq, cfresh * gen ^ (24 * c)]
      (Returns []) (fun rd => Pvs rd c) (Bv c))
    (hXT : ∀ c < nk, CompleteAtDTBR fs cert 23 fn_idx% «child_claim_list_digest» Lin
      [lxt, cover, (kid c).base, lxs, gen ^ (kid c).ex] (Returns [(kid c).cx.1, (kid c).cx.2])
      (fun rd => Pxs rd c) (Bxs c))
    (hST : ∀ c < nk, CompleteAtDTBR fs cert 23 fn_idx% «child_claim_list_digest» Lin
      [lst, spc, (kid c).base * gen ^ (kid c).ex, lss, gen ^ (kid c).es]
      (Returns [(kid c).cs.1, (kid c).cs.2]) (fun rd => Pss rd c) (Bss c)) :
    ∀ c < nk, CompleteAtDTBR fs cert 23 fn_idx% «main_loop4» Lin
      [gen ^ c, gen ^ nk, gen ^ W, lxt, cover, lxs, lst, spc, lss, gen ^ Cr,
        gen ^ D, s0, s1, gen ^ Pi, gsq, cfresh] (Returns [])
      (fun rd => L5From (fun c => (kid c).ex) (fun c => (kid c).es) (Pxs rd) (Pss rd) (Pvs rd) (nk - c) c)
      (l5ChainB fs (fun c => l5K SB (Bxs c) (Bss c) (Bv c)) (nk - c - 1) c) := by
  have key : ∀ t c, c + 1 + t = nk → CompleteAtLR fs cert 23 fn_idx% «main_loop4» Lin
      [gen ^ c, gen ^ nk, gen ^ W, lxt, cover, lxs, lst, spc, lss, gen ^ Cr,
        gen ^ D, s0, s1, gen ^ Pi, gsq, cfresh] (Returns [])
      (fun rd => L5From (fun c => (kid c).ex) (fun c => (kid c).es) (Pxs rd) (Pss rd) (Pvs rd) (t + 1) c)
      (· ≤ l5ChainB fs (fun c => l5K SB (Bxs c) (Bss c) (Bv c)) t c) := by
    intro t
    induction t with
    | zero =>
      intro c hc
      refine (l5_stepAtTBR fs cert SB hSD (Bt := 0) (Tt := fun _ _ => False) hnk (by omega)
        (hk c (by omega)) (fun h => absurd h (by omega)) (hVT c (by omega)) (hXT c (by omega))
        (hST c (by omega))).mono (fun x hx => le_of_le_of_eq hx ?_) fun _ _ ht => ht
      simp only [l5ChainB, show ¬ c + 1 < nk by omega, ↓reduceIte]
    | succ t ih =>
      intro c hc
      refine (l5_stepAtTBR fs cert SB hSD hnk (by omega) (hk c (by omega))
        (fun _ => ih (c + 1) (by omega)) (hVT c (by omega)) (hXT c (by omega)) (hST c (by omega))).mono
        (fun x hx => le_of_le_of_eq hx ?_) fun _ _ ht => ht
      simp only [l5ChainB, show c + 1 < nk by omega, ↓reduceIte]
  intro c hc
  rw [show nk - c = nk - c - 1 + 1 by omega]
  exact (key (nk - c - 1) c (by omega)).toDTBR

variable {fs cert}

/-- **Each child's `verify_sub` call complete within `Bv c`, by a tree satisfying `Pvs rd c` on the memory `rd`.** -/
def VerifySubGoalsTBR (fs : FnId → ℕ) (cert : FnId → V → ℕ) (fp : ℕ) (iv : Digest256)
    (s : NodeStatement) (w : NodeWitness) (Pvs : Reader → ℕ → Tree → Prop) (Bv : ℕ → ℕ) : Prop :=
  ∀ c (hc : c < w.children.length), CompleteAtDTBR fs cert 20 fn_idx% «verify_sub» (hLmain fs fp iv s w)
    [(digestHalves (statementDigest iv w.children[c].statement)).1,
      (digestHalves (statementDigest iv w.children[c].statement)).2,
      (digestHalves iv).1, (digestHalves iv).2, (hm fs fp iv s w).et,
      (hm fs fp iv s w).a400 * gen ^ (24 * c)] (Returns []) (fun rd => Pvs rd c) (Bv c)

theorem VerifySubGoalsTBR.goals {fp : ℕ} {iv : Digest256} {s : NodeStatement} {w : NodeWitness}
    {Pvs : Reader → ℕ → Tree → Prop} {Bv : ℕ → ℕ} (h : VerifySubGoalsTBR fs cert fp iv s w Pvs Bv) :
    VerifySubGoals fs cert fp iv s w :=
  fun c hc => ((h c hc).toDTB (T' := fun _ => True) fun _ _ _ => trivial).toDT.toD

/-- **Each child's claim lists' digests complete within `Bxs c`, `Bss c` words, by trees satisfying `Pxs rd c`,
`Pss rd c` on the memory `rd`.** -/
def ChildListGoalsTBR (fs : FnId → ℕ) (cert : FnId → V → ℕ) (fp : ℕ) (iv : Digest256)
    (s : NodeStatement) (w : NodeWitness) (Pxs Pss : Reader → ℕ → Tree → Prop) (Bxs Bss : ℕ → ℕ) : Prop :=
  ∀ c, c < w.children.length →
    CompleteAtDTBR fs cert 23 fn_idx% «child_claim_list_digest» (hLmain fs fp iv s w)
      [(hm fs fp iv s w).a77, (hm fs fp iv s w).a117, (hKid s w c).base,
        gen ^ ((hm fs fp iv s w).nlx + (hm fs fp iv s w).nxd), gen ^ (hKid s w c).ex]
      (Returns [(hKid s w c).cx.1, (hKid s w c).cx.2]) (fun rd => Pxs rd c) (Bxs c) ∧
    CompleteAtDTBR fs cert 23 fn_idx% «child_claim_list_digest» (hLmain fs fp iv s w)
      [(hm fs fp iv s w).a80,
        (hm fs fp iv s w).a117 * gen ^ ((hm fs fp iv s w).nlx + (hm fs fp iv s w).nxd),
        (hKid s w c).base * gen ^ (hKid s w c).ex,
        gen ^ ((hm fs fp iv s w).nls + (hm fs fp iv s w).nsd), gen ^ (hKid s w c).es]
      (Returns [(hKid s w c).cs.1, (hKid s w c).cs.2]) (fun rd => Pss rd c) (Bss c)

variable (fs cert)

/-- **`main`'s honest children loop is complete within `l5B`, its trees exposed**: from the counter `0`,
each child's callees by trees satisfying predicates of the memory. -/
theorem mainGoalL5TBR (SB : FnId → ℕ)
    (hSD : TotalLe coreProgram fs fn_idx% «statement_digest» (fun _ => SB fn_idx% «statement_digest»))
    {Bv Bxs Bss : ℕ → ℕ} {fp : ℕ} {iv : Digest256} {s : NodeStatement} {w : NodeWitness}
    {bytecode : List K} {Pxs Pss Pvs : Reader → ℕ → Tree → Prop} (hbl : bytecode.length = 2 ^ bytecodeVars)
    (hrel : NodeRelation bytecode iv s w) (hl : GuestLimits s w)
    (hV : VerifySubGoalsTBR fs cert fp iv s w Pvs Bv)
    (hX : ChildListGoalsTBR fs cert fp iv s w Pxs Pss Bxs Bss) : (hm fs fp iv s w).nc ≠ 0 →
    CompleteAtDTBR fs cert 23 fn_idx% «main_loop4» (hLmain fs fp iv s w)
      ((hm fs fp iv s w).l5Args 1) (Returns [])
      (fun rd => L5From (hEx w) (hEs w) (Pxs rd) (Pss rd) (Pvs rd) w.children.length 0)
      (l5B fs SB Bxs Bss Bv w) := by
  intro hnc
  have hnc16 := hl.children_le_sixteen
  have h := l5_completeAtTBR fs cert SB hSD (Bv := Bv) (Bxs := Bxs) (Bss := Bss)
    (Lin := hLmain fs fp iv s w) (W := hP fs fp iv s w 7) (D := hP fs fp iv s w 3)
    (Pi := hP fs fp iv s w 4) (Cr := hP fs fp iv s w 6) (nk := w.children.length)
    (kid := hKid s w) (Pxs := Pxs) (Pss := Pss) (Pvs := Pvs) (by omega)
    (fun c hc => kidOk cert hbl hrel hl hV.goals
      (((hX c hc).1.toDTB (T' := fun _ => True) fun _ _ _ => trivial).toDT.toD)
      (((hX c hc).2.toDTB (T' := fun _ => True) fun _ _ _ => trivial).toDT.toD) hc)
    (fun c hc => by rw [hKid_pi iv (s := s) hc]; exact hV c hc) (fun c hc => (hX c hc).1)
    (fun c hc => (hX c hc).2) 0 (by have : w.children.length ≠ 0 := hnc; omega)
  rw [pow_zero, Nat.sub_zero] at h
  exact h

end
end LeanVM.Guest.Functions.Main
