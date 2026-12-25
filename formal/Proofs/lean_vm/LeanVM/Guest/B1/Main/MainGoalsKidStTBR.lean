/-
  LeanVM.Guest.B1.Main.MainGoalsKidStTBR

  `main`'s children's statements' loop on the honest run within its words, its callees' trees satisfying
  predicates of the memory (`mainGoalKidStTBR`), the children's claim lists given (`ChildListGoalsTBR`); the
  children's `verify_sub` calls' goals for `main_loop8` (`VerifySubGoalsTBR`).
-/

module

import LeanVM.Guest.B1.Main.MainPushes
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.B1.Main.MainGoalsHKidStTB
public import LeanVM.Guest.Budget.BoundedL
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main_loop7
public import LeanVM.Guest.B1.Main.MainGoalsHKidStT
public import LeanVM.Guest.B1.Main.MainHonestT
public import LeanVM.Guest.B1.Main.MainGoalsClT
import LeanVM.Guest.B1.Main.KidCoverAtB
import LeanVM.Guest.Budget.BoundedR
import LeanVM.Guest.B1.Da.LevelsComplete
import LeanVM.Guest.Memory.GuestWf
import LeanVM.Guest.B1.Digest.Range
import LeanVM.Core.Value.FieldBits
import Mathlib.Data.List.GetD
import Mathlib.Tactic.NormNum
import LeanVM.Guest.B1.Main.KidStatements

/-!
# The children's statements' loop, its callees' predicates of the memory

`kidSt_stepAtTBR`, `kidSt_completeAtTBR`: child `c` and the rest of the loop, and the loop from every counter, within `loopChainB`, the callees `CompleteAtDTBR`. `ChildListGoalsTBR`: each child's three claim lists' digests so; `mainGoalKidStTBR`: the loop from the counter `0` with them. `VerifySubGoalsTBR`: each child's `verify_sub` call so, for the children's proofs' loop (`MainGoalsL6`).
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Value.Keccak
open LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Node
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1.Digest LeanVM.Guest.B1.Fwd
open LeanVM.Guest (GuestLimits)
open LeanVM.Guest.B1.Da (SlOk slEvs_holds regionL_of_mem limb0_gen_pow_mul exists_of_length_succ)
open LeanVM.Guest.B1 (CompleteAtDTB CompleteAtDTBR CompleteAtL CompleteAtLR completeAtLR_tail
  KidsDTB KidsDTBR kidsBoundL Returns Kid OutsOk CallsMatch RegionsOk outRegion DisjL Within
  disj_append disj_nil regionsOk_of within_append bufL bufL_within bufL_disj bufL_region LowDef)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

variable (fs cert)

/-- **One child of `main_loop7` within its bound, placed, its tree exposed**: its callees within their bounds, the tail call within `Bt`, their trees satisfying predicates of the memory. -/
theorem kidSt_stepAtTBR (SB : FnId → ℕ)
    (hSD : TotalLe coreProgram fs fn_idx% «statement_digest» (fun _ => SB fn_idx% «statement_digest»))
    {Bt Bx Bs Bp : ℕ} {Lin : Layout} {W D Pi Cr nk c : ℕ}
    {lxt cover lxs lst spc lss pct pcc pcs s0 s1 : E} {k : KidH} {Px Ps Pp Tt : Reader → Tree → Prop}
    (hnk : nk < 2 ^ 34) (hc : c + 1 ≤ nk)
    (hk : KidOkC Lin W D Pi Cr s0 s1 c k)
    (htail : c + 1 < nk → CompleteAtLR fs cert 23 fn_idx% «main_loop7» Lin
      [gen ^ (c + 1), gen ^ nk, gen ^ W, lxt, cover, lxs, lst, spc, lss, pct, pcc, pcs, gen ^ Cr,
        gen ^ D, s0, s1, gen ^ Pi] (Returns []) Tt (· ≤ Bt))
    (hXT : CompleteAtDTBR fs cert 23 fn_idx% «child_claim_list_digest» Lin [lxt, cover, k.base, lxs, gen ^ k.ex]
      (Returns [k.cx.1, k.cx.2]) Px Bx)
    (hST : CompleteAtDTBR fs cert 23 fn_idx% «child_claim_list_digest» Lin
      [lst, spc, k.base * gen ^ k.ex, lss, gen ^ k.es] (Returns [k.cs.1, k.cs.2]) Ps Bs)
    (hPT : CompleteAtDTBR fs cert 23 fn_idx% «child_claim_list_digest» Lin
      [pct, pcc, k.base * gen ^ k.ex * gen ^ k.es, pcs, gen ^ k.ep] (Returns [k.cp.1, k.cp.2]) Pp Bp) :
    CompleteAtLR fs cert 23 fn_idx% «main_loop7» Lin
      [gen ^ c, gen ^ nk, gen ^ W, lxt, cover, lxs, lst, spc, lss, pct, pcc, pcs, gen ^ Cr,
        gen ^ D, s0, s1, gen ^ Pi] (Returns [])
      (fun rd => KidStNode k (Px rd) (Ps rd) (Pp rd) (Tt rd))
      (· ≤ fs fn_idx% «main_loop7» + (if c + 1 < nk then Bt else fs (tailKey fn_idx% «main_loop7»)) +
        kidStK SB Bx Bs Bp) := by
  -- the rest of the loop
  obtain ⟨Bt', hRest⟩ := completeAtLR_tail (fs := fs) (cert := cert) (g := fn_idx% «main_loop7»)
    (last := c + 1 = nk) fun h => htail (by omega)
  refine ⟨fs fn_idx% «main_loop7» + Bt', fun fp cur hcur => ?_⟩
  -- the callees
  let ks : List Kid :=
    [⟨fn_idx% «child_claim_list_digest», true, [lxt, cover, k.base, lxs, gen ^ k.ex], Lin,
        Returns [k.cx.1, k.cx.2]⟩,
      ⟨fn_idx% «child_claim_list_digest», true, [lst, spc, k.base * gen ^ k.ex, lss, gen ^ k.es], Lin,
        Returns [k.cs.1, k.cs.2]⟩,
      ⟨fn_idx% «child_claim_list_digest», true, [pct, pcc, k.base * gen ^ k.ex * gen ^ k.es, pcs, gen ^ k.ep], Lin,
        Returns [k.cp.1, k.cp.2]⟩,
      ⟨fn_idx% «statement_digest», true, [s0, s1, k.cx.1, k.cx.2, k.cs.1, k.cs.2, k.cp.1, k.cp.2, k.da.1, k.da.2,
        gen ^ Cr * gen ^ (24 * c)], Lin, Returns [(k.pi s0 s1).1, (k.pi s0 s1).2]⟩]
  have ksd := statement_completeAtB fs cert (κ := 23) (Lin := Lin)
      (args := [s0, s1, k.cx.1, k.cx.2, k.cs.1, k.cs.2, k.cp.1, k.cp.2, k.da.1, k.da.2, gen ^ Cr * gen ^ (24 * c)])
      (rets := [(k.pi s0 s1).1, (k.pi s0 s1).2]) SB hSD fun rd hm => by
    obtain ⟨-, -, -, -, -, -, hdef⟩ := hk.mem rd hm
    exact ⟨k.defer, hk.defer_len, by rw [← pow_add]; exact hdef, hk.tops, rfl⟩
  have hokB : KidsDTBR fs cert 23 ks (fun rd => kidStTsB (Px rd) (Ps rd) (Pp rd))
      [Bx, Bs, Bp, SB fn_idx% «statement_digest»] :=
    ⟨fun _ => hXT, fun _ => hST, fun _ => hPT, fun _ => ksd.toR, trivial⟩
  obtain ⟨Nk, Lk, outs, hNB, hoo, hW, hD, -, hKids⟩ :=
    B1.kidsFromInT_of_kidsDTBR (fs := fs) (cert := cert) 23 ks (fun rd => kidStTsB (Px rd) (Ps rd) (Pp rd))
      [Bx, Bs, Bp, SB fn_idx% «statement_digest»] hokB cur
  have hNB' : Nk ≤ Bx + Bs + Bp + SB fn_idx% «statement_digest» := by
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
    hRest (fp + fs fn_idx% «main_loop7») (cur + Nk) (by omega)
  -- the layout
  refine ⟨Nk + nt, Lk ++ Lt, [], [], ?_, ⟨rfl, rfl⟩, ?_,
    by rw [List.nil_append]; exact disj_append hD hDt hW hWt le_rfl, fun rd hlow hm => ?_⟩
  · show _ ≤ _
    simp only [kidStK]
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
  have hV := kidSt_core (rd := rd) (c := c) (N := gen ^ nk) (written := gen ^ W) (lxt := lxt)
    (cover := cover) (lxs := lxs) (lst := lst) (spc := spc) (lss := lss) (pct := pct) (pcc := pcc) (pcs := pcs)
    (carried := gen ^ Cr) (dadig := gen ^ D) (s0 := s0) (s1 := s1) (cpi := gen ^ Pi) (cx0 := k.cx.1) (cx1 := k.cx.2)
    (cs0 := k.cs.1) (cs1 := k.cs.2) (cp0 := k.cp.1) (cp1 := k.cp.2)
    (d0 := k.da.1) (d1 := k.da.2) (p0 := (k.pi s0 s1).1) (p1 := (k.pi s0 s1).2)
    hlow hk.ex_lt hk.es_lt hk.ep_lt
    (by rw [loadHolds_mul_gen_pow, Nat.add_zero]; exact hb0)
    (by rw [gen_sq', loadHolds_mul_gen_pow, Nat.add_zero]; exact hd0)
    (by rw [gen_sq', loadHolds_mul_gen_pow]; exact hd1)
    (by rw [gen_sq', loadHolds_mul_gen_pow, Nat.add_zero]; exact hpi0)
    (by rw [gen_sq', loadHolds_mul_gen_pow]; exact hpi1)
    (by rw [loadHolds_mul_gen_pow]; exact hb1)
  set args : List E := [gen ^ c, gen ^ nk, gen ^ W, lxt, cover, lxs, lst, spc, lss, pct, pcc, pcs, gen ^ Cr,
        gen ^ D, s0, s1, gen ^ Pi] with hargs
  set σ := kidStσ rd args (kidStW k.ex k.es k.ep k.cx.1 k.cx.2 k.cs.1 k.cs.2 k.cp.1 k.cp.2 (k.pi s0 s1).1 (k.pi s0 s1).2)
    with hσ
  have pr : ∀ i (hi : i < 17), σ (.n i) = args.getD i 0 := hV.par
  -- the path
  have hw' := Main.walk_straight σ [] (kidStPre ++ [kidStTail]) kidStPre_straight
  rw [← kidStBody_split, kidStBody] at hw'
  rw [← kidSt_body] at hw'
  obtain ⟨hpd, hpa, hpad, hpc⟩ := Main.straight_parts σ _ kidStPre_straight
  have hal : allocs σ ((kidStPre ++ [kidStTail]).flatMap (Main.slEvs σ)) = [] := by
    rw [hpa, show (kidStPre ++ [kidStTail]).filterMap Main.Stmt.allocSz = [] from rfl]; rfl
  have hguard : decide (σ (.n (val% «main_loop7» "s23#2")) ≠ 0) = decide (c + 1 ≠ nk) := by
    rw [hV.vGuard]
    refine decide_eq_decide.mpr ⟨fun h he => h (by rw [he]; exact e_add_eq_zero_iff.mpr rfl),
      fun h he => h ?_⟩
    exact gen_pow_inj' (by omega) (by omega) (e_add_eq_zero_iff.mp he)
  have hcalls : calls ((kidStPre ++ [kidStTail]).flatMap (Main.slEvs σ)) =
      kidStCallsB ++ [⟨fn_idx% «main_loop7», kidStTailArgs, [], decide (c + 1 ≠ nk)⟩] := by
    rw [← hguard]; exact kidSt_calls σ
  have hev : ∀ e ∈ (kidStPre ++ [kidStTail]).flatMap (Main.slEvs σ), e.Holds rd σ := by
    refine slEvs_holds fun s hs => ?_
    rcases List.mem_append.mp hs with hs | hs
    · have hk' := List.all_eq_true.mp kidSt_kinds s hs
      match s, hk' with
      | .atom a, _ => exact hV.atoms a (Digest.mem_atomsIn hs)
      | .call .., _ => trivial
      | .callIf .., hk' => simp [kidStKind] at hk'
      | .ite .., hk' => simp [kidStKind] at hk'
      | .match_ .., hk' => simp [kidStKind] at hk'
      | .dispatch .., hk' => simp [kidStKind] at hk'
      | .ret _, hk' => simp [kidStKind] at hk'
    · rw [List.mem_singleton] at hs
      subst hs
      show IsInK (σ (.n (val% «main_loop7» "s23#2")))
      rw [hV.vGuard]; exact gen_pow_add_isInK _ _
  have hparams : (fn% «main_loop7»).params.map σ = args := by
    rw [kidSt_params]
    refine List.ext_getElem (by simp [hargs]) fun i h1 h2 => ?_
    simp only [List.getElem_map, List.getElem_range]
    rw [pr i (by simpa using h1), List.getD_eq_getElem _ _ h2]
  have h := relAtInWT_of_walk_loop (P := coreProgram) (Tt := Tt rd) (Ts := kidStTsB (Px rd) (Ps rd) (Pp rd))
    (fs := fs) (cert := cert) (σ := σ) (rd := rd)
    (R := RegionL Lin) (D := RegionL []) (Rt := RegionL Lin) (Dt := RegionL []) (fp := fp)
    (c := cur) (Bt := Bt') (m := nt) (N := Nk) (args := args)
    (Dk := fun i => (fun _ => False) i ∨ outRegion ks [o1, o2, o3, o4] i)
    coreProgram_wf kidSt_idx kidSt_loop hparams hw' rfl hev hcalls
    (by
      rw [hal, List.sum_nil, Nat.add_zero]
      by_cases hlast : c + 1 = nk
      · simpa [hlast] using ht
      · simp only [ne_eq, hlast, not_false_eq_true, decide_true, ↓reduceIte] at ht ⊢
        rw [show kidStTailArgs.map σ = [σ (.n (val% «main_loop7» "s23#4")), σ (.n (val% «main_loop7» "bound")), σ (.n (val% «main_loop7» "written")), σ (.n (val% «main_loop7» "lx_table")), σ (.n (val% «main_loop7» "cover")), σ (.n (val% «main_loop7» "lx_slots_g")), σ (.n (val% «main_loop7» "lean_sphincs_table")), σ (.n (val% «main_loop7» "sp_cover")), σ (.n (val% «main_loop7» "lean_sphincs_slots_g")), σ (.n (val% «main_loop7» "pc_table")), σ (.n (val% «main_loop7» "pc_cover")), σ (.n (val% «main_loop7» "pc_slots_g")), σ (.n (val% «main_loop7» "child_carried")), σ (.n (val% «main_loop7» "da_digests")), σ (.n (val% «main_loop7» "iv_0")), σ (.n (val% «main_loop7» "iv_1")), σ (.n (val% «main_loop7» "child_pi"))] from rfl,
          hV.vNext, pr 1 (by omega), pr 2 (by omega), pr 3 (by omega), pr 4 (by omega), pr 5 (by omega), pr 6 (by omega), pr 7 (by omega), pr 8 (by omega), pr 9 (by omega), pr 10 (by omega), pr 11 (by omega), pr 12 (by omega), pr 13 (by omega), pr 14 (by omega), pr 15 (by omega), pr 16 (by omega)]
        exact ht)
    (by rw [hal, hpd, show (kidStPre ++ [kidStTail]).filterMap Main.Stmt.allocSz = [] from rfl]; rfl)
    (fun q hq => by
      rw [hpad, show (kidStPre ++ [kidStTail]).filterMap Main.Stmt.addrS = [] from rfl] at hq
      simp at hq)
    rfl ?_ (fun i hi => Or.inl hi) ?_ (fun i hi => by obtain ⟨q, hq, -⟩ := hi; simp at hq)
  · rw [hal, List.sum_nil, Nat.zero_add] at h
    obtain ⟨t, ht, ks', rfl, hk'⟩ := h
    refine ⟨_, ht, σ, _, ks', rfl, hV.vEx, hV.vEs, hV.vEp, ?_⟩
    rw [← kidSt_calls σ]
    exact hk'
  · rw [hal]
    refine hKids rd σ _ _ _ ?_ hlow hLk ?_ (regionsOk_of fun kd hkd _ i hi => ?_)
    · refine ⟨rfl, rfl, fun _ => ⟨?_, ?_⟩, rfl, rfl, fun _ => ⟨?_, ?_⟩, rfl, rfl, fun _ => ⟨?_, ?_⟩, rfl, rfl,
        fun _ => ⟨?_, ?_⟩, trivial⟩
      · show [σ (.n (val% «main_loop7» "lx_table")), σ (.n (val% «main_loop7» "cover")), σ (.n (val% «main_loop7» "base")), σ (.n (val% «main_loop7» "lx_slots_g")), σ (.n (val% «main_loop7» "child_meta[0]"))] = _
        rw [pr 3 (by omega), pr 4 (by omega), hV.vBase, pr 5 (by omega), hV.vEx]; rfl
      · rw [(h1 rfl).1]; show [σ (.n (val% «main_loop7» "cx_0")), σ (.n (val% «main_loop7» "cx_1"))] = _; rw [hV.vCx0, hV.vCx1]
      · show [σ (.n (val% «main_loop7» "lean_sphincs_table")), σ (.n (val% «main_loop7» "sp_cover")), σ (.n (val% «main_loop7» "cs_0~2")), σ (.n (val% «main_loop7» "lean_sphincs_slots_g")), σ (.n (val% «main_loop7» "child_meta[1]"))] = _
        rw [pr 6 (by omega), pr 7 (by omega), hV.vSBase, pr 8 (by omega), hV.vEs]
        rfl
      · rw [(h2 rfl).1]; show [σ (.n (val% «main_loop7» "cs_0")), σ (.n (val% «main_loop7» "cs_1"))] = _; rw [hV.vCs0, hV.vCs1]
      · show [σ (.n (val% «main_loop7» "pc_table")), σ (.n (val% «main_loop7» "pc_cover")), σ (.n (val% «main_loop7» "cp_0~3")), σ (.n (val% «main_loop7» "pc_slots_g")), σ (.n (val% «main_loop7» "child_meta[2]"))] = _
        rw [pr 9 (by omega), pr 10 (by omega), hV.vPBase, pr 11 (by omega), hV.vEp]
        rfl
      · rw [(h3 rfl).1]; show [σ (.n (val% «main_loop7» "cp_0")), σ (.n (val% «main_loop7» "cp_1"))] = _; rw [hV.vCp0, hV.vCp1]
      · show [σ (.n (val% «main_loop7» "iv_0")), σ (.n (val% «main_loop7» "iv_1")), σ (.n (val% «main_loop7» "cx_0")), σ (.n (val% «main_loop7» "cx_1")), σ (.n (val% «main_loop7» "cs_0")), σ (.n (val% «main_loop7» "cs_1")), σ (.n (val% «main_loop7» "cp_0")), σ (.n (val% «main_loop7» "cp_1")), σ (.n (val% «main_loop7» "pi_0~2")), σ (.n (val% «main_loop7» "pi_0~3")), σ (.n (val% «main_loop7» "carried"))] = _
        rw [pr 14 (by omega), pr 15 (by omega), hV.vCx0, hV.vCx1, hV.vCs0, hV.vCs1, hV.vCp0, hV.vCp1, hV.vD0, hV.vD1,
          hV.vCarried]
        rfl
      · rw [(h4 rfl).1]; show [σ (.n (val% «main_loop7» "pi_0")), σ (.n (val% «main_loop7» "pi_1"))] = _; rw [hV.vP0, hV.vP1]
    · intro q hq
      simp only [B1.Kid.lins, ks, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_append] at hq
      rcases hq with hq | hq | hq | hq
      all_goals exact hLin q hq
    · simp only [ks, List.mem_cons, List.not_mem_nil, or_false] at hkd
      rcases hkd with rfl | rfl | rfl | rfl
      all_goals exact Or.inl (Or.inl hi)
  · intro A hA
    rw [B1.loadAddrs_straight σ _ kidStPre_straight,
      show (kidStPre ++ [kidStTail]).filterMap B1.Stmt.loadS =
        [(.n (val% «main_loop7» "base~0"), 0), (.n (val% «main_loop7» "child_da"), 0), (.n (val% «main_loop7» "child_da"), 1), (.n (val% «main_loop7» "s19#0"), 0), (.n (val% «main_loop7» "s20#0"), 1), (.n (val% «main_loop7» "s21#1"), 1)] from rfl] at hA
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
      rw [hV.aBase]; exact hW' 0
    · refine ⟨D + 2 * c + 0, ?_, Or.inr (Or.inl rD0)⟩
      rw [hV.vDa]; exact hsq D 0
    · refine ⟨D + 2 * c + 1, ?_, Or.inr (Or.inl rD1)⟩
      rw [hV.vDa]; exact hsq D 1
    · refine ⟨Pi + 2 * c + 0, ?_, Or.inr (Or.inl rPi0)⟩
      rw [hV.aPi0]; exact hsq Pi 0
    · refine ⟨Pi + 2 * c + 1, ?_, Or.inr (Or.inl rPi1)⟩
      rw [hV.aPi1]; exact hsq Pi 1
    · refine ⟨W + c + 1, ?_, Or.inr (Or.inl rW1)⟩
      rw [hV.aNext]; exact hW' 1

/-- **`main_loop7` is complete within its chain's words, placed, its trees exposed**: each iteration's callees within their bounds, their trees satisfying predicates of the memory. -/
theorem kidSt_completeAtTBR (SB : FnId → ℕ)
    (hSD : TotalLe coreProgram fs fn_idx% «statement_digest» (fun _ => SB fn_idx% «statement_digest»))
    {Bxs Bss Bps : ℕ → ℕ} {Lin : Layout} {W D Pi Cr nk : ℕ}
    {lxt cover lxs lst spc lss pct pcc pcs s0 s1 : E} {kid : ℕ → KidH} {Pxs Pss Pps : Reader → ℕ → Tree → Prop}
    (hnk : nk < 2 ^ 34)
    (hk : ∀ c < nk, KidOkC Lin W D Pi Cr s0 s1 c (kid c))
    (hXT : ∀ c < nk, CompleteAtDTBR fs cert 23 fn_idx% «child_claim_list_digest» Lin
      [lxt, cover, (kid c).base, lxs, gen ^ (kid c).ex] (Returns [(kid c).cx.1, (kid c).cx.2])
      (fun rd => Pxs rd c) (Bxs c))
    (hST : ∀ c < nk, CompleteAtDTBR fs cert 23 fn_idx% «child_claim_list_digest» Lin
      [lst, spc, (kid c).base * gen ^ (kid c).ex, lss, gen ^ (kid c).es]
      (Returns [(kid c).cs.1, (kid c).cs.2]) (fun rd => Pss rd c) (Bss c))
    (hPT : ∀ c < nk, CompleteAtDTBR fs cert 23 fn_idx% «child_claim_list_digest» Lin
      [pct, pcc, (kid c).base * gen ^ (kid c).ex * gen ^ (kid c).es, pcs, gen ^ (kid c).ep]
      (Returns [(kid c).cp.1, (kid c).cp.2]) (fun rd => Pps rd c) (Bps c)) :
    ∀ c < nk, CompleteAtDTBR fs cert 23 fn_idx% «main_loop7» Lin
      [gen ^ c, gen ^ nk, gen ^ W, lxt, cover, lxs, lst, spc, lss, pct, pcc, pcs, gen ^ Cr,
        gen ^ D, s0, s1, gen ^ Pi] (Returns [])
      (fun rd => KidStFrom (fun c => (kid c).ex) (fun c => (kid c).es) (fun c => (kid c).ep) (Pxs rd) (Pss rd) (Pps rd)
        (nk - c) c)
      (loopChainB fs fn_idx% «main_loop7» (fun c => kidStK SB (Bxs c) (Bss c) (Bps c)) (nk - c - 1) c) :=
  loopChain_complete fs cert (argsOf := fun c => [gen ^ c, gen ^ nk, gen ^ W, lxt, cover, lxs, lst, spc, lss, pct, pcc, pcs, gen ^ Cr,
        gen ^ D, s0, s1, gen ^ Pi])
    (T := fun t c rd => KidStFrom (fun c => (kid c).ex) (fun c => (kid c).es) (fun c => (kid c).ep) (Pxs rd) (Pss rd)
      (Pps rd) t c)
    fun _ c _ hc htail => (kidSt_stepAtTBR fs cert SB hSD hnk (by omega) (hk c (by omega)) htail (hXT c (by omega))
      (hST c (by omega)) (hPT c (by omega))).mono (fun _ h => h) fun _ _ ht => ht

variable {fs cert}

/-- **Each child's `verify_sub` call complete within `Bv c`, by a tree satisfying `Pvs rd c` on the memory `rd`.** -/
def VerifySubGoalsTBR (fs : FnId → ℕ) (cert : FnId → V → ℕ) (fp : ℕ) (iv : Digest256)
    (s : NodeStatement) (w : NodeWitness) (Pvs : Reader → ℕ → Tree → Prop) (Bv : ℕ → ℕ) : Prop :=
  ∀ c (hc : c < w.children.length), CompleteAtDTBR fs cert 20 fn_idx% «verify_sub» (hLmain fs fp iv s w)
    [(digestHalves (statementDigest iv w.children[c].statement)).1,
      (digestHalves (statementDigest iv w.children[c].statement)).2,
      (digestHalves iv).1, (digestHalves iv).2, (hm fs fp iv s w).et,
      (hm fs fp iv s w).a400 * gen ^ (24 * c)] (Returns []) (fun rd => Pvs rd c) (Bv c)

/-- **Each child's three claim lists' digests complete within `Bxs c`, `Bss c`, `Bps c` words, by trees satisfying `Pxs rd c`, `Pss rd c`, `Pps rd c` on the memory `rd`.** -/
def ChildListGoalsTBR (fs : FnId → ℕ) (cert : FnId → V → ℕ) (fp : ℕ) (iv : Digest256)
    (s : NodeStatement) (w : NodeWitness) (Pxs Pss Pps : Reader → ℕ → Tree → Prop) (Bxs Bss Bps : ℕ → ℕ) : Prop :=
  ∀ c, c < w.children.length →
    CompleteAtDTBR fs cert 23 fn_idx% «child_claim_list_digest» (hLmain fs fp iv s w)
      [(hm fs fp iv s w).a77, (hm fs fp iv s w).a117, (hKid s w c).base,
        gen ^ ((hm fs fp iv s w).nlx + (hm fs fp iv s w).nxd), gen ^ (hKid s w c).ex]
      (Returns [(hKid s w c).cx.1, (hKid s w c).cx.2]) (fun rd => Pxs rd c) (Bxs c) ∧
    CompleteAtDTBR fs cert 23 fn_idx% «child_claim_list_digest» (hLmain fs fp iv s w)
      [(hm fs fp iv s w).a80, (hm fs fp iv s w).spCover, (hKid s w c).base * gen ^ (hKid s w c).ex,
        gen ^ ((hm fs fp iv s w).nls + (hm fs fp iv s w).nsd), gen ^ (hKid s w c).es]
      (Returns [(hKid s w c).cs.1, (hKid s w c).cs.2]) (fun rd => Pss rd c) (Bss c) ∧
    CompleteAtDTBR fs cert 23 fn_idx% «child_claim_list_digest» (hLmain fs fp iv s w)
      [(hm fs fp iv s w).aPc, (hm fs fp iv s w).pcCover,
        (hKid s w c).base * gen ^ (hKid s w c).ex * gen ^ (hKid s w c).es,
        gen ^ ((hm fs fp iv s w).npc + (hm fs fp iv s w).npd), gen ^ (hKid s w c).ep]
      (Returns [(hKid s w c).cp.1, (hKid s w c).cp.2]) (fun rd => Pps rd c) (Bps c)

variable (fs cert)

/-- **`main`'s honest children's statements' loop is complete within `kidStB`, its trees exposed**: from the counter `0`, each child's claim lists by trees satisfying predicates of the memory. -/
theorem mainGoalKidStTBR (SB : FnId → ℕ)
    (hSD : TotalLe coreProgram fs fn_idx% «statement_digest» (fun _ => SB fn_idx% «statement_digest»))
    {Bxs Bss Bps : ℕ → ℕ} {fp : ℕ} {iv : Digest256} {s : NodeStatement} {w : NodeWitness}
    {bytecode : List K} {Pxs Pss Pps : Reader → ℕ → Tree → Prop} (hbl : bytecode.length = 2 ^ bytecodeVars)
    (hrel : NodeRelation bytecode iv s w) (hl : GuestLimits s w)
    (hX : ChildListGoalsTBR fs cert fp iv s w Pxs Pss Pps Bxs Bss Bps) : (hm fs fp iv s w).nc ≠ 0 →
    CompleteAtDTBR fs cert 23 fn_idx% «main_loop7» (hLmain fs fp iv s w)
      ((hm fs fp iv s w).kidStArgs 1) (Returns [])
      (fun rd => KidStFrom (hEx w) (hEs w) (hEp w) (Pxs rd) (Pss rd) (Pps rd) w.children.length 0)
      (kidStB fs SB Bxs Bss Bps w) := by
  intro hnc
  have hnc32 := hl.children_le
  have h := kidSt_completeAtTBR fs cert SB hSD (Bxs := Bxs) (Bss := Bss) (Bps := Bps)
    (Lin := hLmain fs fp iv s w) (W := hP fs fp iv s w 9) (D := hP fs fp iv s w 5)
    (Pi := hP fs fp iv s w 6) (Cr := hP fs fp iv s w 8) (nk := w.children.length)
    (kid := hKid s w) (Pxs := Pxs) (Pss := Pss) (Pps := Pps) (by omega)
    (fun c hc => kidOk (fs := fs) hbl hrel hl hc) (fun c hc => (hX c hc).1)
    (fun c hc => (hX c hc).2.1) (fun c hc => (hX c hc).2.2) 0 (by have : w.children.length ≠ 0 := hnc; omega)
  rw [pow_zero, Nat.sub_zero] at h
  exact h

end
end LeanVM.Guest.B1.Main
