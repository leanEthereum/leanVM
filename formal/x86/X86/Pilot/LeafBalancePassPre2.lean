module

public import X86.Pilot.LeafBalancePassPre1

/-!
# `prove_balance`: the pass's tasks' precondition, the mapped ranges

At a task's entry `m1` over `s..e` of the pass's `dispatch` (`P1095` at `st0`, the call's state `d1`): its stack, the
closure's environments (frame ranges, apart), `r`'s alignment, the blocks, `span`, each tree's rows (a multiple of
128 values) and `ones`, `Acc8::reduce`'s table, the range's partials and groups: mapped and not wrapping.
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Cfg X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.StackOpenModel X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer
open X86.Pilot.NC13Model
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE)

@[expose] public section

section
variable [XHost] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {k K : Nat} {m : MachineData}
  {al : List V} {be : V} {point : List V} {ls : List (List (List V × Ones))} {lam : V} {j : Nat} {r : Option V}
  {L : LSt} {chi : List V} {p : BitVec 64} {st0 : MachineState} {d1 m1 : MachineData} {s e : Nat}
  (hpre : Pre C I K m) (hK : 32 ≤ K) (h : P1095 C I k K m al be point ls lam j r L chi p st0)
  (hcl : Call1095 m st0.data d1) (hin : DispatchKit.TaskIn famP d1 s e m1)
include hpre hK h hcl hin

omit [AllocModel] hpre hK h hcl in
theorem pp_stack : 8192 ≤ (rspOf m1).toNat ∧ Mapped m1.dmem (Z m1) 8200 ∧ NoWrap (Z m1) 8200 := by
  obtain ⟨h1, h2, h3⟩ := hin.stack
  have h1' : 8192 ≤ (rspOf m1).toNat := h1
  have hz : (Z m1).toNat = (rspOf m1).toNat - 8192 := by unfold Z; exact toNat_below h1'
  exact ⟨h1', h3, by unfold NoWrap; omega⟩

theorem pp_env : (∀ q ∈ env0 m1, Mapped m1.dmem q.1 q.2) ∧ (∀ q ∈ env0 m1, NoWrap q.1 q.2) ∧
    ((Z m1, 8200) :: env0 m1).Pairwise (fun a b => Apart a.1 a.2 b.1 b.2) := by
  have hv := dvOf hK hpre h hcl
  have cg := cgOf hin
  have mem : ∀ x ∈ envL, (fa m x.1, x.2) ∈ env0 (dv d1) := fun x hx => by
    rw [env0_dv hv]; exact List.mem_map.mpr ⟨x, hx, rfl⟩
  have hfx : ∀ x ∈ envL, Mapped m1.dmem (fa m x.1) x.2 ∧ NoWrap (fa m x.1) x.2 := by
    intro x hx
    obtain ⟨hle, -⟩ := envL_le x hx
    obtain ⟨hm, hw⟩ := frm hpre h.rn.bd hle
    exact ⟨(ag_m1 hin fun q hq => .inl (ro_env (mem x hx) hq)).mapped (hm.of_kept hcl.kept), hw⟩
  rw [env0_cg cg, env0_dv hv]
  refine ⟨fun q hq => ?_, fun q hq => ?_, List.Pairwise.cons (fun q hq => ?_) ?_⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq; exact (hfx x hx).1
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq; exact (hfx x hx).2
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
    exact DispatchKit.apart_of_notIn (by show (0 : Nat) < 8200; decide) (envL_le x hx).2 fun y hz hy =>
      z_not hin hz (.inl (ro_env (mem x hx) hy))
  · rw [List.pairwise_map]
    refine envL_ok.imp_of_mem fun {a b} ha hb hab => ?_
    have la := envL_le a ha
    have lb := envL_le b hb
    unfold Apart
    rw [fa_toNat hpre (by omega), fa_toNat hpre (by omega)]
    omega

theorem pp_misc (hse : s < e) (he : e ≤ DispatchKit.nOf d1) : (rP m1).toNat % 32 = 0 ∧ nBl m1 ≠ 0 ∧ span m1 = 32 := by
  have hv := dvOf hK hpre h hcl
  have cg := cgOf hin
  obtain ⟨g1, g2, -⟩ := geo hpre
  have hbl : blkN L ≤ 128 := by unfold blkN; omega
  have he' : e ≤ blkN L := hv.n ▸ he
  refine ⟨?_, ?_, cg.sp.trans hv.sp⟩
  · rw [cg.rp, hv.rp, fa_toNat hpre (by decide)]
    omega
  · rw [cg.nbl, hv.nbl]
    intro h0
    have h1 : (BitVec.ofNat 64 (blkN L)).toNat = 0 := by rw [h0]; rfl
    rw [lt64 (by omega)] at h1
    omega

/-- Tree `t`'s rows (a multiple of 128 values) and `ones`. -/
theorem pp_rows {t : Nat} (ht : t < 3) : (rowsN m1 t).toNat % 128 = 0 ∧
    Mapped m1.dmem (rowsP m1 t) (16 * (rowsN m1 t).toNat) ∧ NoWrap (rowsP m1 t) (16 * (rowsN m1 t).toNat) ∧
    Mapped m1.dmem (onesP m1 t) (16 * onesN m1 t) ∧ NoWrap (onesP m1 t) (16 * onesN m1 t) := by
  have hv := dvOf hK hpre h hcl
  have cg := cgOf hin
  obtain ⟨r1, r2, r3, r4⟩ := rows_cg cg ht
  rw [r1, r2, r3, r4]
  obtain ⟨e1, e2, e3, e4⟩ := hv.tw t ht
  obtain ⟨hV, hE, hO⟩ := h.rn.rows t ht
  have hl : (rowsN (dv d1) t).toNat = lenAt st0.data.dmem (fa m (400 + 48 * t)) := by
    rw [e2]; unfold lenAt; rw [fa_add, show 400 + 48 * t + 16 = 416 + 48 * t by omega]
  have hlen : (L.rows.getD t []).length = lenAt st0.data.dmem (fa m (400 + 48 * t)) := by
    have hE' : vecE st0.data.dmem (fa m (400 + 48 * t)) = L.rows.getD t [] := hE
    rw [← hE']; simp [vecE, esAt]
  have hR : Mapped st0.data.dmem (rowsP (dv d1) t) (16 * (rowsN (dv d1) t).toNat) ∧
      NoWrap (rowsP (dv d1) t) (16 * (rowsN (dv d1) t).toNat) := by
    rw [e1, hl]; exact vec_rng hV (Nat.le_refl _)
  have ha : at' (fa m (400 + 48 * t)) 24 = fa m (424 + 48 * t) := by
    rw [at_fa, show 400 + 48 * t + 24 = 424 + 48 * t by omega]
  have hO' : VecAt st0.data.dmem (fa m (424 + 48 * t)) 16 := by rw [← ha]; exact hO.1
  have hQ : Mapped st0.data.dmem (onesP (dv d1) t) (16 * onesN (dv d1) t) ∧
      NoWrap (onesP (dv d1) t) (16 * onesN (dv d1) t) := by
    rw [e3, e4]; exact vec_rng hO' (Nat.le_refl _)
  refine ⟨by rw [hl, ← hlen]; exact h.rn.n3.2.2.2.1 t ht,
    (ag_m1 hin fun q hq => .inl (ro_rows ht hq)).mapped (hR.1.of_kept hcl.kept), hR.2,
    (ag_m1 hin fun q hq => .inl (ro_ones ht hq)).mapped (hQ.1.of_kept hcl.kept), hQ.2⟩

/-- `Acc8::reduce`'s table. -/
theorem pp_T : Mapped m1.dmem AccReduce.T 16 ∧ NoWrap AccReduce.T 16 ∧
    word m1.dmem AccReduce.T = BitVec.ofNat 64 VecLanes.G0 ∧
    word m1.dmem (AccReduce.T + BitVec.ofNat 64 8) = BitVec.ofNat 64 VecLanes.G1 := by
  have hg : ∀ q, InRange AccReduce.T 16 q → m1.dmem.get? q = m.dmem.get? q := fun q hq =>
    (hin.shared q (.inl (ro_T hq))).trans (t_get hpre hK h hcl hq)
  obtain ⟨⟨tn, trd⟩, t0, t1⟩ := hpre.ar
  refine ⟨fun i hi => ?_, tn, ?_, ?_⟩
  · rw [hg _ (inRange_add tn hi)]; exact (trd i hi).1
  · rw [← t0]; exact word_congr fun i hi => hg _ (inRange_add tn (by omega))
  · rw [← t1]
    exact word_congr fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hg _ (inRange_add tn (by omega))

/-- The range's partials. -/
theorem pp_out (hse : s < e) (he : e ≤ DispatchKit.nOf d1) :
    Mapped m1.dmem (outB m1 + BitVec.ofNat 64 (192 * sOf m1)) (192 * (eOf m1 - sOf m1)) ∧
    NoWrap (outB m1 + BitVec.ofNat 64 (192 * sOf m1)) (192 * (eOf m1 - sOf m1)) := by
  have hv := dvOf hK hpre h hcl
  have cg := cgOf hin
  obtain ⟨es, ee⟩ := se_tin he hin (Nat.le_of_lt hse)
  have he' : e ≤ blkN L := hv.n ▸ he
  have hm : mxN L ≠ 0 := by intro h0; unfold blkN at he'; omega
  have hpb : (p, 192 * blkN L) ∈ parB L p := by simp [parB, hm]
  obtain ⟨-, hM, hW⟩ := h.own.live _ (mem_sp (.inr hpb)) (by simp only; omega)
  rw [cg.ob, es, ee]
  have hP : Mapped st0.data.dmem (outB (dv d1) + BitVec.ofNat 64 (192 * s)) (192 * (e - s)) ∧
      NoWrap (outB (dv d1) + BitVec.ofNat 64 (192 * s)) (192 * (e - s)) := by
    rw [hv.ob]; exact ⟨hM.shift (by omega), hW.shift (by omega) (by omega)⟩
  exact ⟨(ag_m1 hin fun q hq => .inr (.inl hq)).mapped (hP.1.of_kept hcl.kept), hP.2⟩

/-- The range's groups. -/
theorem pp_grp (hse : s < e) (he : e ≤ DispatchKit.nOf d1) {b task t j' : Nat} (hg : Grp m1 b task t j') :
    Mapped m1.dmem (grA m1 t task j') 1024 ∧ NoWrap (grA m1 t task j') 1024 := by
  have hv := dvOf hK hpre h hcl
  obtain ⟨hg', hb, hb', hA⟩ := grp_dv hse he hin hg
  rw [hA]
  obtain ⟨ht, -, -, hw, -, ha⟩ := grpOf hv (fun t ht => spLen_lt95 h ht) hg'
  obtain ⟨hV, hl⟩ := h.sp t ht
  have hmn : Mapped st0.data.dmem (grA (dv d1) t task j') 1024 ∧ NoWrap (grA (dv d1) t task j') 1024 := by
    rw [ha]; exact vec_part hV (by have := hV.le; rw [hl] at this; omega) (by decide)
  exact ⟨(ag_m1 hin fun q hq => .inr (.inr ⟨b, task, t, j', hb, hb', hg', hq⟩)).mapped (hmn.1.of_kept hcl.kept),
    hmn.2⟩

end

end

end X86.Pilot.LeafBalanceRound
