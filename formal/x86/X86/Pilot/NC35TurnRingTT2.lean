module

public import X86.Pilot.NC35TurnRingTT
public import X86.Pilot.NC35TurnRingT484
public import X86.Pilot.NC35TurnConst
import all X86.Pilot.NC35TurnRingTW6
import all Kraken.Mem

/-!
# `Terms::project`'s pool task (`New_call_35`): the run's fold written, the registers reloaded

From 572 (`R572`): the run's tag byte set, `memcpy(run + 1, G + 1696, 1055)` (the fold at run offset 32 is frame
1727's), the state after ring `b` (`step572`, `pr_succ_fold`). From 578 (`R578`): `transpose_bits`' constants and the
registers reloaded, to the merge (`step578`).
-/

namespace X86.Pilot.NC35TurnRingTT2

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_35 X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyWalks X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre1
open X86.Pilot.NC35BodyPre2 X86.Pilot.NC35BodyPre3 X86.Pilot.NC35TurnDefs X86.Pilot.NC35TurnKit
open X86.Pilot.NC35TurnKit2 X86.Pilot.NC35TurnWalks X86.Pilot.NC35TurnConst X86.Pilot.NC35TurnRingTDefs
open X86.Pilot.NC35TurnRingTM X86.Pilot.NC35TurnRingTW6 X86.Pilot.NC35TurnRingTT X86.Pilot.NC35TurnRingT484
open X86.Pilot.NC35FinRingKit (InWin win_stk win_fr stk_map mc_src)

@[expose] public section

/-- A byte a walk wrote as the literal 1. -/
theorem byte1 [Labels] {E : Env} {S : SState} {st : MachineData} (hm : Match E S st) (hwf : E.WF) {r o sz : Nat}
    (hr : S.regions[r]? = some sz) (ho : o < sz) (h : loadSym S.mem r o 1 = .lit 1) :
    st.dmem.get? (E.base r + BitVec.ofNat 64 o) = some 1 := by
  have hl := hm.read hwf hr (o := o) (n := 1) (by omega) (by decide)
  rw [h] at hl
  cases hg : st.dmem.get? (E.base r + BitVec.ofNat 64 o) with
  | none =>
    exfalso
    simp only [Mem.loadInt, Mem.loadBytes, List.range_one, List.map_cons, List.map_nil, BitVec.add_zero, hg,
      List.mapM_cons, id] at hl
    simp at hl
  | some v =>
    rw [loadInt_of_get? _ _ 1 (fun _ => v) (fun i hi => by
      obtain rfl : i = 0 := by omega
      simpa using hg)] at hl
    simp only [List.range_one, List.map_cons, List.map_nil, Int.ofBytes, List.foldr_cons, List.foldr_nil,
      Int.zero_mul, Int.zero_add, Option.some.injEq, Int.ofNat_inj] at hl
    exact congrArg some (UInt8.toNat_inj.mp (by rw [hl]; rfl))

variable [AllocModel] [XHost]

/-- **The run's fold written** (572 to 578). -/
theorem step572 {k : Nat} (hp : Placed code k) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    {m : MachineData} (hpre : Pre m) {t h : Nat} {d0 : DataMem} {A : Alc} {b : Nat} (st : MachineState)
    (hR : R572 k m t h d0 A b st) : Eventually (stepX) (R578 k m t h d0 A b) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  have hG := hR.rg
  have hF := hG.fx
  have hB := hF.bd
  have hk := hB.cf.kept
  have hb := hG.lt
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨m1, n1, a01, e1⟩ := runRegion hpre hB hb
  have n1' := n1
  unfold NoWrap at n1'
  have hrb := hB.heap.rb (by omega_only [hb])
  have hZ := apart_fresh (hpre.kMap.of_kept hB.k0) hpre.kNw (by omega_only []) hrb.fresh hrb.nw (by omega_only [hb])
  unfold Apart at hZ
  let E := Env.ofMachine st.data [(F m, 5920), (runA A b, 3136)] (fun _ => 0) (Host.addrOf (k + 578)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmF, hnF⟩, ⟨m1, n1⟩, trivial⟩ (List.pairwise_pair.mpr a01)
  have hrsp : st.data.regs.get64 .rsp = F m + BitVec.ofNat 64 32 := by rw [rsp_fold, hB.rsp, f32]
  have hal : (F m).toNat % 2 ^ 5 = 0 := by omega_only [f0, g2, g3]
  have h13 : st.data.regs.get64 .r13 = runA A b + BitVec.ofNat 64 0 := by rw [BitVec.add_zero]; exact hR.r13
  have h12 : st.data.regs.get64 .r12 = F m + BitVec.ofNat 64 1728 := hR.r12.trans (f_g m 1696).symm
  have hm : Match E S572 st.data := by match_with using [S572] [hrsp, h13, h12] [hal]
  ok_split w572_ok with adi asi adx asp a12 akp ab1 aww arg
  walk_open hp w572 hwf hR.pc hm [] [] as st1 hm1 hc1 hpc1
  have hk1 := hm1.kept hwf
  have hsp1 : rspOf st1.data = F m + BitVec.ofNat 64 24 := (reg_of hm1 asp).trans (eval_ptr rfl 24)
  have hsp1n : (rspOf st1.data).toNat + 8 = (G m).toNat := by
    rw [hsp1, f_add hpre (by decide)]; omega_only [f0, g3]
  have hdst : Memcpy.dst st1.data = runA A b + BitVec.ofNat 64 1 := (reg_of hm1 adi).trans (eval_ptr rfl 1)
  have hsrc : Memcpy.src st1.data = G m + BitVec.ofNat 64 1696 :=
    (reg_of hm1 asi).trans ((eval_ptr rfl 1728).trans (f_g m 1696))
  have hlen : Memcpy.len st1.data = 1055 := by
    show (st1.data.regs.get64 .rdx).toNat = _
    rw [reg_of hm1 adx]; rfl
  have hdf1 : st1.data.df = false := hm1.df.trans (hB.cf.df.trans hpre.df)
  have eD : (Memcpy.dst st1.data).toNat = A.rp.toNat + 3136 * b + 1 := by
    rw [hdst, toNat_add_ofNat _ _ (by omega_only [n1']), e1]
  have eS : (Memcpy.src st1.data).toNat = (G m).toNat + 1696 := by rw [hsrc, g_add hpre (by decide)]
  have ez : (Memcpy.zone st1.data).toNat = (G m).toNat - 48 := by
    unfold Memcpy.zone; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega_only [hsp1n, g3]
  obtain ⟨sM, sN, -, sZ⟩ := mc_src hpre (hk.trans hk1) (o := 0) (a := 1696) (n := 1055) (by decide) (by decide)
    hsrc (.inl (by decide)) hsp1n
  obtain ⟨zM, zN⟩ := stk_map hpre (hk.trans hk1) (a := Memcpy.zone st1.data) (n := 48) (by omega_only [ez, g3])
    (by omega_only [ez, g3, g4, g0, g1])
  have hP1 : Memcpy.Pre st1.data := by
    refine ⟨?_, ?_, hlen ▸ sM, hlen ▸ sN, ?_, zM, zN, ?_, hlen ▸ sZ, ?_, hdf1⟩
    · rw [hlen]; exact mapped_sub (m1.of_kept hk1) n1 (by omega_only [eD, e1]) (by omega_only [eD, e1])
    · rw [hlen]; unfold NoWrap; omega_only [eD, e1, n1']
    · rw [hlen]; unfold Apart; omega_only [eD, eS, hZ, hb, g3, g4, g0, g1]
    · rw [hlen]; unfold Apart; omega_only [eD, ez, hZ, hb, g3, g4, g0, g1]
    · have : (G m).toNat % 32 = 0 := g2
      omega_only [this, hsp1n]
  refine call_leaf hpc1 hmc hP1 fun st2 hpc2 hsp2 hQ => ?_
  obtain ⟨hby, -, hf2, hsv2⟩ := hQ
  have hsp2' : rspOf st2.data = G m := (rsp_back hsp1 hsp2).trans (f32 m)
  -- What the walk and `memcpy` change.
  let X : BitVec 64 → Prop := fun q => InWin m [(0, 0)] q ∨
    ((runA A b).toNat ≤ q.toNat ∧ q.toNat < (runA A b).toNat + 1056)
  have hf1 : SameOutside st.data.dmem st1.data.dmem X := (hm1.sameOutside_within hwf aww).mono
    fun q ⟨p, hp', b', sz, hbq, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl
      · simp only [E, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hbq
        obtain ⟨rfl, rfl⟩ := hbq
        exact .inl ⟨by omega_only [h1, f1], .inr (by omega_only [h2, f0, g3])⟩
      · simp only [E, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hbq
        obtain ⟨rfl, rfl⟩ := hbq
        exact .inr ⟨h1, by omega_only [h2]⟩
  have hf2' : SameOutside st1.data.dmem st2.data.dmem X := hf2.mono fun q hq => by
    rcases hq with hq | hq
    · rw [hlen, inRange_iff (by omega_only [eD, e1, n1']), eD] at hq
      exact .inr ⟨by omega_only [hq, e1], by omega_only [hq, e1]⟩
    · rw [inRange_iff (by omega_only [ez, g3, g5]), ez] at hq
      exact .inl ⟨by omega_only [hq, g3], .inr (by omega_only [hq, g3])⟩
  have hf : SameOutside st.data.dmem st2.data.dmem X := hf1.trans hf2' |>.mono fun _ h => h.elim id id
  have hGX : GX m d0 [(0, 0)] X := fun q hq => by
    rcases hq with hq | hq
    · exact .inl ⟨win_stk hpre hq, win_fr hq⟩
    · exact .inr (run_fresh hB.heap hb hq.1 (by omega_only [hq.2]))
  have hk2 : Kept st.data.dmem st2.data.dmem := hk1.trans hsv2.2.1
  have hdf2 : st2.data.df = st.data.df := hsv2.2.2.trans hm1.df
  have hr : ∀ q ∈ [Reg64.rbx, .rbp, .r15], st2.data.regs.get64 q = st.data.regs.get64 q := fun q hq => by
    have hcq : calleeSaved q = true := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> rfl
    rw [hsv2.1 q hcq]; exact reg_all hm1 akp hq
  have hcf := hB.cf.keep hf (sv_safe hpre hB.k0 fun q h => by
    rcases h with h | h
    · exact .inl (win_stk hpre h).2
    · exact .inr (.inr (run_fresh hB.heap hb h.1 (by omega_only [h.2])).1)) hdf2 hk2
  have hw := gx_w hpre hB.k0 hGX
  have hfw : ∀ o, o + 8 ≤ 5888 → fwd m st2.data.dmem o = fwd m st.data.dmem o := fun o ho =>
    fwd_win hpre hf hw (lo := 0) (hi := 5888) (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; subst hw; exact .inl (Nat.le_refl _))
      (by decide) (Nat.zero_le _) ho
  have hFx := fx_gen hpre hF hf hGX (by decide) (by decide) hk2 hcf hsp2' ((hr .rbp (by simp)).trans hB.rbp)
    ((hr .r15 (by simp)).trans hB.r15)
  -- Run `b`'s words afterwards.
  have hkeep : ∀ o, 1056 ≤ o → o + 8 ≤ 3136 →
      word st2.data.dmem (runA A b + BitVec.ofNat 64 o) = word st.data.dmem (runA A b + BitVec.ofNat 64 o) :=
    fun o h1 h2 => hf.word fun i hi hx => by
      rw [add_off] at hx
      rcases hx with hx | hx
      · have := win_stk hpre hx
        rw [toNat_add_ofNat _ _ (by omega_only [n1', h2, hi])] at this
        omega_only [this, e1, hZ, hb, h2, hi, g0, g1, g4]
      · rw [toNat_add_ofNat _ _ (by omega_only [n1', h2, hi])] at hx
        omega_only [hx, h1]
  have hfo : ∀ i < 128, word st2.data.dmem (runA A b + BitVec.ofNat 64 (32 + 8 * i)) =
      foldW m.dmem (tbP m b) (blk m t h) i := fun i hi => by
    have hdM : Mapped st2.data.dmem (Memcpy.dst st1.data) (Memcpy.len st1.data) := hP1.dMap.of_kept hsv2.2.1
    rw [show 32 + 8 * i = 1 + (31 + 8 * i) by omega, ← add_off, ← hdst,
      word_of_bytesOf hby hP1.sMap hdM (by rw [hlen]; omega_only [hi]), hsrc, add_off,
      show 1696 + (31 + 8 * i) = 1727 + 8 * i by omega]
    have e : word st1.data.dmem (G m + BitVec.ofNat 64 (1727 + 8 * i)) =
        word st.data.dmem (G m + BitVec.ofNat 64 (1727 + 8 * i)) := hf1.word fun j hj hx => by
      rw [add_off] at hx
      rcases hx with hx | hx
      · rcases hx.2 with ⟨w, hw', a, c, _⟩ | c
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'; subst hw'
          rw [g_add hpre (by omega_only [hi, hj])] at c; omega_only [c]
        · rw [g_add hpre (by omega_only [hi, hj])] at c; omega_only [c]
      · rw [g_add hpre (by omega_only [hi, hj])] at hx
        omega_only [hx, e1, hZ, hb, hi, hj, g3, g4, g0, g1]
    rw [e]
    exact hR.fold i hi
  have hb1 : st2.data.dmem.get? (runA A b) = some 1 := by
    rw [hf2 _ fun hq => ?_]
    · have := byte1 hm1 hwf (r := 1) (sz := 3136) (by rw [arg]; rfl) (by decide) ab1
      rwa [Env.base_eq rfl, BitVec.add_zero] at this
    rcases hq with hq | hq
    · rw [hlen, inRange_iff (by omega_only [eD, e1, n1']), eD] at hq; omega_only [hq, e1]
    · rw [inRange_iff (by omega_only [ez, g3, g5]), ez] at hq; omega_only [hq, e1, hZ, hb, g3, g4, g0, g1]
  have hsucc := pr_succ_fold (m := m) (t := t) (h := h) hb hR.nz hR.untag
  refine .done _ ⟨hpc2, ⟨hFx, hb, (hr .rbx (by simp)).trans hG.rbx, (hfw 96 (by decide)).trans hG.w96,
    (hfw 128 (by decide)).trans hG.w128, (hfw 176 (by decide)).trans hG.w176⟩, ?_⟩
  refine ps_run hpre hB.k0 hB.heap hb hf (fun q hq => ?_) hR.ps rfl (fun r hr' => ?_) ?_ (fun _ i hi => ?_)
    (fun i hi => ?_) (fun i hi => ?_)
  · rcases hq with hq | hq
    · exact .inl (win_stk hpre hq)
    · exact .inr (by rw [inRange_iff (by omega_only [n1'])]; omega_only [hq.1, hq.2])
  · rw [hsucc r]; simp only [hr', ↓reduceIte]
  · rw [hsucc b]; simpa only [↓reduceIte] using hb1
  · rw [hsucc b]; simp only [↓reduceIte]; exact hfo i hi
  · rw [hsucc b]; simp only [↓reduceIte]
    rw [hkeep _ (by omega_only []) (by omega_only [hi])]
    exact hR.ps.mass b hb i hi
  · rw [hsucc b]; simp only [↓reduceIte]
    rw [hkeep _ (by omega_only []) (by omega_only [hi])]
    exact hR.ps.sig b hb i hi

end

end X86.Pilot.NC35TurnRingTT2
