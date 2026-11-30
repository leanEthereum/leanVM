module

public import X86.Pilot.DRdS191Kit
public import X86.Pilot.DRdS191Walks
import all X86.Pilot.DRdS191Walks
import all X86.Pilot.DRdWalks
public meta import X86.Code.F.Deferred_round
public meta import X86.Sym
public meta import X86.Pilot.DRdS191Walks

/-!
# `round`: `free(u)` (191 to 196)

`u`'s capacity is at least its length, two, so the walk from 191 reaches `free(u.ptr)` (`F4.free_step`); `F4.a196`
builds the cut after it: `u`'s old block out of the layout, everything else kept.
-/

namespace X86.Pilot.DRd

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.SampleVecModel
open X86.Pilot.ADCallees.RoundAD (selfOf msOf csOf uOf mOf hdrs blks msg smp)
open X86.Pilot.DRdWalks X86.Code.F.Deferred_round X86.Pilot.DRd.F4

@[expose] public section

section
variable [XHost] [AllocModel] {K : Nat} {m : MachineData}

/-- **The cut after `free(u)`** from what the free keeps. -/
theorem F4.a196 {k : Nat} {st st2 : MachineState} (hpre : Pre K m) (hA : A191 k K m st)
    (hpc : st2.pc = Host.addrOf (k + 196)) (hsp : rspOf st2.data = B m + BitVec.ofNat 64 16)
    (hcf : CallFrameOut m (B m) (ws m) (InAny (blks m)) st2.data)
    (hL : Lay K m st2.data.dmem [blkR m.dmem (mOf m) 16, blkR st.data.dmem (msOf m) 16,
      blkR st.data.dmem (csOf m) 16, outB m st.data.dmem (uOf m)])
    (hF : SameOutside st.data.dmem st2.data.dmem (FX K m (blkR m.dmem (uOf m) 16)))
    (h13 : reg st2.data .r13 = reg st.data .r13) (h15 : reg st2.data .r15 = uOf m) (h14 : reg st2.data .r14 = mOf m)
    (h12 : reg st2.data .r12 = reg st.data .r12) : A196 k K m st2 := by
  have hL1 := hA.h2.lay
  have hxb : blkR m.dmem (uOf m) 16 ∈ blks m := by simp [blks, hdrs]
  have rh : ∀ v ∈ hdrs m, RK st.data.dmem st2.data.dmem (v, 24) := fun v hv i hi => hF _ (nX_hdr hpre hL1 hv hi)
  have rp : ∀ r ∈ [blkR m.dmem (mOf m) 16, blkR st.data.dmem (msOf m) 16, blkR st.data.dmem (csOf m) 16,
      outB m st.data.dmem (uOf m)], RK st.data.dmem st2.data.dmem r := fun r hr i hi => hF _ (nX_ps hpre hL1 hr hi)
  have wB : ∀ o, 16 ≤ o → o + 8 ≤ 160 → word st2.data.dmem (B m + BitVec.ofNat 64 o) =
      word st.data.dmem (B m + BitVec.ofNat 64 o) := fun o h1 h2 => hF.word fun j hj => nX_B8 hpre hL1 h1 h2 hj
  have e1 := (hdr_words (rh (msOf m) (by simp [hdrs]))).2.2.2.2
  have e2 := (hdr_words (rh (csOf m) (by simp [hdrs]))).2.2.2.2
  have e3 : outB m st2.data.dmem (uOf m) = outB m st.data.dmem (uOf m) := by
    unfold outB; rw [wB 88 (by decide) (by decide)]
  have h2 := h2_after hpre hA.h2 hxb hF hcf hL hsp h13
  have hL' := h2.lay
  obtain ⟨o1, o2, o3, o4⟩ := hA.out
  refine ⟨hpc, ?_, h15, h14, h12.trans hA.r12, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, fun r hr i hi => ?_⟩
  · rw [e1, e2, e3]; exact h2
  · obtain ⟨v1, v2⟩ := vec_keep hA.ms.1 (rh _ (by simp [hdrs])) (rp _ (by simp)) hL' (by simp)
    exact ⟨v1, v2.trans hA.ms.2⟩
  · obtain ⟨v1, v2⟩ := vec_keep hA.cs.1 (rh _ (by simp [hdrs])) (rp _ (by simp)) hL' (by simp)
    exact ⟨v1, v2.trans hA.cs.2⟩
  · rw [wB 80 (by decide) (by decide)]; exact o1
  · rw [wB 96 (by decide) (by decide)]; exact o2
  · rw [wB 88 (by decide) (by decide)]; exact o3
  · rw [wB 88 (by decide) (by decide), elV_keep (p := word st.data.dmem (B m + BitVec.ofNat 64 88))
      (n := lenAt m.dmem (uOf m) / 2) fun i hi => rp (outB m st.data.dmem (uOf m)) (by simp) i
      (by unfold outB; dsimp only at hi ⊢; omega)]
    exact o4
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (hF _ (nX_hdr hpre hL1 (by simp [hdrs]) hi)).trans (hA.ut _ (by simp) i hi)
    · exact (hF _ (nX_hdr hpre hL1 (by simp [hdrs]) hi)).trans (hA.ut _ (by simp) i hi)
    · exact (hF _ (nX_ps hpre hL1 (by simp) hi)).trans (hA.ut _ (by simp) i hi)

/-- **191 to 196**: `free(u.ptr)`. -/
theorem s191 {k : Nat} (hp : Placed code k) (hcl : Calls) : S191 k K := by
  intro m st hpre hA
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  have hL := hA.h2.lay
  obtain ⟨hwn, hBW⟩ := w_geo hpre hL
  obtain ⟨hWm, hWn⟩ := hL.fx _ wFx
  dsimp only at hWm hWn
  obtain ⟨hBm, hBn⟩ := part_ok hWm hWn (Kept.refl _) (b := B m) (n := 160) (by omega) (by omega)
  obtain ⟨hUm, hUn⟩ := hL.fx (uOf m, 24) (hdrFx (by simp [hdrs]))
  obtain ⟨hMm, hMn⟩ := hL.fx (mOf m, 24) (hdrFx (by simp [hdrs]))
  dsimp only at hUm hUn hMm hMn
  have aUW := hdr_W hL (v := uOf m) (by simp [hdrs]) (by simp) (by omega)
  have aMW := hdr_W hL (v := mOf m) (by simp [hdrs]) (by simp) (by omega)
  have aUM := Lay.ap hL (i := 3) (j := 4) (by decide) (by simp)
  simp only [Fx, List.cons_append, List.getElem_cons_succ, List.getElem_cons_zero] at aUM
  have aUM' := aUM (by simp) (by simp)
  unfold Apart at aUW aMW aUM'
  dsimp only at aUW aMW
  unfold NoWrap at hBn hUn hMn
  have w72 : word st.data.dmem (B m + BitVec.ofNat 64 72) = mOf m := hA.h2.cf.words (72, reg m .r8) (by simp [ws])
  have hcu := (hdr_words (d := m.dmem) (d' := st.data.dmem) (v := uOf m) (hA.ut _ (by simp))).1
  obtain ⟨-, -, hu2, hule, -⟩ := um_blk hpre
  let E := Env.ofMachine st.data [(B m, 160), (uOf m, 24), (mOf m, 24)] (fun _ => 0)
    (Host.addrOf (k + 196)).toBitVec
  have hwf : E.WF := by env_auto
  have hm : Match E DRdWalks.S191 st.data := by
    have h0 : Match E (init [160, 24, 24] [(.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hA.h2.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial
        trivial
    refine ((h0.withAlign ?_).withAlias ?_).withAlias ?_
    · rw [Env.base_eq (b := B m) (n := 160) rfl]
      have := hpre.rd.al
      omega
    · show reg st.data .r15 = E.base 1 + BitVec.ofInt 64 0
      rw [Env.base_eq (b := uOf m) (n := 24) rfl, hA.r15]; simp
    · show E.load 0 72 8 = E.base 2 + BitVec.ofInt 64 0
      rw [Env.base_eq (b := mOf m) (n := 24) rfl, load_eq (R := [(B m, 160), (uOf m, 24), (mOf m, 24)]) rfl hBm
        (by decide), w72]; simp
  have hl0 : E.load 1 0 8 = word m.dmem (uOf m) :=
    (load_eq rfl hUm (by decide)).trans (by rw [BitVec.add_zero]; exact hcu)
  ok_split w191c_ok with k1 di1 sp1 r141 ra1 ww1 rg1
  have hcap : 2 ≤ (word m.dmem (uOf m)).toNat := Nat.le_trans hu2 hule
  walk_leaves hp w191c hwf hA.pc hm [hl0]
  have hfr := frR hm' hwf ww1 (r := 0) rfl (by decide)
  have hk1 := hm'.kept hwf
  have hlv1 : ∀ q, live st'.data.dmem q = live st.data.dmem q := live_eq hfr fun i hi hx => by
    have := inLim (lo := 8) (hi := 16) (by decide) hx
    have hg := hpre.rd.stk.wG
    have b0 := base_nw (self := ‹AllocModel›)
    unfold NoWrap at b0
    unfold Apart at hg
    rw [toNat_add_ofNat _ _ (by omega)] at this
    omega
  have hcf1 : CallFrameOut m (B m) (ws m) (InAny (blks m)) st'.data :=
    ⟨WordsAt.walk hA.h2.cf.words hm' hwf ww1 (r := 0) rfl (by simp [wordsAvoid, ws])
      (fun q hq hne => by simp only [List.mem_singleton] at hq; subst hq; exact absurd rfl hne),
      hm'.df.trans hA.h2.cf.df, fun q hq hmq => hk1 q (hA.h2.cf.kept q hq hmq)⟩
  have hsp' : rspOf st'.data = B m + BitVec.ofNat 64 8 := (reg_of hm' sp1).trans (eval_ptr rfl 8)
  have hdi : reg st'.data .rdi = (blkR m.dmem (uOf m) 16).1 := (reg_of hm' di1).trans hA.rbx
  obtain ⟨hub, -⟩ := um_blk hpre
  have hx0 : (blkR m.dmem (uOf m) 16).2 ≠ 0 := by rw [hub]; dsimp only; omega
  refine free_step (env := E) hpre hcl hpc' hsp' hcf1 (hL.keep hk1 hlv1) hx0 (by simp [blks, hdrs]) hdi
    fun st2 hpc2 hsp2 hcf2 hL2 hcs2 hf2 => .done _ ?_
  refine F4.a196 hpre hA hpc2 hsp2 hcf2 hL2 ((hfr.trans hf2).mono fun q hq => ?_)
    ((hcs2 .r13 rfl).trans (reg_all hm' k1 (by simp)))
    ((hcs2 .r15 rfl).trans ((reg_all hm' k1 (by simp)).trans hA.r15))
    ((hcs2 .r14 rfl).trans ((reg_of hm' r141).trans ((load_eq rfl hBm (by decide)).trans w72)))
    ((hcs2 .r12 rfl).trans (reg_all hm' k1 (by simp)))
  rcases hq with hq | hq
  · have := inLim (lo := 8) (hi := 16) (by decide) hq
    exact .inr (.inr ⟨by omega, by omega⟩)
  · exact hq

end

end

end X86.Pilot.DRd
