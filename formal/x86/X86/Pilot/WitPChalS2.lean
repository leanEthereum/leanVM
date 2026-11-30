module

public import X86.Pilot.WitPChalS1

/-!
# `Witness::prove`'s challenges: `sample_vec(LANE_BITS)` (walk `w79`, cut 79 to 84)

Walk `w79` (the result slot at frame 808, `ps` saved at 80, the call), then `sample_vec` by its contract
(`svCall`): the run, the lane's challenges at 808, the segment's vector at 784 and the frame words kept (`toA84`).
-/

namespace X86.Pilot.WitPChal

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts X86.Pilot.WitPWalks X86.Pilot.WitPWalksKit
  X86.Pilot.WitPSmp X86.Code.F.Prove
open X86.Pilot.StackOpenDefs (at')
open X86.Pilot.SampleVecModel (fsOf)

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **Cut 84** from the call's return. -/
theorem toA84 {C : Callees} {R : Rep C} {K k : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {seg : List V} {st st1 st2 : MachineState} (a : At79 C R K k m seg st) (h : SvAt K m 840 96 laneBits st st1)
    (so : SvOut K m 840 laneBits st st1 st2) (hpc2 : st2.pc = Host.addrOf (k + 84))
    (hcs : ∀ r, calleeSaved r = true → st2.data.regs.get64 r = st.data.regs.get64 r)
    (h64 : word st1.data.dmem (G m + BitVec.ofNat 64 64) = word st.data.dmem (G m + BitVec.ofNat 64 64))
    (h112 : word st1.data.dmem (G m + BitVec.ofNat 64 112) = psP m) :
    At84 C R K k m seg (chals (fsOf st1.data.dmem (psP m)) laneBits) st2 := by
  have kf : ∀ x, 88 ≤ x → 32 + x + 8 ≤ 840 → fw m st2.data.dmem x = fw m st.data.dmem x := fun x h1 h2 =>
    sv_fw hK hpre h so (by omega) (by omega) (.inl h2)
  have tr2 := WitPSpec.ContW.bind a.tr.1 so.run
  have sv := a.sv
  rw [aG] at sv
  obtain ⟨v1, v2, v3⟩ := sv_vecKeep hK hpre h so (v := 816) (by decide) (by decide) (.inl (by decide)) sv.1 sv.2.1
    sv.2.2
  refine ⟨hpc2, so.bd, so.sep, ⟨tr2, so.psok⟩, a.sgL, by simp [chals], ?_, ?_, ?_, ?_,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [aG]
    exact ⟨v1, v2, v3⟩
  · rw [aG]
    exact ⟨so.vec, so.els, so.fresh⟩
  · unfold fw
    rw [aG, so.kw 64 (by decide) (by decide) (.inl (by decide)), h64]
    have := a.sg
    unfold fw at this
    rwa [aG] at this
  · exact (kf 552 (by decide) (by decide)).trans a.wd.sl
  · unfold fw
    rw [aG, so.kw 112 (by decide) (by decide) (.inl (by decide))]
    exact h112
  · exact (kf 336 (by decide) (by decide)).trans a.wd.self
  · exact (kf 184 (by decide) (by decide)).trans a.wd.depth
  · exact (kf 136 (by decide) (by decide)).trans a.wd.seg
  · exact (kf 160 (by decide) (by decide)).trans a.wd.inst
  · exact (kf 208 (by decide) (by decide)).trans a.wd.cmp
  · exact (kf 192 (by decide) (by decide)).trans a.wd.cmn
  · exact (hcs .rbx rfl).trans a.rbx
  · exact (hcs .r13 rfl).trans a.r13
  · exact (hcs .rbp rfl).trans a.rbp
  · obtain ⟨g, z⟩ := sampleN_fz 4 (show StackOpenModel.Runs (StackOpenModel.Mv.sampleN (4 + 1)) _ _ _ from so.run)
    exact ⟨by rw [z (.inr (by decide))]; decide, g, SFr.keep so.hdr a.sf, so.tg (by decide),
      MkS.keep so.sk a.mks⟩
  · intro r hr
    simp only [WitPHead.old, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [WitPHead.vb_fw (kf 784 (by decide) (by decide)) (kf 792 (by decide) (by decide))]
      exact WitPHead.nps_sm so.sk a.snp
    · rw [aG]
      exact so.nps

/-- **`sample_vec(LANE_BITS)`.** -/
theorem smp2 {C : Callees} {R : Rep C} {K k : Nat} (hp : Placed code k) (hK : 400 ≤ K)
    (hsv : Spec (Labels.label svL) SampleVec.Pre SVz.PostZ) : Smp2Ok C R K k := by
  intro m hpre seg st a
  have gm := geo hpre (by omega)
  have hg := gm.g
  have a1 := gm.al1
  have a2 := gm.al2
  have h0 := gm.h0
  have h8 := gm.h8
  have hga := gm.ga
  obtain ⟨gM, gN, -⟩ := bd_stk hpre (by omega) a.bd (b := G m) (n := 87936) (by omega) (by omega)
  let E := Env.ofMachine st.data [(G m, 87936)] (fun _ => 0) (Host.addrOf (k + 84)).toBitVec
  have hwf : E.WF := by env_with [⟨gM, gN⟩] [hg, h0, h8, a1, a2]
  have hBG : B m = G m + BitVec.ofNat 64 32 := (below_add _ _).symm
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := a.bd.rsp.trans hBG
  have hm : Match E S79 st.data := by match_with using [S79] [hrsp] [hg, h0, h8, a1, a2, hga]
  walk_keep hp w79 hwf a.pc hm as st1 hm1 hc1 hpc1
  ok_split w79_ok with cs kp dx si di sp l24 l112 ww rg
  have h112 : word st1.data.dmem (G m + BitVec.ofNat 64 112) = psP m := by
    rw [hm1.word hwf (r := 0) (o := 112) (sz := 87936) (by rw [rg]; rfl) rfl (by decide), l112]
    exact a.r14
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 24) 96) := by
    have h' := hm1.sameOutside_range hwf ww (r := 0) (sz := 87936) (lo := 24) (hi := 120) rfl (gN.mono (by decide))
      (by decide)
    exact h'
  have hr0 : E.regions[0]? = some (G m, 87936) := rfl
  have h64 : word st1.data.dmem (G m + BitVec.ofNat 64 64) = word st.data.dmem (G m + BitVec.ofNat 64 64) := by
    refine (hm1.sameOutside_within hwf ww).word fun j hj hx => ?_
    obtain ⟨p, hp', b, sz, hb, h1, h2⟩ := hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)] at h1 h2
    rcases hp' with rfl | rfl
    · rw [hr0, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      dsimp only at h1 h2
      omega
    · rw [hr0, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      dsimp only at h1 h2
      omega
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 24 := (reg_of hm1 sp).trans (eval_ptr rfl 24)
  have hdi : SampleVec.outOf st1.data = G m + BitVec.ofNat 64 840 := (reg_of hm1 di).trans (eval_ptr rfl 840)
  have hsi : SampleVec.sfOf st1.data = psP m := (reg_of hm1 si).trans a.r14
  have hdx : reg st1.data .rdx = BitVec.ofNat 64 5 := (reg_of hm1 dx).trans rfl
  have hn : SampleVec.nOf st1.data = laneBits := by
    unfold SampleVec.nOf
    rw [hdx]
    rfl
  have h : SvAt K m 840 96 laneBits st st1 :=
    ⟨hsp1, hdi, hsi, hn, hk1, hf1, hm1.df, by decide, by decide, by decide, by decide⟩
  exact svCall hK hsv hpre a.bd a.sep a.tr.2 h hpc1 fun st2 hpc2 so hcs2 =>
    .done _ ⟨_, toA84 hK hpre a h so hpc2 (fun r hr => (hcs2 r hr).trans (reg_cs hm1 cs hr)) h64 h112⟩

end

end

end X86.Pilot.WitPChal
