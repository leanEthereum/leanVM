module

public import X86.Pilot.WitPSvUse
public import X86.Pilot.WitPSpec
public import X86.Pilot.WitPWalks01
public import X86.Cfg.Tac2
public meta import X86.Code.F.Prove
public meta import X86.Sym

/-!
# `Witness::prove`'s challenges: `sample_vec(seg_log)` (walk `w74`, cut 74 to 79)

Walk `w74` (the result slot at frame 784, `ps`, `seg_log` saved at 32, the call), then `sample_vec` by its contract
(`svCall`): the run, the vector of the challenges at 784, the frame words kept (`toA79`).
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

/-- **Cut 79** from the call's return. -/
theorem toA79 {C : Callees} {R : Rep C} {K k : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 st2 : MachineState} (a : At74 C R K k m st) (h : SvAt K m 816 48 (shapeOf m).segLog st st1)
    (so : SvOut K m 816 (shapeOf m).segLog st st1 st2) (hpc2 : st2.pc = Host.addrOf (k + 79))
    (hcs : ∀ r, calleeSaved r = true → st2.data.regs.get64 r = st.data.regs.get64 r)
    (h64 : word st1.data.dmem (G m + BitVec.ofNat 64 64) = BitVec.ofNat 64 (shapeOf m).segLog) :
    At79 C R K k m (chals (fsOf st1.data.dmem (psP m)) (shapeOf m).segLog) st2 := by
  have kf : ∀ x, 40 ≤ x → 32 + x + 8 ≤ 816 → fw m st2.data.dmem x = fw m st.data.dmem x := fun x h1 h2 =>
    sv_fw hK hpre h so (by omega) (by omega) (.inl h2)
  have tr2 := WitPSpec.ContW.bind a.tr.1 so.run
  refine ⟨hpc2, so.bd, so.sep, ⟨tr2, so.psok⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, by simp [chals], SFr.keep so.hdr a.sf, ?_,
    MkS.keep so.sk a.mks⟩
  · exact (kf 336 (by decide) (by decide)).trans a.wd.self
  · exact (kf 184 (by decide) (by decide)).trans a.wd.depth
  · exact (kf 136 (by decide) (by decide)).trans a.wd.seg
  · exact (kf 160 (by decide) (by decide)).trans a.wd.inst
  · exact (kf 208 (by decide) (by decide)).trans a.wd.cmp
  · exact (kf 192 (by decide) (by decide)).trans a.wd.cmn
  · exact (kf 552 (by decide) (by decide)).trans a.wd.sl
  · rw [aG]
    exact ⟨so.vec, so.els, so.fresh⟩
  · unfold fw
    rw [aG, so.kw 64 (by decide) (by decide) (.inl (by decide))]
    exact h64
  · exact (hcs .r14 rfl).trans a.r14
  · exact (hcs .rbx rfl).trans a.rbx
  · exact (hcs .r13 rfl).trans a.r13
  · exact (hcs .rbp rfl).trans a.rbp
  · rw [aG]
    exact so.nps

/-- **`sample_vec(seg_log)`.** -/
theorem smp1 {C : Callees} {R : Rep C} {K k : Nat} (hp : Placed code k) (hK : 400 ≤ K)
    (hsv : Spec (Labels.label svL) SampleVec.Pre SVz.PostZ) : Smp1Ok C R K k := by
  intro m hpre st a
  have gm := geo hpre (by omega)
  have hg := gm.g
  have a1 := gm.al1
  have a2 := gm.al2
  have h0 := gm.h0
  have h8 := gm.h8
  have hga := gm.ga
  obtain ⟨gM, gN, -⟩ := bd_stk hpre (by omega) a.bd (b := G m) (n := 87936) (by omega) (by omega)
  let E := Env.ofMachine st.data [(G m, 87936)] (fun _ => 0) (Host.addrOf (k + 79)).toBitVec
  have hwf : E.WF := by env_with [⟨gM, gN⟩] [hg, h0, h8, a1, a2]
  have hBG : B m = G m + BitVec.ofNat 64 32 := (below_add _ _).symm
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := a.bd.rsp.trans hBG
  have hm : Match E S74 st.data := by match_with using [S74] [hrsp] [hg, h0, h8, a1, a2, hga]
  walk_keep hp w74 hwf a.pc hm as st1 hm1 hc1 hpc1
  ok_split w74_ok with cs kp dx si di sp l24 l64 ww rg
  have h64 : word st1.data.dmem (G m + BitVec.ofNat 64 64) = BitVec.ofNat 64 (shapeOf m).segLog := by
    rw [hm1.word hwf (r := 0) (o := 64) (sz := 87936) (by rw [rg]; rfl) rfl (by decide), l64]
    exact a.r15
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 24) 48) := by
    have h' := hm1.sameOutside_range hwf ww (r := 0) (sz := 87936) (lo := 24) (hi := 72) rfl (gN.mono (by decide))
      (by decide)
    exact h'
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 24 := (reg_of hm1 sp).trans (eval_ptr rfl 24)
  have hdi : SampleVec.outOf st1.data = G m + BitVec.ofNat 64 816 := (reg_of hm1 di).trans (eval_ptr rfl 816)
  have hsi : SampleVec.sfOf st1.data = psP m := (reg_of hm1 si).trans a.r14
  have hdx : reg st1.data .rdx = BitVec.ofNat 64 (shapeOf m).segLog := (reg_of hm1 dx).trans a.r15
  have hsl := segLog_le hpre.sh
  have hn : SampleVec.nOf st1.data = (shapeOf m).segLog := by
    unfold SampleVec.nOf
    rw [hdx, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have h : SvAt K m 816 48 (shapeOf m).segLog st st1 :=
    ⟨hsp1, hdi, hsi, hn, hk1, hf1, hm1.df, by decide, by decide, by decide, hsl⟩
  exact svCall hK hsv hpre a.bd a.sep a.tr.2 h hpc1 fun st2 hpc2 so hcs2 =>
    .done _ ⟨_, toA79 hK hpre a h so hpc2 (fun r hr => (hcs2 r hr).trans (reg_cs hm1 cs hr)) h64⟩

end

end

end X86.Pilot.WitPChal
