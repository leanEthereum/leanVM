module

public import X86.Pilot.NC39AKit3
public import X86.Pilot.NC39Iface

/-!
# `eq_sums`' fold block task: `block`

The vector zeroed (60) to `block(b, n, blocks)` and back (68).
-/

namespace X86.Pilot.NC39A

open X86.Sym X86.Cfg X86.Code.F.New_call_08289a04 X86.Pilot.NC39Walks X86.Pilot.NC39Model X86.Alloc X86.AllocModel

@[expose] public section

variable [AllocModel] [XHostV]

/-- **The vector zeroed**: `block(b, n, blocks)`. -/
theorem a60Ok {k : Nat} (hp : Placed code k) (hbl : Spec (Labels.label blockL) Block.Pre Block.Post) :
    NC39Iface.A60Ok k := by
  intro m hpre b p st hA
  obtain ⟨g1, g2, g3, g4⟩ := gp hpre
  have hK := hA.bk
  have hb : b ≤ eOf m := Nat.le_of_lt hK.lt
  have hB := hK.bs
  obtain ⟨hmG, hnG⟩ := mapG hpre hB.cf.kept
  have hmN := ro_map hB hpre.nC
  have hmK := ro_map hB hpre.bC
  have a1 := ro_apartG hpre hpre.nC
  have a2 := ro_apartG hpre hpre.bC
  have a3 := hpre.nb
  let E := Env.ofMachine st.data [(G m, 336), (ntP m, 8), (bkP m, 8)] (fun _ => 0)
    (Host.addrOf (k + 68)).toBitVec
  have hwf : E.WF :=
    Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hmN, hpre.nC.nw⟩, ⟨hmK, hpre.bC.nw⟩, trivial⟩ (by simp [E, a1, a2, a3])
  have hm : Match E S60 st.data := by
    have h0 : Match E (init [336, 8, 8] ptrs) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hK.rg.r12.trans (eval_ptr rfl 264).symm,
        hK.rg.r13.trans (eval_ptr rfl 80).symm, hK.rg.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial
        trivial
    refine ((h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := G m) (n := 336) rfl]; omega)).withAlias
      ?_).withAlias ?_
    · rw [Env.base_eq (b := ntP m) (n := 8) rfl, show (Sym.load 0 144 8).eval E = E.load 0 144 8 from rfl,
        load_eq (r := 0) rfl hmG (by decide), hB.cf.word_at (o := 144) (v := cw m 8) (by simp [ws])]
      simp
      rfl
    · rw [Env.base_eq (b := bkP m) (n := 8) rfl, show (Sym.load 0 136 8).eval E = E.load 0 136 8 from rfl,
        load_eq (r := 0) rfl hmG (by decide), hB.cf.word_at (o := 136) (v := cw m 16) (by simp [ws])]
      simp
      rfl
  ok_split w60_0 with hrg hkp hmi hww hrr
  refine walk_then hp w60 hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 := frL_walk hm1 hwf hww (m := m) rfl rfl
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 8 :=
    (hm1.regs .rsp _ (regs_of hrg (s := .ptr 0 8) (by simp))).trans (eval_ptr rfl 8)
  have h12 : st1.data.regs.get64 .r12 = G m + BitVec.ofNat 64 264 :=
    (hm1.regs .r12 _ (regs_of hrg (s := .ptr 0 264) (by simp))).trans (eval_ptr rfl 264)
  have h13 : st1.data.regs.get64 .r13 = G m + BitVec.ofNat 64 80 :=
    (hm1.regs .r13 _ (regs_of hrg (s := .ptr 0 80) (by simp))).trans (eval_ptr rfl 80)
  have hK1 : Bk0 m b p st1.data := bk0_keepF hpre (Bk.bk0 hK) hf1 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hm1.df hk1
  have hv1 : Zr m p st1.data.dmem := zero_keepF hpre hK.acc.blk hA.vals hf1 (by decide)
  have hsi : st1.data.regs.get64 .rsi = ntW m := by
    rw [hm1.regs .rsi _ (regs_of hrg (s := .load 1 0 8) (by simp)), show (Sym.load 1 0 8).eval E = E.load 1 0 8 from
      rfl, load_eq (r := 1) rfl hmN (by decide), BitVec.add_zero, ro_wd0 hpre hb hB hpre.nC (by decide)]
    rfl
  have hdx : st1.data.regs.get64 .rdx = bkW m := by
    rw [hm1.regs .rdx _ (regs_of hrg (s := .load 2 0 8) (by simp)), show (Sym.load 2 0 8).eval E = E.load 2 0 8 from
      rfl, load_eq (r := 2) rfl hmK (by decide), BitVec.add_zero, ro_wd0 hpre hb hB hpre.bC (by decide)]
    rfl
  have hdi : st1.data.regs.get64 .rdi = BitVec.ofNat 64 b :=
    (hm1.regs .rdi _ (regs_of hrg (s := .reg .r14) (by simp))).trans hA.r14
  have h112 : fwd m st1.data 112 = BitVec.ofNat 64 b := by
    unfold fwd
    rw [hm1.word hwf (r := 0) (o := 112) (sz := 336) (by rw [hrr]; rfl) rfl (by decide),
      mem_of hmi (s := .reg .r14) (by simp)]
    exact hA.r14
  have hP : Block.Pre st1.data := by
    refine ⟨by rw [hdx]; exact hpre.bk, ?_, ?_⟩
    · rw [hsp1]; exact (hmG.shift (by decide)).of_kept hk1
    · rw [hsp1]; exact hnG.shift (by decide) (by decide)
  refine CallFrame.step hK1.bs.cf hpc1 hbl hP (X := fun _ => False) (fun d' hq => ⟨fun q _ => by rw [hq.2.2.1],
    hq.2.2.2⟩) (fun _ _ _ _ h => h) fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  obtain ⟨hax, hdx2, hd2, hsv2⟩ := hq
  refine ⟨?_, (NC39Iface.Lv.all (live_frL hpre hf1 (by decide))).trans fun q _ => by rw [hd2]⟩
  have hrg2 : Rg m st2.data := ⟨rsp_back hsp1 hsp2, (hcs2 .r12 rfl).trans h12, (hcs2 .r13 rfl).trans h13⟩
  refine ⟨hpc2, (bk0_eqd hK1 hcf2 hd2).bk hrg2, by unfold fwd at h112 ⊢; rw [hd2]; exact h112, ?_, ?_,
    fun t ht => by rw [hd2]; exact hv1 t ht⟩
  · rw [hax, hsi, hdi, hdx]; rfl
  · rw [hdx2, hsi, hdi, hdx]; rfl

end

end X86.Pilot.NC39A
