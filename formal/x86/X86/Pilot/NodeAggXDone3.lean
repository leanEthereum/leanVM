module

public import X86.Pilot.NodeAggXDone2
import all X86.Pilot.NodeAggWalksRaw
public meta import X86.Code.F.Node_aggregate_with
public meta import X86.Sym

/-!
# `Node::__aggregate_with`: the raw leanSPHINCS claims' vector (337, 332 to 349)

`from337`: no raw leanSPHINCS signer, walk `wR337` (the vector `{0, 1, 0}`), `reserve`. `after_allocS`:
`__rust_alloc(64 nS, 1)`, its fresh block apart from the leanXMSS claims' and the lists' blocks, walk `wR332` (the
null branch refuted), the vector `{nS, block, 0}`, `reserve`.
-/

namespace X86.Pilot.NodeAggRaw

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggStepDa X86.Pilot.NodeAggStepLists X86.Pilot.NodeAggSortEnd
open X86.Pilot.NodeAggWalks X86.Code.F.Node_aggregate_with

@[expose] public section

variable [XHost] [AllocModel] {F : Fns} {k K Kc D : Nat} {m : MachineData}

theorem w120_keep (hpre : Pre K Kc F m) {d d' : DataMem} {v : BitVec 64} (hf : SameOutside d d' (InLim m limS))
    (h : word d (fa m 120) = v) : word d' (fa m 120) = v := by
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  refine (keepW hf (by rw [fa_nat hpre (by omega)]; omega) fun q hx => ?_).trans h
  obtain ⟨p, hp, a, b⟩ := hx
  simp only [limS, List.mem_cons, List.not_mem_nil, or_false] at hp
  rw [fa_nat hpre (by omega)]
  rcases hp with rfl | rfl <;> (dsimp only at a b; omega)

/-- **No raw leanSPHINCS signer** (337): walk `wR337` (the vector `{0, 1, 0}`), `reserve`, to 349. -/
theorem from337 (hp : Placed code k) (hc : Calls F Kc D) (hpre : Pre K Kc F m) {st : MachineState} {P : BitVec 64}
    (hpc : st.pc = Host.addrOf (k + 337)) (hB : Body K m st)
    (hs : ∀ i < nC m, sorted (childOf m i).xmss && sorted (childOf m i).sphincs) (hM : M311 m st.data.dmem P)
    (w120 : word st.data.dmem (fa m 120) = BitVec.ofNat 64 (nRx m)) (hn0 : nRs m = 0)
    (hbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (nRx m)) (hbp : st.data.regs.get64 .rbp = P)
    (h12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (daPick m))
    (h14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (nRs m))
    (h15 : st.data.regs.get64 .r15 = PushKit.ptrAt m.dmem (rsH m)) :
    Eventually stepX (At k K m 349 (IResS m)) st := by
  obtain ⟨h1, h2, h3, hw, hg, hs', hr, h8⟩ := geo hpre
  have hR := r0_map hpre hB.ko
  have hal := hpre.al
  let E := Env.ofMachine st.data [(R0 m, 1424)] (fun _ => 0) (Host.addrOf (k + 349)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hR, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = R0 m + BitVec.ofNat 64 32 := hB.rsp.trans (r0_g m).symm
  have hm : Match E R337 st.data := by match_with using [R337] [hrsp] [hr, hal, h1, h2]
  ok_split wR337_ok with k0 ax0 cx0 si0 di0 sp0 r130 r140 l24 l976 l968 l960 ww0 rg0
  walk_open hp wR337 hwf hpc hm [] [] as st1 hm1 hc1 hpc1
  have hf : SameOutside st.data.dmem st1.data.dmem (InLim m limS) := frR hm1 hwf ww0 (r := 0) rfl (by decide)
  have hw1 : ∀ o, o + 40 ≤ 1424 → word st1.data.dmem (fa m o) = (loadSym wR337.S0.mem 0 (o + 32) 8).eval E :=
    fun o ho => by
      rw [← r0_fa m o]
      exact hm1.word hwf (r := 0) (sz' := 1424) (by rw [rg0]; rfl) rfl (by omega)
  refine after_reserveS hc hpre (toResS hpre hB hs hM hf (hm1.kept hwf) ((reg_of hm1 sp0).trans (eval_ptr rfl 24))
    hm1.df ((reg_of hm1 di0).trans ((eval_ptr rfl 960).trans (r0_fa m 928))) ((reg_of hm1 si0).trans h14)
    ((reg_all hm1 k0 (q := .rbx) (by simp)).trans hbx) ((reg_all hm1 k0 (q := .rbp) (by simp)).trans hbp)
    ((reg_all hm1 k0 (q := .r12) (by simp)).trans h12) ((reg_of hm1 r130).trans h14)
    ((reg_of hm1 r140).trans ((eval_ptr rfl 960).trans (r0_fa m 928)))
    ((reg_all hm1 k0 (q := .r15) (by simp)).trans h15) (q := 1)
    (by rw [hw1 928 (by omega), l960, hn0]; rfl) (by rw [hw1 936 (by omega), l968]; rfl)
    (by rw [hw1 944 (by omega), l976]; rfl) (w120_keep hpre hf w120) (fun h => absurd hn0 h)
    (fun h => absurd hn0 h)) hpc1

/-- **The raw leanSPHINCS claims' block**: `__rust_alloc(64 nS, 1)`, walk `wR332`, `reserve`, to 349. -/
theorem after_allocS (hp : Placed code k) (hc : Calls F Kc D) (hpre : Pre K Kc F m) {st st1 : MachineState}
    {P : BitVec 64} (hB : Body K m st) {env : Env}
    (hpc : Stop.Ok env k st1 (.call X86.Code.F.Rustc_rust_alloc.sym 332))
    (hs : ∀ i < nC m, sorted (childOf m i).xmss && sorted (childOf m i).sphincs) (hM : M311 m st1.data.dmem P)
    (hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 24, 32), (0, 152, 160)]))
    (hk1 : Kept st.data.dmem st1.data.dmem) (hdf1 : st1.data.df = st.data.df)
    (hsp1 : rspOf st1.data = R0 m + BitVec.ofNat 64 24)
    (hdi : st1.data.regs.get64 .rdi = BitVec.ofNat 64 (64 * nRs m)) (hsi : st1.data.regs.get64 .rsi = BitVec.ofNat 64 1)
    (hbx : st1.data.regs.get64 .rbx = BitVec.ofNat 64 (nRx m)) (hbp : st1.data.regs.get64 .rbp = P)
    (h12 : st1.data.regs.get64 .r12 = BitVec.ofNat 64 (daPick m))
    (h14 : st1.data.regs.get64 .r14 = BitVec.ofNat 64 (nRs m))
    (h15 : st1.data.regs.get64 .r15 = PushKit.ptrAt m.dmem (rsH m))
    (w120 : word st1.data.dmem (fa m 120) = BitVec.ofNat 64 (nRx m)) (hn : nRs m ≠ 0) :
    Eventually stepX (At k K m 349 (IResS m)) st1 := by
  obtain ⟨h1, h2, h3, hw, hg, hs', hr, h8⟩ := geo hpre
  have hns := nrs64 hpre
  have hk01 : Kept m.dmem st1.data.dmem := hB.ko.trans hk1
  have hW1 : (RustAlloc.W st1.data).toNat = (R0 m).toNat + 24 - (stack + 32) := by
    unfold RustAlloc.W; rw [toNat_below (by rw [hsp1, toNat_add_ofNat _ _ (by omega)]; omega), hsp1,
      toNat_add_ofNat _ _ (by omega)]
  obtain ⟨wM, wN, wG⟩ := win_kept hpre hk01 (b := RustAlloc.W st1.data) (n := stack + 40) (by rw [hW1]; omega)
    (by rw [hW1]; omega)
  have hP : RustAlloc.Pre st1.data := by
    refine ⟨?_, ?_, wM, wN, wG, hdf1.trans (hB.df.trans hpre.df)⟩
    · unfold RustAlloc.alignOf; rw [show reg st1.data .rsi = _ from hsi]; decide
    · rw [hsp1, toNat_add_ofNat _ _ (by omega)]; omega
  refine call_leaf hpc hc.ra hP fun st2 hpc2 hsp2 hq => ?_
  obtain ⟨⟨-, hok, hsv⟩, hnz⟩ := hq
  obtain ⟨hfresh, -, hadds, hf2⟩ := hok hnz
  have hsz : RustAlloc.sizeOf st1.data = 64 * nRs m := by
    unfold RustAlloc.sizeOf; rw [show reg st1.data .rdi = _ from hdi, BitVec.toNat_ofNat]; omega
  rw [hsz] at hfresh hadds hf2
  obtain ⟨fnw, fnone, fmap, fag⟩ := hfresh
  generalize hp_def : reg st2.data .rax = p at fnw fnone fmap fag hadds hf2 hnz
  have hfr0 : ∀ i < 64 * nRs m, m.dmem.get? (p + BitVec.ofNat 64 i) = none := fun i hi => by
    rcases h : m.dmem.get? (p + BitVec.ofNat 64 i) with _ | b
    · rfl
    · have := hk01 _ (by rw [h]; rfl); rw [fnone i hi] at this; exact absurd this (by decide)
  have hsp2' : rspOf st2.data = G m := by
    rw [hsp2, hsp1, BitVec.add_assoc, ← BitVec.ofNat_add, r0_g]
  have hlv2 : ∀ q, (st1.data.dmem.get? q).isSome → live st2.data.dmem q = live st1.data.dmem q := fun q hq => by
    have hne : q ≠ p := fun e => by
      have := fnone 0 (by omega); rw [BitVec.add_zero, ← e] at this; rw [this] at hq; exact absurd hq (by decide)
    exact hadds.2 q hne
  have hlv1 := live_lim hpre hf1 (by decide)
  have hB2 : Body K m st2 := by
    refine body_frame hpre hB (hf1.trans hf2) (fun q h => ?_) (hk1.trans hsv.2.1) (hsv.2.2.trans hdf1) hsp2' ?_
    · rcases h with h | h | h | h
      · have := inLim_le (lo := 24) (hi := 160) (by decide) h; exact .inl ⟨by omega, by omega⟩
      · refine .inr (.inr ?_)
        rcases hs' : st.data.dmem.get? q with _ | b
        · rfl
        · have := hk1 q (by rw [hs']; rfl)
          rw [in_blk (P := fun q => st1.data.dmem.get? q = none) fnone h] at this; exact absurd this (by decide)
      · exact .inr (.inl h)
      · rw [inRange_iff (by rw [hW1]; omega), hW1] at h; exact .inl ⟨by omega, by omega⟩
    · intro q hq
      exact (hlv2 q (hk01 q hq)).trans (hlv1 q)
  -- The block, the leanXMSS claims and the lists after the call.
  have hS2 : SafeX m st1.data.dmem (fun q => InRange p (64 * nRs m) q ∨ InRange base size q ∨
      InRange (RustAlloc.W st1.data) (stack + 32) q) := fun q h => by
    rcases h with h | h | h
    · exact .inr (.inr (in_blk (P := fun q => st1.data.dmem.get? q = none) fnone h))
    · exact .inr (.inl h)
    · rw [inRange_iff (by rw [hW1]; omega), hW1] at h
      exact .inl ⟨win_some hpre (by omega) (by omega), .inl (by omega)⟩
  have M2 := m311_keep hpre hM hk01 hS2 hf2 hsv.2.1 hlv2
  have w120' : word st2.data.dmem (fa m 120) = BitVec.ofNat 64 (nRx m) := (hf2.word fun i hi => by
    rw [fa_add]; exact notAlloc hpre hsp1 hk01 fnone (by omega)).trans w120
  have hL2 : word st2.data.dmem (fa m 312) = word st1.data.dmem (fa m 312) :=
    fwordX hpre hk01 hS2 hf2 (by omega) (by omega)
  have hlb : lBlks st2.data.dmem (word st1.data.dmem (fa m 312)) (nCh m) =
      lBlks st1.data.dmem (word st1.data.dmem (fa m 312)) (nCh m) :=
    lBlks_keep (Nat.le_refl _) (l_nw hM.blk) hf2 fun q hx => l_out0 (safeX0 hS2) hM.blk hx
  have hblk : Blk m st2.data.dmem p (64 * nRs m) := ⟨hnz, hadds.1, fmap, fnw, fag, hfr0⟩
  have hsep : Sep ((p, 64 * nRs m) :: (P, if nRx m = 0 then 0 else 64 * nRx m) ::
      (word st2.data.dmem (fa m 312), 48 * nCh m) :: lBlks st2.data.dmem (word st2.data.dmem (fa m 312)) (nCh m)) := by
    rw [hL2, hlb]
    refine List.Pairwise.cons (fun r hr _ h0 => ?_) hM.xsep
    have hmap : Mapped st1.data.dmem r.1 r.2 := by
      rcases List.mem_cons.mp hr with rfl | hr
      · have hx0 : nRx m ≠ 0 := fun e => h0 (by dsimp only; rw [ite_eq_left e])
        dsimp only
        rw [ite_eq_right hx0]
        exact (hM.xblk hx0).map
      rcases List.mem_cons.mp hr with rfl | hr
      · exact (hM.blk (by dsimp only at h0; omega)).map
      · exact (lists_blk hM.ls r hr h0).1
    exact apart_fresh fnone hmap fnw (by omega) (Nat.pos_of_ne_zero h0)
  -- Walk `wR332`.
  have hR := r0_map hpre hB2.ko
  have hal := hpre.al
  let E := Env.ofMachine st2.data [(R0 m, 1424)] (fun _ => 0) (Host.addrOf (k + 349)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hR, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st2.data.regs.get64 .rsp = R0 m + BitVec.ofNat 64 32 := hsp2'.trans (r0_g m).symm
  have hm : Match E R332 st2.data := by match_with using [R332] [hrsp] [hr, hal, h1, h2]
  have hcs := hsv.1
  have hax2 : st2.data.regs.get64 .rax = p := hp_def
  have h142 : st2.data.regs.get64 .r14 = BitVec.ofNat 64 (nRs m) := (hcs .r14 rfl).trans h14
  have hp0 : p.toNat ≠ 0 := fun h => hnz (BitVec.eq_of_toNat_eq h)
  ok_split wR332_ok with k3 cx3 si3 di3 sp3 r133 r143 l24 l976 l968 l960 ww3 rg3
  walk_open hp wR332 hwf hpc2 hm [hax2, andZ] [hp0] as st3 hm3 hc3 hpc3
  have hf : SameOutside st2.data.dmem st3.data.dmem (InLim m limS) := frR hm3 hwf ww3 (r := 0) rfl (by decide)
  have hw3 : ∀ o, o + 40 ≤ 1424 → word st3.data.dmem (fa m o) = (loadSym wR332.S1.mem 0 (o + 32) 8).eval E :=
    fun o ho => by
      rw [← r0_fa m o]
      exact hm3.word hwf (r := 0) (sz' := 1424) (by rw [rg3]; rfl) rfl (by omega)
  refine after_reserveS hc hpre (toResS hpre hB2 hs M2 hf (hm3.kept hwf) ((reg_of hm3 sp3).trans (eval_ptr rfl 24))
    hm3.df ((reg_of hm3 di3).trans ((eval_ptr rfl 960).trans (r0_fa m 928))) ((reg_of hm3 si3).trans h142)
    ((reg_all hm3 k3 (q := .rbx) (by simp)).trans ((hcs .rbx rfl).trans hbx))
    ((reg_all hm3 k3 (q := .rbp) (by simp)).trans ((hcs .rbp rfl).trans hbp))
    ((reg_all hm3 k3 (q := .r12) (by simp)).trans ((hcs .r12 rfl).trans h12)) ((reg_of hm3 r133).trans h142)
    ((reg_of hm3 r143).trans ((eval_ptr rfl 960).trans (r0_fa m 928)))
    ((reg_all hm3 k3 (q := .r15) (by simp)).trans ((hcs .r15 rfl).trans h15)) (q := p)
    (by rw [hw3 928 (by omega), l960]; exact h142) (by rw [hw3 936 (by omega), l968]; exact hax2)
    (by rw [hw3 944 (by omega), l976]; rfl) (w120_keep hpre hf w120') (fun _ => hblk) (fun _ => hsep)) hpc3

end

end X86.Pilot.NodeAggRaw
