module

public import X86.Pilot.NodeAggSortEnd3
import all X86.Pilot.NodeAggWalksSort
public meta import X86.Code.F.Node_aggregate_with
public meta import X86.Sym

/-!
# `Node::__aggregate_with`: the raw leanXMSS claims' block (`__rust_alloc(64 nX, 1)`, 252 to 273)

`after_alloc`: from the call (walk `wT174` past the last child, `nX ≠ 0`), the contract's fresh block (apart from the
lists' blocks, which are data memory at the call), then walk `wT252` (the null branch refuted by the contract's
success): the vector `{nX, block, 0}`, `reserve`, 273.
-/

namespace X86.Pilot.NodeAggSortEnd

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggStepDa X86.Pilot.NodeAggStepLists X86.Pilot.NodeAggWalks
open X86.Code.F.Node_aggregate_with

@[expose] public section

variable [XHost] [AllocModel] {F : Fns} {k K Kc D : Nat} {m : MachineData}

/-- **The raw leanXMSS claims' block**: `__rust_alloc(64 nX, 1)`, walk `wT252`, `reserve`, to 273. -/
theorem after_alloc (hp : Placed code k) (hc : Calls F Kc D) (hpre : Pre K Kc F m) {st st1 : MachineState}
    (hB : Body K m st) {env : Env} (hpc : Stop.Ok env k st1 (.call X86.Code.F.Rustc_rust_alloc.sym 252))
    (hs : ∀ i < nC m, sorted (childOf m i).xmss && sorted (childOf m i).sphincs) (hM : M174 m st1.data.dmem)
    (hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 24, 32), (0, 64, 72)]))
    (hk1 : Kept st.data.dmem st1.data.dmem) (hdf1 : st1.data.df = st.data.df)
    (hsp1 : rspOf st1.data = R0 m + BitVec.ofNat 64 24)
    (hdi : st1.data.regs.get64 .rdi = BitVec.ofNat 64 (64 * nRx m)) (hsi : st1.data.regs.get64 .rsi = BitVec.ofNat 64 1)
    (hbx : st1.data.regs.get64 .rbx = BitVec.ofNat 64 (nRx m))
    (h12 : st1.data.regs.get64 .r12 = BitVec.ofNat 64 (daPick m)) (h13 : st1.data.regs.get64 .r13 = outOf m)
    (h14 : st1.data.regs.get64 .r14 = rsH m) (h15 : st1.data.regs.get64 .r15 = PushKit.ptrAt m.dmem (rxH m))
    (w32 : word st1.data.dmem (fa m 32) = rxH m) (hn : nRx m ≠ 0) :
    Eventually stepX (At k K m 273 (IResX m)) st1 := by
  obtain ⟨h1, h2, h3, hw, hg, hs', hr, h8⟩ := geo hpre
  have hnx := nrx_lt hpre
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
  have hsz : RustAlloc.sizeOf st1.data = 64 * nRx m := by
    unfold RustAlloc.sizeOf; rw [show reg st1.data .rdi = _ from hdi, BitVec.toNat_ofNat]; omega
  rw [hsz] at hfresh hadds hf2
  obtain ⟨fnw, fnone, fmap, fag⟩ := hfresh
  generalize hp_def : reg st2.data .rax = p at fnw fnone fmap fag hadds hf2 hnz
  have hfr0 : ∀ i < 64 * nRx m, m.dmem.get? (p + BitVec.ofNat 64 i) = none := fun i hi => by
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
      · have := inLim_le (lo := 24) (hi := 72) (by decide) h; exact .inl ⟨by omega, by omega⟩
      · refine .inr (.inr ?_)
        rcases hs' : st.data.dmem.get? q with _ | b
        · rfl
        · have := hk1 q (by rw [hs']; rfl)
          rw [in_blk (P := fun q => st1.data.dmem.get? q = none) fnone h] at this; exact absurd this (by decide)
      · exact .inr (.inl h)
      · rw [inRange_iff (by rw [hW1]; omega), hW1] at h; exact .inl ⟨by omega, by omega⟩
    · intro q hq
      exact (hlv2 q (hk01 q hq)).trans (hlv1 q)
  -- The block and the lists after the call.
  have hS2 : Safe m st1.data.dmem (fun q => InRange p (64 * nRx m) q ∨ InRange base size q ∨
      InRange (RustAlloc.W st1.data) (stack + 32) q) := fun q h => by
    rcases h with h | h | h
    · exact .inr (.inr (in_blk (P := fun q => st1.data.dmem.get? q = none) fnone h))
    · exact .inr (.inl h)
    · rw [inRange_iff (by rw [hW1]; omega), hW1] at h
      exact .inl ⟨win_some hpre (by omega) (by omega), .inl (by omega)⟩
  have M2 := m174_keep hpre hM hk01 hS2 hf2 hsv.2.1 hlv2
  have w32' : word st2.data.dmem (fa m 32) = rxH m := (hf2.word fun i hi => by
    rw [fa_add]; exact notAlloc hpre hsp1 hk01 fnone (by omega)).trans w32
  have hL2 : word st2.data.dmem (fa m 312) = word st1.data.dmem (fa m 312) :=
    fword hpre hk01 hS2 hf2 (by omega) (by omega)
  have hlb : lBlks st2.data.dmem (word st1.data.dmem (fa m 312)) (nCh m) =
      lBlks st1.data.dmem (word st1.data.dmem (fa m 312)) (nCh m) :=
    lBlks_keep (Nat.le_refl _) (l_nw hM.blk) hf2 fun q hx => l_out hS2 hM.blk hx
  have hblk : Blk m st2.data.dmem p (64 * nRx m) := ⟨hnz, hadds.1, fmap, fnw, fag, hfr0⟩
  have hsep : Sep ((p, 64 * nRx m) :: (word st2.data.dmem (fa m 312), 48 * nCh m) ::
      lBlks st2.data.dmem (word st2.data.dmem (fa m 312)) (nCh m)) := by
    rw [hL2, hlb]
    refine List.Pairwise.cons (fun r hr _ h0 => ?_) hM.ls.sep
    have hmap : Mapped st1.data.dmem r.1 r.2 := by
      rcases List.mem_cons.mp hr with rfl | hr
      · exact (hM.blk (by dsimp only at h0; omega)).map
      · exact (lists_blk hM.ls r hr h0).1
    exact apart_fresh fnone hmap fnw (by omega) (Nat.pos_of_ne_zero h0)
  -- Walk `wT252`.
  have hR := r0_map hpre hB2.ko
  have hal := hpre.al
  let E := Env.ofMachine st2.data [(R0 m, 1424)] (fun _ => 0) (Host.addrOf (k + 273)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hR, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st2.data.regs.get64 .rsp = R0 m + BitVec.ofNat 64 32 := hsp2'.trans (r0_g m).symm
  have hm : Match E T252 st2.data := by match_with using [T252] [hrsp] [hr, hal, h1, h2]
  have hcs := hsv.1
  have hax2 : st2.data.regs.get64 .rax = p := hp_def
  have hbx2 : st2.data.regs.get64 .rbx = BitVec.ofNat 64 (nRx m) := (hcs .rbx rfl).trans hbx
  have hp0 : p.toNat ≠ 0 := fun h => hnz (BitVec.eq_of_toNat_eq h)
  ok_split wT252_ok with k3 cx3 dx3 si3 di3 sp3 r133 r143 l24 l976 l968 l960 l80 l112 ww3 rg3
  walk_open hp wT252 hwf hpc2 hm [hax2, andZ] [hp0] as st3 hm3 hc3 hpc3
  have hf : SameOutside st2.data.dmem st3.data.dmem (InLim m limR) := frR hm3 hwf ww3 (r := 0) rfl (by decide)
  have hw3 : ∀ o, o + 40 ≤ 1424 → word st3.data.dmem (fa m o) = (loadSym wT252.S0.mem 0 (o + 32) 8).eval E :=
    fun o ho => by
      rw [← r0_fa m o]
      exact hm3.word hwf (r := 0) (sz' := 1424) (by rw [rg3]; rfl) rfl (by omega)
  refine after_reserve hc hpre (toRes hpre hB2 hs M2 hf (hm3.kept hwf) ((reg_of hm3 sp3).trans (eval_ptr rfl 24))
    hm3.df ((reg_of hm3 di3).trans ((eval_ptr rfl 960).trans (r0_fa m 928))) ((reg_of hm3 si3).trans hbx2)
    ((reg_all hm3 k3 (q := .rbx) (by simp)).trans hbx2)
    ((reg_all hm3 k3 (q := .r12) (by simp)).trans ((hcs .r12 rfl).trans h12)) (by rw [reg_of hm3 r133]; rfl)
    ((reg_of hm3 r143).trans ((eval_ptr rfl 960).trans (r0_fa m 928)))
    ((reg_all hm3 k3 (q := .r15) (by simp)).trans ((hcs .r15 rfl).trans h15)) (q := p)
    (by rw [hw3 928 (by omega), l960]; exact hbx2) (by rw [hw3 936 (by omega), l968]; exact hax2)
    (by rw [hw3 944 (by omega), l976]; rfl) (w32_keep hpre hf w32')
    (by rw [hw3 48 (by omega), l80]; exact (hcs .r14 rfl).trans h14)
    (by rw [hw3 80 (by omega), l112]; exact (hcs .r13 rfl).trans h13) (fun _ => hblk) (fun _ => hsep)) hpc3

end

end X86.Pilot.NodeAggSortEnd
