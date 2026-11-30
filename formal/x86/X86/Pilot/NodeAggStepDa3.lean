module

public import X86.Pilot.NodeAggStepDa2
import all X86.Pilot.NodeAggWalks
public meta import X86.Code.F.Node_aggregate_with
public meta import X86.Sym

/-!
# `Node::__aggregate_with`: `__rust_alloc(48 n, 8)` and walk `w127`, to 141

`after_call`: from the call (either end of the root's search, its frame words, the root and `da_pick` set), the
contract's fresh block, then `w127` (the null branch refuted by the contract's success, the empty case by `n > 0`):
the vector's header, the flag, child 0 next.
-/

namespace X86.Pilot.NodeAggStepDa

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggWalks X86.Code.F.Node_aggregate_with

@[expose] public section

variable [XHost] [AllocModel] {F : Fns} {k K Kc D : Nat} {m : MachineData}

/-- **After the root's search**: `__rust_alloc(48 n, 8)`, then to 141. -/
theorem after_call (hp : Placed code k) (hc : Calls F Kc D) (hpre : Pre K Kc F m) {st st1 : MachineState}
    (hB : Body K m st) {env : Env}
    (hpc : Stop.Ok env k st1 (.call X86.Code.F.Rustc_rust_alloc.sym 127)) {lim : List (Nat × Nat × Nat)}
    (hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m lim))
    (hl : lim.all (fun p => decide (24 ≤ p.2.1) && decide (p.2.2 ≤ 1352)) = true)
    (hk1 : Kept st.data.dmem st1.data.dmem) (hdf1 : st1.data.df = st.data.df)
    (hsp1 : rspOf st1.data = R0 m + BitVec.ofNat 64 24) (hdi : st1.data.regs.get64 .rdi = BitVec.ofNat 64 (48 * nCh m))
    (hsi : st1.data.regs.get64 .rsi = BitVec.ofNat 64 8) (hbx : st1.data.regs.get64 .rbx = reg m .rcx)
    (h14 : st1.data.regs.get64 .r14 = BitVec.ofNat 64 (48 * nCh m))
    (h12 : st1.data.regs.get64 .r12 = BitVec.ofNat 64 (daPick m)) (h15 : st1.data.regs.get64 .r15 = rxH m)
    (hws : WordsAt st1.data.dmem (G m) ((48, rsH m) :: (80, outOf m) :: ws66 m))
    (hda : daFr m st1.data.dmem = daRoot m) (hn : 0 < nCh m) :
    Eventually stepX (At k K m 141 (ILists m 0)) st1 := by
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  have hn16 := nch_le hpre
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
  have hsz : RustAlloc.sizeOf st1.data = 48 * nCh m := by
    unfold RustAlloc.sizeOf; rw [show reg st1.data .rdi = _ from hdi, BitVec.toNat_ofNat]; omega
  rw [hsz] at hfresh hadds hf2
  obtain ⟨fnw, fnone, fmap, fag⟩ := hfresh
  generalize hp_def : reg st2.data .rax = p at fnw fnone fmap fag hadds hf2 hnz
  have hfr0 : ∀ i < 48 * nCh m, m.dmem.get? (p + BitVec.ofNat 64 i) = none := fun i hi => by
    rcases h : m.dmem.get? (p + BitVec.ofNat 64 i) with _ | b
    · rfl
    · have := hk01 _ (by rw [h]; rfl); rw [fnone i hi] at this; exact absurd this (by decide)
  have hsp2' : rspOf st2.data = G m := by
    rw [hsp2, hsp1, BitVec.add_assoc, ← BitVec.ofNat_add, r0_g]
  have hB2 : Body K m st2 := by
    refine body_frame hpre hB (hf1.trans hf2) (fun q h => ?_) (hk1.trans hsv.2.1) (hsv.2.2.trans hdf1) hsp2' ?_
    · rcases h with h | h | h | h
      · have := inLim_le (lo := 24) (hi := 1352) hl h; exact .inl ⟨by omega, by omega⟩
      · refine .inr (.inr ?_)
        rcases hs' : st.data.dmem.get? q with _ | b
        · rfl
        · have := hk1 q (by rw [hs']; rfl)
          rw [in_blk (P := fun q => st1.data.dmem.get? q = none) fnone h] at this; exact absurd this (by decide)
      · exact .inr (.inl h)
      · rw [inRange_iff (by rw [hW1]; omega), hW1] at h; exact .inl ⟨by omega, by omega⟩
    · intro q hq
      have hne : q ≠ p := fun e => by
        have := hfr0 0 (by omega); rw [BitVec.add_zero, ← e] at this; rw [this] at hq; exact absurd hq (by decide)
      rw [hadds.2 q hne]
      exact live_eq hf1 (fun i hi hx => win_reg hpre (by have := (inLim_le (lo := 24) (hi := 1352) hl hx).1; omega)
        (by have := (inLim_le (lo := 24) (hi := 1352) hl hx).2; omega) i hi rfl) q
  -- Walk `w127`.
  have hR := r0_map hpre hB2.ko
  have hal := hpre.al
  let E := Env.ofMachine st2.data [(R0 m, 1424)] (fun _ => 0) (Host.addrOf (k + 141)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hR, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st2.data.regs.get64 .rsp = R0 m + BitVec.ofNat 64 32 := hsp2'.trans (r0_g m).symm
  have hm : Match E S127 st2.data := by match_with using [S127] [hrsp] [hr, hal, h1, h2]
  have hcs := hsv.1
  have hbx2 : st2.data.regs.get64 .rbx = m.regs.get64 .rcx := (hcs .rbx rfl).trans hbx
  have hax2 : st2.data.regs.get64 .rax = p := hp_def
  have hp0 : p.toNat ≠ 0 := fun h => hnz (BitVec.eq_of_toNat_eq h)
  have hn0 : (m.regs.get64 .rcx).toNat ≠ 0 := Nat.pos_iff_ne_zero.mp hn
  ok_split w127_ok with a0 k2 ax2 bx2 bp2 sp2 r132 r152 l64 l38 l432 l424 l416 ww2 rg2
  walk_open hp w127 hwf hpc2 hm [hax2, hbx2, andZ] [hp0, hn0] as st3 hm3 hc3 hpc3
  have hk3 : Kept st2.data.dmem st3.data.dmem := hm3.kept hwf
  have hf3 : SameOutside st2.data.dmem st3.data.dmem (InLim m [(0, 38, 39), (0, 64, 72), (0, 416, 440)]) :=
    frR hm3 hwf ww2 (r := 0) rfl (by decide)
  have hsp3 : rspOf st3.data = G m := (reg_of hm3 sp2).trans ((eval_ptr rfl 32).trans (r0_g m))
  have hw3 : ∀ o, o + 40 ≤ 1424 → word st3.data.dmem (G m + BitVec.ofNat 64 o) =
      (loadSym w127.S2.mem 0 (o + 32) 8).eval E := fun o ho => by
    rw [show G m + BitVec.ofNat 64 o = R0 m + BitVec.ofNat 64 (o + 32) from (r0_fa m o).symm]
    exact hm3.word hwf (r := 0) (sz' := 1424) (by rw [rg2]; rfl) rfl (by omega)
  -- Frame words the call and the walk keep.
  have hk12 : ∀ o, o + 8 ≤ 1376 → word st2.data.dmem (G m + BitVec.ofNat 64 o) =
      word st1.data.dmem (G m + BitVec.ofNat 64 o) := fun o ho => hf2.word fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact notAlloc hpre hsp1 hk01 fnone (by omega)
  have hk23 : ∀ o, o + 8 ≤ 1376 → (o + 8 ≤ 6 ∨ (8 ≤ o ∧ o + 8 ≤ 32) ∨ (40 ≤ o ∧ o + 8 ≤ 384) ∨ 408 ≤ o) →
      word st3.data.dmem (G m + BitVec.ofNat 64 o) = word st2.data.dmem (G m + BitVec.ofNat 64 o) := fun o ho ho' => by
    show word st3.data.dmem (fa m o) = word st2.data.dmem (fa m o)
    exact keepW hf3 (by rw [fa_nat hpre (by omega)]; omega) fun q h => by
      obtain ⟨p', hp', a, b⟩ := h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rw [fa_nat hpre (by omega), hg]
      rcases hp' with rfl | rfl | rfl <;> (dsimp only at a b; omega)
  have hkw : ∀ o v, (o, v) ∈ (48, rsH m) :: (80, outOf m) :: ws66 m →
      word st3.data.dmem (G m + BitVec.ofNat 64 o) = v := fun o v hv => by
    have hv' := hv
    simp only [ws66, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hv'
    have ho : o + 8 ≤ 1376 ∧ (o + 8 ≤ 6 ∨ (8 ≤ o ∧ o + 8 ≤ 32) ∨ (40 ≤ o ∧ o + 8 ≤ 384) ∨ 408 ≤ o) := by
      rcases hv' with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
        ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
    rw [hk23 o ho.1 ho.2, hk12 o ho.1]
    exact hws (o, v) hv
  have hp3 : word st3.data.dmem (fa m 392) = p := by
    show word st3.data.dmem (G m + BitVec.ofNat 64 392) = p
    rw [hw3 392 (by decide), l424]; exact hax2
  have hlive : ∀ q, live st3.data.dmem q = live st2.data.dmem q :=
    live_eq hf3 fun i hi hx => win_reg hpre (by have := inLim_le (lo := 38) (hi := 440) (by decide) hx; omega)
      (by have := inLim_le (lo := 38) (hi := 440) (by decide) hx; omega) i hi rfl
  refine .done _ ⟨hpc3, body_r0 hpre hB2 hf3 (by decide) hk3 hm3.df hsp3, pts_all hpre, by rw [nC_eq]; exact hn,
    fun j hj => absurd hj (Nat.not_lt_zero _), ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [reg_of hm3 r132, hp3]; exact hax2
  · rw [reg_of hm3 bx2]; rfl
  · rw [reg_all hm3 k2 (q := .r14) (by simp), show E.regs .r14 = _ from hcs .r14 rfl]; exact h14
  · rw [reg_of hm3 r152]
    show E.load 0 128 8 = chP m + BitVec.ofNat 64 (160 * 0)
    rw [load_eq (r := 0) rfl hR.1 (by decide), show R0 m + BitVec.ofNat 64 128 = G m + BitVec.ofNat 64 96 from
      r0_fa m 96, hk12 96 (by decide), hws (96, chP m) (by simp [ws66]), Nat.mul_zero, BitVec.add_zero]
  · rw [reg_of hm3 bp2]; exact (eval_ptr rfl 736).trans (r0_fa m 704)
  · rw [reg_all hm3 k2 (q := .r12) (by simp), show E.regs .r12 = _ from hcs .r12 rfl]; exact h12
  · intro q hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | hq <;> try dsimp only
    · rw [hw3 32 (by decide), l64]
      exact (hcs .r15 rfl).trans h15
    · exact hkw 48 _ (by simp)
    · exact hkw 80 _ (by simp)
    · rw [hw3 384 (by decide), l416]; exact hbx2
    · rw [hw3 400 (by decide), l432]; rfl
    · exact hkw q.1 q.2 (by simp only [List.mem_cons]; exact .inr (.inr hq))
  · rw [show fa m 6 = R0 m + BitVec.ofNat 64 38 from (r0_fa m 6).symm,
      byte_walk hm3 hwf (r := 0) (sz := 1424) rfl (by decide), l38]
    have hx : decide ((m.regs.get64 .rcx).toNat = (BitVec.ofNat 64 0).toNat) = false := by
      simp only [BitVec.toNat_ofNat, Nat.zero_mod, decide_eq_false_iff_not]; exact hn0
    simp only [Sym.eval, SBool.eval, show E.regs .rbx = m.regs.get64 .rcx from hbx2, andZ, eqN, hx]
    decide
  · rw [daFr_keep hf3 fun o ho hx => by
        obtain ⟨p', hp', a, b⟩ := hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
        rw [fa_nat hpre (by omega)] at a b
        rcases hp' with rfl | rfl | rfl <;> (dsimp only at a b; omega),
      daFr_keep hf2 fun o ho => by
        show ¬_
        exact notAlloc hpre hsp1 hk01 fnone (by omega)]
    exact hda
  · rw [hp3]
    exact ⟨hnz, (hlive p).trans hadds.1, fmap.of_kept hk3, fnw, fag, hfr0⟩

end

end X86.Pilot.NodeAggStepDa
