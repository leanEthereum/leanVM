module

public import X86.Pilot.NodeAggPlan10
import all X86.Pilot.NodeAggWalksPlan2
public meta import X86.Code.F.Node_aggregate_with
public meta import X86.Sym

/-!
# `Node::__aggregate_with`: the leanSPHINCS region (398 to 474), `Plan2aOk`

Walk `wQ432` from 432: the leanSPHINCS region's capacity is no `-1` (496 refuted), both regions copied to the cover
array (704, 800), the coverage's check (724 refuted by `ok_publish`); `at474` builds 474's facts.
-/

namespace X86.Pilot.NodeAggPlan

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggStepDa X86.Pilot.NodeAggStepLists X86.Pilot.NodeAggSortEnd
open X86.Pilot.NodeAggRaw X86.Pilot.NodeAggWalks X86.Code.F.Node_aggregate_with

@[expose] public section

variable [XHost] [AllocModel] {F : Fns} {k K Kc D : Nat} {m : MachineData}

/-- The frame `wQ432` writes: 648 to 664 and the cover array. -/
def lim432 : List (Nat × Nat × Nat) := [(0, 680, 696), (0, 736, 928)]

theorem lim432_safe (hpre : Pre K Kc F m) {d : DataMem} : SafeQ m d (InLim m lim432) := by
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  intro q hx
  obtain ⟨p, hp, a, b⟩ := hx
  simp only [lim432, List.mem_cons, List.not_mem_nil, or_false] at hp
  have : (R0 m).toNat + 680 ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 928 := by
    rcases hp with rfl | rfl <;> (dsimp only at a b; omega)
  refine .inl ⟨win_some hpre (by omega) (by omega), ?_⟩
  unfold OkQ BadQ
  rcases hp with rfl | rfl <;> (dsimp only at a b; omega)

omit [XHost] [AllocModel] in
theorem blk_in {d : DataMem} {v q : BitVec 64} {e : Nat} (h : InRange (PushKit.ptrAt d v) (PushKit.blkAt d v e) q) :
    PushKit.capAt d v ≠ 0 ∧ InRange (PushKit.ptrAt d v) (PushKit.capAt d v * e) q := by
  have h0 : PushKit.capAt d v ≠ 0 := fun e' => by
    unfold InRange PushKit.blkAt at h; rw [ite_eq_left_of_eq_true _ _ (eq_true e')] at h; omega
  exact ⟨h0, by unfold PushKit.blkAt at h; rwa [ite_eq_right h0] at h⟩

theorem fr96 (hpre : Pre K Kc F m) {o : Nat} (ho : o + 96 ≤ 1376) : Mapped m.dmem (fa m o) 96 := fun i hi => by
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  rw [fa_add]
  have := fa_nat hpre (o := o + i) (by omega)
  exact win_some hpre (by omega) (by omega)

/-- **474's facts** from a leaf of `wQ432` there. -/
private theorem at474 (hpre : Pre K Kc F m) {d0 : DataMem} {P : BitVec 64} {st st1 : MachineState}
    (hA : A432 (F := F) K m d0 P st) (hwf : (E398 k m st).WF) {S : SState} (hS : st474 S = true)
    (hm1 : Match (E398 k m st) S st1.data) (hpc : st1.pc = Host.addrOf (k + 474)) :
    At k K m 474 (IPlan2 F m) st1 := by
  obtain ⟨h1, h2, h3, hw, hg, hs', hr, h8⟩ := geo hpre
  have hB := hA.bd
  have hR := r0_map hpre hB.ko
  unfold st474 at hS
  ok_split hS with kp ax bx cx dx si sp r14 l680 l688 l736 l744 l752 l760 l768 l776 l784 l792 l800 l808 l816 l824
    l832 l840 l848 l856 l864 l872 l880 l888 l896 l904 l912 l920 ww rg
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m lim432) := frR hm1 hwf ww (r := 0) rfl (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hS1 := lim432_safe (d := st.data.dmem) hpre
  have hlv : ∀ q, live st1.data.dmem q = live st.data.dmem q := live_lim hpre hf1 (by decide)
  have hsp1 : rspOf st1.data = G m := (reg_of hm1 sp).trans ((eval_ptr rfl 32).trans (r0_g m))
  have hB1 : Body K m st1 := body_r0 hpre hB hf1 (by decide) hk1 hm1.df hsp1
  have ld : ∀ o x : Nat, x = o + 32 → o + 40 ≤ 1424 →
      (E398 k m st).load 0 x 8 = word st.data.dmem (fa m o) := fun o x hx ho => by
    rw [load_eq (r := 0) rfl hR.1 (by omega), hx, r0_fa]
  have wr : ∀ (o x : Nat) (s : Sym), x = o + 32 → o + 40 ≤ 1424 → loadSym S.mem 0 x 8 = s →
      word st1.data.dmem (fa m o) = s.eval (E398 k m st) := fun o x s hx ho e => by
    rw [← r0_fa m o, ← hx, hm1.word hwf (r := 0) (sz' := 1424) (by rw [rg]; rfl) rfl (by omega), e]
  have xw := hA.ws
  have hX : ∀ j < 12, word st1.data.dmem (fa m (704 + 8 * j)) = word d0 (fa m (384 + 8 * j)) := by
    intro j hj
    rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j
    · exact (wr 704 736 _ rfl (by omega) l736).trans hA.rbp
    · exact (wr 712 744 _ rfl (by omega) l744).trans ((ld 216 248 rfl (by omega)).trans
        (xw (216, word d0 (fa m 392)) (by simp [xws])))
    · exact (wr 720 752 _ rfl (by omega) l752).trans hA.r13
    · exact (wr 728 760 _ rfl (by omega) l760).trans ((ld 64 96 rfl (by omega)).trans
        (xw (64, word d0 (fa m 408)) (by simp [xws])))
    · exact (wr 736 768 _ rfl (by omega) l768).trans ((ld 224 256 rfl (by omega)).trans
        (xw (224, word d0 (fa m 416)) (by simp [xws])))
    · exact (wr 744 776 _ rfl (by omega) l776).trans ((ld 632 664 rfl (by omega)).trans
        (xw (632, word d0 (fa m 424)) (by simp [xws])))
    · exact (wr 752 784 _ rfl (by omega) l784).trans ((ld 112 144 rfl (by omega)).trans
        (xw (112, word d0 (fa m 432)) (by simp [xws])))
    · exact (wr 760 792 _ rfl (by omega) l792).trans ((ld 168 200 rfl (by omega)).trans
        (xw (168, word d0 (fa m 440)) (by simp [xws])))
    · exact (wr 768 800 _ rfl (by omega) l800).trans ((ld 624 656 rfl (by omega)).trans
        (xw (624, word d0 (fa m 448)) (by simp [xws])))
    · exact (wr 776 808 _ rfl (by omega) l808).trans ((ld 232 264 rfl (by omega)).trans
        (xw (232, word d0 (fa m 456)) (by simp [xws])))
    · exact (wr 784 816 _ rfl (by omega) l816).trans ((ld 40 72 rfl (by omega)).trans
        (xw (40, word d0 (fa m 464)) (by simp [xws])))
    · exact (wr 792 824 _ rfl (by omega) l824).trans ((ld 616 648 rfl (by omega)).trans
        (xw (616, word d0 (fa m 472)) (by simp [xws])))
    · omega
  have hSw : ∀ j < 12, word st1.data.dmem (fa m (800 + 8 * j)) = word st.data.dmem (fa m (384 + 8 * j)) := by
    intro j hj
    rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j
    · exact (wr 800 832 _ rfl (by omega) l832).trans (ld 384 416 rfl (by omega))
    · exact (wr 808 840 _ rfl (by omega) l840).trans (ld 392 424 rfl (by omega))
    · exact (wr 816 848 _ rfl (by omega) l848).trans (ld 400 432 rfl (by omega))
    · exact (wr 824 856 _ rfl (by omega) l856).trans (ld 408 440 rfl (by omega))
    · exact (wr 832 864 _ rfl (by omega) l864).trans (ld 416 448 rfl (by omega))
    · exact (wr 840 872 _ rfl (by omega) l872).trans (ld 424 456 rfl (by omega))
    · exact (wr 848 880 _ rfl (by omega) l880).trans (ld 432 464 rfl (by omega))
    · exact (wr 856 888 _ rfl (by omega) l888).trans (ld 440 472 rfl (by omega))
    · exact (wr 864 896 _ rfl (by omega) l896).trans (ld 448 480 rfl (by omega))
    · exact (wr 872 904 _ rfl (by omega) l904).trans (ld 456 488 rfl (by omega))
    · exact (wr 880 912 _ rfl (by omega) l912).trans (ld 464 496 rfl (by omega))
    · exact (wr 888 920 _ rfl (by omega) l920).trans (ld 472 504 rfl (by omega))
    · omega
  have h312 : word st1.data.dmem (fa m 312) = word st.data.dmem (fa m 312) :=
    fwordQ hpre hB.ko hS1 hf1 (by omega) (by decide)
  have h560 : word st1.data.dmem (fa m 560) = P := (hf1.word fun i hi hx => by
      have := inLim_le (lo := 680) (hi := 928) (by decide) hx
      rw [fa_add, fa_nat hpre (by omega)] at this
      omega).trans (xw (560, P) (by simp [xws]))
  refine ⟨hpc, hB1, hA.srt, (reg_all hm1 kp (q := .r12) (by simp)).trans hA.r12,
    (reg_all hm1 kp (q := .r15) (by simp)).trans (hA.r15.trans h312.symm), ⟨?_, ?_, ?_,
    (wr 648 680 _ rfl (by omega) l680).trans ((eval_ptr rfl 784).trans (r0_fa m 752)),
    (wr 656 688 _ rfl (by omega) l688).trans ((eval_ptr rfl 880).trans (r0_fa m 848))⟩⟩
  · rw [h560]; exact mp_keepQ hpre hA.mp hB.ko hS1 hf1 hk1 fun q _ => hlv q
  · refine region_move hA.x (hdr_of hX) (hA.k0.trans hk1) (fun q hq => (hlv q).trans (hA.xl q hq))
      (fun s hs q hq => (hf1 q fun hx => ?_).trans (hA.xb s hs q hq)) (fr96 hpre (by omega))
    obtain ⟨h0, hin⟩ := blk_in hq
    have B := reg_blk hA.x hs h0
    have B1 := blk_keep B hA.k0 (hA.xl _ (blk_some B (Nat.mul_ne_zero h0 (by have := (regVs_ok s hs).1; omega))))
    exact blk_out0 (safeQ0 hS1) B1 hx hin
  · refine region_move hA.rs (hdr_of hSw) hk1 (fun q _ => hlv q) (fun s hs q hq => hf1 q fun hx => ?_)
      (fr96 hpre (by omega))
    obtain ⟨h0, hin⟩ := blk_in hq
    exact blk_out0 (safeQ0 hS1) (reg_blk hA.rs hs h0) hx hin

/-- **From 432 to 474.** -/
theorem from432 (hp : Placed code k) (hpre : Pre K Kc F m) {d0 : DataMem} {P : BitVec 64} {st : MachineState}
    (hA : A432 (F := F) K m d0 P st) (hpc : st.pc = Host.addrOf (k + 432)) :
    Eventually stepX (At k K m 474 (IPlan2 F m)) st := by
  have hB := hA.bd
  obtain ⟨h1, h2, h3, hw, hg, hs', hr, h8⟩ := geo hpre
  have hal := hpre.al
  have hwf := env398 (k := k) hpre hB
  have hrsp : st.data.regs.get64 .rsp = R0 m + BitVec.ofNat 64 32 := hB.rsp.trans (r0_g m).symm
  have hr14 : st.data.regs.get64 .r14 = R0 m + BitVec.ofNat 64 416 := hA.r14.trans (r0_fa m 384).symm
  have hm : Match (E398 k m st) Q398 st.data := by match_with using [Q398] [hrsp, hr14] [hr, hal, h1, h2]
  have hR := r0_map hpre hB.ko
  have ld : ∀ o x : Nat, x = o + 32 → o + 40 ≤ 1424 →
      (E398 k m st).load 0 x 8 = word st.data.dmem (fa m o) := fun o x hx ho => by
    rw [load_eq (r := 0) rfl hR.1 (by omega), hx, r0_fa]
  have o := wQ432_ok
  rw [Bool.and_eq_true, Bool.and_eq_true] at o
  obtain ⟨⟨o1, o2⟩, o4⟩ := o
  refine walk_then hp wQ432 hwf ?_ hpc hm ?_
  · simp +zetaDelta -failIfUnchanged only [AllOf, Stop.RetOk, and_true]
    all_goals first | exact trivial | with_reducible rfl | rfl
  simp only [AllOf, and_true]
  repeat' apply And.intro
  all_goals
    intro st1 hl
    have hm1 := hl.1
    have hc1 := hl.2.1
    have hpc1 := hl.2.2
    clear hl
    dsimp -failIfUnchanged only at hm1 hc1 hpc1
  · exfalso
    have h : SBool.eval (E398 k m st) (.cmp .eq .W64 (.load 0 416 8) (.lit 18446744073709551615)) = true := hc1.1
    have hv := reg_vec hA.rs.reg (0, 64) (by decide)
    simp only [BitVec.add_zero] at hv
    simp only [SBool.eval, Sym.eval] at h
    rw [ld 384 416 rfl (by omega), cap_ne hv (by decide)] at h
    exact absurd h (by decide)
  · exact .done _ (at474 hpre hA hwf o1 hm1 hpc1)
  · exact .done _ (at474 hpre hA hwf o2 hm1 hpc1)
  · exfalso
    have c0 : SBool.eval (E398 k m st)
        (.not (.cmp .eq .W8 (.bin .and .W8 (.load 0 208 1) (.lit 1)) (.lit 0))) = false := hc1.1
    have c1 : SBool.eval (E398 k m st)
        (.not (.cmp .eq .W64 (.bin .and .W64 (.load 0 432 8) (.load 0 432 8)) (.lit 0))) = false := hc1.2.1
    have c2 : SBool.eval (E398 k m st)
        (.cmp .eq .W64 (.bin .and .W64 (.reg .r13) (.reg .r13)) (.lit 0)) = true := hc1.2.2.1
    have r13E : (E398 k m st).regs .r13 = word d0 (fa m 400) := hA.r13
    have hT : (E398 k m st).load 0 208 1 =
        BitVec.ofNat 64 ((st.data.dmem.get? (fa m 176)).getD 0).toNat := by
      apply BitVec.eq_of_toNat_eq
      rw [load_eqN (r := 0) rfl hR.1 (by decide), byte1 (hR.1.shift (by decide)), r0_fa, BitVec.toNat_ofNat]
      exact (Nat.mod_eq_of_lt (by have := UInt8.toNat_lt ((st.data.dmem.get? (fa m 176)).getD 0); omega)).symm
    simp only [SBool.eval, Sym.eval] at c0 c1 c2
    rw [hT, and1 _ (UInt8.toNat_lt _)] at c0
    rw [ld 400 432 rfl (by omega)] at c1
    rw [r13E] at c2
    have hb : ((st.data.dmem.get? (fa m 176)).getD 0).toNat % 2 = 0 := by simpa using c0
    have z : (0#64 : BitVec 64).toNat = 0 := rfl
    have hs0 : (word st.data.dmem (fa m 400)).toNat = 0 := Classical.byContradiction fun hne => by
      rw [andZ, eqN, z, decide_eq_false hne] at c1; exact absurd c1 (by decide)
    have hx0 : (word d0 (fa m 400)).toNat = 0 := by
      rw [andZ, eqN, z] at c2; exact of_decide_eq_true c2
    have hD := tag_none hA.mp.mem.da hb
    have lx : PushKit.lenAt d0 (fa m 384) = 0 := by unfold PushKit.lenAt; rw [fa_add]; exact hx0
    have ls : PushKit.lenAt st.data.dmem (fa m 384) = 0 := by unfold PushKit.lenAt; rw [fa_add]; exact hs0
    have hXe : (rgX F m).signers.isEmpty = true := by
      rw [← hA.x.reg.2.1]
      exact List.isEmpty_iff.mpr (List.eq_nil_of_length_eq_zero ((claimsV_len _ _).trans lx))
    have hSe : (rgS F m).signers.isEmpty = true := by
      rw [← hA.rs.reg.2.1]
      exact List.isEmpty_iff.mpr (List.eq_nil_of_length_eq_zero ((claimsV_len _ _).trans ls))
    exact ok_publish hpre.ok ⟨hXe, hSe, by show (daRoot m).isNone = true; rw [hD]; rfl⟩
  · exact .done _ (at474 hpre hA hwf o4 hm1 hpc1)

/-- **The leanSPHINCS region** (398 to 474). -/
theorem plan2aOk : Plan2aOk F k K Kc D := fun hp hc _ hpre _ hA =>
  from398 hp hc hpre hA fun _ hpc2 h2 => from432 hp hpre h2 hpc2

end

end X86.Pilot.NodeAggPlan
