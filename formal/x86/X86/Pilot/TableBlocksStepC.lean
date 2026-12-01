module

public import X86.Pilot.TableBlocksStepCP
public meta import X86.Code.F.Layout_table_blocks_c7ee1e7c
public meta import X86.Sym

/-!
# `cpu::layout::table_blocks`: the call to `coord_at`

`w53` to the call, `coord_at`'s precondition (`coordPre`), its stack in the window, its value (`coordVal`).
-/

namespace X86.Pilot.TableBlocks

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.CoordModel X86.Cfg
  X86.Pilot.TableBlocksWalks X86.Code.F.Layout_table_blocks_c7ee1e7c

@[expose] public section

/-- `leaf::coord_at`'s label. -/
def lcL : Label := "_RNvNtCs6aX68PUoJQI_19stable_lean_vm_core4leaf8coord_at"

/-- The frame words' offsets. -/
theorem ws_off {m : MachineData} : ∀ p ∈ ws m, 16 ≤ p.1 ∧ p.1 + 8 ≤ 232 := fun p hp => by
  have := List.all_eq_true.mp (show (ws m).all (fun p => decide (16 ≤ p.1) && decide (p.1 + 8 ≤ 232)) = true by
    simp [ws]) p hp
  simpa using this

theorem fillW_off {m : MachineData} {i : Nat} {p : BitVec 64} : ∀ q ∈ fillW m i p, 16 ≤ q.1 ∧ q.1 + 8 ≤ 232 :=
  fun q hq => by
    have := List.all_eq_true.mp (show (fillW m i p).all (fun p => decide (16 ≤ p.1) && decide (p.1 + 8 ≤ 232)) =
      true by simp [fillW, flushW]) q hq
    simpa using this

variable [AllocModel] [XHostV]

/-- A frame byte from offset 16 misses `coord_at`'s stack. -/
theorem coord_miss {D : Nat} {m d : MachineData} (hpre : Pre D m) (hrsp : rspOf d = G m + BitVec.ofNat 64 8)
    (hdep : LeafCoord.dOf d ≤ D) {o j : Nat} (ho : 16 ≤ o) (hoj : o + j < 232) :
    ¬InRange (LeafCoord.F d) (LeafCoord.nF d) (G m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := by
  obtain ⟨hr, hn, hf, -, -⟩ := cnum hpre hrsp hdep
  obtain ⟨-, gg, glo, gtop, -, -, -⟩ := hpre.geo
  have h216 : 216 ≤ xlo D := by unfold xlo; omega
  rw [inRange_iff (by omega), ← add_ofNat_add, toNat_add_ofNat _ _ (by omega)]
  omega

/-- `coord_at`'s stack lies in the window. -/
theorem coord_in {D : Nat} {m d : MachineData} (hpre : Pre D m) (hrsp : rspOf d = G m + BitVec.ofNat 64 8)
    (hdep : LeafCoord.dOf d ≤ D) {q : BitVec 64} (h : InRange (LeafCoord.F d) (LeafCoord.nF d) q) :
    InRange (X D m) (xlo D) q := by
  obtain ⟨hr, hn, hf, hx1, hx2⟩ := cnum hpre hrsp hdep
  obtain ⟨gx, gg, glo, gtop, -, -, -⟩ := hpre.geo
  have h216 : 216 ≤ xlo D := by unfold xlo; omega
  exact inRange_part (by unfold NoWrap; omega) (by unfold NoWrap; omega) hx1 (by omega) h

/-- **The call to `coord_at`**: from the inner head to `CE`. -/
theorem stepC {D k : Nat} (hp : Placed code k) (hlc : Spec (Labels.label lcL) LeafCoord.Pre LeafCoord.Post)
    {m : MachineData} (hpre : Pre D m) {ps : Nat → BitVec 64} {i : Nat} {p : BitVec 64} {j : Nat}
    (st : MachineState) (hI : CI D k m ps i p j st) : Eventually (stepX) (CE D k m ps i p j) st := by
  obtain ⟨gx, gg, glo, gtop, -, -, gal⟩ := hpre.geo
  have h216 : 216 ≤ xlo D := by unfold xlo; omega
  obtain ⟨hGm, hGn⟩ := frameM hpre hI.fr
  have hGn' := hGn
  unfold NoWrap at hGn'
  let E := Env.ofMachine st.data [(G m, 232)] (fun _ => 0) (Host.addrOf (k + 59)).toBitVec
  have hwf : E.WF := by env_with [⟨hGm, hGn⟩] [hGn']
  have hm : Match E S53 st.data := by match_with using [S53] [hI.rsp] [gg, gal, glo]
  ok_split w53_ok with hk1 hdi1 hsi1 hdx1 hcx1 hsp1 hra1 hww1 hrg1
  walk_open hp w53 hwf hI.pc hm [] [] as st1 hm1 hc1 hpc1
  have hk := hm1.kept hwf
  have hfW : SameOutside st.data.dmem st1.data.dmem (InRange (X D m) (xlo D)) :=
    (frR hm1 hwf hww1 (r := 0) rfl (by decide)).mono fun q hq => by
      have h := inLim (lo := 0) (hi := 216) (by decide) hq
      exact inXG hpre (by omega) (by omega)
  have hfr1 : Frame m st1.data :=
    frame_of hI.fr (CallFrame.walk1 (frame_cf hI.fr) hm1 hwf hww1 (r := 0) rfl (by simp [wordsAvoid, ws]) (by decide))
  have hfw1 : WordsAt st1.data.dmem (G m) (fillW m i p) :=
    WordsAt.walk1 hI.fw hm1 hwf hww1 (r := 0) rfl (by simp [wordsAvoid, fillW, flushW]) (by decide)
  have hh1 := hI.heap.keepW hpre hfW hk
  have hb1 := hI.blk.keepW hpre hfW hk
  have hd1 := done_keepW hpre hI.blk.pF (Nat.le_of_lt hI.jlt) hI.done hfW
  have hZ := fresh_old hI.blk.pF
  have hrsp1 : rspOf st1.data = G m + BitVec.ofNat 64 8 := (reg_of hm1 hsp1).trans (eval_ptr rfl 8)
  have hsi : reg st1.data .rsi = padP m := (reg_of hm1 hsi1).trans hI.rbp
  have hcx : reg st1.data .rcx = baseOf m := (reg_of hm1 hcx1).trans hI.r13
  obtain ⟨hP, hc⟩ := coordPre hpre hfr1 hh1 hZ hI.lt hI.jlt hrsp1 ((reg_of hm1 hdi1).trans hI.rbx) hsi
    ((reg_of hm1 hdx1).trans hI.r12) hcx
  have hdep : LeafCoord.dOf st1.data ≤ D := by unfold LeafCoord.dOf; rw [hc]; exact hpre.depth i hI.lt j hI.jlt
  refine CallFrame.step (frame_cf hfr1) hpc1 hlc hP (fun d' hq => ⟨hq.2.1, hq.2.2⟩)
    (fun q hq b hb => coord_miss hpre hrsp1 hdep (ws_off q hq).1 (by have := ws_off q hq; omega))
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  have hfC : SameOutside st1.data.dmem st2.data.dmem (InRange (X D m) (xlo D)) :=
    hq.2.1.mono fun q h => coord_in hpre hrsp1 hdep h
  have hk2 : Kept st1.data.dmem st2.data.dmem := hq.2.2.2.1
  have hr : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st2.data.regs.get64 r = st.data.regs.get64 r :=
    fun r hrm => (hcs2 r (by simp at hrm; rcases hrm with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)).trans
      (reg_all hm1 hk1 hrm)
  exact ⟨hpc2, hI.lt, hI.jlt, hq.1.trans (coordVal hpre hh1 hZ hI.lt hI.jlt hc hsi hcx),
    (hr .rbx (by simp)).trans hI.rbx, (hr .rbp (by simp)).trans hI.rbp, (hr .r12 (by simp)).trans hI.r12,
    (hr .r13 (by simp)).trans hI.r13, (hr .r14 (by simp)).trans hI.r14, (hr .r15 (by simp)).trans hI.r15,
    rsp_back (o := 8) hrsp1 hsp2, frame_of hfr1 hcf2,
    hfw1.keep hq.2.1 fun q hq b hb => coord_miss hpre hrsp1 hdep (fillW_off q hq).1
      (by have := fillW_off q hq; omega),
    hh1.keepW hpre hfC hk2, hb1.keepW hpre hfC hk2, done_keepW hpre hb1.pF (Nat.le_of_lt hI.jlt) hd1 hfC⟩

end

end X86.Pilot.TableBlocks
