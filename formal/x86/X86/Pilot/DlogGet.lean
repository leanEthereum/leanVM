module

public import X86.Pilot.DlogGiantStep

/-!
# `GPow::dlog`: `get(y)`

`getStep`: from the giant steps' head, `w54` to `WordMap::get` on the box's map, its contract (the probe's slot the
model's, `TblIs`), back at 60 (`At60`).
-/

namespace X86.Pilot.Dlog

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.GetOrInsert X86.Pilot.GPowX X86.Cfg X86.Code.F.Dlog_53c7eb9e
  X86.Pilot.DlogWalks X86.Pilot.RustAllocKit

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- **`get(y)`**: from the head at step `a` to `At60`. -/
theorem getStep {k : Nat} (hp : Placed code k) (hget : Spec (Labels.label getL) WordMapGet.Pre WordMapGet.Post)
    {m : MachineData} (hpre : Pre m) {B : BitVec 64} {a : Nat} {y : BitVec 64} {st : MachineState}
    (hH : At54 k m B a y st) : Eventually (stepX) (At60 k m B a y) st := by
  have g := hpre.geo
  have gf := g.f
  have gw := g.w
  have glo := g.lo
  have gtop := g.top
  obtain ⟨fM, fN⟩ := hpre.frame hH.cf.kept
  have fN' := fN
  try unfold NoWrap at fN'
  let E := Env.ofMachine st.data [(F m, 104)] (fun _ => 0) (Host.addrOf (k + 60)).toBitVec
  have hwf : E.WF := by env_auto
  have hm : Match E S54 st.data := by match_auto using [S54] [hH.rsp]
  ok_split w54_ok with g1 g2 g3 g4 g5 g6 g7 g8
  walk_leaves hp w54 hwf hH.pc hm []
  have hf1 : SameOutside st.data.dmem st'.data.dmem (InRange (F m) 8) := by
    have h := hm'.sameOutside_range hwf g7 (r := 0) (lo := 0) (hi := 8) rfl (fN.mono (by decide)) (by decide)
    rw [BitVec.add_zero] at h
    exact h
  have hk1 := hm'.kept hwf
  have hcf1 : CallFrame m (F m) (ws m) st'.data := by cf_walk hH.cf hm' hwf g7
  have hsp1 : rspOf st'.data = F m := by rauto []
  obtain ⟨hM1, hP1, hN1⟩ := BoxMem.win hpre hH.mem hf1 hk1 (fN.mono (by decide)) (by omega) (by omega)
  have hT := hM1.ok.tblIs
  have hcnt := hM1.ok.cnt
  have hN := hM1.ok.is.1
  have h16 := babyM_ok.1
  have hr13 : st.data.regs.get64 .r13 = mP st.data.dmem B := hH.r13
  have hrbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (mN st.data.dmem B) := hH.rbp
  have hr15 : st.data.regs.get64 .r15 = y := hH.r15
  have hsl : WordMapSlot.slotsOf st'.data = mP st'.data.dmem B := by
    unfold WordMapSlot.slotsOf
    rw [reg_of hm' g1, hP1]
    exact hr13
  have hky : WordMapSlot.keyOf st'.data = y := by
    unfold WordMapSlot.keyOf
    rw [reg_of hm' g3]
    exact hr15
  have hln : WordMapSlot.lenOf st'.data = babyM.2.1 := by
    unfold WordMapSlot.lenOf
    rw [reg_of hm' g2]
    show (st.data.regs.get64 .rbp).toNat = _
    rw [hrbp, BitVec.toNat_ofNat, ← hN1, hN]
    exact Nat.mod_eq_of_lt (by rw [← hN]; exact (word _ _).isLt)
  have hFk : (WordMapGet.F st'.data).toNat = (rspOf m).toNat - 128 := by
    unfold WordMapGet.F
    rw [hsp1, toNat_below (by omega), gf]
    omega
  have tW := hM1.aw.t
  have wn := hpre.wNw
  try unfold NoWrap at wn
  unfold Apart at tW
  have tnw := hM1.ok.tnw
  try unfold NoWrap at tnw
  obtain ⟨kM, kN⟩ := hpre.win hM1.gl.kp (b := WordMapGet.F st'.data) (n := 40) (by omega) (by omega)
  have hPre : WordMapGet.Pre st'.data := by
    refine ⟨by rw [hsp1, gf]; omega, kM, kN, fun _ => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · rw [hln]; omega
    · rw [hln]; exact hT.pow
    · rw [hln, hsl]; exact hT.map
    · rw [hln, hsl]; exact hT.nw
    · rw [hln, hsl]
      rw [← hN]
      unfold Apart
      omega
    · rw [hln, hsl, hky]; exact hT.found hcnt y
  have hX : ∀ p ∈ ws m, ∀ i < 8,
      ¬InRange (WordMapGet.F st'.data) 32 (F m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i) := by
    intro p hp i hi hx
    have ho : 8 ≤ p.1 ∧ p.1 ≤ 96 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [inRange_iff (nwOf (by omega)), toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
      toNat_add_ofNat _ _ (by omega), hFk] at hx
    omega
  have hcs1 := Match.calleeSaved hm' g5
  refine CallFrame.step (env := E) hcf1 hpc' hget hPre (X := InRange (WordMapGet.F st'.data) 32)
    (fun d' hq => ⟨hq.2.2.1, hq.2.2.2⟩) hX fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  obtain ⟨-, hnz, hf2, hsv2⟩ := hq
  obtain ⟨hax, hdx⟩ := hnz (by rw [hln]; omega)
  have hn32 : NoWrap (WordMapGet.F st'.data) 32 := nwOf (by omega)
  obtain ⟨hM2, hP2, hN2⟩ := BoxMem.win hpre hM1 hf2 hsv2.2.1 hn32 (by omega) (by omega)
  have hi : WordMapGet.idxOf st'.data = slotT babyM.1 babyM.2.1 y := by
    unfold WordMapGet.idxOf
    rw [hsl, hky, hln]
    exact hT.probe y
  have hlt := slotT_lt (t := babyM.1) (key := y) hT.pow hT.pos hT.lt
  have hsa : WordMapGet.slotA st'.data =
      mP st'.data.dmem B + BitVec.ofNat 64 (24 * slotT babyM.1 babyM.2.1 y) := by
    unfold WordMapGet.slotA
    rw [hsl, hi]
  have hkeep : ∀ q : Reg64, calleeSaved q = true → st2.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
    (hcs2 q hq).trans (hcs1 q hq)
  refine ⟨hpc2, by rw [hsp2, hsp1], (hkeep .r12 rfl).trans hH.r12, ?_, ?_, (hkeep .rbx rfl).trans hH.rbx,
    (hkeep .r14 rfl).trans hH.r14, (hkeep .r15 rfl).trans hH.r15, hH.lt, hH.md, ?_, ?_, hcf2, hM2⟩
  · rw [hP2, hP1]
    exact (hkeep .r13 rfl).trans hr13
  · rw [hN2, hN1]
    exact (hkeep .rbp rfl).trans hrbp
  · simp only [reg]
    rw [hax, hsa, hT.tag hlt, getM_isSome]
  · intro v hv
    obtain ⟨k', hs⟩ := getM_some hv
    obtain ⟨h1, h2⟩ := hT.val hlt hs
    refine ⟨?_, h2⟩
    simp only [reg]
    rw [hdx, hsa, h1]

end

end

end X86.Pilot.Dlog
