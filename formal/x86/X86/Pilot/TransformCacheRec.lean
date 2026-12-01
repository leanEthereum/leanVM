module

public import X86.Pilot.TransformCacheBf

/-!
# `transform_in_cache`, the turn's recursive call: the top half at `layer + j + 1`, index `2 x`

The callee's precondition (`recPre`) is the caller's restricted to the top half and to the stack below this frame:
its depth `r - j - 1`, its stack `80 j` above the caller's.
-/

namespace X86.Pilot.TransformCache

open X86.Sym X86.Code.F.Transform_in_cache_c61cfb78
open X86.Pilot.NttButterfly (fwdU fwdV)

@[expose] public section

section
variable [XHostV]

/-- The recursive call's precondition. -/
theorem recPre {m : MachineData} (hpre : Pre m) {j : Nat} (hj : j < rOf m) {d : MachineData}
    (hdi : d.regs.get64 .rdi = selfOf m) (hsi : d.regs.get64 .rsi = blkAt m (oJ m j))
    (hdx : d.regs.get64 .rdx = BitVec.ofNat 64 (hJ m j)) (hcx : d.regs.get64 .rcx = m.regs.get64 .rcx)
    (h8 : d.regs.get64 .r8 = BitVec.ofNat 64 (layOf m + j + 1)) (hsp : rspOf d = Bm m + BitVec.ofNat 64 8)
    (hk : Kept m.dmem d.dmem) (hf : SameOutside m.dmem d.dmem (Xm m)) :
    rOf d = rOf m - j - 1 ∧ F d = F m + BitVec.ofNat 64 (80 * j) ∧ Pre d := by
  have ⟨_, hn2, hn3⟩ := turn_nat hpre hj
  have hlen := hpre.lenLt
  have nn1 := hpre.nn1
  have k0 := hpre.kNw
  have b0 := hpre.bNw
  have bk := hpre.bk
  have s0 := hpre.sNw
  have sb := hpre.sb
  have sk := hpre.sk
  have g0 := hpre.gNw
  have gb := hpre.gb
  have gk := hpre.gk
  have kLo := hpre.kLo
  unfold NoWrap at k0 b0 s0 g0
  unfold Apart at bk sb sk gb gk
  have hBm : (Bm m).toNat = (F m).toNat + 80 * rOf m := by unfold Bm; exact toNat_add_ofNat _ _ (by omega)
  have hself : selfOf d = selfOf m := hdi
  have hblk : blkOf d = blkAt m (oJ m j) := hsi
  have hb0 : (blkAt m (oJ m j)).toNat = (blkOf m).toNat + 8 * oJ m j := by
    unfold blkAt; exact toNat_add_ofNat _ _ (by omega)
  have hlenD : lenOf d = hJ m j := by
    unfold lenOf; rw [hdx, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by simp only [Width.bits]; omega)
  have hnnD : nnOf d = nnOf m := by unfold nnOf; rw [hcx]
  have hr : rOf d = rOf m - j - 1 := by unfold rOf; rw [hlenD, hnnD]; exact rOf_shape nn1
  have hsp' : (rspOf d).toNat = (F m).toNat + 80 * rOf m + 8 := by rw [hsp, toNat_add_ofNat _ _ (by omega)]; omega
  have hF : F d = F m + BitVec.ofNat 64 (80 * j) := by
    apply BitVec.eq_of_toNat_eq
    rw [show F d = rspOf d - BitVec.ofNat 64 (80 * rOf d + 88) from rfl, toNat_below (by rw [hr, hsp']; omega), hsp',
      hr, toNat_add_ofNat _ _ (by omega)]
    omega
  have hFn : (F d).toNat = (F m).toNat + 80 * j := by rw [hF]; exact toNat_add_ofNat _ _ (by omega)
  have hselfX := notXm hpre hpre.sNw hpre.sb hpre.sk
  refine ⟨hr, hF, ?_⟩
  refine ⟨by rw [hnnD]; exact nn1, by rw [hlenD, hnnD, hr]; rfl, by rw [hlenD]; omega, ?_, ?_, ?_, ?_, ?_, ?_,
    by rw [hself]; exact hpre.sMap.of_kept hk, by rw [hself]; exact hpre.sNw, ?_, ?_, fun i hi => ?_,
    hpre.gMap.of_kept hk, hpre.gNw, ?_, ?_, ?_, ?_⟩
  · rw [hblk, hlenD]; exact (hpre.bMap.shift (by omega)).of_kept hk
  · rw [hblk, hlenD]; unfold NoWrap; omega
  · rw [hr, hsp']; omega
  · rw [hF, hr]; exact (hpre.kMap.shift (by omega)).of_kept hk
  · rw [hr]; unfold NoWrap; omega
  · rw [hblk, hlenD, hr]; unfold Apart; omega
  · rw [hself, hblk, hlenD]; unfold Apart; omega
  · rw [hself, hr]; unfold Apart; omega
  · -- A row of the callee: layer `layer + j + 1 + i`.
    rw [hr] at hi
    have hj' : j + 1 + i < rOf m := by omega
    obtain ⟨hst, hly, hrm, hrn, hrb, hrk⟩ := hpre.rows (j + 1 + i) hj'
    have hL : layOf m + (j + 1 + i) < 2 ^ 64 := Nat.lt_of_le_of_lt hly (BitVec.isLt _)
    have hlay : layOf d + i = layOf m + (j + 1 + i) := by
      rw [show layOf d = (d.regs.get64 .r8).toNat from rfl, h8, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by simp only [Width.bits]; omega)]
      omega
    rw [hlay, hself, hblk, hlenD, hr]
    unfold NoWrap at hrn
    unfold Apart at hrb hrk
    exact TwRow.congr hf hk hselfX ⟨hst, hly, hrm, hrn, hrb, hrk⟩ (by unfold Apart; omega) (by unfold Apart; omega)
  · rw [← hpre.g0]; exact hf.word fun i hi => by simpa using notXm hpre hpre.gNw hpre.gb hpre.gk i (by omega)
  · rw [← hpre.g1]; exact word_off hf (by omega) (notXm hpre hpre.gNw hpre.gb hpre.gk)
  · rw [hblk, hlenD]; unfold Apart; omega
  · rw [hr]; unfold Apart; omega

/-- The recursive call's output, as the model's top half. -/
theorem recT {m : MachineData} (hpre : Pre m) {j : Nat} (hj : j < rOf m) {d : MachineData} {x : BitVec 64}
    (hdi : d.regs.get64 .rdi = selfOf m) (hsi : d.regs.get64 .rsi = blkAt m (oJ m j))
    (hcx : d.regs.get64 .rcx = m.regs.get64 .rcx) (h8 : d.regs.get64 .r8 = BitVec.ofNat 64 (layOf m + j + 1))
    (h9 : d.regs.get64 .r9 = x + x) (hf : SameOutside m.dmem d.dmem (Xm m)) (hr : rOf d = rOf m - j - 1)
    {g : Nat → BitVec 64} (hg : ∀ i < hJ m j, word d.dmem (blkAt m (oJ m j + i)) = g i) :
    ∀ i < hJ m j, T d i = tic (tw m) (nnOf m) (rOf m - j - 1) (layOf m + j + 1) (x + x) g i := by
  intro i hi
  have hnnD : nnOf d = nnOf m := by unfold nnOf; rw [hcx]
  have hblk : ∀ i, blkAt d i = blkAt m (oJ m j + i) := fun i => by
    rw [← blkAt_add]; unfold blkAt; rw [show blkOf d = _ from hsi]; rfl
  unfold T
  rw [hr, hnnD, show idxOf d = x + x from h9,
    tic_congr _ _ _ _ _ _ g (fun i hi => by rw [hblk]; exact hg i hi) i hi]
  rcases Nat.eq_zero_or_pos (rOf m - j - 1) with h0 | h0
  · rw [h0]; rfl
  · obtain ⟨-, hly, -, -, -, -⟩ := hpre.rows (j + 1) (by omega)
    have hL : layOf m + (j + 1) < 2 ^ 64 := Nat.lt_of_le_of_lt hly (BitVec.isLt _)
    have hlay : layOf d = layOf m + j + 1 := by
      rw [show layOf d = (d.regs.get64 .r8).toNat from rfl, h8, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by simp only [Width.bits]; omega)]
    rw [hlay]
    refine tic_tw _ _ _ _ _ (fun i' hi' y => ?_) _ _ _
    rw [show tw d = twv d.dmem (selfOf m) from by unfold tw; rw [show selfOf d = _ from hdi],
      show layOf m + j + 1 + i' = layOf m + (j + 1 + i') by omega]
    exact tw_eq hpre hf (by omega) y

theorem callRec {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m)
    (hself : Spec (Labels.label selfL) (fun m' => Pre m' ∧ rOf m' < rOf m) Post) {j : Nat} {x : BitVec 64}
    {c : Nat → BitVec 64} (st : MachineState) (hB : AtBf k m j x c st) :
    Eventually (stepX) (AtRec k m j x c) st := by
  obtain ⟨hkm, hkn⟩ := frame_ok hpre hB.cf.kept
  have ⟨_, hn2, hn3⟩ := turn_nat hpre hB.lt
  have hjr := hB.lt
  have hlen := hpre.lenLt
  have nn1 := hpre.nn1
  have k0 := hpre.kNw
  have b0 := hpre.bNw
  have bk := hpre.bk
  unfold NoWrap at k0 b0
  unfold Apart at bk
  have hBm : (Bm m).toNat = (F m).toNat + 80 * rOf m := by unfold Bm; exact toNat_add_ofNat _ _ (by omega)
  have hb0 : (blkAt m (oJ m j)).toNat = (blkOf m).toNat + 8 * oJ m j := by
    unfold blkAt; exact toNat_add_ofNat _ _ (by omega)
  let E := Env.ofMachine st.data [(Bm m, 96)] (fun _ => 0) (Host.addrOf (k + 43)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hkm, hkn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SL st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hB.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
  ok_split wB_ok with hcx hdx hsi hdi hsp h8 h9 h12 h14 hkp hww hr
  refine walk_then hp wB hwf (by walk_ret) hB.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have kp : ∀ q ∈ [Reg64.rbx, .rbp, .r13, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
  have hcf1 : CallFrame m (Bm m) (ws m) st1.data :=
    hB.cf.walk hm1 hwf hww (r := 0) (sz := 96) rfl rfl fun q hq hne => absurd (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl <;> rfl) hne
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (Bm m + BitVec.ofNat 64 8) 8) :=
    hm1.sameOutside_range hwf hww (r := 0) (sz := 96) (lo := 8) (hi := 16) rfl (hkn.mono (by omega)) (by decide)
  have hsp1 : rspOf st1.data = Bm m + BitVec.ofNat 64 8 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 8)
  have hfr1 : SameOutside m.dmem st1.data.dmem (Xm m) :=
    (hB.frame.trans hf1).mono fun p h => h.elim id (frame_Xm hpre (by omega) (by omega))
  have hw1 : ∀ i < lenOf m, word st1.data.dmem (blkAt m i) = word st.data.dmem (blkAt m i) :=
    fun i hi => hf1.word (blk_notIn hpre hi (by omega))
  have hnnW : E.load 0 24 8 = m.regs.get64 .rcx := by
    rw [load_eq (r := 0) rfl hkm (by decide)]; exact hB.cf.word_at (by simp [ws])
  have hcx1 : st1.data.regs.get64 .rcx = m.regs.get64 .rcx := (hm1.regs .rcx _ hcx).trans hnnW
  have hinc : (Sym.bin .add .W64 (.reg .r14) (.lit 1)).eval E = BitVec.ofNat 64 (layOf m + j + 1) := by
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [show E.regs .r14 = _ from hB.r14, ← BitVec.ofNat_add]
  have h81 : st1.data.regs.get64 .r8 = BitVec.ofNat 64 (layOf m + j + 1) := (hm1.regs .r8 _ h8).trans hinc
  have h91 : st1.data.regs.get64 .r9 = x + x := by
    rw [hm1.regs .r9 _ h9]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [show E.regs .rbx = _ from hB.rbx]
  have hdx1 : st1.data.regs.get64 .rdx = BitVec.ofNat 64 (hJ m j) := (hm1.regs .rdx _ hdx).trans hB.r12
  have hsi1 : st1.data.regs.get64 .rsi = blkAt m (oJ m j) := (hm1.regs .rsi _ hsi).trans hB.rbp
  have hdi1 : st1.data.regs.get64 .rdi = selfOf m := (hm1.regs .rdi _ hdi).trans hB.r15
  obtain ⟨hrd, hFd, hP⟩ := recPre hpre hB.lt hdi1 hsi1 hdx1 hcx1 h81 hsp1 hcf1.kept hfr1
  have hlenD : lenOf st1.data = hJ m j := by
    unfold lenOf; rw [hdx1, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by simp only [Width.bits]; omega)
  have hFn : (F m + BitVec.ofNat 64 (80 * j)).toNat = (F m).toNat + 80 * j := toNat_add_ofNat _ _ (by omega)
  have eX : ∀ p, Xm st1.data p ↔ InRange (blkAt m (oJ m j)) (8 * hJ m j) p ∨
      InRange (F m + BitVec.ofNat 64 (80 * j)) (80 * (rOf m - j - 1) + 88) p := fun p => by
    unfold Xm; rw [show blkOf st1.data = _ from hsi1, hlenD, hFd, hrd]
  refine CallFrame.step hcf1 hpc1 hself ⟨hP, by rw [hrd]; omega⟩ (X := Xm st1.data) (fun d' hq => ⟨hq.2.1, hq.2.2⟩)
    (fun q hq i hi h => ?_) fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  · rw [eX] at h
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rcases h with h | h <;> revert h <;> range_omega)
  obtain ⟨hout, hf2, -⟩ := hq
  have hnot : ∀ {a : BitVec 64}, (∀ q < 8, ¬InRange (blkAt m (oJ m j)) (8 * hJ m j) (a + BitVec.ofNat 64 q) ∧
      ¬InRange (F m + BitVec.ofNat 64 (80 * j)) (80 * (rOf m - j - 1) + 88) (a + BitVec.ofNat 64 q)) →
      word st2.data.dmem a = word st1.data.dmem a := fun h => hf2.word fun q hq hx => by
    rcases (eX _).mp hx with hx | hx
    · exact (h q hq).1 hx
    · exact (h q hq).2 hx
  refine ⟨hpc2, hB.lt, ?_, ?_, ?_, ?_, ?_, rsp_back hsp1 hsp2, hcf2, ?_, fun i hi => ?_, fun i hi => ?_,
    fun i hi => ?_, hB.cur, ?_⟩
  · rw [hcs2 .rbx rfl, kp .rbx (by simp)]; exact hB.rbx
  · rw [hcs2 .r12 rfl, hm1.regs .r12 _ h12, show (Sym.load 0 24 8).eval E = E.load 0 24 8 from rfl, hnnW]
    unfold nnOf; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [hcs2 .r13 rfl, kp .r13 (by simp)]; exact hB.r13
  · rw [hcs2 .r14 rfl, hm1.regs .r14 _ h14]; exact hinc
  · rw [hcs2 .r15 rfl, kp .r15 (by simp)]; exact hB.r15
  · rw [hnot fun q hq => ⟨by unfold blkAt; range_omega, by range_omega⟩,
      hf1.word fun q hq h => by revert h; range_omega]
    exact hB.bot
  · rw [hnot fun q hq => ⟨by unfold blkAt; range_omega, by unfold blkAt; range_omega⟩, hw1 i (by omega)]
    exact hB.done i hi
  · have e1 : blkAt st1.data i = blkAt m (oJ m j + i) := by
      rw [← blkAt_add]; unfold blkAt; rw [show blkOf st1.data = _ from hsi1]; rfl
    rw [← e1, hout i (by rw [hlenD]; exact hi)]
    exact recT hpre hB.lt hdi1 hsi1 hcx1 h81 h91 hfr1 hrd (fun i hi => by rw [hw1 _ (by omega)]; exact hB.top i hi)
      i hi
  · rw [hnot fun q hq => ⟨by unfold blkAt; range_omega, by unfold blkAt; range_omega⟩, hw1 _ (by omega)]
    exact hB.btm i hi
  · exact (hfr1.trans hf2).mono fun p h => h.elim id fun h => by
      rcases (eX p).mp h with h | h
      · exact .inl (inBlk h (by omega) hpre.bNw (by omega))
      · exact .inr (InRange.widen (n := 80 * rOf m + 88) h (by omega) (hpre.kNw.mono (by omega)) (by omega))

end

end

end X86.Pilot.TransformCache
