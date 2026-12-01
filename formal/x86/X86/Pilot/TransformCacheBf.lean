module

public import X86.Pilot.TransformCacheTw

/-!
# `transform_in_cache`, the turn's second call: `butterfly(top, bot, t)`
-/

namespace X86.Pilot.TransformCache

open X86.Sym X86.Code.F.Transform_in_cache_c61cfb78
open X86.Pilot.NttButterfly (fwdU fwdV tW bW TOf BOf nTOf nBOf tOf nbOf nrOf oTOf oBOf Fk VDone TDone)

@[expose] public section

/-- `butterfly` on halves of equal length: every pair. -/
theorem bfAll {d : MachineData} {d' : DataMem} {h : Nat} (hnT : nTOf d = h) (hnB : nBOf d = h)
    (hv : VDone d d' (8 * nbOf d)) (ht : TDone d d' (nrOf d)) :
    ∀ i < h, tW d' d i = fwdU (tW d.dmem d i) (bW d.dmem d i) (tOf d) ∧
      bW d' d i = fwdV (tW d.dmem d i) (bW d.dmem d i) (tOf d) := by
  have hnb : nbOf d = h / 8 := by unfold nbOf; rw [hnT, hnB, Nat.min_self]
  have hnr : nrOf d = h % 8 := by unfold nrOf; rw [hnT, hnB, Nat.min_self]
  have hoT : oTOf d = 8 * (h / 8) := by unfold oTOf; rw [hnT]
  have hoB : oBOf d = 8 * (h / 8) := by unfold oBOf; rw [hnB]
  intro i hi
  rcases Nat.lt_or_ge i (8 * (h / 8)) with h1 | h1
  · exact hv i (by rw [hnb]; exact h1)
  · have := ht (i - 8 * (h / 8)) (by rw [hnr]; omega)
    rw [hoT, hoB, show 8 * (h / 8) + (i - 8 * (h / 8)) = i by omega] at this
    exact this

theorem inBlk {m : MachineData} {o n : Nat} {p : BitVec 64} (h : InRange (blkAt m o) n p)
    (hle : 8 * o + n ≤ 8 * lenOf m)
    (hnw : NoWrap (blkOf m) (8 * lenOf m)) (hn : 0 < n) : InRange (blkOf m) (8 * lenOf m) p :=
  InRange.widen h hle hnw hn

section
variable [XHostV]

theorem callBf {k : Nat} (hp : Placed code k) (hbf : Spec (Labels.label bfL) NttButterfly.Pre NttButterfly.Post)
    {m : MachineData} (hpre : Pre m) {j : Nat} {x : BitVec 64} {c : Nat → BitVec 64} (st : MachineState)
    (hA : AtTw k m j x c st) : Eventually (stepX) (AtBf k m j x c) st := by
  obtain ⟨hkm, hkn⟩ := frame_ok hpre hA.cf.kept
  have ⟨_, hn2, hn3⟩ := turn_nat hpre hA.lt
  have hlen := hpre.lenLt
  have nn1 := hpre.nn1
  have k0 := hpre.kNw
  have b0 := hpre.bNw
  have bk := hpre.bk
  unfold NoWrap at k0 b0
  unfold Apart at bk
  let E := Env.ofMachine st.data [(Bm m, 96)] (fun _ => 0) (Host.addrOf (k + 34)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hkm, hkn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SL st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
  ok_split wA_ok with hcx hdx hsi hdi hsp h8 hkp hww hr
  refine walk_then hp wA hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have kp : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
  have hcf1 : CallFrame m (Bm m) (ws m) st1.data :=
    hA.cf.walk hm1 hwf hww (r := 0) (sz := 96) rfl rfl fun q hq hne => absurd (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl <;> rfl) hne
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (Bm m + BitVec.ofNat 64 8) 8) :=
    hm1.sameOutside_range hwf hww (r := 0) (sz := 96) (lo := 8) (hi := 16) rfl (hkn.mono (by omega)) (by decide)
  have hsp1 : rspOf st1.data = Bm m + BitVec.ofNat 64 8 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 8)
  have hfr1 : SameOutside m.dmem st1.data.dmem (Xm m) :=
    (hA.frame.trans hf1).mono fun p h => h.elim id (frame_Xm hpre (by omega) (by omega))
  obtain ⟨hkm1, hkn1⟩ := frame_ok hpre hcf1.kept
  have hw1 : ∀ i < lenOf m, word st1.data.dmem (blkAt m i) = word st.data.dmem (blkAt m i) :=
    fun i hi => hf1.word (blk_notIn hpre hi (by omega))
  have hb0 : (blkAt m (oJ m j)).toNat = (blkOf m).toNat + 8 * oJ m j := by
    unfold blkAt; exact toNat_add_ofNat _ _ (by omega)
  have hBm : (Bm m).toNat = (F m).toNat + 80 * rOf m := by unfold Bm; exact toNat_add_ofNat _ _ (by omega)
  have hFk : rspOf st1.data - BitVec.ofNat 64 8 = Bm m := by rw [hsp1]; exact BitVec.add_sub_cancel _ _
  have hdi1 : st1.data.regs.get64 .rdi = blkAt m (oJ m j) := (hm1.regs .rdi _ hdi).trans hA.rbp
  have hsi1 : st1.data.regs.get64 .rsi = BitVec.ofNat 64 (hJ m j) := (hm1.regs .rsi _ hsi).trans hA.r12
  have hcx1 : st1.data.regs.get64 .rcx = BitVec.ofNat 64 (hJ m j) := (hm1.regs .rcx _ hcx).trans hA.r13
  have hdx1 : st1.data.regs.get64 .rdx = blkAt m (oJ m j) + BitVec.ofNat 64 (8 * hJ m j) := by
    rw [hm1.regs .rdx _ hdx]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [show E.regs .rbp = _ from hA.rbp, show E.regs .r12 = _ from hA.r12, blkAt_mul, blkAt_add]
  have h81 : st1.data.regs.get64 .r8 = tw m (layOf m + j) x := (hm1.regs .r8 _ h8).trans hA.rax
  have hg0 : word st1.data.dmem tbl = BitVec.ofNat 64 VecLanes.G0 := by
    rw [← hpre.g0]
    exact hfr1.word fun i hi => by
      simpa using notXm hpre hpre.gNw hpre.gb hpre.gk i (by omega)
  have hg1 : word st1.data.dmem (tbl + BitVec.ofNat 64 8) = BitVec.ofNat 64 VecLanes.G1 := by
    rw [← hpre.g1]; exact word_off hfr1 (by omega) (notXm hpre hpre.gNw hpre.gb hpre.gk)
  have hP : NttButterfly.Pre st1.data := bfPre hdi1 hsi1 hdx1 hcx1 (by omega)
    ((hpre.bMap.shift (o := 8 * oJ m j) (by omega)).of_kept hcf1.kept)
    (hpre.bNw.shift (by omega) (by omega)) (by rw [hsp1, toNat_add_ofNat _ _ (by omega)]; omega)
    (by rw [hFk]; exact hkm1.mono (by omega)) (by rw [hFk]; exact hkn1.mono (by omega))
    (by rw [hFk]; unfold Apart; omega) (hpre.gMap.of_kept hcf1.kept) hpre.gNw hg0 hg1
  have hnT : nTOf st1.data = hJ m j := by
    unfold nTOf; rw [hsi1, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt
      (Nat.lt_of_lt_of_le (show hJ m j < 2 ^ 60 by omega) (by decide))
  have hnB : nBOf st1.data = hJ m j := by
    unfold nBOf; rw [hcx1, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt
      (Nat.lt_of_lt_of_le (show hJ m j < 2 ^ 60 by omega) (by decide))
  have hT : TOf st1.data = blkAt m (oJ m j) := hdi1
  have hB : BOf st1.data = blkAt m (oJ m j) + BitVec.ofNat 64 (8 * hJ m j) := hdx1
  have hX0 : ∀ p, (InRange (TOf st1.data) (8 * nTOf st1.data) p ∨ InRange (BOf st1.data) (8 * nBOf st1.data) p ∨
      InRange (Fk st1.data) 8 p) → InRange (blkOf m) (8 * lenOf m) p ∨ InRange (Bm m) 8 p := by
    intro p hp
    rw [hT, hB, hnT, hnB, show Fk st1.data = Bm m from hFk] at hp
    rcases hp with h | h | h
    · exact .inl (inBlk h (by omega) hpre.bNw (by omega))
    · rw [blkAt_add] at h; exact .inl (inBlk h (by omega) hpre.bNw (by omega))
    · exact .inr h
  refine CallFrame.step hcf1 hpc1 hbf hP (X := fun p => InRange (blkOf m) (8 * lenOf m) p ∨ InRange (Bm m) 8 p)
    (fun d' hq => ⟨hq.2.2.1.mono hX0, hq.2.2.2⟩) (fun q hq i hi h => ?_) fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  · simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rcases h with h | h <;> revert h <;> range_omega)
  obtain ⟨hv, ht, hf2, -⟩ := hq
  have hf2' := hf2.mono hX0
  have hall := bfAll hnT hnB hv ht
  have hw2 : ∀ i < oJ m j, word st2.data.dmem (blkAt m i) = word st1.data.dmem (blkAt m i) :=
    fun i hi => hf2.word fun q hq h => by
      rcases h with h | h | h
      · rw [hT, hnT] at h; unfold blkAt at h; revert h; range_omega
      · rw [hB, hnB] at h; unfold blkAt at h; revert h; range_omega
      · rw [show Fk st1.data = Bm m from hFk] at h; unfold blkAt at h; revert h; range_omega
  have htW : ∀ (d : DataMem) (i : Nat), tW d st1.data i = word d (blkAt m (oJ m j + i)) := fun d i => by
    unfold tW; rw [hT, blkAt_add]
  have hbW : ∀ (d : DataMem) (i : Nat), bW d st1.data i = word d (blkAt m (oJ m j + hJ m j + i)) := fun d i => by
    unfold bW; rw [hB, blkAt_add, blkAt_add]
  have htO : tOf st1.data = tw m (layOf m + j) x := h81
  have hc0 : ∀ i < hJ m j, tW st1.data.dmem st1.data i = c i := fun i hi => by
    rw [htW, hw1 _ (by omega)]; exact hA.blk i (by omega)
  have hc1 : ∀ i < hJ m j, bW st1.data.dmem st1.data i = c (i + hJ m j) := fun i hi => by
    rw [hbW, hw1 _ (by omega), Nat.add_assoc, Nat.add_comm (hJ m j) i]; exact hA.blk _ (by omega)
  refine ⟨hpc2, hA.lt, ?_, ?_, ?_, ?_, ?_, ?_, rsp_back hsp1 hsp2, hcf2, ?_, fun i hi => ?_, fun i hi => ?_,
    fun i hi => ?_, hA.cur, ?_⟩
  · rw [hcs2 .rbx rfl, kp .rbx (by simp)]; exact hA.rbx
  · rw [hcs2 .r12 rfl, kp .r12 (by simp)]; exact hA.r12
  · rw [hcs2 .r13 rfl, kp .r13 (by simp)]; exact hA.r13
  · rw [hcs2 .rbp rfl, kp .rbp (by simp)]; exact hA.rbp
  · rw [hcs2 .r14 rfl, kp .r14 (by simp)]; exact hA.r14
  · rw [hcs2 .r15 rfl, kp .r15 (by simp)]; exact hA.r15
  · rw [hf2.word fun q hq h => by
        rcases h with h | h | h
        · rw [hT, hnT] at h; unfold blkAt at h; revert h; range_omega
        · rw [hB, hnB] at h; unfold blkAt at h; revert h; range_omega
        · rw [show Fk st1.data = Bm m from hFk] at h; revert h; range_omega,
      hf1.word fun q hq h => by revert h; range_omega]
    exact hA.bot
  · rw [hw2 i hi, hw1 i (by omega)]; exact hA.done i hi
  · rw [← htW, (hall i hi).1, hc0 i hi, hc1 i hi, htO]
  · rw [← hbW, (hall i hi).2, hc0 i hi, hc1 i hi, htO]
  · exact (hfr1.trans hf2').mono fun p h => h.elim id fun h => h.elim .inl fun h =>
      frame_Xm hpre (o := 0) (n := 8) (by omega) (by omega) (by rw [BitVec.add_zero]; exact h)

end

end

end X86.Pilot.TransformCache
