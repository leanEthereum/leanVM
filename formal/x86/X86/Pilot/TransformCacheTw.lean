module

public import X86.Pilot.TransformCachePoints

/-!
# `transform_in_cache`, the turn's first call: `twiddle(layer + j, x)`
-/

namespace X86.Pilot.TransformCache

open X86.Sym X86.Code.F.Transform_in_cache_c61cfb78

@[expose] public section

theorem halfS_eval [Labels] {E : Env} {h : Nat} (hh : 2 * h < 2 ^ 64)
    (h13 : E.regs .r13 = BitVec.ofNat 64 (2 * h)) : halfS.eval E = BitVec.ofNat 64 h := by
  simp only [halfS, Sym.eval, BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 1) = 1 from rfl,
    h13]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Width.bits]
  omega

theorem subHalf_eval [Labels] {E : Env} {h : Nat} (hh : 2 * h < 2 ^ 64)
    (h13 : E.regs .r13 = BitVec.ofNat 64 (2 * h)) :
    (Sym.bin .sub .W64 (.reg .r13) halfS).eval E = BitVec.ofNat 64 h := by
  have e := halfS_eval hh h13
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64] at e ⊢
  rw [e, h13]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits]
  omega

theorem botS_eval [Labels] {E : Env} : botS.eval E = E.regs .rbp + halfS.eval E * 8#64 := by
  simp only [botS, Sym.eval, BinOp.apply, low_W64, ext_W64]

/-- A part of the stack's places, in the frame. -/
theorem apart_Bm {m : MachineData} {a : BitVec 64} {n : Nat} (h : Apart a n (F m) (80 * rOf m + 96))
    (hk : NoWrap (F m) (80 * rOf m + 96)) {o w : Nat} (how : o + w ≤ 96) (ho : o < 96) :
    Apart a n (Bm m + BitVec.ofNat 64 o) w := by
  unfold Apart NoWrap at *
  unfold Bm
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]
  omega

/-- `twiddle`'s result. -/
theorem twAcc {d : MachineData} {self x : BitVec 64} {L : Nat} (hdi : d.regs.get64 .rdi = self)
    (hsi : d.regs.get64 .rsi = BitVec.ofNat 64 L) (hdx : d.regs.get64 .rdx = x) (hL : L < 2 ^ 64) :
    Twiddle.acc d.dmem (Twiddle.rowOf d) (Twiddle.blockOf d) (Twiddle.layerOf d) = twv d.dmem self L x := by
  have hly : Twiddle.layerOf d = L := by
    unfold Twiddle.layerOf; rw [hsi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL]
  have hrw : Twiddle.rowOf d = rowAt d.dmem self L := by
    unfold Twiddle.rowOf Twiddle.ptrOf Twiddle.startOf Twiddle.dimOf Twiddle.selfOf rowAt startAt; rw [hdi, hsi]
  have hb : Twiddle.blockOf d = x := hdx
  rw [hly, hrw, hb]
  rfl

section
variable [XHostV]

theorem callTw {k : Nat} (hp : Placed code k) (htw : Spec (Labels.label twL) Twiddle.Pre Twiddle.Post)
    {m : MachineData} (hpre : Pre m) {j : Nat} {x : BitVec 64} {c : Nat → BitVec 64} (st : MachineState)
    (hH : Head k m j x c st) : Eventually (stepX) (AtTw k m j x c) st := by
  obtain ⟨hkm, hkn⟩ := frame_ok hpre hH.cf.kept
  have ⟨_, hn2, _⟩ := turn_nat hpre hH.lt
  have hlen := hpre.lenLt
  have k0 := hpre.kNw
  unfold NoWrap at k0
  let E := Env.ofMachine st.data [(Bm m, 96)] (fun _ => 0) (Host.addrOf (k + 27)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hkm, hkn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SL st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hH.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
  ok_split wL_ok with hax hdx hsi hdi hsp h12 h13 hkp hbot hww hr
  refine walk_then hp wL hwf (by walk_ret) hH.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have kp : ∀ q ∈ [Reg64.rbx, .rbp, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
    hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
  have hcf1 : CallFrame m (Bm m) (ws m) st1.data :=
    hH.cf.walk hm1 hwf hww (r := 0) (sz := 96) rfl rfl fun q hq hne => absurd (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> rfl) hne
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (Bm m + BitVec.ofNat 64 8) 32) :=
    hm1.sameOutside_range hwf hww (r := 0) (sz := 96) (lo := 8) (hi := 40) rfl (hkn.mono (by omega)) (by decide)
  have e13 : E.regs .r13 = BitVec.ofNat 64 (2 * hJ m j) := hH.r13
  have hhalf : halfS.eval E = BitVec.ofNat 64 (hJ m j) := halfS_eval (by omega) e13
  have hbotv : botS.eval E = blkAt m (oJ m j + hJ m j) := by
    rw [botS_eval, hhalf, show E.regs .rbp = _ from hH.rbp, blkAt_mul]
  have hsp1 : rspOf st1.data = Bm m + BitVec.ofNat 64 8 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 8)
  have hfr1 : SameOutside m.dmem st1.data.dmem (Xm m) :=
    (hH.frame.trans hf1).mono fun p h => h.elim id (frame_Xm hpre (by omega) (by omega))
  obtain ⟨hkm1, hkn1⟩ := frame_ok hpre hcf1.kept
  obtain ⟨hst, hly, hrm, hrn, hrb, hrk⟩ := hpre.rows j hH.lt
  have hrow1 := TwRow.congr hfr1 hcf1.kept (notXm hpre hpre.sNw hpre.sb hpre.sk) ⟨hst, hly, hrm, hrn, hrb, hrk⟩ hrb hrk
  have hL : layOf m + j < 2 ^ 64 := Nat.lt_of_le_of_lt hly (BitVec.isLt _)
  have hdi1 : st1.data.regs.get64 .rdi = selfOf m := (hm1.regs .rdi _ hdi).trans hH.r15
  have hsi1 : st1.data.regs.get64 .rsi = BitVec.ofNat 64 (layOf m + j) := (hm1.regs .rsi _ hsi).trans hH.r14
  have hdx1 : st1.data.regs.get64 .rdx = x := (hm1.regs .rdx _ hdx).trans hH.rbx
  obtain ⟨e1, -, -⟩ := rowAt_congr hfr1 (notXm hpre hpre.sNw hpre.sb hpre.sk) (layOf m + j)
  have hP : Twiddle.Pre st1.data := twPre hdi1 hsi1 (hpre.sMap.of_kept hcf1.kept) hpre.sNw
    (by rw [hsp1]; exact hkm1.shift (by omega)) (by rw [hsp1]; exact hkn1.shift (by omega) (by omega)) hrow1
    (by rw [hsp1, e1]; exact apart_Bm hrk hpre.kNw (by omega) (by omega))
    (by rw [hsp1]; exact apart_Bm hpre.sk hpre.kNw (by omega) (by omega))
  refine CallFrame.step hcf1 hpc1 htw hP (X := fun _ => False) (fun d' hq => ⟨SameOutside.of_eq hq.2.1 _, hq.2.2⟩)
    (fun _ _ _ _ h => h) fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  obtain ⟨hax2, hd2, -⟩ := hq
  have hw : ∀ i < 2 * hJ m j + oJ m j, word st2.data.dmem (blkAt m i) = word st.data.dmem (blkAt m i) :=
    fun i hi => by rw [hd2]; exact hf1.word (blk_notIn hpre (by omega) (by omega))
  refine ⟨hpc2, hH.lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rsp_back hsp1 hsp2, hcf2, ?_, fun i hi => ?_, fun i hi => ?_,
    hH.cur, hd2 ▸ hfr1⟩
  · rw [hax2, twAcc hdi1 hsi1 hdx1 hL]
    exact tw_eq hpre hfr1 hH.lt x
  · rw [hcs2 .rbx rfl, kp .rbx (by simp)]; exact hH.rbx
  · rw [hcs2 .r12 rfl, hm1.regs .r12 _ h12]; exact hhalf
  · rw [hcs2 .r13 rfl, hm1.regs .r13 _ h13]; exact subHalf_eval (by omega) e13
  · rw [hcs2 .rbp rfl, kp .rbp (by simp)]; exact hH.rbp
  · rw [hcs2 .r14 rfl, kp .r14 (by simp)]; exact hH.r14
  · rw [hcs2 .r15 rfl, kp .r15 (by simp)]; exact hH.r15
  · rw [hd2, hm1.word hwf (r := 0) (sz := 96) (by rw [hr]; rfl) rfl (by decide), hbot]; exact hbotv
  · rw [hw i (by omega)]; exact hH.done i hi
  · rw [hw _ (by omega)]; exact hH.blk i hi

end

end

end X86.Pilot.TransformCache
