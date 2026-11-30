module

public import X86.Pilot.LayoutBuildCntDefs

/-!
# `cpu::layout::build`: into the row counts' loop (`cntHead`)

`wC5` from 347 to 353 (`AtR 353 0 0`): the trace's rows into RCX, the table order's six bytes to 104 (four from 132,
two from the word 1284 at 584), RSI 0.
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.LayoutBuildCWalks X86.Cfg
open X86.Code.F.Layout_build (code jumps)

@[expose] public section

theorem lit1284 : ∀ i : Fin 2, UInt8.ofNat ((BitVec.ofNat 64 1284).toNat / 256 ^ i.val) = UInt8.ofNat (i.val + 4) := by
  decide +kernel

section
variable [AllocModel] [XHost]

/-- **Into the row counts' loop**: `wC5` from `At347`. -/
theorem cntHead {D k : Nat} {TP : MachineData → Prop} {V : Vals} (hp : Placed code k) {m : MachineData} {B : Bufs}
    {t : Nat} {Pd : BitVec 64} {pcap : Nat} {st : MachineState} (h : Pre D TP m)
    (hA : At347 D V k m B t Pd pcap st) : Eventually stepX (AtR D V k m B t Pd pcap 353 0 0) st := by
  have hN := nums h
  obtain ⟨b0m, b0n, -⟩ := reg0 h
  have hT := hA.ts
  have hk0 := hT.bd.cf.kept
  have hwf : (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) 0).WF :=
    Env.wf_of ⟨⟨b0m.of_kept hk0, b0n⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = B0 m + BitVec.ofNat 64 8 := hA.rsp.trans (fB hN).symm
  have hm : Match (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) 0) LayoutBuildCWalks.ST st.data := by
    match_with using [LayoutBuildCWalks.ST] [hrsp] []
  ok_split wC5_ok with a_cs a_k a_cx a_si a_sp a_w4 a_w2 a_ww a_rg
  walk_open hp wC5 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  have hrg : wC5.S0.regions[0]? = some 760 := by rw [a_rg]; rfl
  have hk01 := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B0 m) 752) := by
    have h' := hm1.sameOutside_range hwf a_ww (r := 0) (sz := 760) (lo := 0) (hi := 752) rfl
      (b0n.mono (by decide)) (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h'
    exact h'
  have cfx : CallFrame m (F m) (ws m ++ (fws m B ++ LT m t Pd pcap ++ LA B t)) st.data :=
    ⟨fun p hp => (List.mem_append.mp hp).elim (hT.bd.cf.words p) (hT.fw p), hT.bd.cf.df, hk0⟩
  have cf1 := cfW cfx hm1 hwf a_ww rfl (by simp [wordsAvoid, sh, ws, fws, LT, LA]) (by decide)
  have ord1 : OrdAt t st1.data.dmem (F m) := ordWithin rfl b0n (by decide) (hm1.sameOutside_within hwf a_ww) hT.ordAt
  have ts1 := TS.frame h hT ⟨fun p hp => cf1.words p (List.mem_append_left _ hp), cf1.df, cf1.kept⟩ hk01 hf1
    (fun p hp => cf1.words p (List.mem_append_right _ hp)) ord1
  -- The order's bytes at 104.
  have fb : ∀ o j, F m + BitVec.ofNat 64 (o + j) = B0 m + BitVec.ofNat 64 (o + 8) + BitVec.ofNat 64 j :=
    fun o j => by rw [addr_add, f_b0, show o + j + 8 = o + 8 + j by omega]
  have b4 := hm1.bytesAt_write (r := 0) rfl (o := 112) (n := 4) (by decide) (v := .load 0 140 4)
    fun i hi => beq_iff_eq.mp (List.all_eq_true.mp a_w4 i (List.mem_range.mpr hi))
  have b2 := hm1.bytesAt_write (r := 0) rfl (o := 116) (n := 2) (by decide) (v := .un .trunc .W16 (.load 0 592 8))
    fun i hi => beq_iff_eq.mp (List.all_eq_true.mp a_w2 i (List.mem_range.mpr hi))
  have fw0 := hT.fw
  have w584 : word st.data.dmem (F m + BitVec.ofNat 64 584) = 1284#64 := fw0 (584, 1284#64) (by simp [fws])
  have m584 : Mapped st.data.dmem (F m + BitVec.ofNat 64 584) 8 := by
    rw [f_b0]
    exact (b0m.of_kept hk0).shift (by decide)
  have ob : ∀ j < 6, st1.data.dmem.get? (F m + BitVec.ofNat 64 (104 + j)) = some (UInt8.ofNat j) := by
    intro j hj
    by_cases h4 : j < 4
    · rw [fb 104 j, b4 j (by simp; omega)]
      simp only [List.getElem_map, List.getElem_range]
      congr 1
      rw [show (Sym.load 0 140 4).eval (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) 0) =
        (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) 0).load 0 140 4 from rfl,
        byteOf_load h4 (by decide), Env.base_eq rfl]
      show (st.data.dmem.get? (B0 m + BitVec.ofNat 64 (140 + j))).getD 0 = _
      rw [show 140 + j = 132 + j + 8 by omega, ← f_b0, hT.order.2 j h4]
      rfl
    · rw [show 104 + j = 108 + (j - 4) by omega, fb 108 (j - 4), b2 (j - 4) (by simp; omega)]
      simp only [List.getElem_map, List.getElem_range]
      congr 1
      show byteOf (ext .W16 (low .W16 ((Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) 0).load 0 592 8))) (j - 4) = _
      rw [byteOf_trunc _ _ (by simp [Width.bytes]; omega), byteOf_load (by omega) (by decide), Env.base_eq rfl]
      show (st.data.dmem.get? (B0 m + BitVec.ofNat 64 (592 + (j - 4)))).getD 0 = _
      rw [show 592 + (j - 4) = 584 + 8 + (j - 4) by omega, ← addr_add (B0 m) (584 + 8), ← f_b0,
        byteOf_word m584 w584 (by omega)]
      have := lit1284 ⟨j - 4, by omega⟩
      dsimp only at this
      rw [this, show j - 4 + 4 = j by omega]
  have hcs1 := hm1.calleeSaved a_cs
  have hrcx : reg st1.data .rcx = execP m + 56#64 := by
    refine (hm1.regs .rcx _ a_cx).trans ?_
    show (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) 0).load 0 664 8 = _
    rw [load_eq (r := 0) rfl (b0m.of_kept hk0) (by decide), show 664 = 656 + 8 from rfl, ← f_b0]
    exact fw0 (656, execP m + 56#64) (by simp [fws])
  exact .done _ ⟨hpc1, by decide, (hm1.regs .rsp _ a_sp).trans ((eval_ptr rfl 8).trans (fB hN)),
    (hcs1 .rbx rfl).trans hA.rbx, (hcs1 .rbp rfl).trans hA.rbp, (hcs1 .r12 rfl).trans hA.r12,
    (hcs1 .r13 rfl).trans hA.r13, hm1.regs .rsi _ a_si, (hcs1 .r14 rfl).trans hA.r14, hrcx, ts1, ob,
    fun j hj => absurd hj (Nat.not_lt_zero _)⟩

end

end

end X86.Pilot.LayoutBuild
