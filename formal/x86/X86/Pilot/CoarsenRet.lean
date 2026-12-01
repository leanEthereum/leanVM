module

public import X86.Pilot.CoarsenLeaf

/-!
# `gkr::coarsen`: the turn's leaves to the return

After the last range, the header copied to `out` and the pops: with no push (`retNo`, by `CM.outW`) or a push
(`retPush`, by `CM.store` with `out`'s writes), then `finish`.
-/

namespace X86.Pilot.Coarsen

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit X86.Pilot.PushKit
  X86.Pilot.PushLoopKit
open X86.Pilot.CoarsenWalks X86.Code.F.Gkr_coarsen_2f593fe4

@[expose] public section

variable [AllocModel] [XHostV]

/-- The return's address, RSP and callee-saved registers, from a return leaf. -/
theorem retRegs {k : Nat} {m : MachineData} (hpre : Pre m) {j : Nat} {st st' : MachineState} (hH : H k m j st)
    {S : SState} (hm' : Match (EH k m st.data j) S st'.data) (hsp : S.reg .rsp = some (.ptr 0 104))
    (hpops : popsOk S 0 pushes = true)
    (hpc' : st'.pc = Int64.ofBitVec ((Sym.load 0 96 8).eval (EH k m st.data j))) :
    st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
      ∀ q, calleeSaved q = true → st'.data.regs.get64 q = m.regs.get64 q := by
  obtain ⟨hBm, -⟩ := B_ok hpre hH.mem.kept
  have hret : word st.data.dmem (B m + BitVec.ofNat 64 96) = word m.dmem (rspOf m) :=
    hH.words (96, word m.dmem (rspOf m)) (by simp [ws])
  refine ⟨exit_ret (r := 0) rfl hBm (o := 96) (by decide) hret hpc',
    exit_rsp hm' rfl hsp (k := 104) (by unfold B; rw [show BitVec.ofNat 64 104 = BitVec.ofNat 64 96 +
      BitVec.ofNat 64 8 from rfl, ← BitVec.add_assoc, r_add]),
    exit_saved hm' (r := 0) rfl hBm hpops (fun p hp => ?_) (fun q hq hn => ?_)⟩
  · have hm6 : p ∈ pushes := hp
    simp only [pushes, List.mem_cons, List.not_mem_nil, or_false] at hm6
    rcases hm6 with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, hH.words (48, reg m .rbx) (by simp [ws])⟩
    · exact ⟨by decide, hH.words (56, reg m .r12) (by simp [ws])⟩
    · exact ⟨by decide, hH.words (64, reg m .r13) (by simp [ws])⟩
    · exact ⟨by decide, hH.words (72, reg m .r14) (by simp [ws])⟩
    · exact ⟨by decide, hH.words (80, reg m .r15) (by simp [ws])⟩
    · exact ⟨by decide, hH.words (88, reg m .rbp) (by simp [ws])⟩
  · have hm6 := calleeSaved_mem hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm6
    exact absurd (by rcases hm6 with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [pushes]) hn

/-- **No push, the return**. -/
theorem retNo {k : Nat} {m : MachineData} (hpre : Pre m) {j : Nat} {st st' : MachineState} (hH : H k m j st)
    (hm' : Match (EH k m st.data j) wD2.S1 st'.data)
    (hpc' : st'.pc = Int64.ofBitVec ((Sym.load 0 96 8).eval (EH k m st.data j))) (h1 : j + 1 = nOf m)
    (h2 : crs (byOf m) (elem m.dmem (srcOf m) 2 j) = []) : Ret m st' := by
  obtain ⟨hwf, -⟩ := EH_ok hpre hH
  have hM := hH.mem
  obtain ⟨hBm, -⟩ := B_ok hpre hM.kept
  ok_split wD2_ok with d0sp d0r15 d0kp d0mem d1ret d1ww d2sp d2r15 d2bx d2r13 d2kp d2push d2ww d2rg d3ret d3push
    d3ww
  simp only [retOk, Bool.and_eq_true, beq_iff_eq] at d1ret
  obtain ⟨⟨⟨⟨⟨o0, o8⟩, o16⟩, pops⟩, sp⟩, rg⟩ := d1ret
  have hf : SameOutside st.data.dmem st'.data.dmem (InRange (outOf m) 24) := by
    have h := hm'.sameOutside_range hwf d1ww (r := 2) (sz := 24) (lo := 0) (hi := 24) rfl hpre.oN (by decide)
    simp only [add_ofNat_zero, Nat.sub_zero] at h
    exact h
  obtain ⟨hvr, hcap, hels, hfr, hc0, hp, hl⟩ := hM.outW hpre hf (hm'.kept hwf)
  have hwo : ∀ o, o + 8 ≤ 24 → word st'.data.dmem (outOf m + BitVec.ofNat 64 o) =
      (loadSym wD2.S1.mem 2 o 8).eval (EH k m st.data j) :=
    fun o ho => hm'.word hwf (r := 2) (sz := 24) (by rw [rg]; rfl) rfl ho
  have hlB : ∀ o, o + 8 ≤ 104 → (EH k m st.data j).load 0 o 8 = word st.data.dmem (B m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hBm ho
  have hwc : word st'.data.dmem (outOf m) = word st'.data.dmem (hv m) := by
    have := hwo 0 (by decide)
    rw [add_ofNat_zero, o0] at this
    rw [this, hc0]
    exact hlB 16 (by decide)
  have hwp : ptrAt st'.data.dmem (outOf m) = ptrAt st'.data.dmem (hv m) := by
    rw [hp]
    show word st'.data.dmem (outOf m + BitVec.ofNat 64 8) = word st.data.dmem (hv m + BitVec.ofNat 64 8)
    rw [hwo 8 (by decide), o8, hhv]
    exact hlB 24 (by decide)
  have hwl : lenAt st'.data.dmem (outOf m) = lenAt st'.data.dmem (hv m) := by
    rw [hl]
    show (word st'.data.dmem (outOf m + BitVec.ofNat 64 16)).toNat =
      (word st.data.dmem (hv m + BitVec.ofNat 64 16)).toNat
    rw [hwo 16 (by decide), o16, hhv]
    exact congrArg BitVec.toNat (hlB 32 (by decide))
  have hels' : elems st'.data.dmem (ptrAt st'.data.dmem (hv m)) 2 (lenAt st'.data.dmem (hv m)) = pre m (nOf m) := by
    rw [hels, ← h1, pre_succ, h2, List.append_nil]
  obtain ⟨p1, p2, p3, p4⟩ := finish hpre hvr hcap hels' hfr hwc hwp hwl
  obtain ⟨r1, r2, r3⟩ := retRegs hpre hH hm' sp pops hpc'
  exact ⟨r1, r2, p1, p2, p3, p4, r3, hM.kept.trans (hm'.kept hwf), hm'.df.trans hH.df⟩

/-- **A push, the return**. -/
theorem retPush {k : Nat} {m : MachineData} (hpre : Pre m) {j : Nat} {st st' : MachineState} (hH : H k m j st)
    (hm' : Match (EH k m st.data j) wD2.S3 st'.data)
    (hpc' : st'.pc = Int64.ofBitVec ((Sym.load 0 96 8).eval (EH k m st.data j))) (h1 : j + 1 = nOf m)
    (h2 : cdiv (sv m j).toNat (byOf m) < (ev m j).toNat / byOf m) : Ret m st' := by
  obtain ⟨hwf, -⟩ := EH_ok hpre hH
  have hj := hH.lt
  have hM := hH.mem
  have hL := hM.len_le
  have h63 := hpre.n63
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  obtain ⟨hBm, hBn⟩ := B_ok hpre hM.kept
  have hBn' := hBn
  unfold NoWrap at hBn'
  obtain ⟨slM, slN, hs, hpN, hr⟩ := sl_ok hM hj
  obtain ⟨l1, l2, hb⟩ := vals hpre hH
  ok_split wD2_ok with d0sp d0r15 d0kp d0mem d1ret d1ww d2sp d2r15 d2bx d2r13 d2kp d2push d2ww d2rg d3ret d3push
    d3ww
  simp only [retOk, Bool.and_eq_true, beq_iff_eq] at d3ret
  obtain ⟨⟨⟨⟨⟨o0, o8⟩, o16⟩, pops⟩, sp⟩, rg⟩ := d3ret
  simp only [pushOk, Bool.and_eq_true, beq_iff_eq] at d3push
  obtain ⟨⟨p32, p30⟩, p38⟩ := d3push
  have hk : Kept st.data.dmem st'.data.dmem := hm'.kept hwf
  have oN := hpre.oN
  unfold NoWrap at oN
  have hf : SameOutside st.data.dmem st'.data.dmem fun q => InRange (hv m + BitVec.ofNat 64 16) 8 q ∨
      InRange (sl st.data.dmem m) 16 q ∨ InRange (outOf m) 24 q := by
    refine (hm'.sameOutside_within hwf d3ww).mono fun a ⟨p, hp, b, sz, hb', q1, q2⟩ => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · simp only [Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      simp only at q1 q2
      refine .inl ?_
      rw [hhv, inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
      omega
    · simp only [Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      simp only at q1 q2
      refine .inr (.inr ?_)
      rw [inRange_iff oN]
      omega
    · simp only [Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      simp only at q1 q2
      refine .inr (.inl ?_)
      rw [inRange_iff slN]
      omega
  have hw0 : ∀ o, o + 8 ≤ 104 → word st'.data.dmem (B m + BitVec.ofNat 64 o) =
      (loadSym wD2.S3.mem 0 o 8).eval (EH k m st.data j) :=
    fun o ho => hm'.word hwf (r := 0) (sz := 104) (by rw [rg]; rfl) rfl ho
  have hw3 : ∀ o, o + 8 ≤ 16 → word st'.data.dmem (sl st.data.dmem m + BitVec.ofNat 64 o) =
      (loadSym wD2.S3.mem 3 o 8).eval (EH k m st.data j) :=
    fun o ho => hm'.word hwf (r := 3) (sz := 16) (by rw [rg]; rfl) rfl ho
  have hwo : ∀ o, o + 8 ≤ 24 → word st'.data.dmem (outOf m + BitVec.ofNat 64 o) =
      (loadSym wD2.S3.mem 2 o 8).eval (EH k m st.data j) :=
    fun o ho => hm'.word hwf (r := 2) (sz := 24) (by rw [rg]; rfl) rfl ho
  have hlB : ∀ o, o + 8 ≤ 104 → (EH k m st.data j).load 0 o 8 = word st.data.dmem (B m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hBm ho
  have hL1 : BinOp.apply .add .W64 (reg st.data .r13) (BitVec.ofNat 64 1) =
      BitVec.ofNat 64 (lenAt st.data.dmem (hv m) + 1) := by rw [hH.r13, addN]
  have hlen : lenAt st'.data.dmem (hv m) = lenAt st.data.dmem (hv m) + 1 := by
    show (word st'.data.dmem (hv m + BitVec.ofNat 64 16)).toNat = _
    rw [hhv, hw0 32 (by decide), p32]
    show (BinOp.apply .add .W64 (reg st.data .r13) (BitVec.ofNat 64 1)).toNat = _
    rw [hL1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lenAt at hL; omega)]
  have hel : elem st'.data.dmem (ptrAt st.data.dmem (hv m)) 2 (lenAt st.data.dmem (hv m)) =
      [BitVec.ofNat 64 (cdiv (sv m j).toNat (byOf m)), BitVec.ofNat 64 ((ev m j).toNat / byOf m)] := by
    rw [PushSiteKit.elem2, show ptrAt st.data.dmem (hv m) + BitVec.ofNat 64 (16 * lenAt st.data.dmem (hv m)) =
      sl st.data.dmem m from rfl]
    have e0 := hw3 0 (by decide)
    rw [add_ofNat_zero, p30, cS_eval _ hpre.b0 hb l1] at e0
    rw [e0, hw3 8 (by decide), p38, eS_eval _ hb l2]
  have hx : crs (byOf m) (elem m.dmem (srcOf m) 2 j) =
      [[BitVec.ofNat 64 (cdiv (sv m j).toNat (byOf m)), BitVec.ofNat 64 ((ev m j).toNat / byOf m)]] := by
    rw [crs_j]; simp only [h2, ↓reduceIte]
  obtain ⟨hvr, hcap, hels, hfr, hc0, hp⟩ := hM.store hpre hj (Z := InRange (outOf m) 24) (fun _ h => h) hf hk hlen hel
    hx
  have hwc : word st'.data.dmem (outOf m) = word st'.data.dmem (hv m) := by
    have := hwo 0 (by decide)
    rw [add_ofNat_zero, o0] at this
    rw [this, hc0]
    exact hlB 16 (by decide)
  have hwp : ptrAt st'.data.dmem (outOf m) = ptrAt st'.data.dmem (hv m) := by
    rw [hp]
    show word st'.data.dmem (outOf m + BitVec.ofNat 64 8) = word st.data.dmem (hv m + BitVec.ofNat 64 8)
    rw [hwo 8 (by decide), o8, hhv]
    exact hlB 24 (by decide)
  have hwl : lenAt st'.data.dmem (outOf m) = lenAt st'.data.dmem (hv m) := by
    rw [hlen]
    show (word st'.data.dmem (outOf m + BitVec.ofNat 64 16)).toNat = _
    rw [hwo 16 (by decide), o16]
    show (BinOp.apply .add .W64 (reg st.data .r13) (BitVec.ofNat 64 1)).toNat = _
    rw [hL1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lenAt at hL; omega)]
  obtain ⟨p1, p2, p3, p4⟩ := finish hpre hvr hcap (by rw [hels, h1]) hfr hwc hwp hwl
  obtain ⟨r1, r2, r3⟩ := retRegs hpre hH hm' sp pops hpc'
  exact ⟨r1, r2, p1, p2, p3, p4, r3, hM.kept.trans hk, hm'.df.trans hH.df⟩

end

end X86.Pilot.Coarsen
