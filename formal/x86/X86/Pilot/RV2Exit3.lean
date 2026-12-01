module

public import X86.Pilot.RV2Exit2

/-!
# `whir::replay_whir`: the queries' `free`

`freeAfter`: the queries' block freed from the frame's base keeps a point's words, frame, registry entries and
configuration, and the transcript's bytes. `e178`: the `free` on an error, then the error exit.
-/

namespace X86.Pilot.RV2

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Model.Sponge
open X86.Pilot.SpongeModel (spongeOf spongeOf_congr)
open X86.Pilot.ReplaySc (nin0 nin_sub apart_in)
open X86.Pilot.PushLoopKit (in_split)
open X86.Pilot.RV2Walks X86.Code.F.Whir_replay_whir_ccdce52b

@[expose] public section

variable [AllocModel] [XHostV]

/-- **After the queries' `free`.** -/
theorem freeAfter {m : MachineData} (hpre : Pre m) {c : Cfg} {d1 d2 : MachineData} (hsp : rspOf d1 = B m)
    (hw : WordsAt d1.dmem (B m) (ws m c)) (hfr : SameOutside m.dmem d1.dmem (Fr m)) (hko : Kept m.dmem d1.dmem)
    (hlv : Lv m d1.dmem) (hcf : CfgB m c d1.dmem) {q : BitVec 64} {qs : List (BitVec 64)} (hq : QB m q qs d1.dmem)
    (hqa : QA c q (8 * qs.length)) (hl : 0 < qs.length) (hdi : reg d1 .rdi = q) (hp : FreePost d1 d2) :
    WordsAt d2.dmem (B m) (ws m c) ∧ SameOutside m.dmem d2.dmem (Fr m) ∧ Kept m.dmem d2.dmem ∧ Lv m d2.dmem ∧
      CfgB m c d2.dmem ∧ (∀ r, calleeSaved r = true → reg d2 r = reg d1 r) ∧ d2.df = d1.df ∧
      (∀ i < 360, d2.dmem.get? (selfOf m + BitVec.ofNat 64 i) = d1.dmem.get? (selfOf m + BitVec.ofNat 64 i)) := by
  obtain ⟨-, hp2⟩ := hp
  rw [hdi] at hp2
  obtain ⟨-, -, hl2, hfr2, hsv⟩ := hp2 (8 * qs.length) hq.live hq.nz
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  have h1128 := sp_B hpre hsp
  have hwin : (win d1).toNat = (rspOf m).toNat - 272 - stack := by
    show (rspOf d1 - BitVec.ofNat 64 stack).toNat = _; rw [win_e hpre hsp (by omega)]
  -- what the free writes: the block, the registry, its window
  have hX : ∀ p, (InRange q (8 * qs.length) p ∨ InRange base size p ∨ InRange (win d1) stack p) →
      (m.dmem.get? p).isSome → ¬InRange base size p → InRange (win d1) stack p := fun p h hs hb => by
    rcases h with h | h | h
    · obtain ⟨j, hj, rfl⟩ := in_split h
      rw [hq.fr j hj] at hs
      exact absurd hs (by decide)
    · exact absurd h hb
    · exact h
  have hWin : ∀ p, InRange (win d1) stack p → InRange (W m) (stack + 1128) p := fun p h => by
    unfold InRange at h ⊢
    rw [BitVec.toNat_sub] at h ⊢
    rw [hwin] at h
    have := p.isLt
    omega_only [h, hwin, hW, h0, w0, this]
  have hnq : ∀ p, (m.dmem.get? p).isSome → p ≠ q := fun p hp he => by
    have := hq.fr 0 (by omega)
    rw [BitVec.add_zero, ← he] at this
    rw [this] at hp
    exact absurd hp (by decide)
  -- the words, the transcript: data memory at the entry, off the registry, above the window
  have keep : ∀ p, (m.dmem.get? p).isSome → ¬InRange base size p → ¬InRange (W m) (stack + 1128) p →
      d2.dmem.get? p = d1.dmem.get? p := fun p hs hb hw' => hfr2 p fun h => hw' (hWin p (hX p h hs hb))
  have hwm : Mapped m.dmem (win d1) stack := (part_ok (wMap hpre.stk) (wNw hpre.stk) (Kept.refl _)
    (by rw [hwin, hW]; omega_only [h0]) (by rw [hwin, hW]; omega_only [h0, w0])).1
  have hnwin : ∀ p, m.dmem.get? p = none → ¬InRange (win d1) stack p := fun p hn h => by
    obtain ⟨j, hj, rfl⟩ := in_split h
    have h1 := hwm j hj
    rw [hn] at h1
    exact absurd h1 (by decide)
  have hLq : c.pL ≠ q := fun he => by
    have a := hqa.1
    rw [he] at a
    unfold Apart at a
    have := hcf.hL
    unfold LOf at this
    omega
  have hFq : c.pF ≠ q := fun he => by
    have a := hqa.2
    rw [he] at a
    unfold Apart at a
    have := hcf.hF
    unfold LOf at this
    omega
  have blkb : ∀ {pb : BitVec 64} {cp : Nat}, WdcModel.Blk m d1.dmem pb cp → Apart q (8 * qs.length) pb (cp * 8) →
      ∀ i < cp * 8, d2.dmem.get? (pb + BitVec.ofNat 64 i) = d1.dmem.get? (pb + BitVec.ofNat 64 i) :=
    fun {pb cp} hb ha i hi => hfr2 _ fun h => by
      rcases h with h | h | h
      · exact nin0 hb.nw hq.nw ha.symm (Nat.le_refl _) hi h
      · exact nin0 hb.nw base_nw hb.ag (Nat.le_refl _) hi h
      · exact hnwin _ (hb.fr i hi) h
  have bk : ∀ {pb : BitVec 64} {cp : Nat}, WdcModel.Blk m d1.dmem pb cp → pb ≠ q →
      Apart q (8 * qs.length) pb (cp * 8) → WdcModel.Blk m d2.dmem pb cp := fun {pb cp} hb hne ha =>
    ⟨hb.nz, (hl2 pb hne).trans hb.live, fun i hi => hsv.2.1 _ (nin0 hb.nw hq.nw ha.symm (Nat.le_refl _) hi)
      (hb.map i hi), hb.nw, hb.ag, hb.fr⟩
  have bw : ∀ {pb : BitVec 64} {cp : Nat}, WdcModel.Blk m d1.dmem pb cp → Apart q (8 * qs.length) pb (cp * 8) →
      ∀ i < cp, X86.word d2.dmem (pb + BitVec.ofNat 64 (8 * i)) = X86.word d1.dmem (pb + BitVec.ofNat 64 (8 * i)) :=
    fun {pb cp} hb ha i hi => word_congr fun j hj => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact blkb hb ha _ (by omega)
  have hcf2 : CfgB m c d2.dmem :=
    ⟨bk hcf.bL hLq hqa.1, bk hcf.bF hFq hqa.2, hcf.ap, hcf.hL, hcf.hF, hcf.clt,
      fun i hi => (bw hcf.bL hqa.1 i (by have := hcf.hL; omega)).trans (hcf.vL i hi),
      fun i hi => (bw hcf.bF hqa.2 i (by have := hcf.hF; omega)).trans (hcf.vF i hi)⟩
  have hBm := (B_ok hpre (Kept.refl m.dmem)).1
  have g := wG hpre.stk
  have b0 := base_nw (self := ‹AllocModel›)
  unfold Apart at g
  unfold NoWrap at b0
  have notblk : ∀ p, (m.dmem.get? p).isSome → ¬InRange q (8 * qs.length) p := fun p hp h => by
    obtain ⟨j, hj, rfl⟩ := in_split h
    rw [hq.fr j hj] at hp
    exact absurd hp (by decide)
  have hws : WordsAt d2.dmem (B m) (ws m c) := hw.keep hfr2 fun p hp i hi h => by
    have hpa := List.all_eq_true.mp (ws_off m c) p hp
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hpa
    have ho : 8 ≤ p.1 ∧ p.1 + 8 ≤ 280 := by omega
    have e : (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i).toNat = (rspOf m).toNat - 272 + p.1 + i := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega_only [hB, hW, h0, w0, ho, hi]), hB,
        Nat.add_assoc]
    rcases h with h | h | h
    · exact notblk _ (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hBm _ (by omega)) h
    · rw [inRange_iff base_nw, e] at h
      omega_only [h, g, hW, h0, w0, ho, hi, b0]
    · rw [inRange_iff (by rw [hwin]; omega_only [h0, w0, hW]), hwin, e] at h
      omega_only [h, ho, hi, h0]
  have hself : ∀ i < 360, d2.dmem.get? (selfOf m + BitVec.ofNat 64 i) =
      d1.dmem.get? (selfOf m + BitVec.ofNat 64 i) := fun i hi => hfr2 _ fun h => by
    rcases h with h | h | h
    · exact notblk _ (hpre.sM i hi) h
    · exact nin0 hpre.sN base_nw hpre.sG (Nat.le_refl _) hi h
    · exact nin0 hpre.sN (wNw hpre.stk) hpre.sW (k := stack + 1128) (by omega_only []) hi (hWin _ h)
  refine ⟨hws, (hfr.trans hfr2).mono fun p hp => hp.elim id fun h => ?_, fun p hp => hsv.2.1 p
    (notblk p hp) (hko p hp), fun p hp => (hl2 p (hnq p hp)).trans (hlv p hp), hcf2, hsv.1, hsv.2.2, hself⟩
  rcases h with h | h | h
  · obtain ⟨j, hj, rfl⟩ := in_split h
    exact .inr (.inr (.inr (.inr (hq.fr j hj))))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inl (by have := hWin _ h; unfold InRange at this ⊢; omega)))

/-- **The queries' `free` on an error**, then the error exit. -/
theorem e178 {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost) {m : MachineData}
    (hpre : Pre m) {c : Cfg} {st : MachineState} (h : At178 k m c st) :
    Eventually stepX (At189 k m c) st := by
  have hwf := E1_wf hpre h.b.ko (Host.addrOf (k + 180)).toBitVec
  have hm := E1_match h.b (Host.addrOf (k + 180)).toBitVec
  obtain ⟨q, qs, hdi, hq, hqa, hl⟩ := h.blk
  obtain ⟨e, hbp, hrun⟩ := h.err
  have hok := f178
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨hcs0, hdi0⟩, hsp0⟩, hww⟩, -⟩ := hok
  refine walk_then hp w178 hwf (by walk_ret) h.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 := slot_of hpre h.b.ko hm1 hww
  have hk1 := hm1.kept hwf
  obtain ⟨hw1, hfr1, hko1, hlv1, hcf1⟩ := h.b.slot hpre hf1 hk1
  have hcs1 := hm1.calleeSaved hcs0
  have hsp1 : rspOf st1.data = B m := (reg_of hm1 hsp0).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _))
  have hdi1 : reg st1.data .rdi = q := (reg_of hm1 hdi0).trans hdi
  have hq1 := hq.keep (w_keepH hpre (hf1.mono fun _ h => by unfold InRange at *; omega)
    fun _ h => B_in hpre h) hk1
  refine call_leaf hpc1 hfree (freePre hpre hsp1 hko1 (hm1.df.trans (h.b.df.trans hpre.stk.df)) hq1 hdi1 hl)
    fun st2 hpc2 hsp2 hq2 => ?_
  obtain ⟨hw2, hfr2, hko2, hlv2, hcf2, hcs2, hdf2, -⟩ :=
    freeAfter hpre hsp1 hw1 hfr1 hko1 hlv1 hcf1 hq1 hqa hl hdi1 hq2
  have hb2 : PtB m c st2 := ⟨(hcs2 .r14 rfl).trans ((hcs1 .r14 rfl).trans h.b.r14), by rw [hsp2, hsp1], hw2,
    hdf2.trans (hm1.df.trans h.b.df), hfr2, hko2, hlv2, hcf2⟩
  have hwf2 := E1_wf hpre hko2 (0 : BitVec 64)
  have hm2 := E1_match hb2 (0 : BitVec 64)
  have hok2 := f180
  simp only [Bool.and_eq_true, beq_iff_eq] at hok2
  obtain ⟨⟨⟨hcs3, hsp3⟩, hmem3⟩, -⟩ := hok2
  refine walk_then hp w180 hwf2 (by walk_ret) hpc2 hm2 ⟨fun st3 ⟨hm3, _, hpc3⟩ => .done _ ?_, trivial⟩
  have hd3 : st3.data.dmem = st2.data.dmem := Match.dmem_eq hm3 hwf2 hmem3
  have hcs3' := hm3.calleeSaved hcs3
  refine ⟨hpc3, ⟨(hcs3' .r14 rfl).trans hb2.r14, (reg_of hm3 hsp3).trans (eval_ptr rfl 8), by rw [hd3]; exact hw2,
    hm3.df.trans hb2.df, by rw [hd3]; exact hfr2, by rw [hd3]; exact hko2, by rw [hd3]; exact hlv2,
    by rw [hd3]; exact hcf2⟩, e, ?_, hrun⟩
  exact (hcs3' .rbp rfl).trans ((hcs2 .rbp rfl).trans ((hcs1 .rbp rfl).trans hbp))

end

end X86.Pilot.RV2
