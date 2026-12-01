module

public import X86.Pilot.STCountRun
public meta import X86.Code.F.Push_count_d778356d
public meta import X86.Sym

/-!
# Pilot: `Hints::push_count`, the contract

Walk `wA` to `malloc`, `wB` to `g_pow` (its precondition: the frame below RSP and the tables as at the entry), then
`STCount.mid`.
-/

namespace X86.Pilot.STCount

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.STKAt
  X86.Pilot.STCountWalks X86.Code.F.Push_count_d778356d

@[expose] public section

variable [AllocModel] [XHostV]

/-- **The contract of `Hints::push_count`**: placed anywhere, given `malloc`'s (nonnull), `g_pow`'s and
`Hints::push`'s contracts. -/
theorem spec {k : Nat} (hp : Placed code k) (hmal : Spec (Labels.label "malloc") MallocPre (NonNull MallocPost))
    (hgp : Spec (Labels.label gpL) GPow.Pre GPow.Post) (hpu : Spec (Labels.label pushL) STPush.Pre STPush.PostF) :
    Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  have hs := hpre.stk
  have hs80 : Stk 80 m := Stk.mono hs (by omega)
  obtain ⟨hW, hR⟩ := hs80.nat
  obtain ⟨hWb, -⟩ := hs.nat
  obtain ⟨hRm, hRn⟩ := hs80.frame
  have hRG := hs80.frameG
  have hs0 := hs.sp
  have w0 := hs.wNw
  unfold NoWrap at w0
  have hrl := (rspOf m).isLt
  let EA := Env.ofMachine m [(R 80 m, 88)] (fun _ => 0) (Host.addrOf (k + 13)).toBitVec
  have hwf : EA.WF := Env.wf_of ⟨⟨hRm, hRn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match EA SA m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 80).trans (r_add 80 m)).symm, trivial⟩ trivial trivial
      trivial
  ok_split wA_ok with hdi0 hsp0 hbx0 h130 h140 h150 hbp0 hw40 hw48 hw56 hw64 hw72 hw80 hww0 hr0
  refine walk_then hp wA hwf (by walk_ret) rfl hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 : SameOutside m.dmem st1.data.dmem (InRange (R 80 m) 80) := by
    have h := hm1.sameOutside_range hwf hww0 (r := 0) (sz := 88) (lo := 0) (hi := 80) rfl (hRn.mono (by omega))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
  have hsp1 : rspOf st1.data = R 80 m := (hm1.regs .rsp _ hsp0).trans (ptr0 rfl)
  have hW1 : ∀ o, o + 8 ≤ 88 → word st1.data.dmem (R 80 m + BitVec.ofNat 64 o) =
      (loadSym wA.S0.mem 0 o 8).eval EA := fun o ho => hm1.word hwf (r := 0) (sz := 88) (by rw [hr0]; rfl) rfl ho
  have hcf1 : CallFrame m (R 80 m) (ws m) st1.data := by
    refine ⟨fun p hp => ?_, hm1.df, hk1⟩
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hW1 40 (by decide)).trans (by rw [hw40]; rfl)
    · exact (hW1 48 (by decide)).trans (by rw [hw48]; rfl)
    · exact (hW1 56 (by decide)).trans (by rw [hw56]; rfl)
    · exact (hW1 64 (by decide)).trans (by rw [hw64]; rfl)
    · exact (hW1 72 (by decide)).trans (by rw [hw72]; rfl)
    · refine (hW1 80 (by decide)).trans ?_
      rw [hw80]
      show EA.load 0 80 8 = word m.dmem (rspOf m)
      rw [load_eq (r := 0) rfl hRm (by decide), r_add]
  refine call_leaf hpc1 hmal (mallocPre hs80 hsp1 hk1 hm1.df) fun st2 hpc2 hsp2 hq => ?_
  have hdi1 : (reg st1.data .rdi).toNat = 16 := by rw [show reg st1.data .rdi = _ from hm1.regs .rdi _ hdi0]; rfl
  obtain ⟨hp0, hF, h16, hadd, hfr, hfr1, hsv⟩ := afterMalloc hs80 hsp1 hk1 hf1 hq
  rw [hdi1] at hF hadd hfr hfr1
  have hk2 : Kept m.dmem st2.data.dmem := hk1.trans hsv.2.1
  have hcf2 : CallFrame m (R 80 m) (ws m) st2.data := hcf1.call hsv hfr1 fun p hp j hj hx => by
    have ho : 40 ≤ p.1 ∧ p.1 ≤ 80 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    rcases hx with hx | hx | hx
    · exact RustAlloc.not_fresh hF (hRm _ (by omega)) hx
    · exact not_inRange_of_apart hRG hRn base_nw (by omega) hx
    · revert hx
      rw [r_eq, BitVec.add_assoc, ← BitVec.ofNat_add]
      range_omega
  have hsp2' : rspOf st2.data = R 80 m + BitVec.ofNat 64 8 := hsp2.trans (by rw [hsp1])
  have hreg2 : ∀ q, calleeSaved q = true → reg st2.data q = reg st1.data q := hsv.1
  have hRm2 : Mapped st2.data.dmem (R 80 m) 88 := hRm.of_kept hk2
  let EB := Env.ofMachine st2.data [(R 80 m, 88)] (fun _ => 0) (Host.addrOf (k + 18)).toBitVec
  have hwfB : EB.WF := Env.wf_of ⟨⟨hRm2, hRn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hmB : Match EB SB st2.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hsp2'.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split wB_ok with hdiB hspB h12B hkB hwwB hrB
  refine walk_then hp wB hwfB (by walk_ret) hpc2 hmB
    ⟨fun st3 ⟨_, hc, _⟩ => ?_, fun stG ⟨hmG, _, hpcG⟩ => ?_, trivial⟩
  · -- `malloc` returned null: excluded.
    exfalso
    have h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg st2.data .rax) (reg st2.data .rax))
      (BitVec.ofNat 64 0) = true := hc.1
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq] at h
    exact hp0 h
  have hR8 : NoWrap (R 80 m) 8 := hRn.mono (by omega)
  have hfB : SameOutside st2.data.dmem stG.data.dmem (InRange (R 80 m) 8) := by
    have h := hmG.sameOutside_range hwfB hwwB (r := 0) (sz := 88) (lo := 0) (hi := 8) rfl hR8 (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hkG : Kept m.dmem stG.data.dmem := hk2.trans (hmG.kept hwfB)
  have hspG : rspOf stG.data = R 80 m := (hmG.regs .rsp _ hspB).trans (ptr0 rfl)
  have hkB' : ∀ q ∈ kept5, reg stG.data q = reg st2.data q := fun q hq =>
    hmG.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkB q hq))
  have hcfG : CallFrame m (R 80 m) (ws m) stG.data := hcf2.keep hfB (fun q hq j hj hx => by
    have ho : 40 ≤ q.1 ∧ q.1 ≤ 80 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, inRange_iff hR8,
      toNat_add_ofNat _ _ (by omega_only [hR, hs0, hrl, ho, hj, hWb, w0])] at hx
    omega) hmG.df (hmG.kept hwfB)
  have hincW : ∀ q, InRange (W 80 m) (stack + 80) q → InRange (W (80 + 328) m) (stack + (80 + 328)) q :=
    fun q h => by
      rw [inRange_iff (by omega_only [hW, hs0, hrl])] at h
      rw [inRange_iff (by omega_only [hWb, hs0, hrl])]
      omega_only [h, hW, hWb, hs0]
  have hincR : ∀ q, InRange (R 80 m) 8 q → InRange (W (80 + 328) m) (stack + (80 + 328)) q := fun q h => by
    rw [inRange_iff (by omega_only [hR, hs0, hrl])] at h
    rw [inRange_iff (by omega_only [hWb, hs0, hrl])]
    omega_only [h, hR, hWb, hs0]
  have hfrG : SameOutside m.dmem stG.data.dmem (fun q => InRange (reg st2.data .rax) 16 q ∨ InRange base size q ∨
      InRange (W (80 + 328) m) (stack + (80 + 328)) q) := (hfr.trans hfB).mono fun q hq => by
    rcases hq with (h | h | h) | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (hincW q h))
    · exact .inr (.inr (hincR q h))
  have gt := hpre.gt
  have hFG : (GPow.F stG.data).toNat = (rspOf m).toNat - 184 := by
    show (rspOf stG.data - BitVec.ofNat 64 104).toNat = _
    rw [hspG, toNat_below (by omega_only [hR, hs0]), hR]
    omega_only [hs0]
  have hincF : ∀ q, InRange (GPow.F stG.data) 104 q → InRange (W (80 + 328) m) (stack + (80 + 328)) q :=
    fun q h => by
      rw [inRange_iff (by omega_only [hFG, hs0, hrl])] at h
      rw [inRange_iff (by omega_only [hWb, hs0, hrl])]
      omega_only [h, hFG, hWb, hs0]
  have keepT : ∀ {t : BitVec 64} {n : Nat}, Mapped m.dmem t n → NoWrap t n → Apart t n base size →
      Apart t n (W (80 + 328) m) (stack + (80 + 328) + 8) → ∀ i < n,
      stG.data.dmem.get? (t + BitVec.ofNat 64 i) = m.dmem.get? (t + BitVec.ofNat 64 i) :=
    fun hM hN hG hWt i hi => hfrG _ fun hx => by
      rcases hx with hx | hx | hx
      · exact RustAlloc.not_fresh hF (hM i hi) hx
      · exact not_inRange_of_apart hG hN base_nw hi hx
      · exact not_inRange_of_apart (hWt.mono (Nat.le_refl _) (Nat.le_add_right _ _)) hN
          (hs.wNw.mono (Nat.le_add_right _ _)) hi hx
  have apF : ∀ {t : BitVec 64} {n : Nat}, Apart t n (W (80 + 328) m) (stack + (80 + 328) + 8) →
      Apart t n (GPow.F stG.data) 112 := fun h => by
    unfold Apart at h ⊢
    omega_only [h, hFG, hWb, hs0]
  have hmL : GPow.mBytes.length = 8 := rfl
  have hGP : GPow.Pre stG.data := by
    obtain ⟨kM, kN⟩ := part_ok hs.wMap hs.wNw hkG (b := GPow.F stG.data) (n := 112)
      (by omega_only [hFG, hWb, hs0]) (by omega_only [hFG, hWb, hs0, w0])
    refine ⟨by rw [hspG]; omega_only [hR, hs0], by rw [hspG, hR]; omega_only [hpre.al, hs0], kM, kN,
      gt.lM.of_kept hkG, gt.lN, gt.hM.of_kept hkG, gt.hN, fun i hi => ?_, gt.mN, apF gt.lW, apF gt.hW, apF gt.mW,
      gt.lh⟩
    have hmM : Mapped m.dmem GPow.mT 8 := fun j hj => by rw [gt.mAt j (by omega)]; rfl
    rw [keepT hmM gt.mN gt.mG gt.mW i (by omega)]
    exact gt.mAt i hi
  refine call_leaf hpcG hgp hGP fun st3 hpc3 hsp3 hq3 => ?_
  obtain ⟨hax3, hfg, hsvg⟩ := hq3
  have hdiG : reg stG.data .rdi = nOf m :=
    (hmG.regs .rdi _ hdiB).trans ((hreg2 .r13 rfl).trans (hm1.regs .r13 _ h130))
  have hax : reg st3.data .rax = cntW m.dmem (nOf m) := by
    refine hax3.trans ?_
    rw [gpowM_eq, hdiG]
    exact cntW_congr _ (keepT gt.lM gt.lN gt.lG gt.lW) (keepT gt.hM gt.hN gt.hG gt.hW)
  have hfG3 : SameOutside st2.data.dmem st3.data.dmem
      (fun q => InRange (R 80 m) 8 q ∨ InRange (GPow.F stG.data) 104 q) := hfB.trans hfg
  have hlv : ∀ q, live st3.data.dmem q = live st2.data.dmem q := live_eq hfG3 fun i hi hx => by
    rcases hx with h | h
    · exact not_inRange_of_apart (hRG.mono (by omega) (Nat.le_refl _)).symm base_nw hR8 hi h
    · exact not_inRange_of_apart hs.wG.symm base_nw hs.wNw hi
        ((inRange_iff hs.wNw).mpr (by
          have := (inRange_iff (x := W (80 + 328) m) (n := stack + (80 + 328)) (by omega_only [hWb, hs0, hrl])).mp
            (hincF _ h)
          omega_only [this]))
  have hk3 : Kept m.dmem st3.data.dmem := hkG.trans hsvg.2.1
  have hcf3 : CallFrame m (R 80 m) (ws m) st3.data := hcfG.call hsvg hfg fun q hq j hj hx => by
    have ho : 40 ≤ q.1 ∧ q.1 ≤ 80 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, inRange_iff (by omega_only [hFG, hs0, hrl]),
      toNat_add_ofNat _ _ (by omega_only [hR, hs0, hrl, ho, hj, hWb, w0])] at hx
    omega_only [hx, hFG, hR, hs0, ho]
  have hcs3 : ∀ q ∈ kept5, reg st3.data q = reg st2.data q := fun q hq =>
    (hsvg.1 q (by
      simp only [kept5, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> rfl)).trans (hkB' q hq)
  exact mid hp hpu hpre hp0 h16 hpc3 (hsp3.trans (by rw [hspG])) ⟨hF.1, hF.2.1, hF.2.2.1.of_kept
      ((hmG.kept hwfB).trans hsvg.2.1), hF.2.2.2⟩
    ⟨by rw [hlv]; exact hadd.1, fun q hq => (hlv q).trans (hadd.2 q hq), hadd.3⟩
    ((hfrG.trans hfg).mono fun q hq => by
      rcases hq with h | h
      · exact h
      · exact .inr (.inr (hincF q h)))
    hk3 hcf3 ((hsvg.1 .r12 rfl).trans (hmG.regs .r12 _ h12B)) hax
    ((hcs3 .r15 (by simp [kept5])).trans ((hreg2 .r15 rfl).trans (hm1.regs .r15 _ h150)))
    ((hcs3 .r14 (by simp [kept5])).trans ((hreg2 .r14 rfl).trans (hm1.regs .r14 _ h140)))
    ((hcs3 .rbx (by simp [kept5])).trans ((hreg2 .rbx rfl).trans (hm1.regs .rbx _ hbx0)))
    ((hcs3 .rbp (by simp [kept5])).trans ((hreg2 .rbp rfl).trans (hm1.regs .rbp _ hbp0)))

end

end X86.Pilot.STCount
