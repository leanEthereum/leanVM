module

public import X86.Pilot.PairSteps8

/-!
# `keccak_gkr::table::Summand::pair`: the walk back's leaves

Each leaf of the walk back from the second product (`leafK`, `leafM`, `leafO`, `leafC` with the final `memcpy`), and
`back`, which runs the walk for each `k` and refutes the leaves the flag, the turns left and the lane exclude.
-/

namespace X86.Pilot.PairSteps9

open X86.Sym X86.Code.F.Pair_5591b055 X86.Pilot.PairWalks X86.Pilot.PairWalksB X86.Pilot.PairModel X86.Pilot.PairInv
open X86.Pilot.PairSteps X86.Pilot.PairSteps2 X86.Pilot.PairSteps6 X86.Pilot.PairSteps8
open X86.Pilot.Along (along)

@[expose] public section

section
variable [XHostV]

/-- To the second accumulator. -/
theorem leafK {kk : Nat} {m : MachineData} (hpre : Pre m) {t : Nat} {st st' : MachineState} (hA : ATb kk m t 0 st)
    {S0 S1 S2 S3 : SState} (hok : tOk S0 S1 S2 S3 0 = true)
    (h8 : [S0, S1].all (fun S => S.reg .r8 == some (.ptr 0 1632)) = true) (hwf : (EB m st kk).WF)
    (hm' : Match (EB m st kk) S0 st'.data) (hpc' : st'.pc = Host.addrOf (kk + 154)) : KH kk m t 1 st' := by
  have hM := hA.mid
  unfold tOk at hok
  ok_split hok with aall ax0 dx0 r120 r130 r140 sp0 kr0 ww0 r91 r101 r141 r151 bx1 sp1 kr1 ww1 ax2 bx2 r142 r152 sp2
    kr2 ww2 di3 si3 dx3 bx3 sp3 kr3 ww3
  have hr8 : S0.reg .r8 = some (.ptr 0 1632) := by
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at h8
    exact h8.1
  have hf := frR hm' hwf ww0 (r := 0) (b := G m) (sz := 2304) rfl (by decide)
  have hacc := accN hpre hA hwf hm' (List.all_eq_true.mp aall S0 (by simp)) hf
    (fun p hp => .inr (by have := inW1 hp; omega))
  have hkr : st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp :=
    hm'.regs .rbp _ (beq_iff_eq.mp (List.all_eq_true.mp kr0 .rbp (by simp)))
  have kg : ∀ o, o + 8 ≤ 992 → word st'.data.dmem (G m + BitVec.ofNat 64 o) =
      word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => keepG hpre hf (by omega) fun p hp => by have := inW1 hp; omega
  refine ⟨hpc', hM.lt, by decide, fix_keep hpre hM.fix hf (fun p hp => by have := inW1 hp; unfold FW; omega) hkr
    hm'.df (hm'.kept hwf), (hm'.regs .rsp _ sp0).trans (eval_ptr rfl 64), ?_,
    (hm'.regs .rdx _ dx0).trans (eval_ptr rfl 480), (hm'.regs .r12 _ r120).trans (eval_ptr rfl 736),
    (hm'.regs .r13 _ r130).trans (eval_ptr rfl 1248), (hm'.regs .r14 _ r140).trans (eval_ptr rfl 1632),
    (hm'.regs .r8 _ hr8).trans (eval_ptr rfl 1632),
    blocks_keepB hpre hM.blocks hf (fun p hp => .inr (by have := inW1 hp; omega)),
    (kg 88 (by decide)).trans hM.lane, (kg 160 (by decide)).trans hM.wA, (kg 152 (by decide)).trans hM.wB,
    (kg 144 (by decide)).trans hM.wC, fun k' hk' e he c hc q hq => ?_⟩
  · rw [hm'.regs .rax _ ax0]
    rfl
  · have := hacc k' hk' e he c hc q hq
    rcases (show k' = 0 ∨ k' = 1 by omega) with rfl | rfl
    · simpa using this
    · simpa using this

/-- To the next turn. -/
theorem leafM {kk : Nat} {m : MachineData} (hpre : Pre m) {t : Nat} {st st' : MachineState} (hA : ATb kk m t 1 st)
    {S0 S1 S2 S3 : SState} (hok : tOk S0 S1 S2 S3 1 = true)
    (h8 : [S0, S1].all (fun S => S.reg .r8 == some (.ptr 0 1632)) = true) (hwf : (EB m st kk).WF)
    (hm' : Match (EB m st kk) S1 st'.data) (hpc' : st'.pc = Host.addrOf (kk + 60)) (h7 : t % 8 ≠ 7) :
    MH kk m (t + 1) st' := by
  have hM := hA.mid
  have hl := hM.lt
  unfold tOk at hok
  ok_split hok with aall ax0 dx0 r120 r130 r140 sp0 kr0 ww0 r91 r101 r141 r151 bx1 sp1 kr1 ww1 ax2 bx2 r142 r152 sp2
    kr2 ww2 di3 si3 dx3 bx3 sp3 kr3 ww3
  have hr8 : S1.reg .r8 = some (.ptr 0 1632) := by
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at h8
    exact h8.2
  obtain ⟨-, hld⟩ := envO hpre hM.fix.kept (Host.addrOf (kk + 238)).toBitVec
  have hf := frR hm' hwf ww1 (r := 0) (b := G m) (sz := 2304) rfl (by decide)
  have hacc := accN hpre hA hwf hm' (List.all_eq_true.mp aall S1 (by simp)) hf
    (fun p hp => .inr (by have := inW1 hp; omega))
  have hkr : st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp :=
    hm'.regs .rbp _ (beq_iff_eq.mp (List.all_eq_true.mp kr1 .rbp (by simp)))
  have kg : ∀ o, o + 8 ≤ 992 → word st'.data.dmem (G m + BitVec.ofNat 64 o) =
      word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => keepG hpre hf (by omega) fun p hp => by have := inW1 hp; omega
  have h8' : (t + 1) / 8 = t / 8 := by omega
  refine ⟨hpc', by omega, fix_keep hpre hM.fix hf (fun p hp => by have := inW1 hp; unfold FW; omega) hkr
    hm'.df (hm'.kept hwf), (hm'.regs .rsp _ sp1).trans (eval_ptr rfl 64),
        (hm'.regs .r8 _ hr8).trans (eval_ptr rfl 1632),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun k' hk' e he c hc q hq => ?_⟩
  · rw [hm'.regs .r9 _ r91, hld 176 (by decide), hM.blocks.nl, show 7 - t % 8 = 8 - (t + 1) % 8 by omega]
  · rw [hm'.regs .r10 _ r101, hld 168 (by decide), hM.blocks.nz, show 8 * (t % 8) + 8 = 8 * ((t + 1) % 8) by omega]
  · rw [hm'.regs .r14 _ r141, hld 120 (by decide), hM.fix.aHN]
  · rw [hm'.regs .r15 _ r151, hld 112 (by decide), hM.fix.aH]
  · rw [kg 88 (by decide), hM.lane, h8']
  · rw [kg 160 (by decide), hM.wA, h8']
  · rw [kg 152 (by decide), hM.wB, h8']
  · rw [kg 144 (by decide), hM.wC, h8']
  · have := hacc k' hk' e he c hc q hq
    simp only [show k' ≤ 1 by omega, ↓reduceIte] at this
    exact this

/-- To the next lane. -/
theorem leafO {kk : Nat} {m : MachineData} (hpre : Pre m) {t : Nat} {st st' : MachineState} (hA : ATb kk m t 1 st)
    {S0 S1 S2 S3 : SState} (hok : tOk S0 S1 S2 S3 1 = true) (hwf : (EB m st kk).WF)
    (hm' : Match (EB m st kk) S2 st'.data) (hpc' : st'.pc = Host.addrOf (kk + 41)) (h7 : t % 8 = 7)
    (h25 : t / 8 + 1 ≠ 25) : OH kk m ((t + 1) / 8) st' := by
  have hM := hA.mid
  have hl := hM.lt
  unfold tOk at hok
  ok_split hok with aall ax0 dx0 r120 r130 r140 sp0 kr0 ww0 r91 r101 r141 r151 bx1 sp1 kr1 ww1 ax2 bx2 r142 r152 sp2
    kr2 ww2 di3 si3 dx3 bx3 sp3 kr3 ww3
  obtain ⟨-, hld⟩ := envO hpre hM.fix.kept (Host.addrOf (kk + 238)).toBitVec
  have hf := frR hm' hwf ww2 (r := 0) (b := G m) (sz := 2304) rfl (by decide)
  have hacc := accN hpre hA hwf hm' (List.all_eq_true.mp aall S2 (by simp)) hf
    (fun p hp => .inr (by have := inW1 hp; omega))
  have hkr : st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp :=
    hm'.regs .rbp _ (beq_iff_eq.mp (List.all_eq_true.mp kr2 .rbp (by simp)))
  refine ⟨hpc', by omega, fix_keep hpre hM.fix hf (fun p hp => by have := inW1 hp; unfold FW; omega) hkr
    hm'.df (hm'.kept hwf), (hm'.regs .rsp _ sp2).trans (eval_ptr rfl 64), ?_, ?_, ?_, fun k' hk' e he c hc q hq => ?_⟩
  · rw [hm'.regs .rax _ ax2, hld 88 (by decide), hM.lane, show t / 8 + 1 = (t + 1) / 8 by omega]
  · rw [hm'.regs .r14 _ r142, hld 120 (by decide), hM.fix.aHN]
  · rw [hm'.regs .r15 _ r152, hld 112 (by decide), hM.fix.aH]
  · have := hacc k' hk' e he c hc q hq
    simp only [show k' ≤ 1 by omega, ↓reduceIte] at this
    rw [show 8 * ((t + 1) / 8) = t + 1 by omega]
    exact this

/-- Past the last turn: both accumulators copied to 1760. -/
theorem leafC {kk : Nat} (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) {m : MachineData} (hpre : Pre m)
    {t : Nat} {st st1 : MachineState} (hA : ATb kk m t 1 st) {S0 S1 S2 S3 : SState} (hok : tOk S0 S1 S2 S3 1 = true)
    (hwf : (EB m st kk).WF) (hm' : Match (EB m st kk) S3 st1.data)
    (hpc1 : Stop.Ok (EB m st kk) kk st1 (.call "memcpy" 238)) (ht : t = 199) :
    Eventually (stepX) (AM kk m) st1 := by
  have hM := hA.mid
  obtain ⟨hga, g1, g2, g3, g4⟩ := gp hpre
  unfold tOk at hok
  ok_split hok with aall ax0 dx0 r120 r130 r140 sp0 kr0 ww0 r91 r101 r141 r151 bx1 sp1 kr1 ww1 ax2 bx2 r142 r152 sp2
    kr2 ww2 di3 si3 dx3 bx3 sp3 kr3 ww3
  have hf := frR hm' hwf ww3 (r := 0) (b := G m) (sz := 2304) rfl (by decide)
  have hX : ∀ p : BitVec 64, (∃ q ∈ [(0, 56, 64), (0, 992 + 256 * 1, 1248 + 256 * 1)], (G m).toNat + q.2.1 ≤ p.toNat ∧
      p.toNat < (G m).toNat + q.2.2) → ((G m).toNat + 56 ≤ p.toNat ∧ p.toNat < (G m).toNat + 64) ∨
        ((G m).toNat + 992 + 256 * 1 ≤ p.toNat ∧ p.toNat < (G m).toNat + 1248 + 256 * 1) := fun p hp => by
    have := inW2 hp; omega
  have hacc := accN hpre hA hwf hm' (List.all_eq_true.mp aall S3 (by simp)) hf hX
  have hkr : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp :=
    hm'.regs .rbp _ (beq_iff_eq.mp (List.all_eq_true.mp kr3 .rbp (by simp)))
  have hF1 : Fix m st1 := fix_keep hpre hM.fix hf (fun p hp => by have := hX p hp; unfold FW; omega) hkr hm'.df
    (hm'.kept hwf)
  have hk1 : Kept m.dmem st1.data.dmem := hF1.kept
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 56 := (hm'.regs .rsp _ sp3).trans (eval_ptr rfl 56)
  have hd1 : Memcpy.dst st1.data = G m + BitVec.ofNat 64 1760 := (hm'.regs .rdi _ di3).trans (eval_ptr rfl 1760)
  have hs1 : Memcpy.src st1.data = G m + BitVec.ofNat 64 992 := (hm'.regs .rsi _ si3).trans (eval_ptr rfl 992)
  have hn1 : Memcpy.len st1.data = 512 := by
    unfold Memcpy.len reg
    rw [hm'.regs .rdx _ dx3]
    rfl
  have hz1 : Memcpy.zone st1.data = G m + BitVec.ofNat 64 16 := by
    unfold Memcpy.zone
    rw [hsp1, show BitVec.ofNat 64 56 = BitVec.ofNat 64 16 + BitVec.ofNat 64 40 from rfl, ← BitVec.add_assoc,
      BitVec.add_sub_cancel]
  have e16 := g_add hpre (o := 16) (by decide)
  have e56 := g_add hpre (o := 56) (by decide)
  have e992 := g_add hpre (o := 992) (by decide)
  have e1760 := g_add hpre (o := 1760) (by decide)
  have hpreM : Memcpy.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try simp only [hd1, hs1, hn1, hz1]
    · exact (mapP hpre hk1 (by decide) (by decide)).1
    · exact (mapP hpre hk1 (by decide) (by decide)).2
    · exact (mapP hpre hk1 (by decide) (by decide)).1
    · exact (mapP hpre hk1 (by decide) (by decide)).2
    · unfold Apart; rw [e1760, e992]; omega
    · exact (mapP hpre hk1 (by decide) (by decide)).1
    · exact (mapP hpre hk1 (by decide) (by decide)).2
    · unfold Apart; rw [e1760, e16]; omega
    · unfold Apart; rw [e992, e16]; omega
    · rw [hsp1, e56]; omega
    · exact hm'.df.trans (hM.fix.df.trans hpre.df)
  refine call_leaf hpc1 hmc hpreM fun st2 hpc2 hsp2 hQ => .done _ ?_
  obtain ⟨hbytes, -, hf2, hsv2⟩ := hQ
  simp only [hd1, hs1, hn1, hz1] at hbytes hf2
  have hk2 : Kept m.dmem st2.data.dmem := hk1.trans hsv2.2.1
  refine ⟨hpc2, fix_keep hpre hF1 hf2 (fun p hp => ?_) (hsv2.1 .rbp rfl) hsv2.2.2 hsv2.2.1,
    by rw [hsp2, hsp1, BitVec.add_assoc]; rfl,
    (hsv2.1 .rbx rfl).trans ((hm'.regs .rbx _ bx3).trans (eval_ptr rfl 1760)), fun k' hk' e he c hc q hq => ?_⟩
  · unfold FW
    rcases hp with h | h
    · rw [inRange_iff (mapP hpre hk1 (o := 1760) (n := 512) (by decide) (by decide)).2, e1760] at h
      omega
    · rw [inRange_iff (mapP hpre hk1 (o := 16) (n := 40) (by decide) (by decide)).2, e16] at h
      omega
  · have := accOff_lt he hc hq
    rw [show 1760 + 256 * k' + accOff e c q = 1760 + (256 * k' + accOff e c q) by omega, add_ofNat_add,
      word_of_bytesOf hbytes (mapP hpre hk1 (o := 992) (n := 512) (by decide) (by decide)).1
        (mapP hpre hk2 (o := 1760) (n := 512) (by decide) (by decide)).1 (by omega), ← add_ofNat_add,
      show 992 + (256 * k' + accOff e c q) = 992 + 256 * k' + accOff e c q by omega, hacc k' hk' e he c hc q hq, ht]
    simp only [show k' ≤ 1 by omega, ↓reduceIte]

end

end

end X86.Pilot.PairSteps9
