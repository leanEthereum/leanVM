module

public import X86.Pilot.HashManyPad2

/-!
# Pilot: `hash_many_from_state_uninit`, the last permutation

From the padding (`V251`): the padding's walk (`wV (wOf m)`, `vlanes`), then `lanes::permute::<Avx2>` as in a block's
(`kcall`); back from it the four states are the digests' (`vstep`, `at_fin`).
-/

namespace X86.Pilot.HashMany

open X86.Sym X86.Model.Keccak X86.Code.F.Lanes_hash_many_from_state_uninit_ef7f690a
open X86.Pilot.KeccakF (rcL rcBytes tbl lanesAt)
open X86.Pilot.PermuteAvx2 (m0L m1L maskBytes)
open X86.Pilot.HashFromState (xorBlock)

@[expose] public section

section
variable [XHostV]

/-- **The padding and the last permutation**: back from `permute::<Avx2>`, the four digests' states. -/
theorem vstep {k : Nat} (hp : Placed code k) (hpm : Spec (Labels.label permL) PermuteAvx2.Pre PermuteAvx2.Post)
    {m : MachineData} (hpre : Pre m) {g : Nat} (st : MachineState) (hV : V251 k m g st) :
    Eventually (stepX) (A260 k m g) st := by
  have P := pn hpre
  obtain ⟨gsa, gf, gg, gt, glo, ghi⟩ := P.geo
  have hgc := hV.gc
  have hk := hgc.cf.kept
  obtain ⟨hmG, hnG⟩ := mapG hpre hk (n := 2944) (by decide)
  have g0 := hnG
  unfold NoWrap at g0
  have hwl : wOf m < 17 := by unfold wOf; omega
  have hwf := ev_wf hpre hV
  obtain ⟨lf, hfe, hE⟩ := wV_some hwl
  have hE' := hE
  unfold vLeaf at hE'
  ok_split hE' with hcd hstop hreg hdi hsp hkp hall hww
  refine walk_then hp hfe hwf ⟨by show Stop.RetOk (EV k m st.data g) k lf.stop; rw [hstop]; rfl, trivial⟩ hV.pc
    (ev_match hpre hV) ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  rw [hstop] at hpc1
  have hlan := vlanes hpre hV hE hm1
  have hww' : writesWithin lf.S [(0, 1016, 1024), (0, 2112, 2656)] = true := writesWithin_mono hww fun p hp => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨(0, 1016, 1024), by simp, rfl, Nat.le_refl _, Nat.le_refl _⟩
    · exact ⟨(0, 2112, 2656), by simp, rfl, by dsimp only; omega, by dsimp only; omega⟩
    · exact ⟨(0, 2112, 2656), by simp, rfl, by decide, Nat.le_refl _⟩
  have hkq : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (G m) 2944) := frameW hm1 hwf hww' (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hcf1 := hgc.cf.walk hm1 hwf hww' (r := 1) (sz := 56) rfl rfl (by cf_hap)
  have hcc1 := hgc.cc.walk hm1 hwf hww' (r := 0) (sz := 2944) rfl rfl (by cf_hap)
  have hc21 := hV.c2.walk hm1 hwf hww' (r := 0) (sz := 2944) rfl rfl (by cf_hap)
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 1016 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 1016)
  have ha : X86.Pilot.KeccakF.a st1.data = G m + BitVec.ofNat 64 2112 := (hm1.regs .rdi _ hdi).trans (eval_ptr rfl 2112)
  have hG1 : PermuteAvx2.G st1.data = G m + BitVec.ofNat 64 176 := by
    unfold PermuteAvx2.G
    rw [hsp1, show BitVec.ofNat 64 1016 = BitVec.ofNat 64 176 + BitVec.ofNat 64 840 by decide, ← BitVec.add_assoc,
      BitVec.add_sub_cancel]
  have hfr1 : SameOutside m.dmem st1.data.dmem (Wr m (4 * g)) := wrK hgc.frame hf1 (fun p h => gT0 hpre (by decide) h)
  have hc4 : 4 * g ≤ nOf m := by have := hgc.lt; omega
  have rN := hpre.rcNw
  have m0N := hpre.m0Nw
  have m1N := hpre.m1Nw
  have rK := hpre.rcK
  have m0K := hpre.m0K
  have m1K := hpre.m1K
  unfold NoWrap at rN m0N m1N
  unfold Apart at rK m0K m1K
  have hP : PermuteAvx2.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hpre.rcNw, ?_, hpre.m0Nw, hpre.m0Al, ?_, hpre.m1Nw, hpre.m1Al, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, hpre.rcM0, hpre.rcM1, hpre.m0M1⟩ <;> try simp only [ha, hG1]
    · exact (hmG.shift (by omega)).of_kept hk1
    · exact hnG.shift (by omega) (by omega)
    · rw [toNat_add_ofNat _ _ (by omega)]; omega
    · rw [hsp1, toNat_add_ofNat _ _ (by omega)]; omega
    · exact (hmG.shift (by omega)).of_kept hk1
    · exact hnG.shift (by omega) (by omega)
    · exact tblK hpre hfr1 hc4 hpre.rcAt (by rw [X86.Pilot.KeccakF.rcBytes_length]; exact hpre.rcNw)
        (by rw [X86.Pilot.KeccakF.rcBytes_length]; exact hpre.rcK)
        (by rw [X86.Pilot.KeccakF.rcBytes_length]; exact hpre.rcO)
    · exact tblK hpre hfr1 hc4 hpre.m0At (by rw [mask_len]; exact hpre.m0Nw) (by rw [mask_len]; exact hpre.m0K)
        (by rw [mask_len]; exact hpre.m0O)
    · exact tblK hpre hfr1 hc4 hpre.m1At (by rw [mask_len]; exact hpre.m1Nw) (by rw [mask_len]; exact hpre.m1K)
        (by rw [mask_len]; exact hpre.m1O)
    · exact frame_apart hnG (by omega) (by omega) (by omega) (by omega) (by omega)
    all_goals (unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega)
  refine CallFrame.step hcf1 hpc1 hpm hP
    (X := fun p => InRange (G m + BitVec.ofNat 64 2112) 800 p ∨ InRange (G m + BitVec.ofNat 64 176) 840 p)
    (fun d' hq => by obtain ⟨-, hf, hsv⟩ := hq; rw [ha, hG1] at hf; exact ⟨hf, hsv⟩)
    (fun p hp j hj hin => hin.elim (saNot hpre (by omega) p hp j hj) (saNot hpre (by omega) p hp j hj))
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  obtain ⟨hlanes, hf2, hsv2⟩ := hq
  rw [ha, hG1] at hf2
  have hreg2 : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r15], st2.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => (hcs2 q (by simp at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> rfl)).trans (hkq q hq)
  refine ⟨hpc2, GC.step hpre hgc hcf2 (hcc1.call hsv2 hf2 (words_off2 hnG (by omega) (by omega) rfl rfl))
    (by rw [rsp_back hsp1 hsp2, fG]) (hreg2 .rbp (by simp)) (hreg2 .r12 (by simp)) (hreg2 .r13 (by simp))
    (hreg2 .rbx (by simp)) (hf1.trans hf2) ?_, hc21.call hsv2 hf2 (words_off2 hnG (by omega) (by omega) rfl rfl),
    (hreg2 .r15 (by simp)).trans hV.r15, fun j hj s hs => ?_⟩
  · rintro p (h | h | h)
    · exact gT0 hpre (by decide) h
    · exact gT hpre (by omega) h
    · exact gT hpre (by omega) h
  · rw [show F m + BitVec.ofNat 64 (1088 + 32 * j + 8 * s) = G m + BitVec.ofNat 64 2112 +
      BitVec.ofNat 64 (32 * j + 8 * s) by
        rw [fo, ← add_ofNat_add, show 1024 + (1088 + 32 * j + 8 * s) = 2112 + (32 * j + 8 * s) by omega],
      ← ha, hlanes s hs j hj, at_fin (m := m) (i := 4 * g + s) (s := s) fun j' hj' => ?_]
    · rfl
    · rw [ha, ← add_ofNat_add, show 2112 + (32 * j' + 8 * s) = 2112 + 32 * j' + 8 * s by omega]
      exact hlan j' hj' s hs

end

end

end X86.Pilot.HashMany
