module

public import X86.Pilot.ADLR4

/-!
# `aggregate_deferred_claims`'s low rounds: after a low round's `round` (`rd_afterL`)

From the low rounds' head (`C4` at round `j`) through the walk and `round`: the model's state after round `j + 1`
(`RdL`), by `roundsM_succ`.
-/

namespace X86.Pilot.ADLR

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.SampleVecModel
open X86.Pilot.ADKit X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADGrind X86.Pilot.ADLow X86.Pilot.ADHigh

@[expose] public section

theorem rlo_succ (g : V) (I : In) (n j : Nat) : rlo g I n (j + 1) = step1 g (rlo g I n j) :=
  roundsM_succ g j _ _ _

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- What a low round's `round` leaves at round `j`: the cut's memory facts of `C4`. -/
structure RdL (K : Nat) (m : MachineData) (n j : Nat) (st : MachineState) : Prop where
  bd : Body K m st
  ws : WordsAt st.data.dmem (G m) ((160, BitVec.ofNat 64 (vars m)) :: wsT m)
  fs : FsAt m st.data.dmem (rlo gS (inOf m) n j).2.2.1
  hp : Heap K m st.data.dmem (hs3 m) []
  ms : vecV st.data.dmem (fa m 232) = ofW (BitVec.ofNat 64 n) :: (rlo gS (inOf m) n j).1
  cs : vecV st.data.dmem (fa m 56) = (rlo gS (inOf m) n j).2.1
  us : vecV st.data.dmem (sv m) = (rlo gS (inOf m) n j).2.2.2.1
  lw : vecV st.data.dmem (fa m 104) = (rlo gS (inOf m) n j).2.2.2.2

/-- **After a low round's `round`.** -/
theorem rd_afterL (hpre : Pre K Kc m) {k n j : Nat} {st st1 st2 : MachineState} (hC : C4 k K m n j st)
    (hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 0, 8)])) (hk1 : Kept st.data.dmem st1.data.dmem)
    (hdf1 : st1.data.df = st.data.df) (hsp1 : rspOf st1.data = R0 m)
    (eS : RoundAD.selfOf st1.data = fa m 488) (eH : RoundAD.hdrs st1.data = hdL m)
    (eU : RoundAD.uOf st1.data = sv m) (eM : RoundAD.mOf st1.data = fa m 104)
    (eMs : RoundAD.msOf st1.data = fa m 232) (eCs : RoundAD.csOf st1.data = fa m 56)
    (hsp2 : rspOf st2.data = rspOf st1.data + 8#64) (hq : PostZ Kc st1.data st2.data) : RdL K m n (j + 1) st2 := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨hB2, hH2, hwin, hv1⟩ := rd_memL hpre hC.bd hC.hp hf1 hk1 hdf1 hsp1 eS eH hsp2 hq
  obtain ⟨⟨hfs2, -, hms2, hcs2, hu2, hm2, -⟩, hg02, -⟩ := hq
  have hfs1 : FsAt m st1.data.dmem (rlo gS (inOf m) n j).2.2.1 :=
    fs_low hpre hC.fs hf1 fun q ⟨p, hp, a, b⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; dsimp only at b; omega
  have hmsg : RoundAD.msg st1.data = roundMsg gS (rlo gS (inOf m) n j).2.2.2.1 (rlo gS (inOf m) n j).2.2.2.2 := by
    unfold RoundAD.msg
    rw [eU, eM, hv1 _ (by simp [hs3]), hv1 _ (by simp [hs3]), hC.us, hC.lw]
  have hsmp : RoundAD.smp st1.data = sampleV (obs (obs (rlo gS (inOf m) n j).2.2.1
      (roundMsg gS (rlo gS (inOf m) n j).2.2.2.1 (rlo gS (inOf m) n j).2.2.2.2).1)
      (roundMsg gS (rlo gS (inOf m) n j).2.2.2.1 (rlo gS (inOf m) n j).2.2.2.2).2) := by
    unfold RoundAD.smp
    rw [eS, hfs1.1, hmsg]
  have hwd : ∀ o, o + 8 ≤ 1000 → (∀ i < 8, ¬FrL m (fa m o + BitVec.ofNat 64 i)) →
      word st2.data.dmem (fa m o) = word st.data.dmem (fa m o) := fun o ho hF =>
    word_congr fun i hi => hwin _ (by rw [faI_nat hpre (by omega)]; omega)
      (by rw [faI_nat hpre (by omega)]; have := (geo hpre).2.2.2.2.2.2.1; omega) (hF i hi)
  have hF : ∀ o, (o = 160 ∨ o = 32 ∨ o = 40 ∨ o = 152 ∨ o = 168) → ∀ i < 8, ¬FrL m (fa m o + BitVec.ofNat 64 i) :=
    fun o ho i hi hF => by
      unfold FrL at hF
      rw [faI_nat hpre (by omega)] at hF
      omega
  refine ⟨hB2, fun p hp => ?_, ⟨by rw [← eS, hfs2, hsmp, rlo_succ, ADHigh.step1_fs], by rw [← eS]; exact hg02⟩,
    hH2, ?_, ?_, ?_, ?_⟩
  · rw [← hC.ws p hp]
    simp only [wsT, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact hwd 160 (by decide) (hF 160 (by omega))
    · exact hwd 32 (by decide) (hF 32 (by omega))
    · exact hwd 40 (by decide) (hF 40 (by omega))
    · exact hwd 152 (by decide) (hF 152 (by omega))
    · exact hwd 168 (by decide) (hF 168 (by omega))
  · rw [← eMs, hms2, eMs, hv1 _ (by simp [hs3]), hC.ms, hmsg, rlo_succ, step1_ms, List.cons_append]
  · rw [← eCs, hcs2, eCs, hv1 _ (by simp [hs3]), hC.cs, hsmp, rlo_succ, step1_cs]
  · rw [← eU, hu2, eU, hv1 _ (by simp [hs3]), hC.us, hsmp, rlo_succ, step1_u]
  · rw [← eM, hm2, eM, hv1 _ (by simp [hs3]), hC.lw, hsmp, rlo_succ, step1_m]

end

end

end X86.Pilot.ADLR
