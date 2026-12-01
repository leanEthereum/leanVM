module

public import X86.Pilot.ADHigh6

/-!
# `aggregate_deferred_claims`'s high rounds: after a high round's `round` (`rd_after`)

From the high rounds' head (`C6` at round `j`) through the walk and `round`: the model's state after round `j + 1`
(`RdA`), by `roundsM_succ`.
-/

namespace X86.Pilot.ADHigh

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.SampleVecModel
open X86.Pilot.ADKit X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADGrind X86.Pilot.ADLow

@[expose] public section

section
variable (g : V) (r : List V × List V × Fs × List V × List V)

theorem step1_ms : (step1 g r).1 = r.1 ++ [(roundMsg g r.2.2.2.1 r.2.2.2.2).1, (roundMsg g r.2.2.2.1 r.2.2.2.2).2] :=
  rfl
theorem step1_cs : (step1 g r).2.1 = r.2.1 ++
    [(sampleV (obs (obs r.2.2.1 (roundMsg g r.2.2.2.1 r.2.2.2.2).1) (roundMsg g r.2.2.2.1 r.2.2.2.2).2)).2] := rfl
theorem step1_fs : (step1 g r).2.2.1 =
    (sampleV (obs (obs r.2.2.1 (roundMsg g r.2.2.2.1 r.2.2.2.2).1) (roundMsg g r.2.2.2.1 r.2.2.2.2).2)).1 := rfl
theorem step1_u : (step1 g r).2.2.2.1 = foldT g r.2.2.2.1
    (sampleV (obs (obs r.2.2.1 (roundMsg g r.2.2.2.1 r.2.2.2.2).1) (roundMsg g r.2.2.2.1 r.2.2.2.2).2)).2 := rfl
theorem step1_m : (step1 g r).2.2.2.2 = foldT g r.2.2.2.2
    (sampleV (obs (obs r.2.2.1 (roundMsg g r.2.2.2.1 r.2.2.2.2).1) (roundMsg g r.2.2.2.1 r.2.2.2.2).2)).2 := rfl

end

theorem rhi_succ (g : V) (I : In) (n j : Nat) : rhi g I n (j + 1) = step1 g (rhi g I n j) :=
  roundsM_succ g j _ _ _

/-- `2^v / 1024 / 2^j` is `2^(v - 10 - j)`. -/
theorem pow_blk {v j : Nat} (h : 10 + j ≤ v) : 2 ^ v / blk / 2 ^ j = 2 ^ (v - 10 - j) := by
  rw [show blk = 2 ^ 10 by rfl, Nat.pow_div (by omega) (by decide), Nat.pow_div (by omega) (by decide)]

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

omit [AllocModel] in
theorem inOf_nW (m : MachineData) : (inOf m).nW = nW m := by simp only [inOf]

/-- What a high round's `round` leaves at round `j`: the cut's memory facts of `C6`. -/
structure RdA (K : Nat) (m : MachineData) (n j : Nat) (st : MachineState) : Prop where
  bd : Body K m st
  ws : WordsAt st.data.dmem (G m) (ws6 m st.data.dmem)
  fs : FsAt m st.data.dmem (rhi gS (inOf m) n j).2.2.1
  hp : Heap K m st.data.dmem (hs5 m) []
  ms : vecV st.data.dmem (fa m 232) = ofW (BitVec.ofNat 64 n) :: (rlo gS (inOf m) n 10).1 ++ (rhi gS (inOf m) n j).1
  cs : vecV st.data.dmem (fa m 56) = (rlo gS (inOf m) n 10).2.1 ++ (rhi gS (inOf m) n j).2.1
  lo : Lo m n st.data.dmem
  rw : vecV st.data.dmem (fa m 128) = (rhi gS (inOf m) n j).2.2.2.1
  wt : vecV st.data.dmem (fa m 80) = (rhi gS (inOf m) n j).2.2.2.2

/-- **After a high round's `round`.** -/
theorem rd_after (hpre : Pre K Kc m) {k n j : Nat} {st st1 st2 : MachineState} (hC : C6 k K m n j st)
    (hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 0, 8)])) (hk1 : Kept st.data.dmem st1.data.dmem)
    (hdf1 : st1.data.df = st.data.df) (hsp1 : rspOf st1.data = R0 m)
    (eS : RoundAD.selfOf st1.data = fa m 488) (eH : RoundAD.hdrs st1.data = hdH m)
    (eU : RoundAD.uOf st1.data = fa m 128) (eM : RoundAD.mOf st1.data = fa m 80)
    (eMs : RoundAD.msOf st1.data = fa m 232) (eCs : RoundAD.csOf st1.data = fa m 56)
    (hsp2 : rspOf st2.data = rspOf st1.data + 8#64) (hq : PostZ Kc st1.data st2.data) : RdA K m n (j + 1) st2 := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨hB2, hH2, hoth, hwin, hv1⟩ := rd_mem hpre hC.bd hC.hp hf1 hk1 hdf1 hsp1 eS eH hsp2 hq
  obtain ⟨⟨hfs2, -, hms2, hcs2, hu2, hm2, -⟩, hg02, -⟩ := hq
  have hfs1 : FsAt m st1.data.dmem (rhi gS (inOf m) n j).2.2.1 :=
    fs_low hpre hC.fs hf1 fun q ⟨p, hp, a, b⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; dsimp only at b; omega
  have hmsg : RoundAD.msg st1.data = roundMsg gS (rhi gS (inOf m) n j).2.2.2.1 (rhi gS (inOf m) n j).2.2.2.2 := by
    unfold RoundAD.msg
    rw [eU, eM, hv1 _ (by simp [hs5, hs3]), hv1 _ (by simp [hs5, hs3]), hC.rw, hC.wt]
  have hsmp : RoundAD.smp st1.data = sampleV (obs (obs (rhi gS (inOf m) n j).2.2.1
      (roundMsg gS (rhi gS (inOf m) n j).2.2.2.1 (rhi gS (inOf m) n j).2.2.2.2).1)
      (roundMsg gS (rhi gS (inOf m) n j).2.2.2.1 (rhi gS (inOf m) n j).2.2.2.2).2) := by
    unfold RoundAD.smp
    rw [eS, hfs1.1, hmsg]
  have hwd : ∀ o, o + 8 ≤ 1000 → ¬FrH m (fa m o) → (∀ i < 8, ¬FrH m (fa m o + BitVec.ofNat 64 i)) →
      word st2.data.dmem (fa m o) = word st.data.dmem (fa m o) := fun o ho _ hF =>
    word_congr fun i hi => hwin _ (by rw [faI_nat hpre (by omega)]; omega)
      (by rw [faI_nat hpre (by omega)]; have := (geo hpre).2.2.2.2.2.2.1; omega) (hF i hi)
  have hp104 := (hoth _ (show fa m 104 ∈ oth m by simp [oth])).2
  have hp208 := (hoth _ (show fa m 208 ∈ oth m by simp [oth])).2
  refine ⟨hB2, fun p hp => ?_, ⟨by rw [← eS, hfs2, hsmp, rhi_succ, step1_fs], by rw [← eS]; exact hg02⟩, hH2, ?_, ?_,
    ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · unfold ws6 at hp
    rw [hp104, hp208] at hp
    rw [← hC.ws p hp]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    have hF : ∀ o, (o = 16 ∨ o = 32 ∨ o = 152) → ∀ i < 8, ¬FrH m (fa m o + BitVec.ofNat 64 i) := fun o ho i hi hF => by
      unfold FrH at hF
      rw [faI_nat hpre (by omega)] at hF
      omega
    rcases hp with rfl | rfl | rfl
    · exact hwd 16 (by decide) (by have := hF 16 (.inl rfl) 0 (by decide); rwa [BitVec.add_zero] at this)
        (hF 16 (.inl rfl))
    · exact hwd 32 (by decide) (by have := hF 32 (.inr (.inl rfl)) 0 (by decide); rwa [BitVec.add_zero] at this)
        (hF 32 (.inr (.inl rfl)))
    · exact hwd 152 (by decide) (by have := hF 152 (.inr (.inr rfl)) 0 (by decide); rwa [BitVec.add_zero] at this)
        (hF 152 (.inr (.inr rfl)))
  · rw [← eMs, hms2, eMs, hv1 _ (by simp [hs5, hs3]), hC.ms, hmsg, rhi_succ, step1_ms, List.append_assoc]
  · rw [← eCs, hcs2, eCs, hv1 _ (by simp [hs5, hs3]), hC.cs, hsmp, rhi_succ, step1_cs, List.append_assoc]
  · rw [(hoth _ (by simp [oth])).1]; exact hC.lo.us
  · rw [(hoth _ (by simp [oth])).1]; exact hC.lo.lw
  · rw [(hoth _ (by simp [oth])).1]; exact hC.lo.le
  · rw [← eU, hu2, eU, hv1 _ (by simp [hs5, hs3]), hC.rw, hsmp, rhi_succ, step1_u]
  · rw [← eM, hm2, eM, hv1 _ (by simp [hs5, hs3]), hC.wt, hsmp, rhi_succ, step1_m]

end

end

end X86.Pilot.ADHigh
