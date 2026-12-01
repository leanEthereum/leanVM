module

public import X86.Pilot.RScLvTurnA

/-!
# `transcript::replay_sumcheck` with the registry kept: the contract

`turnBLv`: `ReplaySc.turnB` carrying `LvR` (its walks write no memory). A round (`turnLv`): `turnALv`, `turnBLv`, and
with a vector `ReplaySc.turnC` and `turnE`, where `LvR` holds vacuously. `specLv`: the loop by `Sym.loop`.
-/

namespace X86.Pilot.ReplayScLv

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.PushLoopKit
open X86.Pilot.ReplaySc X86.Pilot.ReplayScWalks X86.Code.F.Transcript_replay_sumcheck_d20929a6
open X86.Model.Sponge

@[expose] public section

variable [AllocModel] [XHostV]

/-- **The option's test**, the registry carried. -/
theorem turnBLv {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {t : Nat} {st : MachineState}
    (hA : P25 k m t st) (hlv : LvR m st.data.dmem) : Eventually stepX
      (fun st' => RetLv m st' ∨ (H k m (t + 1) st' ∧ LvR m st'.data.dmem) ∨ P27 k m t st') st := by
  have hP := hA.pt
  obtain ⟨hwf, hm⟩ := E1_ok hpre hP 0
  obtain ⟨hBm, hBn⟩ := B_ok hpre hP.mem
  ok_split wA_ok with ssp s15 sks smem sax spop ssp1 smem1 ssp2 sks2 smem2
  have hn1 : 1 ≤ rndOf m - t := by have := hA.lt; omega
  have hnlt : rndOf m - t < 2 ^ 64 := by have := rnd_lt m; omega
  have hv := v_test (E1 m st.data 0) (vOf m) hP.r14
  have hn := n_test (E1 m st.data 0) hn1 hnlt hA.r15
  refine walk_then hp wA hwf (by walk_ret) hA.pc hm ⟨fun st' ⟨hm', hc', hpc'⟩ => .done _ ?_,
    fun st' ⟨hm', hc', hpc'⟩ => .done _ (.inl ?_), fun st' ⟨hm', hc', hpc'⟩ => .done _ (.inr (.inr ?_)), trivial⟩
  · -- to the head
    have h1 := hc'.1
    have h2 := hc'.2.1
    dsimp only at h1 h2
    rw [hn] at h1
    rw [hv] at h2
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at h1 h2
    have hv0 : vOf m = 0 := BitVec.eq_of_toNat_eq h2
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf smem
    refine .inr (.inl ⟨⟨hpc', by omega, hA.ok, ?_, ?_⟩, hlv.same fun q => by rw [hd]⟩)
    · rw [show reg st'.data .r15 = _ from reg_of hm' s15, n_dec _ hn1 hA.r15,
        show rndOf m - t - 1 = rndOf m - (t + 1) by omega]
    · exact ⟨(reg_all hm' sks (by simp)).trans hP.r12, (reg_all hm' sks (by simp)).trans hP.r13,
        (reg_all hm' sks (by simp)).trans hP.r14, (reg_of hm' ssp).trans (eval_ptr rfl 8),
        by rw [hd]; exact hP.words, hm'.df.trans hP.df, by rw [hd]; exact hP.mem.v0 hv0 _⟩
  · -- the return
    have h1 := hc'.1
    have h2 := hc'.2.1
    dsimp only at h1 h2
    rw [hn] at h1
    rw [hv] at h2
    simp only [Bool.not_eq_false', decide_eq_true_eq] at h1 h2
    have hv0 : vOf m = 0 := BitVec.eq_of_toNat_eq h2
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf smem1
    have hR : rndOf m = t + 1 := by have := hA.lt; omega
    refine ⟨?_, hlv.same fun q => by rw [hd]⟩
    refine exitRet (R := [(B m, 72)]) rfl hBm hP.words hm' spop ssp1 hpc' ?_ ?_ (hm'.df.trans hP.df)
    · rw [hR, hA.ok]
      exact reg_of hm' sax
    · rw [hR, hd]; exact hP.mem.v0 hv0 _
  · -- a vector
    have h2 := hc'.1
    dsimp only at h2
    rw [hv] at h2
    simp only [decide_eq_false_iff_not] at h2
    have hv0 : vOf m ≠ 0 := fun h => h2 (by rw [h]; rfl)
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf smem2
    have hax : reg st'.data .rax = reg st.data .rax := reg_all hm' sks2 (by simp)
    have hdx : reg st'.data .rdx = reg st.data .rdx := reg_all hm' sks2 (by simp)
    exact ⟨hpc', hv0, hA.lt, hA.ok, (reg_all hm' sks2 (by simp)).trans hA.r15, by rw [hax, hdx]; exact hA.chs,
      (reg_all hm' sks2 (by simp)).trans hP.r12, (reg_all hm' sks2 (by simp)).trans hP.r13,
      (reg_all hm' sks2 (by simp)).trans hP.r14, (reg_of hm' ssp2).trans (eval_ptr rfl 8),
      by rw [hd]; exact hP.words, hm'.df.trans hP.df, by rw [hd]; exact hP.mem⟩


/-- **A round**, the registry carried: to the head again or the return. -/
theorem turnLv {k : Nat} (hp : Placed code k) (hss : Spec (Labels.label ssL) SkipScalars.Pre SkipScalars.Post)
    (hsm : Spec (Labels.label smL) SpongeSample.Pre SpongeSample.Post)
    (hg : Spec (Labels.label growL) (GrowOne.PreNN 8 16) (GrowOne.Post 8 16)) {m : MachineData} (hpre : Pre m)
    {t : Nat} {st : MachineState} (hH : H k m t st) (hlv : LvR m st.data.dmem) :
    Eventually stepX (fun st' => RetLv m st' ∨ (H k m (t + 1) st' ∧ LvR m st'.data.dmem)) st :=
  Eventually.bind (turnALv hp hss hsm hpre hH hlv) fun _ h1 => h1.elim (fun r => .done _ (.inl r)) fun ⟨hA, l1⟩ =>
    Eventually.bind (turnBLv hp hpre hA l1) fun _ h2 => by
      rcases h2 with r | hH' | hP
      · exact .done _ (.inl r)
      · exact .done _ (.inr hH')
      · exact Eventually.bind (turnC hp hg hpre hP) fun _ hS => Eventually.mono (turnE hp hpre hS) fun _ h =>
          h.elim (fun r => .inl ⟨r, LvR.v1 hP.hv⟩) fun h => .inr ⟨h, LvR.v1 hP.hv⟩

/-- **The contract of `transcript::replay_sumcheck` with the registry kept**: `ReplaySc.spec`'s, and with no
challenges (`vOf m = 0`) every entry of the registry as at the entry (`PostLv`). -/
theorem specLv {k : Nat} (hp : Placed code k) (hss : Spec (Labels.label ssL) SkipScalars.Pre SkipScalars.Post)
    (hsm : Spec (Labels.label smL) SpongeSample.Pre SpongeSample.Post)
    (hg : Spec (Labels.label growL) (GrowOne.PreNN 8 16) (GrowOne.Post 8 16)) :
    Spec (Host.addrOf k) Pre PostLv := by
  intro m hpre
  refine Eventually.mono ?_ fun (st : MachineState) (h : RetLv m st) => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩
  refine Eventually.bind (entryLv hp hpre) fun st h => h.elim (fun r => .done _ r) fun ⟨hH, hlv⟩ => ?_
  exact Sym.loop (Q := RetLv m) (fun n st => ∃ t, n = rndOf m - t ∧ H k m t st ∧ LvR m st.data.dmem)
    (fun _ st ⟨t, hn, hH, hl⟩ => Eventually.mono (turnLv hp hss hsm hg hpre hH hl) fun st' h =>
      h.elim .inl fun ⟨hH', hl'⟩ => .inr ⟨rndOf m - (t + 1), by have := hH.lt; omega, t + 1, rfl, hH', hl'⟩)
    ⟨0, rfl, hH, hlv⟩

end

end X86.Pilot.ReplayScLv
