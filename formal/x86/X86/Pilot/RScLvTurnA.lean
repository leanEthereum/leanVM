module

public import X86.Pilot.RScLvEntry

/-!
# `transcript::replay_sumcheck` with the registry kept: a round's calls

`ReplaySc.afterSkip` and `ReplaySc.turnA` carrying `LvR`: the walks write the call slot, `skip_scalars` and `sample`
the transcript and the stack.
-/

namespace X86.Pilot.ReplayScLv

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.PushLoopKit
open X86.Pilot.ReplaySc X86.Pilot.ReplayScWalks X86.Code.F.Transcript_replay_sumcheck_d20929a6
open X86.Model.Sponge
open X86.Pilot.SkipScalars (absN)

@[expose] public section

variable [AllocModel] [XHostV]

/-- **Back from `skip_scalars`**, the registry carried: its error returned, or `sample` called. -/
theorem afterSkipLv {k : Nat} (hp : Placed code k) (hsm : Spec (Labels.label smL) SpongeSample.Pre SpongeSample.Post)
    {m : MachineData} (hpre : Pre m) {t : Nat} {st : MachineState} (hpc : st.pc = Host.addrOf (k + 21))
    (hlt : t < rndOf m) (hok : (runRS m t).err = false) (h15 : reg st.data .r15 = BitVec.ofNat 64 (rndOf m - t))
    (hcase : (reg st.data .rax = 18446744073709551615#64 ∧ c1Of m ≤ lenN m - (runRS m t).off ∧
        Pt m (absN m.dmem (baseOf m) (runRS m t).s (runRS m t).off (c1Of m)) ((runRS m t).off + c1Of m)
          (runRS m t).chs st) ∨
      (reg st.data .rax = 2#64 ∧ ¬c1Of m ≤ lenN m - (runRS m t).off ∧
        Pt m (runRS m (t + 1)).s (runRS m (t + 1)).off (runRS m (t + 1)).chs st))
    (hlv : LvR m st.data.dmem) :
    Eventually stepX (fun st' => RetLv m st' ∨ (P25 k m t st' ∧ LvR m st'.data.dmem)) st := by
  have hpt : ∃ s o chs, Pt m s o chs st := by
    rcases hcase with ⟨-, -, h⟩ | ⟨-, -, h⟩
    · exact ⟨_, _, _, h⟩
    · exact ⟨_, _, _, h⟩
  obtain ⟨s0, o0, c0, hpt⟩ := hpt
  obtain ⟨hwf, hm⟩ := E1_ok hpre hpt (Host.addrOf (k + 25)).toBitVec
  obtain ⟨hBm, hBn⟩ := B_ok hpre hpt.mem
  ok_split wS_ok with spop ssp sax smem sdi ssp1 scs sret sww srg
  refine walk_then hp wS hwf (by walk_ret) hpc hm ⟨fun st' ⟨hm', hc', hpc'⟩ => .done _ (.inl ?_),
    fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · -- the error
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf smem
    rcases hcase with ⟨hax, -, -⟩ | ⟨hax, hnc, hP⟩
    · have h := hc'.1
      dsimp only at h
      rw [err_test (E1 m st.data (Host.addrOf (k + 25)).toBitVec) _ hax] at h
      exact absurd h (by decide)
    · have he1 : (runRS m (t + 1)).err = true := by rw [run_fail hok hnc]
      have hR : runRS m (rndOf m) = runRS m (t + 1) := by
        have := run_stop he1 (rndOf m - (t + 1))
        rwa [show t + 1 + (rndOf m - (t + 1)) = rndOf m by omega] at this
      refine ⟨?_, hlv.same fun q => by rw [hd]⟩
      refine exitRet (R := [(B m, 72)]) rfl hBm hP.words hm' spop ssp hpc' ?_ ?_ (hm'.df.trans hP.df)
      · rw [hR, he1]; simp only [↓reduceIte]; rw [show reg st'.data .rax = _ from reg_all hm' sax (by simp)]
        exact hax
      · rw [hR, hd]; exact hP.mem
  · -- `sample`
    rcases hcase with ⟨hax, hc, hP⟩ | ⟨hax, -, -⟩
    · have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B m) 8) := by
        have h := hm1.sameOutside_range hwf sww (r := 0) (sz := 72) (lo := 0) (hi := 8) rfl (hBn.mono (by decide))
          (by decide)
        simp only [BitVec.add_zero, Nat.sub_zero] at h
        exact h
      have hk1 := hm1.kept hwf
      have hM1 := hP.mem.slot hpre hf1 hk1
      have hdi : reg st1.data .rdi = selfOf m := (reg_of hm1 sdi).trans hP.r13
      have hsp1 : rspOf st1.data = B m := (reg_of hm1 ssp1).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _))
      have hdf1 : st1.data.df = false := hm1.df.trans (hP.df.trans hpre.stk.df)
      have hcs : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], reg st1.data q = reg st.data q :=
        fun q hq => reg_all hm1 scs hq
      refine call_leaf hpc1 hsm (samplePre hpre hM1 hdi hsp1 hdf1) fun st2 hpc2 hsp2 hq => .done _ (.inr ?_)
      obtain ⟨hM2, hrr, hf2, hsv⟩ := sampleStep hpre hM1 hdi hsp1 hdf1 hq
      refine ⟨?_, (hlv.same (live_slot hpre hf1)).same (live_XC hpre hf2)⟩
      have hrun := run_ok hok hc
      refine ⟨hpc2, hlt, by rw [hrun], (hsv.1 .r15 rfl).trans ((hcs .r15 (by simp)).trans h15), ?_, ?_⟩
      · rw [hrun]
        simp only [Prod.ext_iff] at hrr
        rw [← hrr.1, ← hrr.2]
      · rw [hrun]
        exact ⟨(hsv.1 .r12 rfl).trans ((hcs .r12 (by simp)).trans hP.r12),
          (hsv.1 .r13 rfl).trans ((hcs .r13 (by simp)).trans hP.r13),
          (hsv.1 .r14 rfl).trans ((hcs .r14 (by simp)).trans hP.r14),
          by rw [hsp2, hsp1], words_call hpre (words_slot hpre hP.words hf1) hf2,
          hsv.2.2.trans (hm1.df.trans hP.df), hM2⟩
    · have h := hc1.1
      dsimp only at h
      rw [err_test (E1 m st.data (Host.addrOf (k + 25)).toBitVec) _ hax] at h
      exact absurd h (by decide)

/-- **From the head**, the registry carried: `skip_scalars`, then `afterSkipLv`. -/
theorem turnALv {k : Nat} (hp : Placed code k) (hss : Spec (Labels.label ssL) SkipScalars.Pre SkipScalars.Post)
    (hsm : Spec (Labels.label smL) SpongeSample.Pre SpongeSample.Post) {m : MachineData} (hpre : Pre m) {t : Nat}
    {st : MachineState} (hH : H k m t st) (hlv : LvR m st.data.dmem) :
    Eventually stepX (fun st' => RetLv m st' ∨ (P25 k m t st' ∧ LvR m st'.data.dmem)) st := by
  have hP := hH.pt
  obtain ⟨hwf, hm⟩ := E1_ok hpre hP (Host.addrOf (k + 21)).toBitVec
  obtain ⟨hBn, hBn'⟩ := B_ok hpre hP.mem
  ok_split wH_ok with sdi ssi ssp scs sret sww srg
  refine walk_then hp wH hwf (by walk_ret) hH.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B m) 8) := by
    have h := hm1.sameOutside_range hwf sww (r := 0) (sz := 72) (lo := 0) (hi := 8) rfl (hBn'.mono (by decide))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hM1 := hP.mem.slot hpre hf1 (hm1.kept hwf)
  have hdi : reg st1.data .rdi = selfOf m := (reg_of hm1 sdi).trans hP.r13
  have hsi : reg st1.data .rsi = BitVec.ofNat 64 (c1Of m) := (reg_of hm1 ssi).trans hP.r12
  have hsp1 : rspOf st1.data = B m := (reg_of hm1 ssp).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _))
  have hdf1 : st1.data.df = false := hm1.df.trans (hP.df.trans hpre.stk.df)
  have hcs : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], reg st1.data q = reg st.data q :=
    fun q hq => reg_all hm1 scs hq
  refine call_leaf hpc1 hss (skipPre hpre hM1 hdi hsp1 hdf1) fun st2 hpc2 hsp2 hq => ?_
  obtain ⟨hok, hfail, hf2, hsv⟩ := skipStep hpre hM1 hdi hsi hsp1 hq
  have hw2 := words_call hpre (words_slot hpre hP.words hf1) hf2
  have hregs : reg st2.data .r12 = BitVec.ofNat 64 (c1Of m) ∧ reg st2.data .r13 = selfOf m ∧
      reg st2.data .r14 = vOf m ∧ rspOf st2.data = B m + BitVec.ofNat 64 8 ∧ st2.data.df = m.df :=
    ⟨(hsv.1 .r12 rfl).trans ((hcs .r12 (by simp)).trans hP.r12),
      (hsv.1 .r13 rfl).trans ((hcs .r13 (by simp)).trans hP.r13),
      (hsv.1 .r14 rfl).trans ((hcs .r14 (by simp)).trans hP.r14), by rw [hsp2, hsp1],
      hsv.2.2.trans (hm1.df.trans hP.df)⟩
  obtain ⟨r12, r13, r14, rsp, hdf⟩ := hregs
  refine afterSkipLv hp hsm hpre hpc2 hH.lt hH.ok ((hsv.1 .r15 rfl).trans ((hcs .r15 (by simp)).trans hH.r15)) ?_
    ((hlv.same (live_slot hpre hf1)).same (live_XC hpre hf2))
  by_cases hc : c1Of m ≤ lenN m - (runRS m t).off
  · obtain ⟨hax, hM⟩ := hok hc
    exact .inl ⟨hax, hc, r12, r13, r14, rsp, hw2, hdf, hM⟩
  · obtain ⟨hax, hM⟩ := hfail hc
    refine .inr ⟨hax, hc, r12, r13, r14, rsp, hw2, hdf, ?_⟩
    rw [run_fail hH.ok hc]
    exact hM

end

end X86.Pilot.ReplayScLv
