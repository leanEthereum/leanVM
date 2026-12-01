module

public import X86.Pilot.SOCS55b
public import X86.Pilot.WitPSmp

/-!
# `stack_open::commit`: back from `sample_vec` (`S55`), the point and the run

The point at frame 40, a vector of `log_n` elements in a new block (`pt55`); the transcript's run (`run55`); nothing
pending after two samples (`n055`).
-/

namespace X86.Pilot.SOCS55

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.SOCModel
  X86.Pilot.SOCCuts X86.Pilot.SOCKit X86.Pilot.SOCBody X86.Pilot.SOCStep X86.Pilot.SOCFresh X86.Pilot.SOCT
  X86.Pilot.SOCCall X86.Pilot.StackOpenPs X86.Pilot.RustAllocKit X86.Cfg
open X86.Pilot.StackOpenDefs (at' PsBytes psOf vecE)
open X86.Pilot.StackOpenHead (MkBytes StBytes)

@[expose] public section

/-- A sample holds nothing. -/
theorem sample_ground (s : SampleVecModel.Fs) : (SampleVecModel.sample s).1.ground = none := by
  unfold SampleVecModel.sample
  split <;> rfl

/-- **Two samples on, nothing pending.** -/
theorem iter_pend (t : Nat) (s : SampleVecModel.Fs) : (SampleVecModel.iter (t + 2) s).pend = 0 := by
  show (SampleVecModel.sample (SampleVecModel.iter (t + 1) s)).1.pend = 0
  have hg : (SampleVecModel.iter (t + 1) s).ground = none := sample_ground _
  unfold SampleVecModel.sample
  rw [hg]

section
variable [XHostV] [AllocModel]

/-- A byte not data memory at a cut: not at the entry, or in the stream's block there. -/
theorem fo {K : Nat} {m : MachineData} {st : MachineState} (bd : Body K m st) {x : BitVec 64}
    (h : st.data.dmem.get? x = none) : m.dmem.get? x = none ∨ PsBlk m x := by
  by_cases hb : PsBlk m x
  · exact .inr hb
  · refine .inl ?_
    cases e : m.dmem.get? x with
    | none => rfl
    | some v =>
      have := bd.cf.kept x hb (by rw [e]; rfl)
      rw [h] at this
      exact absurd this (by decide)

/-- **The point**: a vector of `log_n` elements at frame 40, its block new since the entry. -/
theorem pt55 {K k : Nat} {m : MachineData} (hpre : Pre K m) {st : MachineState} (a55 : A55 K k m st)
    {d d' : MachineData} (c : C55 m st d) (hq : SVz.PostZ d d') :
    NewV m d'.dmem (at' (B m) 40) ∧ lenAt d'.dmem (at' (B m) 40) = lnOf m ∧
      ptrAt d'.dmem (at' (B m) 40) = SampleVec.blk d d' ∧
      (∀ i < 16 * lnOf m, d.dmem.get? (SampleVec.blk d d' + BitVec.ofNat 64 i) = none) ∧
      blkAt d'.dmem (at' (B m) 40) 16 = 16 * lnOf m := by
  have bd := a55.bd
  obtain ⟨⟨hw0, hw16, -, -, hn, -, -⟩, -⟩ := hq
  have ho : SampleVec.outOf d = at' (B m) 40 := c.rdi
  have hln : SampleVec.nOf d = lnOf m := by unfold SampleVec.nOf lnOf; rw [c.rdx]
  have l7 := hpre.ln7
  have l40 := hpre.ln40
  obtain ⟨b0, -, hF, -, hA⟩ := hn (by rw [hln]; omega)
  rw [hln] at hF hA
  rw [ho, c.rdx] at hw0 hw16
  have hcap : capAt d'.dmem (at' (B m) 40) = lnOf m := by unfold capAt lnOf; rw [hw0]
  have hlen : lenAt d'.dmem (at' (B m) 40) = lnOf m := by unfold lenAt lnOf; rw [hw16]
  have hptr : ptrAt d'.dmem (at' (B m) 40) = SampleVec.blk d d' := by unfold ptrAt SampleVec.blk; rw [ho]
  have hc0 : capAt d'.dmem (at' (B m) 40) ≠ 0 := by rw [hcap]; omega
  have hblk : blkAt d'.dmem (at' (B m) 40) 16 = 16 * lnOf m := by
    unfold blkAt; simp only [hc0, ite_false]; rw [hcap, Nat.mul_comm]
  obtain ⟨-, fN, -⟩ := frame_map hpre bd.cf
  have hM40 : Mapped d.dmem (at' (B m) 40) 24 := fun i hi =>
    c.cf.kept _ (stk_data hpre bd.cf (frame_stk hpre (o := 40) (n := 24) (by decide) (by decide) (inR hi)))
  have aF : Apart (at' (B m) 40) 24 (SampleVec.blk d d') (16 * lnOf m) :=
    apart_new hM40 (fN.shift (by decide) (by decide)) (by decide) (by omega) hF.2.1
  refine ⟨⟨⟨by rw [hlen, hcap]; exact Nat.le_refl _, by rw [hcap]; omega, fun _ => ?_⟩, ?_⟩, hlen, hptr, hF.2.1, hblk⟩
  · rw [hptr, hcap, Nat.mul_comm]
    exact ⟨b0, hA.1, hF.2.2.1, hF.1, hF.2.2.2, aF.symm⟩
  · rw [hptr, hblk]
    exact ⟨hF.1, fun i hi => fo bd (by
      cases e : st.data.dmem.get? (SampleVec.blk d d' + BitVec.ofNat 64 i) with
      | none => rfl
      | some v =>
        have := c.cf.kept _ (by rw [e]; rfl)
        rw [hF.2.1 i hi] at this
        exact absurd this (by decide)), hF.2.2.1, hF.2.2.2⟩

/-- **The run** to the point. -/
theorem run55 {K k : Nat} {m : MachineData} (hpre : Pre K m) (hK : 1128 ≤ K) {st : MachineState}
    (a55 : A55 K k m st) {d d' : MachineData} (c : C55 m st d) (hq : SVz.PostZ d d') :
    RunZ m (vecE d'.dmem (at' (B m) 40)) (psOf d'.dmem (psA m)) := by
  have bd := a55.bd
  have hs : SampleVec.sfOf d = psA m := c.rsi
  have ho : SampleVec.outOf d = at' (B m) 40 := c.rdi
  have hln : SampleVec.nOf d = lnOf m := by unfold SampleVec.nOf lnOf; rw [c.rdx]
  have hf : SameOutside st.data.dmem d'.dmem (fun q => InRange (B m + BitVec.ofNat 64 16) 8 q ∨ X55 d q) :=
    c.fr.trans (fr55 hq)
  have hd := psd55 hpre bd c
  have hS : (psOf d'.dmem (psA m)).stream = (psOf d.dmem (psA m)).stream := by
    rw [hd]; exact StackOpenHead.stream_congr fun q hq2 => hf q (st55 hpre hK a55 c hq2)
  have hM : (psOf d'.dmem (psA m)).merkle = (psOf d.dmem (psA m)).merkle := by
    rw [hd]
    exact StackOpenHead.merkle_congr fun q hq2 => hf q fun hx =>
      tx_mk hpre bd ((mk_congr bd.mkE q).mp hq2) (tx55 hpre hK a55 c hx).1
  have hr := WitPSmp.sampleVec_runs hs hq.1 hS hM
  have he := WitPSmp.sampleVec_elems hq.1
  rw [ho, hs, hln] at he
  rw [hd, hln, ← he] at hr
  obtain ⟨s1, h1, h2⟩ := a55.run
  exact ⟨s1, _, h1, h2, hr⟩

/-- **Nothing pending** after `sample_vec(log_n)`. -/
theorem n055 {K : Nat} {m : MachineData} (hpre : Pre K m) {st : MachineState} {d d' : MachineData}
    (c : C55 m st d) (hq : SVz.PostZ d d') : (psOf d'.dmem (psA m)).t.n = 0 := by
  have hfs := congrArg SampleVecModel.Fs.pend hq.1.2.2.1
  have hs : SampleVec.sfOf d = psA m := c.rsi
  have hln : SampleVec.nOf d = lnOf m := by unfold SampleVec.nOf lnOf; rw [c.rdx]
  have l7 := hpre.ln7
  rw [hs, hln, show lnOf m = lnOf m - 2 + 2 by omega, iter_pend] at hfs
  show (word d'.dmem (at' (psA m) 224)).toNat = 0
  have : word d'.dmem (at' (psA m) 224) = 0 := hfs
  rw [this]
  rfl

end

end

end X86.Pilot.SOCS55
