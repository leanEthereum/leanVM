module

public import X86.Pilot.SOCS52b
public import X86.Pilot.SVzSpec
public import X86.Code.F.Sample_vec_3beaba58

/-!
# `stack_open::commit`: `sample_vec(log_n)` (`S55`), the walk and the precondition

Walk `w55`: `sample_vec(&mut low_point, ps, log_n)`, the vector's header at frame 40; the machine at the call (`C55`)
and `sample_vec`'s precondition there (`pre55`): its stacks below the call's RSP, the header in the frame, `ps`'s
state, the round constants from the image.
-/

namespace X86.Pilot.SOCS55

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.SOCModel
  X86.Pilot.SOCCuts X86.Pilot.SOCKit X86.Pilot.SOCBody X86.Pilot.SOCStep X86.Pilot.SOCFresh X86.Pilot.SOCT
  X86.Pilot.SOCCall X86.Pilot.StackOpenPs X86.Pilot.RustAllocKit X86.Cfg X86.Code.F.Stack_open_commit_c6308359
open X86.Pilot.StackOpenDefs (at' PsBytes psOf)
open X86.Pilot.KeccakF (rcL rcBytes tbl)

@[expose] public section

/-- `sample_vec`'s label. -/
def svL : Label := X86.Code.F.Sample_vec_3beaba58.sym

section
variable [XHostV] [AllocModel]

/-- The machine at `sample_vec`'s call. -/
structure C55 (m : MachineData) (st : MachineState) (d : MachineData) : Prop where
  rsp : rspOf d = B m + BitVec.ofNat 64 16
  rdi : reg d .rdi = B m + BitVec.ofNat 64 40
  rsi : reg d .rsi = psA m
  rdx : reg d .rdx = reg m .r8
  kr : ∀ r ∈ [Reg64.rax, .rbx, .rcx, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15], reg d r = reg st.data r
  rbp : reg d .rbp = B m + BitVec.ofNat 64 40
  cf : CallFrame st.data (B m) (ws m) d
  fr : SameOutside st.data.dmem d.dmem (InRange (B m + BitVec.ofNat 64 16) 8)
  lv : ∀ q, live d.dmem q = live st.data.dmem q

/-- `ps`'s 280 bytes at the call are the cut's. -/
theorem ps55c {K : Nat} {m : MachineData} (hpre : Pre K m) {st : MachineState} {d : MachineData}
    (c : C55 m st d) : ∀ q, InRange (psA m) 280 q → d.dmem.get? q = st.data.dmem.get? q :=
  fun q hq => c.fr q fun h => not_both hpre.psS hpre.psN (stk_ok hpre).2.1 hq
    (frame_stk hpre (by decide) (by decide) h)

/-- **`__rust_alloc`'s stack**, RSP at frame `o`. -/
theorem rstk_call {K fr o : Nat} {m d : MachineData} (hpre : Pre K m) (hsp : rspOf d = at' (B m) o) (ho : o ≤ 224)
    (hfr : fr + 32 ≤ K + o) (hd : ∀ q, InRange (Stack K m).1 (Stack K m).2 q → (d.dmem.get? q).isSome)
    (hdf : d.df = m.df) : RStk fr d := by
  obtain ⟨hB, hS1, hS2, h0, h8⟩ := geo hpre
  have e : (rspOf d).toNat = (rspOf m).toNat - 224 + o := by rw [hsp]; exact bN hpre ho
  have hW : (WR fr d).toNat = (rspOf m).toNat - 224 + o - (stack + 32 + fr) := by
    unfold WR; rw [toNat_below (by omega), e]
  obtain ⟨-, hn, hg⟩ := stackPart hpre (b := WR fr d) (n := stack + 40 + fr) (by rw [hW]; omega)
    (by rw [hW]; omega)
  exact ⟨by omega, fun i hi => hd _ (stack_in hpre (n := stack + 40 + fr) (by rw [hW]; omega) (by rw [hW]; omega)
    (inR hi)), hn, hg, hdf.trans hpre.stk.df⟩

/-- **`sample_vec`'s precondition at the call.** -/
theorem pre55 {K k : Nat} {m : MachineData} (hpre : Pre K m) (hK : 1128 ≤ K) {st : MachineState}
    (a55 : A55 K k m st) {d : MachineData} (c : C55 m st d) : SampleVec.Pre d := by
  obtain ⟨hB, hS1, hS2, h0, h8⟩ := geo hpre
  have bd := a55.bd
  have eB : ∀ o, o ≤ 224 → (B m + BitVec.ofNat 64 o).toNat = (rspOf m).toNat - 224 + o := fun o ho => bN hpre ho
  have hk : Kept st.data.dmem d.dmem := c.cf.kept
  have hs : SampleVec.sfOf d = psA m := c.rsi
  have ho : SampleVec.outOf d = B m + BitVec.ofNat 64 40 := c.rdi
  have hsd : ∀ q, InRange (Stack K m).1 (Stack K m).2 q → (d.dmem.get? q).isSome := fun q hq =>
    hk q (stk_data hpre bd.cf hq)
  have e16 : (rspOf d).toNat = (rspOf m).toNat - 224 + 16 := by rw [c.rsp]; exact eB 16 (by decide)
  have hT : (SampleVec.T d).toNat = (rspOf m).toNat - 224 + 16 - 384 := by
    unfold SampleVec.T; rw [toNat_below (by omega_only [e16, h0, hK]), e16]
  have hWR : (WR 80 d).toNat = (rspOf m).toNat - 224 + 16 - (stack + 112) := by
    unfold WR; rw [toNat_below (by omega_only [e16, h0, hK]), e16]
  have tS : ∀ q, InRange (SampleVec.T d) 392 q → InRange (Stack K m).1 (Stack K m).2 q := fun q h =>
    stack_in hpre (by rw [hT]; omega_only [h0, hK]) (by rw [hT]; omega_only [h0, hK]) h
  obtain ⟨-, tN, tG⟩ := stackPart hpre (b := SampleVec.T d) (n := 392) (by rw [hT]; omega_only [h0, hK])
    (by rw [hT]; omega_only [h0, hK])
  have oS : ∀ q, InRange (B m + BitVec.ofNat 64 40) 24 q → InRange (Stack K m).1 (Stack K m).2 q := fun q h =>
    stack_in hpre (by rw [eB 40 (by decide)]; omega) (by rw [eB 40 (by decide)]; omega) h
  obtain ⟨-, oN, oG⟩ := stackPart hpre (b := B m + BitVec.ofNat 64 40) (n := 24) (by rw [eB 40 (by decide)]; omega)
    (by rw [eB 40 (by decide)]; omega)
  have tw : ∀ i < 192, ¬InRange (B m + BitVec.ofNat 64 16) 8 (tbl rcL + BitVec.ofNat 64 i) := fun i hi h =>
    (img_tbl hpre SOCS48.rcIn (inR hi)).2 (.inl (frame_stk hpre (by decide) (by decide) h))
  have hln : SampleVec.nOf d = lnOf m := by unfold SampleVec.nOf lnOf; rw [c.rdx]
  have l40 := hpre.ln40
  refine ⟨rstk_call hpre c.rsp (by decide) (by omega) hsd (c.cf.df.trans bd.cf.df), by rw [hln]; omega,
    by omega_only [e16, h0, hK], fun i hi => hsd _ (tS _ (inR hi)), tN, tG, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, hpre.tabs.rcNw, ?_, ?_, ?_, hpre.tG.rc⟩
  · rw [ho]; exact fun i hi => hsd _ (oS _ (inR hi))
  · rw [ho]; exact oN
  · rw [ho]; unfold Apart; rw [hWR, eB 40 (by decide)]; omega
  · rw [ho]; unfold Apart; rw [hT, eB 40 (by decide)]; omega
  · rw [ho]; exact oG
  · rw [hs]; exact fun i hi => hk _ (ps_data hpre bd.cf (inR (by omega)))
  · rw [hs]; exact hpre.psN.mono (by decide)
  · rw [hs]
    exact (apart_part hpre hpre.psS (b := WR 80 d) (k := stack + 120) (by rw [hWR]; omega_only [h0, hK])
      (by rw [hWR]; omega_only [h0, hK])).mono (by decide) (Nat.le_refl _)
  · rw [hs]
    exact (apart_part hpre hpre.psS (b := SampleVec.T d) (k := 392) (by rw [hT]; omega_only [h0, hK])
      (by rw [hT]; omega_only [h0, hK])).mono (by decide) (Nat.le_refl _)
  · rw [hs]; exact hpre.psG.mono (by decide) (Nat.le_refl _)
  · rw [hs, ho]
    exact (apart_part hpre hpre.psS (b := B m + BitVec.ofNat 64 40) (k := 24) (by rw [eB 40 (by decide)]; omega)
      (by rw [eB 40 (by decide)]; omega)).mono (by decide) (Nat.le_refl _)
  · obtain ⟨h1, -, -⟩ := ImageFacts.keccakF_tables bd.img
    exact h1.of_sameOutside c.fr fun i hi => tw i (by rwa [KeccakF.rcBytes_length] at hi)
  · exact apart_part hpre hpre.tS.rc (b := WR 80 d) (k := stack + 120) (by rw [hWR]; omega_only [h0, hK])
      (by rw [hWR]; omega_only [h0, hK])
  · exact apart_part hpre hpre.tS.rc (b := SampleVec.T d) (k := 392) (by rw [hT]; omega_only [h0, hK])
      (by rw [hT]; omega_only [h0, hK])
  · rw [hs]
    exact apart_of_out hpre.tabs.rcNw (by decide) (by decide) fun i hi h =>
      (img_tbl hpre SOCS48.rcIn h).2 (.inr (.inr (.inr (.inl (inR (by omega))))))

end

end

end X86.Pilot.SOCS55
