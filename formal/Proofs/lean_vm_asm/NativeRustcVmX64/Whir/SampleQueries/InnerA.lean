module

public import NativeRustcVmX64.Whir.SampleQueries.Exec
public import NativeRustcVmX64.Whir.QueryBits
public import NativeRustcVmX64.Whir.TFrame
public import NativeRustcVm.Arrays.ReadLemmas
public meta import NativeRustcVmX64.Whir.SampleQueries.Exec

namespace NativeRustcVmX64.Whir.SampleQueries

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Whir
open NativeRustcVmX64.Vm.SampleQueries
open NativeRustcVmX64.Transcript (Frame frameEnv)

@[expose] public section

abbrev samplerFrame (m : MachineData) := stackBelow m 144
abbrev challengeSlot (m : MachineData) := off (samplerFrame m) 72

/-- `b10` calls `query_bits` with the cubic challenge at the frame's slot and
passes the shift and depth in RSI and RDX. The call changes none of its bytes. -/
def QueryReturn (m d : MachineData) (x : EW) (next : Int64) (st : MachineState) : Prop :=
  st.pc = next ∧ Frame m 144 slots 8 st.data ∧
    reg st.data .rax = (queryBits x (reg d .rbp).toNat (reg d .r15).toNat).toBitVec ∧
    (∀ r, calleeSaved r = true → reg st.data r = reg d r) ∧
    SameOutside d.dmem st.data.dmem (InRange (samplerFrame m) 8) ∧ Kept d.dmem st.data.dmem

end

public section

variable [Host] {k : Nat} {m : MachineData}

/-- One complete query call inside the sampler, including its return-address push. -/
theorem queryCall (hp : Placed code k)
    (hqb : Spec (Labels.label NativeRustcVmX64.Vm.QueryBits.entryLabel) QueryBitsPre QueryBitsPost)
    (hS : StackOk m sampleQueriesStack) {st : MachineState} {x : EW}
    (hf : Frame m 144 slots 8 st.data)
    (hx : NativeRustcVm.EWAt st.data.dmem (challengeSlot m) x)
    (hpc : st.pc = Host.addrOf (k + b10Offset)) :
    Eventually (step1 Host.exe) (QueryReturn m st.data x (Host.addrOf (k + b11Offset))) st := by
  have hle : 144 ≤ sampleQueriesStack := Nat.le_add_right _ _
  have hfnw : (samplerFrame m).toNat + 152 ≤ 2 ^ 64 := Transcript.frame_noWrap hS hle
  let r := (Host.addrOf (k + b10Offset + b10.length)).toBitVec
  let env := frameEnv m st.data 144 [] (ret := r)
  have hwf : env.WF := Transcript.frame_wf
    ⟨Mapped.keeps (Transcript.frame_mapped hS hle) hf.kept, hfnw⟩ (by simp) (List.pairwise_singleton _ _)
  have hm : Match env midS st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hf.rsp_eval, trivial⟩ trivial trivial trivial
  refine exec_at (Transcript.infix_of b10_in_code (by native_decide) hp) run_b10 hwf (fun _ _ ↦ rfl)
    hpc hm fun st1 hm1 pc1 ↦ ?_
  rw [← after_eq run_b10] at hm1
  obtain ⟨hb, hw, hdi, hsi, hdx⟩ := query_ok
  have hf1 : Frame m 144 slots 0 st1.data := Frame.of_block hf hwf hm1 hb (by native_decide)
  have hsp : rspOf st1.data = samplerFrame m := hf1.sp.trans (off_zero _)
  have hs : SameOutside st.data.dmem st1.data.dmem (InRange (samplerFrame m) 8) :=
    Transcript.sameOutside_low hwf hm1 (r := 0) rfl (by native_decide) (wr0_spec hw)
  have hloc : (challengeSlot m).toNat = (samplerFrame m).toNat + 72 := toNat_off (by omega)
  have hc : NativeRustcVm.EWAt st1.data.dmem (challengeSlot m) x := by
    apply NativeRustcVm.BytesAt.of_sameOutside hx hs
    intro j hj hq
    have hj' : j < 24 := by rwa [NativeRustcVm.length_ewBytes] at hj
    rw [show challengeSlot m + BitVec.ofNat 64 j = off (samplerFrame m) (72 + j) from off_off _ _ _,
      Sym.inRange_iff (by omega), toNat_off (by omega)] at hq
    omega
  have hda : reg st1.data .rdi = challengeSlot m := hm1.regs .rdi _ hdi
  have hpre : QueryBitsPre st1.data := by
    rw [show QueryBitsPre st1.data = (StackOk st1.data 0 ∧ Mapped st1.data.dmem (reg st1.data .rdi) 24 ∧
      NoWrap (reg st1.data .rdi) 24 ∧ Apart (rspOf st1.data) 8 (reg st1.data .rdi) 24) from rfl, hda]
    refine ⟨Transcript.stackOk_callee hS hf1.kept hsp (by simpa using hle),
      NativeRustcVm.BytesAt.mapped hc, ?_, ?_⟩
    · show (challengeSlot m).toNat + 24 ≤ 2 ^ 64
      rw [hloc]
      omega
    · exact .inl (by rw [hsp, hloc]; omega)
  refine call_then (env := env) pc1 hqb hpre fun st2 hp2 hsp2 ⟨hv, hd, hsv⟩ ↦ .done _ ?_
  have hf2 := Frame.call hf1 hsv hsp2 (R := fun _ ↦ False) (fun q _ ↦ by rw [hd])
    (fun _ h ↦ False.elim h) hfnw (by native_decide)
  refine ⟨hp2.trans (by rw [Nat.add_assoc, b10_next]), hf2, ?_, ?_,
    by rw [hd]; exact hs, by rw [hd]; exact hm1.kept hwf⟩
  · have hs' : reg st1.data .rsi = reg st.data .rbp := hm1.regs .rsi _ hsi
    have hd' : reg st1.data .rdx = reg st.data .r15 := hm1.regs .rdx _ hdx
    rw [hv, hda, NativeRustcVm.ewOf_of_ewAt hc, hs', hd']
  · intro r hr
    exact (hsv.1 r hr).trans ((Match.saved (S₀ := midS) hm hm1 hwf rfl (by native_decide)).1 r hr)

end

end NativeRustcVmX64.Whir.SampleQueries
