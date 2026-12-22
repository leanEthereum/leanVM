module

public import NativeRustcVmX64.Whir.SampleQueries.InnerA
public import NativeRustcVmX64.Whir.State
public import NativeRustcVmX64.Arrays.Common

namespace NativeRustcVmX64.Whir.SampleQueries

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Whir
open NativeRustcVmX64.Vm.SampleQueries
open NativeRustcVmX64.Transcript (Frame frameEnv)
open NativeRustcVm (BufWordsAt WordAt WordsAt)

@[expose] public section

abbrev output (m : MachineData) := reg m .rcx
abbrev itemOff (qs : List UInt64) := 8 * (qs.length + 1)
abbrev itemAddr (m : MachineData) (qs : List UInt64) := off (output m) (itemOff qs)

/-- The append advances its word index, byte offset, and next challenge shift. -/
def Pushed (m d : MachineData) (qs : List UInt64) (v : UInt64) (pc again : Int64)
    (st : MachineState) : Prop :=
  st.pc = (if reg d .r13 - 8#64 + (NativeRustcVm.wordOf d.dmem (off (samplerFrame m) 64)).toBitVec = 0#64
    then pc else again) ∧ Frame m 144 slots 8 st.data ∧
  BufWordsAt st.data.dmem (output m) queryCap (qs ++ [v]) ∧
  reg st.data .r13 = reg d .r13 - 8#64 ∧ reg st.data .r14 = reg d .r14 + 1#64 ∧
  reg st.data .rbp = reg d .rbp + reg d .r15 ∧
  (∀ r ∈ [Reg64.rbx, .r15, .r12], reg st.data r = reg d r) ∧
  SameOutside d.dmem st.data.dmem (fun q ↦ InRange (output m) 8 q ∨ InRange (itemAddr m qs) 8 q) ∧
  Kept d.dmem st.data.dmem

end

public section

variable [Host] {k : Nat} {m : MachineData}

private abbrev envOf (m d : MachineData) (qs : List UInt64) :=
  frameEnv m d 144 [(output m, 8), (itemAddr m qs, 8)]

omit [Host] in
private theorem index_le {qs : List UInt64} (h : qs.length < queryCap) : itemOff qs + 8 ≤ queryBufBytes := by
  unfold itemOff queryBufBytes
  omega

private theorem env_wf (hS : StackOk m sampleQueriesStack) {a : NativeRustcVm.Region} {d : MachineData}
    (hO : OutOk m (reg m .rdi) a (output m) queryBufBytes sampleQueriesStack)
    (hf : Frame m 144 slots 8 d) (qs : List UInt64) (hlt : qs.length < queryCap) :
    (envOf m d qs).WF := by
  have hle : 144 ≤ sampleQueriesStack := Nat.le_add_right _ _
  have hb := index_le hlt
  have hno : (output m).toNat + queryBufBytes ≤ 2 ^ 64 := hO.2.1
  have hidx : (itemAddr m qs).toNat = (output m).toNat + itemOff qs := toNat_off (by omega)
  have hfr := Transcript.apart_frame hO.2.2.2.2.1 hS.1 hle
  have hitem : (itemAddr m qs).toNat + 8 ≤ (output m).toNat + queryBufBytes := by omega
  have h8 : 8 ≤ itemOff qs := by unfold itemOff; omega
  have ho : (output m).toNat + 8 ≤ (output m).toNat + queryBufBytes := by omega
  refine Transcript.frame_wf ⟨Mapped.keeps (Transcript.frame_mapped hS hle) hf.kept,
    Transcript.frame_noWrap hS hle⟩ ?_ ?_
  · apply Transcript.rest2_ok _ _ hf.kept
    · exact ⟨fun i hi ↦ hO.1 i (by omega), ho.trans hno⟩
    · refine ⟨fun i hi ↦ ?_, hitem.trans hno⟩
      rw [show itemAddr m qs + BitVec.ofNat 64 i = off (output m) (itemOff qs + i) from off_off _ _ _]
      exact hO.1 _ (by omega)
  · apply Transcript.pairwise3
    · exact (NativeRustcVm.Apart.mono hfr le_rfl ho le_rfl le_rfl).symm
    · exact (NativeRustcVm.Apart.mono hfr (by omega) hitem le_rfl le_rfl).symm
    apply Or.inl
    change (output m).toNat + 8 ≤ (itemAddr m qs).toNat
    omega

private theorem match_push {d : MachineData} {qs : List UInt64} (hf : Frame m 144 slots 8 d)
    (hb : reg d .rbx = output m) (hi : reg d .r14 = BitVec.ofNat 64 (qs.length + 1)) :
    Match (envOf m d qs) pushS d := by
  refine match_ofMachine ⟨rfl, rfl, rfl, trivial⟩
    ⟨hf.rsp_eval, Transcript.known_ptr rfl hb, trivial⟩ trivial trivial ⟨?_, trivial⟩
  simp only [pushAddr, Sym.eval, BinOp.apply, low_W64, ext_W64, Transcript.ofInt_zero64, BitVec.add_zero]
  change output m + reg d .r14 * 8#64 = itemAddr m qs
  rw [hi, ← BitVec.ofNat_mul]
  congr 2
  unfold itemOff
  omega

private theorem push_same {d d' : MachineData} {qs : List UInt64} (hwf : (envOf m d qs).WF)
    (hm : Match (envOf m d qs) pushEnd d') :
    SameOutside d.dmem d'.dmem (fun q ↦ InRange (output m) 8 q ∨ InRange (itemAddr m qs) 8 q) := by
  have H := push_ok.2.2.2.1
  simp only [List.all_eq_true] at H
  intro q hq
  apply hm.get?_mem0 hwf
  intro hwr
  obtain ⟨z, hz, b, sz, hb, j, hj, hj', rfl⟩ := Transcript.written_off hwf hwr
  have hz' := H z hz
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hz'
  obtain ⟨hr | hr, hl⟩ := hz'
  · rw [hr] at hb
    cases hb
    exact hq (.inl (inRange_off_self (by omega) (by native_decide)))
  · rw [hr] at hb
    cases hb
    exact hq (.inr (inRange_off_self (by omega) (by native_decide)))

private theorem push_buf {d d' : MachineData} {qs : List UInt64} (hlt : qs.length < queryCap)
    (hnw : NativeRustcVm.NoWrap (output m) queryBufBytes)
    (hb : BufWordsAt d.dmem (output m) queryCap qs) (v : UInt64)
    (hm : Match (envOf m d qs) pushEnd d') (hwf : (envOf m d qs).WF)
    (hv : reg d .rax = v.toBitVec) (hi : reg d .r14 = BitVec.ofNat 64 (qs.length + 1)) :
    BufWordsAt d'.dmem (output m) queryCap (qs ++ [v]) := by
  have hlen := Transcript.wordAt_write hm (r := 1) (o := 0) rfl (by native_decide) (wrote_spec push_ok.2.2.1)
  have hnew := Transcript.wordAt_write hm (r := 2) (o := 0) rfl (by native_decide) (wrote_spec push_ok.2.1)
  have hlen' : WordAt d'.dmem (output m) (qs.length + 1).toUInt64 := by
    change WordAt d'.dmem (off (output m) 0) (UInt64.ofBitVec (reg d .r14)) at hlen
    rwa [off_zero, hi] at hlen
  have hnew' : WordAt d'.dmem (itemAddr m qs) v := by
    change WordAt d'.dmem (off (itemAddr m qs) 0) (UInt64.ofBitVec (reg d .rax)) at hnew
    rwa [off_zero, hv, UInt64.ofBitVec_toBitVec] at hnew
  refine ⟨by simpa using Nat.succ_le_of_lt hlt, by simpa using hlen', ?_⟩
  change WordsAt d'.dmem (off (output m) 8) (qs ++ [v])
  rw [NativeRustcVm.wordsAt_append_iff, NativeRustcVm.wordsAt_singleton_iff]
  refine ⟨?_, ?_⟩
  · refine NativeRustcVm.BytesAt.of_sameOutside hb.2.2 (push_same hwf hm) fun i hi hq ↦ ?_
    rw [NativeRustcVm.length_wordsBytes] at hi
    have hbnd := index_le hlt
    have hlimit : (output m).toNat + queryBufBytes ≤ 2 ^ 64 := hnw
    have he : (off (output m) (8 + i)).toNat = (output m).toNat + (8 + i) := toNat_off (by unfold itemOff at hbnd; omega)
    rw [show output m + 8#64 + BitVec.ofNat 64 i = off (output m) (8 + i) from off_off _ _ _] at hq
    rcases hq with hq | hq
    · rw [Sym.inRange_iff (by unfold itemOff at hbnd; omega), he] at hq
      omega
    · have ht : (itemAddr m qs).toNat = (output m).toNat + itemOff qs := toNat_off (by omega)
      rw [Sym.inRange_iff (by rw [ht]; omega), he, ht] at hq
      unfold itemOff at hq
      omega
  · rw [NativeRustcVm.Transcript.off_add, show 8 + 8 * qs.length = itemOff qs by unfold itemOff; omega]
    exact hnew'

/-- One complete native append after `query_bits`, with its exact loop exit. -/
theorem pushQuery (hp : Placed code k) {a : NativeRustcVm.Region}
    (hS : StackOk m sampleQueriesStack)
    (hO : OutOk m (reg m .rdi) a (output m) queryBufBytes sampleQueriesStack)
    {st : MachineState} {qs : List UInt64} (v : UInt64) (hlt : qs.length < queryCap)
    (hf : Frame m 144 slots 8 st.data) (hb : reg st.data .rbx = output m)
    (hi : reg st.data .r14 = BitVec.ofNat 64 (qs.length + 1))
    (hbuf : BufWordsAt st.data.dmem (output m) queryCap qs) (hv : reg st.data .rax = v.toBitVec)
    (hpc : st.pc = Host.addrOf (k + b11Offset)) :
    Eventually (step1 Host.exe) (Pushed m st.data qs v (Host.addrOf (k + b12Offset))
      (Labels.label label_7)) st := by
  have hwf := env_wf hS hO hf qs hlt
  refine exec_at (Transcript.infix_of b11_in_code (by native_decide) hp) run_b11 hwf
    (by intro l hh; cases hh) hpc (match_push hf hb hi) fun st' hm pc ↦ .done _ ?_
  have hm' : Match (envOf m st.data qs) pushEnd st'.data := by
    unfold pushEnd
    rwa [after_eq run_b11]
  obtain ⟨hmok, _, _, _, h13, hbp, h14, h15⟩ := push_ok
  refine ⟨?_, Frame.of_block hf hwf hm' hmok (by native_decide), push_buf hlt hO.2.1 hbuf v hm' hwf hv hi,
    ?_, ?_, ?_, ?_, push_same hwf hm', hm'.kept hwf⟩
  · simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64] at pc
    have hload := Arrays.load8_eq (envOf m st.data qs) 0 64
    change (envOf m st.data qs).load 0 64 8 = _ at hload
    rw [hload] at pc
    have hnext : k + b11Offset + b11.length = k + b12Offset := by rw [Nat.add_assoc, b11_next]
    rw [hnext] at pc
    have he : (18446744073709551608#64 + reg st.data .r13) = reg st.data .r13 - 8#64 := by
      rw [BitVec.sub_eq_add_neg, BitVec.add_comm]; rfl
    simpa [he, BitVec.add_comm] using pc
  · have he : reg st'.data .r13 = 18446744073709551608#64 + reg st.data .r13 := hm'.regs _ _ h13
    rw [he, BitVec.sub_eq_add_neg, BitVec.add_comm]; rfl
  · exact hm'.regs _ _ h14
  · have he : reg st'.data .rbp = reg st.data .r15 + reg st.data .rbp := hm'.regs _ _ hbp
    rw [he, BitVec.add_comm]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (hm'.regs _ (.ptr 1 0) (by native_decide)).trans ((Transcript.eval_ptr rfl).trans hb.symm)
    · exact hm'.regs _ _ h15
    · exact hm'.regs _ (.reg .r12) (by native_decide)

end

end NativeRustcVmX64.Whir.SampleQueries
