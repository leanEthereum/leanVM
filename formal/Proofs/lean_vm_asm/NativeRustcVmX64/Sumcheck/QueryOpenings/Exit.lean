module

public import NativeRustcVmX64.Sumcheck.QueryOpenings.Step

/-!
# `TState::query_openings`: the exits (x86-64)

`b32` restores the registers and returns: the postcondition, given what the memory holds
(`fin32`). `b7` (from the root's checks, the output at RDI) and `b31` (from the later checks, the
output's address in the frame) store `None`, for a model's rejection (`exit_b7'`, `exit_b31'`).
-/

namespace NativeRustcVmX64.Sumcheck.QueryOpenings

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.TStateQueryOpenings
open NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck NativeVm.Model NativeRustcVm.Transcript

@[expose] public section

/-- What the function ends in: the return, the postcondition. -/
abbrev Goal [Host] (a : NativeRustcVm.Region) (s : TState) (Q : Array UInt64) (m0 : MachineData)
    (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ QueryOpeningsPost a s Q m0 st.data

/-- The model's run. -/
abbrev run0 (s : TState) (Q : Array UInt64) (m0 : MachineData) : Option (RowsW × TState) :=
  (queryOpenings (iQ m0) Q).run s

end

public section

variable [Host] {a : NativeRustcVm.Region} {s : TState} {Q : Array UInt64} {m0 : MachineData}
  {k : Nat}

/-- **`b32`, the return**: the postcondition, from what the memory holds. -/
theorem fin32 (hp : Placed code k) (hpre : QueryOpeningsPre a s Q m0) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b32Offset)) (hf : QF m0 8 st.data)
    (ho : OptRowsAt st.data.dmem (outQ m0) a (mwQ m0) ((run0 s Q m0).map (·.1)))
    (hn : NextAt st.data.dmem (tQ m0) a (run0 s Q m0)) :
    Eventually (step1 Host.exe) (Goal a s Q m0) st := by
  have hwf := wfR hpre hf 0
  refine exec_at (infix_of b32_in_code (by simp [b32]) hp) exit_b32 hwf nofun hpc (match_regS hf 0)
    fun st' hm' hpc' ↦ .done _ ?_
  obtain ⟨hepi, hmem⟩ := ok_b32
  obtain ⟨hsv, hrsp⟩ := Frame.epilogue hf.frame hwf hm' hepi
  have hd : st'.data.dmem = st.data.dmem := hm'.dmem_eq hwf hmem
  simp only [PcOk, Sym.eval] at hpc'
  refine ⟨hpc'.trans (hf.frame.load_ret (pre_stack hpre) (by decide)), hrsp, ?_⟩
  unfold QueryOpeningsPost
  dsimp only
  rw [hd]
  exact ⟨ho, hn, hf.same, hsv⟩

/-- **`b7`**: `None` to the output at RDI, for a rejection. -/
theorem exit_b7' (hp : Placed code k) (hpre : QueryOpeningsPre a s Q m0) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b7Offset)) (hf : QF m0 8 st.data)
    (hrdi : reg st.data .rdi = outQ m0) (hr : run0 s Q m0 = none) :
    Eventually (step1 Host.exe) (Goal a s Q m0) st := by
  have L := lay hpre
  have hwf := wf1 hpre hf (n := 40) (pre_out hpre).1 L.nwO L.sO 0
  have hm : Match (envQ m0 st.data [(outQ m0, 40)] 0) out8S st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hf.frame.rsp_eval, known_ptr rfl hrdi, trivial⟩
      trivial trivial trivial
  refine stepM hp hpre b7_in_code (by simp [b7]) exit_b7 ok_b7.1 nofun hpc hf hwf hm
    (Or.inr fun q hq ↦ Or.inl hq) fun st' hf' hs _ hm' hpc' ↦ ?_
  have hw := wordAt_written hm' (r := 1) (o := 0) rfl (by omega) ok_b7.2.2 (w := 0) rfl
  rw [off_zero] at hw
  simp only [PcOk] at hpc'
  refine fin32 hp hpre (hpc'.trans (hp.label label_28_at)) hf' ?_ ?_ <;> rw [hr]
  · exact hw
  · exact fun _ _ h ↦ nomatch h

/-- **`b31`**: `None` to the output, its address in the frame, for a rejection. -/
theorem exit_b31' (hp : Placed code k) (hpre : QueryOpeningsPre a s Q m0) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b31Offset)) (hf : QF m0 8 st.data)
    (hout : FW m0 st.data 16 (UInt64.ofBitVec (outQ m0))) (hr : run0 s Q m0 = none) :
    Eventually (step1 Host.exe) (Goal a s Q m0) st := by
  have L := lay hpre
  have hwf := wf1 hpre hf (n := 40) (pre_out hpre).1 L.nwO L.sO 0
  have hal : (Sym.load 0 16 8).eval (envQ m0 st.data [(outQ m0, 40)] 0) =
      (envQ m0 st.data [(outQ m0, 40)] 0).base 1 + BitVec.ofInt 64 0 := by
    show (envQ m0 st.data [(outQ m0, 40)] 0).load 0 16 8 = outQ m0 + _
    rw [ofInt_zero64, BitVec.add_zero]
    exact load_ofMachine (r := 0) (o := 16) rfl hout
  have hm : Match (envQ m0 st.data [(outQ m0, 40)] 0) outS st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hf.frame.rsp_eval, trivial⟩ trivial trivial
      ⟨hal, trivial⟩
  refine stepM hp hpre b31_in_code (by simp [b31]) exit_b31 ok_b31.1 nofun hpc hf hwf hm
    (Or.inr fun q hq ↦ Or.inl hq) fun st' hf' hs _ hm' hpc' ↦ ?_
  have hw := wordAt_written hm' (r := 1) (o := 0) rfl (by omega) ok_b31.2.2 (w := 0) rfl
  rw [off_zero] at hw
  simp only [PcOk] at hpc'
  refine fin32 hp hpre (hpc'.trans (by rw [Nat.add_assoc, b31_next])) hf' ?_ ?_ <;> rw [hr]
  · exact hw
  · exact fun _ _ h ↦ nomatch h

end

end NativeRustcVmX64.Sumcheck.QueryOpenings
