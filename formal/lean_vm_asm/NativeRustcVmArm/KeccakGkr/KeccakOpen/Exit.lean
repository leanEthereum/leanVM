module

public import NativeRustcVmArm.KeccakGkr.KeccakOpen.Defs

namespace NativeRustcVmArm.KeccakGkr.KeccakOpen

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Arrays
open NativeRustcVmArm.Vm.KeccakOpen
open NativeRustcVm (Region)
open NativeRustcVm.Transcript (TStateAt)
open NativeRustcVm.KeccakGkr (KeccakOutAt)

public section

variable [Host] {k : Nat} {a : Region} {s : TState} {inst iw : Array EW} {first claim : KeccakClaimW}
  {m0 : MachineData}

/-- The placed label at the head of a symbolic block. -/
theorem label_at (hp : Placed code k) {b : List Directive} {j : Nat} (hb : b.IsInfixAt code j)
    {l : Label} (h0 : b[0]? = some (.label l)) : Labels.label l = Host.addrOf (k + j) := by
  refine hp.label ?_
  obtain ⟨t, ht⟩ := hb
  have : (code.drop j)[0]? = some (.label l) := by
    rw [← ht, List.getElem?_append_left (List.getElem?_eq_some_iff.mp h0).1]
    exact h0
  rwa [List.getElem?_drop, Nat.add_zero] at this

/-- The epilogue keeps the result in X0 and restores the entry's frame. -/
theorem return_run (hp : Placed code k) (h : KeccakOpenPre a s inst first claim iw m0)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b21Offset)) (hb : Body m0 st.data)
    (hret : st.data.regs.X0 = okWord (runOpen s inst first claim iw m0).isSome)
    (hsuccess : ∀ p sl t, runOpen s inst first claim iw m0 = some ((p, sl), t) →
      TStateAt st.data.dmem (tA m0) a t ∧ KeccakOutAt st.data.dmem (oA m0) p sl) :
    Eventually (step1 Host.exe) (fun z ↦ z.pc = retOf m0 ∧
      KeccakOpenPost a s inst first claim iw m0 z.data) st := by
  obtain ⟨hm, hn, _⟩ := frame_ok h.1 frame_le
  have hwf := wf_one (Mapped.kept' hm hb.kept) hn
  have hmatch : Match (Env.ofMachine st.data [(fbA m0, 272)]) epiS st.data :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned h.1 frame_le rfl, trivial⟩
      (by rw [hb.sp]; simp [Sym.eval]) trivial trivial trivial trivial
  refine exec_at (b21_in_code.trans hp.1 (by simp [b21])) e21 hwf hpc hmatch fun z hz hpcz ↦ ?_
  obtain ⟨hsaved, hx30, hdm⟩ := hb.saved hz hwf
    (List.mem_map.mpr ⟨(184, .X30), by simp [slots], rfl⟩) (by decide +kernel) rfl
  have hx0 : z.data.regs.X0 = st.data.regs.X0 := UInt64.toBitVec_inj.mp (hz.regs .X0 _ rfl)
  refine .done _ ⟨?_, hx0.trans hret, ?_, ?_, hsaved⟩
  · simp only [PcOk] at hpcz
    rw [hpcz]
    simp only [retOf, hx30]
  · rw [hdm]
    exact hsuccess
  · intro q hq
    rw [hdm]
    exact hb.same q hq

/-- The common rejecting branch sets W0 to zero before the epilogue. -/
theorem reject (hp : Placed code k) (h : KeccakOpenPre a s inst first claim iw m0)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b20Offset)) (hb : Body m0 st.data)
    (hnone : runOpen s inst first claim iw m0 = none) :
    Eventually (step1 Host.exe) (fun z ↦ z.pc = retOf m0 ∧
      KeccakOpenPost a s inst first claim iw m0 z.data) st := by
  refine exec_at (b20_in_code.trans hp.1 (by simp [b20])) e20 (Env.wf_nil _) hpc
    (match_nil _) fun z hz hpcz ↦ ?_
  have hb' := hb.of_block (match_nil _) hz (Env.wf_nil _) rfl all_slots (by decide)
  refine return_run hp h (hpcz.trans (by rw [Nat.add_assoc, b20_next])) hb' ?_ ?_
  · rw [hnone]
    exact UInt64.toBitVec_inj.mp (hz.regs .X0 _ rfl)
  · simp [hnone]

end

end NativeRustcVmArm.KeccakGkr.KeccakOpen
