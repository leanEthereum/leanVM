module

public import NativeRustcVmX64.Ring.Weight.Basic
public meta import NativeRustcVmX64.Ring.Weight.Basic

namespace NativeRustcVmX64.Ring.Weight

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript
open NativeRustcVmX64.Arrays hiding after after_eq
open NativeRustcVmX64.Vm.RingWeight NativeVm.Model NativeRustcVm.Ring
open NativeRustcVm (EWAt WordAt)
open NativeRustcVm.Transcript (OptEWAt off off_add off_zero)

public section

set_option linter.concreteInstances false

variable [Host] {m : MachineData} {k : Nat}

omit [Host] in
private theorem exitFacts :
    EpiOk F slots (after b26 exitS) = true ∧
    (∀ w ∈ (after b26 exitS).mem, w.r = 1 ∧ w.off + w.n ≤ 32) ∧
    (∀ j < 8, findWrite 1 (0 + j) (after b26 exitS).mem = some (.lit 1, j)) ∧
    Stores (after b26 exitS) 1 8 (.reg .rsi) (.reg .rdx) (.reg .rcx) := by
  unfold Stores
  native_decide

/-- Write the discriminant and all three limbs, then restore the six saved registers. -/
theorem exitW (hp : Placed code k) (h : RingWeightPre m) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b26Offset)) (hc : Ctx m 8 st.data)
    (ho : localWord m st.data 128 (out m)) (ha : total st.data = T m 64) :
    Eventually (step1 Host.exe) (Goal m) st := by
  have hr := h.2.2.2.2.2.1.1
  have hof := h.2.2.2.2.2.1.2.1
  let env := E m st.data [(out m, 32)] 0
  have hwf : env.WF := wf h hc (fun e he ↦ by rw [List.mem_singleton] at he; subst e; exact hr)
    (List.pairwise_pair.mpr (apart_frame hof h.1.1 frameLe).symm)
  have hm : Match env exitS st.data := by
    refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hc.frame.rsp_eval, trivial⟩ trivial trivial ⟨?_, trivial⟩
    change env.load 0 128 8 = out m + BitVec.ofInt 64 0
    rw [wordLoad ho]; simp
  refine exec_at (placed hp b26_in_code) run_b26 hwf nofun hpc hm fun fin hm' hpc' ↦ ?_
  obtain ⟨hepi, hmem, htag, hval⟩ := exitFacts
  have hrest := hc.frame.epilogue hwf hm' (after_eq run_b26 ▸ hepi)
  have hw : SameOutside st.data.dmem fin.data.dmem (InRange (out m) 32) :=
    sameOutside_low hwf hm' (r := 1) rfl (by native_decide) (after_eq run_b26 ▸ hmem)
  have hd : WordAt fin.data.dmem (out m) 1 := by
    have v := wordAt_of_write (r := 1) (o := 0) (sz := 32) hm'
      (show env.regions[1]? = some (out m, 32) from rfl) (by native_decide)
      (after_eq run_b26 ▸ htag)
    rw [add_ofNat_zero] at v
    exact v
  have val := after_eq run_b26 ▸ hval
  have he := ewAt_of_writes (r := 1) (o := 8) (sz := 32) hm'
    (show env.regions[1]? = some (out m, 32) from rfl) (by native_decide)
    val.1 val.2.1 val.2.2
  change EWAt fin.data.dmem (off (out m) 8) (total st.data) at he
  simp only [PcOk] at hpc'
  refine .done _ ⟨hpc'.trans (hc.frame.load_ret h.1 frameLe), hrest.2, ?_, ?_, hrest.1⟩
  · have hT : ringWeight (rL m) (qL m) (cL m) = T m 64 := by rw [ringWeight_eq, cSize]
    show OptEWAt fin.data.dmem (out m) (some (ringWeight (rL m) (qL m) (cL m)))
    rw [hT, ← ha]
    exact ⟨hd, he⟩
  · intro p hp'
    rw [hw p (fun hq ↦ hp' (Or.inl hq))]
    exact hc.same p (fun hq ↦ hq.elim id fun ht ↦ hp' (Or.inr ht))

end
end NativeRustcVmX64.Ring.Weight
