module

public import ProverX64V3Clmul.Ntt.Fill.RowStep

/-!
# `Stage::fill`: the loops to the return

`loop_pad`, `loop_unpad`: from a loop's head at row `i`, the machine reaches `.LStageFill_45` with
every row written (`Done`), a row at a time (`row_step`, `rowU_step`, by `Sym.loop`).
`epilogue`: from there the epilogue (`b50`) pops the pushed registers and returns, meeting
`FillPost`.
-/

namespace ProverX64V3Clmul.Ntt.Fill

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Calib ProverX64V3Clmul.Ntt.StageFill

namespace Run

variable {R : Run}

public section

variable [Host] {k : Nat} (hp : Placed code k) (h : R.Pre)
include hp h

/-- **The loop with padding**, from row `i`. -/
theorem loop_pad (h1 : 1 ≤ R.p) {i : Nat} (hi : i < R.rows) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b12Offset)) (hd : R.Head i st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + b50Offset) ∧ R.Done st'.data) st :=
  Sym.loop (fun n s ↦ ∃ i, n = R.rows - i ∧ i < R.rows ∧ s.pc = Host.addrOf (k + b12Offset) ∧ R.Head i s.data)
    (fun _ s ⟨i, hn, hi, hpc, hd⟩ ↦ (row_step hp h h1 hi hpc hd).mono fun s' hs' ↦ by
      rcases hs' with ⟨hpc', hi', hd'⟩ | hdone
      · exact .inr ⟨_, by omega, i + 1, rfl, hi', hpc', hd'⟩
      · exact .inl hdone)
    ⟨i, rfl, hi, hpc, hd⟩

/-- **The loop without padding**, from row `i`. -/
theorem loop_unpad (hp0 : R.p = 0) {i : Nat} (hi : i < R.rows) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b49Offset)) (hd : R.HeadU i st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + b50Offset) ∧ R.Done st'.data) st :=
  Sym.loop (fun n s ↦ ∃ i, n = R.rows - i ∧ i < R.rows ∧ s.pc = Host.addrOf (k + b49Offset) ∧ R.HeadU i s.data)
    (fun _ s ⟨i, hn, hi, hpc, hd⟩ ↦ (rowU_step hp h hp0 hi hpc hd).mono fun s' hs' ↦ by
      rcases hs' with ⟨hpc', hi', hd'⟩ | hdone
      · exact .inr ⟨_, by omega, i + 1, rfl, hi', hpc', hd'⟩
      · exact .inl hdone)
    ⟨i, rfl, hi, hpc, hd⟩

/-- **The epilogue**: from `.LStageFill_45` with the rows written, the return meets `FillPost`. -/
theorem epilogue {st : MachineState} (hpc : st.pc = Host.addrOf (k + b50Offset)) (hd : R.Done st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf R.m0 ∧ rspOf st'.data = rspOf R.m0 + 8#64 ∧
      FillPost R.st R.msg R.m0 st'.data) st := by
  let env := frameEnv R.m0 st.data fillStack []
  have hF := frame_noWrap' h
  obtain ⟨hFs, -, -⟩ := pairwise_pre h
  have hwf : env.WF := Env.wf_of ⟨⟨fun t ht ↦ hd.mem.kept _ (h.1.2.2 t ht), hF⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hb0 : env.base 0 = R.F := rfl
  have hm : Match env endS st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨by
      show reg st.data .rsp = env.base 0 + BitVec.ofInt 64 0
      rw [hb0, hd.rsp, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero], trivial⟩ trivial trivial trivial
  refine exec_at (b50_in_code.trans hp.1 (List.cons_ne_nil _ _)) epi.run hwf
    (fun l hl ↦ by rw [epi_exit] at hl; cases hl) hpc hm fun st2 hm2 hpc2 ↦ .done _ ?_
  have hdm : st2.data.dmem = st.data.dmem := hm2.dmem_eq hwf epi_mem
  have hsame : ∀ j < 8, st.data.dmem.get? (rspOf R.m0 + BitVec.ofNat 64 j) =
      R.m0.dmem.get? (rspOf R.m0 + BitVec.ofNat 64 j) := fun j hj ↦ by
    rw [← frame_add (m0 := R.m0) fillStack j, show stackBelow R.m0 fillStack = R.F from rfl]
    have hto : (R.F + BitVec.ofNat 64 (fillStack + j)).toNat = R.F.toNat + (fillStack + j) :=
      toNat_add_ofNat _ _ (by omega)
    unfold Apart at hFs
    exact hd.mem.same _ (notIn_of h (by omega) (by omega))
  have hpush : ∀ q ∈ pushedSlots, ∀ v, epi.out.reg q.2 = some (.load 0 q.1 8) → v = q.2 →
      reg st2.data v = reg R.m0 v := by
    intro q hq v hv hvq
    subst hvq
    rw [show reg st2.data q.2 = _ from hm2.regs q.2 _ hv]
    exact KeccakF.load_of_wordAt (hd.mem.pushed q hq)
  obtain ⟨hrbx, hr12, hr13, hr14, hr15, hrbp⟩ := epi_regs
  rw [epi_exit] at hpc2
  refine ⟨?_, ?_, ⟨fun i hi j hj ↦ ?_, ?_, ⟨fun r hr ↦ ?_, ?_⟩, hm2.df.trans hd.df⟩⟩
  · rw [show st2.pc = _ from hpc2]
    exact load_ret h.1 hsame
  · exact (hm2.regs .rsp _ epi_rsp).trans (frame_rsp fillStack 8)
  · rw [hdm]
    exact hd.mem.rows i hi j hj
  · rw [hdm]
    exact hd.mem.same
  · cases r <;> simp only [calleeSaved, Bool.false_eq_true] at hr
    · exact hpush (136, .rbx) (by simp [pushedSlots]) _ hrbx rfl
    · exact hpush (176, .rbp) (by simp [pushedSlots]) _ hrbp rfl
    · exact hpush (144, .r12) (by simp [pushedSlots]) _ hr12 rfl
    · exact hpush (152, .r13) (by simp [pushedSlots]) _ hr13 rfl
    · exact hpush (160, .r14) (by simp [pushedSlots]) _ hr14 rfl
    · exact hpush (168, .r15) (by simp [pushedSlots]) _ hr15 rfl
  · rw [hdm]
    exact hd.mem.kept

end

end Run

end ProverX64V3Clmul.Ntt.Fill
