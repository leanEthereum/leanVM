module

public import NativeRustcVmX64.Ring.Target.Values

/-! Read back the live symbolic words after an actual callee writes its field results. -/
namespace NativeRustcVmX64.Ring.Target

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript LeafFrame
open NativeRustcVm.Transcript (off off_add off_off off_zero)
open NativeRustcVm (EWAt WordAt)
open NativeVm.Model

@[expose] public section

abbrev Writes (m0 : MachineData) (j : Nat) (q : BitVec 64) :=
  InRange (loc m0 (outputOffset j)) 24 q ∨ ∃ o, secondOutput j = some o ∧ InRange (loc m0 o) 24 q

structure CalleeResult (m0 : MachineData) (j C : Nat) (m m' : MachineData) : Prop where
  out : EWAt m'.dmem (loc m0 (outputOffset j)) (result m0 j)
  other : ∀ o, secondOutput j = some o → EWAt m'.dmem (loc m0 o) (result m0 j)
  same : SameOutside m.dmem m'.dmem (fun q ↦ Writes m0 j q ∨ StackWrites m C q)
  saved : Saved m m'

end

public section

variable [Labels] {m0 m m' d : MachineData} {j C : Nat} {ret : BitVec 64} {A : SState}

omit [Labels] in
lemma out_le (j : Nat) : outputOffset j + 24 ≤ 128 := by unfold outputOffset; cases op j <;> native_decide
omit [Labels] in
lemma other_le {o : Nat} (h : secondOutput j = some o) : o + 24 ≤ 128 := by
  cases h' : op j <;> simp [secondOutput, h'] at h
  all_goals subst o; native_decide

omit [Labels] in
lemma resultArea (h : RingTargetPre m0) (hc : F + C ≤ N) (hf : Ctx m0 0 m) :
    Area m0 (fun q ↦ Writes m0 j q ∨ StackWrites m C q) := by
  have ho : Area m0 (InRange (loc m0 (outputOffset j)) 24) := localAllow h ((out_le j).trans (by native_decide))
  have he (o : Nat) (ho : secondOutput j = some o) : Area m0 (InRange (loc m0 o) 24) :=
    localAllow h ((other_le ho).trans (by native_decide))
  have hStack := stackAllow h hc hf
  constructor
  · rintro q (hq | hq)
    · rcases hq with hq | ⟨o, hod, hq⟩
      · exact ho.own _ hq
      · exact (he o hod).own _ hq
    · exact hStack.own _ hq
  · rintro i hi hi' (hiR | hiR)
    · rcases hiR with hiR | ⟨o, hod, hiR⟩
      · exact ho.spared i hi hi' hiR
      · exact (he o hod).spared i hi hi' hiR
    · exact hStack.spared i hi hi' hiR

omit [Labels] in
lemma outputs_member {w : Write} (hw : w ∈ outputs j) :
    ∃ o, (o = outputOffset j ∨ secondOutput j = some o) ∧ w ∈ words o j := by
  rw [outputs, List.mem_append] at hw
  rcases hw with hw | hw
  · exact ⟨_, .inl rfl, hw⟩
  · rw [List.mem_flatMap] at hw
    obtain ⟨o, ho, hw⟩ := hw
    exact ⟨o, .inr (by simpa using ho), hw⟩

omit [Labels] in
lemma outputs_bounds {w : Write} (hw : w ∈ outputs j) : w.r = 0 ∧ w.n = 8 ∧ w.off % 8 = 0 := by
  obtain ⟨o, ho, hw⟩ := outputs_member hw
  have ha : o % 8 = 0 := by
    rcases ho with rfl | ho
    · unfold outputOffset
      cases op j <;> native_decide
    · cases h : op j <;> simp [secondOutput, h] at ho
      all_goals subst o; native_decide
  simp only [words, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl <;> exact ⟨rfl, rfl, by dsimp; omega⟩

lemma wordFresh {i : Nat} {w : Write} (hr : CalleeResult m0 j C m m') (hw : w ∈ outputs j)
    (hi : w.off ≤ i) (hj : i < w.off + w.n) :
    m'.dmem.get? (loc m0 i) = some (byteOf (w.v.eval (E m0 m' ret)) (i - w.off)) := by
  obtain ⟨o, ho, hw⟩ := outputs_member hw
  have hEW : EWAt m'.dmem (loc m0 o) (result m0 j) := by
    rcases ho with rfl | ho
    · exact hr.out
    · exact hr.other _ ho
  obtain ⟨w0, w1, w2⟩ := NativeRustcVm.Transcript.ewAt_iff.mp hEW
  simp only [words, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · rw [value_eval _ _ (by native_decide)]; exact wordByte w0 hi hj
  · rw [value_eval _ _ (by native_decide), off_off] at *; exact wordByte w1 hi hj
  · rw [value_eval _ _ (by native_decide), off_off] at *; exact wordByte w2 hi hj

omit [Labels] in
lemma words_subset {o : Nat} (ho : o = outputOffset j ∨ secondOutput j = some o) :
    ∀ w ∈ words o j, w ∈ outputs j := by
  intro w hw
  rw [outputs, List.mem_append]
  rcases ho with rfl | ho
  · exact .inl hw
  · right; simp only [ho, Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]; exact hw

omit [Labels] in
lemma output_misses {i o : Nat} (he : findWrite 0 i (outputs j) = none)
    (ho : o = outputOffset j ∨ secondOutput j = some o) : i < o ∨ o + 24 ≤ i := by
  let w (d k : Nat) : Write := ⟨0, o+d, 8, value j k⟩
  have h0 := notFound he (w 0 0) (words_subset ho _ (by simp [w, words]))
  have h1 := notFound he (w 8 1) (words_subset ho _ (by simp [w, words]))
  have h2 := notFound he (w 16 2) (words_subset ho _ (by simp [w, words]))
  dsimp [w] at h0 h1 h2
  omega

omit [Labels] in
private lemma priorLookup {i : Nat} (hi : 8 ≤ i) (hout : findWrite 0 i (outputs j) = none)
    (hal : ∀ w ∈ A.mem, w.n = 8 ∧ w.off % 8 = 0) :
    findWrite 0 i (A.mem.filter (prior j)) = findWrite 0 i A.mem := by
  apply findWrite_filter
  intro w hw hf hcover
  obtain ⟨hs, ha⟩ := hal _ hw
  have h8 : 8 ≤ w.off := by omega
  have hp : prior j w = true := by
    unfold prior
    simp only [h8, decide_true, Bool.true_and, List.all_eq_true, decide_eq_true_eq]
    intro u hu
    obtain ⟨hr, hn, hm⟩ := outputs_bounds hu
    have hmiss := notFound hout u hu
    omega
  rw [hp] at hf
  contradiction

/-- The caller starts the next block with stable registers and the exact words last written. -/
lemma nextMatch (h : RingTargetPre m0) (hc : F + C ≤ N) (hf : Ctx m0 0 m) (hf' : Ctx m0 8 m')
    (hm : Match (E m0 d ret) A m) (hr : CalleeResult m0 j C m m')
    (hmem : ∀ w ∈ A.mem, w.r = 0 ∧ w.off + w.n ≤ 128 ∧ (8 ≤ w.off → stableExpr w.v = true))
    (hal : ∀ w ∈ A.mem, w.n = 8 ∧ w.off % 8 = 0) {ra : BitVec 64} :
    Match (E m0 m' ra) (nextTemplate j A) m' := by
  refine template_match ?_ ?_
  · intro r s hs
    rw [show (init [1720] ((.rsp, .ptr 0 8) :: allRegs.map fun r ↦ (r, keptReg A r))).reg r = _ from template_reg A j r] at hs
    by_cases hsp : r = .rsp
    · subst r
      cases hs
      exact hf'.frame.rsp_eval
    · simp only [hsp, ite_false, keptReg] at hs
      by_cases hcs : calleeSaved r = true
      · cases hR : A.reg r with
        | none =>
          simp only [hcs, ite_true, hR, Option.filter_none, Option.getD_none, Option.some.injEq] at hs
          subst s; rfl
        | some u =>
          by_cases hP : stableExpr u = true
          · have he : s = u := by simpa [hcs, hR, Option.filter, hP] using hs.symm
            subst s
            exact (hr.saved.1 r hcs).trans ((hm.regs r u hR).trans (stable_eval u hP))
          · have he : s = .reg r := by simpa [hcs, hR, Option.filter, hP] using hs.symm
            subst s; rfl
      · have he : s = .reg r := by simpa [hcs] using hs.symm
        subst s; rfl
  · intro i hi s k he
    rw [findWrite_append] at he
    cases hout : findWrite 0 i (outputs j) with
    | some u =>
      rw [hout] at he
      have he : u = (s,k) := Option.some.inj he
      subst u
      obtain ⟨w, hw, _, h1, h2, rfl, rfl⟩ := foundWrite hout
      exact wordFresh hr hw h1 h2
    | none =>
      rw [hout] at he
      change findWrite 0 i (A.mem.filter (prior j)) = some (s,k) at he
      obtain ⟨w, hw, -, h1, h2, hwv, -⟩ := foundWrite he
      obtain ⟨hw, hp⟩ := List.mem_filter.mp hw
      have hw8 : 8 ≤ w.off := by
        unfold prior at hp
        exact of_decide_eq_true (Bool.and_eq_true_iff.mp hp).1
      have hi8 : 8 ≤ i := by omega
      have hstable : stableExpr s = true := hwv ▸ (hmem w hw).2.2 hw8
      rw [hr.same _ ?_, hm.mem 0 (fb m0) 1720 rfl i hi, memByte, ← priorLookup hi8 hout hal, he]
      · exact congrArg (fun v ↦ some (byteOf v k)) (stable_eval s hstable)
      · rintro ((hq | ⟨o, ho, hq⟩) | hq)
        · exact localNoByte h ((out_le j).trans (by native_decide)) hi (output_misses hout (.inl rfl)) hq
        · exact localNoByte h ((other_le ho).trans (by native_decide)) hi (output_misses hout (.inr ho)) hq
        · exact calleeNoByte h hc hf hi hq

end
end NativeRustcVmX64.Ring.Target
