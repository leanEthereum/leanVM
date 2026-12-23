module

public import NativeRustcVmX64.Whir.SampleQueries.Outer

namespace NativeRustcVmX64.Whir.SampleQueries

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Whir
open NativeRustcVmX64.Whir NativeRustcVmX64.Vm.SampleQueries
open NativeRustcVmX64.Transcript (Frame frameEnv)
open NativeRustcVm (BufWordsAt WordAt EWAt)

public section

variable [Host] {k : Nat} {m : MachineData} {a : NativeRustcVm.Region} {s0 : TState}

private theorem atQuery (hp : Placed code k) (h : SampleQueriesPre a s0 m)
    {st : MachineState} {j r i : Nat} {s : TState} {qs : List UInt64}
    (hh : Inner m a j r s qs i st.data) (hlt : i < nOf m r) (htot : qs.length + r = count m)
    (hpc : st.pc = Labels.label label_7) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + b10Offset) ∧
      Inner m a j r s qs i st'.data) st := by
  have hwf := (context h).wf0 (vars := fun _ ↦ 0) (ret := 0#64) hh.ch.body.fr.kept
  have pl := Transcript.infix_of b9_in_code (by native_decide) hp
  have hp0 : st.pc = Host.addrOf (k + b9Offset) := hpc.trans (hp.label label_7_at)
  refine exec_at pl run_b9 hwf (by intro l hl; cases hl) hp0 hh.ch.body.mid fun st' hm pc ↦ .done _ ?_
  rw [← after_eq run_b9] at hm
  have hcnt := count_le h
  have hn : nOf m r ≤ r := Nat.min_le_right ..
  have h8 : 8 * i + 8 * qs.length < 8 * queryCap := by omega
  have hne : reg st.data .r12 ≠ reg st.data .r13 := by
    rw [hh.limit, hh.negative]
    intro he
    have he' : u (8 * qs.length + 8 * i) = u (8 * queryCap) := by
      simp only [u, BitVec.ofNat_add]
      bv_omega
    have he'' := congrArg BitVec.toNat he'
    simp only [u, BitVec.toNat_ofNat] at he''
    rw [Nat.mod_eq_of_lt (by unfold queryCap at h8; omega), Nat.mod_eq_of_lt (by native_decide)] at he''
    omega
  change st'.pc = (if (reg st.data .r12 == reg st.data .r13) = true then
    Labels.label label_12 else Host.addrOf (k + b9Offset + b9.length)) at pc
  have hp' : st'.pc = Host.addrOf (k + b9Offset + b9.length) := by simpa [hne] using pc
  have hsame : SameOutside st.data.dmem st'.data.dmem (InRange (samplerFrame m) 0) :=
    Transcript.sameOutside_low hwf hm (r := 0) rfl (by native_decide) (wr0_spec (by native_decide))
  have hreg : ∀ r ∈ [Reg64.rbx, .r15, .r12, .r13, .r14, .rbp], reg st'.data r = reg st.data r :=
    fun r hr ↦ hm.regs r _ (kept_spec (by native_decide) hr)
  have hb : Body m st'.data := ⟨Frame.of_block hh.ch.body.fr hwf hm (by native_decide) slots_le,
    fun q hq ↦ (hsame q (fun hr ↦ hq (.inr ((context h).frame_stack
      (Transcript.inRange_mono hr (by native_decide)))))).trans (hh.ch.body.same q hq)⟩
  exact ⟨hp'.trans (by rw [Nat.add_assoc, b9_next]), ⟨hh.ch.frame h hb (by native_decide) hsame (hm.kept hwf)
    (hreg .rbx (by simp)) (hreg .r15 (by simp)),
    local_keep hsame hh.locN (fun _ hi ↦ low_miss h (by native_decide) (by native_decide) hi),
    local_keep hsame hh.locBytes (fun _ hi ↦ low_miss h (by native_decide) (by native_decide) hi),
    (hreg .r13 (by simp)).trans hh.negative, (hreg .r12 (by simp)).trans hh.limit,
    (hreg .rbp (by simp)).trans hh.shift, (hreg .r14 (by simp)).trans hh.index,
    buf_frame h (by native_decide) hsame hh.buf⟩⟩

private theorem push_range (h : SampleQueriesPre a s0 m) {qs : List UInt64} (hlt : qs.length < queryCap)
    {q : BitVec 64} (hq : InRange (output m) 8 q ∨ InRange (itemAddr m qs) 8 q) :
    InRange (output m) queryBufBytes q := by
  rcases hq with hq | hq
  · exact Transcript.inRange_mono hq (by native_decide)
  · apply Transcript.inRange_of_off (outOk h).2.1 _ hq
    unfold itemOff queryBufBytes
    omega

omit [Host] in
private theorem add_step (n : Nat) : u n + 1#64 = u (n + 1) := (BitVec.ofNat_add ..).symm
omit [Host] in
private theorem neg_step (n : Nat) : 0#64 - u (8 * n) - 8#64 = 0#64 - u (8 * (n + 1)) := by
  simp only [u, Nat.mul_add, BitVec.ofNat_add]
  bv_omega

/-- The guarded append loop consumes precisely the first `n` disjoint fields of a
192-bit challenge and leaves the inner loop only once its byte count reaches zero. -/
theorem innerLoop (hp : Placed code k) (h : SampleQueriesPre a s0 m)
    (hqb : Spec (Labels.label NativeRustcVmX64.Vm.QueryBits.entryLabel) QueryBitsPre QueryBitsPost)
    {st : MachineState} {j r i : Nat} {s : TState} {qs : List UInt64}
    (hh : Inner m a j r s qs i st.data) (hlt : i < nOf m r) (htot : qs.length + r = count m)
    (hpc : st.pc = Labels.label label_7) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + b12Offset) ∧
      Inner m a j r s qs (nOf m r) st'.data) st := by
  let n := nOf m r
  let xs := chunk (depth m) (sq s).1 n
  let pre := qs ++ xs.toList.take i
  have hn : n ≤ r := Nat.min_le_right .. 
  have hlt' : i < n := hlt
  have hlen : pre.length = qs.length + i := by simp [pre, xs, chunk_size, Nat.le_of_lt hlt']
  have hcap : pre.length < queryCap := by rw [hlen]; have := count_le h; omega
  have hmul : i * depth m ≤ 192 := by
    have hm := Nat.mul_le_mul_right (depth m) (show i ≤ per m from (Nat.le_of_lt hlt).trans (Nat.min_le_left ..))
    exact hm.trans (Nat.div_mul_le_self ..)
  let value := queryBits (sq s).1 (i * depth m) (depth m)
  refine (atQuery hp h hh hlt htot hpc).bind fun st0 ⟨hp0, hs0⟩ ↦ ?_
  refine (queryCall hp hqb (stack h) hs0.ch.body.fr hs0.ch.x hp0).bind fun st1 ⟨hp1, hf1, hv, hsv, hs1, hk1⟩ ↦ ?_
  have hval : reg st1.data .rax = value.toBitVec := by
    rw [hv, hs0.shift, hs0.ch.dep, show (u (i * depth m)).toNat = i * depth m by
      exact Nat.mod_eq_of_lt (by omega)]
  have hw1 : Body m st1.data := ⟨hf1, fun q hq ↦ (hs1 q (fun hr ↦
    hq (.inr ((context h).frame_stack (Transcript.inRange_mono hr (by native_decide)))))).trans (hs0.ch.body.same q hq)⟩
  have ch1 := hs0.ch.frame h hw1 (by decide : 8 ≤ 16) hs1 hk1 (hsv .rbx rfl) (hsv .r15 rfl)
  have hb1 := buf_frame h (by decide : 8 ≤ 152) hs1 hs0.buf
  have hidx : reg st1.data .r14 = u (pre.length + 1) := (hsv .r14 rfl).trans (by rw [hlen]; exact hs0.index)
  refine (pushQuery hp (stack h) (outOk h) value hcap hf1 ch1.out hidx hb1 hval hp1).bind
    fun st2 ⟨hp2, hf2, hb2, hn2, hi2, hs2, hr2, hso2, hk2⟩ ↦ ?_
  have hso : SameOutside st1.data.dmem st2.data.dmem (InRange (output m) queryBufBytes) :=
    SameOutside.mono hso2 fun _ ↦ push_range h hcap
  have hw2 : Body m st2.data := ⟨hf2, fun q hq ↦
    (hso q (fun hr ↦ hq (.inl (.inl hr)))).trans (hw1.same q hq)⟩
  have ch2 := ch1.output h hw2 hso hk2 (hr2 .rbx (by simp)) (hr2 .r15 (by simp))
  have hlowN := local_keep hs1 hs0.locN (fun _ hi ↦ low_miss h (by native_decide) (by native_decide) hi)
  have hlowB := local_keep hs1 hs0.locBytes (fun _ hi ↦ low_miss h (by native_decide) (by native_decide) hi)
  have hframe : ∀ {o : Nat}, o + 8 ≤ 152 → ∀ t < 8, ¬ InRange (output m) queryBufBytes (loc m (o + t)) :=
    fun {o} ho t ht hq ↦ (context h).ofr _ (.inl hq) (inRange_off_self (by omega) (by native_decide))
  have hnext : Inner m a j r s qs (i + 1) st2.data := by
    refine ⟨ch2, local_keep hso hlowN (hframe (by native_decide)), local_keep hso hlowB (hframe (by native_decide)),
      ?_, (hr2 .r12 (by simp)).trans ((hsv .r12 rfl).trans hs0.limit), ?_, ?_, ?_⟩
    · rw [hn2, hsv .r13 rfl, hs0.negative, neg_step]
    · rw [hs2, hsv .rbp rfl, hs0.shift, ch1.dep, Nat.add_mul, Nat.one_mul]
      have hd : u (depth m) = reg m .rsi := by simp [u, depth]
      rw [← hd]
      exact (BitVec.ofNat_add ..).symm
    · rw [hi2, hidx, add_step, hlen, show qs.length + i + 1 + 1 = qs.length + (i + 1) + 1 by omega]
    · simpa only [chunk_take_succ _ _ hlt, ← List.append_assoc] using hb2
  have hword := NativeRustcVm.wordOf_of_wordAt hlowB
  rw [hsv .r13 rfl, hs0.negative, neg_step, hword] at hp2
  change st2.pc = (if 0#64 - u (8 * (i + 1)) + u (8 * n) = 0#64 then
    Host.addrOf (k + b12Offset) else Labels.label label_7) at hp2
  by_cases he : i + 1 = n
  · rw [he] at hnext
    refine .done _ ⟨?_, hnext⟩
    rw [he] at hp2
    have hz : 0#64 - u (8 * n) + u (8 * n) = 0#64 := by bv_omega
    simpa only [hz, ite_true] using hp2
  · have hnle : n ≤ queryCap := by have := count_le h; have := Nat.min_le_right (per m) r; omega
    have hz : 0#64 - u (8 * (i + 1)) + u (8 * n) ≠ 0#64 := by
      intro hz
      have hEq : u (8 * n) = u (8 * (i + 1)) := by bv_omega
      have hEq' := congrArg BitVec.toNat hEq
      simp only [u, BitVec.toNat_ofNat] at hEq'
      rw [Nat.mod_eq_of_lt (by unfold queryCap at hnle; omega), Nat.mod_eq_of_lt (by unfold queryCap at hnle; omega)] at hEq'
      omega
    have hp' : st2.pc = Labels.label label_7 := by simpa only [hz, ite_false] using hp2
    exact innerLoop hp h hqb hnext (by omega) htot hp'
termination_by nOf m r - i

end

end NativeRustcVmX64.Whir.SampleQueries
