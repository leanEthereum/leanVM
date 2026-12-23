module

public import NativeRustcVmX64.Program.Evaluate.Basic

/-!
# `evaluate`'s exits (x86-64)

`Goal`: what the contract asks of the state `evaluate` returns in. The epilogue `b14` from `t14`
with `out` holding the result returns (`exit14`); `b12` (from the checks of the point's length and
the words' count) and `b13` (from the loop) come to it after storing `none`, where the result is
`none` (`fail12`, `fail13`); `b11` after storing `some` total (`done11`).
-/

namespace NativeRustcVmX64.Program.Evaluate

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Ring NativeVm.Model
open NativeRustcVm.Program.Evaluate
open NativeRustcVmX64.Vm.ProgramEvaluate
open NativeRustcVmX64.Transcript (after wordAt_write)
open NativeRustcVm (wordOf WordAt EWAt)
open NativeRustcVm.Transcript (OptEWAt off)

@[expose] public section

/-- The result. -/
abbrev resE (m0 : MachineData) : Option EW :=
  (progOf m0 (reg m0 .rsi) (reg m0 .rdx)).evaluate (slice m0 (reg m0 .rcx) (reg m0 .r8))

/-- What the contract asks of the state `evaluate` returns in. -/
abbrev Goal [Host] (m0 : MachineData) : MachineState → Prop :=
  fun st ↦ st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ ProgramEvaluatePost m0 st.data

end

public section

variable {m0 : MachineData}

/-- `out`'s word `0` and element at `8` kept by a block that writes none of `out`. -/
theorem optEW_keep [Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    (hb : env.regions[1]? = some (oA m0, 32)) (hno : S.mem.all (fun w ↦ w.r != 1) = true)
    {x : Option EW} (h : OptEWAt env.mem0 (oA m0) x) : OptEWAt m.dmem (oA m0) x := by
  have k0 : ∀ {w : UInt64}, WordAt env.mem0 (oA m0) w → WordAt m.dmem (oA m0) w := fun hw ↦ by
    have := region_keep hm hb hno (o := 0) (bs := NativeRustcVm.wordBytes _)
      (by simp [NativeRustcVm.length_wordBytes])
      (by rwa [NativeRustcVm.addr_add_zero])
    rwa [NativeRustcVm.addr_add_zero] at this
  cases x with
  | none => exact k0 h
  | some v =>
    exact ⟨k0 h.1, region_keep hm hb hno (o := 8) (bs := NativeRustcVm.ewBytes _)
      (by simp [NativeRustcVm.length_ewBytes]) h.2⟩

variable [Host] {k : Nat}

/-- **The epilogue** `b14`: back at the entry's return address with `out` holding the result. -/
theorem exit14 (hp : Placed code k) (h : P m0) {s : Ev} {st : MachineState}
    (hA : At m0 224 NE k b14Offset (rsE m0) wr t14 (vv m0 s)
      (fun m ↦ OptEWAt m.dmem (oA m0) (resE m0)) st) :
    Eventually (step1 Host.exe) (Goal m0) st := by
  obtain ⟨d, pc⟩ := st
  obtain ⟨hpc, hB, hI⟩ := hA
  simp only at hpc hB hI
  subst hpc
  obtain ⟨hrun, hwr, hsp, hbx, hbp, h12, h13, h14, h15, hno⟩ := f_b14
  refine exitStep (lay h) hB (b14_in_code.trans hp.1 (by simp [b14])) hrun hwr hsp ?_
    fun st hm hret hrsp hso hsv ↦ .done _ ⟨hret, hrsp, optEW_keep hm rfl hno hI, ?_, hsv⟩
  · intro r hr
    cases r <;> simp only [calleeSaved, Bool.false_eq_true] at hr
    · exact ⟨_, hbx, rfl⟩
    · exact ⟨_, hbp, rfl⟩
    · exact ⟨_, h12, rfl⟩
    · exact ⟨_, h13, rfl⟩
    · exact ⟨_, h14, rfl⟩
    · exact ⟨_, h15, rfl⟩
  · intro q hq
    refine hso q fun h' ↦ hq (h'.elim (fun h ↦ .inr (.inr (.inr h))) fun ho ↦ ?_)
    rcases outs_rsE ho with ho | ho | ho
    · exact .inl ho
    · exact .inr (.inl ho)
    · exact .inr (.inr (.inl ho))


omit [Host] in
/-- `out`'s tag `0` stored. -/
theorem none_of_write [Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    (hb : env.regions[1]? = some (oA m0, 32)) (hw : ∀ i < 8, findWrite 1 i S.mem = some (.lit 0, i)) :
    OptEWAt m.dmem (oA m0) none := by
  have := wordAt_write hm (o := 0) hb (by native_decide) fun i hi ↦ by rw [Nat.zero_add]; exact hw i hi
  rwa [off, NativeRustcVm.addr_add_zero] at this

/-- **`b12`**: `none` stored, to the epilogue. -/
theorem fail12 (hp : Placed code k) (h : P m0) {s : Ev} {st : MachineState}
    (hA : At m0 224 NE k b12Offset (rsE m0) wr t12 (vv m0 s) (fun _ ↦ resE m0 = none) st) :
    Eventually (step1 Host.exe) (Goal m0) st :=
  (jjump hp (lay h) b12_in_code (by simp [b12])
    (by exact hp.label NativeRustcVmX64.Vm.ProgramEvaluate.label_2_at) f_b12
    (vals' := vv m0 s) (I' := fun m ↦ OptEWAt m.dmem (oA m0) (resE m0))
    (fun _ _ _ _ ↦ by wl) rfl rfl rfl (fun _ _ ↦ al_ok) rfl
    (fun _ _ _ hn hm ↦ by rw [hn]; exact none_of_write hm rfl f_outW.2.1) hA).bind
    fun _ hA' ↦ exit14 hp h hA'

/-- **`b13`**: `none` stored through the spilled `out`, to the epilogue. -/
theorem fail13 (hp : Placed code k) (h : P m0) {s : Ev} {st : MachineState}
    (hA : At m0 224 NE k b13Offset (rsE m0) wr t13 (vv m0 s) (fun _ ↦ resE m0 = none) st) :
    Eventually (step1 Host.exe) (Goal m0) st :=
  (jfall hp (lay h) b13_in_code (by simp [b13]) b13_next f_b13
    (vals' := vv m0 s) (I' := fun m ↦ OptEWAt m.dmem (oA m0) (resE m0))
    (fun _ _ _ _ ↦ by wl) rfl rfl rfl (fun _ _ ↦ al_ok) rfl
    (fun _ _ _ hn hm ↦ by rw [hn]; exact none_of_write hm rfl f_outW.2.2) hA).bind
    fun _ hA' ↦ exit14 hp h hA'

/-- **`b11`**: `some` total stored, to the epilogue. -/
theorem done11 (hp : Placed code k) (h : P m0) {s : Ev} {st : MachineState}
    (hA : At m0 224 NE k b11Offset (rsE m0) wr t10 (vv m0 s)
      (fun _ ↦ resE m0 = some (ewArg s.t0 s.t1 s.t2)) st) :
    Eventually (step1 Host.exe) (Goal m0) st :=
  (jjump hp (lay h) b11_in_code (by simp [b11])
    (by exact hp.label NativeRustcVmX64.Vm.ProgramEvaluate.label_2_at) f_b11
    (vals' := vv m0 s) (I' := fun m ↦ OptEWAt m.dmem (oA m0) (resE m0))
    (fun _ _ _ _ ↦ by wl) rfl rfl rfl (fun _ _ ↦ al_ok) rfl
    (fun _ _ _ hr hm ↦ by
      rw [hr]
      have w0 := wordAt_write hm (r := 1) (o := 0) rfl (by native_decide)
        fun i hi ↦ by rw [Nat.zero_add]; exact (f_outW.1 i hi).1
      have w8 := wordAt_write hm (r := 1) (o := 8) rfl (by native_decide) fun i hi ↦ (f_outW.1 i hi).2.1
      have w16 := wordAt_write hm (r := 1) (o := 16) rfl (by native_decide)
        fun i hi ↦ (f_outW.1 i hi).2.2.1
      have w24 := wordAt_write hm (r := 1) (o := 24) rfl (by native_decide)
        fun i hi ↦ (f_outW.1 i hi).2.2.2
      rw [off, NativeRustcVm.addr_add_zero] at w0
      refine ⟨w0, NativeRustcVm.ewAt_iff.mpr ⟨w8, ?_, ?_⟩⟩
      · rw [off, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, NativeRustcVm.addr_add_add]
        exact w16
      · rw [off, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, NativeRustcVm.addr_add_add]
        exact w24) hA).bind fun _ hA' ↦ exit14 hp h hA'

end

end NativeRustcVmX64.Program.Evaluate
