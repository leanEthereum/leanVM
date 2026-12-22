module

public import NativeRustcVmX64.Program.BlockValue.Basic

/-!
# `block_value`'s exits (x86-64)

`Goal`: what the contract asks of the state `block_value` returns in. The epilogue `b20` from `t19`
stores the tag (variable `6`) and returns (`exit19`); `b19` comes to it with the tag `0` where the
result is `none` (`fail18`), `b22` with the tag `1` after storing the block's value where it is
`some` (`done21`). `toFail`: from a block whose test failed, to `b19`.
-/

namespace NativeRustcVmX64.Program.BlockValue

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Ring NativeVm.Model
open NativeRustcVmX64.Vm.ProgramBlockValue
open NativeRustcVmX64.Transcript (after wordAt_write)
open NativeRustcVm (wordOf WordAt EWAt)
open NativeRustcVm.Transcript (OptEWAt off)

@[expose] public section

/-- What the contract asks of the state `block_value` returns in. -/
abbrev Goal [Host] (m0 : MachineData) : MachineState → Prop :=
  fun st ↦ st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ ProgramBlockValuePost m0 st.data

/-- At the epilogue: the tag (variable `6`) the result's, and where it is `some`, the element at
`out + 8` and the cursor after the block. -/
def I19 (m0 : MachineData) (s : St) (m : MachineData) : Prop :=
  (res m0 = none ∧ s.r6 = 0#64) ∨
    ∃ v n, res m0 = some (v, n) ∧ s.r6 = 1#64 ∧ EWAt m.dmem (off (oA m0) 8) v ∧
      WordAt m.dmem (cA m0) n.toUInt64

end

public section

variable {m0 : MachineData}

/-- The cursor and `out` are the writable windows of every layout. -/
theorem outs_same {rs rs' : List (BitVec 64 × Nat)} {q : BitVec 64}
    (h : outsOf ((cA m0, 8) :: (oA m0, 32) :: rs) wr q) :
    outsOf ((cA m0, 8) :: (oA m0, 32) :: rs') wr q := by
  obtain ⟨i, e, hw, he, hin⟩ := h
  match i, hw, he with
  | 0, _, he => exact ⟨0, e, rfl, he, hin⟩
  | 1, _, he => exact ⟨1, e, rfl, he, hin⟩
  | i + 2, hw, _ => simp [wr] at hw

/-- `out`'s element kept by a block that writes none of its bytes. -/
theorem out_keep [Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    (hb : env.regions[2]? = some (oA m0, 32))
    (hno : ∀ j < 24, findWrite 2 (8 + j) S.mem = none) {v : EW}
    (h : EWAt env.mem0 (off (oA m0) 8) v) : EWAt m.dmem (off (oA m0) 8) v := by
  intro i hi
  rw [NativeRustcVm.length_ewBytes] at hi
  rw [off, NativeRustcVm.addr_add_add, hm.mem 2 _ 32 hb (8 + i) (by omega), memByte, hno i hi]
  have := h i (by rw [NativeRustcVm.length_ewBytes]; exact hi)
  rwa [off, NativeRustcVm.addr_add_add] at this

variable [Host] {k : Nat}

/-- **The epilogue** `b20`: the tag stored, back at the entry's return address. -/
theorem exit19 (hp : Placed code k) (h : ProgramBlockValuePre m0) {s : St} {st : MachineState}
    (hA : At m0 144 NB k b20Offset (rs0 m0) wr t19 (vv m0 s) (I19 m0 s) st) :
    Eventually (step1 Host.exe) (Goal m0) st := by
  obtain ⟨d, pc⟩ := st
  obtain ⟨hpc, hB, hI⟩ := hA
  simp only at hpc hB hI
  subst hpc
  obtain ⟨hrun, hwr, hsp, hbx, hbp, h12, h13, h14, h15, htag, hkeep, hnc⟩ := f_b20
  refine exitStep (lay0 h) hB (b20_in_code.trans hp.1 (by simp [b20])) hrun hwr hsp ?_
    fun st hm hret hrsp hso hsv ↦ .done _ ⟨hret, hrsp, ?_, ?_, ?_, hsv⟩
  · intro r hr
    cases r <;> simp only [calleeSaved, Bool.false_eq_true] at hr
    · exact ⟨_, hbx, rfl⟩
    · exact ⟨_, hbp, rfl⟩
    · exact ⟨_, h12, rfl⟩
    · exact ⟨_, h13, rfl⟩
    · exact ⟨_, h14, rfl⟩
    · exact ⟨_, h15, rfl⟩
  · have w0 := wordAt_write hm (r := 2) (o := 0) rfl (by native_decide)
      fun u hu ↦ by rw [Nat.zero_add]; exact htag u hu
    rw [off, NativeRustcVm.addr_add_zero] at w0
    rcases hI with ⟨hn, h6⟩ | ⟨v, n, hs, h6, hv, -⟩
    · rw [show programBlockValueRes m0 = none from hn]
      show WordAt _ _ 0
      have e : (Sym.var 6).eval (envS m0 d 144 (rs0 m0) (vv m0 s) 0) = 0#64 := h6
      rwa [e] at w0
    · rw [show programBlockValueRes m0 = some (v, n) from hs]
      have e : (Sym.var 6).eval (envS m0 d 144 (rs0 m0) (vv m0 s) 0) = 1#64 := h6
      rw [e] at w0
      exact ⟨w0, out_keep hm rfl hkeep hv⟩
  · intro v n hr
    rcases hI with ⟨hn, -⟩ | ⟨v', n', hs, -, -, hc⟩
    · rw [show programBlockValueRes m0 = none from hn] at hr; cases hr
    · rw [show programBlockValueRes m0 = some (v', n') from hs] at hr
      cases hr
      exact cell_keep hm rfl hnc hc
  · intro q hq
    refine hso q fun h' ↦ hq (h'.elim (fun h ↦ .inr (.inr h)) fun ⟨i, e, hw, he, hin⟩ ↦ ?_)
    match i, hw, he with
    | 0, _, he => cases he; exact .inr (.inl hin)
    | 1, _, he => cases he; exact .inl hin
    | i + 2, hw, _ => simp [wr] at hw

/-- **`b19`**: the result `none`, the tag `0`. -/
theorem fail18 (hp : Placed code k) (h : ProgramBlockValuePre m0) {s : St} {st : MachineState}
    (hA : At m0 144 NB k b19Offset (rs0 m0) wr t18 (vv m0 s) (fun _ ↦ res m0 = none) st) :
    Eventually (step1 Host.exe) (Goal m0) st :=
  (jfall hp (lay0 h) b19_in_code (by simp [b19]) b19_next f_b19 (vals' := vv m0 {s with r6 := 0#64})
    (I' := I19 m0 {s with r6 := 0#64})
    (fun _ _ _ _ ↦ by wv)
    rfl rfl rfl (fun _ _ ↦ alB_ok) rfl (fun _ _ _ hn _ ↦ .inl ⟨hn, rfl⟩) hA).bind
    fun _ hA' ↦ exit19 hp h hA'


/-- **To `b19`** from a block whose test failed, where the result is `none`. -/
theorem toFail (hp : Placed code k) (h : ProgramBlockValuePre m0) {T : SState}
    {rest : List (BitVec 64 × Nat)} {s : St} {I : MachineData → Prop} {st : MachineState}
    (hsw : SwOk T t18 = true) (hn : ∀ m, I m → res m0 = none)
    (hA : At m0 144 NB k b19Offset ((cA m0, 8) :: (oA m0, 32) :: rest) wr T (vv m0 s) I st) :
    Eventually (step1 Host.exe) (Goal m0) st := by
  have hA' := hA.relay (rs' := rs0 m0) (wr' := wr) hsw rfl (fun _ _ ↦ alB_ok)
    (fun _ ↦ outs_same)
  exact fail18 hp h ⟨hA'.1, hA'.2.1, hn _ hA'.2.2⟩

omit [Host] in
/-- `b22`'s stores: the block's value at `out + 8`. -/
theorem out21 [Labels] {m m' : MachineData} {s : St}
    (hm : Match (envS m0 m 144 (rs0 m0) (vv m0 s) 0) (after b22 t21) m') :
    EWAt m'.dmem (off (oA m0) 8) (ewArg s.b0 s.b1 s.b2) := by
  have w8 := wordAt_write hm (r := 2) (o := 8) rfl (by native_decide) fun u hu ↦ (f_outW u hu).1
  have w16 := wordAt_write hm (r := 2) (o := 16) rfl (by native_decide) fun u hu ↦ (f_outW u hu).2.1
  have w24 := wordAt_write hm (r := 2) (o := 24) rfl (by native_decide) fun u hu ↦ (f_outW u hu).2.2
  refine NativeRustcVm.ewAt_iff.mpr ⟨w8, ?_, ?_⟩
  · rw [off, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, NativeRustcVm.addr_add_add]
    exact w16
  · rw [off, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, NativeRustcVm.addr_add_add]
    exact w24

/-- **`b22`**: the block's value `B` stored at `out + 8`, the tag `1`, where the result is
`some (B, a)` and the cursor `a`. -/
theorem done21 (hp : Placed code k) (h : ProgramBlockValuePre m0) {s : St} {a : Nat}
    {st : MachineState}
    (hA : At m0 144 NB k b22Offset (rs0 m0) wr t21 (vv m0 s)
      (fun m ↦ res m0 = some (ewArg s.b0 s.b1 s.b2, a) ∧ WordAt m.dmem (cA m0) a.toUInt64) st) :
    Eventually (step1 Host.exe) (Goal m0) st :=
  (jjump hp (lay0 h) b22_in_code (by simp [b22])
    (by exact hp.label NativeRustcVmX64.Vm.ProgramBlockValue.label_7_at) f_b22
    (vals' := vv m0 {s with r6 := 1#64}) (I' := I19 m0 {s with r6 := 1#64})
    (fun _ _ _ _ ↦ by wv) rfl rfl rfl (fun _ _ ↦ alB_ok) rfl
    (fun m m' _ ⟨hr, hc⟩ hm ↦ .inr ⟨_, _, hr, rfl, out21 hm,
      cell_keep hm rfl nc_b22 hc⟩)
    hA).bind fun _ hA' ↦ exit19 hp h hA'

end

end NativeRustcVmX64.Program.BlockValue
