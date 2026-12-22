module

public import NativeRustcVmX64.Arrays.PaddingWeight.Exec

namespace NativeRustcVmX64.Arrays.PaddingWeight

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Field NativeVm.Model
open NativeRustcVm (EWAt WordAt ewOf)

set_option linter.concreteInstances false

public section

abbrev out (m : MachineData) := reg m .rdi
abbrev src (m : MachineData) := reg m .rsi
abbrev len (m : MachineData) := (reg m .rdx).toNat
abbrev nn (m : MachineData) := (reg m .rcx).toNat
abbrev fb (m : MachineData) := stackBelow m 192
abbrev sc (m : MachineData) (o : Nat) := fb m + BitVec.ofNat 64 o
abbrev Fr (m s : MachineData) := Body m 192 paddingWeightStack slots (out m) 24 s
abbrev Word (m : MachineData) (d : DataMem) (o : Nat) (v : BitVec 64) :=
  WordAt d (sc m o) (UInt64.ofBitVec v)

abbrev MulSpec [Host] := Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost

theorem frame_le : 192 ≤ paddingWeightStack := by unfold paddingWeightStack; omega
theorem call_le : 192 + ewMulStack ≤ paddingWeightStack := Nat.le_refl _

theorem frame_nat {m : MachineData} (hS : StackOk m paddingWeightStack) {o : Nat} (ho : o < 200) :
    (sc m o).toNat = (fb m).toNat + o := by
  have hn : (fb m).toNat + 200 ≤ 2 ^ 64 := frame_noWrap (stackOk_mono hS frame_le)
  exact toNat_add_ofNat _ _ (by omega)

theorem word_write [Kraken.Labels] {m₀ m : MachineData} {env : Env} {T : SState} {o : Nat} {s : Sym}
    (hm : Match env T m) (he : env.regions[0]? = some (fb m₀, 200)) (ho : o + 8 ≤ 200)
    (hw : Writes T o s) : Word m₀ m.dmem o (s.eval env) := wordAt_of_write hm he ho hw

theorem word_keep [Kraken.Labels] {m₀ m : MachineData} {env : Env} {T : SState} {o : Nat} {v : BitVec 64}
    (hm : Match env T m) (he : env.regions[0]? = some (fb m₀, 200)) (ho : o + 8 ≤ 200)
    (hw : Misses T o 8) (hv : Word m₀ env.mem0 o v) : Word m₀ m.dmem o v := wordAt_keep hm he ho hw hv

theorem ew_keep [Kraken.Labels] {m₀ m : MachineData} {env : Env} {T : SState} {o : Nat} {v : EW}
    (hm : Match env T m) (he : env.regions[0]? = some (fb m₀, 200)) (ho : o + 24 ≤ 200)
    (hw : Misses T o 24) (hv : EWAt env.mem0 (sc m₀ o) v) : EWAt m.dmem (sc m₀ o) v := by
  exact bytesAt_keep hm he (by simpa only [NativeRustcVm.length_ewBytes] using ho)
    (by simpa only [NativeRustcVm.length_ewBytes] using hw) hv

theorem word_load {m : MachineData} {env : Env} {o : Nat} {v : BitVec 64}
    (he : env.base 0 = fb m) (h : Word m env.mem0 o v) : env.load 0 o 8 = v := by
  rw [← UInt64.toBitVec_ofBitVec v]; exact load_word (by rwa [he])

/-- The selected result is a local scratch element or the entry's result pointer. -/
abbrev Result (m : MachineData) (dst : BitVec 64) :=
  (∃ o, 8 ≤ o ∧ o + 24 ≤ 144 ∧ dst = sc m o) ∨ dst = out m

/-- Frame bytes above the pending return address and outside the result survive a multiply. -/
abbrev CallKeeps (m : MachineData) (dst : BitVec 64) (d d' : DataMem) : Prop :=
  ∀ j, 8 ≤ j → j < 200 → ¬InRange dst 24 (sc m j) → d'.get? (sc m j) = d.get? (sc m j)

theorem local_misses {m : MachineData} (hS : StackOk m paddingWeightStack) {o j : Nat}
    (ho : o + 24 ≤ 144) (hj : j < 200) (ha : j < o ∨ o + 24 ≤ j) :
    ¬InRange (sc m o) 24 (sc m j) := by
  have hn : (fb m).toNat + 200 ≤ 2 ^ 64 := frame_noWrap (stackOk_mono hS frame_le)
  have he := frame_nat hS (o := o) (by omega)
  rw [Sym.inRange_iff (by rw [he]; omega), he, frame_nat hS hj]
  omega

theorem word_after_mul {m : MachineData} {d d' : DataMem} {o a : Nat} {v : BitVec 64}
    (hS : StackOk m paddingWeightStack) (ha : a + 24 ≤ 144) (h : CallKeeps m (sc m a) d d')
    (ho : 8 ≤ o) (hz : o + 8 ≤ 200) (hd : o + 8 ≤ a ∨ a + 24 ≤ o)
    (hv : Word m d o v) : Word m d' o v := by
  refine wordAt_congr hv fun i hi ↦ ?_
  rw [addr_add]
  exact h _ (by omega) (by omega) (local_misses hS ha (by omega) (by omega))

theorem ew_after_mul {m : MachineData} {d d' : DataMem} {o a : Nat} {v : EW}
    (hS : StackOk m paddingWeightStack) (ha : a + 24 ≤ 144) (h : CallKeeps m (sc m a) d d')
    (ho : 8 ≤ o) (hz : o + 24 ≤ 200) (hd : o + 24 ≤ a ∨ a + 24 ≤ o)
    (hv : EWAt d (sc m o) v) : EWAt d' (sc m o) v := by
  intro i hi
  rw [NativeRustcVm.length_ewBytes] at hi
  rw [addr_add]
  rw [h _ (by omega) (by omega) (local_misses hS ha (by omega) (by omega))]
  simpa only [sc, addr_add] using hv i (by rwa [NativeRustcVm.length_ewBytes])

/-- All three call sites pass two frame pointers; only the last returns outside the frame. -/
theorem call_mul [Host] (hmul : MulSpec) {m st : MachineData} {c : MachineState}
    {rs : List (BitVec 64 × Nat)} {ret : BitVec 64} {A B : SState} {next : Int64}
    (hb : Fr m st) (hS : StackOk m paddingWeightStack) (ho : EWResultOk m paddingWeightStack)
    (hwf : (Env.ofMachine st ((fb m, 200) :: rs) (fun _ ↦ 0) ret).WF)
    (hm : Match (Env.ofMachine st ((fb m, 200) :: rs) (fun _ ↦ 0) ret) A st)
    (hc : Match (Env.ofMachine st ((fb m, 200) :: rs) (fun _ ↦ 0) ret) B c.data)
    (hpc : PcOk (Env.ofMachine st ((fb m, 200) :: rs) (fun _ ↦ 0) ret)
      (.call NativeRustcVmX64.Vm.EWMul.entryLabel) next c)
    (hf : CallFacts A B) {dst : BitVec 64} {a b : Nat} {x y : EW}
    (hd : reg c.data .rdi = dst) (hDst : Result m dst)
    (ha : reg c.data .rsi = sc m a) (ha₀ : 8 ≤ a) (ha₁ : a + 24 ≤ 192)
    (hB : reg c.data .rdx = sc m b) (hb₀ : 8 ≤ b) (hb₁ : b + 24 ≤ 192)
    (hx : EWAt c.data.dmem (sc m a) x) (hy : EWAt c.data.dmem (sc m b) y)
    {Q : MachineState → Prop}
    (cont : ∀ t : MachineState, t.pc = next → Fr m t.data → EWAt t.data.dmem dst (x * y) →
      Saved c.data t.data → CallKeeps m dst c.data.dmem t.data.dmem → Eventually (step1 Host.exe) Q t) :
    Eventually (step1 Host.exe) Q c := by
  have hframe := offStack_frame hS frame_le ho.1.2 ho.2 (F := 192)
  obtain ⟨hk, hsp, hw⟩ := hf
  have hR : rspOf c.data = fb m := by
    change c.data.regs.get64 .rsp = _
    rw [hc.regs .rsp _ hsp]; simp [Sym.eval]
  have hroot := hS.1
  have hbase : (fb m).toNat = (rspOf m).toNat - 192 :=
    stackBelow_toNat (m := m) (n := 192) (by have := frame_le; omega)
  have hcstk : ewMulStack ≤ (fb m).toNat := by rw [hbase]; have := call_le; omega
  have hnoWrap : (fb m).toNat + 200 ≤ 2 ^ 64 := frame_noWrap (stackOk_mono hS frame_le)
  refine Body.callEW (L := 144) hmul hb hS call_le (by decide) (by decide) slots_ok hwf hm hc hpc
    hk hsp hw ?_ ?_ hframe fun t pc body hv sv hs ↦ ?_
  · intro hRsp hKept hStack
    rw [EWMulPre, hd, ha, hB]
    refine ⟨hStack, ?_, ewArgOk_local hS call_le ha₀ ha₁ hRsp hKept,
      ewArgOk_local hS call_le hb₀ hb₁ hRsp hKept⟩
    rcases hDst with ⟨o, ho₀, ho₁, rfl⟩ | rfl
    · exact ewArgOk_local hS call_le ho₀ (by omega) hRsp hKept
    · exact ewArgOk_offStack hS call_le (by decide) hRsp hKept ho.1 ho.2
  · intro p hp
    rw [hd] at hp
    rcases hDst with ⟨o, -, ho₁, rfl⟩ | rfl
    · exact Or.inl (inRange_sub (show NoWrap (fb m) 144 from by unfold NoWrap; omega) ho₁ hp)
    · exact Or.inr hp
  · rw [hd, ha, hB, NativeRustcVm.ewOf_of_ewAt hx, NativeRustcVm.ewOf_of_ewAt hy] at hv
    refine cont t pc body hv sv fun j _ hj hn ↦ hs _ ?_
    rw [hd]
    intro h
    rcases h with h | h
    · exact hn h
    · unfold stackBelow at h
      rw [hR] at h
      exact not_inRange_below hcstk (by omega) h

end
end NativeRustcVmX64.Arrays.PaddingWeight
