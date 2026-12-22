module

public import NativeRustcVmArm.Spec.Whir
public import NativeRustcVmArm.Transcript.Callee

/-! Read-only regions and outputs across calls from a WHIR frame. -/

namespace NativeRustcVmArm.Whir

open NativeRustcArm NativeRustcVm.Transcript NativeRustcVmArm.Transcript

public section

variable [Kraken.Labels]

/-- The read-only data for a callee using `N'` bytes below an `F`-byte frame, memory changed only
apart from it. -/
theorem rodataAt_callee {m0 d : MachineData} {N F N' : Nat} {R : BitVec 64 → Prop}
    (h : RodataAt m0 N) (hs : SameOutside m0.dmem d.dmem R)
    (hR : ∀ q, R q → ∀ t : NativeRustcVm.Data.Item,
      ¬ NativeRustcVm.InRange (rodataAddr t) t.bytes.length q)
    (hsp : d.regs.SP.toBitVec = frameBase m0 F) (hn : N ≤ m0.regs.SP.toNat) (hF : F ≤ N)
    (hn' : N' ≤ N - F) : RodataAt d N' := fun t ↦ by
  obtain ⟨hb, hnw, hap⟩ := h t
  have hnw' : (rodataAddr t).toNat + t.bytes.length ≤ 2 ^ 64 := hnw
  refine ⟨bytesAt_congr hb fun i hi ↦ hs _ fun hr ↦ hR _ hr t (inRange_off_self hi (by omega)), hnw,
    apart_callee hap hsp hn hF hn'⟩

/-- Bytes inside the `N` bytes of stack are apart from the read-only data. -/
theorem rodataApart_stack {m0 : MachineData} {N : Nat} (h : RodataAt m0 N) {o : BitVec 64}
    {n : Nat} (h1 : (stackBelow m0 N).toNat ≤ o.toNat)
    (h2 : o.toNat + n ≤ (stackBelow m0 N).toNat + N) :
    NativeRustcVm.RodataApart rodataAddr o n := fun t ↦ by
  have := (h t).2.2
  unfold NativeRustcVm.Apart at this ⊢
  omega

/-- Bytes apart from the stack and the read-only data are apart from what a callee changes. -/
theorem rodata_not_stack {m0 : MachineData} {N : Nat} (h : RodataAt m0 N) (hn : N ≤ m0.regs.SP.toNat)
    (t : NativeRustcVm.Data.Item) {q : BitVec 64}
    (hq : NativeRustcVm.InRange (stackBelow m0 N) N q) :
    ¬ NativeRustcVm.InRange (rodataAddr t) t.bytes.length q := by
  have hsn : NativeRustcVm.NoWrap (stackBelow m0 N) N := by
    show _ + N ≤ _
    rw [toNat_stackBelow hn]; have := m0.regs.SP.toNat_lt; omega
  exact fun h' ↦ not_inRange_of_apart (h t).2.2 (h t).2.1 hsn h' hq

/-- An area apart from the read-only data holds none of its bytes. -/
theorem rodata_not_out {o : BitVec 64} {n : Nat} (h : NativeRustcVm.RodataApart rodataAddr o n)
    (hn : NativeRustcVm.NoWrap o n) (t : NativeRustcVm.Data.Item) {q : BitVec 64}
    (hq : NativeRustcVm.InRange o n q) (hr : NativeRustcVm.NoWrap (rodataAddr t) t.bytes.length) :
    ¬ NativeRustcVm.InRange (rodataAddr t) t.bytes.length q :=
  fun h' ↦ not_inRange_of_apart (h t) hn hr hq h'

/-- A caller's output for a callee using `N'` bytes below an `F`-byte frame. -/
theorem OutOk.callee {m0 d : MachineData} {t : BitVec 64} {a : NativeRustcVm.Region} {o : BitVec 64}
    {n N F N' : Nat} (h : OutOk m0 t a o n N) (hk : Kept m0.dmem d.dmem)
    (hsp : d.regs.SP.toBitVec = frameBase m0 F) (hn : N ≤ m0.regs.SP.toNat) (hF : F ≤ N)
    (hn' : N' ≤ N - F) : OutOk d t a o n N' :=
  ⟨Mapped.keeps h.1 hk, h.2.1, h.2.2.1, h.2.2.2.1, apart_callee h.2.2.2.2.1 hsp hn hF hn',
    h.2.2.2.2.2⟩

end

end NativeRustcVmArm.Whir
