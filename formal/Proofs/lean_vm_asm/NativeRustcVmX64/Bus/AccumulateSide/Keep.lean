module

public import NativeRustcVmX64.Bus.AccumulateSide.TKit

/-! Framing the caller-owned forms and scratch across the table turn. -/
namespace NativeRustcVmX64.Bus.AccumulateSide

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVm.Transcript
open NativeVm.Model NativeRustcVm.Bus NativeRustcVm.Layout

@[expose] public section

abbrev FB (m0 : MachineData) (d : Mem 64) (g : FormW) : Prop :=
  FormBufAt d (reg m0 .rdx) g

abbrev StackWrites (m0 : MachineData) := NativeRustcVm.InRange (stackBelow m0 N) N
abbrev ScratchWrites (m0 : MachineData) := NativeRustcVm.InRange (reg m0 .rdx) formBufBytes
abbrev FormWrites (m0 : MachineData) := NativeRustcVm.InRange (reg m0 .rsi) formsBytes

end

public section

variable [Kraken.Labels] {L : LayoutW} {rows : Array Nat} {bl : List NativeRustcVm.Data.Block}
  {Fm : Array (Array FormW)} {SL : BusLayoutW} {m0 m m' : MachineData}

/-- All symbolic block stores are within the frame, below its return address. -/
theorem table_block_same (h : Pre L rows bl Fm SL m0) {env : Env} {S : SState}
    (hm : Match env S m') (hwf : env.WFRo) (h0 : env.regions[0]? = some (fb m0, F + 8))
    (hw : ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ F) :
    NativeRustcVm.SameOutside env.mem0 m'.dmem (StackWrites m0) := by
  refine NativeRustcVm.SameOutside.mono (hm.sameOutside_ro hwf) fun q hq ↦ ?_
  obtain ⟨w, hw', b, sz, hb, h1, h2⟩ := hq
  obtain ⟨hr, hle⟩ := hw w hw'
  rw [hr, h0] at hb
  cases hb
  exact h.frame_stk (lo := 0) (n := F) (by omega) (by
    rw [off_zero]
    exact (NativeRustcVm.inRange_iff (NativeRustcVm.NoWrap.mono h.frame_nw (by omega))).2
      ⟨by omega, by omega⟩)

/-- A call writes only an identified local slot, its own stack, and `W`. -/
theorem table_call_same (h : Pre L rows bl Fm SL m0) {Nc lo n : Nat}
    (hsp : rspOf m = fb m0) (hle : F + Nc ≤ N) (hlo : lo + n ≤ F)
    {W : BitVec 64 → Prop}
    (hs : NativeRustcVm.SameOutside m.dmem m'.dmem (fun q ↦
      NativeRustcVm.InRange (stackBelow m Nc) Nc q ∨ NativeRustcVm.InRange (off (fb m0) lo) n q ∨ W q)) :
    NativeRustcVm.SameOutside m.dmem m'.dmem (fun q ↦ StackWrites m0 q ∨ W q) :=
  NativeRustcVm.SameOutside.mono hs fun _ hq ↦ hq.elim
    (fun hs ↦ .inl (inRange_callee hsp h.sp8 h.spN hle hs).1)
    (fun hq ↦ hq.elim (.inl ∘ h.frame_stk hlo) .inr)

/-- A byte of the forms is apart from the complete stack. -/
theorem forms_not_stack (h : Pre L rows bl Fm SL m0) {j : Nat} (hj : j < formsBytes) :
    ¬ StackWrites m0 (reg m0 .rsi + BitVec.ofNat 64 j) := fun hq ↦
  NativeRustcVm.Apart.not_inRange_add h.formsOk.2 h.forms_nw (noWrap_stackBelow h.stack)
    hj (NativeRustcVmX64.Bus.inRange_le hq (by omega))

/-- A byte of the scratch is apart from the complete stack. -/
theorem scratch_not_stack (h : Pre L rows bl Fm SL m0) {j : Nat} (hj : j < formBufBytes) :
    ¬ StackWrites m0 (reg m0 .rdx + BitVec.ofNat 64 j) := fun hq ↦
  NativeRustcVm.Apart.not_inRange_add h.scratchOk.2 h.scratchOk.1.2 (noWrap_stackBelow h.stack)
    hj (NativeRustcVmX64.Bus.inRange_le hq (by omega))

theorem forms_kept (h : Pre L rows bl Fm SL m0) {W : BitVec 64 → Prop}
    (hs : NativeRustcVm.SameOutside m.dmem m'.dmem (fun q ↦ StackWrites m0 q ∨ W q))
    (hW : ∀ i < formsBytes, ¬W (reg m0 .rsi + BitVec.ofNat 64 i))
    {G : Array (Array FormW)} (hG : FormsAt m.dmem (reg m0 .rsi) G) :
    FormsAt m'.dmem (reg m0 .rsi) G :=
  FormsAt.of_same hG fun _ hi ↦ hs _ fun hq ↦ hq.elim (forms_not_stack h hi) (hW _ hi)

theorem scratch_kept (h : Pre L rows bl Fm SL m0) {W : BitVec 64 → Prop}
    (hs : NativeRustcVm.SameOutside m.dmem m'.dmem (fun q ↦ StackWrites m0 q ∨ W q))
    (hW : ∀ i < formBufBytes, ¬W (reg m0 .rdx + BitVec.ofNat 64 i))
    {g : FormW} (hg : FB m0 m.dmem g) : FB m0 m'.dmem g :=
  NativeRustcVm.Tables.FormBufAt.of_same hg fun _ hi ↦ hs _ fun hq ↦
    hq.elim (scratch_not_stack h hi) (hW _ hi)

/-- Preserve a local word sequence when a call writes below it or in a disjoint slot. -/
theorem keep_local (h : Pre L rows bl Fm SL m0) {Nc lo n o : Nat} {bs : List UInt8}
    (hsp : rspOf m = fb m0) (hle : F + Nc ≤ N) (hlo : lo + n ≤ F)
    (ho : o + bs.length ≤ F + 8) (hap : o + bs.length ≤ lo ∨ lo + n ≤ o)
    {W : BitVec 64 → Prop} (hW : ∀ q, W q → ¬NativeRustcVm.InRange (fb m0) (F + 8) q)
    (hs : NativeRustcVm.SameOutside m.dmem m'.dmem (fun q ↦
      NativeRustcVm.InRange (stackBelow m Nc) Nc q ∨ NativeRustcVm.InRange (off (fb m0) lo) n q ∨ W q))
    (hb : NativeRustcVm.BytesAt m.dmem (off (fb m0) o) bs) :
    NativeRustcVm.BytesAt m'.dmem (off (fb m0) o) bs := by
  refine hb.of_sameOutside hs fun i hi hq ↦ ?_
  rw [off_add] at hq
  have hj : o + i < F + 8 := by omega
  rcases hq with hq | hq | hq
  · exact h.not_callee hsp hle hj hq
  · exact h.not_loc hj (by omega) (by omega) hq
  · exact hW _ hq (inRange_off_self hj (by have := h.frame_nw; unfold NativeRustcVm.NoWrap at this; omega))

theorem table_block_keep (h : Pre L rows bl Fm SL m0) {env : Env} {S : SState}
    (hm : Match env S m') (hwf : env.WFRo) (h0 : env.regions[0]? = some (fb m0, F+8))
    {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ F+8)
    (hs : ∀ w ∈ S.mem, w.r = 0 ∧ (w.off + w.n ≤ o ∨ o + bs.length ≤ w.off))
    (hb : NativeRustcVm.BytesAt env.mem0 (off (fb m0) o) bs) :
    NativeRustcVm.BytesAt m'.dmem (off (fb m0) o) bs := by
  refine hb.of_sameOutside (hm.sameOutside_ro hwf) fun i hi hq ↦ ?_
  obtain ⟨w, hw, b, n, hb, h1, h2⟩ := hq
  obtain ⟨hr, hskip⟩ := hs w hw
  rw [hr, h0] at hb; cases hb
  have hn := h.frame_nw
  unfold NativeRustcVm.NoWrap at hn
  rw [off_add, toNat_off (by omega)] at h1 h2
  omega

theorem table_no_store {env : Env} {S : SState} (hm : Match env S m') (hwf : env.WFRo)
    (hmem : S.mem = []) (q : BitVec 64) : m'.dmem.get? q = env.mem0.get? q :=
  hm.get?_mem0_ro hwf fun ⟨w, hw, _⟩ ↦ by rw [hmem] at hw; cases hw

theorem table_ro_in (h : Pre L rows bl Fm SL m0) (t : NativeRustcVm.Data.Item) :
    In m0 (rodataAddr t) t.bytes.length :=
  ⟨⟨⟨(h.rodata.bytesAt t).mapped, h.rodata.noWrap t⟩, h.rodata.apart t⟩,
    Apart.symm' (h.formsRo t), Apart.symm' (h.scratchRo t)⟩

theorem table_rodata (h : Pre L rows bl Fm SL m0) {V D} (hs : St m0 (outs m0) V D 0 m)
    {Nc : Nat} (hle : F+Nc ≤ N) : RodataAt m Nc := fun t ↦
  ⟨hs.bytes h (fun _ q ↦ q) (table_ro_in h t) (h.rodata.bytesAt t) (Nat.le_refl _),
    h.rodata.noWrap t, apart_callee (h.rodata.apart t) (by rw [hs.fr.sp, off_zero]) h.spN hle⟩

end
end NativeRustcVmX64.Bus.AccumulateSide
