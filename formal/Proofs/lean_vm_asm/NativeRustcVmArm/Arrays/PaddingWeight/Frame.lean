module

public import NativeRustcVmArm.Arrays.Common
public import NativeRustcVmArm.Field.EWMem

namespace NativeRustcVmArm.Arrays.ArrayFrame

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model
open NativeRustcVm (EWAt ewOf)
open NativeRustcVmArm.Field (wordAt_write)

set_option linter.concreteInstances false

public section

abbrev fb (m : MachineData) (F : Nat) := stackBelow m F
abbrev atOff (a : BitVec 64) (o : Nat) := a + BitVec.ofNat 64 o

/-- The frame's saved slots, with the caller's precise external write set. -/
structure Frame (m0 : MachineData) (F S : Nat) (slots : List (Nat × XReg))
    (R : BitVec 64 → Prop) (m : MachineData) : Prop where
  sp : m.regs.SP.toBitVec = fb m0 F
  frame : SlotsAt m.dmem (fb m0 F) m0 slots
  regs : ∀ r, calleeSaved r = true → r ∉ slots.map (·.2) → m.regs.getXReg r = m0.regs.getXReg r
  same : SameOutside m0.dmem m.dmem (fun p ↦ R p ∨ InRange (stackBelow m0 S) S p)
  kept : Kept m0.dmem m.dmem

/-- Frame operations need the saved slots, not the shape of the external write set. -/
theorem Frame.body {m0 m : MachineData} {F S : Nat} {slots : List (Nat × XReg)}
    {R : BitVec 64 → Prop} (h : Frame m0 F S slots R m) : Body m0 F S slots 0 (2 ^ 64) m :=
  ⟨h.sp, h.frame, h.regs, fun p hp ↦ False.elim (hp (Or.inl (p - 0).isLt)), h.kept⟩

theorem Frame.advance {m0 m m' : MachineData} {F S : Nat} {slots : List (Nat × XReg)}
    {R W : BitVec 64 → Prop} (h : Frame m0 F S slots R m)
    (hs : SameOutside m.dmem m'.dmem W) (hk : Kept m.dmem m'.dmem)
    (hsp : m'.regs.SP.toBitVec = m.regs.SP.toBitVec)
    (hregs : ∀ r, calleeSaved r = true → r ∉ slots.map (·.2) → m'.regs.getXReg r = m.regs.getXReg r)
    (hw : ∀ p, W p → R p ∨ InRange (stackBelow m0 S) S p)
    (hslot : ∀ o r, (o, r) ∈ slots → ∀ i < 8, ¬ W (atOff (fb m0 F) (o + i))) :
    Frame m0 F S slots R m' := by
  refine ⟨hsp.trans h.sp, ?_, fun r hr hn ↦ (hregs r hr hn).trans (h.regs r hr hn),
    fun p hp ↦ (hs p (fun hw' ↦ hp (hw p hw'))).trans (h.same p hp), fun p hp ↦ hk p (h.kept p hp)⟩
  rintro ⟨o, r⟩ hmem i hi
  have hi' : i < 8 := by simpa only [List.length_map, List.length_range] using hi
  rw [addr_add, hs _ (hslot o r hmem i hi')]
  simpa only [atOff, ← addr_add] using h.frame (o, r) hmem i hi

/-- A scratch word in the allocated frame is mapped and lies above the callee stack. -/
theorem scratch {m0 m : MachineData} {F S C o : Nat} {slots : List (Nat × XReg)}
    {R : BitVec 64 → Prop} (h : Frame m0 F S slots R m) (hS : StackOk m0 S)
    (hF : F + C ≤ S) (ho : o + 24 ≤ F) (hC : StackOk m C) :
    Readable m (atOff (fb m0 F) o) 24 ∧ OffStack m (atOff (fb m0 F) o) 24 C := by
  obtain ⟨hm, hn, hb⟩ := frame_ok hS (show F ≤ S by omega)
  have he : (atOff (fb m0 F) o).toNat = (fb m0 F).toNat + o := toNat_add_ofNat' (by
    change (fb m0 F).toNat + F ≤ 2 ^ 64 at hn
    omega)
  refine ⟨⟨fun i hi ↦ h.kept _ (by rw [addr_add]; exact hm _ (by omega)),
    NativeRustcVm.NoWrap.sub hn ho⟩, Or.inr ?_⟩
  have hc := toNat_sub_ofNat (a := m.regs.SP.toBitVec) hC.2.1
  change (stackBelow m C).toNat = _ at hc
  rw [hc, h.sp, he]
  have hc' := hC.2.1
  change C ≤ m.regs.SP.toBitVec.toNat at hc'
  rw [h.sp] at hc'
  omega

/-- Externally allocated data is also above or disjoint from a callee's stack. -/
theorem external {m0 m : MachineData} {F S C n : Nat} {slots : List (Nat × XReg)}
    {R : BitVec 64 → Prop} {a : BitVec 64} (h : Frame m0 F S slots R m) (hS : StackOk m0 S)
    (hF : F + C ≤ S) (hC : StackOk m C) (ha : OffStack m0 a n S) : OffStack m a n C := by
  have hbase := (frame_ok hS (show F ≤ S by omega)).2.2
  have hbelow := toNat_sub_ofNat (a := m0.regs.SP.toBitVec) hS.2.1
  have hcallee := toNat_sub_ofNat (a := m.regs.SP.toBitVec) hC.2.1
  change (stackBelow m C).toNat = _ at hcallee
  change (fb m0 F).toNat = _ at hbase
  change (stackBelow m0 S).toNat = _ at hbelow
  rw [h.sp, hbase] at hcallee
  change Apart a n (stackBelow m0 S) S at ha
  change Apart a n (stackBelow m C) C
  unfold Apart at *
  rw [hbelow] at ha
  rw [hcallee]
  have := hS.2.1
  omega

theorem frame_range {m0 : MachineData} {F S o n : Nat} {p : BitVec 64}
    (_hS : StackOk m0 S) (hF : F ≤ S) (ho : o + n ≤ F) (h : InRange (atOff (fb m0 F) o) n p) :
    InRange (stackBelow m0 S) S p := by
  have he : atOff (fb m0 F) o = atOff (stackBelow m0 S) (S - F + o) := by
    unfold atOff fb stackBelow
    have := hF
    bv_omega
  rw [he] at h
  exact inRange_mono h (by omega)

theorem frame_disjoint {m0 : MachineData} {F S o n t : Nat} (hS : StackOk m0 S) (hF : F ≤ S)
    (ho : o + n ≤ F) (ht : t < F) (hne : t < o ∨ o + n ≤ t) :
    ¬ InRange (atOff (fb m0 F) o) n (atOff (fb m0 F) t) := by
  have hn := (frame_ok hS hF).2.1
  change (fb m0 F).toNat + F ≤ 2 ^ 64 at hn
  have ho' : o ≤ F := by omega
  by_cases hn' : n = 0
  · simp [hn', InRange]
  rw [Sym.inRange_iff (NativeRustcVm.NoWrap.sub hn ho), toNat_add_ofNat' (by omega), toNat_add_ofNat' (by omega)]
  omega

theorem call_range {m0 m : MachineData} {F S C : Nat} {slots : List (Nat × XReg)}
    {R : BitVec 64 → Prop} (h : Frame m0 F S slots R m) (hS : StackOk m0 S)
    (hF : F + C ≤ S) {p : BitVec 64} (hp : InRange (stackBelow m C) C p) :
    InRange (stackBelow m0 S) S p := by
  unfold stackBelow at hp ⊢
  rw [h.sp] at hp
  exact inRange_stack hF hS.2.1 hp

theorem Frame.afterCall {m0 m m' : MachineData} {F S C : Nat} {slots : List (Nat × XReg)}
    {R : BitVec 64 → Prop} {a : BitVec 64} (h : Frame m0 F S slots R m) (hS : StackOk m0 S)
    (hF : F + C ≤ S) (hs : Changes m m' C a 24) (hv : Saved m m')
    (hslot : ∀ q ∈ slots, q.1 + 8 ≤ F)
    (ha : ∀ p, InRange a 24 p → R p ∨ InRange (stackBelow m0 S) S p)
    (has : ∀ o r, (o, r) ∈ slots → ∀ i < 8, ¬ InRange a 24 (atOff (fb m0 F) (o + i))) :
    Frame m0 F S slots R m' := by
  refine h.advance hs hv.2.2 (congrArg UInt64.toBitVec hv.2.1) (fun r hr _ ↦ hv.1 r hr)
    (fun p hp ↦ hp.elim (ha p) (fun hs ↦ Or.inr (call_range h hS hF hs))) ?_
  intro o r hr i hi hp
  rcases hp with hp | hp
  · exact has o r hr i hi hp
  · unfold stackBelow at hp
    rw [h.sp] at hp
    have hb := hslot (o, r) hr
    have hsc : F + C ≤ m0.regs.SP.toBitVec.toNat := Nat.le_trans hF hS.2.1
    have := m0.regs.SP.toBitVec.isLt
    exact not_inRange_below (by omega) hp

theorem ewWrite [Kraken.Labels] {e : Env} {T : SState} {m : MachineData} {r sz o : Nat}
    {a : BitVec 64} {v0 v1 v2 : Sym} (hm : Match e T m) (hr : e.regions[r]? = some (a, sz))
    (ho : o + 24 ≤ sz) (h0 : ∀ i < 8, findWrite r (o + i) T.mem = some (v0, i))
    (h1 : ∀ i < 8, findWrite r (o + 8 + i) T.mem = some (v1, i))
    (h2 : ∀ i < 8, findWrite r (o + 16 + i) T.mem = some (v2, i)) :
    EWAt m.dmem (atOff a o) ⟨UInt64.ofBitVec (v0.eval e), UInt64.ofBitVec (v1.eval e),
      UInt64.ofBitVec (v2.eval e)⟩ := by
  rw [NativeRustcVm.ewAt_iff, addr_add, addr_add]
  exact ⟨wordAt_write hm hr (by omega) h0, wordAt_write hm hr (by omega) h1,
    wordAt_write hm hr (by omega) h2⟩

theorem loads {e : Env} {r o : Nat} {v : EW} (h : EWAt e.mem0 (atOff (e.base r) o) v) :
    e.load r o 8 = v.c0.toBitVec ∧ e.load r (o + 8) 8 = v.c1.toBitVec ∧
      e.load r (o + 16) 8 = v.c2.toBitVec := by
  obtain ⟨h0,h1,h2⟩ := NativeRustcVm.ewAt_iff.mp h
  exact ⟨Field.load_word h0, Field.load_word (by rw [← addr_add]; exact h1),
    Field.load_word (by rw [← addr_add]; exact h2)⟩

/-- Byte-level effects of a symbolic summary, expressed as actual address intervals. -/
theorem block_same [Kraken.Labels] {m m' : MachineData} {rs : List (BitVec 64 × Nat)} {B : SState}
    {W : BitVec 64 → Prop} (hm : Match (Env.ofMachine m rs) B m')
    (hwf : (Env.ofMachine m rs).WF)
    (hw : ∀ w ∈ B.mem, ∀ b sz, rs[w.r]? = some (b, sz) →
      ∀ p : BitVec 64, b.toNat + w.off ≤ p.toNat → p.toNat < b.toNat + w.off + w.n → W p) :
    SameOutside m.dmem m'.dmem W := by
  intro p hp
  exact hm.get?_mem0 hwf fun ⟨w, hw', b, sz, hb, h₁, h₂⟩ ↦ hp (hw w hw' b sz hb p h₁ h₂)

theorem Frame.block [Kraken.Labels] {m0 m m' : MachineData} {F S : Nat} {slots : List (Nat × XReg)}
    {R W : BitVec 64 → Prop} {rs : List (BitVec 64 × Nat)} {A B : SState}
    (h : Frame m0 F S slots R m) (ha : Match (Env.ofMachine m rs) A m)
    (hb : Match (Env.ofMachine m rs) B m') (hwf : (Env.ofMachine m rs).WF)
    (hs : SameOutside m.dmem m'.dmem W)
    (hk : keepsAll A { B with mem := [] } (calleeRegs.filter fun r ↦ !inSlots slots r) = true)
    (hw : ∀ p, W p → R p ∨ InRange (stackBelow m0 S) S p)
    (hslot : ∀ o r, (o, r) ∈ slots → ∀ i < 8, ¬ W (atOff (fb m0 F) (o + i))) :
    Frame m0 F S slots R m' := by
  simp only [keepsAll, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
    List.isEmpty_nil, and_true] at hk
  refine h.advance hs (hb.kept hwf) (congrArg UInt64.toBitVec (Match.sp_eq ha hb hk.2))
    (fun r hr hn ↦ ?_) hw hslot
  obtain ⟨hv, he⟩ := hk.1 r (List.mem_filter.mpr ⟨mem_calleeRegs hr, by
    rw [inSlots_false hn]; rfl⟩)
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hv
  exact Match.reg_eq ha hb hv (he.trans hv)

/-- Writes within a frame window preserve all bytes outside that window. -/
theorem window_same [Kraken.Labels] {m m' : MachineData} {rs : List (BitVec 64 × Nat)} {B : SState}
    {a : BitVec 64} {F o n : Nat} (hm : Match (Env.ofMachine m rs) B m')
    (hwf : (Env.ofMachine m rs).WF) (hb : rs[0]? = some (a, F)) (ho : o + n ≤ F)
    (hw : ∀ w ∈ B.mem, w.r = 0 ∧ o ≤ w.off ∧ w.off + w.n ≤ o + n) :
    SameOutside m.dmem m'.dmem (InRange (atOff a o) n) := by
  have hn := hwf.noWrap 0 a F hb
  refine block_same hm hwf fun w hw' b sz hbs p h₁ h₂ ↦ ?_
  obtain ⟨hr, hl, hh⟩ := hw w hw'
  rw [hr, hb] at hbs
  cases hbs
  have hn' : a.toNat + F ≤ 2 ^ 64 := hn
  have he : a.toNat + o < 2 ^ 64 := by omega
  rw [Sym.inRange_iff (NativeRustcVm.NoWrap.sub hn ho), toNat_add_ofNat' he]
  omega

theorem Frame.window [Kraken.Labels] {m0 m m' : MachineData} {F S o n : Nat} {slots : List (Nat × XReg)}
    {R : BitVec 64 → Prop} {rs : List (BitVec 64 × Nat)} {A B : SState}
    (h : Frame m0 F S slots R m) (hS : StackOk m0 S) (hF : F ≤ S)
    (ha : Match (Env.ofMachine m rs) A m) (hb : Match (Env.ofMachine m rs) B m')
    (hwf : (Env.ofMachine m rs).WF) (ho : o + n ≤ F)
    (hs : SameOutside m.dmem m'.dmem (InRange (atOff (fb m0 F) o) n))
    (hk : keepsAll A { B with mem := [] } (calleeRegs.filter fun r ↦ !inSlots slots r) = true)
    (hslot : ∀ q ∈ slots, o + n ≤ q.1 ∧ q.1 + 8 ≤ F) :
    Frame m0 F S slots R m' :=
  h.block ha hb hwf hs hk (fun _ hw ↦ Or.inr (frame_range hS hF ho hw))
    (fun o' r hr i hi ↦ by
      obtain ⟨hlo, hhi⟩ := hslot (o', r) hr
      exact frame_disjoint hS hF ho (by omega) (Or.inr (by omega)))

/-- A call returning into a scratch slot, before all saved registers. -/
theorem Frame.callScratch {m0 m m' : MachineData} {F S C o : Nat} {slots : List (Nat × XReg)}
    {R : BitVec 64 → Prop} (h : Frame m0 F S slots R m) (hS : StackOk m0 S)
    (hF : F + C ≤ S) (ho : o + 24 ≤ F)
    (hs : Changes m m' C (atOff (fb m0 F) o) 24) (hv : Saved m m')
    (hslot : ∀ q ∈ slots, o + 24 ≤ q.1 ∧ q.1 + 8 ≤ F) :
    Frame m0 F S slots R m' := by
  have hFS : F ≤ S := by omega
  refine h.afterCall hS hF hs hv (fun q hq ↦ (hslot q hq).2)
    (fun _ hw ↦ Or.inr (frame_range hS hFS ho hw)) ?_
  intro o' r hr i hi
  obtain ⟨hlo, hhi⟩ := hslot (o', r) hr
  exact frame_disjoint hS hFS ho (by omega) (Or.inr (by omega))

end
end NativeRustcVmArm.Arrays.ArrayFrame
