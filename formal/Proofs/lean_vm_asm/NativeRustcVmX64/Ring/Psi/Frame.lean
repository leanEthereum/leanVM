module

public import NativeRustcVmX64.Transcript.Glue
public import NativeRustcVmX64.Transcript.Frame
public import NativeRustcVmX64.Arrays.Common
public import NativeRustcVmX64.Spec.Ring
public import NativeRustcVm.Ring.Math

/-! Caller frames for the ring arithmetic: callees may write their private stack and selected
results, but may not overwrite the caller's saved register slots or return address. -/
namespace NativeRustcVmX64.Ring.LeafFrame

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript
open NativeRustcVm.Transcript (off off_add off_zero toNat_off inRange_off_iff inRange_off_self)
open NativeRustcVm (EWAt ewOf Mapped)
open NativeVm.Model (EW)

@[expose] public section

abbrev StackWrites (m : MachineData) (n : Nat) := InRange (stackBelow m n) n
abbrev Own (m : MachineData) (n : Nat) (W : BitVec 64 → Prop) (q : BitVec 64) :=
  W q ∨ StackWrites m n q

structure Body (m0 : MachineData) (F N : Nat) (slots : Slots) (W : BitVec 64 → Prop)
    (o : Nat) (d : MachineData) : Prop where
  frame : Frame m0 F slots o d
  same : SameOutside m0.dmem d.dmem (Own m0 N W)

/-- Callees may write the usable locals below `L`, or an allowed external result. -/
structure CallArea (m0 : MachineData) (F N L : Nat) (W : BitVec 64 → Prop)
    (R : BitVec 64 → Prop) : Prop where
  own : ∀ q, R q → Own m0 N W q
  spared : ∀ i, L ≤ i → i < F + 8 → ¬ R (off (stackBelow m0 F) i)

end

public section

variable {m0 d d' : MachineData} {F N L : Nat} {slots : Slots} {W : BitVec 64 → Prop}

/-- A region of the frame below the saved slots, or an external result apart from the frame. -/
theorem localArea (h : StackOk m0 N) (hle : F ≤ N) {o n : Nat} (hL : L ≤ F) (hn : o + n ≤ L) :
    CallArea m0 F N L W (InRange (off (stackBelow m0 F) o) n) := by
  have hw := frame_noWrap h hle
  refine ⟨fun q hq ↦ Or.inr ?_, fun i hi hi' hq ↦ ?_⟩
  · have hbF := stackBelow_toNat (m := m0) (n := F) (by have := h.1; omega)
    have hbN := stackBelow_toNat (m := m0) (n := N) h.1
    have ho : (off (stackBelow m0 F) o).toNat = (stackBelow m0 F).toNat + o :=
      toNat_off (by unfold NativeRustcVm.NoWrap at hw; omega)
    have hh := h.2.1
    rw [Sym.inRange_iff (by rw [ho]; unfold NativeRustcVm.NoWrap at hw; omega), ho, hbF] at hq
    change InRange (stackBelow m0 N) N q
    have hN := h.1
    rw [Sym.inRange_iff (x := stackBelow m0 N) (n := N) (by rw [hbN]; omega), hbN]
    omega
  · change NativeRustcVm.InRange (off (stackBelow m0 F) o) n (off (stackBelow m0 F) i) at hq
    rw [inRange_off_iff (by unfold NativeRustcVm.NoWrap at hw; omega)
      (by unfold NativeRustcVm.NoWrap at hw; omega)] at hq
    omega

theorem externalArea (h : StackOk m0 N) (hle : F ≤ N) {a : BitVec 64} {n : Nat}
    (hn : NoWrap a n) (ha : OffStack m0 a n N) (ho : ∀ q, InRange a n q → W q) :
    CallArea m0 F N L W (InRange a n) :=
  ⟨fun q hq ↦ Or.inl (ho q hq), fun i _ hi hq ↦
    NativeRustcVm.Apart.not_inRange (apart_frame ha h.1 hle) hn (frame_noWrap h hle) hq
      (inRange_off_self hi (by have hw := frame_noWrap h hle; unfold NativeRustcVm.NoWrap at hw; omega))⟩

/-- The subcallee's private stack is within the budget and cannot reach this frame. -/
theorem calleeArea (h : StackOk m0 N) {C : Nat} (hc : F + C ≤ N)
    (hsp : rspOf d = stackBelow m0 F) : CallArea m0 F N L W (StackWrites d C) := by
  have hw := frame_noWrap h (by omega : F ≤ N)
  refine ⟨fun _ hq ↦ Or.inr (inRange_callee hsp h.2.1 h.1 hc hq).1, fun _ _ hi hq ↦ ?_⟩
  exact (inRange_callee hsp h.2.1 h.1 hc hq).2
    (inRange_off_self hi (by unfold NativeRustcVm.NoWrap at hw; omega))

theorem CallArea.union {R S : BitVec 64 → Prop} (h : CallArea m0 F N L W R)
    (hs : CallArea m0 F N L W S) : CallArea m0 F N L W (fun q ↦ R q ∨ S q) :=
  ⟨fun q hq ↦ hq.elim (h.own q) (hs.own q), fun i hi hi' hq ↦
    hq.elim (h.spared i hi hi') (hs.spared i hi hi')⟩

/-- The symbolic writes give an exact same-outside fact for the chosen regions. -/
theorem writesOutside [Kraken.Labels] {E : Env} {S : SState} (hm : Match E S d) (hwf : E.WF)
    {R : BitVec 64 → Prop}
    (permit : ∀ w ∈ S.mem, ∀ b sz, E.regions[w.r]? = some (b, sz) →
      ∀ p : BitVec 64, b.toNat + w.off ≤ p.toNat → p.toNat < b.toNat + w.off + w.n → R p) :
    SameOutside E.mem0 d.dmem R := by
  intro p hp
  apply hm.get?_mem0 hwf
  rintro ⟨w, hw, b, sz, hb, h1, h2⟩
  exact hp (permit w hw b sz hb p h1 h2)

/-- A block that writes only the first `n` frame bytes. -/
theorem lowFrame [Kraken.Labels] {G : MachineData} {rest : List (BitVec 64 × Nat)} {vals : Nat → BitVec 64}
    {ret : BitVec 64} {S : SState} {n : Nat}
    (hwf : (frameEnv m0 G F rest vals ret).WF) (hm : Match (frameEnv m0 G F rest vals ret) S d)
    (hn : n ≤ F + 8) (hw : ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ n) :
    SameOutside G.dmem d.dmem (InRange (stackBelow m0 F) n) :=
  sameOutside_low hwf hm (r := 0) rfl hn hw

theorem Body.block [Kraken.Labels] {rest : List (BitVec 64 × Nat)} {vals : Nat → BitVec 64} {ret : BitVec 64}
    {S : SState} {o o' : Nat} (h : Body m0 F N slots W o d)
    (hwf : (frameEnv m0 d F rest vals ret).WF) (hm : Match (frameEnv m0 d F rest vals ret) S d')
    (hs : MidOk F o' slots S = true) (hle : ∀ p ∈ slots, p.1 + 8 ≤ F)
    (hso : SameOutside d.dmem d'.dmem (Own m0 N W)) : Body m0 F N slots W o' d' :=
  ⟨h.frame.of_block hwf hm hs hle, fun q hq ↦ (hso q hq).trans (h.same q hq)⟩

theorem Body.call (h : Body m0 F N slots W 0 d) {R : BitVec 64 → Prop}
    (hR : CallArea m0 F N L W R) (hL : L ≤ F) (hs : Saved d d')
    (hsp : rspOf d' = rspOf d + 8#64) (hso : SameOutside d.dmem d'.dmem R)
    (hslots : ∀ p ∈ slots, L ≤ p.1 ∧ p.1 + 8 ≤ F) : Body m0 F N slots W 8 d' := by
  refine ⟨h.frame.call_slots hs hsp hso (fun p hp i hi ↦ ?_) (fun j hj ↦ ?_),
    fun q hq ↦ (hso q (fun h' ↦ hq (hR.own q h'))).trans (h.same q hq)⟩
  · obtain ⟨hl, hh⟩ := hslots p hp
    exact hR.spared _ (by omega) (by omega)
  · exact hR.spared _ (by omega) (by omega)

/-- Each address inside a mapped external argument is also outside the caller's stack. -/
theorem exteriorArg {a : BitVec 64} {n o k C : Nat} (h : StackOk m0 N) (hF : F + C ≤ N)
    (hf : Frame m0 F slots 0 d) (hm : NativeRustcVm.Mapped m0.dmem a n) (hn : NoWrap a n)
    (ha : OffStack m0 a n N) (hpos : 0 < k) (hk : o + k ≤ n) :
    Readable d (off a o) k ∧ OffStack d (off a o) k C := by
  refine ⟨⟨fun i hi ↦ hf.kept _ ?_, NativeRustcVm.NoWrap.sub hn hk⟩, ?_⟩
  · change (m0.dmem.get? (off a o + BitVec.ofNat 64 i)).isSome
    rw [off_add]
    exact hm (o + i) (by omega)
  · have hb := apart_callee ha (hf.sp.trans (off_zero _)) h.1 hF
    have ho : (off a o).toNat = a.toNat + o := toNat_off (by change a.toNat + n ≤ 2 ^ 64 at hn; omega)
    change Apart a n (stackBelow d C) (C + 8) at hb
    unfold OffStack Apart at *
    rw [ho]
    omega

/-- An initialized local argument lies above the callee's return-address slot. -/
theorem localArg {o k C : Nat} (h : StackOk m0 N) (hF : F + C ≤ N)
    (hf : Frame m0 F slots 0 d) (ho : 8 ≤ o) (hk : o + k ≤ F) :
    Readable d (off (stackBelow m0 F) o) k ∧ OffStack d (off (stackBelow m0 F) o) k C := by
  have hN := h.1
  have hsp := hf.sp.trans (off_zero _)
  have h₀ := frame_noWrap h (by omega : F ≤ N)
  refine ⟨⟨fun i hi ↦ hf.kept _ ?_, NativeRustcVm.NoWrap.sub h₀ (by omega)⟩, ?_⟩
  · change (m0.dmem.get? (off (stackBelow m0 F) o + BitVec.ofNat 64 i)).isSome
    rw [off_add]
    exact frame_mapped h (by omega) _ (by omega)
  · right
    rw [stackBelow_callee hsp (by omega)]
    have hbF := stackBelow_toNat (m := m0) (n := F) (by omega)
    have hbC := stackBelow_toNat (m := m0) (n := F + C) (by omega)
    rw [toNat_off (by unfold NativeRustcVm.NoWrap at h₀; omega), hbF, hbC]
    omega

theorem argEW {d : MachineData} {a : BitVec 64} {C : Nat}
    (h : Readable d a 24 ∧ OffStack d a 24 C) : EWArgOk d a C := ⟨h.1.1, h.1.2, h.2⟩

/-- Lift an `EW` through a change that misses its bytes. -/
theorem ewKeep {R : BitVec 64 → Prop} {a : BitVec 64} {x : EW}
    (h : EWAt d.dmem a x) (hs : SameOutside d.dmem d'.dmem R)
    (hm : ∀ i < 24, ¬ R (off a i)) : EWAt d'.dmem a x := by
  refine NativeRustcVm.BytesAt.of_sameOutside h hs (fun i hi ↦ hm i ?_)
  simpa only [NativeRustcVm.length_ewBytes] using hi

end
end NativeRustcVmX64.Ring.LeafFrame
