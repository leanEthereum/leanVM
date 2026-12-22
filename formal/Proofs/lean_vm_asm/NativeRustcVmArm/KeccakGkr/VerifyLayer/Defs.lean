module

public import NativeRustcVmArm.KeccakGkr.VerifyLayer.Exec
public import NativeRustcVmArm.KeccakGkr.VerifyLayer.FrontModel
public import NativeRustcVmArm.Spec.KeccakGkr
public import NativeRustcVmArm.Bus.GkrCommon

/-! Addresses, memory bounds, and the frame of the pinned `verify_layer`. -/
namespace NativeRustcVmArm.KeccakGkr.VerifyLayer

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeVm.Model
open NativeRustcVm (Region)
open NativeRustcVm.Transcript (tstateBytes TStateAt)
open NativeRustcVm.KeccakGkr (claimBytes scratchBytes weightsOff rowsOff)
open NativeRustcVmArm.Sumcheck (Ctx At)
open NativeRustcVmArm.Bus.Gkr (ctx_of)

@[expose] public section

abbrev tA (m : MachineData) := m.regs.X0.toBitVec
abbrev cA (m : MachineData) := m.regs.X3.toBitVec
abbrev sA (m : MachineData) := m.regs.X4.toBitVec
abbrev loc (m : MachineData) (o : Nat) := base m frameBytes + BitVec.ofNat 64 o

/-- The prologue's save area, above its 3808 bytes of locals. -/
def slots : List (Nat × XReg) :=
  [(3808, .X29), (3816, .X30), (3824, .X28), (3832, .X27), (3840, .X26), (3848, .X25),
    (3856, .X24), (3864, .X23), (3872, .X22), (3880, .X21), (3888, .X20), (3896, .X19)]

/-- The only writes outside the stack. -/
def outs (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (tA m) tstateBytes q ∨ InRange (cA m) claimBytes q ∨
    InRange (sA m + BitVec.ofNat 64 weightsOff) (rowsOff - weightsOff) q

abbrev Body (m0 m : MachineData) : Prop := Fr m0 frameBytes verifyLayerStack slots [] (outs m0) m

abbrev runL (s : TState) (c : KeccakClaimW) (m : MachineData) : Option (KeccakClaimW × TState) :=
  (verifyKeccakLayer m.regs.X1.toNat m.regs.X2.toNat c).run s

def Goal [Labels] (a : Region) (s : TState) (c : KeccakClaimW) (m : MachineData)
    (st : MachineState) : Prop := st.pc = retOf m ∧ VerifyLayerPost a s c m st.data

end

public section

theorem bounds_frame : frameBytes ≤ verifyLayerStack := by native_decide

theorem slots_hi : ∀ p ∈ slots, p.1 + 8 ≤ frameBytes := by native_decide

theorem slots_lo {o n : Nat} (h : o + n ≤ localBytes) :
    ∀ p ∈ slots, o + n ≤ p.1 ∧ p.1 + 8 ≤ frameBytes := fun p hp ↦
  ⟨Nat.le_trans h ((by decide : ∀ q ∈ slots, localBytes ≤ q.1) p hp), slots_hi p hp⟩

/-- Embed a subrange without wrapping either end. -/
theorem range_sub {b : BitVec 64} {o n N : Nat} (hnw : NativeRustcVm.NoWrap b N)
    (h : o + n ≤ N) {q : BitVec 64} (hq : InRange (b + BitVec.ofNat 64 o) n q) : InRange b N q := by
  obtain ⟨i, hi, rfl⟩ := NativeRustcVm.InRange.exists hq
  rw [NativeRustcVm.addr_add_add]
  exact NativeRustcVm.inRange_add (by omega) (by unfold NativeRustcVm.NoWrap at hnw; omega)

section
variable [Labels] {a : Region} {s : TState} {c : KeccakClaimW} {m0 m : MachineData}

abbrev writable (m : MachineData) : List Region :=
  [⟨tA m, tstateBytes⟩, ⟨cA m, claimBytes⟩, ⟨sA m, scratchBytes⟩]

abbrev readonly (a : Region) : List Region :=
  [a, rcRegion, projectRegion, rhoRegion, embedRegion, yInvRegion]

theorem pre_areas (h : VerifyLayerPre a s c m0) :
    Areas m0 verifyLayerStack (writable m0) (readonly a) := h.2.2.2.2.2.2.2.2.2.2

theorem pre_ts (h : VerifyLayerPre a s c m0) : TStateAt m0.dmem (tA m0) a s := h.2.2.2.2.2.1

theorem pre_claim (h : VerifyLayerPre a s c m0) : NativeRustcVm.KeccakGkr.ClaimAt m0.dmem (cA m0) c :=
  h.2.2.2.2.2.2.1

theorem pre_weights (h : VerifyLayerPre a s c m0) :
    NativeRustcVm.KeccakGkr.WeightsAt m0.dmem (layerInputWeights m0) c := h.2.2.2.2.2.2.2.1

theorem pre_step (h : VerifyLayerPre a s c m0) : m0.regs.X2.toNat < 12 := h.2.2.2.2.2.2.2.2.1

theorem pre_seg (h : VerifyLayerPre a s c m0) : SegmentsFit m0.regs.X1.toNat c := h.2.2.2.2.2.2.2.2.2.1


/-- A writable area and the entire stack are apart. -/
theorem ws_stack (h : VerifyLayerPre a s c m0) {w : Region} (hw : w ∈ writable m0) :
    Apart w.addr w.size (stackBelow m0 verifyLayerStack) verifyLayerStack := by
  have hd := (pre_areas h).2.1
  rw [stackRegion, NativeRustcVm.disjoint_cons_iff] at hd
  exact (hd.1 w hw).symm

theorem ws_ok (h : VerifyLayerPre a s c m0) {w : Region} (hw : w ∈ writable m0) : w.Ok m0.dmem :=
  (pre_areas h).1 w (List.mem_append_left _ hw)

theorem ro_ok (h : VerifyLayerPre a s c m0) {r : Region} (hr : r ∈ readonly a) : r.Ok m0.dmem :=
  (pre_areas h).1 r (List.mem_append_right _ hr)

theorem ws_ro (h : VerifyLayerPre a s c m0) {w r : Region} (hw : w ∈ writable m0) (hr : r ∈ readonly a) :
    Apart w.addr w.size r.addr r.size := (pre_areas h).2.2 w (.tail _ hw) r hr

/-- A layer output is in one of the writable entry areas. -/
theorem out_ws (h : VerifyLayerPre a s c m0) {q : BitVec 64} (hq : outs m0 q) :
    ∃ w ∈ writable m0, InRange w.addr w.size q := by
  rcases hq with ht | hc | hs
  · exact ⟨⟨tA m0, tstateBytes⟩, List.mem_cons_self, ht⟩
  · exact ⟨⟨cA m0, claimBytes⟩, .tail _ List.mem_cons_self, hc⟩
  · have hn := (ws_ok h (w := ⟨sA m0, scratchBytes⟩) (by simp)).2
    exact ⟨⟨sA m0, scratchBytes⟩, by simp,
      range_sub hn (show weightsOff + (rowsOff - weightsOff) ≤ scratchBytes by native_decide) hs⟩

theorem ro_stack (h : VerifyLayerPre a s c m0) {r : Region} (hr : r ∈ readonly a) :
    Apart r.addr r.size (stackBelow m0 verifyLayerStack) verifyLayerStack :=
  ((pre_areas h).2.2 (stackRegion m0 verifyLayerStack) List.mem_cons_self r hr).symm

theorem ctx (h : VerifyLayerPre a s c m0) : Ctx m0 (tA m0) a verifyLayerStack frameBytes :=
  ctx_of h.1 h.2.1 (pre_ts h)
    ⟨ws_stack h (w := ⟨tA m0, tstateBytes⟩) (by simp),
      ro_stack h (r := a) (by simp),
      ws_ro h (w := ⟨tA m0, tstateBytes⟩) (r := rcRegion) (by simp) (by simp)⟩ bounds_frame rfl

theorem outs_not_frame (h : VerifyLayerPre a s c m0) :
    ∀ q, outs m0 q → ¬InRange (base m0 frameBytes) frameBytes q := by
  intro q hq hf
  obtain ⟨w, hw, hq⟩ := out_ws h hq
  exact NativeRustcVm.Apart.not_inRange (ws_stack h hw) (ws_ok h hw).2
    (Bus.stack_noWrap h.1) hq ((ctx h).inRange_frame hf)

theorem outs_not_ro (h : VerifyLayerPre a s c m0) {r : Region} (hr : r ∈ readonly a) :
    ∀ q, outs m0 q → ¬InRange r.addr r.size q := by
  intro q hq
  obtain ⟨w, hw, hq⟩ := out_ws h hq
  exact NativeRustcVm.Apart.not_inRange (ws_ro h hw hr) (ws_ok h hw).2 (ro_ok h hr).2 hq

theorem Body.at_ (h : VerifyLayerPre a s c m0) (hb : Body m0 m) : At m0 frameBytes m :=
  Bus.Gkr.Fr.at_ (ctx h) hb (outs_not_ro h (r := rcRegion) (by simp))

theorem wf_fr (h : VerifyLayerPre a s c m0) (hb : Body m0 m) :
    (Env.ofMachine m [(base m0 frameBytes, frameBytes)]).WF := Bus.wf_frame h.1 bounds_frame hb.kept

theorem match_fr (h : VerifyLayerPre a s c m0) (hb : Body m0 m) :
    Match (Env.ofMachine m [(base m0 frameBytes, frameBytes)]) frS m :=
  Bus.match_frame h.1 bounds_frame (by native_decide) hb.sp

theorem Body.block (h : VerifyLayerPre a s c m0) (hb : Body m0 m) {m' : MachineData} {S : SState}
    (hm : Match (Env.ofMachine m [(base m0 frameBytes, frameBytes)]) S m') (hsp : S.sp = frS.sp)
    (hw : ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ localBytes) : Body m0 m' := by
  refine Fr.ofBlockW hb (match_fr h hb) hm (wf_fr h hb) rfl hsp (fun _ hr ↦ by cases hr)
    rfl bounds_frame h.1.2.1 slots_hi fun w hw' ↦ ?_
  obtain ⟨hr, hn⟩ := hw w hw'
  exact .inl ⟨hr, Nat.le_trans hn (by native_decide), fun p hp ↦ .inl ((slots_lo hn p hp).1)⟩

end

/-- Lift the footprint of a callee writing one local and/or an output. -/
theorem call_foot [Host] {a : Region} {s : TState} {c : KeccakClaimW} {m0 : MachineData}
    (h : VerifyLayerPre a s c m0) {st : MachineState} (hb : Body m0 st.data) {l : Label}
    {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} {N o n : Nat}
    (hn : frameBytes + N ≤ verifyLayerStack) (hon : o + n ≤ localBytes)
    {X : BitVec 64 → Prop} (hx : ∀ q, X q → outs m0 q ∨ InRange (loc m0 o) n q)
    (hs : Spec (Labels.label l) P Q) {next : Int64}
    (hpc : st.pc = Labels.label l ∧ retOf st.data = next) (hp : P st.data)
    {R : MachineState → Prop}
    (hq : ∀ m', Q st.data m' →
      SameOutside st.data.dmem m'.dmem (fun q ↦ InRange (stackBelow st.data N) N q ∨ X q) ∧ Saved st.data m')
    (cont : ∀ m', Body m0 m' → Q st.data m' →
      (∀ r, calleeSaved r = true → m'.regs.getXReg r = st.data.regs.getXReg r) →
      SameOutside st.data.dmem m'.dmem (fun q ↦ InRange (stackBelow st.data N) N q ∨ X q) →
      Eventually (step1 Host.exe) R ⟨m', next⟩) : Eventually (step1 Host.exe) R st :=
  Bus.Gkr.Fr.callLocal hb h.1.2.1 hn (fun _ hr ↦ by cases hr) (slots_lo hon)
    (hon.trans (by native_decide)) (outs_not_frame h) hx hs hpc hp hq cont

end
end NativeRustcVmArm.KeccakGkr.VerifyLayer
