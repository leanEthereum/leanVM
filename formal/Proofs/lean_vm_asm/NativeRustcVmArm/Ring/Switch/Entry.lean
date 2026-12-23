module

public import Bridge.NativeRustcVmArm.Code.Vm.Memset.Names
public import Bridge.Elf.Arm.Spec.Mem
public import NativeRustcVmArm.Ring.Switch.Steps
public meta import NativeRustcVmArm.Ring.Frame
public meta import NativeRustcVmArm.Ring.Switch.Basic
public meta import NativeRustcVmArm.Ring.Switch.Exec

/-! `ring_switch` saves its registers and initializes the two sample buffers. -/

namespace NativeRustcVmArm.Ring.Switch

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Ring
open NativeRustcVm.Transcript NativeRustcVmArm.Vm.RingSwitch

@[expose] public section

/-- The state used across calls: the arguments in their saved registers and the transcript. -/
structure G1 (a : NativeRustcVm.Region) (s : TState) (m0 m : MachineData) : Prop where
  fr : SFr m0 m
  x19 : m.regs.getXReg .X19 = m0.regs.X2
  x20 : m.regs.getXReg .X20 = m0.regs.X1
  x21 : m.regs.getXReg .X21 = m0.regs.X0
  ts : TStateAt m.dmem (tA m0) a s

/-- The first challenge buffer begins at byte `8`. -/
def fOff : Nat := 8

/-- The second challenge buffer begins at byte `200`. -/
def gOff : Nat := 200

/-- The ring target's return slot begins at byte `392`. -/
def targetOff : Nat := 392

end

public section

variable {m0 : MachineData} {a : NativeRustcVm.Region} {s : TState}

section
variable [Labels]

/-- A local's bytes are mapped and do not wrap. -/
theorem local_readable (h : RingSwitchPre a s m0) {m : MachineData} (hf : SFr m0 m)
    {o n : Nat} (hle : o + n ≤ 464) : Readable m (off (fb m0) o) n :=
  ⟨fun i hi ↦ hf.kept _ (NativeRustcVm.Mapped.sub (frame_mapped h.1 frame_le) hle i hi),
    NativeRustcVm.NoWrap.sub (fbw h) hle⟩

/-- A local's address is above any callee's stack. -/
theorem local_offStack (h : RingSwitchPre a s m0) {m : MachineData} (hf : SFr m0 m)
    {o n N' : Nat} (ho : o < 464) (hle : 464 + N' ≤ ringSwitchStack) :
    OffStack m (off (fb m0) o) n N' := by
  have hN := hN h
  have hb := fbN h
  have hw := fbw h
  unfold NoWrap at hw
  unfold OffStack Apart
  rw [stackBelow_eq hf.sp (by omega), base_toNat (by omega), NativeRustcVm.toNat_add_ofNat (by omega)]
  exact Or.inr (by omega)

/-- A local is apart from a region that is apart from the entire frame. -/
theorem local_apart (h : RingSwitchPre a s m0) {o n : Nat} (ho : o < 464) (hle : o + n ≤ 464)
    {b : BitVec 64} {k : Nat} (ha : Apart (fb m0) 464 b k) :
    Apart (off (fb m0) o) n b k := by
  have hw := fbw h
  unfold NoWrap at hw
  exact NativeRustcVm.Apart.mono ha (by rw [NativeRustcVm.toNat_add_ofNat (by omega)]; omega)
    (by rw [NativeRustcVm.toNat_add_ofNat (by omega)]; omega) le_rfl le_rfl

/-- A byte of a local is a byte of the stack. -/
theorem local_within (h : RingSwitchPre a s m0) {o n : Nat} (ho : o < 464) (hle : o + n ≤ 464)
    {q : BitVec 64} (hq : InRange (off (fb m0) o) n q) : Within m0 q := by
  have hN := hN h
  have hf := frame_le
  have hb := fbN h
  have hw := fbw h
  unfold NoWrap at hw
  rw [Sym.inRange_iff (NativeRustcVm.NoWrap.sub (fbw h) hle),
    NativeRustcVm.toNat_add_ofNat (by omega)] at hq
  exact .inl ((Sym.inRange_iff (nw_stack h)).mpr (by rw [base_toNat hN]; omega))

/-- The frame survives a block without stores that keeps SP and its kept registers. -/
theorem framed_block {m m' : MachineData} (hf : SFr m0 m) {S : SState}
    (hm : Match (envM m0 m) midS m) (hm' : Match (envM m0 m) S m') (hwf : (envM m0 m).WF)
    (hs : S.sp = midS.sp) (hw : S.mem = [])
    (hk : keep.all (fun r ↦ S.reg r == midS.reg r) = true) : SFr m0 m' :=
  hf.ofBlock hm hm' hwf rfl hw hs (keep_ok hk (by native_decide))

end

variable [Host] {k : Nat}

theorem hb {ds : List Directive} {j : Nat} (h : ds.IsInfixAt code j) (hne : ds ≠ [])
    (hp : Placed code k) : ds.IsInfixAt Host.prog (k + j) := h.trans hp.1 hne

private theorem callZero (h : RingSwitchPre a s m0) {st : MachineState} {next : Int64}
    (hms : Spec (Labels.label NativeRustcVmArm.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    (hG : G1 a s m0 st.data) {o : Nat} (ho : o < 464) (hle : o + 192 ≤ 464)
    (hslots : ∀ p ∈ slots, p.1 + 8 ≤ 464 ∧ (p.1 + 8 ≤ o ∨ o + 192 ≤ p.1))
    (h0 : st.data.regs.X0.toBitVec = off (fb m0) o) (h2 : st.data.regs.X2.toNat = 192)
    (hpc : st.pc = Labels.label NativeRustcVmArm.Vm.Memset.entryLabel ∧ retOf st.data = next)
    {R : MachineState → Prop} (cont : ∀ m, G1 a s m0 m → Eventually (step1 Host.exe) R ⟨m, next⟩) :
    Eventually (step1 Host.exe) R st := by
  have hpre : MemsetPre st.data := by
    show Readable st.data st.data.regs.X0.toBitVec st.data.regs.X2.toNat
    rw [h0, h2]
    exact local_readable h hG.fr hle
  refine hG.fr.leafIn (hN h) (N' := 0) (lo := o) (n := 192) frame_le hle keep_cs hslots
    (outs_frame h) hms hpc hpre (fun _ q ↦ ⟨?_, q.2.2.2⟩) fun m hf q hcs ↦ ?_
  · exact NativeRustcVm.SameOutside.mono q.2.2.1 fun _ hq ↦ .inr (.inl (by rwa [h0, h2] at hq))
  · refine cont m ⟨hf, (hcs .X19 rfl).trans hG.x19, (hcs .X20 rfl).trans hG.x20,
      (hcs .X21 rfl).trans hG.x21, ?_⟩
    exact ts_keep h hG.ts q.2.2.2.2.2 q.2.2.1 fun _ hq ↦
      local_within h ho hle (by rwa [h0, h2] at hq)

/-- The prologue and the two `memset` calls. -/
theorem stepEntry (hp : Placed code k) (h : RingSwitchPre a s m0)
    (hms : Spec (Labels.label NativeRustcVmArm.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    {R : MachineState → Prop}
    (cont : ∀ m, G1 a s m0 m → Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b2Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m0, Host.addrOf (k + b0Offset)⟩ := by
  let env := envM m0 m0
  have hwf : env.WF :=
    Env.wf_of ⟨⟨frame_mapped h.1 frame_le, fbw h⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match env entryS m0 :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned h.1 frame_le (by native_decide), trivial⟩
      (by show m0.regs.SP.toBitVec = fb m0 + BitVec.ofNat 64 464; exact base_add_eq.symm)
      trivial trivial trivial trivial
  refine exec_then (hb b0_in_code (by simp [b0]) hp) run_b0 hwf hm fun st hm' hpc ↦ ?_
  have hf : SFr m0 st.data := Fr.ofPrologue (rs := []) (hN h) frame_le hm' hwf rfl
    (by native_decide) slots_le (by native_decide) (by native_decide)
  have prologue_within {S : SState} (_ : Match env S st.data)
      (hwrites : ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ 464)
      (q : BitVec 64) (hq : Written env S q) : Within m0 q := by
    obtain ⟨w, hw, b, F, hb, h1, h2⟩ := hq
    obtain ⟨hr, hle⟩ := hwrites w hw
    rw [hr] at hb
    change some (fb m0, 464) = some (b, F) at hb
    cases hb
    have hb' := fbN h
    have hF := frame_le
    have hN' := hN h
    exact .inl ((Sym.inRange_iff (nw_stack h)).mpr (by rw [base_toNat hN']; omega))
  have hG : G1 a s m0 st.data :=
    ⟨hf, reg_of hm' (v := .reg .X2) rfl rfl, reg_of hm' (v := .reg .X1) rfl rfl,
      reg_of hm' (v := .reg .X0) rfl rfl,
      ts_keep h h.2.2.1 (hm'.kept hwf) (hm'.sameOutside hwf) (prologue_within hm' (by native_decide))⟩
  have hnext : k + b0Offset + b0.length = k + b1Offset := by rw [Nat.add_assoc, b0_next]
  refine callZero h hms hG (o := fOff) (by native_decide) (by native_decide) (by native_decide)
    (hm'.regs .X0 (.ptr 0 8) rfl) (congrArg UInt64.toNat (reg_of hm' (r := .X2) (v := .lit 192) rfl rfl))
    (by simpa only [PcOk, hnext] using hpc) fun m hG ↦ ?_
  have hwf := envM_wf h hG.fr
  have hm := matchM h hG.fr
  refine exec_then (hb b1_in_code (by simp [b1]) hp) run_b1 hwf hm fun st hm' hpc ↦ ?_
  have hf := framed_block hG.fr hm hm' hwf rfl rfl (by native_decide)
  have hd := hm'.dmem_eq hwf rfl
  have hg : G1 a s m0 st.data :=
    ⟨hf, (Match.reg_eq hm hm' (r := .X19) rfl rfl).trans hG.x19,
      (Match.reg_eq hm hm' (r := .X20) rfl rfl).trans hG.x20,
      (Match.reg_eq hm hm' (r := .X21) rfl rfl).trans hG.x21, by rw [hd]; exact hG.ts⟩
  have hnext : k + b1Offset + b1.length = k + b2Offset := by rw [Nat.add_assoc, b1_next]
  exact callZero h hms hg (o := gOff) (by native_decide) (by native_decide) (by native_decide)
    (hm'.regs .X0 (.ptr 0 200) rfl) (congrArg UInt64.toNat (reg_of hm' (r := .X2) (v := .lit 192) rfl rfl))
    (by simpa only [PcOk, hnext] using hpc) cont

end

end NativeRustcVmArm.Ring.Switch
