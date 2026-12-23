module

public import NativeRustcVmArm.Ring.Track
public import NativeRustcVmArm.Ring.Switch.Exec
public import NativeRustcVmArm.Spec.Ring
public import NativeRustcVm.Ring.Math
public import NativeRustcVm.Arrays.ReadLemmas
public import NativeRustcVm.Transcript.Update
public meta import NativeRustcVmArm.Spec.Ring

/-!
# `ring_switch`: its frame and the entry's facts

From the entry state `m0` (the `TState` at X0, `s` at X1, the `RingW` at X2): the frame (`SFr`:
464 bytes, X19 to X21, X29 and X30 saved from byte `416`), its outputs (the `RingW`, the `TState`),
the entry's facts, and the frame's symbolic environment.
-/

namespace NativeRustcVmArm.Ring.Switch

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Ring
open NativeRustcVm.Transcript

@[expose] public section

/-- The saved registers' slots. -/
def slots : List (Nat × XReg) :=
  [(416, .X29), (432, .X30), (440, .X21), (448, .X20), (456, .X19)]

/-- The callee-saved registers the prologue does not save. -/
def keep : List XReg := [.X22, .X23, .X24, .X25, .X26, .X27, .X28]

/-- The `TState`'s, `s`'s and the `RingW`'s addresses. -/
def tA (m0 : MachineData) : BitVec 64 := m0.regs.X0.toBitVec
def sA (m0 : MachineData) : BitVec 64 := m0.regs.X1.toBitVec
def oA (m0 : MachineData) : BitVec 64 := m0.regs.X2.toBitVec

/-- The outputs: the `RingW`, the `TState`. -/
def outs (m0 : MachineData) (q : BitVec 64) : Prop :=
  InRange (oA m0) ringWBytes q ∨ InRange (tA m0) tstateBytes q

/-- The frame. -/
abbrev SFr (m0 m : MachineData) : Prop := Fr m0 464 ringSwitchStack slots keep (outs m0) m

/-- The frame's base. -/
abbrev fb (m0 : MachineData) : BitVec 64 := base m0 464

/-- The environment of the code between the calls: the frame. -/
abbrev envM (m0 m : MachineData) : Env := Env.ofMachine m [(fb m0, 464)]

end

public section

variable {m0 : MachineData} {a : NativeRustcVm.Region} {s : TState}

theorem frame_le : 464 ≤ ringSwitchStack := Nat.le_add_right _ _

theorem slots_le : ∀ p ∈ slots, p.1 + 8 ≤ 464 := by native_decide

theorem slots_ge : ∀ p ∈ slots, 416 ≤ p.1 := by native_decide

theorem keep_cs : ∀ r ∈ keep, calleeSaved r = true := by native_decide

section
variable [Labels] (h : RingSwitchPre a s m0)
include h

theorem hN : ringSwitchStack ≤ m0.regs.SP.toNat := h.1.2.1

theorem fbN : (fb m0).toNat = m0.regs.SP.toNat - 464 :=
  base_toNat (Nat.le_trans frame_le (hN h))

theorem fbw : NoWrap (fb m0) 464 := base_noWrap (Nat.le_trans frame_le (hN h))

theorem t_frame : Apart (tA m0) tstateBytes (fb m0) 464 :=
  apart_frame (hN h) frame_le h.2.2.2.1.1

theorem o_frame : Apart (oA m0) ringWBytes (fb m0) 464 :=
  apart_frame (hN h) frame_le h.2.2.2.2.1.2.2.2.2.1

theorem w_frame : Apart a.addr a.size (fb m0) 464 :=
  apart_frame (hN h) frame_le h.2.2.2.1.2.1

theorem o_noWrap : NoWrap (oA m0) ringWBytes := h.2.2.2.2.1.2.1

theorem t_noWrap : NoWrap (tA m0) tstateBytes := h.2.2.1.footprint.1.2

/-- The outputs are apart from the frame. -/
theorem outs_frame : ∀ q, outs m0 q → ¬InRange (fb m0) 464 q := by
  rintro q (hq | hq)
  · exact NativeRustcVm.Apart.not_inRange (o_frame h) (o_noWrap h) (fbw h) hq
  · exact NativeRustcVm.Apart.not_inRange (t_frame h) (t_noWrap h) (fbw h) hq

end

theorem envM_wf [Labels] (h : RingSwitchPre a s m0) {m : MachineData} (hfr : SFr m0 m) :
    (envM m0 m).WF :=
  Env.wf_of ⟨⟨fun i hi ↦ hfr.kept _ (frame_mapped h.1 (by native_decide) i hi), fbw h⟩, trivial⟩
    (List.pairwise_singleton _ _)

theorem matchM [Labels] (h : RingSwitchPre a s m0) {m : MachineData} (hfr : SFr m0 m) :
    Match (envM m0 m) midS m :=
  match_ofMachine ⟨rfl, fun _ ↦ frame_aligned h.1 (by native_decide) (by native_decide), trivial⟩
    (by rw [hfr.sp]; simp [Sym.eval]) trivial trivial trivial trivial

theorem reg_of [Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) {r : XReg}
    {v : Sym} (h : S.reg r = some v) {w : UInt64} (hv : v.eval env = w.toBitVec) :
    m.regs.getXReg r = w :=
  UInt64.toBitVec_inj.mp ((hm.regs r v h).trans hv)

/-! ## Reading elements -/

theorem ewsOf_drop (d : Mem 64) (b : BitVec 64) (n k : Nat) :
    (NativeRustcVm.ewsOf d b (k + n)).drop k =
      NativeRustcVm.ewsOf d (b + BitVec.ofNat 64 (24 * k)) n := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_drop, NativeRustcVm.getElem_ewsOf]
  rw [NativeRustcVm.addr_add_add, Nat.mul_add]

end

end NativeRustcVmArm.Ring.Switch
