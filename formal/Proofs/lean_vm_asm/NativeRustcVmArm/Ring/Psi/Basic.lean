module

public import NativeRustcVmArm.Ring.Frame
public import NativeRustcVmArm.Ring.Psi.Exec
public import NativeRustcVmArm.Spec.Ring
public import NativeRustcVm.Ring.Math
public import NativeRustcVmArm.KeccakGkr.Common

namespace NativeRustcVmArm.Ring.Psi

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Ring NativeRustcVm

@[expose] public section

abbrev dst (m0 : MachineData) := m0.regs.X0.toBitVec
abbrev val (m0 : MachineData) := m0.regs.X1.toBitVec
abbrev src (m0 : MachineData) := m0.regs.X2.toBitVec
abbrev fb (m0 : MachineData) := base m0 112
abbrev tmp (m0 : MachineData) := fb m0 + BitVec.ofNat 64 8

def slots : List (Nat × XReg) :=
  [(32, .X30), (40, .X27), (48, .X26), (56, .X25), (64, .X24), (72, .X23),
    (80, .X22), (88, .X21), (96, .X20), (104, .X19)]
def keep : List XReg := [.X28, .X29]

def outs (m0 : MachineData) (q : BitVec 64) : Prop := NativeRustcArm.InRange (val m0) 24 q

abbrev PFr (m0 m : MachineData) := Fr m0 112 ringPsiStack slots keep (outs m0) m

structure Mid (m0 m : MachineData) : Prop where
  fr : PFr m0 m
  x19 : m.regs.getXReg .X19 = m0.regs.X0
  x20 : m.regs.getXReg .X20 = m0.regs.X1
  x21 : m.regs.getXReg .X21 = m0.regs.X2

abbrev vOf (m0 : MachineData) := ewOf m0.dmem (val m0)
abbrev gE (m0 : MachineData) (j : Nat) := ewOf m0.dmem (src m0 + BitVec.ofNat 64 (24 * j))

def power (m0 : MachineData) : Nat → EW
  | 0 => vOf m0
  | n + 1 => (power m0 n).square

abbrev term (m0 : MachineData) (j : Nat) := gE m0 j * power m0 j

abbrev env0 (m0 : MachineData) := Env.ofMachine m0 [(fb m0, 112)]
abbrev envM (m0 m : MachineData) := Env.ofMachine m [(fb m0, 112), (val m0, 24)]
abbrev envX (m0 m : MachineData) := Env.ofMachine m [(fb m0, 112), (dst m0, 24)]

end

public section

variable {m0 m : MachineData}

theorem stack_le (hp : RingPsiPre m0) : ringPsiStack ≤ m0.regs.SP.toNat := hp.1.2.1

theorem fb_ok (hp : RingPsiPre m0) : Readable m0 (fb m0) 112 :=
  ⟨frame_mapped hp.1 (by native_decide), base_noWrap (Nat.le_trans (by native_decide) (stack_le hp))⟩

theorem apart_fb (hp : RingPsiPre m0) {a n} (h : OffStack m0 a n ringPsiStack) :
    NativeRustcArm.Apart a n (fb m0) 112 := apart_frame (stack_le hp) (by native_decide) h

theorem outs_off (hp : RingPsiPre m0) {q} (hq : outs m0 q) : ¬NativeRustcArm.InRange (fb m0) 112 q := by
  intro hf
  exact Apart.not_inRange (apart_fb hp hp.2.2.1.2) hp.2.2.1.1.2 (fb_ok hp).2 hq hf

theorem tmp_arg (hp : RingPsiPre m0) (h : PFr m0 m) {N : Nat} (hN : 112 + N ≤ ringPsiStack) :
    Readable m (tmp m0) 24 ∧ OffStack m (tmp m0) 24 N := by
  have ho := (fb_ok hp).2
  have hfb := base_toNat (m0 := m0) (F := 112) (Nat.le_trans (by native_decide) (stack_le hp))
  refine ⟨⟨fun i hi ↦ h.kept _ (Mapped.sub (fb_ok hp).1 (by decide : 8 + 24 ≤ 112) i hi),
    NoWrap.sub ho (by native_decide)⟩, ?_⟩
  rw [OffStack, stackBelow_eq h.sp (by have := stack_le hp; omega)]
  apply Or.inr
  rw [base_toNat (by have := stack_le hp; omega), NativeRustcVm.toNat_add_ofNat (by unfold NativeRustcArm.NoWrap at ho; omega), hfb]
  have := stack_le hp
  omega

theorem ext_arg (hp : RingPsiPre m0) (h : PFr m0 m) {a : BitVec 64} {M o n N : Nat}
    (hr : Readable m0 a M) (ha : OffStack m0 a M ringPsiStack) (hle : o + n ≤ M)
    (hN : 112 + N ≤ ringPsiStack) (hn : 0 < n) :
    Readable m (a + BitVec.ofNat 64 o) n ∧ OffStack m (a + BitVec.ofNat 64 o) n N := by
  refine ⟨⟨fun i hi ↦ h.kept _ (Mapped.sub hr.1 hle i hi), NoWrap.sub hr.2 hle⟩, ?_⟩
  have ha' := h.apart (stack_le hp) ha hN
  unfold OffStack NativeRustcArm.Apart at *
  have hw := hr.2
  unfold NativeRustcArm.NoWrap at hw
  rw [NativeRustcVm.toNat_add_ofNat (by omega : a.toNat + o < 2 ^ 64)]
  omega

theorem g_at (hp : RingPsiPre m0) (h : PFr m0 m) {j : Nat} (hj : j < 8) :
    EWAt m.dmem (src m0 + BitVec.ofNat 64 (24 * j)) (gE m0 j) := by
  have hg : Readable m0 (src m0) 192 := hp.2.2.2.1.1
  have ga : OffStack m0 (src m0) 192 ringPsiStack := hp.2.2.2.1.2
  have hvg : NativeRustcArm.Apart (val m0) 24 (src m0) 192 := hp.2.2.2.2.1
  apply BytesAt.of_sameOutside
    (ewAt_of_mapped (Mapped.sub hg.1 (by omega : 24 * j + 24 ≤ 192))) h.same
  intro i hi hq
  rw [length_ewBytes] at hi
  rw [addr_add_add] at hq
  rcases hq with hq | hq
  · exact Apart.not_inRange_add ga hg.2 (base_noWrap (stack_le hp)) (by omega) hq
  · exact Apart.not_inRange_add hvg.symm hg.2 hp.2.2.1.1.2 (by omega) hq

end

end NativeRustcVmArm.Ring.Psi
