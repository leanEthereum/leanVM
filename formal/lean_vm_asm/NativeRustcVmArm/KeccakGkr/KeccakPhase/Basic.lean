module

public import NativeRustcVmArm.KeccakGkr.KeccakPhase.Exec
public import NativeRustcVmArm.KeccakGkr.Common
public import NativeRustcVmArm.Ring.Frame
public import NativeRustcVm.Tables.Same
public import NativeRustcVm.Transcript.Update

/-!
# `keccak_phase`: its frame and the entry's facts

From the entry state `m0` (the `TState` at X0, `logSteps` X1, the tables' evaluations at X2, the
scratch at X3, the `Scaled` at X4, the column claims at X5, the `KeccakOutW` at X6): the 496-byte
frame (`slots`, the callee-saved registers X27 and X28 kept; `verify_keccak`'s stack argument at
its base), the outputs (`wsOf`), the output lanes the code builds at the frame's `16` (`lanes`),
the regions as numbers (`Nums`).
-/

namespace NativeRustcVmArm.KeccakGkr.KeccakPhase

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Ring
open NativeRustcVm.Transcript
open NativeRustcVm.KeccakGkr (scratchBytes outBytes)
open NativeRustcVm.Field (scaledBytes)
open NativeRustcVm (Region InAny)
open LeanVM.Protocol.Verifier (keccakOut)

@[expose] public section

/-- The saved registers' slots. -/
def slots : List (Nat × XReg) :=
  [(416, .X29), (424, .X30), (432, .X26), (440, .X25), (448, .X24), (456, .X23), (464, .X22),
    (472, .X21), (480, .X20), (488, .X19)]

/-- The callee-saved registers the prologue does not save. -/
def keep : List XReg := [.X27, .X28]

/-- The regions written. -/
def wsOf (m0 : MachineData) : List Region :=
  [⟨m0.regs.X0.toBitVec, tstateBytes⟩, ⟨m0.regs.X3.toBitVec, scratchBytes⟩,
    ⟨m0.regs.X4.toBitVec, scaledBytes⟩, ⟨m0.regs.X5.toBitVec, NativeRustcVm.Layout.claimsBytes⟩,
    ⟨m0.regs.X6.toBitVec, outBytes⟩]

/-- The outputs. -/
def outs (m0 : MachineData) (q : BitVec 64) : Prop := InAny (wsOf m0) q

/-- The output lanes `keccak_phase` passes: `values`' from `keccakOut` on, zeros past its end. -/
def lanes (values : Array EW) : Array EW :=
  (Array.range 25).map fun lane ↦ values.getD (keccakOut + lane) 0

/-- The frame's base. -/
abbrev fb (m0 : MachineData) : BitVec 64 := base m0 496

/-- **The regions as numbers**: none wraps; the stack, the outputs and the regions read apart. -/
structure Nums [Labels] (a : Region) (m0 : MachineData) : Prop where
  hN : 7520 ≤ m0.regs.SP.toNat
  al : m0.regs.SP.toNat % 16 = 0
  tW : m0.regs.X0.toNat + 688 ≤ 2 ^ 64
  tS : m0.regs.X0.toNat + 688 ≤ m0.regs.SP.toNat - 7520 ∨ m0.regs.SP.toNat ≤ m0.regs.X0.toNat
  sW : m0.regs.X3.toNat + 205824 ≤ 2 ^ 64
  sS : m0.regs.X3.toNat + 205824 ≤ m0.regs.SP.toNat - 7520 ∨ m0.regs.SP.toNat ≤ m0.regs.X3.toNat
  dW : m0.regs.X4.toNat + 22528 ≤ 2 ^ 64
  dS : m0.regs.X4.toNat + 22528 ≤ m0.regs.SP.toNat - 7520 ∨ m0.regs.SP.toNat ≤ m0.regs.X4.toNat
  cW : m0.regs.X5.toNat + 97288 ≤ 2 ^ 64
  cS : m0.regs.X5.toNat + 97288 ≤ m0.regs.SP.toNat - 7520 ∨ m0.regs.SP.toNat ≤ m0.regs.X5.toNat
  oW : m0.regs.X6.toNat + 1608 ≤ 2 ^ 64
  oS : m0.regs.X6.toNat + 1608 ≤ m0.regs.SP.toNat - 7520 ∨ m0.regs.SP.toNat ≤ m0.regs.X6.toNat
  wW : a.addr.toNat + a.size ≤ 2 ^ 64
  wS : a.addr.toNat + a.size ≤ m0.regs.SP.toNat - 7520 ∨ m0.regs.SP.toNat ≤ a.addr.toNat
  eW : m0.regs.X2.toNat + 11808 ≤ 2 ^ 64
  eS : m0.regs.X2.toNat + 11808 ≤ m0.regs.SP.toNat - 7520 ∨ m0.regs.SP.toNat ≤ m0.regs.X2.toNat
  rcW : rcAddr.toNat + 192 ≤ 2 ^ 64
  rcS : rcAddr.toNat + 192 ≤ m0.regs.SP.toNat - 7520 ∨ m0.regs.SP.toNat ≤ rcAddr.toNat
  pjW : projectAddr.toNat + 128 ≤ 2 ^ 64
  pjS : projectAddr.toNat + 128 ≤ m0.regs.SP.toNat - 7520 ∨ m0.regs.SP.toNat ≤ projectAddr.toNat
  rhW : rhoAddr.toNat + 100 ≤ 2 ^ 64
  rhS : rhoAddr.toNat + 100 ≤ m0.regs.SP.toNat - 7520 ∨ m0.regs.SP.toNat ≤ rhoAddr.toNat
  t_s : m0.regs.X0.toNat + 688 ≤ m0.regs.X3.toNat ∨ m0.regs.X3.toNat + 205824 ≤ m0.regs.X0.toNat
  t_d : m0.regs.X0.toNat + 688 ≤ m0.regs.X4.toNat ∨ m0.regs.X4.toNat + 22528 ≤ m0.regs.X0.toNat
  t_c : m0.regs.X0.toNat + 688 ≤ m0.regs.X5.toNat ∨ m0.regs.X5.toNat + 97288 ≤ m0.regs.X0.toNat
  t_o : m0.regs.X0.toNat + 688 ≤ m0.regs.X6.toNat ∨ m0.regs.X6.toNat + 1608 ≤ m0.regs.X0.toNat
  s_d : m0.regs.X3.toNat + 205824 ≤ m0.regs.X4.toNat ∨ m0.regs.X4.toNat + 22528 ≤ m0.regs.X3.toNat
  s_c : m0.regs.X3.toNat + 205824 ≤ m0.regs.X5.toNat ∨ m0.regs.X5.toNat + 97288 ≤ m0.regs.X3.toNat
  s_o : m0.regs.X3.toNat + 205824 ≤ m0.regs.X6.toNat ∨ m0.regs.X6.toNat + 1608 ≤ m0.regs.X3.toNat
  d_c : m0.regs.X4.toNat + 22528 ≤ m0.regs.X5.toNat ∨ m0.regs.X5.toNat + 97288 ≤ m0.regs.X4.toNat
  d_o : m0.regs.X4.toNat + 22528 ≤ m0.regs.X6.toNat ∨ m0.regs.X6.toNat + 1608 ≤ m0.regs.X4.toNat
  c_o : m0.regs.X5.toNat + 97288 ≤ m0.regs.X6.toNat ∨ m0.regs.X6.toNat + 1608 ≤ m0.regs.X5.toNat
  t_w : m0.regs.X0.toNat + 688 ≤ a.addr.toNat ∨ a.addr.toNat + a.size ≤ m0.regs.X0.toNat
  t_e : m0.regs.X0.toNat + 688 ≤ m0.regs.X2.toNat ∨ m0.regs.X2.toNat + 11808 ≤ m0.regs.X0.toNat
  t_rc : m0.regs.X0.toNat + 688 ≤ rcAddr.toNat ∨ rcAddr.toNat + 192 ≤ m0.regs.X0.toNat
  t_pj : m0.regs.X0.toNat + 688 ≤ projectAddr.toNat ∨ projectAddr.toNat + 128 ≤ m0.regs.X0.toNat
  t_rh : m0.regs.X0.toNat + 688 ≤ rhoAddr.toNat ∨ rhoAddr.toNat + 100 ≤ m0.regs.X0.toNat
  s_w : m0.regs.X3.toNat + 205824 ≤ a.addr.toNat ∨ a.addr.toNat + a.size ≤ m0.regs.X3.toNat
  s_e : m0.regs.X3.toNat + 205824 ≤ m0.regs.X2.toNat ∨ m0.regs.X2.toNat + 11808 ≤ m0.regs.X3.toNat
  s_rc : m0.regs.X3.toNat + 205824 ≤ rcAddr.toNat ∨ rcAddr.toNat + 192 ≤ m0.regs.X3.toNat
  s_pj : m0.regs.X3.toNat + 205824 ≤ projectAddr.toNat ∨ projectAddr.toNat + 128 ≤ m0.regs.X3.toNat
  s_rh : m0.regs.X3.toNat + 205824 ≤ rhoAddr.toNat ∨ rhoAddr.toNat + 100 ≤ m0.regs.X3.toNat
  d_w : m0.regs.X4.toNat + 22528 ≤ a.addr.toNat ∨ a.addr.toNat + a.size ≤ m0.regs.X4.toNat
  d_e : m0.regs.X4.toNat + 22528 ≤ m0.regs.X2.toNat ∨ m0.regs.X2.toNat + 11808 ≤ m0.regs.X4.toNat
  d_rc : m0.regs.X4.toNat + 22528 ≤ rcAddr.toNat ∨ rcAddr.toNat + 192 ≤ m0.regs.X4.toNat
  d_pj : m0.regs.X4.toNat + 22528 ≤ projectAddr.toNat ∨ projectAddr.toNat + 128 ≤ m0.regs.X4.toNat
  d_rh : m0.regs.X4.toNat + 22528 ≤ rhoAddr.toNat ∨ rhoAddr.toNat + 100 ≤ m0.regs.X4.toNat
  c_w : m0.regs.X5.toNat + 97288 ≤ a.addr.toNat ∨ a.addr.toNat + a.size ≤ m0.regs.X5.toNat
  c_e : m0.regs.X5.toNat + 97288 ≤ m0.regs.X2.toNat ∨ m0.regs.X2.toNat + 11808 ≤ m0.regs.X5.toNat
  c_rc : m0.regs.X5.toNat + 97288 ≤ rcAddr.toNat ∨ rcAddr.toNat + 192 ≤ m0.regs.X5.toNat
  c_pj : m0.regs.X5.toNat + 97288 ≤ projectAddr.toNat ∨ projectAddr.toNat + 128 ≤ m0.regs.X5.toNat
  c_rh : m0.regs.X5.toNat + 97288 ≤ rhoAddr.toNat ∨ rhoAddr.toNat + 100 ≤ m0.regs.X5.toNat
  o_w : m0.regs.X6.toNat + 1608 ≤ a.addr.toNat ∨ a.addr.toNat + a.size ≤ m0.regs.X6.toNat
  o_e : m0.regs.X6.toNat + 1608 ≤ m0.regs.X2.toNat ∨ m0.regs.X2.toNat + 11808 ≤ m0.regs.X6.toNat
  o_rc : m0.regs.X6.toNat + 1608 ≤ rcAddr.toNat ∨ rcAddr.toNat + 192 ≤ m0.regs.X6.toNat
  o_pj : m0.regs.X6.toNat + 1608 ≤ projectAddr.toNat ∨ projectAddr.toNat + 128 ≤ m0.regs.X6.toNat
  o_rh : m0.regs.X6.toNat + 1608 ≤ rhoAddr.toNat ∨ rhoAddr.toNat + 100 ≤ m0.regs.X6.toNat

end

public section

theorem stack_eq : keccakPhaseStack = 7520 := by decide

theorem vk_stack_eq : verifyKeccakStack = 7024 := by decide

/-- The read regions of `keccak_phase`'s precondition. -/
abbrev rsOf [Labels] (a : Region) (m0 : MachineData) : List Region :=
  [a, ⟨m0.regs.X2.toBitVec, NativeRustcVm.Tables.tableEvalsBytes⟩, rcRegion, projectRegion,
    rhoRegion]

section
variable [Labels] {a : Region} {m0 : MachineData}

theorem nums_of (hS : StackOk m0 keccakPhaseStack)
    (hA : Areas m0 keccakPhaseStack (wsOf m0) (rsOf a m0)) : Nums a m0 := by
  have hN : 7520 ≤ m0.regs.SP.toNat := by have := hS.2.1; rw [stack_eq] at this; exact this
  have hsb : (stackBelow m0 keccakPhaseStack).toNat = m0.regs.SP.toNat - 7520 := by
    rw [stack_eq]; exact NativeRustcVm.toNat_sub_ofNat hN
  have ws : ∀ w ∈ wsOf m0, w.addr.toNat + w.size ≤ 2 ^ 64 ∧
      (w.addr.toNat + w.size ≤ m0.regs.SP.toNat - 7520 ∨ m0.regs.SP.toNat ≤ w.addr.toNat) := by
    intro w hw
    have h1 := Areas.apart_stack hA hw
    refine ⟨(Areas.ok hA (Or.inl hw)).2, ?_⟩
    unfold Apart at h1; rw [hsb, stack_eq] at h1; omega
  have rs : ∀ r ∈ rsOf a m0, r.addr.toNat + r.size ≤ 2 ^ 64 ∧
      (r.addr.toNat + r.size ≤ m0.regs.SP.toNat - 7520 ∨ m0.regs.SP.toNat ≤ r.addr.toNat) := by
    intro r hr
    have h1 := Areas.stack_rs hA hr
    refine ⟨(Areas.ok hA (Or.inr hr)).2, ?_⟩
    unfold Apart at h1; rw [hsb, stack_eq] at h1; omega
  have wr : ∀ w ∈ wsOf m0, ∀ r ∈ rsOf a m0, Apart w.addr w.size r.addr r.size :=
    fun w hw r hr ↦ Areas.apart_rs hA hw hr
  have ww := fun i j hi hj hij ↦ Areas.apart_ws hA (i := i) (j := j) hi hj hij
  simp only [wsOf, rsOf, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at ws rs wr
  obtain ⟨⟨tW, tS⟩, ⟨sW, sS⟩, ⟨dW, dS⟩, ⟨cW, cS⟩, ⟨oW, oS⟩⟩ := ws
  obtain ⟨⟨wW, wS⟩, ⟨eW, eS⟩, ⟨rcW, rcS⟩, ⟨pjW, pjS⟩, ⟨rhW, rhS⟩⟩ := rs
  obtain ⟨⟨t_w, t_e, t_rc, t_pj, t_rh⟩, ⟨s_w, s_e, s_rc, s_pj, s_rh⟩, ⟨d_w, d_e, d_rc, d_pj, d_rh⟩, ⟨c_w, c_e, c_rc, c_pj, c_rh⟩, ⟨o_w, o_e, o_rc, o_pj, o_rh⟩⟩ := wr
  exact {
    hN := hN,
    al := hS.1,
    tW := tW, tS := tS,
    sW := sW, sS := sS,
    dW := dW, dS := dS,
    cW := cW, cS := cS,
    oW := oW, oS := oS,
    wW := wW, wS := wS,
    eW := eW, eS := eS,
    rcW := rcW, rcS := rcS,
    pjW := pjW, pjS := pjS,
    rhW := rhW, rhS := rhS,
    t_s := ww 0 1 (by simp [wsOf]) (by simp [wsOf]) (by decide),
    t_d := ww 0 2 (by simp [wsOf]) (by simp [wsOf]) (by decide),
    t_c := ww 0 3 (by simp [wsOf]) (by simp [wsOf]) (by decide),
    t_o := ww 0 4 (by simp [wsOf]) (by simp [wsOf]) (by decide),
    s_d := ww 1 2 (by simp [wsOf]) (by simp [wsOf]) (by decide),
    s_c := ww 1 3 (by simp [wsOf]) (by simp [wsOf]) (by decide),
    s_o := ww 1 4 (by simp [wsOf]) (by simp [wsOf]) (by decide),
    d_c := ww 2 3 (by simp [wsOf]) (by simp [wsOf]) (by decide),
    d_o := ww 2 4 (by simp [wsOf]) (by simp [wsOf]) (by decide),
    c_o := ww 3 4 (by simp [wsOf]) (by simp [wsOf]) (by decide),
    t_w := t_w,
    t_e := t_e,
    t_rc := t_rc,
    t_pj := t_pj,
    t_rh := t_rh,
    s_w := s_w,
    s_e := s_e,
    s_rc := s_rc,
    s_pj := s_pj,
    s_rh := s_rh,
    d_w := d_w,
    d_e := d_e,
    d_rc := d_rc,
    d_pj := d_pj,
    d_rh := d_rh,
    c_w := c_w,
    c_e := c_e,
    c_rc := c_rc,
    c_pj := c_pj,
    c_rh := c_rh,
    o_w := o_w,
    o_e := o_e,
    o_rc := o_rc,
    o_pj := o_pj,
    o_rh := o_rh }

end

end

end NativeRustcVmArm.KeccakGkr.KeccakPhase
