module

public import NativeRustcVmX64.KeccakGkr.KeccakPhase.Model
public import NativeRustcVmX64.KeccakGkr.VerifyKeccak.Frame

/-!
# `keccak_phase`: its frame and its regions as numbers

The 496 bytes below the entry's RSP and the return address are the frame (`Fn.Body`, the six
pushes at `448`); until `verify_keccak` the code writes only the frame (`W1`), in all the outputs
and the stack (`W2`, `Writes`'s). The regions of the precondition's `Areas` as numbers (`Nums`:
`B` the frame's base, `K` the stack's).
-/

namespace NativeRustcVmX64.KeccakGkr.KeccakPhase

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript
open NativeVm.Model NativeRustcVm.Transcript NativeRustcVmX64.KeccakGkr.Fn
open NativeRustcVm (Region InAny)
open NativeRustcVm.KeccakGkr (scratchBytes outBytes)
open NativeRustcVm.Field (scaledBytes)

@[expose] public section

/-- The bytes of the frame below the entry's RSP. -/
abbrev W1 (m0 : MachineData) (q : BitVec 64) : Prop :=
  (stackBelow m0 496).toNat ≤ q.toNat ∧ q.toNat < (stackBelow m0 496).toNat + 496

/-- The regions `keccak_phase` writes. -/
abbrev wsOf (m0 : MachineData) : List Region :=
  [⟨reg m0 .rdi, tstateBytes⟩, ⟨reg m0 .rcx, scratchBytes⟩, ⟨reg m0 .r8, scaledBytes⟩,
    ⟨reg m0 .r9, NativeRustcVm.Layout.claimsBytes⟩, ⟨phaseOut m0, outBytes⟩]

/-- The bytes `keccak_phase` may change. -/
abbrev W2 (m0 : MachineData) : BitVec 64 → Prop :=
  InAny (⟨stackBelow m0 keccakPhaseStack, keccakPhaseStack⟩ :: wsOf m0)

/-- **The regions as numbers**: the written `t` (`TState`), `s` (scratch), `d` (`Scaled`), `c`
(claims), `o` (`KeccakOutW`); the read `w` (the proof area), `e` (the evaluations), `rc`, `pj`,
`rh` (the tables), `ar` (the stack argument). -/
structure Nums [Labels] (a : Region) (m0 : MachineData) : Prop where
  hB : (stackBelow m0 496).toNat + 496 = (rspOf m0).toNat
  hK : (stackBelow m0 keccakPhaseStack).toNat + 496 + verifyKeccakStack = (rspOf m0).toNat
  top : (rspOf m0).toNat + 8 + 8 ≤ 2 ^ 64
  arN : (rspOf m0 + 8#64).toNat = (rspOf m0).toNat + 8
  tW : (reg m0 .rdi).toNat + 688 ≤ 2 ^ 64
  sW : (reg m0 .rcx).toNat + 205824 ≤ 2 ^ 64
  dW : (reg m0 .r8).toNat + 22528 ≤ 2 ^ 64
  cW : (reg m0 .r9).toNat + 97288 ≤ 2 ^ 64
  oW : (phaseOut m0).toNat + 1608 ≤ 2 ^ 64
  wW : a.addr.toNat + a.size ≤ 2 ^ 64
  eW : (reg m0 .rdx).toNat + 11808 ≤ 2 ^ 64
  rcW : rcAddr.toNat + 192 ≤ 2 ^ 64
  pjW : projectAddr.toNat + 128 ≤ 2 ^ 64
  rhW : rhoAddr.toNat + 100 ≤ 2 ^ 64
  arW : (rspOf m0 + 8#64).toNat + 8 ≤ 2 ^ 64
  tS : Sep (reg m0 .rdi).toNat 688 (stackBelow m0 keccakPhaseStack).toNat (keccakPhaseStack + 8)
  sS : Sep (reg m0 .rcx).toNat 205824 (stackBelow m0 keccakPhaseStack).toNat (keccakPhaseStack + 8)
  dS : Sep (reg m0 .r8).toNat 22528 (stackBelow m0 keccakPhaseStack).toNat (keccakPhaseStack + 8)
  cS : Sep (reg m0 .r9).toNat 97288 (stackBelow m0 keccakPhaseStack).toNat (keccakPhaseStack + 8)
  oS : Sep (phaseOut m0).toNat 1608 (stackBelow m0 keccakPhaseStack).toNat (keccakPhaseStack + 8)
  wS : Sep a.addr.toNat a.size (stackBelow m0 keccakPhaseStack).toNat (keccakPhaseStack + 8)
  eS : Sep (reg m0 .rdx).toNat 11808 (stackBelow m0 keccakPhaseStack).toNat (keccakPhaseStack + 8)
  rcS : Sep rcAddr.toNat 192 (stackBelow m0 keccakPhaseStack).toNat (keccakPhaseStack + 8)
  pjS : Sep projectAddr.toNat 128 (stackBelow m0 keccakPhaseStack).toNat (keccakPhaseStack + 8)
  rhS : Sep rhoAddr.toNat 100 (stackBelow m0 keccakPhaseStack).toNat (keccakPhaseStack + 8)
  arS : Sep (rspOf m0 + 8#64).toNat 8 (stackBelow m0 keccakPhaseStack).toNat (keccakPhaseStack + 8)
  t_s : Sep (reg m0 .rdi).toNat 688 (reg m0 .rcx).toNat 205824
  t_d : Sep (reg m0 .rdi).toNat 688 (reg m0 .r8).toNat 22528
  t_c : Sep (reg m0 .rdi).toNat 688 (reg m0 .r9).toNat 97288
  t_o : Sep (reg m0 .rdi).toNat 688 (phaseOut m0).toNat 1608
  s_d : Sep (reg m0 .rcx).toNat 205824 (reg m0 .r8).toNat 22528
  s_c : Sep (reg m0 .rcx).toNat 205824 (reg m0 .r9).toNat 97288
  s_o : Sep (reg m0 .rcx).toNat 205824 (phaseOut m0).toNat 1608
  d_c : Sep (reg m0 .r8).toNat 22528 (reg m0 .r9).toNat 97288
  d_o : Sep (reg m0 .r8).toNat 22528 (phaseOut m0).toNat 1608
  c_o : Sep (reg m0 .r9).toNat 97288 (phaseOut m0).toNat 1608
  t_w : Sep (reg m0 .rdi).toNat 688 a.addr.toNat a.size
  t_e : Sep (reg m0 .rdi).toNat 688 (reg m0 .rdx).toNat 11808
  t_rc : Sep (reg m0 .rdi).toNat 688 rcAddr.toNat 192
  t_pj : Sep (reg m0 .rdi).toNat 688 projectAddr.toNat 128
  t_rh : Sep (reg m0 .rdi).toNat 688 rhoAddr.toNat 100
  t_ar : Sep (reg m0 .rdi).toNat 688 (rspOf m0 + 8#64).toNat 8
  s_w : Sep (reg m0 .rcx).toNat 205824 a.addr.toNat a.size
  s_e : Sep (reg m0 .rcx).toNat 205824 (reg m0 .rdx).toNat 11808
  s_rc : Sep (reg m0 .rcx).toNat 205824 rcAddr.toNat 192
  s_pj : Sep (reg m0 .rcx).toNat 205824 projectAddr.toNat 128
  s_rh : Sep (reg m0 .rcx).toNat 205824 rhoAddr.toNat 100
  s_ar : Sep (reg m0 .rcx).toNat 205824 (rspOf m0 + 8#64).toNat 8
  d_w : Sep (reg m0 .r8).toNat 22528 a.addr.toNat a.size
  d_e : Sep (reg m0 .r8).toNat 22528 (reg m0 .rdx).toNat 11808
  d_rc : Sep (reg m0 .r8).toNat 22528 rcAddr.toNat 192
  d_pj : Sep (reg m0 .r8).toNat 22528 projectAddr.toNat 128
  d_rh : Sep (reg m0 .r8).toNat 22528 rhoAddr.toNat 100
  d_ar : Sep (reg m0 .r8).toNat 22528 (rspOf m0 + 8#64).toNat 8
  c_w : Sep (reg m0 .r9).toNat 97288 a.addr.toNat a.size
  c_e : Sep (reg m0 .r9).toNat 97288 (reg m0 .rdx).toNat 11808
  c_rc : Sep (reg m0 .r9).toNat 97288 rcAddr.toNat 192
  c_pj : Sep (reg m0 .r9).toNat 97288 projectAddr.toNat 128
  c_rh : Sep (reg m0 .r9).toNat 97288 rhoAddr.toNat 100
  c_ar : Sep (reg m0 .r9).toNat 97288 (rspOf m0 + 8#64).toNat 8
  o_w : Sep (phaseOut m0).toNat 1608 a.addr.toNat a.size
  o_e : Sep (phaseOut m0).toNat 1608 (reg m0 .rdx).toNat 11808
  o_rc : Sep (phaseOut m0).toNat 1608 rcAddr.toNat 192
  o_pj : Sep (phaseOut m0).toNat 1608 projectAddr.toNat 128
  o_rh : Sep (phaseOut m0).toNat 1608 rhoAddr.toNat 100
  o_ar : Sep (phaseOut m0).toNat 1608 (rspOf m0 + 8#64).toNat 8

end

public section

theorem kps_eq : keccakPhaseStack = 496 + verifyKeccakStack := rfl

theorem tsz : tstateBytes = 688 := rfl

theorem dsz : scaledBytes = 22528 := rfl
theorem ssz : scratchBytes = 205824 := rfl
theorem csz : NativeRustcVm.Layout.claimsBytes = 97288 := rfl
theorem osz : outBytes = 1608 := rfl
theorem esz : NativeRustcVm.Tables.tableEvalsBytes = 11808 := rfl

theorem slots_le : ∀ p ∈ slots, 448 ≤ p.1 ∧ p.1 + 8 ≤ 496 := by decide

theorem slots_cs : ∀ r, calleeSaved r = true → ∃ p ∈ slots, p.2 = r := by
  intro r hr
  cases r <;> simp_all [calleeSaved, slots]

variable {m0 : MachineData}

/-- **The regions as numbers**, from the precondition's footprint. -/
theorem nums_of [Labels] {a : Region} (hS : StackOk m0 keccakPhaseStack) (hargs : ArgsOk m0 1)
    (hA : Areas m0 keccakPhaseStack (wsOf m0)
      [a, ⟨reg m0 .rdx, NativeRustcVm.Tables.tableEvalsBytes⟩, rcRegion, projectRegion,
        rhoRegion, argsRegion m0 1]) : Nums a m0 := by
  have h3 := hS.1
  have h4 := hargs.2
  have hKV := kps_eq
  have hB : (stackBelow m0 496).toNat + 496 = (rspOf m0).toNat := by
    rw [stackBelow_toNat (by omega)]; omega
  have hK : (stackBelow m0 keccakPhaseStack).toNat + 496 + verifyKeccakStack =
      (rspOf m0).toNat := by
    rw [stackBelow_toNat h3]; omega
  have har : (rspOf m0 + 8#64).toNat = (rspOf m0).toNat + 8 := by
    rw [BitVec.toNat_add, show (8#64).toNat = 8 from rfl]
    omega
  obtain ⟨hNW, hwS, hrS, hww, hwr⟩ := Areas.nat hA
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.pairwise_cons, List.Pairwise.nil, and_true, rcRegion,
    projectRegion, rhoRegion, argsRegion, or_assoc, wsOf, tsz, ssz, dsz, csz, osz, esz,
    Nat.mul_one] at hNW hwS hrS hww hwr
  obtain ⟨tW, sW, dW, cW, oW, wW, eW, rcW, pjW, rhW, arW⟩ := hNW
  obtain ⟨tS, sS, dS, cS, oS⟩ := hwS
  obtain ⟨wS, eS, rcS, pjS, rhS, arS⟩ := hrS
  obtain ⟨⟨t_s, t_d, t_c, t_o⟩, ⟨s_d, s_c, s_o⟩, ⟨d_c, d_o⟩, c_o, -⟩ := hww
  obtain ⟨⟨t_w, t_e, t_rc, t_pj, t_rh, t_ar⟩, ⟨s_w, s_e, s_rc, s_pj, s_rh, s_ar⟩, ⟨d_w, d_e, d_rc, d_pj, d_rh, d_ar⟩, ⟨c_w, c_e, c_rc, c_pj, c_rh, c_ar⟩, ⟨o_w, o_e, o_rc, o_pj, o_rh, o_ar⟩⟩ := hwr
  exact ⟨hB, hK, h4, har, tW, sW, dW, cW, oW, wW, eW, rcW, pjW, rhW, arW, tS, sS, dS, cS, oS, wS, eS, rcS, pjS, rhS, arS, t_s, t_d, t_c, t_o, s_d, s_c, s_o, d_c, d_o, c_o, t_w, t_e, t_rc, t_pj, t_rh, t_ar, s_w, s_e, s_rc, s_pj, s_rh, s_ar, d_w, d_e, d_rc, d_pj, d_rh, d_ar, c_w, c_e, c_rc, c_pj, c_rh, c_ar, o_w, o_e, o_rc, o_pj, o_rh, o_ar⟩

theorem geo1 (hS : StackOk m0 keccakPhaseStack) : Geo m0 496 504 448 slots (W1 m0) where
  hF := by have := hS.1; rw [kps_eq] at this; omega
  hZ := by
    have := hS.1; have := hS.2.1; rw [kps_eq] at *
    omega
  FZ := by omega
  LF := by omega
  map := frame_mapped hS (by rw [kps_eq]; omega)
  sl := slots_le
  cs := slots_cs
  low j hj := by
    have := hS.1; have := hS.2.1; rw [kps_eq] at *
    have hb : (stackBelow m0 496).toNat = (rspOf m0).toNat - 496 := stackBelow_toNat (by omega)
    unfold W1
    rw [toNat_off (by rw [hb]; omega)]
    constructor <;> omega

theorem w12 [Labels] {a : Region} (hn : Nums a m0) : ∀ q, W1 m0 q → W2 m0 q := by
  intro q ⟨h1, h2⟩
  have := hn.hB; have := hn.hK; have := hn.top; have hKV := kps_eq
  refine ⟨_, List.mem_cons_self, ?_⟩
  show NativeRustcVm.InRange (stackBelow m0 keccakPhaseStack) keccakPhaseStack q
  rw [NativeRustcVm.inRange_iff (by unfold NativeRustcVm.NoWrap; omega)]
  omega

theorem geo2 [Labels] {a : Region} (hS : StackOk m0 keccakPhaseStack) (hn : Nums a m0) :
    Geo m0 496 504 448 slots (W2 m0) :=
  (geo1 hS).weaken (w12 hn)

/-- A byte of `W2` as numbers. -/
theorem w2_nat [Labels] {a : Region} (hn : Nums a m0) {q : BitVec 64} (h : W2 m0 q) :
    ((stackBelow m0 keccakPhaseStack).toNat ≤ q.toNat ∧
        q.toNat < (stackBelow m0 keccakPhaseStack).toNat + keccakPhaseStack) ∨
      ((reg m0 .rdi).toNat ≤ q.toNat ∧ q.toNat < (reg m0 .rdi).toNat + 688) ∨
      ((reg m0 .rcx).toNat ≤ q.toNat ∧ q.toNat < (reg m0 .rcx).toNat + 205824) ∨
      ((reg m0 .r8).toNat ≤ q.toNat ∧ q.toNat < (reg m0 .r8).toNat + 22528) ∨
      ((reg m0 .r9).toNat ≤ q.toNat ∧ q.toNat < (reg m0 .r9).toNat + 97288) ∨
      ((phaseOut m0).toNat ≤ q.toNat ∧ q.toNat < (phaseOut m0).toNat + 1608) := by
  obtain ⟨r, hr, hq⟩ := h
  have := hn.hB; have := hn.hK; have := hn.top; have hKV := kps_eq
  simp only [wsOf, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inl (inR_nat (by omega) hq)
  · exact .inr (.inl (inR_nat hn.tW hq))
  · exact .inr (.inr (.inl (inR_nat hn.sW hq)))
  · exact .inr (.inr (.inr (.inl (inR_nat hn.dW hq))))
  · exact .inr (.inr (.inr (.inr (.inl (inR_nat hn.cW hq)))))
  · exact .inr (.inr (.inr (.inr (.inr (inR_nat hn.oW hq)))))

end

end NativeRustcVmX64.KeccakGkr.KeccakPhase
