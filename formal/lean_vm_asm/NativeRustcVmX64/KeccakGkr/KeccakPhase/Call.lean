module

public import NativeRustcVmX64.KeccakGkr.KeccakPhase.Front
public import NativeVm.Equiv.KeccakRmfe

/-!
# `keccak_phase`: the call of `verify_keccak`

`b2` sets `verify_keccak`'s arguments (`KECCAK`'s point, its count, the lanes in the frame) and
pushes its stack arguments (the claims, the `KeccakOutW`); `vk_pre`: its precondition, from the
entry's facts kept in the frame's states (`same_m0`). After it (`call_vk`), the frame with the
outputs changed (`W2`) and its postcondition.
-/

namespace NativeRustcVmX64.KeccakGkr.KeccakPhase

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.KeccakPhase NativeRustcVmX64.Transcript
open NativeVm.Model NativeRustcVm.Transcript NativeRustcVmX64.KeccakGkr.Fn
open NativeRustcVm (Region InAny)
open NativeRustcVm.KeccakGkr (scratchBytes outBytes)
open NativeRustcVm.Field (scaledBytes)

public section

variable [Labels] {a : Region} {m0 d : MachineData}

/-- **Bytes apart from the stack** stay as at the entry while the code writes the frame only. -/
theorem same_m0 (hn : Nums a m0) (hs : NativeRustcVm.SameOutside m0.dmem d.dmem (W1 m0))
    {A : BitVec 64} {n : Nat} (hW : A.toNat + n ≤ 2 ^ 64)
    (hA : Sep A.toNat n (stackBelow m0 keccakPhaseStack).toNat (keccakPhaseStack + 8)) :
    NativeRustcVm.Layout.Same m0.dmem d.dmem A n :=
  same_num hs hW fun q ⟨h1, h2⟩ ↦ by
    have := hn.hB; have := hn.hK; have hKV := kps_eq; unfold Sep at hA; omega

theorem bytes_m0 (hn : Nums a m0) (hs : NativeRustcVm.SameOutside m0.dmem d.dmem (W1 m0))
    {A : BitVec 64} {bs : List UInt8} (h : NativeRustcVm.BytesAt m0.dmem A bs)
    (hW : A.toNat + bs.length ≤ 2 ^ 64)
    (hA : Sep A.toNat bs.length (stackBelow m0 keccakPhaseStack).toNat (keccakPhaseStack + 8)) :
    NativeRustcVm.BytesAt d.dmem A bs :=
  NativeRustcVm.Layout.BytesAt.of_same h (same_m0 hn hs hW hA) le_rfl

omit [Labels] in
theorem rc_len : (LeanVM.Parameters.keccakRC.flatMap NativeRustcVm.wordBytes).length = 192 := by
  rw [NativeRustcVm.length_wordsBytes]; rfl

omit [Labels] in
theorem pj_len : (rmfeProjectW.toList.flatMap NativeRustcVm.wordBytes).length = 128 := by
  rw [NativeRustcVm.length_wordsBytes]
  simp [rmfeProjectW, NativeVm.Equiv.rmfeProject_length]

omit [Labels] in
theorem rh_len : rhoBytes.length = 100 := by decide

omit [Labels] in
/-- A written region apart from the stack and the evaluations is apart from what the callee reads
in them and in the frame. -/
theorem sep_reads {x n K V B e ip np op ar P : Nat} (hP : P = 496 + V)
    (hS : Sep x n K (P + 8)) (he : Sep x n e 11808) (hB : B = K + V)
    (hip : ip = e + 9848) (hnp : np ≤ 30) (hop : op = B + 48) (har : ar = B + 8) :
    Sep x n ip (16 * np) ∧ Sep x n op (16 * 25) ∧ Sep x n ar (8 * 3) := by
  unfold Sep at *
  omega

omit [Labels] in
theorem sep_stack {x n K N P : Nat} (hS : Sep x n K (P + 8)) (hN : N ≤ P) :
    Sep x n K (N + 8) := by
  unfold Sep at *
  omega

omit [Labels] in
theorem sep_stack' {x n K N P : Nat} (hS : Sep x n K (P + 8)) (hN : N ≤ P) :
    Sep K (N + 8) x n := by
  unfold Sep at *
  omega

/-- **`verify_keccak`'s footprint**: the outputs, its stack below the frame, the regions read:
`KECCAK`'s point in the evaluations, the output lanes and the stack arguments in the frame. -/
theorem areas_vk (hn : Nums a m0) (hA : Areas m0 keccakPhaseStack (wsOf m0)
      [a, ⟨reg m0 .rdx, NativeRustcVm.Tables.tableEvalsBytes⟩, rcRegion, projectRegion,
        rhoRegion, argsRegion m0 1])
    (hke : Kept m0.dmem d.dmem) {N : Nat}
    (hsb : (stackBelow d N).toNat = (stackBelow m0 keccakPhaseStack).toNat)
    (hN : N + 496 = keccakPhaseStack)
    {ip op ar : BitVec 64} {np : Nat} (hip : ip.toNat = (reg m0 .rdx).toNat + 9848) (hnp : np ≤ 30)
    (hipm : NativeRustcVm.Mapped d.dmem ip (16 * np))
    (hop : op.toNat = (stackBelow m0 496).toNat + 48) (hopm : NativeRustcVm.Mapped d.dmem op 400)
    (har : ar.toNat = (stackBelow m0 496).toNat + 8) (harm : NativeRustcVm.Mapped d.dmem ar 24) :
    Areas d N (wsOf m0)
      [a, ewsRegion ip np, ewsRegion op 25, rcRegion, projectRegion, rhoRegion,
        ⟨ar, 8 * 3⟩] := by
  have hB := hn.hB; have hK := hn.hK
  have hKV : keccakPhaseStack = 496 + verifyKeccakStack := kps_eq
  have hBK : (stackBelow m0 496).toNat = (stackBelow m0 keccakPhaseStack).toNat + verifyKeccakStack :=
    by omega
  have hN' : N ≤ keccakPhaseStack := by omega
  have hmw : ∀ r ∈ wsOf m0, NativeRustcVm.Mapped d.dmem r.addr r.size :=
    fun r hr ↦ NativeRustcVm.Transcript.Mapped.keeps (Areas.mapped hA (Or.inl hr)) hke
  have hmr : ∀ r ∈ [a, rcRegion, projectRegion, rhoRegion],
      NativeRustcVm.Mapped d.dmem r.addr r.size := by
    intro r hr
    refine NativeRustcVm.Transcript.Mapped.keeps (Areas.mapped hA (Or.inr ?_)) hke
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with rfl | rfl | rfl | rfl <;> simp
  clear hA hke
  simp only [wsOf, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    tsz, ssz, dsz, csz, osz] at hmw
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    rcRegion, projectRegion, rhoRegion] at hmr
  have rt := sep_reads hKV hn.tS hn.t_e hBK hip hnp hop har
  have rs := sep_reads hKV hn.sS hn.s_e hBK hip hnp hop har
  have rd := sep_reads hKV hn.dS hn.d_e hBK hip hnp hop har
  have rc := sep_reads hKV hn.cS hn.c_e hBK hip hnp hop har
  have ro := sep_reads hKV hn.oS hn.o_e hBK hip hnp hop har
  have heS := hn.eS
  refine areas_of ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [wsOf, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, ewsRegion,
      rcRegion, projectRegion, rhoRegion, tsz, ssz, dsz, csz, osz]
    rintro r ((rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl | rfl))
    exacts [hmw.1, hmw.2.1, hmw.2.2.1, hmw.2.2.2.1, hmw.2.2.2.2, hmr.1, hipm, hopm, hmr.2.1,
      hmr.2.2.1, hmr.2.2.2, harm]
  · have := hn.tW; have := hn.sW; have := hn.dW; have := hn.cW; have := hn.oW; have := hn.wW
    have := hn.eW; have := hn.rcW; have := hn.pjW; have := hn.rhW; have := hn.top
    simp only [wsOf, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, ewsRegion,
      rcRegion, projectRegion, rhoRegion, tsz, ssz, dsz, csz, osz]
    rintro r ((rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl | rfl)) <;>
      (try dsimp only) <;> omega
  · simp only [wsOf, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, tsz, ssz, dsz, csz, osz]
    exact ⟨⟨hn.t_s, hn.t_d, hn.t_c, hn.t_o⟩, ⟨hn.s_d, hn.s_c, hn.s_o⟩, ⟨hn.d_c, hn.d_o⟩, hn.c_o,
      fun _ h ↦ h.elim⟩
  · simp only [wsOf, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      tsz, ssz, dsz, csz, osz, hsb]
    exact ⟨sep_stack hn.tS hN', sep_stack hn.sS hN', sep_stack hn.dS hN', sep_stack hn.cS hN',
      sep_stack hn.oS hN'⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, ewsRegion,
      rcRegion, projectRegion, rhoRegion, hsb]
    refine ⟨sep_stack' hn.wS hN', ?_, ?_, sep_stack' hn.rcS hN', sep_stack' hn.pjS hN',
      sep_stack' hn.rhS hN', ?_⟩
    all_goals unfold Sep at heS ⊢; omega
  · simp only [wsOf, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      ewsRegion, rcRegion, projectRegion, rhoRegion, tsz, ssz, dsz, csz, osz]
    exact ⟨⟨hn.t_w, rt.1, rt.2.1, hn.t_rc, hn.t_pj, hn.t_rh, rt.2.2⟩,
      ⟨hn.s_w, rs.1, rs.2.1, hn.s_rc, hn.s_pj, hn.s_rh, rs.2.2⟩,
      ⟨hn.d_w, rd.1, rd.2.1, hn.d_rc, hn.d_pj, hn.d_rh, rd.2.2⟩,
      ⟨hn.c_w, rc.1, rc.2.1, hn.c_rc, hn.c_pj, hn.c_rh, rc.2.2⟩,
      ⟨hn.o_w, ro.1, ro.2.1, hn.o_rc, hn.o_pj, hn.o_rh, ro.2.2⟩⟩

end

end NativeRustcVmX64.KeccakGkr.KeccakPhase
