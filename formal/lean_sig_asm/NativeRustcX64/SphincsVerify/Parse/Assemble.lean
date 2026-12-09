module

public import NativeRustcX64.SphincsVerify.Parse.Layer2
public import NativeRustcX64.SphincsVerify.Spec

/-!
# The parse, part 6: the assembly (`b29` to `b33`, x86-64)

`b29` copies the randomizer (`sigPtr`, 18 bytes) to `24420` and `memcpy`s the openings from `3272`
to `14508`; `b30` `memcpy`s layer 0's chain values from `8816` to `20052`; `b31` stores layer 0's
counter at `21348` and `memcpy`s layer 1's chain values from `11912` to `21352`; `b32` copies
layer 1's counter from `56` to `22648` and `memcpy`s layer 2's chain values from `680` to `22652`;
`b33` stores layer 2's counter at `23948` and `memcpy`s the paths from `208` to `23952`. At `b34` the
facts give `AtHMsg` (`assemble_spec`).
-/

namespace NativeRustcX64.SphincsVerifyProof.Parse

open NativeRustc NativeRustc.Sphincs NativeRustc.Sphincs.ParseMem NativeRustcX64.Sym
  NativeRustcX64.Sphincs.SphincsVerify LeanVM.Protocol.KeccakHash

@[expose] public section

/-- After `b29`: the openings at `14508`, the randomizer at `24420`. -/
def L4a (r : Run) : List (Nat × Nat × List UInt8) :=
  L3 r ++ [(14508, 5544, opens r), (24420, 18, slice r.sigB 0 18)]

/-- After `b30`: layer 0's chain values at `20052`. -/
def L4b (r : Run) : List (Nat × Nat × List UInt8) :=
  L4a r ++ [(20052, 1296, slice r.sigB 5566 1296)]

/-- After `b31`: layer 0's counter at `21348`, layer 1's chain values at `21352`. -/
def L4c (r : Run) : List (Nat × Nat × List UInt8) :=
  L4b r ++ [(21348, 4, (slice r.sigB 5562 4).reverse), (21352, 1296, slice r.sigB 7010 1296)]

/-- After `b32`: layer 1's counter at `22648`, layer 2's chain values at `22652`. -/
def L4d (r : Run) : List (Nat × Nat × List UInt8) :=
  L4c r ++ [(22648, 4, (slice r.sigB 7006 4).reverse), (22652, 1296, slice r.sigB 8454 1296)]

/-- After `b33`: layer 2's counter at `23948`, the paths at `23952`. -/
def L4e (r : Run) : List (Nat × Nat × List UInt8) :=
  L4d r ++ [(23948, 4, (slice r.sigB 8450 4).reverse), (23952, 468, pbytesB r.sigB)]

/-- The registers the assembly keeps. -/
def QA (r : Run) [Labels] (m : MachineData) : Prop :=
  Run.RegIs m .r15 r.sigPtr ∧ Run.RegIs m .r14 (Labels.label "memcpy").toBitVec ∧
    Run.RegIs m .rbx (r.off 680) ∧ Low4 (reg m .r13) (slice r.sigB 5562 4).reverse ∧
    Low4 (reg m .rbp) (slice r.sigB 8450 4).reverse

end

public section

/-- Decides the assembly's facts' checks. -/
macro "facts_dec4" : tactic => `(tactic| (
  simp only [L4e, L4d, L4c, L4b, L4a, L3, L2p, L2, L1, L0c, L0, base3, List.cons_append,
    List.nil_append, List.singleton_append, List.append_assoc]
  facts_dec))

variable (r : Run) [Host]

/-- **`b29` to `b30`'s entry**: the randomizer and the openings. -/
theorem asm_b29 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : r.Frame m ∧ Facts r m.dmem (L3 r) ∧ QA r m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b30Offset ∧ r.Frame st.data ∧
      Facts r st.data.dmem (L4a r) ∧ QA r st.data) ⟨m, r.pc b29Offset⟩ := by
  obtain ⟨hF, hL, h15, h14, hbx, h13, hbp⟩ := h
  have hopen : BytesAt m.dmem (r.off 3272) (opens r) :=
    hL.get (o := 3272) (n := 5544) (by simp [L3, L2p, L2, L1, L0c, L0])
  have hlo : (opens r).length = 5544 := by unfold opens; rw [length_openingsB r.hsig le_rfl]
  refine memcpy_block_sig r hp hpre hc b29_in_code (jn := b30Offset) rfl run_b29 (by decide) rfl hF h15
    ⟨h14, trivial⟩ (a := 14508) (s := 3272) (n := 5544) (by decide) (by decide) (by decide)
    fun m₁ hm₁ ↦ ⟨regIs_ptr0 r rfl hm₁ rfl, regIs_ptr0 r rfl hm₁ rfl, rdx_lit hm₁ rfl (by decide),
      fun m₂ hF₂ hS hB hout hc₁ ↦ .done _ ⟨rfl, hF₂, ?_, ?_⟩⟩
  · have hR : BytesAt m₁.dmem (r.off 24420) (slice r.sigB 0 18) :=
      copy hm₁ (r := 0) (o := 24420) (r' := 4) (o' := 0) (n := 18) rfl (by decide) (by decide)
        (length_slice (by rw [r.hsig]; decide))
        (by simpa [Env.base, regsSig, Run.frameRegs] using sig_slice r hpre hF.2.2.1 (k := 0) (n := 18) (by decide))
    have hL₁ := Facts.of_block r rfl hm₁ hL (by facts_dec4)
    have hopen₁ := bytesAt_of_block r rfl hm₁ hopen (N := 5544) (by decide) hlo.le (by decide)
    have hB' : BytesAt m₂.dmem (r.off 14508) (opens r) := by
      rwa [← hlo, bytesOf_of_bytesAt hopen₁] at hB
    rw [L4a, facts_append]
    refine ⟨Facts.of_call r hpre hc₁ (by decide) (Nat.zero_le _) hout hL₁ (by facts_dec4),
      ⟨hlo, hB'⟩, ⟨length_slice (by rw [r.hsig]; decide), r.bytesAt_of_call hpre hc₁ (by decide)
        (Nat.zero_le _) hout (by rw [length_slice (by rw [r.hsig]; decide)]; decide)
        (by right; decide) hR⟩, trivial⟩
  · exact ⟨regIs_saved hS rfl ((hm₁.regs .r15 _ rfl).trans (by simp [Sym.eval, Env.base, regsSig, Run.frameRegs]) : Run.RegIs m₁ .r15 r.sigPtr),
      regIs_saved hS rfl (hm₁.regs .r14 _ rfl : Run.RegIs m₁ .r14 (Labels.label "memcpy").toBitVec),
      regIs_saved hS rfl ((hm₁.regs .rbx _ rfl).trans hbx),
      low4_saved hS rfl (h13.of_eq (hm₁.regs .r13 _ rfl)),
      low4_saved hS rfl (hbp.of_eq (hm₁.regs .rbp _ rfl))⟩

/-- **`b30`**: layer 0's chain values to `20052`. -/
theorem asm_b30 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : r.Frame m ∧ Facts r m.dmem (L4a r) ∧ QA r m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b31Offset ∧ r.Frame st.data ∧
      Facts r st.data.dmem (L4b r) ∧ QA r st.data) ⟨m, r.pc b30Offset⟩ := by
  obtain ⟨hF, hL, h15, h14, hbx, h13, hbp⟩ := h
  have hsrc : BytesAt m.dmem (r.off 8816) (slice r.sigB 5566 1296) :=
    hL.get (o := 8816) (n := 1296) (by simp [L4a, L3, L2p, L2, L1, L0c, L0])
  have hl : (slice r.sigB 5566 1296).length = 1296 := length_slice (by rw [r.hsig]; decide)
  refine memcpy_pure r hp hpre hc b30_in_code (jn := b31Offset) rfl run_b30 (by decide) rfl hF
    ⟨h14, trivial⟩ hL (by facts_dec4) (a := 20052) (s := 8816) (n := 1296) (by facts_dec4) hsrc hl
    (by decide) (by decide) (by decide) (by decide)
    fun m₁ hm₁ ↦ ⟨regIs_ptr0 r rfl hm₁ rfl, regIs_ptr0 r rfl hm₁ rfl, rdx_lit hm₁ rfl (by decide),
      fun m₂ hF₂ hS hL₂ hB ↦ .done _ ⟨rfl, hF₂, ?_, ?_⟩⟩
  · rw [L4b, facts_append]
    exact ⟨hL₂, ⟨hl, hB⟩, trivial⟩
  · exact ⟨regIs_saved hS rfl ((hm₁.regs .r15 _ rfl).trans h15),
      regIs_saved hS rfl (hm₁.regs .r14 _ rfl : Run.RegIs m₁ .r14 (Labels.label "memcpy").toBitVec),
      regIs_saved hS rfl ((hm₁.regs .rbx _ rfl).trans hbx),
      low4_saved hS rfl (h13.of_eq (hm₁.regs .r13 _ rfl)),
      low4_saved hS rfl (hbp.of_eq (hm₁.regs .rbp _ rfl))⟩

/-- **`b31`**: layer 0's counter to `21348`, layer 1's chain values to `21352`. -/
theorem asm_b31 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : r.Frame m ∧ Facts r m.dmem (L4b r) ∧ QA r m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b32Offset ∧ r.Frame st.data ∧
      Facts r st.data.dmem (L4c r) ∧ QA r st.data) ⟨m, r.pc b31Offset⟩ := by
  obtain ⟨hF, hL, h15, h14, hbx, h13, hbp⟩ := h
  have hsrc : BytesAt m.dmem (r.off 11912) (slice r.sigB 7010 1296) :=
    hL.get (o := 11912) (n := 1296) (by simp [L4b, L4a, L3, L2p, L2, L1, L0c, L0])
  have hl : (slice r.sigB 7010 1296).length = 1296 := length_slice (by rw [r.hsig]; decide)
  have hl4 : ((slice r.sigB 5562 4).reverse).length = 4 := by
    rw [List.length_reverse, length_slice (by rw [r.hsig]; decide)]
  refine memcpy_block r hp hpre hc b31_in_code (jn := b32Offset) rfl run_b31 (by decide) rfl hF
    ⟨h14, trivial⟩ trivial (a := 21352) (s := 11912) (n := 1296) (by decide) (by decide) (by decide)
    fun m₁ hm₁ ↦ ⟨regIs_ptr0 r rfl hm₁ rfl, regIs_ptr0 r rfl hm₁ rfl, rdx_lit hm₁ rfl (by decide),
      fun m₂ hF₂ hS hB hout hc₁ ↦ .done _ ⟨rfl, hF₂, ?_, ?_⟩⟩
  · have hc0 : BytesAt m₁.dmem (r.off 21348) (slice r.sigB 5562 4).reverse :=
      bytesAt_low hm₁ (r := 0) (o := 21348) (sz := 25792)
        (v := .un .trunc .W32 (.reg .r13)) rfl (by decide) (by decide) h13.trunc
    have hL₁ := Facts.of_block r rfl hm₁ hL (by facts_dec4)
    have hsrc₁ := bytesAt_of_block r rfl hm₁ hsrc (N := 1296) (by decide) hl.le (by decide)
    have hB' : BytesAt m₂.dmem (r.off 21352) (slice r.sigB 7010 1296) := by
      rwa [← hl, bytesOf_of_bytesAt hsrc₁] at hB
    rw [L4c, facts_append]
    exact ⟨Facts.of_call r hpre hc₁ (by decide) (Nat.zero_le _) hout hL₁ (by facts_dec4),
      ⟨hl4, r.bytesAt_of_call hpre hc₁ (by decide) (Nat.zero_le _) hout (by rw [hl4]; decide)
        (by left; rw [hl4]) hc0⟩, ⟨hl, hB'⟩, trivial⟩
  · exact ⟨regIs_saved hS rfl ((hm₁.regs .r15 _ rfl).trans h15),
      regIs_saved hS rfl (hm₁.regs .r14 _ rfl : Run.RegIs m₁ .r14 (Labels.label "memcpy").toBitVec),
      regIs_saved hS rfl ((hm₁.regs .rbx _ rfl).trans hbx),
      low4_saved hS rfl (h13.of_eq (hm₁.regs .r13 _ rfl)),
      low4_saved hS rfl (hbp.of_eq (hm₁.regs .rbp _ rfl))⟩

/-- **`b32`**: layer 1's counter to `22648`, layer 2's chain values to `22652`. -/
theorem asm_b32 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : r.Frame m ∧ Facts r m.dmem (L4c r) ∧ QA r m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b33Offset ∧ r.Frame st.data ∧
      Facts r st.data.dmem (L4d r) ∧ QA r st.data) ⟨m, r.pc b32Offset⟩ := by
  obtain ⟨hF, hL, h15, h14, hbx, h13, hbp⟩ := h
  have hsrc : BytesAt m.dmem (r.off 680) (slice r.sigB 8454 1296) :=
    hL.get (o := 680) (n := 1296) (by simp [L4c, L4b, L4a, L3, L2p, L2, L1, L0c, L0])
  have hc1m : BytesAt m.dmem (r.off 56) (slice r.sigB 7006 4).reverse :=
    hL.get (o := 56) (n := 4) (by simp [L4c, L4b, L4a, L3, L2p, L2, L1, L0c, L0])
  have hl : (slice r.sigB 8454 1296).length = 1296 := length_slice (by rw [r.hsig]; decide)
  have hl4 : ((slice r.sigB 7006 4).reverse).length = 4 := by
    rw [List.length_reverse, length_slice (by rw [r.hsig]; decide)]
  refine memcpy_block r hp hpre hc b32_in_code (jn := b33Offset) rfl run_b32 (by decide) rfl hF
    ⟨hbx.trans (eval_base r rfl 680).symm, h14, trivial⟩ trivial (a := 22652) (s := 680) (n := 1296)
    (by decide) (by decide) (by decide)
    fun m₁ hm₁ ↦ ⟨regIs_ptr0 r rfl hm₁ rfl, regIs_ptr0 r rfl hm₁ rfl, rdx_lit hm₁ rfl (by decide),
      fun m₂ hF₂ hS hB hout hc₁ ↦ .done _ ⟨rfl, hF₂, ?_, ?_⟩⟩
  · have hc1 : BytesAt m₁.dmem (r.off 22648) (slice r.sigB 7006 4).reverse :=
      copy hm₁ (r := 0) (o := 22648) (r' := 0) (o' := 56) (n := 4) rfl (by decide) (by decide) hl4
        (by rw [Run.env_base0]; exact hc1m)
    have hL₁ := Facts.of_block r rfl hm₁ hL (by facts_dec4)
    have hsrc₁ := bytesAt_of_block r rfl hm₁ hsrc (N := 1296) (by decide) hl.le (by decide)
    have hB' : BytesAt m₂.dmem (r.off 22652) (slice r.sigB 8454 1296) := by
      rwa [← hl, bytesOf_of_bytesAt hsrc₁] at hB
    rw [L4d, facts_append]
    exact ⟨Facts.of_call r hpre hc₁ (by decide) (Nat.zero_le _) hout hL₁ (by facts_dec4),
      ⟨hl4, r.bytesAt_of_call hpre hc₁ (by decide) (Nat.zero_le _) hout (by rw [hl4]; decide)
        (by left; rw [hl4]) hc1⟩, ⟨hl, hB'⟩, trivial⟩
  · exact ⟨regIs_saved hS rfl ((hm₁.regs .r15 _ rfl).trans h15),
      regIs_saved hS rfl (hm₁.regs .r14 _ rfl : Run.RegIs m₁ .r14 (Labels.label "memcpy").toBitVec),
      regIs_saved hS rfl (regIs_ptr0 r rfl hm₁ (y := .rbx) rfl),
      low4_saved hS rfl (h13.of_eq (hm₁.regs .r13 _ rfl)),
      low4_saved hS rfl (hbp.of_eq (hm₁.regs .rbp _ rfl))⟩

/-- **`b33`**: layer 2's counter to `23948`, the paths to `23952`. -/
theorem asm_b33 (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : r.Frame m ∧ Facts r m.dmem (L4d r) ∧ QA r m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b34Offset ∧ r.Frame st.data ∧
      Facts r st.data.dmem (L4e r) ∧ QA r st.data) ⟨m, r.pc b33Offset⟩ := by
  obtain ⟨hF, hL, h15, h14, hbx, h13, hbp⟩ := h
  have e0 : BytesAt m.dmem (r.off 208) (slice r.sigB 6862 144) :=
    hL.get (o := 208) (n := 144) (by simp [L4d, L4c, L4b, L4a, L3, L2p, L2, L1, L0c, L0])
  have e1 : BytesAt m.dmem (r.off 352) (slice r.sigB 8306 144) :=
    hL.get (o := 352) (n := 144) (by simp [L4d, L4c, L4b, L4a, L3, L2p, L2, L1, L0c, L0])
  have e2 : BytesAt m.dmem (r.off 496) (slice r.sigB 9750 180) :=
    hL.get (o := 496) (n := 180) (by simp [L4d, L4c, L4b, L4a, L3, L2p, L2, L1, L0c, L0])
  have l0 : (slice r.sigB 6862 144).length = 144 := length_slice (by rw [r.hsig]; decide)
  have l1 : (slice r.sigB 8306 144).length = 144 := length_slice (by rw [r.hsig]; decide)
  have l2 : (slice r.sigB 9750 180).length = 180 := length_slice (by rw [r.hsig])
  have hsrc : BytesAt m.dmem (r.off 208) (pbytesB r.sigB) :=
    bytesAt_cat e0 l0 rfl (bytesAt_cat e1 l1 rfl e2)
  have hl : (pbytesB r.sigB).length = 468 := length_pbytesB r.hsig
  have hl4 : ((slice r.sigB 8450 4).reverse).length = 4 := by
    rw [List.length_reverse, length_slice (by rw [r.hsig]; decide)]
  refine memcpy_block r hp hpre hc b33_in_code (jn := b34Offset) rfl run_b33 (by decide) rfl hF
    ⟨h14, trivial⟩ trivial (a := 23952) (s := 208) (n := 468) (by decide) (by decide) (by decide)
    fun m₁ hm₁ ↦ ⟨regIs_ptr0 r rfl hm₁ rfl, regIs_ptr0 r rfl hm₁ rfl, rdx_lit hm₁ rfl (by decide),
      fun m₂ hF₂ hS hB hout hc₁ ↦ .done _ ⟨rfl, hF₂, ?_, ?_⟩⟩
  · have hc2 : BytesAt m₁.dmem (r.off 23948) (slice r.sigB 8450 4).reverse :=
      bytesAt_low hm₁ (r := 0) (o := 23948) (sz := 25792)
        (v := .un .trunc .W32 (.reg .rbp)) rfl (by decide) (by decide) hbp.trunc
    have hL₁ := Facts.of_block r rfl hm₁ hL (by facts_dec4)
    have hsrc₁ := bytesAt_of_block r rfl hm₁ hsrc (N := 468) (by decide) hl.le (by decide)
    have hB' : BytesAt m₂.dmem (r.off 23952) (pbytesB r.sigB) := by
      rwa [← hl, bytesOf_of_bytesAt hsrc₁] at hB
    rw [L4e, facts_append]
    exact ⟨Facts.of_call r hpre hc₁ (by decide) (Nat.zero_le _) hout hL₁ (by facts_dec4),
      ⟨hl4, r.bytesAt_of_call hpre hc₁ (by decide) (Nat.zero_le _) hout (by rw [hl4]; decide)
        (by left; rw [hl4]) hc2⟩, ⟨hl, hB'⟩, trivial⟩
  · exact ⟨regIs_saved hS rfl ((hm₁.regs .r15 _ rfl).trans h15),
      regIs_saved hS rfl (hm₁.regs .r14 _ rfl : Run.RegIs m₁ .r14 (Labels.label "memcpy").toBitVec),
      regIs_saved hS rfl ((hm₁.regs .rbx _ rfl).trans hbx),
      low4_saved hS rfl (h13.of_eq (hm₁.regs .r13 _ rfl)),
      low4_saved hS rfl (hbp.of_eq (hm₁.regs .rbp _ rfl))⟩

/-- **The assembly**: from `LS3` at `b29` to the facts at `b34`. -/
theorem assemble_spec (hp : Placed code r.k) (hpre : r.Pre) (hc : Callees) {m : MachineData}
    (h : LS3 r m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b34Offset ∧ r.Frame st.data ∧
      Facts r st.data.dmem (L4e r) ∧ QA r st.data) ⟨m, r.pc b29Offset⟩ := by
  obtain ⟨hF, hL, h15, h14, hbx, h13, hbp⟩ := h
  refine Eventually.bind (asm_b29 r hp hpre hc ⟨hF, hL, h15, h14, hbx, h13, hbp⟩)
    fun ⟨m, pc⟩ ⟨hpc, hF, hL, hq⟩ ↦ ?_
  simp only at hpc
  subst hpc
  refine Eventually.bind (asm_b30 r hp hpre hc ⟨hF, hL, hq⟩) fun ⟨m, pc⟩ ⟨hpc, hF, hL, hq⟩ ↦ ?_
  simp only at hpc
  subst hpc
  refine Eventually.bind (asm_b31 r hp hpre hc ⟨hF, hL, hq⟩) fun ⟨m, pc⟩ ⟨hpc, hF, hL, hq⟩ ↦ ?_
  simp only at hpc
  subst hpc
  refine Eventually.bind (asm_b32 r hp hpre hc ⟨hF, hL, hq⟩) fun ⟨m, pc⟩ ⟨hpc, hF, hL, hq⟩ ↦ ?_
  simp only at hpc
  subst hpc
  exact asm_b33 r hp hpre hc ⟨hF, hL, hq⟩

end

end NativeRustcX64.SphincsVerifyProof.Parse
